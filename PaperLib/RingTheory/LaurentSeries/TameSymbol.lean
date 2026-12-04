module

public import PaperLib.NumberTheory.HilbertSymbol.TameSymbol
public import PaperLib.RingTheory.LaurentSeries.PolarDecomposition
public import PaperLib.RingTheory.LaurentSeries.RingSubstitution
public import TauCeti.RingTheory.Nilpotent.Exp.Basic

import PaperLib.RingTheory.PrimeSpectrum.SquareZero

/-!
# Explicit Laurent Tame Symbols and Characteristic-Free Dual-Number Pairings

Over arbitrary fields and arbitrary commutative rings, this module develops the explicit Laurent
tame symbol and the characteristic-free dual-number Contou-Carrère pairing on formal Laurent series
`R⸨X⸩`:

1. **Explicit Laurent tame symbol over fields (`[Field K]`)**: the leading-coefficient unit
   `LaurentSeries.leadingCoeffUnit`, the explicit formula `LaurentSeries.laurentTameSymbol`
   (`(-1)^(p q) * lc(f)^q * lc(g)^(-p)`), exact agreement via Mathlib's canonical residue-field
   isomorphism `PowerSeries.residueFieldOfPowerSeries : IsLocalRing.ResidueField K⟦X⟧ ≃+* K`
   with Milnor's discrete-valuation tame symbol `TauCeti.tameSymbol K⟦X⟧ K⸨X⸩`,
   the Steinberg symbol law `LaurentSeries.isSteinbergSymbol_laurentTameSymbol`, formal
   coordinate-change invariance under both `TauCeti.LaurentSeries.substAlgEquiv` and
   `TauCeti.FormalCoordinate.laurentSubstAlgEquiv`, and a concrete `[Nontrivial]` witness over `ℚ`.
2. **Characteristic-free dual-number Contou-Carrère pairing (`[CommRing R]`)**: the infinitesimal
   perturbation unit `LaurentSeries.dualNumberPerturbUnit` (`1 + ε h ∈ (DualNumber R)⸨X⸩ˣ`), the
   pairing `LaurentSeries.dualContouCarrere` (`1 + ε * [X⁻¹](h * dlog u) ∈ (DualNumber R)ˣ`) with
   additive/multiplicative homomorphism laws, normalization at `X`, differential residue-pairing
   formula `1 + ε * Res(f u⁻¹ du)`, unconditional formal coordinate invariance, connected Zariski
   spectrum permanence `LaurentSeries.instConnectedSpacePrimeSpectrumDualNumber`, and explicit
   Birkhoff components of `dualNumberPerturbUnit` over connected bases.

## Main declarations

* `LaurentSeries.leadingCoeffUnit`, `LaurentSeries.laurentTameSymbol`: explicit Laurent tame symbol
  over a field.
* `LaurentSeries.map_tameSymbol_eq_laurentTameSymbol`,
  `LaurentSeries.isSteinbergSymbol_laurentTameSymbol`,
  `LaurentSeries.laurentTameSymbol_map_substAlgEquiv`,
  `LaurentSeries.laurentTameSymbol_map_laurentSubstAlgEquiv`: DVR comparison, Steinberg symbol
  theorem, and formal coordinate invariance of `laurentTameSymbol`.
* `LaurentSeries.dualNumberPerturbUnit`, `LaurentSeries.dualContouCarrere`,
  `LaurentSeries.dualContouCarrere_laurentSubstAlgEquiv`: characteristic-free dual-number
  perturbation unit, dual-number Contou-Carrère pairing, and coordinate-change invariance.
* `TauCeti.nilpotentExpUnit_add_of_commute`,
  `LaurentSeries.dlog_nilpotentExpUnit`,
  `LaurentSeries.instConnectedSpacePrimeSpectrumDualNumber`,
  `LaurentSeries.windingNumber_dualNumberPerturbUnit`,
  `LaurentSeries.val_birkhoffConst_dualNumberPerturbUnit`: connected Zariski spectrum of
  `DualNumber R` and Birkhoff invariants of `1 + ε h`.
-/

public section

open HahnSeries
open scoped LaurentSeries PowerSeries

namespace LaurentSeries

/-! ### Part (a): Explicit Laurent Tame Symbol Over Fields -/

section LaurentTameSymbol

variable {K : Type*} [Field K]

/-- Leading coefficient `lc(f) = [X^{ord(f)}] f` of a Laurent unit `f : K⸨X⸩ˣ`, bundled in `Kˣ`. -/
noncomputable def leadingCoeffUnit (f : K⸨X⸩ˣ) : Kˣ :=
  Units.mk0 (f : K⸨X⸩).leadingCoeff (HahnSeries.leadingCoeff_ne_zero.mpr f.ne_zero)

/-- Explicit unfolding of `LaurentSeries.leadingCoeffUnit`. -/
theorem leadingCoeffUnit_def (f : K⸨X⸩ˣ) :
    leadingCoeffUnit f =
      Units.mk0 (f : K⸨X⸩).leadingCoeff (HahnSeries.leadingCoeff_ne_zero.mpr f.ne_zero) := by rfl

/-- The underlying scalar of `leadingCoeffUnit f` is the leading coefficient `[X^{ord(f)}] f`. -/
@[simp, grind =]
theorem val_leadingCoeffUnit (f : K⸨X⸩ˣ) :
    ((leadingCoeffUnit f : Kˣ) : K) = (f : K⸨X⸩).coeff (f : K⸨X⸩).order :=
  HahnSeries.leadingCoeff_eq

/-- Multiplicativity of `leadingCoeffUnit` on `K⸨X⸩ˣ`: `lc(f g) = lc(f) lc(g)`. -/
theorem leadingCoeffUnit_mul (f g : K⸨X⸩ˣ) :
    leadingCoeffUnit (f * g) = leadingCoeffUnit f * leadingCoeffUnit g :=
  Units.ext <| by
    simp only [val_leadingCoeffUnit, Units.val_mul, ← HahnSeries.leadingCoeff_eq]
    exact HahnSeries.leadingCoeff_mul (x := (f : K⸨X⸩)) (y := (g : K⸨X⸩))

/-- The leading coefficient unit of `1 : K⸨X⸩ˣ` is `1`. -/
@[simp, grind =]
theorem leadingCoeffUnit_one : leadingCoeffUnit (1 : K⸨X⸩ˣ) = 1 :=
  Units.ext <| by simp

/-- The leading coefficient unit of `f⁻¹` is `(leadingCoeffUnit f)⁻¹`. -/
@[simp, grind =]
theorem leadingCoeffUnit_inv (f : K⸨X⸩ˣ) :
    leadingCoeffUnit f⁻¹ = (leadingCoeffUnit f)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← leadingCoeffUnit_mul, inv_mul_cancel, leadingCoeffUnit_one])

private theorem leadingCoeffUnit_zpow (f : K⸨X⸩ˣ) (n : ℤ) :
    leadingCoeffUnit (f ^ n) = leadingCoeffUnit f ^ n :=
  (MonoidHom.mk' leadingCoeffUnit leadingCoeffUnit_mul).map_zpow f n

/-- The leading coefficient unit of the monomial `X^n` is `1`. -/
@[simp, grind =]
theorem leadingCoeffUnit_singleUnit (n : ℤ) :
    leadingCoeffUnit (singleUnit K n) = 1 :=
  Units.ext <| by
    rw [val_leadingCoeffUnit, val_singleUnit, HahnSeries.order_single one_ne_zero,
      coeff_single_same, Units.val_one]

/-- The leading coefficient unit of the constant unit `c : Kˣ` is `c`. -/
@[simp, grind =]
theorem leadingCoeffUnit_constUnit (c : Kˣ) :
    leadingCoeffUnit (constUnit c) = c :=
  Units.ext <| by
    rw [val_leadingCoeffUnit, val_constUnit, HahnSeries.order_single c.ne_zero, coeff_single_same]

/-- **Explicit Laurent tame symbol** `∂_tame(f, g) = (-1)^(p q) * lc(f)^q * lc(g)^(-p) ∈ Kˣ`
for `f, g : K⸨X⸩ˣ` with orders `p = ord(f)` and `q = ord(g)`. -/
noncomputable def laurentTameSymbol (f g : K⸨X⸩ˣ) : Kˣ :=
  (-1 : Kˣ) ^ ((f : K⸨X⸩).order * (g : K⸨X⸩).order) *
    leadingCoeffUnit f ^ (g : K⸨X⸩).order *
    leadingCoeffUnit g ^ (-(f : K⸨X⸩).order)

/-- Explicit formula for `LaurentSeries.laurentTameSymbol`. -/
theorem laurentTameSymbol_def (f g : K⸨X⸩ˣ) :
    laurentTameSymbol f g =
      (-1 : Kˣ) ^ ((f : K⸨X⸩).order * (g : K⸨X⸩).order) *
        leadingCoeffUnit f ^ (g : K⸨X⸩).order *
        leadingCoeffUnit g ^ (-(f : K⸨X⸩).order) := by rfl

/-- The explicit Laurent tame symbol evaluates to `1` when the first argument is `1`. -/
@[simp, grind =]
theorem laurentTameSymbol_one_left (g : K⸨X⸩ˣ) :
    laurentTameSymbol 1 g = 1 := by simp [laurentTameSymbol_def]

/-- The explicit Laurent tame symbol evaluates to `1` when the second argument is `1`. -/
@[simp, grind =]
theorem laurentTameSymbol_one_right (f : K⸨X⸩ˣ) :
    laurentTameSymbol f 1 = 1 := by simp [laurentTameSymbol_def]

/-- The explicit Laurent tame symbol of `X^n` and a constant unit `c` is `c ^ (-n)`. -/
@[simp, grind =]
theorem laurentTameSymbol_singleUnit_constUnit (n : ℤ) (c : Kˣ) :
    laurentTameSymbol (singleUnit K n) (constUnit c) = c ^ (-n) := by
  rw [laurentTameSymbol_def, val_singleUnit, val_constUnit, HahnSeries.order_single one_ne_zero,
    HahnSeries.order_single c.ne_zero, leadingCoeffUnit_singleUnit, leadingCoeffUnit_constUnit]
  simp

/-- The explicit Laurent tame symbol of a constant unit `c` and `X^n` is `c ^ n`. -/
@[simp, grind =]
theorem laurentTameSymbol_constUnit_singleUnit (c : Kˣ) (n : ℤ) :
    laurentTameSymbol (constUnit c) (singleUnit K n) = c ^ n := by
  rw [laurentTameSymbol_def, val_singleUnit, val_constUnit, HahnSeries.order_single one_ne_zero,
    HahnSeries.order_single c.ne_zero, leadingCoeffUnit_singleUnit, leadingCoeffUnit_constUnit]
  simp

/-- The explicit Laurent tame symbol of `X^n` with itself is `(-1) ^ (n * n)`. -/
@[simp, grind =]
theorem laurentTameSymbol_singleUnit_self (n : ℤ) :
    laurentTameSymbol (singleUnit K n) (singleUnit K n) = (-1 : Kˣ) ^ (n * n) := by
  rw [laurentTameSymbol_def, val_singleUnit, HahnSeries.order_single one_ne_zero,
    leadingCoeffUnit_singleUnit]
  simp

private theorem factor_powerSeriesPart_unit (f : K⸨X⸩ˣ)
    (hπ : algebraMap K⟦X⟧ K⸨X⸩ (PowerSeries.X : K⟦X⟧) ≠ 0) :
    f = Units.map (algebraMap K⟦X⟧ K⸨X⸩ : K⟦X⟧ →* K⸨X⸩)
          (TauCeti.LaurentSeries.isUnit_powerSeriesPart f.ne_zero).unit *
        Units.mk0 (algebraMap K⟦X⟧ K⸨X⸩ PowerSeries.X) hπ ^ (f : K⸨X⸩).order := by
  ext1
  rw [Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, Units.val_zpow_eq_zpow_val,
    Units.val_mk0, coe_algebraMap, IsUnit.unit_spec, PowerSeries.coe_X,
    ← RatFunc.single_zpow, mul_comm]
  exact (single_order_mul_powerSeriesPart (f : K⸨X⸩)).symm

private theorem map_residue_powerSeriesPart_unit (f : K⸨X⸩ˣ) :
    Units.map (PowerSeries.residueFieldOfPowerSeries (k := K)).toMonoidHom
      (Units.map (IsLocalRing.residue K⟦X⟧ : K⟦X⟧ →* IsLocalRing.ResidueField K⟦X⟧)
        (TauCeti.LaurentSeries.isUnit_powerSeriesPart f.ne_zero).unit) =
      leadingCoeffUnit f := by
  ext
  change PowerSeries.constantCoeff
    ((TauCeti.LaurentSeries.isUnit_powerSeriesPart f.ne_zero).unit : K⟦X⟧) = _
  rw [IsUnit.unit_spec, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, powerSeriesPart_coeff,
    Nat.cast_zero, add_zero, val_leadingCoeffUnit]

/-- **DVR Comparison Theorem**: under `PowerSeries.residueFieldOfPowerSeries`, Milnor's discrete
valuation tame symbol `TauCeti.tameSymbol K⟦X⟧ K⸨X⸩` agrees identically with
`LaurentSeries.laurentTameSymbol`. -/
theorem map_tameSymbol_eq_laurentTameSymbol (f g : K⸨X⸩ˣ) :
    Units.map (PowerSeries.residueFieldOfPowerSeries (k := K)).toMonoidHom
      (TauCeti.tameSymbol K⟦X⟧ K⸨X⸩ f g) = laurentTameSymbol f g := by
  have hπ : algebraMap K⟦X⟧ K⸨X⸩ (PowerSeries.X : K⟦X⟧) ≠ 0 := by
    rw [coe_algebraMap, PowerSeries.coe_X]
    exact single_ne_zero one_ne_zero
  rw [TauCeti.tameSymbol_of_irreducible K⟦X⟧ K⸨X⸩ PowerSeries.irreducible_X hπ
      (factor_powerSeriesPart_unit f hπ) (factor_powerSeriesPart_unit g hπ),
    map_mul, map_mul, map_zpow, map_zpow, map_zpow,
    show Units.map (PowerSeries.residueFieldOfPowerSeries (k := K)).toMonoidHom
      (-1 : (IsLocalRing.ResidueField K⟦X⟧)ˣ) = (-1 : Kˣ) from Units.ext (by simp),
    map_residue_powerSeriesPart_unit f, map_residue_powerSeriesPart_unit g, laurentTameSymbol_def]

/-- **Steinberg Symbol Theorem for `laurentTameSymbol`**: over any field `K`,
`laurentTameSymbol : K⸨X⸩ˣ → K⸨X⸩ˣ → Kˣ` is a Steinberg symbol. -/
theorem isSteinbergSymbol_laurentTameSymbol :
    TauCeti.IsSteinbergSymbol (laurentTameSymbol (K := K)) := by
  rw [TauCeti.isSteinbergSymbol_iff]
  have hs := TauCeti.isSteinbergSymbol_iff.mp (TauCeti.isSteinbergSymbol_tameSymbol K⟦X⟧ K⸨X⸩)
  refine ⟨fun a₁ a₂ b ↦ ?_, fun a b₁ b₂ ↦ ?_, fun a h ↦ ?_⟩
  · simp only [← map_tameSymbol_eq_laurentTameSymbol, hs.1, map_mul]
  · simp only [← map_tameSymbol_eq_laurentTameSymbol, hs.2.1, map_mul]
  · simp only [← map_tameSymbol_eq_laurentTameSymbol, hs.2.2 a h, map_one]

/-- Multiplicativity of `laurentTameSymbol` in its first argument. -/
theorem laurentTameSymbol_mul_left (f₁ f₂ g : K⸨X⸩ˣ) :
    laurentTameSymbol (f₁ * f₂) g = laurentTameSymbol f₁ g * laurentTameSymbol f₂ g :=
  isSteinbergSymbol_laurentTameSymbol.map_mul_left f₁ f₂ g

/-- Multiplicativity of `laurentTameSymbol` in its second argument. -/
theorem laurentTameSymbol_mul_right (f g₁ g₂ : K⸨X⸩ˣ) :
    laurentTameSymbol f (g₁ * g₂) = laurentTameSymbol f g₁ * laurentTameSymbol f g₂ :=
  isSteinbergSymbol_laurentTameSymbol.map_mul_right f g₁ g₂

/-- Skew-symmetry of `laurentTameSymbol`: `∂_tame(g, f) = ∂_tame(f, g)⁻¹`. -/
theorem laurentTameSymbol_symm (f g : K⸨X⸩ˣ) :
    laurentTameSymbol g f = (laurentTameSymbol f g)⁻¹ :=
  isSteinbergSymbol_laurentTameSymbol.map_symm f g

/-- Anti-diagonal identity `∂_tame(f, -f) = 1` for `laurentTameSymbol`. -/
@[simp, grind =]
theorem laurentTameSymbol_neg_self (f : K⸨X⸩ˣ) :
    laurentTameSymbol f (-f) = 1 :=
  isSteinbergSymbol_laurentTameSymbol.map_neg_self f

/-- Diagonal identity `∂_tame(f, f) = (-1)^{ord(f)}` for `laurentTameSymbol`. -/
theorem laurentTameSymbol_self (f : K⸨X⸩ˣ) :
    laurentTameSymbol f f = (-1 : Kˣ) ^ (f : K⸨X⸩).order := by
  have hneg : (-1 : K⸨X⸩ˣ) = constUnit (-1 : Kˣ) := Units.ext (by simp)
  have hinv : (-1 : Kˣ)⁻¹ = (-1 : Kˣ) := Units.ext (by simp)
  rw [isSteinbergSymbol_laurentTameSymbol.map_self, hneg, laurentTameSymbol_def, val_constUnit,
    HahnSeries.order_single (Units.ne_zero (-1 : Kˣ)), leadingCoeffUnit_constUnit, mul_zero,
    zpow_zero, zpow_zero, one_mul, one_mul, zpow_neg, ← inv_zpow, hinv]

private theorem order_map_substAlgEquiv (φ : TauCeti.FormalCoordinate K) (f : K⸨X⸩ˣ) :
    ((Units.map (TauCeti.LaurentSeries.substAlgEquiv φ).toRingEquiv.toMonoidHom f : K⸨X⸩ˣ) :
      K⸨X⸩).order = (f : K⸨X⸩).order := by
  change (TauCeti.LaurentSeries.substAlgEquiv φ (f : K⸨X⸩)).order = _
  rw [TauCeti.LaurentSeries.coe_substAlgEquiv, TauCeti.LaurentSeries.order_substAlgHom,
    φ.order_toPowerSeries, ENat.toNat_one, Nat.cast_one, one_mul]

private theorem leadingCoeffUnit_map_substAlgEquiv (φ : TauCeti.FormalCoordinate K) (f : K⸨X⸩ˣ) :
    leadingCoeffUnit (Units.map (TauCeti.LaurentSeries.substAlgEquiv φ).toRingEquiv.toMonoidHom f) =
      φ.linearCoeff ^ (f : K⸨X⸩).order * leadingCoeffUnit f := by
  have h1 : leadingCoeffUnit
      (Units.map (TauCeti.LaurentSeries.substAlgEquiv φ).toRingEquiv.toMonoidHom (singleUnit K 1)) =
      φ.linearCoeff := by
    ext
    rw [val_leadingCoeffUnit, order_map_substAlgEquiv, Units.coe_map, val_singleUnit,
      HahnSeries.order_single one_ne_zero]
    change (TauCeti.LaurentSeries.substAlgEquiv φ (single 1 1)).coeff 1 = _
    rw [TauCeti.LaurentSeries.coe_substAlgEquiv, TauCeti.LaurentSeries.substAlgHom_single_one,
      show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, coeff_coe_powerSeries,
      TauCeti.FormalCoordinate.val_linearCoeff]
  let uf : K⟦X⟧ˣ := (TauCeti.LaurentSeries.isUnit_powerSeriesPart f.ne_zero).unit
  let uL : K⸨X⸩ˣ := Units.map (HahnSeries.ofPowerSeries ℤ K : K⟦X⟧ →* K⸨X⸩) uf
  have hf_eq : f = singleUnit K 1 ^ (f : K⸨X⸩).order * uL := by
    ext1
    rw [Units.val_mul, singleUnit_zpow, mul_one, val_singleUnit]
    exact (single_order_mul_powerSeriesPart (f : K⸨X⸩)).symm
  have huL : leadingCoeffUnit
      (Units.map (TauCeti.LaurentSeries.substAlgEquiv φ).toRingEquiv.toMonoidHom uL) =
      leadingCoeffUnit f := by
    ext
    rw [val_leadingCoeffUnit, order_map_substAlgEquiv]
    have hord_uL : (uL : K⸨X⸩).order = 0 := by
      change ((uf : K⟦X⟧) : K⸨X⸩).order = 0
      rw [PowerSeries.order_coe, PowerSeries.order_zero_of_isUnit uf.isUnit, ENat.toNat_zero,
        Nat.cast_zero]
    rw [hord_uL]
    change (TauCeti.LaurentSeries.substAlgEquiv φ ((uf : K⟦X⟧) : K⸨X⸩)).coeff 0 = _
    rw [TauCeti.LaurentSeries.substAlgEquiv_coe, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
      coeff_coe_powerSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      TauCeti.FormalCoordinate.substAlgEquiv_apply, PowerSeries.constantCoeff_eq,
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero φ.constantCoeff_toPowerSeries,
      Algebra.algebraMap_self_apply, IsUnit.unit_spec,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, powerSeriesPart_coeff, Nat.cast_zero,
      add_zero, val_leadingCoeffUnit]
  conv_lhs => rw [hf_eq]
  rw [map_mul, map_zpow, leadingCoeffUnit_mul, leadingCoeffUnit_zpow, h1, huL]

/-- **Coordinate-change invariance of `laurentTameSymbol`** under
`TauCeti.LaurentSeries.substAlgEquiv`. -/
theorem laurentTameSymbol_map_substAlgEquiv (φ : TauCeti.FormalCoordinate K) (f g : K⸨X⸩ˣ) :
    laurentTameSymbol
      (Units.map (TauCeti.LaurentSeries.substAlgEquiv φ).toRingEquiv.toMonoidHom f)
      (Units.map (TauCeti.LaurentSeries.substAlgEquiv φ).toRingEquiv.toMonoidHom g) =
      laurentTameSymbol f g := by
  rw [laurentTameSymbol_def, order_map_substAlgEquiv, order_map_substAlgEquiv,
    leadingCoeffUnit_map_substAlgEquiv, leadingCoeffUnit_map_substAlgEquiv,
    mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul]
  set p := (f : K⸨X⸩).order
  set q := (g : K⸨X⸩).order
  have hcancel : φ.linearCoeff ^ (p * q) * φ.linearCoeff ^ (q * -p) = 1 := by
    rw [← zpow_add, show p * q + q * -p = 0 by ring, zpow_zero]
  calc (-1 : Kˣ) ^ (p * q) * (φ.linearCoeff ^ (p * q) * leadingCoeffUnit f ^ q) *
        (φ.linearCoeff ^ (q * -p) * leadingCoeffUnit g ^ (-p))
      = (-1 : Kˣ) ^ (p * q) * leadingCoeffUnit f ^ q * leadingCoeffUnit g ^ (-p) *
          (φ.linearCoeff ^ (p * q) * φ.linearCoeff ^ (q * -p)) := by ac_rfl
    _ = laurentTameSymbol f g := by rw [hcancel, mul_one, laurentTameSymbol_def]

/-- **Coordinate-change invariance of `laurentTameSymbol`** under
`TauCeti.FormalCoordinate.laurentSubstAlgEquiv`. -/
theorem laurentTameSymbol_map_laurentSubstAlgEquiv (φ : TauCeti.FormalCoordinate K)
    (f g : K⸨X⸩ˣ) :
    laurentTameSymbol
      (Units.map φ.laurentSubstAlgEquiv.toRingEquiv.toMonoidHom f)
      (Units.map φ.laurentSubstAlgEquiv.toRingEquiv.toMonoidHom g) =
      laurentTameSymbol f g := by
  rw [TauCeti.FormalCoordinate.laurentSubstAlgEquiv_eq_substAlgEquiv]
  exact laurentTameSymbol_map_substAlgEquiv φ f g

/-- Over any field `K`, the constant Birkhoff factor `birkhoffConst f` equals
`leadingCoeffUnit f`. -/
@[simp, grind =]
theorem birkhoffConst_eq_leadingCoeffUnit (f : K⸨X⸩ˣ) :
    birkhoffConst f = leadingCoeffUnit f := by
  have hfac := congrArg (fun u : K⸨X⸩ˣ ↦ (u : K⸨X⸩).coeff (f : K⸨X⸩).order)
    (birkhoff_factorization f)
  rw [Subsingleton.elim (birkhoffNeg f) 1, OneMemClass.coe_one, one_mul,
    windingNumber_eq_order, Units.val_mul, Units.val_mul, val_singleUnit, val_constUnit,
    mul_assoc, coeff_single_mul, sub_self, one_mul, coeff_single_mul, sub_zero,
    (mem_posPrincipalUnits_iff.mp (birkhoffPos f).2).2, mul_one] at hfac
  exact Units.ext (hfac.trans (val_leadingCoeffUnit f).symm)

end LaurentTameSymbol

/-! ### Part (b): Characteristic-Free Dual-Number Contou-Carrère Pairing -/

section DualContouCarrere

variable {R : Type*} [CommRing R]

/-- Infinitesimal perturbation unit `1 + ε h ∈ (DualNumber R)⸨X⸩ˣ` with inverse `1 - ε h`, attached
to any formal Laurent series `h : R⸨X⸩` over a commutative ring `R`. -/
noncomputable def dualNumberPerturbUnit (h : R⸨X⸩) : (DualNumber R)⸨X⸩ˣ where
  val := 1 + HahnSeries.C (DualNumber.eps : DualNumber R) *
    HahnSeries.mapRingHom (algebraMap R (DualNumber R)) h
  inv := 1 - HahnSeries.C (DualNumber.eps : DualNumber R) *
    HahnSeries.mapRingHom (algebraMap R (DualNumber R)) h
  val_inv := by
    set E : (DualNumber R)⸨X⸩ := HahnSeries.C (DualNumber.eps : DualNumber R)
    set H : (DualNumber R)⸨X⸩ := HahnSeries.mapRingHom (algebraMap R (DualNumber R)) h
    have hE2 : E * E = 0 := by rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
    calc (1 + E * H) * (1 - E * H) = 1 - (E * E) * (H * H) := by ring
      _ = 1 := by rw [hE2, zero_mul, sub_zero]
  inv_val := by
    set E : (DualNumber R)⸨X⸩ := HahnSeries.C (DualNumber.eps : DualNumber R)
    set H : (DualNumber R)⸨X⸩ := HahnSeries.mapRingHom (algebraMap R (DualNumber R)) h
    have hE2 : E * E = 0 := by rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
    calc (1 - E * H) * (1 + E * H) = 1 - (E * E) * (H * H) := by ring
      _ = 1 := by rw [hE2, zero_mul, sub_zero]

/-- Explicit value of `LaurentSeries.dualNumberPerturbUnit`. -/
@[simp, grind =]
theorem val_dualNumberPerturbUnit (h : R⸨X⸩) :
    ((dualNumberPerturbUnit h : (DualNumber R)⸨X⸩ˣ) : (DualNumber R)⸨X⸩) =
      1 + HahnSeries.C (DualNumber.eps : DualNumber R) *
        HahnSeries.mapRingHom (algebraMap R (DualNumber R)) h := by rfl

/-- The inverse of `dualNumberPerturbUnit h` has underlying Laurent series `1 - ε * h`. -/
@[simp, grind =]
theorem val_inv_dualNumberPerturbUnit (h : R⸨X⸩) :
    (((dualNumberPerturbUnit h)⁻¹ : (DualNumber R)⸨X⸩ˣ) : (DualNumber R)⸨X⸩) =
      1 - HahnSeries.C (DualNumber.eps : DualNumber R) *
        HahnSeries.mapRingHom (algebraMap R (DualNumber R)) h := by rfl

/-- First-order multiplication law `(1 + ε a) * (1 + ε b) = 1 + ε (a + b)` in `DualNumber R`. -/
theorem one_add_eps_mul_one_add_eps (a b : R) :
    (1 + DualNumber.eps * algebraMap R (DualNumber R) a) *
        (1 + DualNumber.eps * algebraMap R (DualNumber R) b) =
      1 + DualNumber.eps * algebraMap R (DualNumber R) (a + b) := by
  set x := algebraMap R (DualNumber R) a
  set y := algebraMap R (DualNumber R) b
  rw [map_add]
  calc (1 + DualNumber.eps * x) * (1 + DualNumber.eps * y)
      = 1 + DualNumber.eps * (x + y) + (DualNumber.eps * DualNumber.eps) * (x * y) := by ring
    _ = 1 + DualNumber.eps * (x + y) := by rw [DualNumber.eps_mul_eps, zero_mul, add_zero]

private theorem one_add_eps_mul_one_sub_eps (a : R) :
    (1 + DualNumber.eps * algebraMap R (DualNumber R) a) *
        (1 - DualNumber.eps * algebraMap R (DualNumber R) a) = 1 := by
  simpa [sub_eq_add_neg] using one_add_eps_mul_one_add_eps a (-a)

/-- **Characteristic-free dual-number Contou-Carrère pairing**
`⟨1 + ε h, u⟩_{CC, ε} = 1 + ε * [X⁻¹](h * dlog u) ∈ (DualNumber R)ˣ`
over any commutative ring `R`. -/
noncomputable def dualContouCarrere (h : R⸨X⸩) (u : R⸨X⸩ˣ) : (DualNumber R)ˣ where
  val := 1 + DualNumber.eps * algebraMap R (DualNumber R) ((h * dlog u).coeff (-1))
  inv := 1 - DualNumber.eps * algebraMap R (DualNumber R) ((h * dlog u).coeff (-1))
  val_inv := one_add_eps_mul_one_sub_eps _
  inv_val := (mul_comm _ _).trans (one_add_eps_mul_one_sub_eps _)

/-- Explicit formula for `LaurentSeries.dualContouCarrere` in `DualNumber R`. -/
@[simp, grind =]
theorem val_dualContouCarrere (h : R⸨X⸩) (u : R⸨X⸩ˣ) :
    ((dualContouCarrere h u : (DualNumber R)ˣ) : DualNumber R) =
      1 + DualNumber.eps * algebraMap R (DualNumber R) ((h * dlog u).coeff (-1)) := by rfl

/-- `dualContouCarrere` converts addition in `h : R⸨X⸩` into multiplication in `(DualNumber R)ˣ`. -/
theorem dualContouCarrere_add_left (h₁ h₂ : R⸨X⸩) (u : R⸨X⸩ˣ) :
    dualContouCarrere (h₁ + h₂) u = dualContouCarrere h₁ u * dualContouCarrere h₂ u := by
  ext1
  rw [val_dualContouCarrere, Units.val_mul, val_dualContouCarrere, val_dualContouCarrere,
    add_mul, coeff_add, one_add_eps_mul_one_add_eps]

/-- At `h = 0`, `dualContouCarrere 0 u = 1`. -/
@[simp, grind =]
theorem dualContouCarrere_zero_left (u : R⸨X⸩ˣ) :
    dualContouCarrere 0 u = 1 := by ext1; simp

/-- `dualContouCarrere` is a group homomorphism in `u : R⸨X⸩ˣ`. -/
theorem dualContouCarrere_mul_right (h : R⸨X⸩) (u v : R⸨X⸩ˣ) :
    dualContouCarrere h (u * v) = dualContouCarrere h u * dualContouCarrere h v := by
  ext1
  rw [val_dualContouCarrere, Units.val_mul, val_dualContouCarrere, val_dualContouCarrere,
    dlog_mul, mul_add, coeff_add, one_add_eps_mul_one_add_eps]

/-- At `u = 1`, `dualContouCarrere h 1 = 1`. -/
@[simp, grind =]
theorem dualContouCarrere_one_right (h : R⸨X⸩) :
    dualContouCarrere h 1 = 1 := by ext1; simp

/-- Evaluating `dualContouCarrere` at `X = singleUnit R 1` extracts the constant coefficient
`[X^0] h`: `⟨1 + ε h, X⟩_{CC, ε} = 1 + ε [X^0] h`. -/
theorem dualContouCarrere_singleUnit_one (h : R⸨X⸩) :
    (dualContouCarrere h (singleUnit R 1) : DualNumber R) =
      1 + DualNumber.eps * algebraMap R (DualNumber R) (h.coeff 0) := by
  rw [val_dualContouCarrere, dlog_singleUnit, Int.cast_one, mul_comm h, coeff_single_mul,
    sub_neg_eq_add, neg_add_cancel, one_mul]

/-- Differential residue identity `⟨1 + ε f, u⟩_{CC, ε} = 1 + ε Res(f u⁻¹ du)`. -/
theorem val_dualContouCarrere_eq_residuePairing (f : R⸨X⸩) (u : R⸨X⸩ˣ) :
    (dualContouCarrere f u : DualNumber R) =
      1 + DualNumber.eps * algebraMap R (DualNumber R)
        (residuePairing R (f * ↑u⁻¹) (u : R⸨X⸩)) := by
  rw [val_dualContouCarrere, residuePairing_apply, dlog_def]
  have hmul : f * (derivative R (u : R⸨X⸩) * ↑u⁻¹) = f * ↑u⁻¹ * derivative R (u : R⸨X⸩) := by ring
  rw [hmul]

/-- **Characteristic-free formal coordinate invariance of `dualContouCarrere`** over any
commutative ring `R`. -/
theorem dualContouCarrere_laurentSubstAlgEquiv (φ : TauCeti.FormalCoordinate R)
    (h : R⸨X⸩) (u : R⸨X⸩ˣ) :
    dualContouCarrere (φ.laurentSubstAlgEquiv h)
      (Units.map φ.laurentSubstAlgEquiv.toRingEquiv.toMonoidHom u) =
      dualContouCarrere h u := by
  ext1
  rw [val_dualContouCarrere, val_dualContouCarrere,
    TauCeti.FormalCoordinate.dlog_map_laurentSubstAlgEquiv, ← mul_assoc, ← map_mul,
    TauCeti.FormalCoordinate.coeff_neg_one_laurentSubstAlgEquiv_mul_derivative]

end DualContouCarrere

/-! ### Connected Zariski Spectrum and Birkhoff Factors of Dual-Number Perturbations -/

/-- For any commutative ring `R` with connected prime spectrum, `PrimeSpectrum (DualNumber R)` is
connected via the Zariski homeomorphism `PaperLib.TrivSqZeroExt.primeSpectrumHomeomorph R R`. -/
instance instConnectedSpacePrimeSpectrumDualNumber {R : Type*} [CommRing R]
    [ConnectedSpace (PrimeSpectrum R)] : ConnectedSpace (PrimeSpectrum (DualNumber R)) :=
  let e := (PaperLib.TrivSqZeroExt.primeSpectrumHomeomorph R R).symm
  e.surjective.connectedSpace e.continuous

section DualBirkhoff

private theorem coeff_eps_smul {R : Type*} [CommRing R] (f : (DualNumber R)⸨X⸩) (n : ℤ) :
    ((DualNumber.eps : DualNumber R) • f).coeff n = DualNumber.eps * f.coeff n := by
  rw [HahnSeries.coeff_smul, smul_eq_mul]

private theorem eps_smul_eq_C_mul {R : Type*} [CommRing R] (f : (DualNumber R)⸨X⸩) :
    (DualNumber.eps : DualNumber R) • f =
      HahnSeries.C (DualNumber.eps : DualNumber R) * f :=
  (HahnSeries.C_mul_eq_smul (x := f)).symm

variable {R : Type*} [CommRing R] [ConnectedSpace (PrimeSpectrum R)]

private theorem birkhoff_dualNumberPerturbUnit_aux (h : R⸨X⸩) :
    let hD : (DualNumber R)⸨X⸩ := HahnSeries.mapRingHom (algebraMap R (DualNumber R)) h
    let pNeg : (DualNumber R)⸨X⸩ :=
      (DualNumber.eps : DualNumber R) • polarProj (DualNumber R) hD
    have hpNeg_nonneg : ∀ m ≥ 0, pNeg.coeff m = 0 := fun m hm ↦ by
      rw [coeff_eps_smul, coeff_polarProj, ite_eq_right (not_lt.mpr hm), mul_zero]
    have hpNeg_nil : ∀ m < 0, IsNilpotent (pNeg.coeff m) := fun m _ ↦ by
      rw [coeff_eps_smul]
      exact ⟨2, by rw [mul_pow, DualNumber.eps_pow_two, zero_mul]⟩
    (((birkhoffNeg (dualNumberPerturbUnit h) : negNilpotentUnits (DualNumber R)) :
        (DualNumber R)⸨X⸩ˣ) : (DualNumber R)⸨X⸩) = 1 + pNeg ∧
      windingNumber (dualNumberPerturbUnit h) = 0 ∧
      ((birkhoffConst (dualNumberPerturbUnit h) : (DualNumber R)ˣ) : DualNumber R) =
        1 + DualNumber.eps * algebraMap R (DualNumber R) (h.coeff 0) := by
  intro hD pNeg hpNeg_nonneg hpNeg_nil
  set E : (DualNumber R)⸨X⸩ := HahnSeries.C (DualNumber.eps : DualNumber R)
  have hE2 : E * E = 0 := by rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
  set pPos : (DualNumber R)⸨X⸩ :=
    (DualNumber.eps : DualNumber R) • tailCutoffProj (DualNumber R) 1 hD
  let psPos : (DualNumber R)⟦X⟧ := 1 + toPowerSeriesLinearMap (DualNumber R) pPos
  have hpsPos0 : PowerSeries.constantCoeff psPos = 1 := by
    rw [map_add, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      coeff_toPowerSeriesLinearMap, coeff_eps_smul, coeff_tailCutoffProj,
      ite_eq_right (by omega), mul_zero, add_zero]
  have hpsPos_coe : (psPos : (DualNumber R)⸨X⸩) = 1 + pPos := by
    rw [PowerSeries.coe_add, PowerSeries.coe_one, coe_toPowerSeriesLinearMap_eq_integralProj]
    congr 1
    refine HahnSeries.ext (funext fun n ↦ ?_)
    rw [coeff_integralProj]
    by_cases hn : 0 ≤ n
    · rw [ite_eq_left hn]
    · rw [ite_eq_right hn, coeff_eps_smul, coeff_tailCutoffProj, ite_eq_right (by omega),
        mul_zero]
  let c0 : (DualNumber R)ˣ :=
    ⟨1 + DualNumber.eps * algebraMap R (DualNumber R) (h.coeff 0),
     1 - DualNumber.eps * algebraMap R (DualNumber R) (h.coeff 0),
     one_add_eps_mul_one_sub_eps _,
     (mul_comm _ _).trans (one_add_eps_mul_one_sub_eps _)⟩
  have hconst_val : ((constUnit c0 : (DualNumber R)⸨X⸩ˣ) : (DualNumber R)⸨X⸩) =
      1 + E * single 0 (hD.coeff 0) := by
    refine HahnSeries.ext (funext fun n ↦ ?_)
    rw [val_constUnit, coeff_add, ← eps_smul_eq_C_mul, coeff_eps_smul]
    by_cases hn : n = 0
    · subst hn; simp [c0, hD]
    · simp [coeff_single_of_ne hn, hn]
  have hprod : birkhoffDecompMulEquiv (DualNumber R)
      (mkNegNilpotentUnit pNeg hpNeg_nonneg hpNeg_nil, 1, c0, mkPosPrincipalUnit psPos hpsPos0) =
      dualNumberPerturbUnit h := by
    ext1
    rw [birkhoffDecompMulEquiv_apply, toAdd_one, singleUnit_zero, mul_one,
      Units.val_mul, Units.val_mul, val_mkNegNilpotentUnit, hconst_val,
      val_mkPosPrincipalUnit, hpsPos_coe]
    dsimp only [pNeg, pPos]
    rw [eps_smul_eq_C_mul, eps_smul_eq_C_mul]
    change (1 + E * polarProj (DualNumber R) hD) * (1 + E * single 0 (hD.coeff 0)) *
      (1 + E * tailCutoffProj (DualNumber R) 1 hD) = 1 + E * hD
    set A := polarProj (DualNumber R) hD
    set B := single (0 : ℤ) (hD.coeff 0)
    set G := tailCutoffProj (DualNumber R) 1 hD
    calc (1 + E * A) * (1 + E * B) * (1 + E * G)
        = 1 + E * (A + B + G) + (E * E) * (A * B + A * G + B * G + E * A * B * G) := by ring
      _ = 1 + E * hD := by
          rw [hE2, zero_mul, add_zero, polarProj_add_single_zero_add_tailCutoffProj_one]
  have hsymm := (birkhoffDecompMulEquiv (DualNumber R)).symm_apply_apply
    (mkNegNilpotentUnit pNeg hpNeg_nonneg hpNeg_nil, 1, c0, mkPosPrincipalUnit psPos hpsPos0)
  rw [hprod, birkhoffDecompMulEquiv_symm_apply] at hsymm
  refine ⟨?_, ?_, congrArg (fun x ↦ (x.2.2.1 : DualNumber R)) hsymm⟩
  · have hneg := congrArg (fun x ↦ ((x.1 : (DualNumber R)⸨X⸩ˣ) : (DualNumber R)⸨X⸩)) hsymm
    simpa [val_mkNegNilpotentUnit] using hneg
  · have hwn := congrArg (fun x ↦ Multiplicative.toAdd x.2.1) hsymm
    simpa [windingNumberHom_apply] using hwn

/-- Over any connected commutative ring `R`, the polar Birkhoff factor of `dualNumberPerturbUnit h`
equals `1 + ε • π_-(h)`. -/
@[simp, grind =]
theorem val_birkhoffNeg_dualNumberPerturbUnit (h : R⸨X⸩) :
    (((birkhoffNeg (dualNumberPerturbUnit h) : negNilpotentUnits (DualNumber R)) :
        (DualNumber R)⸨X⸩ˣ) : (DualNumber R)⸨X⸩) =
      1 + (DualNumber.eps : DualNumber R) •
        polarProj (DualNumber R) (HahnSeries.mapRingHom (algebraMap R (DualNumber R)) h) :=
  (birkhoff_dualNumberPerturbUnit_aux h).1

/-- Over any connected commutative ring `R`, `dualNumberPerturbUnit h` has winding number `0`. -/
@[simp, grind =]
theorem windingNumber_dualNumberPerturbUnit (h : R⸨X⸩) :
    windingNumber (dualNumberPerturbUnit h) = 0 :=
  (birkhoff_dualNumberPerturbUnit_aux h).2.1

/-- Over any connected commutative ring `R`, the constant Birkhoff factor of
`dualNumberPerturbUnit h` evaluates to `1 + ε * [X^0] h`. -/
@[simp, grind =]
theorem val_birkhoffConst_dualNumberPerturbUnit (h : R⸨X⸩) :
    ((birkhoffConst (dualNumberPerturbUnit h) : (DualNumber R)ˣ) : DualNumber R) =
      1 + DualNumber.eps * algebraMap R (DualNumber R) (h.coeff 0) :=
  (birkhoff_dualNumberPerturbUnit_aux h).2.2

end DualBirkhoff

/-- Concrete `[Nontrivial]` witness over `ℚ`: `∂_tame(X, 2) = 2⁻¹ ≠ 1` in `ℚˣ`. -/
theorem laurentTameSymbol_rat_ne_one :
    laurentTameSymbol (singleUnit ℚ 1) (constUnit (Units.mk0 (2 : ℚ) (by norm_num))) ≠ 1 := by
  rw [laurentTameSymbol_singleUnit_constUnit]
  intro h
  have hval := congrArg (fun u : ℚˣ ↦ (u : ℚ)) h
  norm_num at hval

/-! ### Functoriality and Formal Coordinate Action on Birkhoff Factors -/

section BirkhoffTransport

/-- Base-change of `negNilpotentUnits` along any ring homomorphism `ρ : R →+* S`. -/
theorem map_mem_negNilpotentUnits {R S : Type*} [CommRing R] [CommRing S] (ρ : R →+* S)
    (u : negNilpotentUnits R) :
    Units.map (HahnSeries.mapRingHom ρ).toMonoidHom (u : R⸨X⸩ˣ) ∈ negNilpotentUnits S := by
  obtain ⟨hnonneg, hnil⟩ := mem_negNilpotentUnits_iff.mp u.2
  rw [mem_negNilpotentUnits_iff]
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · change (HahnSeries.mapRingHom ρ ((u : R⸨X⸩ˣ) : R⸨X⸩) - 1).coeff m = 0
    rw [← map_one (HahnSeries.mapRingHom ρ), ← map_sub, HahnSeries.coeff_mapRingHom,
      hnonneg m hm, map_zero]
  · change IsNilpotent ((HahnSeries.mapRingHom ρ ((u : R⸨X⸩ˣ) : R⸨X⸩)).coeff m)
    rw [HahnSeries.coeff_mapRingHom]
    exact (hnil m hm).map ρ

/-- Base-change of `posPrincipalUnits` along any ring homomorphism `ρ : R →+* S`. -/
theorem map_mem_posPrincipalUnits {R S : Type*} [CommRing R] [CommRing S] (ρ : R →+* S)
    (u : posPrincipalUnits R) :
    Units.map (HahnSeries.mapRingHom ρ).toMonoidHom (u : R⸨X⸩ˣ) ∈ posPrincipalUnits S := by
  obtain ⟨hneg, h0⟩ := mem_posPrincipalUnits_iff.mp u.2
  rw [mem_posPrincipalUnits_iff]
  refine ⟨fun m hm ↦ ?_, ?_⟩
  · change (HahnSeries.mapRingHom ρ ((u : R⸨X⸩ˣ) : R⸨X⸩)).coeff m = 0
    rw [HahnSeries.coeff_mapRingHom, hneg m hm, map_zero]
  · change (HahnSeries.mapRingHom ρ ((u : R⸨X⸩ˣ) : R⸨X⸩)).coeff 0 = 1
    rw [HahnSeries.coeff_mapRingHom, h0, map_one]

/-- Compatibility of all four Birkhoff factors with base-change along `ρ : R →+* S` between
commutative rings with connected prime spectra. -/
theorem birkhoff_mapRingHom {R S : Type*} [CommRing R] [ConnectedSpace (PrimeSpectrum R)]
    [CommRing S] [ConnectedSpace (PrimeSpectrum S)] (ρ : R →+* S) (f : R⸨X⸩ˣ) :
    let fS := Units.map (HahnSeries.mapRingHom ρ).toMonoidHom f
    (birkhoffNeg fS : S⸨X⸩ˣ) =
        Units.map (HahnSeries.mapRingHom ρ).toMonoidHom (birkhoffNeg f : R⸨X⸩ˣ) ∧
      windingNumber fS = windingNumber f ∧
      birkhoffConst fS = Units.map ρ.toMonoidHom (birkhoffConst f) ∧
      (birkhoffPos fS : S⸨X⸩ˣ) =
        Units.map (HahnSeries.mapRingHom ρ).toMonoidHom (birkhoffPos f : R⸨X⸩ˣ) := by
  intro fS
  let uNeg : negNilpotentUnits S :=
    ⟨Units.map (HahnSeries.mapRingHom ρ).toMonoidHom (birkhoffNeg f : R⸨X⸩ˣ),
      map_mem_negNilpotentUnits ρ (birkhoffNeg f)⟩
  let uPos : posPrincipalUnits S :=
    ⟨Units.map (HahnSeries.mapRingHom ρ).toMonoidHom (birkhoffPos f : R⸨X⸩ˣ),
      map_mem_posPrincipalUnits ρ (birkhoffPos f)⟩
  have hsingle (n : ℤ) :
      Units.map (HahnSeries.mapRingHom ρ).toMonoidHom (singleUnit R n) = singleUnit S n := by
    ext1; refine HahnSeries.ext (funext fun m ↦ ?_)
    rw [Units.coe_map, val_singleUnit, val_singleUnit]
    change (HahnSeries.mapRingHom ρ (single n 1)).coeff m = (single n (1 : S)).coeff m
    rw [HahnSeries.coeff_mapRingHom]
    by_cases hmn : m = n <;> simp [hmn]
  have hconst (c : Rˣ) :
      Units.map (HahnSeries.mapRingHom ρ).toMonoidHom (constUnit c) =
        constUnit (Units.map ρ.toMonoidHom c) := by
    ext1; refine HahnSeries.ext (funext fun m ↦ ?_)
    rw [Units.coe_map, val_constUnit, val_constUnit]
    change (HahnSeries.mapRingHom ρ (single 0 (c : R))).coeff m = (single 0 (ρ (c : R))).coeff m
    rw [HahnSeries.coeff_mapRingHom]
    by_cases hm0 : m = 0 <;> simp [hm0]
  have hfac : birkhoffDecompMulEquiv S
      (uNeg, Multiplicative.ofAdd (windingNumber f),
        Units.map ρ.toMonoidHom (birkhoffConst f), uPos) = fS := by
    rw [birkhoffDecompMulEquiv_apply, toAdd_ofAdd]
    change uNeg.1 * singleUnit S (windingNumber f) *
      constUnit (Units.map ρ.toMonoidHom (birkhoffConst f)) * uPos.1 = fS
    rw [← hsingle, ← hconst]
    dsimp only [uNeg, uPos, fS]
    rw [← map_mul, ← map_mul, ← map_mul, birkhoff_factorization]
  have hsymm := (birkhoffDecompMulEquiv S).symm_apply_apply
    (uNeg, Multiplicative.ofAdd (windingNumber f),
      Units.map ρ.toMonoidHom (birkhoffConst f), uPos)
  rw [hfac, birkhoffDecompMulEquiv_symm_apply] at hsymm
  refine ⟨congrArg (fun x ↦ (x.1 : S⸨X⸩ˣ)) hsymm, ?_,
    congrArg (fun x ↦ x.2.2.1) hsymm, congrArg (fun x ↦ (x.2.2.2 : S⸨X⸩ˣ)) hsymm⟩
  simpa [windingNumberHom_apply] using congrArg (fun x ↦ Multiplicative.toAdd x.2.1) hsymm

/-- Base-change naturality of `dlog` along any ring homomorphism `ρ : R →+* S`. -/
theorem mapRingHom_dlog {R S : Type*} [CommRing R] [CommRing S] (ρ : R →+* S) (u : R⸨X⸩ˣ) :
    HahnSeries.mapRingHom ρ (dlog u) =
      dlog (Units.map (HahnSeries.mapRingHom ρ).toMonoidHom u) := by
  have hder (x : R⸨X⸩) :
      HahnSeries.mapRingHom ρ (derivative R x) = derivative S (HahnSeries.mapRingHom ρ x) := by
    refine HahnSeries.ext (funext fun n ↦ ?_)
    rw [HahnSeries.coeff_mapRingHom, coeff_derivative, coeff_derivative,
      HahnSeries.coeff_mapRingHom, map_zsmul]
  have hinv : ((Units.map (HahnSeries.mapRingHom ρ).toMonoidHom u)⁻¹ : S⸨X⸩ˣ) =
      Units.map (HahnSeries.mapRingHom ρ).toMonoidHom u⁻¹ := (map_inv _ u).symm
  rw [dlog_def, dlog_def, map_mul, hder, hinv]; rfl

/-- Formal coordinate substitutions preserve `posPrincipalUnits R`. -/
theorem map_laurentSubst_mem_posPrincipalUnits {R : Type*} [CommRing R]
    (φ : TauCeti.FormalCoordinate R) (u : posPrincipalUnits R) :
    Units.map φ.laurentSubstAlgEquiv.toRingEquiv.toMonoidHom (u : R⸨X⸩ˣ) ∈ posPrincipalUnits R := by
  obtain ⟨g, hg0, hgu⟩ := mem_posPrincipalUnits_iff_exists_powerSeries.mp u.2
  refine mem_posPrincipalUnits_iff_exists_powerSeries.mpr ⟨φ.substAlgEquiv g, ?_, ?_⟩
  · rw [TauCeti.FormalCoordinate.substAlgEquiv_apply, PowerSeries.constantCoeff_eq,
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero φ.constantCoeff_toPowerSeries,
      Algebra.algebraMap_self_apply]
    exact hg0
  · rw [Units.coe_map]
    change ((φ.substAlgEquiv g : R⟦X⟧) : R⸨X⸩) = φ.laurentSubstAlgEquiv ((u : R⸨X⸩ˣ) : R⸨X⸩)
    rw [← hgu, TauCeti.FormalCoordinate.laurentSubstAlgEquiv_coe]

/-- Formal coordinate substitutions fix constant units `constUnit c`. -/
theorem units_map_laurentSubst_constUnit {R : Type*} [CommRing R]
    (φ : TauCeti.FormalCoordinate R) (c : Rˣ) :
    Units.map φ.laurentSubstAlgEquiv.toRingEquiv.toMonoidHom (constUnit c) = constUnit c := by
  ext1; rw [Units.coe_map]
  change φ.laurentSubstAlgEquiv (constUnit c : R⸨X⸩) = (constUnit c : R⸨X⸩)
  rw [constUnit_eq_map_algebraMap]
  exact φ.laurentSubstAlgEquiv.commutes (c : R)

/-- Birkhoff decomposition of `σ_φ(X)` into `X * c_φ * u_φ` with `u_φ ∈ posPrincipalUnits R`. -/
theorem exists_posPrincipalUnit_laurentSubst_singleUnit_one {R : Type*} [CommRing R]
    (φ : TauCeti.FormalCoordinate R) :
    ∃ uφ : posPrincipalUnits R,
      Units.map φ.laurentSubstAlgEquiv.toRingEquiv.toMonoidHom (singleUnit R 1) =
        singleUnit R 1 * constUnit φ.linearCoeff * (uφ : R⸨X⸩ˣ) := by
  obtain ⟨uφ, huφ⟩ := φ.exists_posPrincipalUnit_isUnit_coe_toPowerSeries
  refine ⟨uφ, ?_⟩
  rw [← huφ]
  ext1
  rw [Units.coe_map, val_singleUnit, IsUnit.unit_spec]
  exact φ.laurentSubstAlgEquiv_single_one

end BirkhoffTransport

end LaurentSeries

/-! ### Nilpotent Exponential Unit Lemmas (`TauCeti.nilpotentExpUnit`) -/

namespace TauCeti

section RingRat

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- Cutoff-independent finite series formula for `TauCeti.nilpotentExpUnit`: whenever `x ^ M = 0`,
`(nilpotentExpUnit hx : A) = ∑ m ∈ Finset.range M, (m ! : ℚ)⁻¹ • x ^ m`. -/
theorem nilpotentExpUnit_eq_sum {x : A} (hx : IsNilpotent x) {M : ℕ} (hM : x ^ M = 0) :
    (nilpotentExpUnit hx : A) = ∑ m ∈ Finset.range M, (Nat.factorial m : ℚ)⁻¹ • x ^ m := by
  rw [coe_nilpotentExpUnit, IsNilpotent.exp_eq_sum hM]

/-- `nilpotentExpUnit` sends `0` to the identity unit `1`. -/
@[simp, grind =]
theorem nilpotentExpUnit_zero : nilpotentExpUnit (IsNilpotent.zero : IsNilpotent (0 : A)) = 1 :=
  Units.ext <| by rw [coe_nilpotentExpUnit, IsNilpotent.exp_zero, Units.val_one]

/-- Exponential homomorphism law `exp(x + y) = exp(x) * exp(y)` for commuting nilpotent elements in
a `ℚ`-algebra. -/
theorem nilpotentExpUnit_add_of_commute {x y : A} (hxy : Commute x y) (hx : IsNilpotent x)
    (hy : IsNilpotent y) :
    nilpotentExpUnit (hxy.isNilpotent_add hx hy) = nilpotentExpUnit hx * nilpotentExpUnit hy :=
  Units.ext <| by
    simp only [Units.val_mul, coe_nilpotentExpUnit]
    exact IsNilpotent.exp_add_of_commute hxy hx hy

/-- `nilpotentExpUnit` sends `-x` to the inverse unit `(nilpotentExpUnit hx)⁻¹`. -/
@[simp, grind =]
theorem nilpotentExpUnit_neg {x : A} (hx : IsNilpotent x) :
    nilpotentExpUnit hx.neg = (nilpotentExpUnit hx)⁻¹ :=
  Units.ext <| by simp only [coe_nilpotentExpUnit, coe_inv_nilpotentExpUnit]

/-- Base-change naturality of `nilpotentExpUnit` along any ring homomorphism `ρ : A →+* B` between
`ℚ`-algebras. -/
theorem nilpotentExpUnit_map {B : Type*} [Ring B] [Algebra ℚ B] (ρ : A →+* B)
    {x : A} (hx : IsNilpotent x) :
    Units.map ρ.toMonoidHom (nilpotentExpUnit hx) = nilpotentExpUnit (hx.map ρ) :=
  Units.ext <| by
    simp only [Units.coe_map, coe_nilpotentExpUnit]
    exact IsNilpotent.map_exp hx ρ

/-- Proof-irrelevance congruence for `nilpotentExpUnit`. -/
theorem nilpotentExpUnit_congr {x y : A} (hxy : x = y) (hx : IsNilpotent x) (hy : IsNilpotent y) :
    nilpotentExpUnit hx = nilpotentExpUnit hy := by subst hxy; rfl

/-- Integer powers of `nilpotentExpUnit hx` equal `nilpotentExpUnit (hx.smul n)`. -/
theorem nilpotentExpUnit_zpow {x : A} (hx : IsNilpotent x) (n : ℤ) :
    nilpotentExpUnit hx ^ n = nilpotentExpUnit (hx.smul n) := by
  have hz := (expSMulHom ℤ hx).map_zpow (Multiplicative.ofAdd (1 : ℤ)) n
  rw [expSMulHom_ofAdd_one, ← ofAdd_zsmul, zsmul_one, expSMulHom_apply, toAdd_ofAdd] at hz
  exact hz.symm

end RingRat

/-- Commutative `ℚ`-algebra specialization of `nilpotentExpUnit_add_of_commute`. -/
theorem nilpotentExpUnit_add {A : Type*} [CommRing A] [Algebra ℚ A] {x y : A}
    (hx : IsNilpotent x) (hy : IsNilpotent y) :
    nilpotentExpUnit ((Commute.all x y).isNilpotent_add hx hy) =
      nilpotentExpUnit hx * nilpotentExpUnit hy :=
  nilpotentExpUnit_add_of_commute (Commute.all x y) hx hy

end TauCeti

namespace LaurentSeries

/-- Over any commutative `ℚ`-algebra `R`, `dlog (TauCeti.nilpotentExpUnit hW) = derivative R W`. -/
theorem dlog_nilpotentExpUnit {R : Type*} [CommRing R] [Algebra ℚ R] {W : R⸨X⸩}
    (hW : IsNilpotent W) :
    dlog (TauCeti.nilpotentExpUnit hW) = derivative R W := by
  have ⟨M, hM⟩ := hW
  have hM1 : W ^ (M + 1) = 0 := pow_eq_zero_of_le (by omega) hM
  have hlhs := @TauCeti.nilpotentExpUnit_eq_sum R⸨X⸩ _ _ _ hW _ hM1
  have hrhs := @TauCeti.nilpotentExpUnit_eq_sum R⸨X⸩ _ _ _ hW _ hM
  have hder : derivative R ((TauCeti.nilpotentExpUnit hW : R⸨X⸩ˣ) : R⸨X⸩) =
      derivative R W * (TauCeti.nilpotentExpUnit hW : R⸨X⸩) := by
    conv_lhs => rw [hlhs]
    conv_rhs => rw [hrhs]
    rw [Finset.sum_range_succ', map_add, map_sum]
    have h0 : derivative R
        (@HSMul.hSMul ℚ R⸨X⸩ R⸨X⸩ (@instHSMul ℚ R⸨X⸩ Algebra.toSMul)
          (Nat.factorial 0 : ℚ)⁻¹ (W ^ 0)) = 0 := by
      change derivative R (algebraMap ℚ R⸨X⸩ (Nat.factorial 0 : ℚ)⁻¹ * W ^ 0) = 0
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, map_one, _root_.pow_zero, mul_one]
      rw [← TauCeti.laurentSeriesDerivation_apply, Derivation.map_one_eq_zero]
    rw [h0, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    change derivative R (algebraMap ℚ R⸨X⸩ (Nat.factorial (m + 1) : ℚ)⁻¹ * W ^ (m + 1)) =
      derivative R W * (algebraMap ℚ R⸨X⸩ (Nat.factorial m : ℚ)⁻¹ * W ^ m)
    rw [derivative_mul]
    have hconst : derivative R (algebraMap ℚ R⸨X⸩ (Nat.factorial (m + 1) : ℚ)⁻¹) = 0 := by
      rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
        HahnSeries.C_apply, derivative_apply, hasseDeriv_single]; simp
    have hpow : derivative R (W ^ (m + 1)) = (m + 1) • (W ^ m * derivative R W) := by
      simpa only [TauCeti.laurentSeriesDerivation_apply, smul_eq_mul, Nat.add_sub_cancel] using
        (TauCeti.laurentSeriesDerivation R).leibniz_pow W (m + 1)
    rw [hconst, zero_mul, zero_add, hpow, nsmul_eq_mul]
    have hnat : ((m + 1 : ℕ) : R⸨X⸩) = algebraMap ℚ R⸨X⸩ (m + 1 : ℕ) := by simp
    have hrat : ((Nat.factorial (m + 1) : ℚ)⁻¹ * (m + 1 : ℕ) : ℚ) = (Nat.factorial m : ℚ)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev, inv_mul_cancel_right₀
        (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))]
    calc algebraMap ℚ R⸨X⸩ (Nat.factorial (m + 1) : ℚ)⁻¹ * (↑(m + 1) * (W ^ m * derivative R W))
        = (algebraMap ℚ R⸨X⸩ (Nat.factorial (m + 1) : ℚ)⁻¹ * algebraMap ℚ R⸨X⸩ (m + 1 : ℕ)) *
            (W ^ m * derivative R W) := by rw [hnat]; ring
      _ = algebraMap ℚ R⸨X⸩ (Nat.factorial m : ℚ)⁻¹ * (W ^ m * derivative R W) := by
          rw [← map_mul, hrat]
      _ = derivative R W * (algebraMap ℚ R⸨X⸩ (Nat.factorial m : ℚ)⁻¹ * W ^ m) := by ring
  rw [dlog_def, hder, mul_assoc, Units.mul_inv, mul_one]

end LaurentSeries
