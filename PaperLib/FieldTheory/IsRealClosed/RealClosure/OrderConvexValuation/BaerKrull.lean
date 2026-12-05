module

public import PaperLib.FieldTheory.RealClosure.OrderConvexValuation.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.LaurentSeries

import PaperLib.FieldTheory.IsRealClosed.Basic
import TauCeti.Algebra.Group.ElementaryTwoQuotient.FreeModule
import TauCeti.Algebra.Module.ZMod.Dual
import TauCeti.Algebra.Module.ZMod.Extend
import TauCeti.Data.ZMod.IntUnitsPower

/-!
# The Baer–Krull Theorem for Compatible Orderings of Valued Fields

This module proves the Baer–Krull representation theorem classifying orderings of a field `F`
compatible with a valuation subring `V : ValuationSubring F`, together with its concrete
instantiations on the formal Laurent series fields `ℝ⸨X⸩` and `ℂ⸨X⸩`:

1. **Compatible orderings and residue reduction**:
   `PaperLib.OrderConvexValuation.compatibleOrderings`
   (`mem_compatibleOrderings_iff_isOrderConvex`, `ofLinearOrder_mem_compatibleOrderings_iff`),
   `PaperLib.OrderConvexValuation.residueOrdering` (`unit_mem_iff_residue_mem`,
   `isSemireal_residueField_of_nonempty`).
2. **Baer–Krull character and fiber equivalence**: the Baer–Krull subgroup
   `PaperLib.OrderConvexValuation.baerKrullSubgroup`, unit image subgroup
   `PaperLib.OrderConvexValuation.baerKrullUnitSubgroup`, Baer–Krull character
   `PaperLib.OrderConvexValuation.baerKrullChar` (`baerKrullChar_injective`), residue-sign
   homomorphism `PaperLib.OrderConvexValuation.residueSignHom`, canonical fiber equivalence
   `PaperLib.OrderConvexValuation.baerKrullFiberEquiv`, noncanonical value-group square dual
   bijection `PaperLib.OrderConvexValuation.nonempty_fiber_equiv_valueGroupSquareDual`,
   surjectivity of residue reduction `PaperLib.OrderConvexValuation.residueOrdering_surjective`,
   semireality criterion
   `PaperLib.OrderConvexValuation.compatibleOrderings_nonempty_iff_isSemireal`, and exact fiber
   cardinality `PaperLib.OrderConvexValuation.natCard_fiber_residueOrdering`.
3. **Laurent series witnesses**:
   `PaperLib.OrderConvexValuation.LaurentSeries.powerSeriesValuationSubring`,
   `PaperLib.OrderConvexValuation.LaurentSeries.natCard_compatibleOrderings_real`, and
   `compatibleOrderings_powerSeriesValuationSubring_complex_eq_empty` (in
   `PaperLib.OrderConvexValuation.LaurentSeries`).

## Main definitions

- `PaperLib.OrderConvexValuation.compatibleOrderings`
- `PaperLib.OrderConvexValuation.residueOrdering`
- `PaperLib.OrderConvexValuation.baerKrullSubgroup`
- `PaperLib.OrderConvexValuation.baerKrullUnitSubgroup`
- `PaperLib.OrderConvexValuation.baerKrullChar`
- `PaperLib.OrderConvexValuation.residueSignHom`
- `PaperLib.OrderConvexValuation.baerKrullFiberEquiv`
- `PaperLib.OrderConvexValuation.LaurentSeries.powerSeriesValuationSubring`

## Main results

- `PaperLib.OrderConvexValuation.mem_compatibleOrderings_iff_isOrderConvex`
- `PaperLib.OrderConvexValuation.ofLinearOrder_mem_compatibleOrderings_iff`
- `PaperLib.OrderConvexValuation.unit_mem_iff_residue_mem`
- `PaperLib.OrderConvexValuation.isSemireal_residueField_of_nonempty`
- `PaperLib.OrderConvexValuation.sq_eq_one_baerKrullQuotient`
- `PaperLib.OrderConvexValuation.baerKrullChar_injective`
- `PaperLib.OrderConvexValuation.residueOrdering_prod_baerKrullChar_injective`
- `PaperLib.OrderConvexValuation.isSquare_residue_of_mem_unitGroup_inter_baerKrullSubgroup`
- `PaperLib.OrderConvexValuation.nonempty_fiber_equiv_valueGroupSquareDual`
- `PaperLib.OrderConvexValuation.residueOrdering_surjective`
- `PaperLib.OrderConvexValuation.compatibleOrderings_nonempty_iff_isSemireal`
- `PaperLib.OrderConvexValuation.natCard_fiber_residueOrdering`
- `PaperLib.OrderConvexValuation.LaurentSeries.natCard_compatibleOrderings_real`
- `compatibleOrderings_powerSeriesValuationSubring_complex_eq_empty`
  (in `PaperLib.OrderConvexValuation.LaurentSeries`)

## References

- A. J. Engler and A. Prestel, *Valued Fields*, Springer Monographs in Mathematics, Springer,
  Berlin, 2005, §2.2.
- T. Y. Lam, *Introduction to Quadratic Forms over Fields*, Graduate Studies in Mathematics,
  vol. 67, American Mathematical Society, Providence, RI, 2005, Ch. VIII.
- A. Prestel and C. N. Delzell, *Positive Polynomials: From Hilbert's 17th Problem to Real
  Algebra*, Springer Monographs in Mathematics, Springer, Berlin, 2001, Ch. 2.
-/

public section

open scoped LaurentSeries PowerSeries
open ValuationSubring (IsOrderConvex isOrderConvex_iff_one_add_pos_maximalIdeal
  mem_principalUnitGroup_iff mem_unitGroup_iff)
open LaurentSeries (val_le_one_iff_eq_coe valuation_def valuation_surjective)

namespace PaperLib.OrderConvexValuation

section BaerKrull
section GeneralHelpers
private lemma unitsInt_eq_iff {a b : ℤˣ} : a = b ↔ (a = 1 ↔ b = 1) := by
  revert a b; decide

private theorem nonempty_extension_equiv_quotientDual {G H : Type*} [CommGroup G] [CommGroup H]
    (hG : ∀ g : G, g ^ 2 = 1) (W : Subgroup G) (f : G →* H) (hf : Function.Surjective f)
    (hker : f.ker = W) (χ₀ : W →* ℤˣ) :
    Nonempty ({χ : G →* ℤˣ // χ.comp W.subtype = χ₀} ≃ (H →* ℤˣ)) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨ψ, hψ⟩ := AddMonoidHom.exists_comp_eq_of_injective (p := 2)
    (fun x : Additive G ↦ Additive.toMul.injective
      (by simpa [toMul_nsmul] using hG (Additive.toMul x)))
    (f := W.subtype.toAdditive) W.subtype_injective χ₀.toAdditive
  let χ_base : G →* ℤˣ := MonoidHom.toAdditive.symm ψ
  have hbase : ∀ w : W, χ_base w.1 = χ₀ w := fun w ↦ DFunLike.congr_fun hψ (Additive.ofMul w)
  let qEquiv : (G ⧸ f.ker) ≃* H := QuotientGroup.quotientKerEquivOfSurjective f hf
  have hsymm : ∀ g : G, qEquiv.symm (f g) = QuotientGroup.mk g := fun g ↦
    qEquiv.injective (qEquiv.apply_symm_apply (f g))
  have hker_tw : ∀ χ : {χ : G →* ℤˣ // χ.comp W.subtype = χ₀}, f.ker ≤ (χ.1 * χ_base⁻¹).ker :=
    fun χ w hw ↦ by
      have hwW : w ∈ W := hker ▸ hw
      have hw1 : χ.1 w = χ₀ ⟨w, hwW⟩ := DFunLike.congr_fun χ.2 ⟨w, hwW⟩
      simp [MonoidHom.mem_ker, hw1, hbase ⟨w, hwW⟩]
  let bwd : (H →* ℤˣ) → {χ : G →* ℤˣ // χ.comp W.subtype = χ₀} := fun ψ ↦
    ⟨(ψ.comp f) * χ_base, by
      ext w; have hfw : f w.1 = 1 := MonoidHom.mem_ker.mp (hker.symm ▸ w.2)
      exact congrArg Units.val (show ψ (f w.1) * χ_base w.1 = χ₀ w by
        rw [hfw, map_one, one_mul, hbase w])⟩
  exact ⟨{
    toFun := fun χ ↦ (QuotientGroup.lift f.ker (χ.1 * χ_base⁻¹) (hker_tw χ)).comp
      qEquiv.symm.toMonoidHom
    invFun := bwd
    left_inv := fun χ ↦ Subtype.ext <| MonoidHom.ext fun g ↦ by
      change QuotientGroup.lift f.ker (χ.1 * χ_base⁻¹) (hker_tw χ) (qEquiv.symm (f g)) *
        χ_base g = χ.1 g
      rw [hsymm, QuotientGroup.lift_mk]; exact inv_mul_cancel_right (χ.1 g) (χ_base g)
    right_inv := fun ψ ↦ MonoidHom.ext fun y ↦ by
      obtain ⟨g, rfl⟩ := hf y
      change QuotientGroup.lift f.ker ((bwd ψ).1 * χ_base⁻¹) (hker_tw (bwd ψ))
        (qEquiv.symm (f g)) = ψ (f g)
      rw [hsymm, QuotientGroup.lift_mk]; exact mul_inv_cancel_right (ψ (f g)) (χ_base g) }⟩
end GeneralHelpers

variable {F : Type*} [Field F] (V : ValuationSubring F)

/-- The set `Sper_V(F)` of ring orderings `O ∈ Sper(F)` compatible with `V` (`1 + 𝔪_V ⊆ O`). -/
def compatibleOrderings : Set (RealSpectrum F) :=
  {O : RealSpectrum F | ∀ m ∈ IsLocalRing.maximalIdeal V, (1 : F) + (m : F) ∈ O}

/-- Definitional characterization of `PaperLib.OrderConvexValuation.compatibleOrderings`. -/
theorem compatibleOrderings_def : compatibleOrderings V =
    {O : RealSpectrum F | ∀ m ∈ IsLocalRing.maximalIdeal V, (1 : F) + (m : F) ∈ O} := by rfl

variable {V} in
/-- Membership criterion for `PaperLib.OrderConvexValuation.compatibleOrderings`: `1 + m ∈ O`
for all `m ∈ 𝔪_V`. -/
@[grind =] theorem mem_compatibleOrderings_iff {O : RealSpectrum F} :
    O ∈ compatibleOrderings V ↔
      ∀ m ∈ IsLocalRing.maximalIdeal V, (1 : F) + (m : F) ∈ O := .rfl

variable {V} in
/-- `O ∈ compatibleOrderings V` iff `V` is order-convex with respect to `O.linearOrder`. -/
theorem mem_compatibleOrderings_iff_isOrderConvex {O : RealSpectrum F} :
    O ∈ compatibleOrderings V ↔ @IsOrderConvex F _ O.linearOrder V := by
  let _ := O.linearOrder; have _ := O.isStrictOrderedRing
  rw [isOrderConvex_iff_one_add_pos_maximalIdeal, mem_compatibleOrderings_iff]
  refine forall₂_congr fun m hm ↦ (Iff.trans ?_ O.linearOrder_pos_iff.symm)
  refine ⟨fun hmem ↦ ⟨hmem, fun hzero ↦ ?_⟩, fun h ↦ h.1⟩
  have hm_eq : m = -1 := Subtype.ext (show (m : F) = -1 by linear_combination hzero)
  exact (IsLocalRing.mem_maximalIdeal (-1 : V)).mp (hm_eq ▸ hm) isUnit_one.neg

/-- Under a fixed compatible linear order on `F`, `RealSpectrum.ofLinearOrder F` belongs to
`compatibleOrderings V` if and only if `V.IsOrderConvex`. -/
theorem ofLinearOrder_mem_compatibleOrderings_iff [LinearOrder F] [IsStrictOrderedRing F] :
    RealSpectrum.ofLinearOrder F ∈ compatibleOrderings V ↔ V.IsOrderConvex := by
  rw [mem_compatibleOrderings_iff_isOrderConvex]
  have hord : (RealSpectrum.ofLinearOrder F).linearOrder = ‹LinearOrder F› :=
    LinearOrder.toPartialOrder_injective <| by
      ext x y
      exact ((RealSpectrum.ofLinearOrder F).linearOrder_le_iff).trans
        (RealSpectrum.mem_ofLinearOrder_iff.trans sub_nonneg)
  rw [hord]

/-- The residue reduction map `ρ_V : Sper_V(F) → Sper(κ_V)` sending `O ↦ π_V(O ∩ V)`. -/
noncomputable def residueOrdering (O : compatibleOrderings V) :
    RealSpectrum (IsLocalRing.ResidueField V) :=
  let _ := O.1.linearOrder; have _ := O.1.isStrictOrderedRing
  (mem_compatibleOrderings_iff_isOrderConvex.mp O.2).residueRealSpectrum

/-- Carrier formula for `residueOrdering V O` as the residue image of `O ∩ V`. -/
theorem residueOrdering_def (O : compatibleOrderings V) :
    (residueOrdering V O : Set (IsLocalRing.ResidueField V)) =
      {z | ∃ u : V, (u : F) ∈ O.1 ∧ IsLocalRing.residue V u = z} := by
  ext z; change (∃ u : V, O.1.linearOrder.le 0 (u : F) ∧ IsLocalRing.residue V u = z) ↔ _
  simp only [RealSpectrum.linearOrder_nonneg_iff, Set.mem_ofPred_eq]

/-- Membership criterion for `residueOrdering V O`. -/
@[grind =] theorem mem_residueOrdering_iff (O : compatibleOrderings V)
    {z : IsLocalRing.ResidueField V} :
    z ∈ residueOrdering V O ↔ ∃ u : V, (u : F) ∈ O.1 ∧ IsLocalRing.residue V u = z := by
  change z ∈ (residueOrdering V O : Set (IsLocalRing.ResidueField V)) ↔ _; rw [residueOrdering_def]
  rfl

/-- For a unit `u ∈ Vˣ`, `u ∈ O` holds if and only if `π_V(u) ∈ ρ_V(O)`. -/
theorem unit_mem_iff_residue_mem (O : compatibleOrderings V) (u : Vˣ) :
    ((u : V) : F) ∈ O.1 ↔ IsLocalRing.residue V (u : V) ∈ residueOrdering V O := by
  let _ := O.1.linearOrder; have _ := O.1.isStrictOrderedRing
  have hconv : @IsOrderConvex F _ O.1.linearOrder V :=
    mem_compatibleOrderings_iff_isOrderConvex.mp O.2
  refine ⟨fun hu ↦ (mem_residueOrdering_iff V O).mpr ⟨u, hu, rfl⟩, fun hres ↦ ?_⟩
  have hne0 : IsLocalRing.residue V (u : V) ≠ 0 := by
    rw [ne_eq, IsLocalRing.residue_eq_zero_iff, IsLocalRing.notMem_maximalIdeal]; exact u.isUnit
  have hpos := (hconv.residueRealSpectrum.linearOrder_pos_iff).mpr ⟨hres, hne0⟩
  exact (O.1.linearOrder_pos_iff.mp ((hconv.residue_pos_iff (u : V)).mp hpos).2).1

/-- If `compatibleOrderings V` is nonempty, then `IsLocalRing.ResidueField V` is semireal. -/
theorem isSemireal_residueField_of_nonempty (hne : (compatibleOrderings V).Nonempty) :
    IsSemireal (IsLocalRing.ResidueField V) :=
  let ⟨O, hO⟩ := hne; RealSpectrum.nonempty_iff_isSemireal.mp ⟨residueOrdering V ⟨O, hO⟩⟩

/-- The Baer–Krull subgroup `S_V = (Fˣ)² · (1 + 𝔪_V) ≤ Fˣ`. -/
noncomputable def baerKrullSubgroup : Subgroup Fˣ := Subgroup.square Fˣ ⊔ V.principalUnitGroup

/-- Definitional unfolding of `baerKrullSubgroup V` as squares join principal units. -/
theorem baerKrullSubgroup_def :
    baerKrullSubgroup V = Subgroup.square Fˣ ⊔ V.principalUnitGroup := by rfl

variable {V} in
/-- Membership criterion for `baerKrullSubgroup V` as products of squares and principal units. -/
@[grind =] theorem mem_baerKrullSubgroup_iff {u : Fˣ} :
    u ∈ baerKrullSubgroup V ↔
      ∃ y ∈ Subgroup.square Fˣ, ∃ z ∈ V.principalUnitGroup, y * z = u :=
  Subgroup.mem_sup

/-- Every element of `Fˣ ⧸ baerKrullSubgroup V` has exponent dividing `2`. -/
theorem sq_eq_one_baerKrullQuotient (x : Fˣ ⧸ baerKrullSubgroup V) : x ^ 2 = 1 := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  exact le_sup_left (a := Subgroup.square Fˣ) ⟨u, sq u⟩

/-- The image subgroup `W_V = (Vˣ · S_V) / S_V ≤ Fˣ / S_V` of `V.unitGroup`. -/
noncomputable def baerKrullUnitSubgroup : Subgroup (Fˣ ⧸ baerKrullSubgroup V) :=
  V.unitGroup.map (QuotientGroup.mk' (baerKrullSubgroup V))

/-- Definitional unfolding of `baerKrullUnitSubgroup V`. -/
theorem baerKrullUnitSubgroup_def :
    baerKrullUnitSubgroup V = V.unitGroup.map (QuotientGroup.mk' (baerKrullSubgroup V)) := by rfl

variable {V} in
/-- Membership criterion for `baerKrullUnitSubgroup V` as cosets represented by `V.unitGroup`. -/
@[grind =] theorem mem_baerKrullUnitSubgroup_iff {x : Fˣ ⧸ baerKrullSubgroup V} :
    x ∈ baerKrullUnitSubgroup V ↔
      ∃ u ∈ V.unitGroup, QuotientGroup.mk' (baerKrullSubgroup V) u = x := .rfl

private noncomputable def baerKrullToValueSquareQuotient :
    (Fˣ ⧸ baerKrullSubgroup V) →* (V.ValueGroupˣ ⧸ Subgroup.square V.ValueGroupˣ) :=
  QuotientGroup.lift (baerKrullSubgroup V)
    ((QuotientGroup.mk' (Subgroup.square V.ValueGroupˣ)).comp
      (Units.map V.valuation.toMonoidWithZeroHom.toMonoidHom)) <|
    sup_le (fun _ ⟨y, hy⟩ ↦ hy ▸ MonoidHom.mem_ker.mpr ((QuotientGroup.eq_one_iff _).mpr
        (Subgroup.mem_square.mpr ⟨_, map_mul _ y y⟩)))
      (fun u hu ↦ MonoidHom.mem_ker.mpr <| by
        simp [show Units.map V.valuation.toMonoidWithZeroHom.toMonoidHom u = 1 from
          Units.ext (V.principal_units_le_units hu)])

private theorem baerKrullToValueSquareQuotient_surjective :
    Function.Surjective (baerKrullToValueSquareQuotient V) := fun z ↦ by
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk'_surjective _ z
  obtain ⟨x, hx⟩ := V.valuation_surjective (γ : V.ValueGroup)
  exact ⟨QuotientGroup.mk (Units.mk0 x fun h0 ↦ γ.ne_zero (by simpa [h0] using hx.symm)),
    congrArg _ (Units.ext hx)⟩

private theorem ker_baerKrullToValueSquareQuotient :
    (baerKrullToValueSquareQuotient V).ker = baerKrullUnitSubgroup V := by
  let vHom : Fˣ →* V.ValueGroupˣ := Units.map V.valuation.toMonoidWithZeroHom.toMonoidHom
  let qHom : Fˣ →* (V.ValueGroupˣ ⧸ Subgroup.square V.ValueGroupˣ) :=
    (QuotientGroup.mk' (Subgroup.square V.ValueGroupˣ)).comp vHom
  ext x; obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
  change qHom u = 1 ↔ QuotientGroup.mk u ∈ baerKrullUnitSubgroup V
  rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
    Subgroup.mem_square, baerKrullUnitSubgroup, Subgroup.mem_map]
  refine ⟨fun ⟨δ, hδ⟩ ↦ ?_, fun ⟨w, hw, hwu⟩ ↦ ?_⟩
  · obtain ⟨y, hy⟩ := V.valuation_surjective (δ : V.ValueGroup)
    let uy : Fˣ := Units.mk0 y fun h0 ↦ δ.ne_zero (by simpa [h0] using hy.symm)
    have huy : vHom uy = δ := Units.ext hy
    refine ⟨u * (uy⁻¹ * uy⁻¹), congrArg Units.val (show vHom (u * (uy⁻¹ * uy⁻¹)) = 1 by
      rw [map_mul, map_mul, map_inv, hδ, huy]; group), ?_⟩
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq]
    have hmul_sq : (u * (uy⁻¹ * uy⁻¹))⁻¹ * u = uy * uy := by
      rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
    exact hmul_sq ▸ le_sup_left (a := Subgroup.square Fˣ) ⟨uy, rfl⟩
  · rw [QuotientGroup.mk'_apply] at hwu
    have hker_wu : qHom (w⁻¹ * u) = 1 :=
      show baerKrullToValueSquareQuotient V (QuotientGroup.mk (w⁻¹ * u)) = 1 by
        rw [(QuotientGroup.eq_one_iff _).mpr (QuotientGroup.eq.mp hwu), map_one]
    have hqw : qHom w = 1 := by simp [qHom, show vHom w = 1 from Units.ext hw]
    exact (QuotientGroup.eq_one_iff (vHom u)).mp <| by
      calc qHom u = qHom w * qHom (w⁻¹ * u) := by rw [← map_mul]; congr 1; group
        _ = 1 := by rw [hqw, one_mul, hker_wu]

/-- The Baer–Krull character `χ_O : Fˣ ⧸ baerKrullSubgroup V →* ℤˣ` of `O ∈ Sper_V(F)`. -/
noncomputable def baerKrullChar (O : compatibleOrderings V) :
    (Fˣ ⧸ baerKrullSubgroup V) →* ℤˣ :=
  QuotientGroup.lift (baerKrullSubgroup V) O.1.signHom <|
    sup_le (fun _ ⟨y, hu⟩ ↦ hu ▸ MonoidHom.mem_ker.mpr
        ((RealSpectrum.signHom_eq_one_iff O.1 _).mpr (O.1.mul_self_mem (y : F))))
      (fun u hu ↦ MonoidHom.mem_ker.mpr <| (RealSpectrum.signHom_eq_one_iff O.1 u).mpr <| by
        simpa using O.2 ⟨(u : F) - 1, (V.valuation_le_one_iff _).mp
          ((V.mem_principalUnitGroup_iff u).mp hu).le⟩ ((V.valuation_lt_one_iff _).mpr hu))

/-- Evaluation of `baerKrullChar V O` on a coset `QuotientGroup.mk u` equals `O.1.signHom u`. -/
theorem baerKrullChar_def (O : compatibleOrderings V) (u : Fˣ) :
    baerKrullChar V O (QuotientGroup.mk u) = O.1.signHom u := by rfl

/-- `baerKrullChar V O (QuotientGroup.mk u) = 1` if and only if `(u : F) ∈ O.1`. -/
@[simp, grind =] theorem baerKrullChar_mk_eq_one_iff (O : compatibleOrderings V) (u : Fˣ) :
    baerKrullChar V O (QuotientGroup.mk u) = 1 ↔ (u : F) ∈ O.1 :=
  RealSpectrum.signHom_eq_one_iff O.1 u

/-- `baerKrullChar V O (QuotientGroup.mk u) = -1` if and only if `-(u : F) ∈ O.1`. -/
@[simp, grind =] theorem baerKrullChar_mk_eq_neg_one_iff (O : compatibleOrderings V) (u : Fˣ) :
    baerKrullChar V O (QuotientGroup.mk u) = -1 ↔ -(u : F) ∈ O.1 := by
  have hnot : (u : F) ∉ O.1 ↔ -(u : F) ∈ O.1 := by
    simp [RealSpectrum.notMem_iff, O.1.supportIdeal.eq_bot_of_prime, u.ne_zero]
  rw [← hnot, ← baerKrullChar_mk_eq_one_iff]
  rcases Int.units_eq_one_or (baerKrullChar V O (QuotientGroup.mk u)) with h | h <;> simp [h]

/-- `baerKrullChar V` is injective on `compatibleOrderings V`. -/
theorem baerKrullChar_injective : Function.Injective (baerKrullChar V) := fun O₁ O₂ hchar ↦ by
  ext x; rcases eq_or_ne x 0 with rfl | hx0
  · exact ⟨fun _ ↦ O₂.1.asSubsemiring.zero_mem, fun _ ↦ O₁.1.asSubsemiring.zero_mem⟩
  · have heq := DFunLike.congr_fun hchar (QuotientGroup.mk (Units.mk0 x hx0))
    exact (baerKrullChar_mk_eq_one_iff V O₁ _).symm.trans
      (heq ▸ baerKrullChar_mk_eq_one_iff V O₂ _)

/-- Consequently, `O ↦ (residueOrdering V O, baerKrullChar V O)` is injective. -/
theorem residueOrdering_prod_baerKrullChar_injective :
    Function.Injective
      (fun O : compatibleOrderings V ↦ (residueOrdering V O, baerKrullChar V O)) :=
  fun _ _ h ↦ baerKrullChar_injective V (congrArg Prod.snd h)

/-- If `u ∈ V.unitGroup ∩ baerKrullSubgroup V`, then `π_V(u)` is a square in `κ_V`. -/
theorem isSquare_residue_of_mem_unitGroup_inter_baerKrullSubgroup {u : Fˣ}
    (huV : u ∈ V.unitGroup) (huS : u ∈ baerKrullSubgroup V) :
    IsSquare (IsLocalRing.residue V (V.unitGroupMulEquiv ⟨u, huV⟩ : V)) := by
  obtain ⟨y_sq, ⟨y, rfl⟩, z, hz, rfl⟩ := mem_baerKrullSubgroup_iff.mp huS
  have hz_u : z ∈ V.unitGroup := V.principal_units_le_units hz
  have hy_u : y ∈ V.unitGroup := by
    rw [mem_unitGroup_iff, ← pow_eq_one_iff_of_nonneg zero_le two_ne_zero, sq]
    simpa [mem_unitGroup_iff, map_mul, mul_assoc] using
      V.unitGroup.mul_mem huV (V.unitGroup.inv_mem hz_u)
  have hz_res1 : IsLocalRing.residue V (V.unitGroupMulEquiv ⟨z, hz_u⟩ : V) = 1 := by
    have h0 := (IsLocalRing.residue_eq_zero_iff _).mpr ((V.valuation_lt_one_iff
      ⟨(z : F) - 1, (V.valuation_le_one_iff _).mp hz.le⟩).mpr hz)
    change IsLocalRing.residue V ((V.unitGroupMulEquiv ⟨z, hz_u⟩ : V) - 1) = 0 at h0
    rwa [map_sub, map_one, sub_eq_zero] at h0
  have hmul : (V.unitGroupMulEquiv ⟨y * y * z, huV⟩ : V) = (V.unitGroupMulEquiv ⟨y, hy_u⟩ : V) *
      (V.unitGroupMulEquiv ⟨y, hy_u⟩ : V) * (V.unitGroupMulEquiv ⟨z, hz_u⟩ : V) := by
    ext; simp [mul_assoc]
  rw [hmul, map_mul, map_mul, hz_res1, mul_one]
  exact ⟨IsLocalRing.residue V (V.unitGroupMulEquiv ⟨y, hy_u⟩ : V), rfl⟩

/-- The residue-sign homomorphism `χ̄_{Ō} : W_V →* ℤˣ` on `baerKrullUnitSubgroup V` associated with
a residue ordering `O_bar : RealSpectrum (IsLocalRing.ResidueField V)`. -/
noncomputable def residueSignHom (O_bar : RealSpectrum (IsLocalRing.ResidueField V)) :
    baerKrullUnitSubgroup V →* ℤˣ :=
  let surjMap : V.unitGroup →* baerKrullUnitSubgroup V :=
    ((QuotientGroup.mk' (baerKrullSubgroup V)).comp V.unitGroup.subtype).codRestrict
      (baerKrullUnitSubgroup V) fun u ↦ ⟨u.1, u.2, rfl⟩
  have hsurj : Function.Surjective surjMap := fun ⟨_, u, hu, hux⟩ ↦ ⟨⟨u, hu⟩, Subtype.ext hux⟩
  (QuotientGroup.lift surjMap.ker (O_bar.signHom.comp V.unitGroupToResidueFieldUnits) fun u hu ↦
    MonoidHom.mem_ker.mpr <| (RealSpectrum.signHom_eq_one_iff O_bar _).mpr <|
      O_bar.mem_of_isSquare (isSquare_residue_of_mem_unitGroup_inter_baerKrullSubgroup V u.2
        ((QuotientGroup.eq_one_iff u.1).mp (congrArg Subtype.val hu)))).comp
    (QuotientGroup.quotientKerEquivOfSurjective surjMap hsurj).symm.toMonoidHom

/-- Evaluating `PaperLib.OrderConvexValuation.residueSignHom` on the coset of a unit
`u ∈ V.unitGroup` computes the residue ordering sign of the image of `u` in
`(IsLocalRing.ResidueField V)ˣ`. -/
theorem residueSignHom_mk (O_bar : RealSpectrum (IsLocalRing.ResidueField V))
    (u : Fˣ) (hu : u ∈ V.unitGroup)
    (hmem : (u : Fˣ ⧸ baerKrullSubgroup V) ∈ baerKrullUnitSubgroup V) :
    residueSignHom V O_bar ⟨(u : Fˣ ⧸ baerKrullSubgroup V), hmem⟩ =
      O_bar.signHom (V.unitGroupToResidueFieldUnits ⟨u, hu⟩) := by
  let surjMap : V.unitGroup →* baerKrullUnitSubgroup V :=
    ((QuotientGroup.mk' (baerKrullSubgroup V)).comp V.unitGroup.subtype).codRestrict
      (baerKrullUnitSubgroup V) fun v ↦ ⟨v.1, v.2, rfl⟩
  have hsurj : Function.Surjective surjMap := fun ⟨_, v, hv, hvx⟩ ↦ ⟨⟨v, hv⟩, Subtype.ext hvx⟩
  have hker : surjMap.ker ≤ (O_bar.signHom.comp V.unitGroupToResidueFieldUnits).ker :=
    fun v hv ↦ MonoidHom.mem_ker.mpr <| (RealSpectrum.signHom_eq_one_iff O_bar _).mpr <|
      O_bar.mem_of_isSquare (isSquare_residue_of_mem_unitGroup_inter_baerKrullSubgroup V v.2
        ((QuotientGroup.eq_one_iff v.1).mp (congrArg Subtype.val hv)))
  let eqv := QuotientGroup.quotientKerEquivOfSurjective surjMap hsurj
  change QuotientGroup.lift surjMap.ker (O_bar.signHom.comp V.unitGroupToResidueFieldUnits) hker
      (eqv.symm ⟨_, hmem⟩) = _
  rw [show eqv.symm ⟨_, hmem⟩ = QuotientGroup.mk ⟨u, hu⟩ from
    eqv.injective (eqv.apply_symm_apply _), QuotientGroup.lift_mk]
  rfl

/-- `residueSignHom V O_bar` equals `1` on the coset of `u ∈ V.unitGroup` iff its residue lies in
`O_bar`. -/
@[simp, grind =] theorem residueSignHom_mk_eq_one_iff
    (O_bar : RealSpectrum (IsLocalRing.ResidueField V)) (u : Fˣ) (hu : u ∈ V.unitGroup)
    (hmem : (u : Fˣ ⧸ baerKrullSubgroup V) ∈ baerKrullUnitSubgroup V) :
    residueSignHom V O_bar ⟨(u : Fˣ ⧸ baerKrullSubgroup V), hmem⟩ = 1 ↔
      IsLocalRing.residue V (V.unitGroupMulEquiv ⟨u, hu⟩ : V) ∈ O_bar := by
  rw [residueSignHom_mk V O_bar u hu hmem, RealSpectrum.signHom_eq_one_iff]; rfl

private noncomputable def extendSign (χ : (Fˣ ⧸ baerKrullSubgroup V) →* ℤˣ) : F →*₀ ℤ where
  toFun x := let _ := Classical.propDecidable (x = 0)
    if hx : x = 0 then 0 else (χ (QuotientGroup.mk (Units.mk0 x hx)) : ℤ)
  map_zero' := by simp
  map_one' := by simp [one_ne_zero, show Units.mk0 (1 : F) one_ne_zero = 1 from Units.ext rfl]
  map_mul' x y := by
    classical dsimp only
    rcases eq_or_ne x 0 with rfl | hx0; · simp
    rcases eq_or_ne y 0 with rfl | hy0; · simp
    have hxy := mul_ne_zero hx0 hy0
    simp [hx0, hy0, hxy,
      show Units.mk0 (x * y) hxy = Units.mk0 x hx0 * Units.mk0 y hy0 from Units.ext rfl]

private lemma extendSign_unit (χ : (Fˣ ⧸ baerKrullSubgroup V) →* ℤˣ) (u : Fˣ) :
    extendSign V χ (u : F) = (χ (QuotientGroup.mk u) : ℤ) := by
  simp [extendSign, u.ne_zero, show Units.mk0 (u : F) u.ne_zero = u from Units.ext rfl]

private lemma nonneg_extendSign_unit_iff (χ : (Fˣ ⧸ baerKrullSubgroup V) →* ℤˣ) (u : Fˣ) :
    0 ≤ extendSign V χ (u : F) ↔ χ (QuotientGroup.mk u) = 1 := by
  rw [extendSign_unit]; rcases Int.units_eq_one_or (χ (QuotientGroup.mk u)) with h | h <;> simp [h]

private theorem exists_compatibleOrdering_of_char
    (O_bar : RealSpectrum (IsLocalRing.ResidueField V)) (χ : (Fˣ ⧸ baerKrullSubgroup V) →* ℤˣ)
    (hχ : χ.comp (baerKrullUnitSubgroup V).subtype = residueSignHom V O_bar) :
    ∃ O : compatibleOrderings V, residueOrdering V O = O_bar ∧ baerKrullChar V O = χ := by
  let s := extendSign V χ
  have hχ_unit : ∀ (u : Fˣ) (hu : u ∈ V.unitGroup), χ (QuotientGroup.mk u) = 1 ↔
      IsLocalRing.residue V (V.unitGroupMulEquiv ⟨u, hu⟩ : V) ∈ O_bar := fun u hu ↦
    (congrArg (· = 1) (DFunLike.congr_fun hχ ⟨_, u, hu, rfl⟩)).to_iff.trans
      (residueSignHom_mk_eq_one_iff V O_bar u hu ⟨u, hu, rfl⟩)
  have hneg1_u : (-1 : Fˣ) ∈ V.unitGroup := by
    rw [mem_unitGroup_iff, Units.val_neg, Units.val_one, Valuation.map_neg]
    exact map_one _
  have hs_neg1 : s (-1 : F) = -1 := by
    change extendSign V χ ((-1 : Fˣ) : F) = -1; rw [extendSign_unit]
    rcases Int.units_eq_one_or (χ (QuotientGroup.mk (-1 : Fˣ))) with h1 | h1
    · exfalso; have hres := (hχ_unit (-1) hneg1_u).mp h1
      rw [show (V.unitGroupMulEquiv ⟨-1, hneg1_u⟩ : V) = -1 by ext; simp, map_neg, map_one] at hres
      exact O_bar.neg_one_notMem hres
    · simp [h1]
  let P : Subsemiring F :=
    { carrier := {x : F | 0 ≤ s x}, zero_mem' := by simp, one_mem' := by simp
      mul_mem' := fun {x y} hx hy ↦ by change 0 ≤ s (x * y); rw [map_mul]; exact mul_nonneg hx hy
      add_mem' := fun {x y} hx hy ↦ by
        rcases eq_or_ne x 0 with rfl | hx0; · simpa using hy
        rcases eq_or_ne y 0 with rfl | hy0; · simpa using hx
        rcases eq_or_ne (x + y) 0 with hxy0 | hxy; · simp [hxy0]
        wlog hval : V.valuation y ≤ V.valuation x generalizing x y
        · exact add_comm y x ▸ this hy hx hy0 hx0 (add_comm x y ▸ hxy) (le_of_not_ge hval)
        let ux : Fˣ := Units.mk0 x hx0; let uy : Fˣ := Units.mk0 y hy0; let uz : Fˣ := uy * ux⁻¹
        have hzV : (uz : F) ∈ V := (V.valuation_le_one_iff (y * x⁻¹)).mp
          (by rw [map_mul, map_inv₀]; exact div_le_one_of_le₀ hval zero_le)
        have hχ_z : χ (QuotientGroup.mk uz) = 1 := by
          rw [show uz = uy * ux⁻¹ from rfl, QuotientGroup.mk_mul, map_mul, QuotientGroup.mk_inv,
            map_inv, (nonneg_extendSign_unit_iff V χ uy).mp hy,
            (nonneg_extendSign_unit_iff V χ ux).mp hx, inv_one, one_mul]
        have h1z_ne0 : (1 : F) + (uz : F) ≠ 0 := fun h0 ↦ hxy <| by
          have hmul0 := congrArg (x * ·) h0; change x * (1 + y * x⁻¹) = x * 0 at hmul0
          rwa [mul_add, mul_one, mul_comm x, inv_mul_cancel_right₀ hx0, mul_zero] at hmul0
        let u1z : Fˣ := Units.mk0 (1 + (uz : F)) h1z_ne0
        have hχ_1z : χ (QuotientGroup.mk u1z) = 1 := by
          by_cases hz_max : (⟨(uz : F), hzV⟩ : V) ∈ IsLocalRing.maximalIdeal V
          · have hprin : u1z ∈ V.principalUnitGroup := by
              rw [mem_principalUnitGroup_iff]
              exact (show (u1z : F) - 1 = (uz : F) by change (1 + (uz : F)) - 1 = _; ring) ▸
                (V.valuation_lt_one_iff ⟨(uz : F), hzV⟩).mp hz_max
            have hmk1 : (QuotientGroup.mk u1z : Fˣ ⧸ baerKrullSubgroup V) = 1 :=
              (QuotientGroup.eq_one_iff u1z).mpr (le_sup_right (b := V.principalUnitGroup) hprin)
            rw [hmk1, map_one]
          · have hres_z := (hχ_unit uz ((V.valuation_eq_one_iff _).mp
              (IsLocalRing.notMem_maximalIdeal.mp hz_max))).mp hχ_z
            have hres_1z : IsLocalRing.residue V (1 + ⟨(uz : F), hzV⟩) ∈ O_bar := by
              rw [map_add, map_one]
              exact O_bar.asSubsemiring.add_mem O_bar.asSubsemiring.one_mem hres_z
            have hres_ne0 : IsLocalRing.residue V (1 + ⟨(uz : F), hzV⟩) ≠ 0 := fun h0 ↦
              O_bar.neg_one_notMem ((show IsLocalRing.residue V ⟨(uz : F), hzV⟩ = -1 by
                rw [map_add, map_one] at h0; linear_combination h0) ▸ hres_z)
            have h1z_uV : IsUnit (1 + ⟨(uz : F), hzV⟩ : V) := by
              rwa [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]
            have hu1z_ug : u1z ∈ V.unitGroup := by
              rw [mem_unitGroup_iff]
              exact (V.valuation_eq_one_iff (1 + ⟨(uz : F), hzV⟩)).mp h1z_uV
            exact (hχ_unit u1z hu1z_ug).mpr hres_1z
        have hsum_eq : x + y = (ux : F) * (u1z : F) := by
          change x + y = x * (1 + y * x⁻¹)
          rw [mul_add, mul_one, mul_comm x, inv_mul_cancel_right₀ hx0]
        change 0 ≤ s (x + y); rw [hsum_eq, map_mul]
        exact mul_nonneg hx ((nonneg_extendSign_unit_iff V χ u1z).mpr hχ_1z) }
  have hpre : P.IsPreordering :=
    { mem_of_isSquare := fun ⟨y, hy⟩ ↦ by
        subst hy; change 0 ≤ s (y * y); rw [map_mul]; exact mul_self_nonneg (s y)
      neg_one_notMem := fun h ↦ by change 0 ≤ s (-1) at h; rw [hs_neg1] at h; omega }
  have hspan : P.IsSpanning := Subsemiring.isSpanning_def.mpr fun x ↦ by
    have : s (-x) = -s x := by rw [neg_eq_neg_one_mul, map_mul, hs_neg1, neg_one_mul]
    exact (le_total 0 (s x)).imp id fun h ↦ by change 0 ≤ s (-x); omega
  let O_c : compatibleOrderings V := ⟨⟨P, hpre.isOrdering_of_isSpanning hspan⟩, fun m hm ↦ by
    have h1m : (1 : F) + (m : F) ≠ 0 := fun h0 ↦
      (IsLocalRing.mem_maximalIdeal (-1 : V)).mp
        ((Subtype.ext (show (m : F) = -1 by linear_combination h0) : m = -1) ▸ hm) isUnit_one.neg
    have hprin : Units.mk0 (1 + (m : F)) h1m ∈ V.principalUnitGroup := by
      rw [mem_principalUnitGroup_iff]; simpa using (V.valuation_lt_one_iff m).mp hm
    have hmk1 : (QuotientGroup.mk (Units.mk0 (1 + (m : F)) h1m) : Fˣ ⧸ baerKrullSubgroup V) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (le_sup_right (b := V.principalUnitGroup) hprin)
    exact (nonneg_extendSign_unit_iff V χ (Units.mk0 (1 + (m : F)) h1m)).mpr
      (by rw [hmk1, map_one])⟩
  refine ⟨O_c, ?_, MonoidHom.ext fun q ↦ by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    rw [unitsInt_eq_iff, baerKrullChar_mk_eq_one_iff]; exact nonneg_extendSign_unit_iff V χ u⟩
  ext z; obtain ⟨a, rfl⟩ : ∃ a : V, IsLocalRing.residue V a = z := Ideal.Quotient.mk_surjective z
  by_cases ha_max : a ∈ IsLocalRing.maximalIdeal V
  · rw [(IsLocalRing.residue_eq_zero_iff a).mpr ha_max]
    exact ⟨fun _ ↦ O_bar.asSubsemiring.zero_mem,
      fun _ ↦ (residueOrdering V O_c).asSubsemiring.zero_mem⟩
  · obtain ⟨v, rfl⟩ := IsLocalRing.notMem_maximalIdeal.mp ha_max
    rw [← unit_mem_iff_residue_mem V O_c v]
    let uv : Fˣ := Units.mk0 ((v : V) : F) fun h0 ↦ v.ne_zero (Subtype.ext h0)
    exact (nonneg_extendSign_unit_iff V χ uv).trans
      (hχ_unit uv ((V.valuation_eq_one_iff (v : V)).mp v.isUnit))

private theorem baerKrullChar_comp_baerKrullUnitSubgroup
    (O_bar : RealSpectrum (IsLocalRing.ResidueField V))
    (O : {O : compatibleOrderings V // residueOrdering V O = O_bar}) :
    (baerKrullChar V O.1).comp (baerKrullUnitSubgroup V).subtype = residueSignHom V O_bar :=
  MonoidHom.ext fun ⟨_, hmem⟩ ↦ by
    obtain ⟨u, hu, rfl⟩ := mem_baerKrullUnitSubgroup_iff.mp hmem
    change baerKrullChar V O.1 (QuotientGroup.mk u) =
      residueSignHom V O_bar ⟨(u : Fˣ ⧸ baerKrullSubgroup V), hmem⟩
    rw [unitsInt_eq_iff, baerKrullChar_mk_eq_one_iff,
      residueSignHom_mk_eq_one_iff V O_bar u hu hmem]
    exact (unit_mem_iff_residue_mem V O.1 (V.unitGroupMulEquiv ⟨u, hu⟩)).trans (by rw [O.2])

/-- **Baer–Krull Fiber Equivalence**: for any fixed residue ordering
`O_bar : RealSpectrum (IsLocalRing.ResidueField V)`, `baerKrullChar V` restricts to an equivalence
between `{O : compatibleOrderings V // residueOrdering V O = O_bar}` and characters
`χ : (Fˣ ⧸ baerKrullSubgroup V) →* ℤˣ` extending `residueSignHom V O_bar`. -/
noncomputable def baerKrullFiberEquiv
    (O_bar : RealSpectrum (IsLocalRing.ResidueField V)) :
    {O : compatibleOrderings V // residueOrdering V O = O_bar} ≃
      {χ : (Fˣ ⧸ baerKrullSubgroup V) →* ℤˣ //
        χ.comp (baerKrullUnitSubgroup V).subtype = residueSignHom V O_bar} :=
  Equiv.ofBijective
    (fun O ↦ ⟨baerKrullChar V O.1, baerKrullChar_comp_baerKrullUnitSubgroup V O_bar O⟩)
    ⟨fun _ _ h ↦ Subtype.ext (baerKrullChar_injective V (congrArg Subtype.val h)),
     fun χ ↦ let ⟨O, hres, hchar⟩ := exists_compatibleOrdering_of_char V O_bar χ.1 χ.2
       ⟨⟨O, hres⟩, Subtype.ext hchar⟩⟩

/-- Evaluating `baerKrullFiberEquiv V O_bar` on `O` yields the character `baerKrullChar V O.1`. -/
@[simp] theorem baerKrullFiberEquiv_apply_val (O_bar : RealSpectrum (IsLocalRing.ResidueField V))
    (O : {O : compatibleOrderings V // residueOrdering V O = O_bar}) :
    (baerKrullFiberEquiv V O_bar O).1 = baerKrullChar V O.1 := by
  rw [baerKrullFiberEquiv.eq_def]; rfl

/-- Noncanonical bijection between `{O : compatibleOrderings V // residueOrdering V O = O_bar}` and
`((V.ValueGroupˣ) ⧸ Subgroup.square (V.ValueGroupˣ)) →* ℤˣ`. -/
theorem nonempty_fiber_equiv_valueGroupSquareDual
    (O_bar : RealSpectrum (IsLocalRing.ResidueField V)) :
    Nonempty ({O : compatibleOrderings V // residueOrdering V O = O_bar} ≃
      ((V.ValueGroupˣ ⧸ Subgroup.square V.ValueGroupˣ) →* ℤˣ)) := by
  obtain ⟨eExt⟩ := @nonempty_extension_equiv_quotientDual
    (Fˣ ⧸ baerKrullSubgroup V) (V.ValueGroupˣ ⧸ Subgroup.square V.ValueGroupˣ)
    inferInstance inferInstance (sq_eq_one_baerKrullQuotient V) (baerKrullUnitSubgroup V)
    (baerKrullToValueSquareQuotient V) (baerKrullToValueSquareQuotient_surjective V)
    (ker_baerKrullToValueSquareQuotient V) (residueSignHom V O_bar)
  exact ⟨(baerKrullFiberEquiv V O_bar).trans eExt⟩

/-- `residueOrdering V : compatibleOrderings V → RealSpectrum κ_V` is surjective. -/
theorem residueOrdering_surjective : Function.Surjective (residueOrdering V) := fun O_bar ↦
  let ⟨e⟩ := nonempty_fiber_equiv_valueGroupSquareDual V O_bar; ⟨(e.symm 1).1, (e.symm 1).2⟩

/-- `compatibleOrderings V` is nonempty iff `IsLocalRing.ResidueField V` is semireal. -/
theorem compatibleOrderings_nonempty_iff_isSemireal :
    (compatibleOrderings V).Nonempty ↔ IsSemireal (IsLocalRing.ResidueField V) :=
  ⟨isSemireal_residueField_of_nonempty V, fun hsr ↦
    let ⟨O_bar⟩ := RealSpectrum.nonempty_iff_isSemireal.mpr hsr
    let ⟨O, _⟩ := residueOrdering_surjective V O_bar; ⟨O.1, O.2⟩⟩

/-- Every fiber of `residueOrdering V` has cardinality
`Nat.card (V.ValueGroupˣ ⧸ Subgroup.square V.ValueGroupˣ)` (both `0` when infinite). -/
theorem natCard_fiber_residueOrdering (O_bar : RealSpectrum (IsLocalRing.ResidueField V)) :
    Nat.card {O : compatibleOrderings V // residueOrdering V O = O_bar} =
      Nat.card (V.ValueGroupˣ ⧸ Subgroup.square V.ValueGroupˣ) := by
  obtain ⟨e⟩ := nonempty_fiber_equiv_valueGroupSquareDual V O_bar
  rw [Nat.card_congr e, Nat.card_congr MonoidHom.toAdditive,
    TauCeti.additiveIntUnitsAddEquiv.natCard_addMonoidHom_zmod fun x ↦ Additive.toMul.injective <|
      by
        obtain ⟨γ, hγ⟩ := QuotientGroup.mk_surjective (Additive.toMul x)
        rw [toMul_nsmul, toMul_zero, ← hγ, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
        exact ⟨γ, sq γ⟩,
    Nat.card_congr Additive.toMul]
end BaerKrull

end PaperLib.OrderConvexValuation

namespace PaperLib.OrderConvexValuation.LaurentSeries
section RealLaurentWitness

/-- The canonical `X`-adic power-series valuation subring `K⟦X⟧ ⊆ K⸨X⸩` over a field `K`. -/
@[expose] noncomputable def powerSeriesValuationSubring (K : Type*) [Field K] :
    ValuationSubring K⸨X⸩ :=
  ((PowerSeries.idealX K).valuation K⸨X⸩).valuationSubring

/-- Definitional unfolding of
`PaperLib.OrderConvexValuation.LaurentSeries.powerSeriesValuationSubring K`. -/
theorem powerSeriesValuationSubring_def (K : Type*) [Field K] :
    powerSeriesValuationSubring K = ((PowerSeries.idealX K).valuation K⸨X⸩).valuationSubring := rfl

/-- Membership criterion for
`PaperLib.OrderConvexValuation.LaurentSeries.powerSeriesValuationSubring K`: `f` comes from
`K⟦X⟧`. -/
@[grind =] theorem mem_powerSeriesValuationSubring_iff {K : Type*} [Field K] {f : K⸨X⸩} :
    f ∈ powerSeriesValuationSubring K ↔ ∃ F : K⟦X⟧, (F : K⸨X⸩) = f := by
  simpa [powerSeriesValuationSubring, valuation_def] using val_le_one_iff_eq_coe K f

private noncomputable def residueFieldPowerSeriesValuationSubringEquiv (K : Type*) [Field K] :
    IsLocalRing.ResidueField (powerSeriesValuationSubring K) ≃+* K := by
  let eRing : K⟦X⟧ ≃+* powerSeriesValuationSubring K := RingEquiv.ofBijective
    ((HahnSeries.ofPowerSeries ℤ K).codRestrict (powerSeriesValuationSubring K).toSubring fun F ↦
      mem_powerSeriesValuationSubring_iff.mpr ⟨F, rfl⟩)
    ⟨fun _ _ h ↦ HahnSeries.ofPowerSeries_injective (congrArg Subtype.val h),
     fun ⟨_, hf⟩ ↦ let ⟨F, hF⟩ := mem_powerSeriesValuationSubring_iff.mp hf; ⟨F, Subtype.ext hF⟩⟩
  exact (IsLocalRing.ResidueField.mapEquiv eRing.symm).trans
    (PowerSeries.residueFieldOfPowerSeries (k := K))

private noncomputable def valueGroupUnitsPowerSeriesValuationSubringEquiv (K : Type*) [Field K] :
    (powerSeriesValuationSubring K).ValueGroupˣ ≃* Multiplicative ℤ := by
  let v : Valuation K⸨X⸩ (WithZero (Multiplicative ℤ)) := (PowerSeries.idealX K).valuation K⸨X⸩
  let f : K⸨X⸩ˣ →* (WithZero (Multiplicative ℤ))ˣ := Units.map v.toMonoidWithZeroHom.toMonoidHom
  let g : K⸨X⸩ˣ →* (powerSeriesValuationSubring K).ValueGroupˣ :=
    Units.map (powerSeriesValuationSubring K).valuation.toMonoidWithZeroHom.toMonoidHom
  have hf : Function.Surjective f := fun γ ↦ by
    obtain ⟨x, hx⟩ := valuation_surjective K (γ : WithZero (Multiplicative ℤ))
    exact ⟨Units.mk0 x fun h0 ↦ γ.ne_zero
      (by simpa [v, valuation_def, h0] using hx.symm), Units.ext hx⟩
  have hg : Function.Surjective g := fun δ ↦ by
    obtain ⟨x, hx⟩ := (powerSeriesValuationSubring K).valuation_surjective δ
    exact ⟨Units.mk0 x fun h0 ↦ δ.ne_zero (by simpa [h0] using hx.symm), Units.ext hx⟩
  have hker : f.ker = g.ker := by
    ext u; simp only [MonoidHom.mem_ker, f, g, Units.ext_iff]
    exact (Valuation.isEquiv_valuation_valuationSubring v).eq_one_iff_eq_one
  exact ((QuotientGroup.liftEquiv g.ker hg rfl).symm.trans
    (QuotientGroup.liftEquiv g.ker hf hker.symm)).trans WithZero.unitsWithZeroEquiv

/-- Concrete Baer–Krull witness on `ℝ⸨X⸩`:
`compatibleOrderings (powerSeriesValuationSubring ℝ)` has exact cardinality `2`. -/
theorem natCard_compatibleOrderings_real :
    Nat.card
        (PaperLib.OrderConvexValuation.compatibleOrderings (powerSeriesValuationSubring ℝ)) =
      2 := by
  let V := powerSeriesValuationSubring ℝ
  have _ : Unique (RealSpectrum ℝ) :=
    ⟨⟨RealSpectrum.ofLinearOrder ℝ⟩, fun O ↦ RealSpectrum.ext fun x ↦ by
      change x ∈ O.asSubsemiring ↔ x ∈ (RealSpectrum.ofLinearOrder ℝ).asSubsemiring
      rw [IsRealClosed.eq_sumSq_of_isOrdering O.isOrdering,
        IsRealClosed.eq_sumSq_of_isOrdering (RealSpectrum.ofLinearOrder ℝ).isOrdering]⟩
  have _ : Unique (RealSpectrum (IsLocalRing.ResidueField V)) :=
    (RealSpectrum.comapEquiv (residueFieldPowerSeriesValuationSubringEquiv ℝ)).toEquiv.unique
  let O_bar : RealSpectrum (IsLocalRing.ResidueField V) := default
  let eFiber :
      {O : PaperLib.OrderConvexValuation.compatibleOrderings V //
        PaperLib.OrderConvexValuation.residueOrdering V O = O_bar} ≃
        PaperLib.OrderConvexValuation.compatibleOrderings V :=
    { toFun := Subtype.val, invFun := fun O ↦ ⟨O, Subsingleton.elim _ _⟩,
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ rfl }
  have hcard : Nat.card (V.ValueGroupˣ ⧸ Subgroup.square V.ValueGroupˣ) = 2 := by
    rw [← Subgroup.index_eq_card, ← TauCeti.card_elementaryTwoQuotient_eq_index_square,
      Nat.card_congr (TauCeti.elementaryTwoQuotientCongr
        (valueGroupUnitsPowerSeriesValuationSubringEquiv ℝ)).toEquiv,
      TauCeti.card_elementaryTwoQuotient_multiplicative, Module.finrank_self, pow_one]
  exact (Nat.card_congr eFiber).symm.trans
    ((PaperLib.OrderConvexValuation.natCard_fiber_residueOrdering V O_bar).trans hcard)

/-- Negative Baer–Krull witness on `ℂ⸨X⸩`: because `-1 = Complex.I * Complex.I` is a square in the
residue field `ℂ`, `compatibleOrderings (powerSeriesValuationSubring ℂ)` is empty. -/
theorem compatibleOrderings_powerSeriesValuationSubring_complex_eq_empty :
    PaperLib.OrderConvexValuation.compatibleOrderings (powerSeriesValuationSubring ℂ) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun O hO ↦
    let O_C : RealSpectrum ℂ := RealSpectrum.comap
      (residueFieldPowerSeriesValuationSubringEquiv ℂ).symm.toRingHom
      (PaperLib.OrderConvexValuation.residueOrdering (powerSeriesValuationSubring ℂ) ⟨O, hO⟩)
    O_C.neg_one_notMem (O_C.mem_of_isSquare ⟨Complex.I, by simp⟩)
end RealLaurentWitness
end PaperLib.OrderConvexValuation.LaurentSeries

end
