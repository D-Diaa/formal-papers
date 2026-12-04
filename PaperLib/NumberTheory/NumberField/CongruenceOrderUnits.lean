module

public import PaperLib.NumberTheory.AlgebraicIntegers.PisotSalem
public import PaperLib.NumberTheory.ArithmeticInterpretability.RobinsonTrace
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import TauCeti.NumberTheory.NumberField.Global.Orders.ClassNumber
public import TauCeti.NumberTheory.NumberField.Global.Orders.IntAddMulOrder
public import TauCeti.NumberTheory.NumberField.Units.Dirichlet

import Mathlib.Algebra.Field.Shrink
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import TauCeti.NumberTheory.NumberField.ComplexConjugation.MaximalRealSubfield

/-!
# Units of Suborders, Congruence Subrings, CM Unit Index, and Totally Real Four Squares

This module develops two reusable pillars for arbitrary (finite or infinite) algebraic extensions
of `ℚ`, together with concrete `[Nontrivial]` witnesses:

1. **Units of subrings, orders, congruence subrings `R_{m, L}`, and CM unit index**:
   - Inverses of integral units lie in `ℤ[u]`, so `IsUnit u ↔ IsUnit (u : A)` for any subring `R`
     of a characteristic-zero integral `ℤ`-domain `A`.
   - Every order `O` of a number field `L` has finite unit index in `(𝓞 L)ˣ`, splits as
     `CommGroup.torsion Oˣ × Multiplicative (Fin (NumberField.Units.rank L) → ℤ)`, and has
     `ℤ`-rank `NumberField.Units.rank L = nrRealPlaces L + nrComplexPlaces L - 1`.
   - Congruence subrings `R_{m, L} = ℤ + m · integralClosure ℤ L`: polynomial characterization,
     extension stability, non-maximality (`m ≥ 2 ∧ L ≠ ℚ`), trivial roots of unity (`±1`) for
     `m ≥ 2`, and Dirichlet decomposition over number fields.
   - CM subring unit index theorem: for any CM extension `L / K` and conjugation-stable subring
     `O ≤ integralClosure ℤ L`, `u / conj u` is torsion, `1 ≤ [Oˣ : torsion ⊔ realUnits] ≤ 2`
     (with `FiniteIndex`), squares of units of `R_{2, L}` come from `(R_{2, K})ˣ`, and
     `(R_{m, K})ˣ ≃* (R_{m, L})ˣ` for `m ≥ 3`.

2. **Siegel's four-squares theorem for arbitrary totally real algebraic fields**:
   - Totally positive / nonnegative elements in any totally real algebraic field `K / ℚ` are
     characterized as (nonzero) sums of four squares, together with an integral common-denominator
     four-squares formula for algebraic integers in `(0, a / b)` under every real embedding.

## Main declarations

- `NumberField.inv_mem_closure_int_of_isUnit`, `NumberField.inv_mem_adjoin_int_of_isUnit`,
  `NumberField.isUnit_subring_iff`, `NumberField.isUnit_subring_integralClosure_iff`,
  `NumberField.finiteIndex_range_unitsMap_order`, `NumberField.index_range_unitsMap_order_pos`,
  `NumberField.order_units_mulEquiv_torsion_prod`, `NumberField.finrank_additive_order_units`,
  `NumberField.finrank_additive_order_units_eq_nrPlaces`.
- `NumberField.congruenceSubring`, `NumberField.mem_congruenceSubring_iff`,
  `NumberField.mem_congruenceSubring_iff_prod_eq_zero`,
  `NumberField.mem_congruenceSubring_comap_iff`, `NumberField.congruenceSubring_ne_top_iff`,
  `NumberField.eq_one_or_neg_one_of_isOfFinOrder_congruenceSubring`,
  `NumberField.natCard_torsion_congruenceSubring_units`,
  `NumberField.congruenceSubring_units_equiv`.
- `NumberField.complexConjIntegralClosure`, `NumberField.complexConjSubring`,
  `NumberField.realUnitsSubgroup`, `NumberField.mul_complexConj_inv_mem_torsion_of_cm`,
  `NumberField.exists_torsion_mul_eq_complexConj_of_cm`,
  `NumberField.finiteIndex_torsion_sup_realUnits`,
  `NumberField.index_torsion_sup_realUnits_pos`,
  `NumberField.index_torsion_sup_realUnits_le_two`,
  `NumberField.sq_mem_range_algebraMap_of_congruenceSubring_two`,
  `NumberField.exists_congruenceSubring_two_unit_eq_sq`,
  `NumberField.mem_range_algebraMap_of_congruenceSubring_ge_three`,
  `NumberField.congruenceSubringUnitsEquivOfCM`.
- `NumberField.isTotallyPositive_iff_exists_sum_four_squares`,
  `NumberField.isTotallyNonneg_iff_exists_sum_four_squares`,
  `NumberField.forall_real_mem_Ioo_rat_iff_exists_sum_four_squares`,
  `NumberField.congruenceSubring_rat_two_eq_top`,
  `NumberField.congruenceSubring_cyclotomicField_four_two_ne_top`,
  `NumberField.rat_two_exists_sum_four_squares`,
  `NumberField.not_rat_neg_one_exists_sum_four_squares`.
-/

@[expose] public section

open Polynomial NumberField TauCeti.GlobalNumberFields

namespace NumberField

/-! ### Part 1: Inverses of integral units lie in `ℤ[u]` -/

section IntegralUnits

/-- For any unit `u` of a characteristic-zero integral domain `A` integral over `ℤ`, the inverse
`(u⁻¹ : A)` belongs to the subring `Subring.closure {(u : A)}`. -/
theorem inv_mem_closure_int_of_isUnit {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [Algebra.IsIntegral ℤ A] (u : Aˣ) : (↑u⁻¹ : A) ∈ Subring.closure {(u : A)} := by
  have hu : IsIntegral ℤ (u : A) := Algebra.IsIntegral.isIntegral (u : A)
  have hu_inv : IsIntegral ℤ (↑u⁻¹ : A) := Algebra.IsIntegral.isIntegral (↑u⁻¹ : A)
  set p : ℤ[X] := minpoly ℤ (u : A)
  set q : ℤ[X] := minpoly ℤ (↑u⁻¹ : A)
  let : Invertible (↑u⁻¹ : A) := u⁻¹.invertible
  have hrev_zero : aeval (u : A) q.reverse = 0 := by
    have hinv_eq : (u : A) = ⅟(↑u⁻¹ : A) := by simp
    rw [hinv_eq, aeval_def, eval₂_reverse_eq_zero_iff]
    simpa [aeval_def] using minpoly.aeval ℤ (↑u⁻¹ : A)
  obtain ⟨r, hr⟩ := minpoly.isIntegrallyClosed_dvd hu hrev_zero
  have hcoeff0_dvd : p.coeff 0 ∣ (1 : ℤ) := by
    have h0 := congrArg (fun f : ℤ[X] ↦ f.coeff 0) hr
    rw [Polynomial.coeff_zero_reverse, (minpoly.monic hu_inv).leadingCoeff,
      Polynomial.mul_coeff_zero] at h0
    exact ⟨r.coeff 0, h0⟩
  have hdivX : aeval (u : A) p.divX * (u : A) + (p.coeff 0 : A) = 0 := by
    have h := congrArg (aeval (u : A)) (Polynomial.divX_mul_X_add p)
    rwa [map_add, map_mul, aeval_X, aeval_C, eq_intCast, minpoly.aeval ℤ (u : A)] at h
  have hmem_divX : aeval (u : A) p.divX ∈ Subring.closure {(u : A)} := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    exact Subring.sum_mem _ fun i _ ↦ Subring.mul_mem _ (intCast_mem _ _)
      (Subring.pow_mem _ (Subring.subset_closure (Set.mem_singleton _)) i)
  have hsq1 : (p.coeff 0 : ℤ) ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hcoeff0_dvd) with h | h <;> simp [h]
  have hinv : (↑u⁻¹ : A) = -(p.coeff 0 : A) * aeval (u : A) p.divX := by
    have hmul : (-(p.coeff 0 : A) * aeval (u : A) p.divX) * (u : A) = 1 := by
      have h1 : (p.coeff 0 : A) * (p.coeff 0 : A) = 1 := by
        simpa [sq] using congrArg (Int.cast (R := A)) hsq1
      have h2 := congrArg ((p.coeff 0 : A) * ·) hdivX
      rw [mul_add, mul_zero, h1] at h2; linear_combination -h2
    calc (↑u⁻¹ : A) = ((-(p.coeff 0 : A) * aeval (u : A) p.divX) * (u : A)) * (↑u⁻¹ : A) := by
          rw [hmul, one_mul]
      _ = -(p.coeff 0 : A) * aeval (u : A) p.divX := by rw [mul_assoc, Units.mul_inv, mul_one]
  exact hinv ▸ Subring.mul_mem _ (Subring.neg_mem _ (intCast_mem _ _)) hmem_divX

/-- For any unit `u` of a characteristic-zero integral domain `A` integral over `ℤ`, the inverse
`(u⁻¹ : A)` belongs to `Algebra.adjoin ℤ {(u : A)}`. -/
theorem inv_mem_adjoin_int_of_isUnit {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [Algebra.IsIntegral ℤ A] (u : Aˣ) : (↑u⁻¹ : A) ∈ Algebra.adjoin ℤ {(u : A)} := by
  have hle : Subring.closure {(u : A)} ≤ (Algebra.adjoin ℤ {(u : A)}).toSubring :=
    Subring.closure_le.mpr (Set.singleton_subset_iff.mpr (Algebra.subset_adjoin rfl))
  exact hle (inv_mem_closure_int_of_isUnit u)

/-- For any subring `R` of a characteristic-zero integral domain `A` integral over `ℤ`, an element
`u : R` is a unit of `R` if and only if `(u : A)` is a unit of `A`. -/
theorem isUnit_subring_iff {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [Algebra.IsIntegral ℤ A] (R : Subring A) (u : R) :
    IsUnit u ↔ IsUnit (u : A) := by
  refine ⟨fun hu ↦ hu.map R.subtype, fun ⟨v, hv⟩ ↦ ?_⟩
  have hinv_mem : (↑v⁻¹ : A) ∈ R :=
    Subring.closure_le.mpr (Set.singleton_subset_iff.mpr (hv ▸ u.2))
      (inv_mem_closure_int_of_isUnit v)
  refine isUnit_iff_exists_inv.mpr ⟨⟨(↑v⁻¹ : A), hinv_mem⟩, Subtype.ext ?_⟩
  change (u : A) * (↑v⁻¹ : A) = 1; rw [← hv, Units.mul_inv]

/-- Specialization of `NumberField.isUnit_subring_iff` to subrings of `integralClosure ℤ L` for any
field `L` of characteristic zero. -/
theorem isUnit_subring_integralClosure_iff {L : Type*} [Field L] [CharZero L]
    (R : Subring (integralClosure ℤ L)) (u : R) :
    IsUnit u ↔ IsUnit (u : integralClosure ℤ L) :=
  isUnit_subring_iff R u

end IntegralUnits

/-! ### Part 2: Dirichlet unit theorem for arbitrary suborders of number fields -/

section OrderUnits

variable {L : Type*} [Field L] [NumberField L]

/-- Functorial isomorphism on torsion subgroups induced by a `MulEquiv`. -/
private def torsionCongr {G₁ G₂ : Type*} [CommGroup G₁] [CommGroup G₂] (e : G₁ ≃* G₂) :
    CommGroup.torsion G₁ ≃* CommGroup.torsion G₂ where
  toFun t := ⟨e t.1, MonoidHom.isOfFinOrder e.toMonoidHom t.2⟩
  invFun t := ⟨e.symm t.1, MonoidHom.isOfFinOrder e.symm.toMonoidHom t.2⟩
  left_inv t := Subtype.ext (e.symm_apply_apply t.1)
  right_inv t := Subtype.ext (e.apply_symm_apply t.1)
  map_mul' a b := Subtype.ext (map_mul e a.1 b.1)

/-- The image of the unit group of any order `O` in a number field `L` has finite index in the unit
group `(𝓞 L)ˣ` of the maximal order. -/
theorem finiteIndex_range_unitsMap_order (O : NumberFieldOrder L) :
    (Units.map (O.toRingOfIntegers.val : O.toRingOfIntegers →* 𝓞 L)).range.FiniteIndex := by
  rw [← O.comap_orderResidueUnits]
  have : Finite (𝓞 L ⧸ O.conductor) := Ideal.finiteQuotientOfFreeOfNeBot _ O.conductor_ne_bot
  have : Finite (𝓞 L ⧸ O.conductor)ˣ := Finite.of_injective Units.val Units.val_injective
  infer_instance

/-- The index of `Oˣ` in `(𝓞 L)ˣ` is positive for every order `O` in a number field `L`. -/
theorem index_range_unitsMap_order_pos (O : NumberFieldOrder L) :
    0 < (Units.map (O.toRingOfIntegers.val : O.toRingOfIntegers →* 𝓞 L)).range.index :=
  have : (Units.map (O.toRingOfIntegers.val : O.toRingOfIntegers →* 𝓞 L)).range.FiniteIndex :=
    finiteIndex_range_unitsMap_order O
  Subgroup.index_pos

/-- Helper: given a surjective homomorphism `ψ : H →* Multiplicative (Fin r → ℤ)` with kernel
`CommGroup.torsion H`, `H` splits as `CommGroup.torsion H × Multiplicative (Fin r → ℤ)` and has
`ℤ`-rank `r`. -/
private lemma exists_split_and_finrank_of_surj_torsion {H : Type*} [CommGroup H] {r : ℕ}
    (ψ : H →* Multiplicative (Fin r → ℤ)) (hψ_surj : Function.Surjective ψ)
    (hψ_ker : ψ.ker = CommGroup.torsion H) :
    Nonempty (H ≃* CommGroup.torsion H × Multiplicative (Fin r → ℤ)) ∧
      Module.finrank ℤ (Additive H) = r := by
  choose gen hgen using fun i : Fin r ↦ hψ_surj (Multiplicative.ofAdd (Pi.single i (1 : ℤ)))
  let sec : Multiplicative (Fin r → ℤ) →* H :=
    { toFun := fun v ↦ ∏ i : Fin r, gen i ^ (Multiplicative.toAdd v i)
      map_one' := by simp
      map_mul' := fun _ _ ↦ by
        simp only [toAdd_mul, Pi.add_apply, zpow_add, Finset.prod_mul_distrib] }
  have hψ_sec (v : Multiplicative (Fin r → ℤ)) : ψ (sec v) = v := by
    change ψ (∏ i : Fin r, gen i ^ (Multiplicative.toAdd v i)) = v
    rw [map_prod]; simp_rw [map_zpow, hgen]
    apply Multiplicative.toAdd.injective; rw [toAdd_prod]; funext j
    simp only [Finset.sum_apply, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul]
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [Pi.single_eq_of_ne (Ne.symm hij)])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp
  let split : CommGroup.torsion H × Multiplicative (Fin r → ℤ) ≃* H :=
    { toFun := fun p ↦ p.1.1 * sec p.2
      invFun := fun h ↦
        (⟨h * (sec (ψ h))⁻¹, by
          rw [← hψ_ker, MonoidHom.mem_ker, map_mul, map_inv, hψ_sec, mul_inv_cancel]⟩, ψ h)
      left_inv := fun ⟨t, v⟩ ↦ by
        have ht : ψ t.1 = 1 := by rw [← MonoidHom.mem_ker, hψ_ker]; exact t.2
        have hψtv : ψ (t.1 * sec v) = v := by rw [map_mul, ht, one_mul, hψ_sec]
        exact Prod.ext (Subtype.ext (by change t.1 * sec v * (sec (ψ _))⁻¹ = t.1
                                        rw [hψtv, mul_inv_cancel_right])) hψtv
      right_inv := fun h ↦ inv_mul_cancel_right h (sec (ψ h))
      map_mul' := fun p q ↦ by
        change p.1.1 * q.1.1 * sec (p.2 * q.2) = p.1.1 * sec p.2 * (q.1.1 * sec q.2)
        rw [map_mul]; ac_rfl }
  refine ⟨⟨split.symm⟩, ?_⟩
  rw [← finrank_quotient_torsion_eq]
  let fAdd : Additive H →ₗ[ℤ] (Fin r → ℤ) := AddMonoidHom.toIntLinearMap
    { toFun := fun h ↦ Multiplicative.toAdd (ψ (Additive.toMul h))
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp [toMul_add, map_mul, toAdd_mul] }
  have hfAdd_surj : Function.Surjective fAdd := fun v ↦
    let ⟨h, hh⟩ := hψ_surj (Multiplicative.ofAdd v); ⟨Additive.ofMul h, by simp [fAdd, hh]⟩
  have hfAdd_ker : LinearMap.ker fAdd = (AddCommGroup.torsion (Additive H)).toIntSubmodule := by
    ext h; change Multiplicative.toAdd (ψ (Additive.toMul h)) = 0 ↔ IsOfFinAddOrder h
    have h1 : Multiplicative.toAdd (ψ (Additive.toMul h)) = 0 ↔ ψ (Additive.toMul h) = 1 :=
      ⟨fun hz ↦ Multiplicative.toAdd.injective (by simpa using hz), fun hz ↦ by simp [hz]⟩
    rw [h1, ← MonoidHom.mem_ker, hψ_ker, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one,
      isOfFinAddOrder_iff_nsmul_eq_zero]
    exact exists_congr fun n ↦ and_congr_right fun _ ↦ by
      rw [← toMul_nsmul, ← Equiv.eq_symm_apply]; rfl
  let eQuot : (Additive H ⧸ (AddCommGroup.torsion (Additive H)).toIntSubmodule) ≃ₗ[ℤ] (Fin r → ℤ) :=
    (Submodule.quotEquivOfEq _ _ hfAdd_ker.symm).trans (fAdd.quotKerEquivOfSurjective hfAdd_surj)
  rw [eQuot.finrank_eq, Module.finrank_fin_fun]

/-- Helper: any finite-index subgroup `H` of `T × Multiplicative (Fin r → ℤ)` (with `T` finite)
splits as `CommGroup.torsion H × Multiplicative (Fin r → ℤ)` and has `ℤ`-rank `r`. -/
private lemma exists_mulEquiv_torsion_prod_of_finiteIndex {G : Type*} [CommGroup G]
    (H : Subgroup G) [H.FiniteIndex] {T : Type*} [CommGroup T] [Finite T] {r : ℕ}
    (e : G ≃* T × Multiplicative (Fin r → ℤ)) :
    Nonempty (H ≃* CommGroup.torsion H × Multiplicative (Fin r → ℤ)) ∧
      Module.finrank ℤ (Additive H) = r := by
  let π : G →* Multiplicative (Fin r → ℤ) := (MonoidHom.snd T _).comp e.toMonoidHom
  let πH : H →* Multiplicative (Fin r → ℤ) := π.comp H.subtype
  have hker : πH.ker = CommGroup.torsion H := by
    ext x; rw [MonoidHom.mem_ker, CommGroup.mem_torsion]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have hprod : IsOfFinOrder (e x.1) := by
        have hpair : e x.1 = ((e x.1).1, (1 : Multiplicative (Fin r → ℤ))) := Prod.ext rfl hx
        rw [hpair]; exact IsOfFinOrder.prod_mk (isOfFinOrder_of_finite _) IsOfFinOrder.one
      obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp
        (by simpa using MonoidHom.isOfFinOrder e.symm.toMonoidHom hprod)
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, Subtype.ext hpow⟩
    · obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (MonoidHom.isOfFinOrder πH hx)
      have hadd : n • Multiplicative.toAdd (πH x) = 0 := by
        simpa [toAdd_pow] using congrArg Multiplicative.toAdd hpow
      exact Multiplicative.toAdd.injective (by
        simpa using (funext fun i ↦ by
          have hi := congrFun hadd i
          simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, mul_eq_zero,
            Nat.cast_eq_zero] at hi
          exact hi.resolve_left hn.ne' : Multiplicative.toAdd (πH x) = 0))
  let Nadd : AddSubgroup (Fin r → ℤ) :=
    { carrier := Multiplicative.toAdd '' (πH.range : Set (Multiplicative (Fin r → ℤ)))
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a * b, mul_mem ha hb, toAdd_mul _ _⟩
      zero_mem' := ⟨1, one_mem _, toAdd_one⟩
      neg_mem' := by rintro _ ⟨a, ha, rfl⟩; exact ⟨a⁻¹, inv_mem ha, toAdd_inv a⟩ }
  let N : Submodule ℤ (Fin r → ℤ) := Nadd.toIntSubmodule
  have hN_mem (v : Fin r → ℤ) : v ∈ N ↔ Multiplicative.ofAdd v ∈ πH.range :=
    ⟨fun ⟨a, ha, h⟩ ↦ by rwa [← h, ofAdd_toAdd], fun hv ↦ ⟨Multiplicative.ofAdd v, hv, rfl⟩⟩
  have hN_fin : Finite ((Fin r → ℤ) ⧸ N) := by
    have hH_fin : (H.map π).FiniteIndex :=
      Subgroup.FiniteIndex.map_of_surjective H ((Prod.snd_surjective (α := T)).comp e.surjective)
    have hrange_eq : H.map π = πH.range := by
      ext y; simp [πH, Subgroup.mem_map, MonoidHom.mem_range]
    rw [hrange_eq] at hH_fin
    have : Finite (Multiplicative (Fin r → ℤ) ⧸ πH.range) := Subgroup.finite_quotient_of_finiteIndex
    let fQ : Multiplicative (Fin r → ℤ) →* Multiplicative ((Fin r → ℤ) ⧸ N) :=
      { toFun := fun a ↦ Multiplicative.ofAdd (N.mkQ (Multiplicative.toAdd a))
        map_one' := by simp
        map_mul' := fun a b ↦ by simp [toAdd_mul, ofAdd_add] }
    let q := QuotientGroup.lift πH.range fQ fun a ha ↦ by
      rw [MonoidHom.mem_ker]
      have hmem : Multiplicative.toAdd a ∈ N := (hN_mem _).mpr (by simpa using ha)
      change Multiplicative.ofAdd (Submodule.Quotient.mk (Multiplicative.toAdd a)) = 1
      rw [(Submodule.Quotient.mk_eq_zero N).mpr hmem]; rfl
    refine Finite.of_surjective (Multiplicative.toAdd ∘ q) fun x ↦ ?_
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective N x
    exact ⟨QuotientGroup.mk (Multiplicative.ofAdd v), rfl⟩
  have hfinrank_N : Module.finrank ℤ N = r := by
    simpa [Module.finrank_fin_fun] using (Submodule.finiteQuotient_iff N).mp hN_fin
  have : Module.Free ℤ N := Module.free_of_finite_type_torsion_free'
  let bN := Module.Free.chooseBasis ℤ N
  have : Finite (Module.Free.ChooseBasisIndex ℤ N) := inferInstance
  let eIdx : Module.Free.ChooseBasisIndex ℤ N ≃ Fin r :=
    (Finite.equivFin _).trans
      (finCongr ((Module.finrank_eq_nat_card_basis bN).symm.trans hfinrank_N))
  let eN : N ≃ₗ[ℤ] (Fin r → ℤ) := (bN.reindex eIdx).equivFun
  let ψ : H →* Multiplicative (Fin r → ℤ) :=
    { toFun := fun h ↦ Multiplicative.ofAdd (eN ⟨(πH h).toAdd, (hN_mem _).mpr ⟨h, by simp⟩⟩)
      map_one' := by
        have h0 : (⟨(πH 1).toAdd, (hN_mem _).mpr ⟨1, by simp⟩⟩ : N) = 0 := Subtype.ext (by simp)
        rw [h0, map_zero, ofAdd_zero]
      map_mul' := fun a b ↦ by
        have hsub : (⟨(πH (a * b)).toAdd, (hN_mem _).mpr ⟨a * b, by simp⟩⟩ : N) =
            ⟨(πH a).toAdd, (hN_mem _).mpr ⟨a, by simp⟩⟩ +
            ⟨(πH b).toAdd, (hN_mem _).mpr ⟨b, by simp⟩⟩ := Subtype.ext (by simp [toAdd_mul])
        rw [hsub, map_add, ofAdd_add] }
  refine exists_split_and_finrank_of_surj_torsion ψ (fun v ↦ ?_) (by
    rw [← hker]; ext x
    simp only [ψ, MonoidHom.mem_ker, MonoidHom.coe_mk, OneHom.coe_mk, ofAdd_eq_one,
      map_eq_zero_iff eN eN.injective, Subtype.ext_iff, ZeroMemClass.coe_zero]
    exact ⟨fun h ↦ Multiplicative.toAdd.injective (by simpa using h), fun h ↦ by simp [h]⟩)
  obtain ⟨h, hh⟩ := (hN_mem _).mp (eN.symm v.toAdd).2
  have hEq : (⟨(πH h).toAdd, (hN_mem _).mpr ⟨h, by simp⟩⟩ : N) = eN.symm v.toAdd :=
    Subtype.ext (by simp [hh])
  exact ⟨h, by change Multiplicative.ofAdd (eN ⟨(πH h).toAdd, _⟩) = v
               rw [hEq, LinearEquiv.apply_symm_apply, ofAdd_toAdd]⟩

/-- Canonical isomorphism between `(O.toSubalgebra)ˣ` and its image in `(𝓞 L)ˣ`. -/
private noncomputable def orderUnitsEquivRange (O : NumberFieldOrder L) :
    (O.toSubalgebra)ˣ ≃*
      (Units.map (O.toRingOfIntegers.val : O.toRingOfIntegers →* 𝓞 L)).range :=
  (Units.mapEquiv O.toRingOfIntegersEquiv.symm.toMulEquiv).trans
    (MonoidHom.ofInjective (Units.map_injective Subtype.val_injective))

/-- **Dirichlet's unit theorem for arbitrary suborders (structural form).** For every order `O` in a
number field `L`, the unit group `O.toSubalgebraˣ` is isomorphic to the product of its torsion
subgroup and the free abelian group of rank `NumberField.Units.rank L`. -/
theorem order_units_mulEquiv_torsion_prod (O : NumberFieldOrder L) :
    Nonempty ((O.toSubalgebra)ˣ ≃*
      CommGroup.torsion (O.toSubalgebra)ˣ ×
        Multiplicative (Fin (NumberField.Units.rank L) → ℤ)) := by
  let H := (Units.map (O.toRingOfIntegers.val : O.toRingOfIntegers →* 𝓞 L)).range
  have : H.FiniteIndex := finiteIndex_range_unitsMap_order O
  obtain ⟨eH⟩ := (exists_mulEquiv_torsion_prod_of_finiteIndex H
    (NumberField.unitsMulEquivTorsionProdMultiplicative L)).1
  exact ⟨((orderUnitsEquivRange O).trans eH).trans
    ((torsionCongr (orderUnitsEquivRange O).symm).prodCongr (MulEquiv.refl _))⟩

/-- **Dirichlet's unit theorem for arbitrary suborders (rank form).** For every order `O` in a
number field `L`, the `ℤ`-rank of `Additive (O.toSubalgebra)ˣ` equals `NumberField.Units.rank L`. -/
theorem finrank_additive_order_units (O : NumberFieldOrder L) :
    Module.finrank ℤ (Additive (O.toSubalgebra)ˣ) = NumberField.Units.rank L := by
  let H := (Units.map (O.toRingOfIntegers.val : O.toRingOfIntegers →* 𝓞 L)).range
  have : H.FiniteIndex := finiteIndex_range_unitsMap_order O
  have hrank := (exists_mulEquiv_torsion_prod_of_finiteIndex H
    (NumberField.unitsMulEquivTorsionProdMultiplicative L)).2
  rw [(AddEquiv.toIntLinearEquiv (MulEquiv.toAdditive (orderUnitsEquivRange O))).finrank_eq, hrank]

/-- The `ℤ`-rank of an order's unit group equals `r₁ + r₂ - 1`. -/
theorem finrank_additive_order_units_eq_nrPlaces (O : NumberFieldOrder L) :
    Module.finrank ℤ (Additive (O.toSubalgebra)ˣ) =
      InfinitePlace.nrRealPlaces L + InfinitePlace.nrComplexPlaces L - 1 := by
  rw [finrank_additive_order_units, NumberField.Units.rank,
    InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]

end OrderUnits

/-! ### Part 3: Congruence subrings `R_{m, L} = ℤ + m 𝒪_L` -/

section CongruenceSubring

/-- The congruence subring `R_{m, L} = ℤ + m · integralClosure ℤ L` inside `integralClosure ℤ L`,
defined for any field `L` and modulus `m : ℕ`. -/
def congruenceSubring (L : Type*) [Field L] (m : ℕ) : Subring (integralClosure ℤ L) where
  carrier := {x | ∃ a : ℤ, ∃ b : integralClosure ℤ L,
    x = (a : integralClosure ℤ L) + (m : integralClosure ℤ L) * b}
  mul_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    refine ⟨a₁ * a₂, (a₁ : integralClosure ℤ L) * b₂ + (a₂ : integralClosure ℤ L) * b₁ +
      (m : integralClosure ℤ L) * b₁ * b₂, ?_⟩; push_cast; ring
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩; exact ⟨a₁ + a₂, b₁ + b₂, by push_cast; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by rintro _ ⟨a, b, rfl⟩; exact ⟨-a, -b, by push_cast; ring⟩

/-- Definitional carrier characterization of `NumberField.congruenceSubring`. -/
theorem congruenceSubring_def (L : Type*) [Field L] (m : ℕ) :
    (congruenceSubring L m : Set (integralClosure ℤ L)) =
      {x | ∃ a : ℤ, ∃ b : integralClosure ℤ L,
        x = (a : integralClosure ℤ L) + (m : integralClosure ℤ L) * b} := rfl

/-- Membership characterization for `NumberField.congruenceSubring`. -/
@[simp]
theorem mem_congruenceSubring_iff {L : Type*} [Field L] {m : ℕ} {x : integralClosure ℤ L} :
    x ∈ congruenceSubring L m ↔
      ∃ a : ℤ, ∃ b : integralClosure ℤ L,
        x = (a : integralClosure ℤ L) + (m : integralClosure ℤ L) * b := Iff.rfl

/-- Every `m`-multiple of an algebraic integer lies in `congruenceSubring L m`. -/
theorem mul_mem_congruenceSubring {L : Type*} [Field L] (m : ℕ) (b : integralClosure ℤ L) :
    (m : integralClosure ℤ L) * b ∈ congruenceSubring L m := ⟨0, b, by simp⟩

/-- Every rational integer lies in `congruenceSubring L m`. -/
theorem intCast_mem_congruenceSubring {L : Type*} [Field L] (m : ℕ) (a : ℤ) :
    (a : integralClosure ℤ L) ∈ congruenceSubring L m := ⟨a, 0, by simp⟩

/-- `congruenceSubring L 1` is the full ring of algebraic integers `⊤`. -/
@[simp]
theorem congruenceSubring_one_eq_top (L : Type*) [Field L] :
    congruenceSubring L 1 = ⊤ := top_unique fun x _ ↦ ⟨0, x, by simp⟩

/-- Polynomial characterization of `congruenceSubring L m` for `1 ≤ m`: `x ∈ R_{m, L}` if and only
if there exists `a : integralClosure ℤ L` such that `∏_{j=0}^{m-1} (x - j - m a) = 0`. -/
theorem mem_congruenceSubring_iff_prod_eq_zero {L : Type*} [Field L] {m : ℕ} (hm : 1 ≤ m)
    {x : integralClosure ℤ L} :
    x ∈ congruenceSubring L m ↔
      ∃ a : integralClosure ℤ L,
        ∏ j ∈ Finset.range m,
          (x - (j : integralClosure ℤ L) - (m : integralClosure ℤ L) * a) = 0 := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (by omega)
  constructor
  · rintro ⟨k, b, rfl⟩
    let r : ℕ := (k % (m : ℤ)).toNat
    have hr_lt : r < m := by
      have h1 := Int.emod_nonneg k (Int.natCast_ne_zero.mpr hm_pos.ne')
      have h2 := Int.emod_lt_of_pos k (Int.natCast_pos.mpr hm_pos)
      omega
    have hk_eq : k = (r : ℤ) + (m : ℤ) * (k / (m : ℤ)) := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg k (Int.natCast_ne_zero.mpr hm_pos.ne')), add_comm]
      exact (Int.mul_ediv_add_emod k (m : ℤ)).symm
    refine ⟨(k / (m : ℤ) : integralClosure ℤ L) + b,
      Finset.prod_eq_zero (Finset.mem_range.mpr hr_lt) ?_⟩
    have hk_cast : (k : integralClosure ℤ L) =
        (r : integralClosure ℤ L) +
          (m : integralClosure ℤ L) * (k / (m : ℤ) : integralClosure ℤ L) := by
      simpa using congrArg (Int.cast (R := integralClosure ℤ L)) hk_eq
    rw [hk_cast]; ring
  · rintro ⟨a, hprod⟩
    obtain ⟨j, _, hj0⟩ := Finset.prod_eq_zero_iff.mp hprod
    rw [sub_sub, sub_eq_zero] at hj0
    exact ⟨(j : ℤ), a, by simpa using hj0⟩

/-- Stability of `congruenceSubring` under field extensions: for `m ≥ 1` and a field extension
`L / K`, an element `x : integralClosure ℤ K` maps into `congruenceSubring L m` if and only if
`x ∈ congruenceSubring K m`. -/
theorem mem_congruenceSubring_comap_iff {K L : Type*} [Field K] [Field L] [CharZero L]
    [Algebra K L] {m : ℕ} (hm : 1 ≤ m) (x : integralClosure ℤ K) :
    (⟨algebraMap K L x.1, x.2.map (IsScalarTower.toAlgHom ℤ K L)⟩ : integralClosure ℤ L) ∈
        congruenceSubring L m ↔
      x ∈ congruenceSubring K m := by
  constructor
  · rintro ⟨a, b, hab⟩
    have : CharZero K := (algebraMap K L).charZero
    have hm_ne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let y : K := (x.1 - (a : K)) / (m : K)
    have hy_map : algebraMap K L y = b.1 := by
      have h1 : algebraMap K L x.1 = (a : L) + (m : L) * b.1 := by
        simpa using congrArg Subtype.val hab
      have hmL : (m : L) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [y, map_div₀, map_sub, map_intCast, map_natCast]; rw [h1]; field_simp [hmL]; ring
    refine ⟨a, ⟨y, isIntegral_algebraMap_iff.mp (hy_map ▸ b.2)⟩, Subtype.ext ?_⟩
    change x.1 = (a : K) + (m : K) * y; simp only [y]; field_simp [hm_ne]; ring
  · rintro ⟨a, b, rfl⟩
    exact ⟨a, ⟨algebraMap K L b.1, b.2.map (IsScalarTower.toAlgHom ℤ K L)⟩, Subtype.ext (by simp)⟩

/-- Helper: if a unit `u : (congruenceSubring L m)ˣ` (`m ≥ 1`) lies in `Set.range (algebraMap K L)`,
then it lifts to a unit of `congruenceSubring K m`. -/
private lemma lift_congruenceSubring_unit {K L : Type*} [Field K] [Field L] [CharZero L]
    [Algebra K L] {m : ℕ} (hm : 1 ≤ m) {u : (congruenceSubring L m)ˣ}
    (hu : (((u : congruenceSubring L m) : integralClosure ℤ L) : L) ∈ Set.range (algebraMap K L)) :
    ∃ v : (congruenceSubring K m)ˣ,
      algebraMap K L (((v : congruenceSubring K m) : integralClosure ℤ K) : K) =
        (((u : congruenceSubring L m) : integralClosure ℤ L) : L) := by
  have : CharZero K := (algebraMap K L).charZero
  obtain ⟨y, hy⟩ := hu
  let yO : integralClosure ℤ K :=
    ⟨y, isIntegral_algebraMap_iff.mp (hy ▸ ((u : congruenceSubring L m) : integralClosure ℤ L).2)⟩
  have hy_mem : yO ∈ congruenceSubring K m := by
    rw [← mem_congruenceSubring_comap_iff (L := L) hm yO]
    have heq : (⟨algebraMap K L yO.1,
        yO.2.map (IsScalarTower.toAlgHom ℤ K L)⟩ : integralClosure ℤ L) =
        ((u : congruenceSubring L m) : integralClosure ℤ L) := Subtype.ext hy
    rw [heq]; exact (u : congruenceSubring L m).2
  have hy_inv_map : algebraMap K L y⁻¹ =
      ((((u⁻¹ : (congruenceSubring L m)ˣ) : congruenceSubring L m) : integralClosure ℤ L) : L) := by
    have hmul : (((u : congruenceSubring L m) : integralClosure ℤ L) : L) *
        ((((u⁻¹ : (congruenceSubring L m)ˣ) : congruenceSubring L m) : integralClosure ℤ L) : L) =
          1 := congrArg (fun z : congruenceSubring L m ↦ z.1.1) u.mul_inv
    rw [map_inv₀, hy]; exact (eq_inv_of_mul_eq_one_right hmul).symm
  have hyO_unit : IsUnit yO := by
    let zO : integralClosure ℤ K := ⟨y⁻¹, isIntegral_algebraMap_iff.mp
      (hy_inv_map ▸ (((u⁻¹ : (congruenceSubring L m)ˣ) : congruenceSubring L m) :
        integralClosure ℤ L).2)⟩
    have hy0 : y ≠ 0 := fun h0 ↦
      u.ne_zero (Subtype.ext (Subtype.ext (by rw [← hy, h0, map_zero]; rfl)))
    exact isUnit_iff_exists_inv.mpr ⟨zO, Subtype.ext (mul_inv_cancel₀ hy0)⟩
  have hunit : IsUnit (⟨yO, hy_mem⟩ : congruenceSubring K m) :=
    (isUnit_subring_integralClosure_iff (congruenceSubring K m) ⟨yO, hy_mem⟩).mpr hyO_unit
  exact ⟨hunit.unit, by simpa using hy⟩

/-- For a number field `L` and `m ≥ 1`, `congruenceSubring L m` agrees with `intAddMulOrder L m`
via `RingOfIntegers`. -/
private lemma mem_congruenceSubring_iff_mem_intAddMulOrder {L : Type*} [Field L] [NumberField L]
    {m : ℕ} [NeZero m] (x : 𝓞 L) :
    (⟨(x : L), x.2⟩ : integralClosure ℤ L) ∈ congruenceSubring L m ↔
      x ∈ (intAddMulOrder L m).toRingOfIntegers := by
  rw [mem_congruenceSubring_iff, NumberFieldOrder.mem_toRingOfIntegers_intAddMulOrder]
  constructor
  · rintro ⟨a, b, hab⟩
    let b' : 𝓞 L := ⟨b.1, b.2⟩
    refine ⟨a, b', RingOfIntegers.ext ?_⟩
    have hL : (x : L) = (a : L) + (m : L) * b.1 := congrArg Subtype.val hab
    rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, map_add, map_mul,
      map_intCast, map_natCast]; exact hL
  · rintro ⟨a, b, hab⟩
    exact ⟨a, ⟨(b : L), b.2⟩, Subtype.ext (by simpa using congrArg (fun z : 𝓞 L ↦ (z : L)) hab)⟩

/-- Non-maximality criterion for `congruenceSubring L m`: for an algebraic extension `L / ℚ` and
`1 ≤ m`, `congruenceSubring L m ≠ ⊤` if and only if `2 ≤ m` and `L ≠ ℚ` (i.e. `algebraMap ℚ L` is
not surjective). -/
theorem congruenceSubring_ne_top_iff {L : Type*} [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L]
    {m : ℕ} (hm : 1 ≤ m) :
    congruenceSubring L m ≠ ⊤ ↔ 2 ≤ m ∧ ¬ Function.Surjective (algebraMap ℚ L) := by
  constructor
  · intro hne
    refine ⟨?_, fun hsurj ↦ hne (top_unique fun x _ ↦ ?_)⟩
    · by_contra hm2; have hm1 : m = 1 := by omega
      subst hm1; exact hne (congruenceSubring_one_eq_top L)
    · obtain ⟨q, hq⟩ := hsurj x.1
      obtain ⟨k, hk⟩ :=
        IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_algebraMap_iff.mp (hq ▸ x.2))
      refine ⟨k, 0, Subtype.ext ?_⟩
      change x.1 = (k : L) + (m : L) * 0; rw [mul_zero, add_zero, ← hq, ← hk]; simp
  · rintro ⟨hm2, hnsurj⟩ htop
    have hex : ∃ α : L, α ∉ Set.range (algebraMap ℚ L) := by
      by_contra h; push Not at h; exact hnsurj h
    obtain ⟨α, hα⟩ := hex
    let L₀ : IntermediateField ℚ L := IntermediateField.adjoin ℚ {α}
    have hfin : FiniteDimensional ℚ L₀ :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic α).isIntegral
    have : NumberField L₀ := { to_finiteDimensional := hfin }
    have hdeg : 2 ≤ Module.finrank ℚ L₀ := by
      have hpos : 0 < Module.finrank ℚ L₀ := Module.finrank_pos
      have hne1 : Module.finrank ℚ L₀ ≠ 1 := fun h1 ↦
        hα (IntermediateField.mem_bot.mp
          ((IntermediateField.finrank_eq_one_iff.mp h1) ▸
            IntermediateField.mem_adjoin_simple_self ℚ α))
      omega
    have : NeZero m := ⟨by omega⟩
    have hidx : 1 < (intAddMulOrder L₀ m).index := by
      rw [NumberFieldOrder.index_intAddMulOrder]
      calc 1 < m := by omega
        _ = m ^ 1 := (pow_one m).symm
        _ ≤ m ^ (Module.finrank ℚ L₀ - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hne_max : intAddMulOrder L₀ m ≠ maximalNumberFieldOrder L₀ := fun heq ↦ by
      have h1 : (intAddMulOrder L₀ m).index = 1 := (NumberFieldOrder.index_eq_one_iff _).mpr heq
      omega
    apply hne_max; apply NumberFieldOrder.toRingOfIntegers_injective; ext x
    have hx_mem : (⟨(x : L₀), x.2⟩ : integralClosure ℤ L₀) ∈ congruenceSubring L₀ m := by
      rw [← mem_congruenceSubring_comap_iff (L := L) hm, htop]; exact Subring.mem_top _
    refine ⟨fun _ ↦ ?_, fun _ ↦ (mem_congruenceSubring_iff_mem_intAddMulOrder x).mp hx_mem⟩
    rw [NumberFieldOrder.mem_toRingOfIntegers, maximalNumberFieldOrder_toSubalgebra]; exact x.2

/-- **Triviality of roots of unity in `congruenceSubring L m` for `m ≥ 2`.** In any algebraic
extension `L / ℚ` and any `m ≥ 2`, the only finite-order units of `congruenceSubring L m` are `1`
and `-1`. -/
theorem eq_one_or_neg_one_of_isOfFinOrder_congruenceSubring {L : Type*} [Field L] [CharZero L]
    [Algebra.IsAlgebraic ℚ L] {m : ℕ} (hm : 2 ≤ m) {u : (congruenceSubring L m)ˣ}
    (hu : IsOfFinOrder u) : u = 1 ∨ u = -1 := by
  by_contra h; push Not at h; obtain ⟨hne1, hnem1⟩ := h
  let ζ : L := ((u : congruenceSubring L m) : integralClosure ℤ L).1
  have hζ_fin : IsOfFinOrder ζ := by
    obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hu
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, by
      simpa [ζ] using congrArg (fun v : (congruenceSubring L m)ˣ ↦
        ((v : congruenceSubring L m) : integralClosure ℤ L).1) hpow⟩
  set n : ℕ := orderOf ζ
  have hn_pos : 0 < n := hζ_fin.orderOf_pos
  have hζ_ne1 : ζ ≠ 1 := fun h1 ↦ hne1 (Units.ext (Subtype.ext (Subtype.ext h1)))
  have hζ_nem1 : ζ ≠ -1 := fun hm1 ↦ hnem1 (Units.ext (Subtype.ext (Subtype.ext hm1)))
  have hn_ge3 : 3 ≤ n := by
    have hne1' : n ≠ 1 := fun h1 ↦ hζ_ne1 (orderOf_eq_one_iff.mp h1)
    have hne2' : n ≠ 2 := fun h2 ↦ by
      have hsq : ζ ^ 2 = 1 := by rw [← h2]; exact pow_orderOf_eq_one ζ
      rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · exact hζ_ne1 h1
      · exact hζ_nem1 hm1
    omega
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hprim : IsPrimitiveRoot ζ n := IsPrimitiveRoot.orderOf ζ
  let L₀ : IntermediateField ℚ L := IntermediateField.adjoin ℚ {ζ}
  have : IsCyclotomicExtension {n} ℚ L₀ :=
    hprim.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : NumberField L₀ := IsCyclotomicExtension.numberField {n} ℚ L₀
  have hprim₀ : IsPrimitiveRoot (IntermediateField.AdjoinSimple.gen ℚ ζ) n :=
    IsPrimitiveRoot.coe_submonoidClass_iff.mp hprim
  have htop_int : Algebra.adjoin ℤ {hprim₀.toInteger} = ⊤ :=
    IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hprim₀
  let gen₀ : integralClosure ℤ L₀ := ⟨(hprim₀.toInteger : L₀), hprim₀.toInteger.2⟩
  have hmem_gen : gen₀ ∈ congruenceSubring L₀ m := by
    rw [← mem_congruenceSubring_comap_iff (L := L) (by omega : 1 ≤ m)]
    have hval : (⟨algebraMap L₀ L gen₀.1,
        gen₀.2.map (IsScalarTower.toAlgHom ℤ L₀ L)⟩ : integralClosure ℤ L) =
          ((u : congruenceSubring L m) : integralClosure ℤ L) := Subtype.ext rfl
    rw [hval]; exact (u : congruenceSubring L m).2
  have hR_top : congruenceSubring L₀ m = ⊤ := top_unique fun x _ ↦ by
    have hx : (⟨x.1, x.2⟩ : 𝓞 L₀) ∈ Algebra.adjoin ℤ {hprim₀.toInteger} := by
      rw [htop_int]; trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx; obtain ⟨p, hp⟩ := hx
    have hxp : x = Polynomial.eval₂ (Int.castRingHom _) gen₀ p := by
      apply Subtype.ext
      have h1 : ((aeval hprim₀.toInteger p : 𝓞 L₀) : L₀) = x.1 :=
        congrArg (fun z : 𝓞 L₀ ↦ (z : L₀)) hp
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] at h1
      rw [Polynomial.eval₂_eq_sum_range]
      simpa [gen₀, RingOfIntegers.coe_eq_algebraMap, map_sum, map_mul, map_pow] using h1.symm
    rw [hxp, Polynomial.eval₂_eq_sum_range]
    exact Subring.sum_mem _ fun i _ ↦
      Subring.mul_mem _ (intCast_mem_congruenceSubring m _) (Subring.pow_mem _ hmem_gen i)
  have hnsurj : ¬ Function.Surjective (algebraMap ℚ L₀) := fun hsurj ↦ by
    have hdeg1 : Module.finrank ℚ L₀ = 1 := by
      have htop' : (⊥ : IntermediateField ℚ L₀) = ⊤ := top_unique fun x _ ↦ by
        obtain ⟨q, rfl⟩ := hsurj x; exact IntermediateField.algebraMap_mem _ q
      have h1 : Module.finrank ℚ (⊥ : IntermediateField ℚ L₀) =
          Module.finrank ℚ (⊤ : IntermediateField ℚ L₀) := by rw [htop']
      simpa using h1.symm
    have htot : Module.finrank ℚ L₀ = n.totient := IsCyclotomicExtension.Rat.finrank n L₀
    have := Nat.totient_pos.mpr hn_pos
    obtain ⟨k, hk⟩ := Nat.totient_even (by omega : 3 ≤ n)
    omega
  exact (congruenceSubring_ne_top_iff (L := L₀) (by omega : 1 ≤ m)).mpr ⟨hm, hnsurj⟩ hR_top

/-- Canonical isomorphism `CommGroup.torsion (congruenceSubring L m)ˣ ≃* Multiplicative (ZMod 2)`
for `m ≥ 2` and any algebraic extension `L / ℚ`. -/
private noncomputable def torsionCongruenceSubringEquivZModTwo {L : Type*} [Field L] [CharZero L]
    [Algebra.IsAlgebraic ℚ L] {m : ℕ} (hm : 2 ≤ m) :
    CommGroup.torsion (congruenceSubring L m)ˣ ≃* Multiplicative (ZMod 2) := by
  classical
  have hne : (1 : (congruenceSubring L m)ˣ) ≠ -1 := fun h ↦ by
    have hL : (1 : L) = -1 := congrArg (fun v : (congruenceSubring L m)ˣ ↦
      ((v : congruenceSubring L m) : integralClosure ℤ L).1) h
    exact two_ne_zero (by linear_combination hL : (2 : L) = 0)
  have hm1_mem : (-1 : (congruenceSubring L m)ˣ) ∈ CommGroup.torsion (congruenceSubring L m)ˣ :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by omega, by simp⟩
  let f : CommGroup.torsion (congruenceSubring L m)ˣ → Multiplicative (ZMod 2) :=
    fun t ↦ if t.1 = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 2)
  let m1 : CommGroup.torsion (congruenceSubring L m)ˣ := ⟨-1, hm1_mem⟩
  have hcases (t : CommGroup.torsion (congruenceSubring L m)ˣ) : t = 1 ∨ t = m1 := by
    rcases eq_one_or_neg_one_of_isOfFinOrder_congruenceSubring hm t.2 with h1 | hm1
    · exact Or.inl (Subtype.ext h1)
    · exact Or.inr (Subtype.ext hm1)
  have hf1 : f 1 = 1 := by simp [f]
  have hfm1 : f m1 = Multiplicative.ofAdd (1 : ZMod 2) := by simp [f, m1, hne.symm]
  have hm1_sq : m1 * m1 = 1 :=
    Subtype.ext (by change (-1 : (congruenceSubring L m)ˣ) * -1 = 1; simp)
  exact
    { toFun := f
      invFun := fun z ↦ if Multiplicative.toAdd z = 0 then 1 else m1
      left_inv := fun t ↦ by
        rcases hcases t with rfl | rfl
        · simp [hf1]
        · simp [hfm1]
      right_inv := fun z ↦ by
        have hz : Multiplicative.toAdd z = 0 ∨ Multiplicative.toAdd z = 1 := by
          generalize Multiplicative.toAdd z = a; fin_cases a
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hz with h0 | h1
        · simp only [h0, ↓reduceIte, hf1]
          exact (Multiplicative.toAdd.injective (by simpa using h0)).symm
        · have h10 : Multiplicative.toAdd z ≠ 0 := by rw [h1]; decide
          simp only [h10, ↓reduceIte, hfm1]
          exact (Multiplicative.toAdd.injective (by simpa using h1)).symm
      map_mul' := fun a b ↦ by
        rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl
        · simp [hf1]
        · simp [hf1, hfm1]
        · simp [hf1, hfm1]
        · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
          rw [hm1_sq, hf1, hfm1, ← ofAdd_add, h11, ofAdd_zero] }

/-- For `m ≥ 2` and any algebraic extension `L / ℚ`, the torsion subgroup of
`(congruenceSubring L m)ˣ` has cardinality `2` (consisting solely of `{1, -1}`). -/
theorem natCard_torsion_congruenceSubring_units {L : Type*} [Field L] [CharZero L]
    [Algebra.IsAlgebraic ℚ L] {m : ℕ} (hm : 2 ≤ m) :
    Nat.card (CommGroup.torsion (congruenceSubring L m)ˣ) = 2 := by
  rw [Nat.card_congr (torsionCongruenceSubringEquivZModTwo (L := L) hm).toEquiv,
    Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card]

/-- **Dirichlet unit theorem for congruence subrings `R_{m, L}` (`m ≥ 2`).** For any number field
`L` and `m ≥ 2`, `(congruenceSubring L m)ˣ` is isomorphic to
`Multiplicative (ZMod 2) × Multiplicative (Fin (NumberField.Units.rank L) → ℤ)`. -/
theorem congruenceSubring_units_equiv {L : Type*} [Field L] [NumberField L] {m : ℕ} (hm : 2 ≤ m) :
    Nonempty ((congruenceSubring L m)ˣ ≃*
      Multiplicative (ZMod 2) × Multiplicative (Fin (NumberField.Units.rank L) → ℤ)) := by
  have : NeZero m := ⟨by omega⟩
  let O := intAddMulOrder L m
  let eRing : congruenceSubring L m ≃+* O.toSubalgebra :=
    { toFun := fun x ↦ ⟨x.1.1, (NumberFieldOrder.mem_toRingOfIntegers O).mp
        ((mem_congruenceSubring_iff_mem_intAddMulOrder ⟨x.1.1, x.1.2⟩).mp x.2)⟩
      invFun := fun y ↦ ⟨⟨y.1, O.le_ringOfIntegers y.2⟩,
        (mem_congruenceSubring_iff_mem_intAddMulOrder ⟨y.1, O.le_ringOfIntegers y.2⟩).mpr
          ((NumberFieldOrder.mem_toRingOfIntegers O).mpr y.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let eUnits : (congruenceSubring L m)ˣ ≃* (O.toSubalgebra)ˣ := Units.mapEquiv eRing.toMulEquiv
  obtain ⟨eDir⟩ := order_units_mulEquiv_torsion_prod O
  exact ⟨(eUnits.trans eDir).trans
    (((torsionCongr eUnits.symm).trans (torsionCongruenceSubringEquivZModTwo hm)).prodCongr
      (MulEquiv.refl _))⟩

end CongruenceSubring

/-! ### Part 4: CM non-maximal subring unit index theorem -/

section CMSubringUnits

/-- Complex conjugation on `integralClosure ℤ L` for a CM extension `L / K`. -/
noncomputable def complexConjIntegralClosure (K L : Type*) [Field K]
    [IsTotallyReal K] [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L] [IsTotallyComplex L]
    [Algebra K L] [Algebra.IsQuadraticExtension K L] :
    integralClosure ℤ L ≃+* integralClosure ℤ L :=
  let : Algebra.IsIntegral ℚ L := Algebra.IsAlgebraic.isIntegral
  let : IsCMField L := IsCMField.ofCMExtension K L
  let σ : L →ₐ[ℤ] L :=
    { toRingHom := (IsCMField.complexConj L).toRingHom, commutes' := fun n ↦ by simp }
  { toFun := fun x ↦ ⟨σ x.1, x.2.map σ⟩
    invFun := fun x ↦ ⟨σ x.1, x.2.map σ⟩
    left_inv := fun x ↦ Subtype.ext (IsCMField.complexConj_apply_apply L x.1)
    right_inv := fun x ↦ Subtype.ext (IsCMField.complexConj_apply_apply L x.1)
    map_mul' := fun _ _ ↦ Subtype.ext (map_mul σ _ _)
    map_add' := fun _ _ ↦ Subtype.ext (map_add σ _ _) }

/-- Complex conjugation on a conjugation-stable subring `O ≤ integralClosure ℤ L`. -/
noncomputable def complexConjSubring (K : Type*) {L : Type*} [Field K]
    [IsTotallyReal K] [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L] [IsTotallyComplex L]
    [Algebra K L] [Algebra.IsQuadraticExtension K L]
    (O : Subring (integralClosure ℤ L))
    (hO : ∀ x ∈ O, complexConjIntegralClosure K L x ∈ O) :
    O ≃+* O where
  toFun x := ⟨complexConjIntegralClosure K L x.1, hO x.1 x.2⟩
  invFun x := ⟨complexConjIntegralClosure K L x.1, hO x.1 x.2⟩
  left_inv x := by
    let : Algebra.IsIntegral ℚ L := Algebra.IsAlgebraic.isIntegral
    let : IsCMField L := IsCMField.ofCMExtension K L
    exact Subtype.ext (Subtype.ext (IsCMField.complexConj_apply_apply L x.1.1))
  right_inv x := by
    let : Algebra.IsIntegral ℚ L := Algebra.IsAlgebraic.isIntegral
    let : IsCMField L := IsCMField.ofCMExtension K L
    exact Subtype.ext (Subtype.ext (IsCMField.complexConj_apply_apply L x.1.1))
  map_mul' _ _ := Subtype.ext ((complexConjIntegralClosure K L).map_mul _ _)
  map_add' _ _ := Subtype.ext ((complexConjIntegralClosure K L).map_add _ _)

/-- The subgroup of units of a subring `O ≤ integralClosure ℤ L` lying in the totally real base
field `K`. -/
def realUnitsSubgroup (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    (O : Subring (integralClosure ℤ L)) : Subgroup Oˣ where
  carrier := {u : Oˣ | (((u : O) : integralClosure ℤ L) : L) ∈ Set.range (algebraMap K L)}
  mul_mem' := by rintro _ _ ⟨a, ha⟩ ⟨b, hb⟩; exact ⟨a * b, by simp [ha, hb]⟩
  one_mem' := ⟨1, by simp⟩
  inv_mem' := by
    rintro u ⟨a, ha⟩; refine ⟨a⁻¹, ?_⟩
    have hmul : (((u : O) : integralClosure ℤ L) : L) *
        ((((u⁻¹ : Oˣ) : O) : integralClosure ℤ L) : L) = 1 :=
      congrArg (fun v : O ↦ (v.1 : L)) u.mul_inv
    rw [map_inv₀, ha]; exact (eq_inv_of_mul_eq_one_right hmul).symm

/-- Definitional carrier characterization of `NumberField.realUnitsSubgroup`. -/
theorem realUnitsSubgroup_def (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    (O : Subring (integralClosure ℤ L)) :
    (realUnitsSubgroup K O : Set Oˣ) =
      {u : Oˣ | (((u : O) : integralClosure ℤ L) : L) ∈ Set.range (algebraMap K L)} := rfl

@[simp]
theorem mem_realUnitsSubgroup_iff {K L : Type*} [Field K] [Field L] [Algebra K L]
    {O : Subring (integralClosure ℤ L)} {u : Oˣ} :
    u ∈ realUnitsSubgroup K O ↔
      (((u : O) : integralClosure ℤ L) : L) ∈ Set.range (algebraMap K L) := Iff.rfl

section CMExtensionTheorems

variable {K L : Type*} [Field K] [IsTotallyReal K]
  [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L] [IsTotallyComplex L]
  [Algebra K L] [Algebra.IsQuadraticExtension K L]

@[simp]
theorem coe_complexConjIntegralClosure (x : integralClosure ℤ L) :
    ((complexConjIntegralClosure K L x : integralClosure ℤ L) : L) =
      let : Algebra.IsIntegral ℚ L := Algebra.IsAlgebraic.isIntegral
      let : IsCMField L := IsCMField.ofCMExtension K L
      IsCMField.complexConj L x.1 := rfl

@[simp]
theorem complexConjIntegralClosure_symm :
    (complexConjIntegralClosure K L).symm = complexConjIntegralClosure K L := rfl

@[simp]
theorem coe_complexConjSubring {O : Subring (integralClosure ℤ L)}
    (hO : ∀ x ∈ O, complexConjIntegralClosure K L x ∈ O) (x : O) :
    (complexConjSubring K O hO x : integralClosure ℤ L) =
      complexConjIntegralClosure K L (x : integralClosure ℤ L) := rfl

@[simp]
theorem complexConjSubring_symm {O : Subring (integralClosure ℤ L)}
    (hO : ∀ x ∈ O, complexConjIntegralClosure K L x ∈ O) :
    (complexConjSubring K O hO).symm = complexConjSubring K O hO := rfl

/-- An element of `Oˣ` lies in `realUnitsSubgroup K O` if and only if it is fixed by
`Units.mapEquiv (complexConjSubring K O hO).toMulEquiv`. -/
theorem mem_realUnitsSubgroup_iff_complexConj_eq {O : Subring (integralClosure ℤ L)}
    (hO : ∀ x ∈ O, complexConjIntegralClosure K L x ∈ O) (u : Oˣ) :
    u ∈ realUnitsSubgroup K O ↔
      Units.mapEquiv (complexConjSubring K O hO).toMulEquiv u = u := by
  let : Algebra.IsIntegral ℚ L := Algebra.IsAlgebraic.isIntegral
  let : IsCMField L := IsCMField.ofCMExtension K L
  rw [mem_realUnitsSubgroup_iff, Units.ext_iff, Subtype.ext_iff, Subtype.ext_iff]
  change (((u : O) : integralClosure ℤ L) : L) ∈ Set.range (algebraMap K L) ↔
    IsCMField.complexConj L (((u : O) : integralClosure ℤ L) : L) =
      (((u : O) : integralClosure ℤ L) : L)
  rw [IsCMField.complexConj_eq_self_iff,
    NumberField.CMExtension.maximalRealSubfield_eq_fieldRange K L,
    RingHom.mem_fieldRange, Set.mem_range]

/-- **CM conjugate-unit ratio is torsion.** For any CM extension `L / K` and any conjugation-stable
subring `O ≤ integralClosure ℤ L`, for every `u : Oˣ` the ratio `u * (conj u)⁻¹` lies in
`CommGroup.torsion Oˣ`. -/
theorem mul_complexConj_inv_mem_torsion_of_cm (O : Subring (integralClosure ℤ L))
    (hO : ∀ x ∈ O, complexConjIntegralClosure K L x ∈ O) (u : Oˣ) :
    u * (Units.mapEquiv (complexConjSubring K O hO).toMulEquiv u)⁻¹ ∈ CommGroup.torsion Oˣ := by
  let : Algebra.IsIntegral ℚ L := Algebra.IsAlgebraic.isIntegral
  let : IsCMField L := IsCMField.ofCMExtension K L
  set w : Oˣ := u * (Units.mapEquiv (complexConjSubring K O hO).toMulEquiv u)⁻¹
  let α : L := (((w : O) : integralClosure ℤ L) : L)
  have hα_roots : ∀ γ ∈ (minpoly ℚ α).rootSet ℂ, ‖γ‖ = 1 := fun γ hγ ↦ by
    have hmem : γ ∈ Set.range (fun ψ : L →ₐ[ℚ] ℂ ↦ ψ α) := by
      rw [Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly_of_splits ℂ
        (fun _ ↦ IsAlgClosed.splits _) α]; exact hγ
    obtain ⟨ψ, rfl⟩ := hmem
    let φ : L →+* ℂ := ψ.toRingHom
    have hw_eq : α * IsCMField.complexConj L (((u : O) : integralClosure ℤ L) : L) =
        (((u : O) : integralClosure ℤ L) : L) :=
      congrArg (fun v : Oˣ ↦ (((v : O) : integralClosure ℤ L) : L))
        (inv_mul_cancel_right u (Units.mapEquiv (complexConjSubring K O hO).toMulEquiv u))
    have hnorm := congrArg Norm.norm (by
      simpa [map_mul, IsCMField.complexEmbedding_complexConj L φ] using congrArg φ hw_eq)
    rw [norm_mul, Complex.norm_conj] at hnorm
    have hu0 : φ (((u : O) : integralClosure ℤ L) : L) ≠ 0 := fun hz ↦
      u.ne_zero (Subtype.ext (Subtype.ext ((map_eq_zero_iff φ φ.injective).mp hz)))
    exact mul_right_cancel₀ (norm_pos_iff.mpr hu0).ne' (by rwa [one_mul])
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp
    (((w : O) : integralClosure ℤ L).2.forall_mem_rootSet_minpoly_norm_eq_one_iff.mp hα_roots)
  exact isOfFinOrder_iff_pow_eq_one.mpr
    ⟨n, hn, Units.ext (Subtype.ext (Subtype.ext (by simpa [α] using hpow)))⟩

/-- Equivalent multiplicative form of `NumberField.mul_complexConj_inv_mem_torsion_of_cm`: for
every `u : Oˣ`, there exists `ζ ∈ CommGroup.torsion Oˣ` with `conj u = ζ * u`. -/
theorem exists_torsion_mul_eq_complexConj_of_cm (O : Subring (integralClosure ℤ L))
    (hO : ∀ x ∈ O, complexConjIntegralClosure K L x ∈ O) (u : Oˣ) :
    ∃ ζ ∈ CommGroup.torsion Oˣ,
      Units.mapEquiv (complexConjSubring K O hO).toMulEquiv u = ζ * u := by
  let c := Units.mapEquiv (complexConjSubring K O hO).toMulEquiv
  refine ⟨c u * u⁻¹, ?_, by rw [inv_mul_cancel_right]⟩
  have h := inv_mem (mul_complexConj_inv_mem_torsion_of_cm (K := K) O hO u)
  simpa [c, mul_inv_rev, mul_comm] using h

/-- For any torsion unit `ζ ∈ CommGroup.torsion Oˣ` of a conjugation-stable subring `O` in a CM
extension `L / K`, complex conjugation sends `ζ` to `ζ⁻¹`. -/
private lemma complexConj_eq_inv_of_mem_torsion (O : Subring (integralClosure ℤ L))
    (hO : ∀ x ∈ O, complexConjIntegralClosure K L x ∈ O)
    {ζ : Oˣ} (hζ : ζ ∈ CommGroup.torsion Oˣ) :
    Units.mapEquiv (complexConjSubring K O hO).toMulEquiv ζ = ζ⁻¹ := by
  let : Algebra.IsIntegral ℚ L := Algebra.IsAlgebraic.isIntegral
  let : IsCMField L := IsCMField.ofCMExtension K L
  let φ : L →+* ℂ := Classical.choice (inferInstance : Nonempty (L →+* ℂ))
  apply Units.ext; apply Subtype.ext; apply Subtype.ext; apply φ.injective
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp ((CommGroup.mem_torsion _).mp hζ)
  have hφ_pow : (φ (((ζ : O) : integralClosure ℤ L) : L)) ^ n = 1 := by
    simpa [map_pow] using congrArg (fun v : Oˣ ↦ φ (((v : O) : integralClosure ℤ L) : L)) hpow
  have hnorm : ‖φ (((ζ : O) : integralClosure ℤ L) : L)‖ = 1 :=
    (pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne').mp
      (by rw [← norm_pow, hφ_pow, norm_one, one_pow])
  have hconj_mul : φ (((ζ : O) : integralClosure ℤ L) : L) *
      starRingEnd ℂ (φ (((ζ : O) : integralClosure ℤ L) : L)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one]
  have hinv_mul : φ (((ζ : O) : integralClosure ℤ L) : L) *
      φ ((((ζ⁻¹ : Oˣ) : O) : integralClosure ℤ L) : L) = 1 := by
    have hL : (((ζ : O) : integralClosure ℤ L) : L) *
        ((((ζ⁻¹ : Oˣ) : O) : integralClosure ℤ L) : L) = 1 :=
      congrArg (fun v : O ↦ (v.1 : L)) ζ.mul_inv
    rw [← map_mul, hL, map_one]
  have hne0 : φ (((ζ : O) : integralClosure ℤ L) : L) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hinv_mul; exact zero_ne_one hinv_mul
  exact (IsCMField.complexEmbedding_complexConj L φ _).trans
    (mul_left_cancel₀ hne0 (hconj_mul.trans hinv_mul.symm))

/-- In any locally cyclic abelian group `T`, the product of two non-squares is a square. -/
private lemma mul_mem_pow_two_of_not_mem {T : Type*} [CommGroup T]
    (hcyc : ∀ a b : T, ∃ g : T, a ∈ Subgroup.zpowers g ∧ b ∈ Subgroup.zpowers g)
    {a b : T} (ha : a ∉ (powMonoidHom 2 : T →* T).range)
    (hb : b ∉ (powMonoidHom 2 : T →* T).range) :
    a * b ∈ (powMonoidHom 2 : T →* T).range := by
  obtain ⟨g, ⟨ka, hka⟩, ⟨kb, hkb⟩⟩ := hcyc a b
  have hka' : g ^ ka = a := hka; have hkb' : g ^ kb = b := hkb
  have hka_odd : ¬ Even ka := fun ⟨m, hm⟩ ↦ ha ⟨g ^ m, by
    change (g ^ m) ^ 2 = a; rw [sq, ← zpow_add, ← hm, hka']⟩
  have hkb_odd : ¬ Even kb := fun ⟨m, hm⟩ ↦ hb ⟨g ^ m, by
    change (g ^ m) ^ 2 = b; rw [sq, ← zpow_add, ← hm, hkb']⟩
  rw [Int.not_even_iff_odd] at hka_odd hkb_odd
  obtain ⟨m, hm⟩ := hka_odd.add_odd hkb_odd
  exact ⟨g ^ m, by change (g ^ m) ^ 2 = a * b; rw [sq, ← zpow_add, ← hm, zpow_add, hka', hkb']⟩

/-- **CM non-maximal subring finite unit index.** For any CM extension `L / K` (finite or infinite
algebraic over `ℚ`) and any conjugation-stable subring `O ≤ integralClosure ℤ L`, the subgroup
`CommGroup.torsion Oˣ ⊔ realUnitsSubgroup K O` has finite index at most `2` in `Oˣ`. -/
private lemma finite_and_card_le_two_torsion_sup_realUnits (O : Subring (integralClosure ℤ L))
    (hO : ∀ x ∈ O, complexConjIntegralClosure K L x ∈ O) :
    Finite (Oˣ ⧸ (CommGroup.torsion Oˣ ⊔ realUnitsSubgroup K O)) ∧
      Nat.card (Oˣ ⧸ (CommGroup.torsion Oˣ ⊔ realUnitsSubgroup K O)) ≤ 2 := by
  let c : Oˣ ≃* Oˣ := Units.mapEquiv (complexConjSubring K O hO).toMulEquiv
  let φ : Oˣ →* CommGroup.torsion Oˣ :=
    { toFun := fun u ↦ ⟨u * (c u)⁻¹, mul_complexConj_inv_mem_torsion_of_cm (K := K) O hO u⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun u v ↦ Subtype.ext (by simp [mul_inv_rev]; ac_rfl) }
  have hker : φ.ker = realUnitsSubgroup K O := by
    ext u; rw [MonoidHom.mem_ker, Subtype.ext_iff, OneMemClass.coe_one,
      mem_realUnitsSubgroup_iff_complexConj_eq (K := K) hO u]
    change u * (c u)⁻¹ = 1 ↔ c u = u; rw [mul_inv_eq_one, eq_comm]
  have hφ_tors (ζ : CommGroup.torsion Oˣ) : φ ζ.1 = ζ ^ 2 := Subtype.ext <| by
    change ζ.1 * (c ζ.1)⁻¹ = ζ.1 ^ 2
    rw [complexConj_eq_inv_of_mem_torsion (K := K) O hO ζ.2, inv_inv, sq]
  have hmap_tors : Subgroup.map φ (CommGroup.torsion Oˣ) =
      (powMonoidHom 2 : CommGroup.torsion Oˣ →* CommGroup.torsion Oˣ).range := by
    ext t; simp only [Subgroup.mem_map, MonoidHom.mem_range, powMonoidHom_apply]
    exact ⟨fun ⟨ζ, hζ, h⟩ ↦ ⟨⟨ζ, hζ⟩, h ▸ (hφ_tors ⟨ζ, hζ⟩).symm⟩,
      fun ⟨ζ, h⟩ ↦ ⟨ζ.1, ζ.2, h ▸ hφ_tors ζ⟩⟩
  have hcyc : ∀ a b : CommGroup.torsion Oˣ,
      ∃ g : CommGroup.torsion Oˣ, a ∈ Subgroup.zpowers g ∧ b ∈ Subgroup.zpowers g := fun a b ↦ by
    let S : Subgroup (CommGroup.torsion Oˣ) := Subgroup.closure {a, b}
    have hfin_zp (x : CommGroup.torsion Oˣ) : Finite (Subgroup.zpowers x) :=
      IsOfFinOrder.finite_zpowers <| isOfFinOrder_iff_pow_eq_one.mpr <| by
        obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp ((CommGroup.mem_torsion _).mp x.2)
        exact ⟨n, hn, Subtype.ext hpow⟩
    have : Finite (Subgroup.zpowers a) := hfin_zp a
    have : Finite (Subgroup.zpowers b) := hfin_zp b
    have : Finite S := by
      let f : Subgroup.zpowers a × Subgroup.zpowers b → S := fun p ↦
        ⟨p.1.1 * p.2.1, mul_mem
          (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp)) p.1.2)
          (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp)) p.2.2)⟩
      refine Finite.of_surjective f fun s ↦ ?_
      have hle : S ≤ Subgroup.zpowers a ⊔ Subgroup.zpowers b := by
        rw [Subgroup.closure_le]; intro x hx
        rcases Set.mem_insert_iff.mp hx with rfl | hx'
        · exact Subgroup.mem_sup_left (Subgroup.mem_zpowers x)
        · rw [Set.mem_singleton_iff.mp hx']; exact Subgroup.mem_sup_right (Subgroup.mem_zpowers b)
      obtain ⟨x, hx, y, hy, hxy⟩ := Subgroup.mem_sup.mp (hle s.2)
      exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), Subtype.ext hxy⟩
    let toL : O →* L := (integralClosure ℤ L).subtype.toMonoidHom.comp O.subtype.toMonoidHom
    let emb : S →* L :=
      toL.comp ((Units.coeHom O).comp ((CommGroup.torsion Oˣ).subtype.comp S.subtype))
    have : IsCyclic S := isCyclic_of_injective_ringHom emb fun _ _ h ↦
      Subtype.ext (Subtype.ext (Units.ext (Subtype.ext (Subtype.ext h))))
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := S)
    obtain ⟨ka, hka⟩ := hg ⟨a, Subgroup.subset_closure (by simp)⟩
    obtain ⟨kb, hkb⟩ := hg ⟨b, Subgroup.subset_closure (by simp)⟩
    exact ⟨g.1, ⟨ka, congrArg Subtype.val hka⟩, ⟨kb, congrArg Subtype.val hkb⟩⟩
  set H : Subgroup Oˣ := CommGroup.torsion Oˣ ⊔ realUnitsSubgroup K O
  have hsq_mem (u v : Oˣ) (hu : u ∉ H) (hv : v ∉ H) : u * v ∈ H := by
    have hmem_iff (x : Oˣ) : x ∈ H ↔ φ x ∈ (powMonoidHom 2 : CommGroup.torsion Oˣ →* _).range := by
      rw [← hmap_tors, Subgroup.mem_map]
      refine ⟨fun hx ↦ ?_, fun ⟨t, ht, htx⟩ ↦ ?_⟩
      · obtain ⟨t, ht, r, hr, rfl⟩ := Subgroup.mem_sup.mp hx
        have hr0 : φ r = 1 := by rw [← MonoidHom.mem_ker, hker]; exact hr
        exact ⟨t, ht, by rw [map_mul, hr0, mul_one]⟩
      · have hdiff : t⁻¹ * x ∈ realUnitsSubgroup K O := by
          rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, htx, inv_mul_cancel]
        rw [show x = t * (t⁻¹ * x) by rw [mul_inv_cancel_left]]
        exact Subgroup.mul_mem_sup ht hdiff
    rw [hmem_iff] at hu hv ⊢; rw [map_mul]
    exact mul_mem_pow_two_of_not_mem hcyc hu hv
  classical
  by_cases htop : H = ⊤
  · have h1 : Nat.card (Oˣ ⧸ H) = 1 := by
      rw [← Subgroup.index_eq_card, Subgroup.index_eq_one.mpr htop]
    exact ⟨Nat.finite_of_card_ne_zero (by omega), by omega⟩
  · have hex : ∃ u₀ : Oˣ, u₀ ∉ H := by
      by_contra h; push Not at h; exact htop (top_unique fun x _ ↦ h x)
    obtain ⟨u₀, hu₀⟩ := hex
    let f : Fin 2 → Oˣ ⧸ H := fun i ↦ if i = 0 then (1 : Oˣ ⧸ H) else QuotientGroup.mk u₀
    have hf_surj : Function.Surjective f := fun q ↦ by
      obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
      by_cases hu : u ∈ H
      · exact ⟨0, by simp [f, ((QuotientGroup.eq_one_iff u).mpr hu).symm]⟩
      · refine ⟨1, ?_⟩
        simp only [f, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
        rw [QuotientGroup.eq]
        exact hsq_mem u₀⁻¹ u (fun h ↦ hu₀ (by simpa using inv_mem h)) hu
    have hfin : Finite (Oˣ ⧸ H) := Finite.of_surjective f hf_surj
    refine ⟨hfin, ?_⟩
    calc Nat.card (Oˣ ⧸ H) ≤ Nat.card (Fin 2) := Nat.card_le_card_of_surjective f hf_surj
      _ = 2 := by simp

/-- For any CM extension `L / K` and conjugation-stable subring `O ≤ integralClosure ℤ L`,
`CommGroup.torsion Oˣ ⊔ realUnitsSubgroup K O` has finite index in `Oˣ`. -/
theorem finiteIndex_torsion_sup_realUnits (O : Subring (integralClosure ℤ L))
    (hO : ∀ x ∈ O, complexConjIntegralClosure K L x ∈ O) :
    (CommGroup.torsion Oˣ ⊔ realUnitsSubgroup K O).FiniteIndex := by
  have ⟨hfin, _⟩ := finite_and_card_le_two_torsion_sup_realUnits (K := K) O hO
  exact Subgroup.finiteIndex_of_finite_quotient

/-- For any CM extension `L / K` and conjugation-stable subring `O ≤ integralClosure ℤ L`, the
index `(CommGroup.torsion Oˣ ⊔ realUnitsSubgroup K O).index` is strictly positive (`≥ 1`), ruling
out the infinite-index `Nat.card = 0` default. -/
theorem index_torsion_sup_realUnits_pos (O : Subring (integralClosure ℤ L))
    (hO : ∀ x ∈ O, complexConjIntegralClosure K L x ∈ O) :
    1 ≤ (CommGroup.torsion Oˣ ⊔ realUnitsSubgroup K O).index := by
  have : (CommGroup.torsion Oˣ ⊔ realUnitsSubgroup K O).FiniteIndex :=
    finiteIndex_torsion_sup_realUnits (K := K) O hO
  exact Nat.one_le_iff_ne_zero.mpr Subgroup.FiniteIndex.index_ne_zero

/-- **CM non-maximal subring unit index theorem.** For any CM extension `L / K` (finite or infinite
algebraic over `ℚ`) and any conjugation-stable subring `O ≤ integralClosure ℤ L`, the subgroup
`CommGroup.torsion Oˣ ⊔ realUnitsSubgroup K O` has finite index in `{1, 2}` inside `Oˣ`. -/
theorem index_torsion_sup_realUnits_le_two (O : Subring (integralClosure ℤ L))
    (hO : ∀ x ∈ O, complexConjIntegralClosure K L x ∈ O) :
    1 ≤ (CommGroup.torsion Oˣ ⊔ realUnitsSubgroup K O).index ∧
      (CommGroup.torsion Oˣ ⊔ realUnitsSubgroup K O).index ≤ 2 :=
  ⟨index_torsion_sup_realUnits_pos (K := K) O hO, by
    simpa [Subgroup.index_eq_card] using
      (finite_and_card_le_two_torsion_sup_realUnits (K := K) O hO).2⟩

/-- `congruenceSubring L m` is stable under `complexConjIntegralClosure K L`. -/
theorem complexConjIntegralClosure_mem_congruenceSubring (m : ℕ)
    {x : integralClosure ℤ L} (hx : x ∈ congruenceSubring L m) :
    complexConjIntegralClosure K L x ∈ congruenceSubring L m := by
  obtain ⟨a, b, rfl⟩ := hx
  refine ⟨a, complexConjIntegralClosure K L b, Subtype.ext ?_⟩
  let : Algebra.IsIntegral ℚ L := Algebra.IsAlgebraic.isIntegral
  let : IsCMField L := IsCMField.ofCMExtension K L
  change IsCMField.complexConj L ((a : L) + (m : L) * b.1) =
    (a : L) + (m : L) * IsCMField.complexConj L b.1
  rw [map_add, map_mul, map_intCast, map_natCast]

/-- **Corollary (level `m = 2`).** For any CM extension `L / K` (finite or infinite algebraic over
`ℚ`), every unit `u : (congruenceSubring L 2)ˣ` has its square in `Set.range (algebraMap K L)`. -/
theorem sq_mem_range_algebraMap_of_congruenceSubring_two (u : (congruenceSubring L 2)ˣ) :
    (((u ^ 2 : (congruenceSubring L 2)ˣ) : congruenceSubring L 2) : integralClosure ℤ L).1 ∈
      Set.range (algebraMap K L) := by
  have hO : ∀ x ∈ congruenceSubring L 2, complexConjIntegralClosure K L x ∈ congruenceSubring L 2 :=
    fun _ hx ↦ complexConjIntegralClosure_mem_congruenceSubring (K := K) 2 hx
  obtain ⟨ζ, hζ, hconj⟩ :=
    exists_torsion_mul_eq_complexConj_of_cm (K := K) (congruenceSubring L 2) hO u
  rcases eq_one_or_neg_one_of_isOfFinOrder_congruenceSubring (by omega : 2 ≤ 2)
      ((CommGroup.mem_torsion _).mp hζ) with h1 | hm1
  · have hfix :
        Units.mapEquiv (complexConjSubring K (congruenceSubring L 2) hO).toMulEquiv u = u := by
      simpa [h1] using hconj
    exact (mem_realUnitsSubgroup_iff (K := K)).mp
      (pow_mem ((mem_realUnitsSubgroup_iff_complexConj_eq (K := K) hO u).mpr hfix) 2)
  · have hfix_sq :
        Units.mapEquiv (complexConjSubring K (congruenceSubring L 2) hO).toMulEquiv (u ^ 2) =
          u ^ 2 := by rw [map_pow, hconj, hm1, neg_one_mul, neg_sq]
    exact (mem_realUnitsSubgroup_iff (K := K)).mp
      ((mem_realUnitsSubgroup_iff_complexConj_eq (K := K) hO (u ^ 2)).mpr hfix_sq)

/-- Every unit `u : (congruenceSubring L 2)ˣ` has `u ^ 2` lying in the image of
`(congruenceSubring K 2)ˣ`. -/
theorem exists_congruenceSubring_two_unit_eq_sq (u : (congruenceSubring L 2)ˣ) :
    ∃ v : (congruenceSubring K 2)ˣ,
      algebraMap K L (((v : congruenceSubring K 2) : integralClosure ℤ K) : K) =
        (((u ^ 2 : (congruenceSubring L 2)ˣ) : congruenceSubring L 2) : integralClosure ℤ L).1 :=
  lift_congruenceSubring_unit (by omega : 1 ≤ 2)
    (sq_mem_range_algebraMap_of_congruenceSubring_two (K := K) u)

/-- Helper: if `(z : integralClosure ℤ L') = -(m : integralClosure ℤ L') * c` for `m ≥ 1` and
`z : ℤ`, then `(m : ℤ) ∣ z`. -/
private lemma natCast_dvd_of_eq_neg_mul {L' : Type*} [Field L'] [CharZero L'] {m : ℕ} (hm : 1 ≤ m)
    {z : ℤ} {c : integralClosure ℤ L'}
    (heq : (z : integralClosure ℤ L') = -(m : integralClosure ℤ L') * c) :
    (m : ℤ) ∣ z := by
  let q : ℚ := (z : ℚ) / (m : ℚ)
  have hmL : (m : L') ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq_eq : algebraMap ℚ L' q = -c.1 := by
    have hL : (z : L') = -(m : L') * c.1 := by simpa using congrArg Subtype.val heq
    simp only [q, map_div₀, map_intCast, map_natCast]; field_simp [hmL]; linear_combination hL
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (isIntegral_algebraMap_iff.mp (hq_eq.symm ▸ c.2.neg : IsIntegral ℤ (algebraMap ℚ L' q)))
  refine ⟨k, ?_⟩
  have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hQ : (z : ℚ) = (m : ℚ) * (k : ℚ) := by
    have hk' : (k : ℚ) = (z : ℚ) / (m : ℚ) := by simpa [q] using hk
    field_simp [hmQ] at hk'; linarith
  exact_mod_cast hQ

/-- **Corollary (level `m ≥ 3`).** For any CM extension `L / K` (finite or infinite algebraic over
`ℚ`) and `3 ≤ m`, every unit `u : (congruenceSubring L m)ˣ` lies in `Set.range (algebraMap K L)`. -/
theorem mem_range_algebraMap_of_congruenceSubring_ge_three {m : ℕ} (hm : 3 ≤ m)
    (u : (congruenceSubring L m)ˣ) :
    (((u : congruenceSubring L m) : integralClosure ℤ L) : L) ∈ Set.range (algebraMap K L) := by
  have hO : ∀ x ∈ congruenceSubring L m, complexConjIntegralClosure K L x ∈ congruenceSubring L m :=
    fun _ hx ↦ complexConjIntegralClosure_mem_congruenceSubring (K := K) m hx
  obtain ⟨ζ, hζ, hconj⟩ :=
    exists_torsion_mul_eq_complexConj_of_cm (K := K) (congruenceSubring L m) hO u
  rcases eq_one_or_neg_one_of_isOfFinOrder_congruenceSubring (by omega : 2 ≤ m)
      ((CommGroup.mem_torsion _).mp hζ) with h1 | hm1
  · have hfix :
        Units.mapEquiv (complexConjSubring K (congruenceSubring L m) hO).toMulEquiv u = u := by
      simpa [h1] using hconj
    exact (mem_realUnitsSubgroup_iff (K := K)).mp
      ((mem_realUnitsSubgroup_iff_complexConj_eq (K := K) hO u).mpr hfix)
  · exfalso
    obtain ⟨a, b, hab⟩ := (u : congruenceSubring L m).2
    have hconj_val : complexConjIntegralClosure K L
        ((u : congruenceSubring L m) : integralClosure ℤ L) =
        -((u : congruenceSubring L m) : integralClosure ℤ L) := by
      simpa [hm1] using congrArg (fun v : (congruenceSubring L m)ˣ ↦
        ((v : congruenceSubring L m) : integralClosure ℤ L)) hconj
    have hsum : ((2 * a : ℤ) : integralClosure ℤ L) =
        -(m : integralClosure ℤ L) * (b + complexConjIntegralClosure K L b) := by
      let : Algebra.IsIntegral ℚ L := Algebra.IsAlgebraic.isIntegral
      let : IsCMField L := IsCMField.ofCMExtension K L
      have h1L : IsCMField.complexConj L (((u : congruenceSubring L m) : integralClosure ℤ L) : L) +
          (((u : congruenceSubring L m) : integralClosure ℤ L) : L) = 0 :=
        congrArg Subtype.val (by rw [hconj_val, neg_add_cancel] :
          complexConjIntegralClosure K L ((u : congruenceSubring L m) : integralClosure ℤ L) +
            ((u : congruenceSubring L m) : integralClosure ℤ L) = 0)
      have habL : (((u : congruenceSubring L m) : integralClosure ℤ L) : L) =
          (a : L) + (m : L) * b.1 := congrArg Subtype.val hab
      rw [habL, map_add, map_mul, map_intCast, map_natCast] at h1L
      apply Subtype.ext
      change ((2 * a : ℤ) : L) = -(m : L) * (b.1 + IsCMField.complexConj L b.1)
      push_cast; linear_combination h1L
    have hm_dvd_2a : (m : ℤ) ∣ 2 * a := natCast_dvd_of_eq_neg_mul (by omega) hsum
    obtain ⟨a', b', hab'⟩ := ((u⁻¹ : (congruenceSubring L m)ˣ) : congruenceSubring L m).2
    have hprod_one : ((a * a' - 1 : ℤ) : integralClosure ℤ L) =
        -(m : integralClosure ℤ L) * ((a : integralClosure ℤ L) * b' +
          (a' : integralClosure ℤ L) * b + (m : integralClosure ℤ L) * b * b') := by
      have hmul : ((u : congruenceSubring L m) : integralClosure ℤ L) *
          (((u⁻¹ : (congruenceSubring L m)ˣ) : congruenceSubring L m) : integralClosure ℤ L) = 1 :=
        congrArg Subtype.val u.mul_inv
      rw [hab, hab'] at hmul; push_cast; linear_combination hmul
    have hm_dvd_aa' : (m : ℤ) ∣ a * a' - 1 := natCast_dvd_of_eq_neg_mul (by omega) hprod_one
    have hm_dvd_2 : (m : ℤ) ∣ 2 := by
      rw [show (2 : ℤ) = 2 * a * a' - 2 * (a * a' - 1) by ring]
      exact dvd_sub (dvd_mul_of_dvd_left hm_dvd_2a a') (dvd_mul_of_dvd_right hm_dvd_aa' 2)
    have hle : (m : ℤ) ≤ 2 := Int.le_of_dvd (by omega) hm_dvd_2
    omega

end CMExtensionTheorems

/-- **Unit group isomorphism at level `m ≥ 3` for CM extensions.** For any CM extension `L / K`
and `3 ≤ m`, the inclusion `congruenceSubring K m →+* congruenceSubring L m` induces an isomorphism
on unit groups `(congruenceSubring K m)ˣ ≃* (congruenceSubring L m)ˣ`. -/
noncomputable def congruenceSubringUnitsEquivOfCM (K L : Type*) [Field K]
    [IsTotallyReal K] [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L]
    [IsTotallyComplex L] [Algebra K L] [Algebra.IsQuadraticExtension K L]
    {m : ℕ} (hm : 3 ≤ m) :
    (congruenceSubring K m)ˣ ≃* (congruenceSubring L m)ˣ :=
  let ι : congruenceSubring K m →+* congruenceSubring L m :=
    { toFun := fun x ↦ ⟨⟨algebraMap K L x.1.1, x.1.2.map (IsScalarTower.toAlgHom ℤ K L)⟩,
        (mem_congruenceSubring_comap_iff (by omega : 1 ≤ m) x.1).mpr x.2⟩
      map_one' := Subtype.ext (Subtype.ext (map_one _))
      map_mul' := fun _ _ ↦ Subtype.ext (Subtype.ext (map_mul _ _ _))
      map_zero' := Subtype.ext (Subtype.ext (map_zero _))
      map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (map_add _ _ _)) }
  have hι_inj : Function.Injective ι := fun _ _ h ↦
    Subtype.ext (Subtype.ext ((algebraMap K L).injective
      (congrArg (fun z : congruenceSubring L m ↦ z.1.1) h)))
  MulEquiv.ofBijective (Units.map ι.toMonoidHom)
    ⟨Units.map_injective hι_inj, fun u ↦ by
      obtain ⟨v, hv⟩ := lift_congruenceSubring_unit (by omega : 1 ≤ m)
        (mem_range_algebraMap_of_congruenceSubring_ge_three (K := K) hm u)
      exact ⟨v, Units.ext (Subtype.ext (Subtype.ext hv))⟩⟩

/-- Forward coercion of `NumberField.congruenceSubringUnitsEquivOfCM`: every unit `v` of
`congruenceSubring K m` maps to `algebraMap K L v` in `L`. -/
@[simp]
theorem coe_congruenceSubringUnitsEquivOfCM {K L : Type*} [Field K]
    [IsTotallyReal K] [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L]
    [IsTotallyComplex L] [Algebra K L] [Algebra.IsQuadraticExtension K L]
    {m : ℕ} (hm : 3 ≤ m) (v : (congruenceSubring K m)ˣ) :
    ((((congruenceSubringUnitsEquivOfCM K L hm v : (congruenceSubring L m)ˣ) :
      congruenceSubring L m) : integralClosure ℤ L) : L) =
      algebraMap K L (((v : congruenceSubring K m) : integralClosure ℤ K) : K) := rfl

/-- Inverse coercion of `NumberField.congruenceSubringUnitsEquivOfCM`: `algebraMap K L` sends
`(congruenceSubringUnitsEquivOfCM K L hm).symm u` back to `u` in `L`. -/
@[simp]
theorem algebraMap_coe_congruenceSubringUnitsEquivOfCM_symm {K L : Type*} [Field K]
    [IsTotallyReal K] [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L]
    [IsTotallyComplex L] [Algebra K L] [Algebra.IsQuadraticExtension K L]
    {m : ℕ} (hm : 3 ≤ m) (u : (congruenceSubring L m)ˣ) :
    algebraMap K L (((((congruenceSubringUnitsEquivOfCM K L hm).symm u :
      (congruenceSubring K m)ˣ) : congruenceSubring K m) : integralClosure ℤ K) : K) =
      (((u : congruenceSubring L m) : integralClosure ℤ L) : L) := by
  simpa only [coe_congruenceSubringUnitsEquivOfCM] using
    congrArg (fun w : (congruenceSubring L m)ˣ ↦
      (((w : congruenceSubring L m) : integralClosure ℤ L) : L))
      ((congruenceSubringUnitsEquivOfCM K L hm).apply_symm_apply u)

end CMSubringUnits

/-! ### Part 5: Siegel's four-squares theorem for arbitrary totally real algebraic fields -/

section TotallyRealFourSquares

/-- Every real embedding of an intermediate field `E` of a totally real algebraic field `K` extends
to a real embedding `K →+* ℝ`. -/
private lemma exists_real_embedding_extending {K : Type*} [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] [IsTotallyReal K] (E : IntermediateField ℚ K) (σ : E →+* ℝ) :
    ∃ τ : K →+* ℝ, τ.comp E.val.toRingHom = σ := by
  let φ : E →+* ℂ := Complex.ofRealHom.comp σ
  have : Algebra.IsAlgebraic E K := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  let ψ : K →+* ℂ := NumberField.ComplexEmbedding.lift K φ
  have hψ_real : NumberField.ComplexEmbedding.IsReal ψ := IsTotallyReal.complexEmbedding_isReal ψ
  refine ⟨NumberField.ComplexEmbedding.IsReal.embedding hψ_real,
    RingHom.ext fun x ↦ Complex.ofReal_injective ?_⟩
  exact (NumberField.ComplexEmbedding.IsReal.coe_embedding_apply hψ_real (E.val x)).trans
    (RingHom.congr_fun (NumberField.ComplexEmbedding.lift_comp_algebraMap K φ) x)

/-- **Siegel's four-squares theorem (totally positive form) for arbitrary totally real algebraic
fields.** In any totally real algebraic field `K / ℚ` (finite or infinite), an element `a : K` is
positive under every real embedding `K →+* ℝ` if and only if `a ≠ 0` and `a` is a sum of four
squares in `K`. -/
theorem isTotallyPositive_iff_exists_sum_four_squares {K : Type*} [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] [IsTotallyReal K] (a : K) :
    (∀ σ : K →+* ℝ, 0 < σ a) ↔
      a ≠ 0 ∧ ∃ s₁ s₂ s₃ s₄ : K, a = s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2 + s₄ ^ 2 := by
  constructor
  · intro hpos
    have ha_ne : a ≠ 0 := by
      rintro rfl
      let φ : K →+* ℂ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
      have h := hpos (NumberField.ComplexEmbedding.IsReal.embedding
        (IsTotallyReal.complexEmbedding_isReal φ))
      rw [map_zero] at h; exact lt_irrefl 0 h
    let E : IntermediateField ℚ K := IntermediateField.adjoin ℚ {a}
    have hfin : FiniteDimensional ℚ E :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
    have : NumberField E := { to_finiteDimensional := hfin }
    have : Small.{0} E := Module.Finite.small (R := ℚ) (M := E)
    let e : Shrink.{0} E ≃+* E := Shrink.ringEquiv E
    have : NumberField (Shrink.{0} E) := NumberField.of_ringEquiv E (Shrink.{0} E) e.symm
    let aE : E := ⟨a, IntermediateField.mem_adjoin_simple_self ℚ a⟩
    let a₀ : Shrink.{0} E := e.symm aE
    have ha₀_ne : a₀ ≠ 0 := fun h0 ↦ ha_ne <| by
      simpa [a₀, aE] using congrArg (fun x ↦ (e x : K)) h0
    have hpos₀ : ∀ w : {w : InfinitePlace (Shrink.{0} E) // w.IsReal},
        0 < InfinitePlace.embedding_of_isReal w.2 a₀ := fun w ↦ by
      obtain ⟨τ, hτ⟩ := exists_real_embedding_extending E
        ((InfinitePlace.embedding_of_isReal w.2).comp e.symm.toRingHom)
      have hτa : τ a = InfinitePlace.embedding_of_isReal w.2 a₀ := by
        simpa [a₀, aE] using RingHom.congr_fun hτ aE
      rw [← hτa]; exact hpos τ
    obtain ⟨_, s₁, s₂, s₃, s₄, hs⟩ := (FirstOrder.Ring.isTP_iff a₀).mp
      ((FirstOrder.Ring.isTP_iff_forall_realPlace_pos a₀).mpr ⟨ha₀_ne, hpos₀⟩)
    refine ⟨ha_ne, (e s₁ : K), (e s₂ : K), (e s₃ : K), (e s₄ : K), ?_⟩
    simpa [a₀, aE, map_add, map_pow] using congrArg (fun x : Shrink.{0} E ↦ (e x : K)) hs
  · rintro ⟨ha_ne, s₁, s₂, s₃, s₄, rfl⟩ σ
    have hnn : 0 ≤ σ (s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2 + s₄ ^ 2) := by
      simp only [map_add, map_pow]; positivity
    exact lt_of_le_of_ne hnn ((map_ne_zero_iff σ σ.injective).mpr ha_ne).symm

/-- **Siegel's four-squares theorem (totally nonnegative form) for arbitrary totally real algebraic
fields.** In any totally real algebraic field `K / ℚ`, an element `a : K` is nonnegative under
every real embedding `K →+* ℝ` if and only if `a` is a sum of four squares in `K`. -/
theorem isTotallyNonneg_iff_exists_sum_four_squares {K : Type*} [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] [IsTotallyReal K] (a : K) :
    (∀ σ : K →+* ℝ, 0 ≤ σ a) ↔ ∃ s₁ s₂ s₃ s₄ : K, a = s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2 + s₄ ^ 2 := by
  by_cases ha : a = 0
  · subst ha; exact ⟨fun _ ↦ ⟨0, 0, 0, 0, by ring⟩, fun _ σ ↦ by simp⟩
  · exact ⟨fun hnn ↦ ((isTotallyPositive_iff_exists_sum_four_squares a).mp fun σ ↦
        lt_of_le_of_ne (hnn σ) ((map_ne_zero_iff σ σ.injective).mpr ha).symm).2,
      fun ⟨_, _, _, _, h⟩ σ ↦ by rw [h]; simp only [map_add, map_pow]; positivity⟩

/-- Helper: every finite family `Fin n → K` in an algebraic extension `K / ℚ` admits a common
positive integer denominator making every entry integral over `ℤ`. -/
private lemma exists_common_pos_nat_mul_isIntegral {K : Type*} [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] {n : ℕ} (s : Fin n → K) :
    ∃ d : ℕ, 0 < d ∧ ∀ i : Fin n, IsIntegral ℤ ((d : K) * s i) := by
  have hone (x : K) : ∃ d : ℕ, 0 < d ∧ IsIntegral ℤ ((d : K) * x) := by
    obtain ⟨⟨z, hz⟩, hint⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
      (M := nonZeroDivisors ℤ) (Rₘ := ℚ) x (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
    refine ⟨z.natAbs, Int.natAbs_pos.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hz), ?_⟩
    have hint' : IsIntegral ℤ ((z : K) * x) := by
      simpa [Submonoid.smul_def, Algebra.smul_def] using hint
    rcases Int.natAbs_eq z with h | h
    · rwa [show ((z.natAbs : ℕ) : K) = (z : K) by simpa using congrArg (Int.cast (R := K)) h.symm]
    · rw [show ((z.natAbs : ℕ) : K) = -(z : K) by
        have h' : (z.natAbs : ℤ) = -z := by omega
        simpa using congrArg (Int.cast (R := K)) h', neg_mul]
      exact hint'.neg
  choose d hd hi using fun i ↦ hone (s i)
  refine ⟨∏ i : Fin n, d i, Finset.prod_pos fun i _ ↦ hd i, fun i ↦ ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  rw [show ((∏ j : Fin n, d j : ℕ) : K) * s i = (c : K) * ((d i : K) * s i) by
    rw [hc]; push_cast; ring]
  exact (isIntegral_natCast c).mul (hi i)

/-- **Integral common-denominator Siegel formula for bounded intervals.** For any totally real
algebraic field `K / ℚ`, any `x : integralClosure ℤ K`, and rational integers `a, b : ℤ` with
`0 < b`, every real embedding `σ : K →+* ℝ` satisfies `0 < σ x < a / b` if and only if there exist
`y₀, y₁, ..., y₈ : integralClosure ℤ K` with `b * x * y₀^2 ≠ 0`, `b * x * y₀^2 ≠ a * y₀^2`,
`x * y₀^2 = y₁^2 + y₂^2 + y₃^2 + y₄^2`, and `(a - b * x) * y₀^2 = y₅^2 + y₆^2 + y₇^2 + y₈^2`. -/
theorem forall_real_mem_Ioo_rat_iff_exists_sum_four_squares {K : Type*} [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] [IsTotallyReal K] (x : integralClosure ℤ K) {a b : ℤ} (hb : 0 < b) :
    (∀ σ : K →+* ℝ, 0 < σ (x : K) ∧ σ (x : K) < (a : ℝ) / (b : ℝ)) ↔
      ∃ y₀ y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ : integralClosure ℤ K,
        (b : integralClosure ℤ K) * x * y₀ ^ 2 ≠ 0 ∧
        (b : integralClosure ℤ K) * x * y₀ ^ 2 ≠ (a : integralClosure ℤ K) * y₀ ^ 2 ∧
        x * y₀ ^ 2 = y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 + y₄ ^ 2 ∧
        ((a : integralClosure ℤ K) - (b : integralClosure ℤ K) * x) * y₀ ^ 2 =
          y₅ ^ 2 + y₆ ^ 2 + y₇ ^ 2 + y₈ ^ 2 := by
  have hbR : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  constructor
  · intro hIoo
    have hpos2 : ∀ σ : K →+* ℝ, 0 < σ ((a : K) - (b : K) * (x : K)) := fun σ ↦ by
      have hlt := (lt_div_iff₀ hbR).mp (hIoo σ).2
      simpa [map_sub, map_mul, map_intCast] using
        (show (0 : ℝ) < (a : ℝ) - (b : ℝ) * σ (x : K) by linarith)
    obtain ⟨hx_ne, s₁, s₂, s₃, s₄, hs14⟩ :=
      (isTotallyPositive_iff_exists_sum_four_squares (x : K)).mp fun σ ↦ (hIoo σ).1
    obtain ⟨hab_ne, s₅, s₆, s₇, s₈, hs58⟩ :=
      (isTotallyPositive_iff_exists_sum_four_squares ((a : K) - (b : K) * (x : K))).mp hpos2
    let s : Fin 8 → K := ![s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈]
    obtain ⟨d, hd_pos, hdi⟩ := exists_common_pos_nat_mul_isIntegral s
    let y (i : Fin 8) : integralClosure ℤ K := ⟨(d : K) * s i, hdi i⟩
    have hdK : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hbK : (b : K) ≠ 0 := Int.cast_ne_zero.mpr hb.ne'
    refine ⟨(d : integralClosure ℤ K), y 0, y 1, y 2, y 3, y 4, y 5, y 6, y 7, ?_, ?_, ?_, ?_⟩
    · intro h0
      exact mul_ne_zero (mul_ne_zero hbK hx_ne) (pow_ne_zero 2 hdK)
        (by simpa using congrArg Subtype.val h0)
    · intro heq
      have hK : (b : K) * (x : K) * (d : K) ^ 2 = (a : K) * (d : K) ^ 2 := by
        simpa using congrArg Subtype.val heq
      exact mul_ne_zero hab_ne (pow_ne_zero 2 hdK) (by linear_combination -hK)
    · apply Subtype.ext
      change (x : K) * (d : K) ^ 2 =
        ((d : K) * s₁) ^ 2 + ((d : K) * s₂) ^ 2 + ((d : K) * s₃) ^ 2 + ((d : K) * s₄) ^ 2
      rw [hs14]; ring
    · apply Subtype.ext
      change ((a : K) - (b : K) * (x : K)) * (d : K) ^ 2 =
        ((d : K) * s₅) ^ 2 + ((d : K) * s₆) ^ 2 + ((d : K) * s₇) ^ 2 + ((d : K) * s₈) ^ 2
      rw [hs58]; ring
  · rintro ⟨y₀, y₁, y₂, y₃, y₄, y₅, y₆, y₇, y₈, hne0, hne_ab, heq1, heq2⟩ σ
    have hy₀_ne : (y₀ : K) ≠ 0 := fun h0 ↦ hne0 <| Subtype.ext <| by
      change (b : K) * (x : K) * (y₀ : K) ^ 2 = 0; rw [h0]; ring
    have hσy₀_sq : 0 < (σ (y₀ : K)) ^ 2 :=
      sq_pos_of_ne_zero ((map_ne_zero_iff σ σ.injective).mpr hy₀_ne)
    have hpos_of_sq {t : K} (ht : t ≠ 0) (hnn : 0 ≤ σ t * (σ (y₀ : K)) ^ 2) : 0 < σ t := by
      have h := lt_of_le_of_ne hnn
        (mul_ne_zero ((map_ne_zero_iff σ σ.injective).mpr ht) hσy₀_sq.ne').symm
      nlinarith
    have hx_pos : 0 < σ (x : K) := hpos_of_sq
      (fun h0 ↦ hne0 <| Subtype.ext <| by
        change (b : K) * (x : K) * (y₀ : K) ^ 2 = 0; rw [h0]; ring)
      (by
        have hK : (x : K) * (y₀ : K) ^ 2 =
            (y₁ : K) ^ 2 + (y₂ : K) ^ 2 + (y₃ : K) ^ 2 + (y₄ : K) ^ 2 := congrArg Subtype.val heq1
        have hR := congrArg σ hK
        simp only [map_mul, map_pow, map_add] at hR; rw [hR]; positivity)
    have hab_pos : 0 < σ ((a : K) - (b : K) * (x : K)) := hpos_of_sq
      (fun h0 ↦ hne_ab <| Subtype.ext <| by
        change (b : K) * (x : K) * (y₀ : K) ^ 2 = (a : K) * (y₀ : K) ^ 2
        rw [show (b : K) * (x : K) = (a : K) by linear_combination -h0])
      (by
        have hK : ((a : K) - (b : K) * (x : K)) * (y₀ : K) ^ 2 =
            (y₅ : K) ^ 2 + (y₆ : K) ^ 2 + (y₇ : K) ^ 2 + (y₈ : K) ^ 2 := congrArg Subtype.val heq2
        have hR := congrArg σ hK
        simp only [map_mul, map_pow, map_add] at hR; rw [hR]; positivity)
    simp only [map_sub, map_mul, map_intCast] at hab_pos
    exact ⟨hx_pos, (lt_div_iff₀ hbR).mpr (by linarith)⟩

end TotallyRealFourSquares

/-! ### Part 6: Concrete `[Nontrivial]` positive and negative witnesses -/

section Witnesses

/-- Positive witness: over `ℚ`, `congruenceSubring ℚ 2 = ⊤`. -/
theorem congruenceSubring_rat_two_eq_top : congruenceSubring ℚ 2 = ⊤ := by
  by_contra hne
  exact ((congruenceSubring_ne_top_iff (L := ℚ) (m := 2) (by omega)).mp hne).2
    Function.surjective_id

/-- Negative witness: `congruenceSubring (CyclotomicField 4 ℚ) 2 ≠ ⊤`. -/
theorem congruenceSubring_cyclotomicField_four_two_ne_top :
    congruenceSubring (CyclotomicField 4 ℚ) 2 ≠ ⊤ := by
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  rw [congruenceSubring_ne_top_iff (by omega : 1 ≤ 2)]
  refine ⟨le_rfl, fun hsurj ↦ ?_⟩
  have hdeg1 : Module.finrank ℚ (CyclotomicField 4 ℚ) = 1 := by
    have htop : (⊥ : IntermediateField ℚ (CyclotomicField 4 ℚ)) = ⊤ := top_unique fun x _ ↦ by
      obtain ⟨q, rfl⟩ := hsurj x; exact IntermediateField.algebraMap_mem _ q
    have h1 : Module.finrank ℚ (⊥ : IntermediateField ℚ (CyclotomicField 4 ℚ)) =
        Module.finrank ℚ (⊤ : IntermediateField ℚ (CyclotomicField 4 ℚ)) := by rw [htop]
    simpa using h1.symm
  have hdeg2 : Module.finrank ℚ (CyclotomicField 4 ℚ) = 2 := by
    rw [IsCyclotomicExtension.Rat.finrank 4 (CyclotomicField 4 ℚ)]; decide
  omega

/-- Positive witness for Siegel's four-squares theorem: `2 : ℚ` is a sum of four squares in `ℚ`. -/
theorem rat_two_exists_sum_four_squares :
    ∃ s₁ s₂ s₃ s₄ : ℚ, (2 : ℚ) = s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2 + s₄ ^ 2 := ⟨1, 1, 0, 0, by norm_num⟩

/-- Negative witness for Siegel's four-squares theorem: `-1 : ℚ` is not a sum of four squares in
`ℚ`. -/
theorem not_rat_neg_one_exists_sum_four_squares :
    ¬ ∃ s₁ s₂ s₃ s₄ : ℚ, (-1 : ℚ) = s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2 + s₄ ^ 2 := by
  rw [← isTotallyNonneg_iff_exists_sum_four_squares]
  intro h; have h1 := h (Rat.castHom ℝ); norm_num at h1

end Witnesses

end NumberField
