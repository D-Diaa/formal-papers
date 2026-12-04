module

public import Mathlib.RingTheory.TwoSidedIdeal.Basic
public import PaperLib.Algebra.CentralSimple.ReducedCharpoly
public import TauCeti.NumberTheory.LocalField.Unramified.Existence
public import TauCeti.RingTheory.IntegralOrder.Maximal

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.LittleWedderburn
import PaperLib.Algebra.CentralSimple.ReducedTrace
import PaperLib.NumberTheory.GlobalBrauerAdmissibility.LocalGlobalIndex
import TauCeti.Algebra.BrauerGroup.Division
import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Tower
import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
import TauCeti.NumberTheory.LocalField.Norm.Basic
import TauCeti.NumberTheory.LocalField.Unramified.Frobenius

/-!
# Unique Maximal Order and DVR Structure of a Local Division Algebra

Over a nonarchimedean local field `E`, every finite-dimensional central division `E`-algebra `D`
contains a unique maximal `𝒪[E]`-order `𝒪_D`, characterized both as the integral elements over
`𝒪[E]` and as `{x ∈ D | reducedNorm E D x ∈ 𝒪[E]}`. Moreover, `𝒪_D` is a noncommutative discrete
valuation ring whose unique maximal two-sided ideal `P_D` is generated on both sides by a
uniformizer `π` with `reducedNorm E D π` a uniformizer of `𝒪[E]`, `π ^ (deg E D) ∈ ϖ · 𝒪_Dˣ`,
residue field `𝒪_D / P_D ≃ 𝓀[F]` for the unramified extension `F / E` of degree `deg E D`, and
conjugation by `π` inducing a generator of `Gal(𝓀[F] / 𝓀[E])`.

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.IntegralOrder.localDivisionOrder`: the unique maximal `𝒪[E]`-order `𝒪_D` of a
  finite-dimensional central division `E`-algebra `D`.
- `PaperLib.IntegralOrder.localDivisionMaximalIdeal`: the unique maximal two-sided ideal `P_D` of
  `localDivisionOrder E D`.

## Main results

- `PaperLib.IntegralOrder.mem_localDivisionOrder_iff_isIntegral`: integrality characterization of
  `localDivisionOrder E D`.
- `PaperLib.IntegralOrder.isMaximalOrder_localDivisionOrder` and
  `PaperLib.IntegralOrder.eq_localDivisionOrder_of_isMaximalOrder`: existence and uniqueness of the
  maximal `𝒪[E]`-order in `D`.
- `PaperLib.IntegralOrder.isUnit_localDivisionOrder_iff_notMem_maximalIdeal`: characterization of
  units of `localDivisionOrder E D`.
- `PaperLib.IntegralOrder.exists_uniformizer_localDivisionOrder`: noncommutative DVR structure of
  `localDivisionOrder E D` (uniformizer `π`, two-sided principality of `P_D`, ramification index
  `deg E D`, residue isomorphism `𝒪_D / P_D ≃ 𝓀[F]`, and Frobenius conjugation generator).

## References

- I. Reiner, *Maximal Orders*, London Mathematical Society Monographs, New Series 28,
  Oxford University Press, 2003, §§12–14.
-/

public section

open Module Submodule Polynomial
open TauCeti TauCeti.Algebra TauCeti.IntegralOrder
open scoped ValuativeRel IsLocalRing IntermediateField

namespace PaperLib.IntegralOrder

/-! ### Part 1: Unique Maximal Order and DVR Structure on a Local Division Algebra -/

universe u v

section LocalDivisionOrder

variable {E : Type u} {D : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]
  [DivisionRing D] [Algebra E D] [Algebra.IsCentral E D] [FiniteDimensional E D]

omit [Algebra.IsCentral E D] in
/-- Every element `x : D` lies in the image of an `E`-algebra embedding `ι : L →ₐ[E] D` from a
finite nonarchimedean local field extension `L / E`. -/
private lemma exists_localField_algHom_of_mem (x : D) :
    ∃ (L : Type v) (_ : Field L) (_ : ValuativeRel L) (_ : TopologicalSpace L)
      (_ : IsNonarchimedeanLocalField L) (_ : Algebra E L) (_ : ValuativeExtension E L)
      (_ : FiniteDimensional E L) (ι : L →ₐ[E] D) (xL : L), ι xL = x := by
  classical
  let S := Algebra.adjoin E ({x} : Set D)
  have hcomm : ∀ a b : S, a * b = b * a := fun a b ↦ Subtype.ext (by
    change (a : D) * (b : D) = (b : D) * (a : D)
    have hcx : ∀ y ∈ S, y * x = x * y := fun y hy ↦
      Algebra.adjoin_induction (fun z hz ↦ by rw [Set.mem_singleton_iff.mp hz])
        (fun r ↦ Algebra.commutes r x) (fun _ _ _ _ hu hv ↦ by rw [add_mul, mul_add, hu, hv])
        (fun _ _ _ _ hu hv ↦ by rw [mul_assoc, hv, ← mul_assoc, hu, mul_assoc]) hy
    exact Algebra.adjoin_induction
      (fun z hz ↦ by rw [Set.mem_singleton_iff.mp hz]; exact (hcx b.1 b.2).symm)
      (fun r ↦ Algebra.commutes r b.1) (fun _ _ _ _ hu hv ↦ by rw [add_mul, mul_add, hu, hv])
      (fun _ _ _ _ hu hv ↦ by rw [mul_assoc, hv, ← mul_assoc, hu, mul_assoc]) a.2)
  have hinv_ex : ∀ a : S, a ≠ 0 → ∃ b : S, a * b = 1 := fun a ha ↦
    (LinearMap.injective_iff_surjective (f := LinearMap.mulLeft E a)).mp (fun u v huv ↦ by
      have h0 : a * (u - v) = 0 := by rw [mul_sub, sub_eq_zero]; exact huv
      have h0D : (a : D) * ((u - v : S) : D) = 0 := congrArg Subtype.val h0
      exact sub_eq_zero.mp (Subtype.ext ((mul_eq_zero.mp h0D).resolve_left
        (fun h ↦ ha (Subtype.ext h))))) 1
  let invFun : S → S := fun a ↦ if h : a = 0 then 0 else Classical.choose (hinv_ex a h)
  let _ : Field S :=
    { S.toRing with
      mul_comm := hcomm
      exists_pair_ne := ⟨0, 1, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩
      inv := invFun
      mul_inv_cancel := fun a ha ↦ by
        simp only [invFun, dite_eq_right, ha, not_false_eq_true]
        exact Classical.choose_spec (hinv_ex a ha)
      inv_zero := by simp [invFun]
      nnqsmul := _
      nnqsmul_def := fun _ _ ↦ rfl
      qsmul := _
      qsmul_def := fun _ _ ↦ rfl }
  let L : IntermediateField E S := ⊤
  let _ := TauCeti.finiteIntermediateFieldValuativeRel E S L
  let _ := TauCeti.finiteIntermediateFieldTopology E S L
  have _ := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E S L
  have _ := TauCeti.finiteIntermediateField_valuativeExtension E S L
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, S.val.comp IntermediateField.topEquiv.toAlgHom,
    ⟨⟨x, Algebra.self_mem_adjoin_singleton E x⟩, trivial⟩, rfl⟩

/-- Shifting a ring element integral over `R` by `1` preserves integrality. -/
private lemma isIntegral_one_add {R A : Type*} [CommRing R] [Nontrivial R] [Ring A] [Algebra R A]
    {z : A} (hz : IsIntegral R z) : IsIntegral R (1 + z) := by
  obtain ⟨p, hp_mon, hp_eval⟩ := hz
  refine ⟨p.comp (X - C 1), hp_mon.comp (Polynomial.monic_X_sub_C 1) (by
    rw [Polynomial.natDegree_X_sub_C]; exact one_ne_zero), ?_⟩
  rw [← Polynomial.aeval_def, Polynomial.aeval_comp]
  have h1 : Polynomial.aeval (1 + z) (X - C (1 : R)) = z := by
    simp [map_sub, Polynomial.aeval_X, map_one]
  rw [h1, Polynomial.aeval_def]; exact hp_eval

/-- In a finite extension `L / E` of nonarchimedean local fields, `x ∈ 𝒪[L] ↔ norm E x ∈ 𝒪[E]`. -/
private lemma mem_integer_iff_norm_mem_of_localField
    {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra E L] [ValuativeExtension E L] (x : L) :
    x ∈ 𝒪[L] ↔ Algebra.norm E x ∈ 𝒪[E] := by
  refine ⟨TauCeti.norm_mem_integer, fun hnorm ↦ ?_⟩
  by_cases hx0 : x = 0
  · exact hx0 ▸ zero_mem _
  let xu : Lˣ := Units.mk0 x hx0
  have h0 : 0 ≤ Multiplicative.toAdd (TauCeti.normalizedValuation E (Algebra.normUnits E xu)) := by
    have hval : ValuativeRel.valuation E ((Algebra.normUnits E xu : Eˣ) : E) ≤
        ValuativeRel.valuation E ((1 : Eˣ) : E) := by
      rw [Units.val_one, map_one]
      have hcoe : ((Algebra.normUnits E xu : Eˣ) : E) = Algebra.norm E x := by simp [xu]
      rw [hcoe]; exact (Valuation.mem_integer_iff _ _).mp hnorm
    simpa using (TauCeti.toAdd_normalizedValuation_le_iff_valuation_le 1
      (Algebra.normUnits E xu)).mpr hval
  rw [TauCeti.toAdd_normalizedValuation_norm] at h0
  have h0L : 0 ≤ Multiplicative.toAdd (TauCeti.normalizedValuation L xu) := by
    have hf : (0 : ℤ) < (TauCeti.inertiaDegree E L : ℤ) :=
      Int.natCast_pos.mpr (TauCeti.inertiaDegree_pos (K := E) (L := L))
    nlinarith
  have hleL := (TauCeti.toAdd_normalizedValuation_le_iff_valuation_le 1 xu).mp (by simpa using h0L)
  simpa [Valuation.mem_integer_iff, xu] using hleL

/-- In `D`, `x` is integral over `𝒪[E]` iff `reducedNorm E D x ∈ 𝒪[E]`. -/
private lemma isIntegral_iff_reducedNorm_mem (x : D) :
    IsIntegral 𝒪[E] x ↔ reducedNorm E D x ∈ 𝒪[E] := by
  obtain ⟨L, _, _, _, _, _, _, _, ι, xL, hxL⟩ := exists_localField_algHom_of_mem (E := E) x
  have _ : Algebra.IsAlgebraic E L := Algebra.IsAlgebraic.of_finite E L
  have hdiv_pos : 0 < deg E D / finrank E L :=
    Nat.div_pos (Nat.le_of_dvd (deg_pos E D) (finrank_dvd_deg_of_algHom E ι)) finrank_pos
  have hred : reducedNorm E D x = (Algebra.norm E xL) ^ (deg E D / finrank E L) := by
    rw [← hxL, reducedNorm_algHom_subfield E ι xL]
  have hint_iff : IsIntegral 𝒪[E] x ↔ IsIntegral 𝒪[E] xL := by
    let ιO : L →ₐ[𝒪[E]] D := ι.restrictScalars 𝒪[E]
    exact ⟨fun hx ↦ (isIntegral_algHom_iff ιO ι.injective).mp (hxL.symm ▸ hx),
      fun hx ↦ hxL ▸ hx.map ιO⟩
  have hint_L : IsIntegral 𝒪[E] xL ↔ xL ∈ 𝒪[L] := by
    have heq := TauCeti.integerRing_eq_integralClosure E L
    exact ⟨fun h ↦ by rwa [heq],
      fun h ↦ by change xL ∈ (integralClosure 𝒪[E] L).toSubring; rwa [← heq]⟩
  rw [hint_iff, hint_L, mem_integer_iff_norm_mem_of_localField (E := E), hred]
  refine ⟨fun h ↦ pow_mem h _, fun hpow ↦ ?_⟩
  have hint_norm : IsIntegral 𝒪[E] (Algebra.norm E xL) :=
    ⟨X ^ (deg E D / finrank E L) - C ⟨_, hpow⟩, Polynomial.monic_X_pow_sub_C _ hdiv_pos.ne', by
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      exact sub_self _⟩
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_norm
  exact hy ▸ y.2

/-- If `x : D` is integral over `𝒪[E]`, then `reducedCharpoly E x` lifts to a monic polynomial in
`𝒪[E][X]`. -/
private lemma exists_reducedCharpoly_eq_map_of_isIntegral {x : D} (hx : IsIntegral 𝒪[E] x) :
    ∃ P : 𝒪[E][X], P.Monic ∧ P.map (algebraMap 𝒪[E] E) = reducedCharpoly E x := by
  obtain ⟨L, _, _, _, _, _, _, _, ι, xL, hxL⟩ := exists_localField_algHom_of_mem (E := E) x
  have _ : Algebra.IsAlgebraic E L := Algebra.IsAlgebraic.of_finite E L
  have hxL_int : IsIntegral 𝒪[E] xL :=
    (isIntegral_algHom_iff (ι.restrictScalars 𝒪[E]) ι.injective).mp (hxL.symm ▸ hx)
  have hxL_mem : xL ∈ 𝒪[L] := by rw [TauCeti.integerRing_eq_integralClosure E L]; exact hxL_int
  let y : 𝒪[L] := ⟨xL, hxL_mem⟩
  have hy_int : IsIntegral 𝒪[E] y := Algebra.IsIntegral.isIntegral y
  let _ : IsScalarTower 𝒪[E] E L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : IsScalarTower 𝒪[E] 𝒪[L] L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hp_map : (minpoly 𝒪[E] y).map (algebraMap 𝒪[E] E) = minpoly E xL :=
    (minpoly.isIntegrallyClosed_eq_field_fractions E L hy_int).symm
  refine ⟨minpoly 𝒪[E] y ^ (deg E D / (minpoly E xL).natDegree), (minpoly.monic hy_int).pow _, ?_⟩
  rw [Polynomial.map_pow, hp_map, ← hxL, reducedCharpoly_algHom_subfield_minpoly E ι xL]

omit [TopologicalSpace E] [IsNonarchimedeanLocalField E] in
/-- If `x, y : D` with `x ≠ 0` and `v(Nrd y) ≤ v(Nrd x)`, then `Nrd (x⁻¹ * y) ∈ 𝒪[E]`. -/
private lemma reducedNorm_inv_mul_mem_of_val_le {x y : D} (hx0 : x ≠ 0)
    (hle : ValuativeRel.valuation E (reducedNorm E D y) ≤
      ValuativeRel.valuation E (reducedNorm E D x)) :
    reducedNorm E D (x⁻¹ * y) ∈ 𝒪[E] := by
  have hnx0 : reducedNorm E D x ≠ 0 := (isUnit_iff_reducedNorm_ne_zero E x).mp (Ne.isUnit hx0)
  have hvx : 0 < ValuativeRel.valuation E (reducedNorm E D x) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hnx0)
  rw [Valuation.mem_integer_iff, map_mul, map_inv₀, map_mul, map_inv₀]
  calc (ValuativeRel.valuation E (reducedNorm E D x))⁻¹ *
        ValuativeRel.valuation E (reducedNorm E D y)
      ≤ (ValuativeRel.valuation E (reducedNorm E D x))⁻¹ *
        ValuativeRel.valuation E (reducedNorm E D x) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hvx.le)
    _ = 1 := inv_mul_cancel₀ hvx.ne'

variable (E D) in
/-- The **unique maximal `𝒪[E]`-order** `𝒪_D` of a finite-dimensional central division algebra `D`
over a nonarchimedean local field `E`, consisting of all `x : D` with `reducedNorm E D x ∈ 𝒪[E]`
(equivalently, all elements of `D` integral over `𝒪[E]`). -/
noncomputable def localDivisionOrder : Subalgebra 𝒪[E] D where
  carrier := {x : D | reducedNorm E D x ∈ 𝒪[E]}
  mul_mem' {x y} hx hy := by
    change reducedNorm E D (x * y) ∈ 𝒪[E]; rw [map_mul]; exact mul_mem hx hy
  add_mem' {x y} hx hy := by
    change reducedNorm E D (x + y) ∈ 𝒪[E]
    by_cases hx0 : x = 0
    · simpa [hx0] using hy
    by_cases hy0 : y = 0
    · simpa [hy0] using hx
    rcases le_total (ValuativeRel.valuation E (reducedNorm E D y))
        (ValuativeRel.valuation E (reducedNorm E D x)) with hle | hle
    · have h1 : reducedNorm E D (1 + x⁻¹ * y) ∈ 𝒪[E] := (isIntegral_iff_reducedNorm_mem _).mp
        (isIntegral_one_add ((isIntegral_iff_reducedNorm_mem _).mpr
          (reducedNorm_inv_mul_mem_of_val_le hx0 hle)))
      have heq : x + y = x * (1 + x⁻¹ * y) := by
        rw [mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hx0, one_mul]
      rw [heq, map_mul]; exact mul_mem hx h1
    · have h1 : reducedNorm E D (1 + y⁻¹ * x) ∈ 𝒪[E] := (isIntegral_iff_reducedNorm_mem _).mp
        (isIntegral_one_add ((isIntegral_iff_reducedNorm_mem _).mpr
          (reducedNorm_inv_mul_mem_of_val_le hy0 hle)))
      have heq : x + y = y * (1 + y⁻¹ * x) := by
        rw [mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hy0, one_mul, add_comm]
      rw [heq, map_mul]; exact mul_mem hy h1
  algebraMap_mem' r := by
    change reducedNorm E D (algebraMap E D (r : E)) ∈ 𝒪[E]
    rw [reducedNorm_algebraMap]; exact pow_mem r.2 _

variable (E D) in
/-- Explicit carrier set of `localDivisionOrder E D`. -/
theorem localDivisionOrder_def :
    (localDivisionOrder E D : Set D) = {x : D | reducedNorm E D x ∈ 𝒪[E]} := by rfl

/-- Membership in `localDivisionOrder E D` via the reduced norm. -/
@[simp]
theorem mem_localDivisionOrder_iff_reducedNorm_mem (x : D) :
    x ∈ localDivisionOrder E D ↔ reducedNorm E D x ∈ 𝒪[E] := by rfl

/-- Membership in `localDivisionOrder E D` via integrality over `𝒪[E]`. -/
theorem mem_localDivisionOrder_iff_isIntegral (x : D) :
    x ∈ localDivisionOrder E D ↔ IsIntegral 𝒪[E] x :=
  (isIntegral_iff_reducedNorm_mem x).symm

variable (E D) in
/-- `localDivisionOrder E D` is an `𝒪[E]`-order in `D`. -/
theorem isOrder_localDivisionOrder : IsOrder E (localDivisionOrder E D) := by
  rw [isOrder_iff]
  let b := Module.finBasis E D
  have hclear : ∀ i, ∃ a : 𝒪[E], a ≠ 0 ∧ (a : E) • b i ∈ localDivisionOrder E D := fun i ↦ by
    by_cases h0 : reducedNorm E D (b i) = 0
    · exact ⟨1, one_ne_zero, by simp [h0]⟩
    · obtain ⟨num, den, hden, hfrac⟩ :=
        IsFractionRing.div_surjective (A := 𝒪[E]) (reducedNorm E D (b i))
      have hden0 : den ≠ 0 := nonZeroDivisors.ne_zero hden
      have hdenE : (den : E) ≠ 0 := fun h ↦ hden0 (Subtype.ext h)
      refine ⟨den, hden0, ?_⟩
      rw [mem_localDivisionOrder_iff_reducedNorm_mem, reducedNorm_smul, ← hfrac]
      change (den : E) ^ deg E D * ((num : E) / (den : E)) ∈ 𝒪[E]
      have heq : (den : E) ^ deg E D * ((num : E) / (den : E)) =
          (den : E) ^ (deg E D - 1) * (num : E) := by
        rw [mul_div_assoc', div_eq_iff hdenE]
        calc (den : E) ^ deg E D * (num : E)
            = (den : E) ^ (deg E D - 1) * (den : E) * (num : E) := by
              rw [← pow_succ, Nat.sub_add_cancel (deg_pos E D)]
          _ = (den : E) ^ (deg E D - 1) * (num : E) * (den : E) := by ring
      rw [heq]; exact mul_mem (pow_mem den.2 _) num.2
  choose a ha0 ha_mem using hclear
  let b' := b.unitsSMul (fun i ↦ Units.mk0 (a i : E) (fun h ↦ ha0 i (Subtype.ext h)))
  have hb'_mem : ∀ i, b' i ∈ localDivisionOrder E D := fun i ↦ by
    rw [Module.Basis.unitsSMul_apply]; exact ha_mem i
  refine ⟨?_, by
    rw [eq_top_iff, ← b'.span_eq]
    exact Submodule.span_mono fun _ ⟨i, hi⟩ ↦ hi ▸ hb'_mem i⟩
  let fdual : D ≃ₗ[E] (Fin (finrank E D) → E) :=
    (LinearMap.BilinForm.toDual (PaperLib.Algebra.reducedTraceForm E D)
      (PaperLib.Algebra.nondegenerate_reducedTraceForm E D)).trans b'.dualBasis.equivFun
  let Osub : Submodule 𝒪[E] E := LinearMap.range (Algebra.linearMap 𝒪[E] E)
  have hmem_Osub : ∀ e : E, e ∈ Osub ↔ e ∈ 𝒪[E] := fun e ↦
    ⟨fun ⟨r, hr⟩ ↦ hr ▸ r.2, fun he ↦ ⟨⟨e, he⟩, rfl⟩⟩
  let M_dual : Submodule 𝒪[E] D :=
    (Submodule.pi Set.univ fun _ : Fin (finrank E D) ↦ Osub).comap
      (fdual.toLinearMap.restrictScalars 𝒪[E])
  have hle : (localDivisionOrder E D).toSubmodule ≤ M_dual := fun x hx ↦ by
    rw [Submodule.mem_comap, Submodule.mem_pi]; intro i _; rw [hmem_Osub]
    have hfi : (fdual.toLinearMap.restrictScalars 𝒪[E]) x i = reducedTrace E D (x * b' i) := by
      simp only [LinearMap.coe_restrictScalars, LinearEquiv.coe_coe, fdual,
        LinearEquiv.trans_apply, Module.Basis.equivFun_apply, Module.Basis.dualBasis_repr]
      exact (LinearMap.BilinForm.toDual_def
        (PaperLib.Algebra.nondegenerate_reducedTraceForm E D)).trans
        (PaperLib.Algebra.reducedTraceForm_apply E D x (b' i))
    rw [hfi]
    obtain ⟨P, _, hP⟩ := exists_reducedCharpoly_eq_map_of_isIntegral
      ((mem_localDivisionOrder_iff_isIntegral _).mp
        ((localDivisionOrder E D).mul_mem hx (hb'_mem i)))
    rw [reducedTrace_def, ← hP, Polynomial.coeff_map]
    exact neg_mem (P.coeff (deg E D - 1)).2
  let eDual : M_dual ≃ₗ[𝒪[E]] (Fin (finrank E D) → 𝒪[E]) :=
    { toFun := fun x i ↦ ⟨fdual x.1 i, (hmem_Osub _).mp (x.2 i trivial)⟩
      map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun r x ↦ by
        ext i; change fdual ((r : E) • x.1) i = (r : E) * fdual x.1 i; rw [map_smul]; rfl
      invFun := fun v ↦ ⟨fdual.symm (fun i ↦ (v i : E)), by
        rw [Submodule.mem_comap, Submodule.mem_pi]; intro i _
        change fdual (fdual.symm (fun j ↦ (v j : E))) i ∈ Osub
        rw [LinearEquiv.apply_symm_apply, hmem_Osub]; exact (v i).2⟩
      left_inv := fun x ↦ by ext; simp
      right_inv := fun v ↦ by ext i; simp }
  have _ : Module.Finite 𝒪[E] M_dual := Module.Finite.equiv eDual.symm
  have _ : IsNoetherian 𝒪[E] M_dual := isNoetherian_of_isNoetherianRing_of_finite 𝒪[E] M_dual
  let sub : Submodule 𝒪[E] M_dual := (localDivisionOrder E D).toSubmodule.comap M_dual.subtype
  have hmap_eq : sub.map M_dual.subtype = (localDivisionOrder E D).toSubmodule :=
    Submodule.map_comap_eq_of_le (by rw [Submodule.range_subtype]; exact hle)
  have hfg : (localDivisionOrder E D).toSubmodule.FG :=
    hmap_eq ▸ (IsNoetherian.noetherian sub).map M_dual.subtype
  exact Module.Finite.iff_fg.mpr hfg

variable (E D) in
/-- `localDivisionOrder E D` is a maximal `𝒪[E]`-order in `D`. -/
theorem isMaximalOrder_localDivisionOrder : IsMaximalOrder E (localDivisionOrder E D) :=
  isMaximalOrder_iff_maximal.mpr ⟨isOrder_localDivisionOrder E D, fun _ hΓ _ x hx ↦
    (mem_localDivisionOrder_iff_isIntegral x).mpr (hΓ.isIntegral hx)⟩

/-- Uniqueness of the maximal `𝒪[E]`-order in `D`. -/
theorem eq_localDivisionOrder_of_isMaximalOrder {Λ : Subalgebra 𝒪[E] D}
    (hΛ : IsMaximalOrder E Λ) : Λ = localDivisionOrder E D :=
  (isMaximalOrder_iff_maximal.mp hΛ).eq_of_le (isOrder_localDivisionOrder E D) fun x hx ↦
    (mem_localDivisionOrder_iff_isIntegral x).mpr (hΛ.isOrder.isIntegral hx)

private noncomputable def localDivisionOrderNorm (x : localDivisionOrder E D) : 𝒪[E] :=
  ⟨reducedNorm E D x.1, (mem_localDivisionOrder_iff_reducedNorm_mem x.1).mp x.2⟩

private lemma localDivisionOrderNorm_mul (x y : localDivisionOrder E D) :
    localDivisionOrderNorm (E := E) (x * y) =
      localDivisionOrderNorm (E := E) x * localDivisionOrderNorm (E := E) y :=
  Subtype.ext (map_mul (reducedNorm E D) x.1 y.1)

variable (E D) in
/-- The **unique maximal two-sided ideal** `P_D` of `localDivisionOrder E D`, consisting of all
`x ∈ localDivisionOrder E D` with `reducedNorm E D x ∈ 𝓂[E]`. -/
noncomputable def localDivisionMaximalIdeal : TwoSidedIdeal (localDivisionOrder E D) :=
  TwoSidedIdeal.mk'
    {x : localDivisionOrder E D | localDivisionOrderNorm (E := E) x ∈ 𝓂[E]}
    (by
      have h0 : localDivisionOrderNorm (E := E) (0 : localDivisionOrder E D) = 0 :=
        Subtype.ext (map_zero (reducedNorm E D))
      change localDivisionOrderNorm (E := E) (0 : localDivisionOrder E D) ∈ 𝓂[E]
      rw [h0]; exact Ideal.zero_mem _)
    (fun {x y} hx hy ↦ by
      change localDivisionOrderNorm (E := E) (x + y) ∈ 𝓂[E]
      by_cases hx0 : x.1 = 0
      · have hx' : x = 0 := Subtype.ext hx0; simpa [hx'] using hy
      by_cases hy0 : y.1 = 0
      · have hy' : y = 0 := Subtype.ext hy0; simpa [hy'] using hx
      rcases le_total (ValuativeRel.valuation E (reducedNorm E D y.1))
          (ValuativeRel.valuation E (reducedNorm E D x.1)) with hle | hle
      · let z : localDivisionOrder E D := ⟨1 + x.1⁻¹ * y.1,
          (localDivisionOrder E D).add_mem (localDivisionOrder E D).one_mem
            (reducedNorm_inv_mul_mem_of_val_le hx0 hle)⟩
        have heq : x + y = x * z := Subtype.ext (by
          change x.1 + y.1 = x.1 * (1 + x.1⁻¹ * y.1)
          rw [mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hx0, one_mul])
        rw [heq, localDivisionOrderNorm_mul]; exact Ideal.mul_mem_right _ _ hx
      · let z : localDivisionOrder E D := ⟨1 + y.1⁻¹ * x.1,
          (localDivisionOrder E D).add_mem (localDivisionOrder E D).one_mem
            (reducedNorm_inv_mul_mem_of_val_le hy0 hle)⟩
        have heq : x + y = y * z := Subtype.ext (by
          change x.1 + y.1 = y.1 * (1 + y.1⁻¹ * x.1)
          rw [mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hy0, one_mul, add_comm])
        rw [heq, localDivisionOrderNorm_mul]; exact Ideal.mul_mem_right _ _ hy)
    (fun {x} hx ↦ by
      change localDivisionOrderNorm (E := E) (-x) ∈ 𝓂[E]
      rw [← neg_one_mul x, localDivisionOrderNorm_mul]; exact Ideal.mul_mem_left _ _ hx)
    (fun {x y} hy ↦ by
      change localDivisionOrderNorm (E := E) (x * y) ∈ 𝓂[E]
      rw [localDivisionOrderNorm_mul]; exact Ideal.mul_mem_left _ _ hy)
    (fun {x y} hx ↦ by
      change localDivisionOrderNorm (E := E) (x * y) ∈ 𝓂[E]
      rw [localDivisionOrderNorm_mul]; exact Ideal.mul_mem_right _ _ hx)

/-- Membership in `localDivisionMaximalIdeal E D` via the reduced norm. -/
theorem mem_localDivisionMaximalIdeal_iff_reducedNorm_mem (x : localDivisionOrder E D) :
    x ∈ localDivisionMaximalIdeal E D ↔
      (⟨reducedNorm E D x.1,
        (mem_localDivisionOrder_iff_reducedNorm_mem x.1).mp x.2⟩ : 𝒪[E]) ∈ 𝓂[E] := by
  rw [localDivisionMaximalIdeal, TwoSidedIdeal.mem_mk']; rfl

/-- An element of `localDivisionOrder E D` is a unit if and only if it lies outside
`localDivisionMaximalIdeal E D`. -/
theorem isUnit_localDivisionOrder_iff_notMem_maximalIdeal (x : localDivisionOrder E D) :
    IsUnit x ↔ x ∉ localDivisionMaximalIdeal E D := by
  rw [mem_localDivisionMaximalIdeal_iff_reducedNorm_mem, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff, not_not]
  constructor
  · rintro ⟨u, hu⟩
    have h1 : localDivisionOrderNorm (E := E) x *
        localDivisionOrderNorm (E := E) (u⁻¹ : (localDivisionOrder E D)ˣ).1 = 1 := by
      rw [← localDivisionOrderNorm_mul, ← hu, Units.mul_inv]
      exact Subtype.ext (map_one (reducedNorm E D))
    exact ⟨⟨localDivisionOrderNorm (E := E) x,
      localDivisionOrderNorm (E := E) (u⁻¹ : (localDivisionOrder E D)ˣ).1,
      h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  · rintro ⟨u, hu⟩
    have hnx0 : reducedNorm E D x.1 ≠ 0 := fun h0 ↦ u.ne_zero (by rw [hu]; exact Subtype.ext h0)
    have hx0 : x.1 ≠ 0 := fun h0 ↦ hnx0 (by rw [h0, map_zero])
    have hinv_mem : x.1⁻¹ ∈ localDivisionOrder E D := by
      rw [mem_localDivisionOrder_iff_reducedNorm_mem, map_inv₀]
      have hmul : ((u : 𝒪[E]) : E) * ((u⁻¹ : 𝒪[E]ˣ) : E) = 1 := by exact_mod_cast Units.mul_inv u
      rw [congrArg Subtype.val hu] at hmul
      exact (eq_inv_of_mul_eq_one_right hmul) ▸ ((u⁻¹ : 𝒪[E]ˣ) : 𝒪[E]).2
    exact ⟨⟨x, ⟨x.1⁻¹, hinv_mem⟩, Subtype.ext (mul_inv_cancel₀ hx0),
      Subtype.ext (inv_mul_cancel₀ hx0)⟩, rfl⟩

end LocalDivisionOrder

section LocalDivisionDVR

/-- Kernel characterization of the quotient map `𝒪_D →+* 𝒪_D / P_D`. -/
private lemma mkQ_localDivisionMaximalIdeal_eq_zero_iff
    {E : Type u} {D : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [DivisionRing D] [Algebra E D] [Algebra.IsCentral E D] [FiniteDimensional E D]
    (x : localDivisionOrder E D) :
    (localDivisionMaximalIdeal E D).ringCon.mk' x = 0 ↔ x ∈ localDivisionMaximalIdeal E D :=
  (RingCon.eq (localDivisionMaximalIdeal E D).ringCon (a := x) (b := 0)).trans
    (by rw [TwoSidedIdeal.rel_iff, sub_zero])

/-- The quotient `𝒪_D / P_D` is finite and commutative (a finite field by Wedderburn's little
theorem). Proved in isolation to keep `DivisionRing`/`Field` instances diamond-free. -/
private lemma localDivisionQuotient_finite_and_comm
    {E : Type u} {D : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [DivisionRing D] [Algebra E D] [Algebra.IsCentral E D] [FiniteDimensional E D] :
    Finite (localDivisionMaximalIdeal E D).ringCon.Quotient ∧
      ∀ a b : (localDivisionMaximalIdeal E D).ringCon.Quotient, a * b = b * a := by
  classical
  let Q := (localDivisionMaximalIdeal E D).ringCon.Quotient
  let mkQ : localDivisionOrder E D →+* Q := (localDivisionMaximalIdeal E D).ringCon.mk'
  have hmkQ_surj : Function.Surjective mkQ := Quotient.mk''_surjective
  have hmkQ_ker := mkQ_localDivisionMaximalIdeal_eq_zero_iff (E := E) (D := D)
  have hFin_Q : Finite Q := by
    have _ : Module.Finite 𝒪[E] (localDivisionOrder E D) := (isOrder_localDivisionOrder E D).finite
    have _ : Module.Free 𝒪[E] (localDivisionOrder E D) := Module.free_of_finite_type_torsion_free'
    let bO := Module.Free.chooseBasis 𝒪[E] (localDivisionOrder E D)
    have hkill : ∀ r : 𝒪[E], r ∈ 𝓂[E] →
        mkQ (algebraMap 𝒪[E] (localDivisionOrder E D) r) = 0 := fun r hr ↦ by
      rw [hmkQ_ker, mem_localDivisionMaximalIdeal_iff_reducedNorm_mem]
      have hnr : (⟨reducedNorm E D (algebraMap 𝒪[E] (localDivisionOrder E D) r).1,
          (mem_localDivisionOrder_iff_reducedNorm_mem _).mp
            (algebraMap 𝒪[E] (localDivisionOrder E D) r).2⟩ : 𝒪[E]) = r ^ deg E D :=
        Subtype.ext (reducedNorm_algebraMap E (r : E))
      rw [hnr]; exact Ideal.pow_mem_of_mem 𝓂[E] hr (deg E D) (deg_pos E D)
    let liftR : 𝓀[E] → 𝒪[E] := fun x ↦ Classical.choose (IsLocalRing.residue_surjective x)
    let f : (Module.Free.ChooseBasisIndex 𝒪[E] (localDivisionOrder E D) → 𝓀[E]) → Q := fun v ↦
      ∑ i, mkQ (algebraMap 𝒪[E] (localDivisionOrder E D) (liftR (v i))) * mkQ (bO i)
    refine Finite.of_surjective f fun q ↦ ?_
    obtain ⟨y, rfl⟩ := hmkQ_surj q
    refine ⟨fun i ↦ IsLocalRing.residue 𝒪[E] (bO.repr y i), ?_⟩
    change ∑ i, mkQ (algebraMap 𝒪[E] (localDivisionOrder E D)
      (liftR (IsLocalRing.residue 𝒪[E] (bO.repr y i)))) * mkQ (bO i) = mkQ y
    conv_rhs => rw [← bO.sum_repr y]
    change _ = mkQ.toAddMonoidHom (∑ i, bO.repr y i • bO i)
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    change _ = mkQ (bO.repr y i • bO i); rw [Algebra.smul_def, mkQ.map_mul]; congr 1
    have h0 := hkill (liftR (IsLocalRing.residue 𝒪[E] (bO.repr y i)) - bO.repr y i) (by
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub,
        Classical.choose_spec (IsLocalRing.residue_surjective _), sub_self])
    rwa [RingHom.map_sub, mkQ.map_sub, sub_eq_zero] at h0
  have hQ_nontriv : Nontrivial Q := ⟨⟨mkQ 1, mkQ 0, fun h ↦ by
    rw [mkQ.map_zero, hmkQ_ker] at h
    exact ((isUnit_localDivisionOrder_iff_notMem_maximalIdeal 1).mp isUnit_one) h⟩⟩
  have hQ_inv : ∀ q : Q, q ≠ 0 → ∃ r : Q, q * r = 1 := fun q hq ↦ by
    obtain ⟨x, rfl⟩ := hmkQ_surj q
    obtain ⟨u, hu⟩ := (isUnit_localDivisionOrder_iff_notMem_maximalIdeal x).mpr
      (fun h ↦ hq ((hmkQ_ker x).mpr h))
    exact ⟨mkQ (u⁻¹ : (localDivisionOrder E D)ˣ).1,
      by rw [← mkQ.map_mul, ← hu, Units.mul_inv, mkQ.map_one]⟩
  let invQ : Q → Q := fun q ↦ if h : q = 0 then 0 else Classical.choose (hQ_inv q h)
  let hDivQ : DivisionRing Q :=
    { (inferInstance : Ring Q) with
      exists_pair_ne := exists_pair_ne Q
      inv := invQ
      mul_inv_cancel := fun q hq ↦ by
        simp only [invQ, dite_eq_right, hq, not_false_eq_true]
        exact Classical.choose_spec (hQ_inv q hq)
      inv_zero := by simp [invQ]
      nnqsmul := _
      nnqsmul_def := fun _ _ ↦ rfl
      qsmul := _
      qsmul_def := fun _ _ ↦ rfl }
  exact ⟨hFin_Q, (@Finite.divisionRing_to_field Q hDivQ hFin_Q).mul_comm⟩

/-- Shared residue-field homomorphism `𝓀[L] →ₐ[𝓀[E]] Q` induced by an embedding `ι : L →ₐ[E] D`. -/
private lemma exists_residueAlgHom_of_algHom
    {E : Type u} {D : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [DivisionRing D] [Algebra E D] [Algebra.IsCentral E D] [FiniteDimensional E D]
    {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra E L] [ValuativeExtension E L] [FiniteDimensional E L]
    (ι : L →ₐ[E] D)
    {Q : Type*} [Field Q] [Algebra 𝓀[E] Q]
    (mkQ : localDivisionOrder E D →+* Q)
    (hmkQ_ker : ∀ x : localDivisionOrder E D, mkQ x = 0 ↔ x ∈ localDivisionMaximalIdeal E D)
    (hAlg : ∀ r : 𝒪[E], algebraMap 𝓀[E] Q (IsLocalRing.residue 𝒪[E] r) =
      mkQ (algebraMap 𝒪[E] (localDivisionOrder E D) r)) :
    ∃ φ : 𝓀[L] →ₐ[𝓀[E]] Q,
      ∀ a : 𝒪[L], ∃ ha : ι (a : L) ∈ localDivisionOrder E D,
        φ (IsLocalRing.residue 𝒪[L] a) = mkQ ⟨ι (a : L), ha⟩ := by
  have _ : Algebra.IsAlgebraic E L := Algebra.IsAlgebraic.of_finite E L
  have hι_mem : ∀ a : 𝒪[L], ι (a : L) ∈ localDivisionOrder E D := fun a ↦ by
    rw [mem_localDivisionOrder_iff_isIntegral]
    have ha_int : IsIntegral 𝒪[E] (a : L) := by
      change (a : L) ∈ (integralClosure 𝒪[E] L).toSubring
      rw [← TauCeti.integerRing_eq_integralClosure E L]; exact a.2
    exact ha_int.map (ι.restrictScalars 𝒪[E])
  let ιO : 𝒪[L] →+* localDivisionOrder E D :=
    { toFun := fun a ↦ ⟨ι (a : L), hι_mem a⟩
      map_one' := Subtype.ext (map_one ι)
      map_mul' := fun a b ↦ Subtype.ext (map_mul ι a.1 b.1)
      map_zero' := Subtype.ext (map_zero ι)
      map_add' := fun a b ↦ Subtype.ext (map_add ι a.1 b.1) }
  have hloc : IsLocalHom (mkQ.comp ιO) := ⟨fun a ha ↦ by
    by_contra hnu
    have h0 : mkQ (ιO a) = 0 := by
      rw [hmkQ_ker, mem_localDivisionMaximalIdeal_iff_reducedNorm_mem]
      have hnorm_eq : (⟨reducedNorm E D (ιO a).1,
          (mem_localDivisionOrder_iff_reducedNorm_mem _).mp (ιO a).2⟩ : 𝒪[E]) =
          (Algebra.norm 𝒪[E] a) ^ (deg E D / finrank E L) := Subtype.ext (by
        change reducedNorm E D (ι (a : L)) = ((Algebra.norm 𝒪[E] a : 𝒪[E]) : E) ^ _
        rw [reducedNorm_algHom_subfield E ι (a : L), TauCeti.coe_norm_integerRing])
      have hdiv_pos : 0 < deg E D / finrank E L :=
        Nat.div_pos (Nat.le_of_dvd (deg_pos E D) (finrank_dvd_deg_of_algHom E ι)) finrank_pos
      rw [hnorm_eq]
      exact Ideal.pow_mem_of_mem 𝓂[E] ((IsLocalRing.mem_maximalIdeal _).mpr
        (by rwa [mem_nonunits_iff, TauCeti.isUnit_norm_integerRing_iff])) _ hdiv_pos
    exact ha.ne_zero h0⟩
  let φ : 𝓀[L] →ₐ[𝓀[E]] Q :=
    { IsLocalRing.ResidueField.lift (mkQ.comp ιO) with
      commutes' := fun c ↦ by
        obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective c
        rw [hAlg r]
        change IsLocalRing.ResidueField.lift (mkQ.comp ιO)
          (IsLocalRing.residue 𝒪[L] (algebraMap 𝒪[E] 𝒪[L] r)) = _
        rw [IsLocalRing.ResidueField.lift_residue_apply, RingHom.comp_apply]
        congr 1; apply Subtype.ext
        change ι (algebraMap 𝒪[E] 𝒪[L] r : L) = algebraMap E D (r : E)
        exact ι.commutes (r : E) }
  exact ⟨φ, fun a ↦ ⟨hι_mem a, IsLocalRing.ResidueField.lift_residue_apply (mkQ.comp ιO) a⟩⟩

/-- Construct the `𝓀[E]`-algebra isomorphism `(𝒪_D / P_D) ≃+* 𝓀[F]` for any unramified extension
`F / E` of degree `deg E D`. -/
private lemma exists_residueEquiv_localDivisionOrder
    (E D F : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [DivisionRing D] [Algebra E D] [Algebra.IsCentral E D] [FiniteDimensional E D]
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Algebra E F] [ValuativeExtension E F] [FiniteDimensional E F] [IsUnramified E F]
    (hfinF : finrank E F = deg E D) :
    ∃ (ι : F →ₐ[E] D)
      (e : (localDivisionMaximalIdeal E D).ringCon.Quotient ≃+* 𝓀[F]),
      (∀ a : 𝒪[F], ∃ ha : ι (a : F) ∈ localDivisionOrder E D,
        e (RingCon.mk' (localDivisionMaximalIdeal E D).ringCon ⟨ι (a : F), ha⟩) =
          IsLocalRing.residue 𝒪[F] a) ∧
      (∀ r : 𝒪[E],
        e (RingCon.mk' (localDivisionMaximalIdeal E D).ringCon
          (algebraMap 𝒪[E] (localDivisionOrder E D) r)) =
          algebraMap 𝓀[E] 𝓀[F] (IsLocalRing.residue 𝒪[E] r)) := by
  classical
  have hd_pos : 0 < deg E D := deg_pos E D
  obtain ⟨ι⟩ := TauCeti.Algebra.nonempty_algHom_of_finrank_eq_deg_of_isNonarchimedeanLocalField E
    (L := F) (D := D) hfinF
  let Q := (localDivisionMaximalIdeal E D).ringCon.Quotient
  let mkQ : localDivisionOrder E D →+* Q := (localDivisionMaximalIdeal E D).ringCon.mk'
  have hmkQ_surj : Function.Surjective mkQ := Quotient.mk''_surjective
  have hmkQ_ker := mkQ_localDivisionMaximalIdeal_eq_zero_iff (E := E) (D := D)
  obtain ⟨hFin_Q, hcomm_Q⟩ := localDivisionQuotient_finite_and_comm (E := E) (D := D)
  have hQ_nontriv : Nontrivial Q := ⟨⟨mkQ 1, mkQ 0, fun h ↦ by
    rw [mkQ.map_zero, hmkQ_ker] at h
    exact ((isUnit_localDivisionOrder_iff_notMem_maximalIdeal 1).mp isUnit_one) h⟩⟩
  have hQ_inv : ∀ q : Q, q ≠ 0 → ∃ r : Q, q * r = 1 := fun q hq ↦ by
    obtain ⟨x, rfl⟩ := hmkQ_surj q
    obtain ⟨u, hu⟩ := (isUnit_localDivisionOrder_iff_notMem_maximalIdeal x).mpr
      (fun h ↦ hq ((hmkQ_ker x).mpr h))
    exact ⟨mkQ (u⁻¹ : (localDivisionOrder E D)ˣ).1,
      by rw [← mkQ.map_mul, ← hu, Units.mul_inv, mkQ.map_one]⟩
  let invQ : Q → Q := fun q ↦ if h : q = 0 then 0 else Classical.choose (hQ_inv q h)
  let _ : Field Q :=
    { (inferInstance : Ring Q) with
      mul_comm := hcomm_Q
      exists_pair_ne := exists_pair_ne Q
      inv := invQ
      mul_inv_cancel := fun q hq ↦ by
        simp only [invQ, dite_eq_right, hq, not_false_eq_true]
        exact Classical.choose_spec (hQ_inv q hq)
      inv_zero := by simp [invQ]
      nnqsmul := _
      nnqsmul_def := fun _ _ ↦ rfl
      qsmul := _
      qsmul_def := fun _ _ ↦ rfl }
  let fO_Q : 𝒪[E] →+* Q := mkQ.comp (algebraMap 𝒪[E] (localDivisionOrder E D))
  have hfO_loc : IsLocalHom fO_Q := ⟨fun r hr ↦ by
    by_contra hnu
    have hnr : (⟨reducedNorm E D (algebraMap 𝒪[E] (localDivisionOrder E D) r).1,
        (mem_localDivisionOrder_iff_reducedNorm_mem _).mp
          (algebraMap 𝒪[E] (localDivisionOrder E D) r).2⟩ : 𝒪[E]) = r ^ deg E D :=
      Subtype.ext (reducedNorm_algebraMap E (r : E))
    exact hr.ne_zero (by
      rw [RingHom.comp_apply, hmkQ_ker, mem_localDivisionMaximalIdeal_iff_reducedNorm_mem, hnr]
      exact Ideal.pow_mem_of_mem 𝓂[E] ((IsLocalRing.mem_maximalIdeal r).mpr hnu) (deg E D) hd_pos)⟩
  let _ : Algebra 𝓀[E] Q := (IsLocalRing.ResidueField.lift fO_Q).toAlgebra
  have hAlg : ∀ r : 𝒪[E], algebraMap 𝓀[E] Q (IsLocalRing.residue 𝒪[E] r) =
      mkQ (algebraMap 𝒪[E] (localDivisionOrder E D) r) := fun r ↦
    IsLocalRing.ResidueField.lift_residue_apply fO_Q r
  have _ : Finite Q := hFin_Q
  have _ : Module.Finite 𝓀[E] Q := Module.Finite.of_finite
  obtain ⟨φ_res, hφ_res⟩ := exists_residueAlgHom_of_algHom ι mkQ hmkQ_ker hAlg
  have hfin_KF : finrank 𝓀[E] 𝓀[F] = deg E D := by
    rw [← TauCeti.inertiaDegree_def E F, TauCeti.IsUnramified.inertiaDegree_eq_finrank, hfinF]
  have hd_le_f : deg E D ≤ finrank 𝓀[E] Q :=
    hfin_KF ▸ LinearMap.finrank_le_finrank_of_injective (f := φ_res.toLinearMap) φ_res.injective
  have hf_le_d : finrank 𝓀[E] Q ≤ deg E D := by
    obtain ⟨α_u, hα_gen⟩ := IsCyclic.exists_generator (α := Qˣ)
    obtain ⟨α, hα_mk⟩ := hmkQ_surj (α_u : Q)
    obtain ⟨L, _, _, _, _, _, _, _, ιL, xL, hxL⟩ := exists_localField_algHom_of_mem (E := E) α.1
    have _ : Algebra.IsAlgebraic E L := Algebra.IsAlgebraic.of_finite E L
    obtain ⟨ψL, hψL⟩ := exists_residueAlgHom_of_algHom ιL mkQ hmkQ_ker hAlg
    have hψL_surj : Function.Surjective ψL := fun q ↦ by
      by_cases hq0 : q = 0
      · exact ⟨0, by rw [map_zero, hq0]⟩
      · obtain ⟨k, hk⟩ := hα_gen (Units.mk0 q hq0)
        have hxL_mem : xL ∈ 𝒪[L] := by
          rw [TauCeti.integerRing_eq_integralClosure E L]
          exact (isIntegral_algHom_iff (ιL.restrictScalars 𝒪[E]) ιL.injective).mp
            (hxL.symm ▸ (mem_localDivisionOrder_iff_isIntegral α.1).mp α.2)
        obtain ⟨hx_mem, hψx⟩ := hψL ⟨xL, hxL_mem⟩
        have hψx' : ψL (IsLocalRing.residue 𝒪[L] ⟨xL, hxL_mem⟩) = (α_u : Q) := by
          rw [hψx, show (⟨ιL xL, hx_mem⟩ : localDivisionOrder E D) = α from Subtype.ext hxL, hα_mk]
        refine ⟨(IsLocalRing.residue 𝒪[L] ⟨xL, hxL_mem⟩) ^ k, ?_⟩
        rw [map_zpow₀, hψx']; simpa using congrArg (Units.val : Qˣ → Q) hk
    have hKL_le_L : finrank 𝓀[E] 𝓀[L] ≤ finrank E L := by
      let bL := Module.Free.chooseBasis 𝒪[E] 𝒪[L]
      let f : (Module.Free.ChooseBasisIndex 𝒪[E] 𝒪[L] → 𝓀[E]) → 𝓀[L] := fun v ↦
        ∑ i, algebraMap 𝓀[E] 𝓀[L] (v i) * IsLocalRing.residue 𝒪[L] (bL i)
      have hf_surj : Function.Surjective f := fun z ↦ by
        obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective z
        refine ⟨fun i ↦ IsLocalRing.residue 𝒪[E] (bL.repr y i), ?_⟩
        conv_rhs => rw [← bL.sum_repr y]
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [Algebra.smul_def, map_mul]; rfl
      have h1 := Nat.card_le_card_of_surjective f hf_surj
      rw [Nat.card_fun, ← Module.finrank_eq_nat_card_basis bL, TauCeti.finrank_integerRing E L,
        TauCeti.natCard_residueField E L] at h1
      rw [← TauCeti.inertiaDegree_def E L]
      exact (Nat.pow_le_pow_iff_right Finite.one_lt_card).mp h1
    exact ((LinearMap.finrank_le_finrank_of_surjective (f := ψL.toLinearMap) hψL_surj).trans
      hKL_le_L).trans (Nat.le_of_dvd hd_pos (finrank_dvd_deg_of_algHom E ιL))
  have hφ_bij : Function.Bijective φ_res :=
    ⟨φ_res.injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := φ_res.toLinearMap) (hfin_KF.trans (le_antisymm hf_le_d hd_le_f).symm)).mp
        φ_res.injective⟩
  let e : Q ≃+* 𝓀[F] := (AlgEquiv.ofBijective φ_res hφ_bij).symm.toRingEquiv
  refine ⟨ι, e, fun a ↦ ?_, fun r ↦ ?_⟩
  · obtain ⟨ha, hφa⟩ := hφ_res a
    exact ⟨ha, by rw [← hφa]; exact RingEquiv.apply_symm_apply e _⟩
  · have h1 : mkQ (algebraMap 𝒪[E] (localDivisionOrder E D) r) =
        e.symm (algebraMap 𝓀[E] 𝓀[F] (IsLocalRing.residue 𝒪[E] r)) := by
      change _ = φ_res (algebraMap 𝓀[E] 𝓀[F] (IsLocalRing.residue 𝒪[E] r))
      rw [AlgHom.commutes, hAlg r]
    rw [h1, RingEquiv.apply_symm_apply]

/-- Helper: cardinality of `𝒪_D ⧸ (ϖ • ⊤)` equals `(Nat.card 𝓀[E]) ^ (deg E D ^ 2)`. -/
private lemma card_quotient_varpi_localDivisionOrder
    {E : Type u} {D : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [DivisionRing D] [Algebra E D] [Algebra.IsCentral E D] [FiniteDimensional E D]
    {ϖ : 𝒪[E]} (hϖ : Irreducible ϖ) :
    Nat.card ((localDivisionOrder E D) ⧸
      (Ideal.span {ϖ} • (⊤ : Submodule 𝒪[E] (localDivisionOrder E D))).toAddSubgroup) =
      Nat.card 𝓀[E] ^ (deg E D ^ 2) := by
  have _ : Module.Finite 𝒪[E] (localDivisionOrder E D) := (isOrder_localDivisionOrder E D).finite
  have _ : Module.Free 𝒪[E] (localDivisionOrder E D) := Module.free_of_finite_type_torsion_free'
  have _ : (localDivisionOrder E D).toSubmodule.IsFullLattice E :=
    { toIsLattice := Submodule.IsLattice.of_fg E (Module.Finite.iff_fg.mp inferInstance)
      span_eq_top := (isOrder_localDivisionOrder E D).span_eq_top }
  have hrank : finrank 𝒪[E] (localDivisionOrder E D) = deg E D ^ 2 := by
    rw [deg_sq E D]
    exact Submodule.IsFullLattice.finrank_eq E (localDivisionOrder E D).toSubmodule
  let bO := Module.Free.chooseBasis 𝒪[E] (localDivisionOrder E D)
  let f : localDivisionOrder E D →+
      (Module.Free.ChooseBasisIndex 𝒪[E] (localDivisionOrder E D) → 𝓀[E]) :=
    { toFun := fun x i ↦ IsLocalRing.residue 𝒪[E] (bO.repr x i)
      map_zero' := by ext i; rw [bO.repr.map_zero, Finsupp.zero_apply, map_zero]; rfl
      map_add' := fun x y ↦ by ext i; rw [bO.repr.map_add, Finsupp.add_apply, map_add]; rfl }
  have hf_surj : Function.Surjective f := fun v ↦ by
    choose r hr using fun i ↦ IsLocalRing.residue_surjective (v i)
    refine ⟨bO.equivFun.symm r, ?_⟩
    ext i; change IsLocalRing.residue 𝒪[E] (bO.equivFun (bO.equivFun.symm r) i) = v i
    rw [LinearEquiv.apply_symm_apply, hr]
  have hf_ker : f.ker =
      (Ideal.span {ϖ} • (⊤ : Submodule 𝒪[E] (localDivisionOrder E D))).toAddSubgroup := by
    ext x; rw [AddMonoidHom.mem_ker]
    have hker_iff : f x = 0 ↔ ∀ i, bO.repr x i ∈ 𝓂[E] := by
      simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, funext_iff, Pi.zero_apply,
        IsLocalRing.residue_eq_zero_iff]
    rw [hker_iff, (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ]
    change (∀ i, bO.repr x i ∈ Ideal.span {ϖ}) ↔
      x ∈ Ideal.span {ϖ} • (⊤ : Submodule 𝒪[E] (localDivisionOrder E D))
    rw [Submodule.ideal_span_singleton_smul]
    refine ⟨fun hall ↦ ?_, fun ⟨y, _, hy⟩ i ↦ ?_⟩
    · choose c hc using fun i ↦ Ideal.mem_span_singleton.mp (hall i)
      refine ⟨∑ i, c i • bO i, trivial, ?_⟩
      change ϖ • ∑ i, c i • bO i = x
      rw [Finset.smul_sum]; conv_rhs => rw [← bO.sum_repr x]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, ← hc i]
    · have hy' : ϖ • y = x := hy
      rw [← hy', LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact Ideal.mem_span_singleton.mpr ⟨bO.repr y i, rfl⟩
  rw [← hf_ker, Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv,
    Nat.card_fun, ← Module.finrank_eq_nat_card_basis bO, hrank]

/-- Helper: in a finite field extension `K / k`, if `τ^r` acts as the `|k|`-power Frobenius, then
`τ` generates `Gal(K / k)`. -/
private lemma mem_zpowers_of_zpow_eq_frob
    {k K : Type*} [Field k] [Finite k] [Field K] [Finite K] [Algebra k K]
    (τ : K ≃ₐ[k] K) (r : ℤ) (hτr : ∀ z : K, (τ ^ r) z = z ^ Nat.card k) :
    ∀ σ : K ≃ₐ[k] K, σ ∈ Subgroup.zpowers τ := by
  classical
  have hcard_gal : Nat.card (K ≃ₐ[k] K) = finrank k K := IsGalois.card_aut_eq_finrank k K
  have hord : finrank k K ≤ orderOf (τ ^ r) := by
    by_contra hlt; push Not at hlt
    set m : ℕ := orderOf (τ ^ r)
    have hm_pos : 0 < m := orderOf_pos (τ ^ r)
    have hfix : ∀ z : K, z ^ (Nat.card k ^ m) = z := fun z ↦ by
      have hpow : ∀ n : ℕ, ((τ ^ r) ^ n) z = z ^ (Nat.card k ^ n) := fun n ↦ by
        induction n with
        | zero => simp
        | succ t ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hτr, ← pow_mul, ← pow_succ]
      rw [← hpow m, pow_orderOf_eq_one]; rfl
    let p : Polynomial K := X ^ (Nat.card k ^ m) - X
    have hp_ne : p ≠ 0 := fun h0 ↦ by
      have h1 := congrArg (fun q : Polynomial K ↦ q.coeff (Nat.card k ^ m)) h0
      have hgt : 1 < Nat.card k ^ m := one_lt_pow₀ Finite.one_lt_card hm_pos.ne'
      simp only [p, Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_true, Polynomial.coeff_X,
        Polynomial.coeff_zero, hgt.ne, ite_false, sub_zero] at h1
      exact one_ne_zero h1
    have hdeg_p : p.natDegree ≤ Nat.card k ^ m :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le _)
        (Polynomial.natDegree_X_le.trans (Nat.one_le_pow _ _ Finite.card_pos)))
    let _ : Fintype K := Fintype.ofFinite K
    have hroots : Nat.card K ≤ Nat.card k ^ m := by
      rw [Nat.card_eq_fintype_card]
      exact (Multiset.card_le_card ((Multiset.le_iff_subset Finset.univ.nodup).mpr fun z _ ↦
        (Polynomial.mem_roots hp_ne).mpr (by simp [p, hfix z]))).trans
        ((Polynomial.card_roots' p).trans hdeg_p)
    have hcard_K : Nat.card K = Nat.card k ^ finrank k K := by
      rw [Nat.card_congr (Module.finBasis k K).equivFun.toEquiv, Nat.card_fun, Nat.card_fin]
    rw [hcard_K] at hroots
    exact absurd ((Nat.pow_le_pow_iff_right Finite.one_lt_card).mp hroots) (not_le.mpr hlt)
  have hcard_zpow : Nat.card (Subgroup.zpowers τ) = Nat.card (K ≃ₐ[k] K) := by
    have hle1 : Nat.card (Subgroup.zpowers τ) ≤ Nat.card (K ≃ₐ[k] K) := by
      simpa using Subgroup.card_le_of_le (le_top : Subgroup.zpowers τ ≤ ⊤)
    have hle2 : orderOf (τ ^ r) ≤ Nat.card (Subgroup.zpowers τ) := by
      rw [← Nat.card_zpowers]
      exact Subgroup.card_le_of_le (Subgroup.zpowers_le.mpr (Subgroup.zpow_mem_zpowers τ r))
    omega
  intro σ; rw [Subgroup.eq_top_of_card_eq _ hcard_zpow]; trivial

/-- Helper: conjugation by `u : Dˣ` descends to `Dˣ →* Gal(𝓀[F] / 𝓀[E])` via `e`. -/
private lemma exists_conjKF_hom
    {E D F : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [DivisionRing D] [Algebra E D] [Algebra.IsCentral E D] [FiniteDimensional E D]
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Algebra E F] [ValuativeExtension E F]
    (e : (localDivisionMaximalIdeal E D).ringCon.Quotient ≃+* 𝓀[F])
    (he_E : ∀ r : 𝒪[E],
      e (RingCon.mk' (localDivisionMaximalIdeal E D).ringCon
        (algebraMap 𝒪[E] (localDivisionOrder E D) r)) =
        algebraMap 𝓀[E] 𝓀[F] (IsLocalRing.residue 𝒪[E] r)) :
    ∃ conjKF : Dˣ →* (𝓀[F] ≃ₐ[𝓀[E]] 𝓀[F]),
      ∀ (u : Dˣ) (x : localDivisionOrder E D),
        ∃ hx : (u : D) * x.1 * ((u⁻¹ : Dˣ) : D) ∈ localDivisionOrder E D,
          conjKF u (e (RingCon.mk' (localDivisionMaximalIdeal E D).ringCon x)) =
            e (RingCon.mk' (localDivisionMaximalIdeal E D).ringCon ⟨_, hx⟩) := by
  let c := (localDivisionMaximalIdeal E D).ringCon
  let Q := c.Quotient
  let mkQ : localDivisionOrder E D →+* Q := c.mk'
  have hmkQ_surj : Function.Surjective mkQ := Quotient.mk''_surjective
  have hconj_mem : ∀ (u : Dˣ) (x : localDivisionOrder E D),
      (u : D) * x.1 * ((u⁻¹ : Dˣ) : D) ∈ localDivisionOrder E D := fun u x ↦ by
    rw [mem_localDivisionOrder_iff_reducedNorm_mem, reducedNorm_conj]
    exact (mem_localDivisionOrder_iff_reducedNorm_mem x.1).mp x.2
  let conjO : Dˣ → localDivisionOrder E D → localDivisionOrder E D :=
    fun u x ↦ ⟨(u : D) * x.1 * ((u⁻¹ : Dˣ) : D), hconj_mem u x⟩
  have hconjO_mul : ∀ (u : Dˣ) (x y : localDivisionOrder E D),
      conjO u (x * y) = conjO u x * conjO u y := fun u x y ↦ Subtype.ext (by
    change (u : D) * (x.1 * y.1) * ((u⁻¹ : Dˣ) : D) =
      ((u : D) * x.1 * ((u⁻¹ : Dˣ) : D)) * ((u : D) * y.1 * ((u⁻¹ : Dˣ) : D))
    simp [mul_assoc])
  have hconjO_add : ∀ (u : Dˣ) (x y : localDivisionOrder E D),
      conjO u (x + y) = conjO u x + conjO u y := fun u x y ↦ Subtype.ext (by
    change (u : D) * (x.1 + y.1) * ((u⁻¹ : Dˣ) : D) =
      (u : D) * x.1 * ((u⁻¹ : Dˣ) : D) + (u : D) * y.1 * ((u⁻¹ : Dˣ) : D)
    rw [mul_add, add_mul])
  have hconjO_sub : ∀ (u : Dˣ) (x y : localDivisionOrder E D),
      conjO u (x - y) = conjO u x - conjO u y := fun u x y ↦ Subtype.ext (by
    change (u : D) * (x.1 - y.1) * ((u⁻¹ : Dˣ) : D) =
      (u : D) * x.1 * ((u⁻¹ : Dˣ) : D) - (u : D) * y.1 * ((u⁻¹ : Dˣ) : D)
    rw [mul_sub, sub_mul])
  have hconjO_one : ∀ x : localDivisionOrder E D, conjO 1 x = x := fun x ↦
    Subtype.ext (by change (1 : D) * x.1 * (1 : D) = x.1; simp)
  have hconjO_comp : ∀ (u v : Dˣ) (x : localDivisionOrder E D),
      conjO (u * v) x = conjO u (conjO v x) := fun u v x ↦ Subtype.ext (by
    change ((u * v : Dˣ) : D) * x.1 * (((u * v : Dˣ)⁻¹ : Dˣ) : D) =
      (u : D) * ((v : D) * x.1 * ((v⁻¹ : Dˣ) : D)) * ((u⁻¹ : Dˣ) : D)
    simp [mul_assoc])
  have hconj_resp : ∀ (u : Dˣ) (a b : localDivisionOrder E D),
      c a b → mkQ (conjO u a) = mkQ (conjO u b) := fun u a b hab ↦ by
    rw [TwoSidedIdeal.rel_iff] at hab
    have hid : conjO u (a - b) ∈ localDivisionMaximalIdeal E D := by
      rw [mem_localDivisionMaximalIdeal_iff_reducedNorm_mem] at hab ⊢
      have heq : localDivisionOrderNorm (E := E) (conjO u (a - b)) =
          localDivisionOrderNorm (E := E) (a - b) := Subtype.ext (reducedNorm_conj E u (a - b).1)
      change localDivisionOrderNorm (E := E) (conjO u (a - b)) ∈ 𝓂[E]; rwa [heq]
    have hsub := (mkQ_localDivisionMaximalIdeal_eq_zero_iff (E := E) (D := D) _).mpr hid
    rwa [hconjO_sub, mkQ.map_sub, sub_eq_zero] at hsub
  let conjQFun : Dˣ → Q → Q := fun u ↦ Quotient.lift (fun x ↦ mkQ (conjO u x)) (hconj_resp u)
  have hconjQ_mk : ∀ (u : Dˣ) (x : localDivisionOrder E D),
      conjQFun u (mkQ x) = mkQ (conjO u x) := fun _ _ ↦ rfl
  let conjQ : Dˣ →* (Q ≃+* Q) :=
    { toFun := fun u ↦
        { toFun := conjQFun u
          invFun := conjQFun u⁻¹
          left_inv := fun q ↦ by
            obtain ⟨x, rfl⟩ := hmkQ_surj q
            rw [hconjQ_mk, hconjQ_mk, ← hconjO_comp, inv_mul_cancel, hconjO_one]
          right_inv := fun q ↦ by
            obtain ⟨x, rfl⟩ := hmkQ_surj q
            rw [hconjQ_mk, hconjQ_mk, ← hconjO_comp, mul_inv_cancel, hconjO_one]
          map_mul' := fun a b ↦ by
            obtain ⟨x, rfl⟩ := hmkQ_surj a; obtain ⟨y, rfl⟩ := hmkQ_surj b
            rw [← mkQ.map_mul, hconjQ_mk, hconjQ_mk, hconjQ_mk, hconjO_mul, mkQ.map_mul]
          map_add' := fun a b ↦ by
            obtain ⟨x, rfl⟩ := hmkQ_surj a; obtain ⟨y, rfl⟩ := hmkQ_surj b
            rw [← mkQ.map_add, hconjQ_mk, hconjQ_mk, hconjQ_mk, hconjO_add, mkQ.map_add] }
      map_one' := RingEquiv.ext fun q ↦ by
        obtain ⟨x, rfl⟩ := hmkQ_surj q
        change conjQFun 1 (mkQ x) = mkQ x; rw [hconjQ_mk, hconjO_one]
      map_mul' := fun u v ↦ RingEquiv.ext fun q ↦ by
        obtain ⟨x, rfl⟩ := hmkQ_surj q
        change conjQFun (u * v) (mkQ x) = conjQFun u (conjQFun v (mkQ x))
        rw [hconjQ_mk, hconjQ_mk, hconjQ_mk, hconjO_comp] }
  let conjKF : Dˣ →* (𝓀[F] ≃ₐ[𝓀[E]] 𝓀[F]) :=
    { toFun := fun u ↦
        { (e.symm.trans (conjQ u)).trans e with
          commutes' := fun x ↦ by
            obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective x
            have h1 : e.symm (algebraMap 𝓀[E] 𝓀[F] (IsLocalRing.residue 𝒪[E] r)) =
                mkQ (algebraMap 𝒪[E] (localDivisionOrder E D) r) :=
              e.injective (by rw [RingEquiv.apply_symm_apply, he_E r])
            have h2 : conjO u (algebraMap 𝒪[E] (localDivisionOrder E D) r) =
                algebraMap 𝒪[E] (localDivisionOrder E D) r := Subtype.ext (by
              change (u : D) * algebraMap E D (r : E) * ((u⁻¹ : Dˣ) : D) = algebraMap E D (r : E)
              rw [← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one])
            change e (conjQFun u (e.symm (algebraMap 𝓀[E] 𝓀[F] (IsLocalRing.residue 𝒪[E] r)))) = _
            rw [h1, hconjQ_mk, h2, he_E r] }
      map_one' := by ext z; change e (conjQ 1 (e.symm z)) = z; rw [map_one]; simp
      map_mul' := fun u v ↦ by
        ext z; change e (conjQ (u * v) (e.symm z)) = e (conjQ u (e.symm (e (conjQ v (e.symm z)))))
        rw [RingEquiv.symm_apply_apply, map_mul]; rfl }
  refine ⟨conjKF, fun u x ↦ ⟨hconj_mem u x, ?_⟩⟩
  change e (conjQFun u (e.symm (e (mkQ x)))) = e (mkQ (conjO u x))
  rw [RingEquiv.symm_apply_apply, hconjQ_mk]

/-- Helper: conjugation by a unit `π : Dˣ` with `w π = 1` generates `Gal(𝓀[F] / 𝓀[E])`. -/
private lemma exists_conj_gal_generator
    {E D F : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [DivisionRing D] [Algebra E D] [Algebra.IsCentral E D] [FiniteDimensional E D]
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Algebra E F] [ValuativeExtension E F] [FiniteDimensional E F] [IsGalois E F] [IsUnramified E F]
    (ι : F →ₐ[E] D)
    (e : (localDivisionMaximalIdeal E D).ringCon.Quotient ≃+* 𝓀[F])
    (he_F : ∀ a : 𝒪[F], ∃ ha : ι (a : F) ∈ localDivisionOrder E D,
      e (RingCon.mk' (localDivisionMaximalIdeal E D).ringCon ⟨ι (a : F), ha⟩) =
        IsLocalRing.residue 𝒪[F] a)
    (he_E : ∀ r : 𝒪[E],
      e (RingCon.mk' (localDivisionMaximalIdeal E D).ringCon
        (algebraMap 𝒪[E] (localDivisionOrder E D) r)) =
        algebraMap 𝓀[E] 𝓀[F] (IsLocalRing.residue 𝒪[E] r))
    (π : Dˣ)
    (hπ_w : Multiplicative.toAdd (TauCeti.normalizedValuation E (reducedNormUnits E D π)) = 1) :
    ∃ τ : 𝓀[F] ≃ₐ[𝓀[E]] 𝓀[F],
      (∀ σ : 𝓀[F] ≃ₐ[𝓀[E]] 𝓀[F], σ ∈ Subgroup.zpowers τ) ∧
      (∀ x : localDivisionOrder E D,
        ∃ hx : (π : D) * x.1 * ((π⁻¹ : Dˣ) : D) ∈ localDivisionOrder E D,
          e (RingCon.mk' (localDivisionMaximalIdeal E D).ringCon ⟨_, hx⟩) =
            τ (e (RingCon.mk' (localDivisionMaximalIdeal E D).ringCon x))) := by
  obtain ⟨conjKF, hconjKF⟩ := exists_conjKF_hom e he_E
  let w : Dˣ → ℤ := fun x ↦
    Multiplicative.toAdd (TauCeti.normalizedValuation E (reducedNormUnits E D x))
  have hw_mem : ∀ x : Dˣ, (x : D) ∈ localDivisionOrder E D ↔ 0 ≤ w x := fun x ↦ by
    rw [mem_localDivisionOrder_iff_reducedNorm_mem, ← val_reducedNormUnits E x,
      Valuation.mem_integer_iff]
    simpa [w] using (TauCeti.toAdd_normalizedValuation_le_iff_valuation_le 1
      (reducedNormUnits E D x)).symm
  let mkQ := (localDivisionMaximalIdeal E D).ringCon.mk'
  let τ : 𝓀[F] ≃ₐ[𝓀[E]] 𝓀[F] := conjKF π
  refine ⟨τ, ?_, fun x ↦ let ⟨hx, heq⟩ := hconjKF π x; ⟨hx, heq.symm⟩⟩
  let frobF : F ≃ₐ[E] F := TauCeti.frobeniusAlgEquiv (K := E) (L := F)
  obtain ⟨u, hu⟩ :=
    PaperLib.Algebra.skolemNoether_of_isCentral_target E ι (ι.comp frobF.toAlgHom)
  let r : ℤ := w u
  let v_u : Dˣ := π ^ (-r) * u
  have hv_u_w : w v_u = 0 := by simp [w, v_u, hπ_w, r]
  have hv_u_mem : (v_u : D) ∈ localDivisionOrder E D := (hw_mem v_u).mpr (by omega)
  have hv_u_inv : ((v_u⁻¹ : Dˣ) : D) ∈ localDivisionOrder E D :=
    (hw_mem v_u⁻¹).mpr (by simp [w, hv_u_w])
  have hconj_vu : conjKF v_u = 1 := by
    ext z
    have hmkQ_surj : Function.Surjective mkQ := Quotient.mk''_surjective
    obtain ⟨x, hx⟩ := hmkQ_surj (e.symm z)
    have hz : z = e (mkQ x) := by rw [hx, RingEquiv.apply_symm_apply]
    obtain ⟨hx_conj, hact⟩ := hconjKF v_u x
    rw [hz, hact]
    change e (mkQ ⟨(v_u : D) * x.1 * ((v_u⁻¹ : Dˣ) : D), hx_conj⟩) = e (mkQ x)
    have hprod : (⟨(v_u : D) * x.1 * ((v_u⁻¹ : Dˣ) : D), hx_conj⟩ : localDivisionOrder E D) =
        ⟨(v_u : D), hv_u_mem⟩ * x * ⟨((v_u⁻¹ : Dˣ) : D), hv_u_inv⟩ := rfl
    rw [hprod, mkQ.map_mul, mkQ.map_mul, e.map_mul, e.map_mul,
      mul_comm (e (mkQ ⟨(v_u : D), hv_u_mem⟩)), mul_assoc, ← e.map_mul, ← mkQ.map_mul]
    have hmul1 : (⟨(v_u : D), hv_u_mem⟩ : localDivisionOrder E D) *
        ⟨((v_u⁻¹ : Dˣ) : D), hv_u_inv⟩ = 1 := Subtype.ext (Units.mul_inv v_u)
    rw [hmul1, mkQ.map_one, e.map_one, mul_one]
  have hconj_u : conjKF u = τ ^ r := by
    rw [show u = π ^ r * v_u by simp [v_u], map_mul, map_zpow, hconj_vu, mul_one]
  refine mem_zpowers_of_zpow_eq_frob τ r fun z ↦ ?_
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective z
  obtain ⟨hy_mem, hy_e⟩ := he_F y
  have hfrob_mem : frobF (y : F) ∈ 𝒪[F] := by
    have hv1 := TauCeti.valuation_frobeniusAlgEquiv_sub_pow (K := E) (L := F) y
    rw [Valuation.mem_integer_iff, show frobF (y : F) =
      (frobF (y : F) - (y : F) ^ Nat.card 𝓀[E]) + (y : F) ^ Nat.card 𝓀[E] by ring]
    exact (Valuation.map_add _ _ _).trans
      (max_le hv1.le ((Valuation.mem_integer_iff _ _).mp (pow_mem y.2 _)))
  obtain ⟨hfy_mem, hfy_e⟩ := he_F ⟨frobF (y : F), hfrob_mem⟩
  obtain ⟨hu_mem, hu_act⟩ := hconjKF u ⟨ι (y : F), hy_mem⟩
  rw [← hconj_u]; conv_lhs => rw [← hy_e]
  rw [hu_act]
  have hconj_eq : (⟨(u : D) * ι (y : F) * ((u⁻¹ : Dˣ) : D), hu_mem⟩ : localDivisionOrder E D) =
      ⟨ι (frobF (y : F)), hfy_mem⟩ := Subtype.ext (hu (y : F)).symm
  rw [hconj_eq, hfy_e, ← sub_eq_zero, ← map_pow, ← map_sub, IsLocalRing.residue_eq_zero_iff,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨w', hw'⟩
  have hv1 := TauCeti.valuation_frobeniusAlgEquiv_sub_pow (K := E) (L := F) y
  have hle2 : ValuativeRel.valuation F ((((w'⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) : F)) ≤ 1 :=
    (Valuation.mem_integer_iff _ _).mp (w'⁻¹ : 𝒪[F]ˣ).1.2
  have hmul : ValuativeRel.valuation F (((w' : 𝒪[F]) : F)) *
      ValuativeRel.valuation F ((((w'⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) : F)) = 1 := by
    rw [← map_mul, show ((w' : 𝒪[F]) : F) * (((w'⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) : F) = 1 by
      exact_mod_cast Units.mul_inv w', map_one]
  have hsub_val : ((w' : 𝒪[F]) : F) = frobF (y : F) - (y : F) ^ Nat.card 𝓀[E] := by
    simpa [Subring.coe_pow] using congrArg Subtype.val hw'
  rw [hsub_val] at hmul
  exact (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle2 zero_le) (by simpa using hv1)).ne hmul

/-- **Noncommutative DVR structure on `localDivisionOrder E D`**: for any unramified extension
`F / E` of degree `deg E D`, there exists a uniformizer `π : Dˣ` lying in `localDivisionOrder E D`
such that `reducedNorm E D π` is a uniformizer of `𝒪[E]`, `P_D = 𝒪_D · π = π · 𝒪_D`,
`π ^ (deg E D) ∈ ϖ · 𝒪_Dˣ` for every uniformizer `ϖ` of `𝒪[E]`, the residue quotient `𝒪_D / P_D` is
ring-isomorphic (compatibly with `𝒪[E] → 𝓀[E]` and `𝒪[F] → 𝓀[F]`) to `𝓀[F]`, and conjugation by `π`
induces a generator of `Gal(𝓀[F] / 𝓀[E])`. -/
theorem exists_uniformizer_localDivisionOrder
    (E D F : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [DivisionRing D] [Algebra E D] [Algebra.IsCentral E D] [FiniteDimensional E D]
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Algebra E F] [ValuativeExtension E F] [FiniteDimensional E F] [IsGalois E F] [IsUnramified E F]
    (hfinF : finrank E F = deg E D) :
    ∃ (π : Dˣ) (hπ_mem : (π : D) ∈ localDivisionOrder E D)
      (ι : F →ₐ[E] D)
      (e : (localDivisionMaximalIdeal E D).ringCon.Quotient ≃+* 𝓀[F])
      (τ : 𝓀[F] ≃ₐ[𝓀[E]] 𝓀[F]),
      Irreducible (⟨reducedNorm E D (π : D),
        (mem_localDivisionOrder_iff_reducedNorm_mem (π : D)).mp hπ_mem⟩ : 𝒪[E]) ∧
      (∀ x : localDivisionOrder E D, x ∈ localDivisionMaximalIdeal E D ↔
        (∃ a : localDivisionOrder E D, x.1 = a.1 * (π : D)) ∧
        (∃ b : localDivisionOrder E D, x.1 = (π : D) * b.1)) ∧
      (∀ (ϖ : 𝒪[E]), Irreducible ϖ →
        ∃ u : (localDivisionOrder E D)ˣ, (π : D) ^ (deg E D) = (ϖ : E) • (u : D)) ∧
      (∀ a : 𝒪[F], ∃ ha : ι (a : F) ∈ localDivisionOrder E D,
        e (RingCon.mk' (localDivisionMaximalIdeal E D).ringCon ⟨ι (a : F), ha⟩) =
          IsLocalRing.residue 𝒪[F] a) ∧
      (∀ r : 𝒪[E],
        e (RingCon.mk' (localDivisionMaximalIdeal E D).ringCon
          (algebraMap 𝒪[E] (localDivisionOrder E D) r)) =
          algebraMap 𝓀[E] 𝓀[F] (IsLocalRing.residue 𝒪[E] r)) ∧
      (∀ σ : 𝓀[F] ≃ₐ[𝓀[E]] 𝓀[F], σ ∈ Subgroup.zpowers τ) ∧
      (∀ x : localDivisionOrder E D,
        ∃ hx : (π : D) * x.1 * ((π⁻¹ : Dˣ) : D) ∈ localDivisionOrder E D,
          e (RingCon.mk' (localDivisionMaximalIdeal E D).ringCon ⟨_, hx⟩) =
            τ (e (RingCon.mk' (localDivisionMaximalIdeal E D).ringCon x))) := by
  classical
  have hd_pos : 0 < deg E D := deg_pos E D
  obtain ⟨ι, e, he_F, he_E⟩ := exists_residueEquiv_localDivisionOrder E D F hfinF
  let w : Dˣ → ℤ := fun x ↦
    Multiplicative.toAdd (TauCeti.normalizedValuation E (reducedNormUnits E D x))
  have hw_mul : ∀ a b : Dˣ, w (a * b) = w a + w b := fun a b ↦ by simp [w]
  have hw_inv : ∀ a : Dˣ, w a⁻¹ = -w a := fun a ↦ by simp [w]
  have hw_zpow : ∀ (a : Dˣ) (k : ℤ), w (a ^ k) = k * w a := fun a k ↦ by simp [w]
  have hw_pow : ∀ (a : Dˣ) (n : ℕ), w (a ^ n) = (n : ℤ) * w a := fun a n ↦ by simp [w]
  have hw_mem : ∀ x : Dˣ, (x : D) ∈ localDivisionOrder E D ↔ 0 ≤ w x := fun x ↦ by
    rw [mem_localDivisionOrder_iff_reducedNorm_mem, ← val_reducedNormUnits E x,
      Valuation.mem_integer_iff]
    simpa [w] using (TauCeti.toAdd_normalizedValuation_le_iff_valuation_le 1
      (reducedNormUnits E D x)).symm
  have hw_max : ∀ (x : Dˣ) (hx : (x : D) ∈ localDivisionOrder E D),
      (⟨(x : D), hx⟩ : localDivisionOrder E D) ∈ localDivisionMaximalIdeal E D ↔ 0 < w x := by
    intro x hx
    rw [mem_localDivisionMaximalIdeal_iff_reducedNorm_mem, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff]
    have hge : 0 ≤ w x := (hw_mem x).mp hx
    have hunit : IsUnit (⟨reducedNorm E D (x : D),
        (mem_localDivisionOrder_iff_reducedNorm_mem _).mp hx⟩ : 𝒪[E]) ↔ w x = 0 := by
      have hval1 : ValuativeRel.valuation E ((reducedNormUnits E D x : Eˣ) : E) = 1 ↔ w x = 0 := by
        rw [← TauCeti.normalizedValuation_eq_one_iff (reducedNormUnits E D x)]
        simp [w]
      rw [← hval1, val_reducedNormUnits]
      refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hv1 ↦ ?_⟩
      · have hle1 : ValuativeRel.valuation E ((u : 𝒪[E]) : E) ≤ 1 :=
          (Valuation.mem_integer_iff _ _).mp (u : 𝒪[E]).2
        have hle2 : ValuativeRel.valuation E (((u⁻¹ : 𝒪[E]ˣ) : 𝒪[E]) : E) ≤ 1 :=
          (Valuation.mem_integer_iff _ _).mp (u⁻¹ : 𝒪[E]ˣ).1.2
        have hmul : ValuativeRel.valuation E ((u : 𝒪[E]) : E) *
            ValuativeRel.valuation E (((u⁻¹ : 𝒪[E]ˣ) : 𝒪[E]) : E) = 1 := by
          rw [← map_mul, show ((u : 𝒪[E]) : E) * (((u⁻¹ : 𝒪[E]ˣ) : 𝒪[E]) : E) = 1 by
            exact_mod_cast Units.mul_inv u, map_one]
        rw [congrArg Subtype.val hu] at hle1 hmul
        exact le_antisymm hle1 (by
          by_contra hlt; push Not at hlt
          exact (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle2 zero_le)
            (by simpa using hlt)).ne hmul)
      · have hinv_mem : (reducedNorm E D (x : D))⁻¹ ∈ 𝒪[E] := by
          rw [Valuation.mem_integer_iff, map_inv₀, hv1, inv_one]
        have hnx0 : reducedNorm E D (x : D) ≠ 0 := by
          rw [← val_reducedNormUnits E x]; exact (reducedNormUnits E D x).ne_zero
        exact ⟨⟨⟨reducedNorm E D (x : D), _⟩, ⟨_, hinv_mem⟩, Subtype.ext (mul_inv_cancel₀ hnx0),
          Subtype.ext (inv_mul_cancel₀ hnx0)⟩, rfl⟩
    rw [hunit]; omega
  have hw_varpi : ∀ (ϖ : 𝒪[E]) (hϖ : Irreducible ϖ),
      w (Units.map (algebraMap E D).toMonoidHom
        (Units.mk0 (ϖ : E) (fun h ↦ hϖ.ne_zero (Subtype.ext h)))) = (deg E D : ℤ) := by
    intro ϖ hϖ
    let ϖE_u : Eˣ := Units.mk0 (ϖ : E) (fun h ↦ hϖ.ne_zero (Subtype.ext h))
    have hnr : reducedNormUnits E D (Units.map (algebraMap E D).toMonoidHom ϖE_u) =
        ϖE_u ^ deg E D := Units.ext (by
      rw [val_reducedNormUnits, Units.val_pow_eq_pow_val]
      exact reducedNorm_algebraMap E (ϖ : E))
    change Multiplicative.toAdd (TauCeti.normalizedValuation E
      (reducedNormUnits E D (Units.map (algebraMap E D).toMonoidHom ϖE_u))) = (deg E D : ℤ)
    rw [hnr, map_pow, toAdd_pow, TauCeti.normalizedValuation_irreducible hϖ]
    simp
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
  let ϖE_u : Eˣ := Units.mk0 (ϖ : E) (fun h ↦ hϖ.ne_zero (Subtype.ext h))
  let ϖD_u : Dˣ := Units.map (algebraMap E D).toMonoidHom ϖE_u
  have hw_ϖD : w ϖD_u = (deg E D : ℤ) := hw_varpi ϖ hϖ
  have hex_pos : ∃ n : ℕ, 0 < n ∧ ∃ x : Dˣ, w x = n := ⟨deg E D, hd_pos, ϖD_u, hw_ϖD⟩
  set g : ℕ := Nat.find hex_pos
  have hg_pos : 0 < g := (Nat.find_spec hex_pos).1
  obtain ⟨π, hπ_w0⟩ := (Nat.find_spec hex_pos).2
  have hπ_w : w π = (g : ℤ) := hπ_w0
  have hg_dvd : ∀ x : Dˣ, (g : ℤ) ∣ w x := fun x ↦ Int.dvd_of_emod_eq_zero (by
    by_contra hne
    have hpos : 0 < w x % (g : ℤ) := lt_of_le_of_ne (Int.emod_nonneg _ (by omega)) (Ne.symm hne)
    have hlt : w x % (g : ℤ) < g := Int.emod_lt_of_pos _ (by omega)
    set r : ℕ := (w x % (g : ℤ)).toNat
    have hr : (r : ℤ) = w x % (g : ℤ) := Int.toNat_of_nonneg hpos.le
    have hwx : w (x * π ^ (-(w x / (g : ℤ)))) = r := by
      rw [hw_mul, hw_zpow, hπ_w, hr]; linarith [Int.emod_add_mul_ediv (w x) (g : ℤ)]
    exact Nat.find_min hex_pos (by omega : r < g) ⟨by omega, _, hwx⟩)
  set eD : ℕ := deg E D / g
  have hgeD : g * eD = deg E D :=
    Nat.mul_div_cancel' (Int.natCast_dvd_natCast.mp (hw_ϖD ▸ hg_dvd ϖD_u))
  have hπ_mem : (π : D) ∈ localDivisionOrder E D := (hw_mem π).mpr (by omega)
  have hPD_gen : ∀ x : localDivisionOrder E D, x ∈ localDivisionMaximalIdeal E D ↔
      (∃ a : localDivisionOrder E D, x.1 = a.1 * (π : D)) ∧
      (∃ b : localDivisionOrder E D, x.1 = (π : D) * b.1) := fun x ↦ by
    by_cases hx0 : x.1 = 0
    · have hx' : x = 0 := Subtype.ext hx0; rw [hx']
      exact ⟨fun _ ↦ ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩, fun _ ↦ (localDivisionMaximalIdeal E D).zero_mem⟩
    · let xu : Dˣ := Units.mk0 x.1 hx0
      have hiff : x ∈ localDivisionMaximalIdeal E D ↔ 0 < w xu := hw_max xu x.2
      rw [hiff]
      refine ⟨fun hpos ↦ ?_, fun ⟨⟨a, ha⟩, _⟩ ↦ ?_⟩
      · obtain ⟨k, hk⟩ := hg_dvd xu
        have hk1 : 1 ≤ k := by by_contra h; push Not at h; nlinarith
        exact ⟨⟨⟨(xu * π⁻¹ : Dˣ), (hw_mem _).mpr (by rw [hw_mul, hw_inv, hk, hπ_w]; nlinarith)⟩,
            by change x.1 = (x.1 * (π⁻¹ : Dˣ)) * (π : D); rw [mul_assoc, Units.inv_mul, mul_one]⟩,
          ⟨⟨(π⁻¹ * xu : Dˣ), (hw_mem _).mpr (by rw [hw_mul, hw_inv, hk, hπ_w]; nlinarith)⟩,
            by change x.1 = (π : D) * ((π⁻¹ : Dˣ) * x.1); rw [← mul_assoc, Units.mul_inv, one_mul]⟩⟩
      · have ha0 : a.1 ≠ 0 := fun h0 ↦ hx0 (by rw [ha, h0, zero_mul])
        have heq : xu = Units.mk0 a.1 ha0 * π := Units.ext ha
        have haw : 0 ≤ w (Units.mk0 a.1 ha0) := (hw_mem _).mp a.2
        rw [heq, hw_mul, hπ_w]; omega
  have hpow_unit : ∀ (ϖ' : 𝒪[E]) (hϖ' : Irreducible ϖ'),
      ∃ u : (localDivisionOrder E D)ˣ, (π : D) ^ eD = (ϖ' : E) • (u : D) := fun ϖ' hϖ' ↦ by
    let ϖ'D_u : Dˣ := Units.map (algebraMap E D).toMonoidHom
      (Units.mk0 (ϖ' : E) (fun h ↦ hϖ'.ne_zero (Subtype.ext h)))
    have hw_eq : w (ϖ'D_u⁻¹ * π ^ eD) = 0 := by
      rw [hw_mul, hw_inv, hw_varpi ϖ' hϖ', hw_pow, hπ_w]
      have : (eD : ℤ) * (g : ℤ) = (deg E D : ℤ) := by exact_mod_cast (mul_comm eD g ▸ hgeD)
      omega
    let uD : Dˣ := ϖ'D_u⁻¹ * π ^ eD
    refine ⟨⟨⟨(uD : D), (hw_mem uD).mpr hw_eq.ge⟩,
      ⟨((uD⁻¹ : Dˣ) : D), (hw_mem uD⁻¹).mpr (by rw [hw_inv, show w uD = 0 from hw_eq]; omega)⟩,
      Subtype.ext (Units.mul_inv uD), Subtype.ext (Units.inv_mul uD)⟩, ?_⟩
    change (π : D) ^ eD = (ϖ' : E) • ((ϖ'D_u⁻¹ : Dˣ) * (π : D) ^ eD)
    have h1 : (ϖ' : E) • ((ϖ'D_u⁻¹ : Dˣ) * (π : D) ^ eD) =
        (ϖ'D_u : D) * ((ϖ'D_u⁻¹ : Dˣ) * (π : D) ^ eD) := by rw [Algebra.smul_def]; rfl
    rw [h1, ← mul_assoc, Units.mul_inv, one_mul]
  -- Prove g = 1 via filtration cardinality count
  let Q := (localDivisionMaximalIdeal E D).ringCon.Quotient
  let mkQ : localDivisionOrder E D →+* Q := (localDivisionMaximalIdeal E D).ringCon.mk'
  have hmkQ_surj : Function.Surjective mkQ := Quotient.mk''_surjective
  have hmkQ_ker := mkQ_localDivisionMaximalIdeal_eq_zero_iff (E := E) (D := D)
  have hcard_Q : Nat.card Q = Nat.card 𝓀[E] ^ deg E D := by
    rw [Nat.card_congr e.toEquiv, TauCeti.natCard_residueField E F,
      TauCeti.IsUnramified.inertiaDegree_eq_finrank, hfinF]
  have hg_eq_one : g = 1 := by
    let Mϖ : AddSubgroup (localDivisionOrder E D) :=
      (Ideal.span {ϖ} • (⊤ : Submodule 𝒪[E] (localDivisionOrder E D))).toAddSubgroup
    let Ppow : ℕ → AddSubgroup (localDivisionOrder E D) := fun j ↦
      { carrier := {x | ∃ a : localDivisionOrder E D, x.1 = a.1 * (π : D) ^ j}
        add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, by change _ + _ = _; rw [ha, hb, ← add_mul]; rfl⟩
        zero_mem' := ⟨0, by simp⟩
        neg_mem' := fun ⟨a, ha⟩ ↦ ⟨-a, by change -_ = _; rw [ha, ← neg_mul]; rfl⟩ }
    have hPeD : Ppow eD = Mϖ := by
      obtain ⟨u, hu⟩ := hpow_unit ϖ hϖ
      ext x
      change (∃ a : localDivisionOrder E D, x.1 = a.1 * (π : D) ^ eD) ↔
        x ∈ Ideal.span {ϖ} • (⊤ : Submodule 𝒪[E] (localDivisionOrder E D))
      rw [Submodule.ideal_span_singleton_smul]
      refine ⟨fun ⟨a, ha⟩ ↦ ⟨a * u.1, trivial, Subtype.ext (by
          change (ϖ : E) • (a.1 * (u : D)) = x.1
          rw [ha, hu, (mul_smul_comm (ϖ : E) a.1 (u : D)).symm])⟩,
        fun ⟨y, _, hy⟩ ↦ ⟨y * (u⁻¹ : (localDivisionOrder E D)ˣ).1, by
          have hy1 : x.1 = (ϖ : E) • y.1 := (congrArg Subtype.val hy).symm
          rw [hy1, hu, mul_smul_comm]
          change (ϖ : E) • y.1 = (ϖ : E) • (y.1 * (u⁻¹ : (localDivisionOrder E D)ˣ).1.1 * (u : D))
          rw [mul_assoc, show (u⁻¹ : (localDivisionOrder E D)ˣ).1.1 * (u : D) = 1 from
            congrArg Subtype.val (Units.inv_mul u), mul_one]⟩⟩
    have hP_card : ∀ j : ℕ, Nat.card ((localDivisionOrder E D) ⧸ Ppow j) = (Nat.card Q) ^ j := by
      intro j; induction j with
      | zero =>
        have hP0 : Ppow 0 = ⊤ := by ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨x, by simp⟩⟩
        rw [hP0, pow_zero]
        have _ : Subsingleton ((localDivisionOrder E D) ⧸ (⊤ : AddSubgroup _)) :=
          ⟨fun a b ↦ QuotientAddGroup.induction_on a fun _ ↦ QuotientAddGroup.induction_on b fun _ ↦
            QuotientAddGroup.eq.mpr trivial⟩
        exact Nat.card_unique
      | succ k ih =>
        have hle : Ppow (k + 1) ≤ Ppow k := fun _ ⟨a, ha⟩ ↦
          ⟨a * ⟨(π : D), hπ_mem⟩, by rw [ha, pow_succ', ← mul_assoc]; rfl⟩
        let H := (Ppow k).map (QuotientAddGroup.mk' (Ppow (k + 1)))
        let φ : localDivisionOrder E D →+ H :=
          { toFun := fun a ↦ ⟨QuotientAddGroup.mk' (Ppow (k + 1))
              ⟨a.1 * (π : D) ^ k, (localDivisionOrder E D).mul_mem a.2 (pow_mem hπ_mem k)⟩,
              ⟨_, ⟨a, rfl⟩, rfl⟩⟩
            map_zero' := by
              apply Subtype.ext
              change QuotientAddGroup.mk' (Ppow (k + 1))
                ⟨(0 : localDivisionOrder E D).1 * (π : D) ^ k, _⟩ = 0
              rw [← AddMonoidHom.mem_ker, QuotientAddGroup.ker_mk']; exact ⟨0, by simp⟩
            map_add' := fun a b ↦ by
              apply Subtype.ext
              change QuotientAddGroup.mk' _ _ = QuotientAddGroup.mk' _ _ + QuotientAddGroup.mk' _ _
              rw [← map_add]; congr 1; apply Subtype.ext
              change (a.1 + b.1) * (π : D) ^ k = a.1 * (π : D) ^ k + b.1 * (π : D) ^ k
              rw [add_mul] }
        have hφ_surj : Function.Surjective φ := fun ⟨q, ⟨_, ⟨a, ha⟩, hq⟩⟩ ↦
          ⟨a, Subtype.ext (by
            change QuotientAddGroup.mk' _ ⟨a.1 * (π : D) ^ k, _⟩ = q
            rw [← hq]; congr 1; exact Subtype.ext ha.symm)⟩
        have hφ_ker : φ.ker = (mkQ.toAddMonoidHom).ker := by
          ext a; rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, Subtype.ext_iff]
          change QuotientAddGroup.mk' (Ppow (k + 1)) ⟨a.1 * (π : D) ^ k, _⟩ = 0 ↔ mkQ a = 0
          rw [← AddMonoidHom.mem_ker, QuotientAddGroup.ker_mk', hmkQ_ker]
          change (∃ b : localDivisionOrder E D, a.1 * (π : D) ^ k = b.1 * (π : D) ^ (k + 1)) ↔ _
          rw [hPD_gen]
          have hπk : (π : D) ^ k ≠ 0 := pow_ne_zero k π.ne_zero
          refine ⟨fun ⟨b, hb⟩ ↦ ?_,
            fun ⟨⟨b, hb⟩, _⟩ ↦ ⟨b, by rw [hb, mul_assoc, ← pow_succ']⟩⟩
          have hab : a.1 = b.1 * (π : D) :=
            mul_right_cancel₀ hπk (by rw [hb, pow_succ', ← mul_assoc])
          have ha_max : a ∈ localDivisionMaximalIdeal E D := by
            rw [show a = b * ⟨(π : D), hπ_mem⟩ from Subtype.ext hab]
            exact (localDivisionMaximalIdeal E D).mul_mem_left _ _
              ((hw_max π hπ_mem).mpr (by omega))
          exact (hPD_gen a).mp ha_max
        have hcard_H : Nat.card H = Nat.card Q := by
          have h1 :=
            Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv
          have h2 := Nat.card_congr
            (QuotientAddGroup.quotientKerEquivOfSurjective mkQ.toAddMonoidHom hmkQ_surj).toEquiv
          rw [← h1, hφ_ker, h2]
        have hcard_quot : Nat.card (((localDivisionOrder E D) ⧸ Ppow (k + 1)) ⧸ H) =
            Nat.card ((localDivisionOrder E D) ⧸ Ppow k) :=
          Nat.card_congr (QuotientAddGroup.quotientQuotientEquivQuotient _ _ hle).toEquiv
        have hlag : Nat.card ((localDivisionOrder E D) ⧸ Ppow (k + 1)) =
            Nat.card (((localDivisionOrder E D) ⧸ Ppow (k + 1)) ⧸ H) * Nat.card H := by
          rw [← AddSubgroup.index_eq_card H, mul_comm, AddSubgroup.card_mul_index H]
        rw [hlag, hcard_quot, hcard_H, ih, pow_succ]
    have hpow_eq : Nat.card 𝓀[E] ^ (deg E D ^ 2) = Nat.card 𝓀[E] ^ (deg E D * eD) := by
      calc Nat.card 𝓀[E] ^ (deg E D ^ 2)
          = Nat.card ((localDivisionOrder E D) ⧸ Mϖ) :=
            (card_quotient_varpi_localDivisionOrder hϖ).symm
        _ = Nat.card ((localDivisionOrder E D) ⧸ Ppow eD) := by rw [hPeD]
        _ = (Nat.card Q) ^ eD := hP_card eD
        _ = Nat.card 𝓀[E] ^ (deg E D * eD) := by rw [hcard_Q, ← pow_mul]
    have hexp : deg E D ^ 2 = deg E D * eD := (Nat.pow_right_injective Finite.one_lt_card) hpow_eq
    nlinarith
  have hπ_w1 : w π = 1 := by rw [hπ_w, hg_eq_one]; rfl
  have heD_eq : eD = deg E D := by rw [hg_eq_one, one_mul] at hgeD; exact hgeD
  obtain ⟨τ, hτ_gen, hτ_conj⟩ := exists_conj_gal_generator ι e he_F he_E π hπ_w1
  refine ⟨π, hπ_mem, ι, e, τ, ?_, hPD_gen, fun ϖ' hϖ' ↦ heD_eq ▸ hpow_unit ϖ' hϖ',
    he_F, he_E, hτ_gen, hτ_conj⟩
  refine TauCeti.irreducible_of_valuation_eq hϖ ?_
  have hval_eq := (TauCeti.toAdd_normalizedValuation_eq_iff_valuation_eq
    (reducedNormUnits E D π) ϖE_u).mp (by
      rw [TauCeti.normalizedValuation_irreducible hϖ]; exact hπ_w1)
  simpa [ϖE_u, val_reducedNormUnits] using hval_eq

end LocalDivisionDVR

end PaperLib.IntegralOrder
