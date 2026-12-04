module

public import PaperLib.RingTheory.BigCohenMacaulay.CyclicPurity
public import Mathlib.RingTheory.Invariant.Defs
public import TauCeti.RingTheory.CohenMacaulay.Ring
public import TauCeti.RingTheory.UniversallyCatenary

import PaperLib.RingTheory.BigCohenMacaulay.SystemOfParameters
import PaperLib.RingTheory.Invariant.Reynolds
import TauCeti.RingTheory.CohenMacaulay.Catenary
import TauCeti.RingTheory.CohenMacaulay.RegularSequence
import TauCeti.RingTheory.KrullDimension.Integral

/-!
# Hochster–Eagon Cyclically Pure, Split, and Finite-Group Invariant Descent

This module establishes Krull-dimension invariance and regular-sequence descent along cyclically
pure homomorphisms, local and global Hochster–Eagon split integral descent of Cohen–Macaulayness,
the Reynolds averaging operator for finite-group actions when `Nat.card G` is invertible, and the
Hochster–Eagon theorem for finite-group invariant rings `FixedPoints.subring S G` and general
`Algebra.IsInvariant` extensions.

## Main declarations

- `RingHom.IsCyclicallyPure.ringKrullDim_eq_of_isIntegral`,
  `RingHom.IsCyclicallyPure.isWeaklyRegular_of_map`,
  `RingHom.IsCyclicallyPure.ofList_map_ne_top_iff`, `RingHom.IsCyclicallyPure.isRegular_of_map`:
  Krull-dimension and regular-sequence descent along cyclically pure homomorphisms.
- `RingHom.IsCyclicallyPure.isCohenMacaulay_of_isIntegral_of_ringKrullDim_eq`,
  `RingHom.IsCyclicallyPure.isCohenMacaulay_self_of_isIntegral_of_ringKrullDim_eq`,
  `RingHom.IsCyclicallyPure.isCohenMacaulay_of_isIntegral_of_isLocalRing`,
  `RingHom.IsCyclicallyPure.isCohenMacaulay_of_isIntegral_of_hasGoingDown`: local cyclically pure
  integral descent of Cohen–Macaulayness.
- `Algebra.IsLinearlySplit.isCohenMacaulay_of_isIntegral_of_ringKrullDim_eq`,
  `Algebra.IsLinearlySplit.instLocalization`,
  `Algebra.IsLinearlySplit.isCohenMacaulay_of_isIntegral_of_height_eq`,
  `Algebra.IsLinearlySplit.isCohenMacaulay_of_isIntegral_of_hasGoingDown`,
  `Algebra.IsLinearlySplit.isCohenMacaulay_of_isIntegral_of_isTorsionFree`: localization stability
  and global linearly split integral descent.
- `MulSemiringAction.reynoldsLinearMap`, `MulSemiringAction.isLinearlySplit_fixedPoints`,
  `MulSemiringAction.height_eq_height_under_fixedPoints`,
  `MulSemiringAction.ringKrullDim_fixedPoints_eq`, `MulSemiringAction.isNoetherianRing_fixedPoints`,
  `MulSemiringAction.isCohenMacaulay_fixedPoints`,
  `MulSemiringAction.isUniversallyCatenary_fixedPoints`,
  `MulSemiringAction.isIntegrallyClosed_fixedPoints`, `Algebra.IsInvariant.isCohenMacaulay`:
  Reynolds averaging operator and Hochster–Eagon theorem for finite-group invariant rings.
-/

@[expose] public section

open scoped TensorProduct Pointwise
open IsLocalRing RingTheory.Sequence

universe u v w

/-! ### Noetherian and regular-sequence descent along cyclically pure homomorphisms -/

namespace RingHom.IsCyclicallyPure

/-- If `algebraMap R S` is cyclically pure and `S` is integral over `R`, then `R` and `S` have equal
Krull dimension. -/
theorem ringKrullDim_eq_of_isIntegral {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] (hf : (algebraMap R S).IsCyclicallyPure) :
    ringKrullDim R = ringKrullDim S := by
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hf.injective
  exact TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul.symm

/-- **Weakly regular sequence descent along cyclically pure homomorphisms.** For any cyclically pure
ring homomorphism `f : R →+* S` and finite list `rs : List R`, if `rs.map f` is weakly `S`-regular
on `S`, then `rs` is weakly `R`-regular on `R`. -/
theorem isWeaklyRegular_of_map {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    {f : R →+* S} (hf : f.IsCyclicallyPure) {rs : List R}
    (hreg : IsWeaklyRegular S (rs.map f)) : IsWeaklyRegular R rs := by
  rw [isWeaklyRegular_iff] at hreg ⊢; intro i hi
  have hstep := hreg i (by simpa using hi)
  rw [← List.map_take, List.getElem_map, Ideal.smul_eq_mul, Ideal.mul_top] at hstep
  rw [Ideal.smul_eq_mul, Ideal.mul_top]
  set JR := Ideal.ofList (rs.take i) with hJR
  set JS := Ideal.ofList ((rs.take i).map f) with hJS
  refine isSMulRegular_iff_right_eq_zero_of_smul.mpr fun q hq ↦ ?_
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
    Ideal.Quotient.eq_zero_iff_mem] at hq
  rw [Ideal.Quotient.eq_zero_iff_mem]
  have hqS : Ideal.Quotient.mk JS (f r) = 0 := hstep.right_eq_zero_of_smul <| by
    change algebraMap S (S ⧸ JS) (f rs[i]) * Ideal.Quotient.mk JS (f r) = 0
    rw [Ideal.Quotient.algebraMap_eq, ← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, hJS,
      ← Ideal.map_ofList, ← hJR]
    exact Ideal.mem_map_of_mem f hq
  rw [Ideal.Quotient.eq_zero_iff_mem, hJS, ← Ideal.map_ofList, ← hJR] at hqS
  exact (hf.mem_map_iff JR r).mp hqS

/-- Along a cyclically pure homomorphism `f : R →+* S`, `Ideal.ofList (rs.map f) ≠ ⊤` if and only if
`Ideal.ofList rs ≠ ⊤`. -/
theorem ofList_map_ne_top_iff {R : Type u} {S : Type v} [CommSemiring R] [CommSemiring S]
    {f : R →+* S} (hf : f.IsCyclicallyPure) (rs : List R) :
    Ideal.ofList (rs.map f) ≠ ⊤ ↔ Ideal.ofList rs ≠ ⊤ := by
  rw [← Ideal.map_ofList]
  exact ⟨fun hne htop ↦ hne (htop ▸ Ideal.map_top f), hf.map_ne_top_of_ne_top⟩

/-- **Regular sequence descent along cyclically pure homomorphisms.** For any cyclically pure ring
homomorphism `f : R →+* S` and finite list `rs : List R`, if `rs.map f` is `S`-regular on `S`, then
`rs` is `R`-regular on `R`. -/
theorem isRegular_of_map {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    {f : R →+* S} (hf : f.IsCyclicallyPure) {rs : List R}
    (hreg : IsRegular S (rs.map f)) : IsRegular R rs := by
  refine ⟨hf.isWeaklyRegular_of_map hreg.toIsWeaklyRegular, ?_⟩
  have htopS : Ideal.ofList (rs.map f) ≠ ⊤ := by
    have h := hreg.top_ne_smul; rwa [Ideal.smul_eq_mul, Ideal.mul_top, ne_comm] at h
  have htopR : Ideal.ofList rs ≠ ⊤ := (hf.ofList_map_ne_top_iff rs).mp htopS
  rwa [Ideal.smul_eq_mul, Ideal.mul_top, ne_comm]

end RingHom.IsCyclicallyPure

/-! ### Hochster–Eagon split subring and finite-group invariant descent -/

/-- Local-to-global test for weak regularity of a list `ys` on a commutative ring `S` via maximal
localizations `Localization.AtPrime N`. -/
private theorem isWeaklyRegular_of_localization_maximal {S : Type v} [CommRing S] (ys : List S)
    (hloc : ∀ (N : Ideal S) [N.IsMaximal],
      IsWeaklyRegular (Localization.AtPrime N) (ys.map (algebraMap S (Localization.AtPrime N)))) :
    IsWeaklyRegular S ys := by
  rw [isWeaklyRegular_iff]; intro i hi
  rw [Ideal.smul_eq_mul, Ideal.mul_top]
  refine isSMulRegular_iff_right_eq_zero_of_smul.mpr fun q hq ↦ ?_
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
    Ideal.Quotient.eq_zero_iff_mem] at hq
  rw [Ideal.Quotient.eq_zero_iff_mem]
  refine Ideal.mem_of_localization_maximal fun N _ ↦ ?_
  have hstep := (isWeaklyRegular_iff _ _).mp (hloc N) i (by simpa using hi)
  rw [← List.map_take, List.getElem_map, Ideal.smul_eq_mul, Ideal.mul_top] at hstep
  set J := Ideal.ofList ((ys.take i).map (algebraMap S (Localization.AtPrime N))) with hJ
  have hqN : Ideal.Quotient.mk J (algebraMap S (Localization.AtPrime N) s) = 0 :=
    hstep.right_eq_zero_of_smul <| by
      change algebraMap (Localization.AtPrime N) _ (algebraMap S (Localization.AtPrime N) ys[i]) *
        Ideal.Quotient.mk J (algebraMap S (Localization.AtPrime N) s) = 0
      rw [Ideal.Quotient.algebraMap_eq, ← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, hJ,
        ← Ideal.map_ofList]
      exact Ideal.mem_map_of_mem _ hq
  rwa [Ideal.Quotient.eq_zero_iff_mem, hJ, ← Ideal.map_ofList] at hqN

namespace RingHom.IsCyclicallyPure

section LocalIntegralDescent

variable {R : Type u} {S : Type v} [CommRing R] [IsLocalRing R]
  [CommRing S] [Algebra R S] [Algebra.IsIntegral R S] [TauCeti.Ring.IsCohenMacaulay S]

/-- **Hochster–Eagon local cyclically pure integral descent.** Let `(R, 𝔪)` be a commutative local
ring and let `R → S` be a cyclically pure integral algebra homomorphism into a Cohen–Macaulay ring
`S`. If `ringKrullDim (Localization.AtPrime N) = ringKrullDim R` for every maximal ideal `N` of `S`,
then `R` is a Cohen–Macaulay local ring. -/
theorem isCohenMacaulay_of_isIntegral_of_ringKrullDim_eq
    (hpure : (algebraMap R S).IsCyclicallyPure)
    (hdim : ∀ (N : Ideal S) [N.IsMaximal],
      ringKrullDim (Localization.AtPrime N) = ringKrullDim R) :
    TauCeti.Ring.IsCohenMacaulay R := by
  have : IsNoetherianRing R := hpure.isNoetherianRing
  obtain ⟨rs, hrs⟩ := IsLocalRing.exists_isListSystemOfParameters R
  have hweakS : IsWeaklyRegular S (rs.map (algebraMap R S)) := by
    refine isWeaklyRegular_of_localization_maximal _ fun N _ ↦ ?_
    have hunder : N.under R = maximalIdeal R :=
      eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal N)
    have hCM_N : Module.IsCohenMacaulay (Localization.AtPrime N) (Localization.AtPrime N) :=
      TauCeti.Ring.IsCohenMacaulay.isCohenMacaulay_localization N
    rw [List.map_map]
    let φN : R →+* Localization.AtPrime N :=
      (algebraMap S (Localization.AtPrime N)).comp (algebraMap R S)
    change IsWeaklyRegular (Localization.AtPrime N) (rs.map φN)
    refine (hCM_N.isRegular_of_le_radical ?_ ?_ ?_).toIsWeaklyRegular
    · intro x hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      have hrN : algebraMap R S r ∈ N := by
        rw [← Ideal.mem_comap, ← Ideal.under_def, hunder]; exact hrs.mem_maximalIdeal hr
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime N) N _).mpr hrN
    · intro z hz
      rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]; rintro P ⟨hge, hPprime⟩
      have := hPprime
      have hsub : P = maximalIdeal (Localization.AtPrime N) := by
        let Q : Ideal S := P.under S
        have hQN : Q ≤ N := fun s hs ↦ by
          by_contra hsN
          exact hPprime.ne_top (P.eq_top_of_isUnit_mem hs
            (IsLocalization.map_units (Localization.AtPrime N) (⟨s, hsN⟩ : N.primeCompl)))
        have hrsQ : Ideal.ofList rs ≤ Q.under R := Ideal.span_le.mpr fun r hr ↦
          hge (Ideal.mem_sup_left (Ideal.subset_span (List.mem_map_of_mem (f := φN) hr)))
        have hQunder_prime : (Q.under R).IsPrime := Ideal.IsPrime.under R Q
        have hmQ : maximalIdeal R ≤ Q.under R :=
          hrs.radical_ofList_eq_maximalIdeal ▸ hQunder_prime.isRadical.radical_le_iff.mpr hrsQ
        have hQunder : Q.under R = N.under R :=
          (le_antisymm (le_maximalIdeal hQunder_prime.ne_top) hmQ).trans hunder.symm
        have hQN_eq : Q = N := eq_of_le_of_not_lt hQN fun hlt ↦
          (Ideal.IsIntegral.under_lt_under (R := R) hlt).ne hQunder
        have hmapQ : Q.map (algebraMap S (Localization.AtPrime N)) ≤ P :=
          Ideal.map_le_iff_le_comap.mpr le_rfl
        rw [hQN_eq, Localization.AtPrime.map_eq_maximalIdeal] at hmapQ
        exact le_antisymm (le_maximalIdeal hPprime.ne_top) hmapQ
      exact hsub ▸ hz
    · rw [List.length_map, Module.supportDim_self_eq_ringKrullDim, hdim N,
        hrs.length_eq_ringKrullDim]
  have hregR : IsRegular R rs := IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal R
    (fun r hr ↦ hrs.mem_maximalIdeal hr) (hpure.isWeaklyRegular_of_map hweakS)
  rw [TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing,
    Module.isCohenMacaulay_iff_supportDim_le_depth, Module.supportDim_self_eq_ringKrullDim,
    ← hrs.length_eq_ringKrullDim, IsLocalRing.depth_eq_sSup_length_isRegular]
  exact WithBot.coe_le_coe.mpr (le_sSup ⟨rs, hregR, fun r hr ↦ hrs.mem_maximalIdeal hr, rfl⟩)

/-- Module-level form of
`RingHom.IsCyclicallyPure.isCohenMacaulay_of_isIntegral_of_ringKrullDim_eq`. -/
theorem isCohenMacaulay_self_of_isIntegral_of_ringKrullDim_eq
    (hpure : (algebraMap R S).IsCyclicallyPure)
    (hdim : ∀ (N : Ideal S) [N.IsMaximal],
      ringKrullDim (Localization.AtPrime N) = ringKrullDim R) :
    Module.IsCohenMacaulay R R := by
  have : IsNoetherianRing R := hpure.isNoetherianRing
  exact TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mp
    (isCohenMacaulay_of_isIntegral_of_ringKrullDim_eq hpure hdim)

/-- **Unconditional local-to-local cyclically pure integral descent.** If `(R, 𝔪)` and `(S, 𝔫)` are
local rings and `R → S` is a cyclically pure integral homomorphism with `S` Cohen–Macaulay, then
`R` is Cohen–Macaulay (with no dimension hypothesis needed). -/
theorem isCohenMacaulay_of_isIntegral_of_isLocalRing [IsLocalRing S]
    (hpure : (algebraMap R S).IsCyclicallyPure) :
    TauCeti.Ring.IsCohenMacaulay R := by
  refine isCohenMacaulay_of_isIntegral_of_ringKrullDim_eq hpure fun N _ ↦ ?_
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height N,
    eq_maximalIdeal (inferInstance : N.IsMaximal), maximalIdeal_height_eq_ringKrullDim,
    hpure.ringKrullDim_eq_of_isIntegral]

/-- **Unconditional going-down cyclically pure integral descent.** If `(R, 𝔪)` is a local ring and
`R → S` is a cyclically pure integral homomorphism satisfying going-down into a Cohen–Macaulay ring
`S`, then `R` is Cohen–Macaulay. -/
theorem isCohenMacaulay_of_isIntegral_of_hasGoingDown [Algebra.HasGoingDown R S]
    (hpure : (algebraMap R S).IsCyclicallyPure) :
    TauCeti.Ring.IsCohenMacaulay R := by
  have : IsNoetherianRing R := hpure.isNoetherianRing
  refine isCohenMacaulay_of_isIntegral_of_ringKrullDim_eq hpure fun N _ ↦ ?_
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height N,
    Ideal.height_eq_height_under_of_isIntegral_of_hasGoingDown (R := R) N,
    eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal N),
    maximalIdeal_height_eq_ringKrullDim]

end LocalIntegralDescent

end RingHom.IsCyclicallyPure

namespace Algebra.IsLinearlySplit

/-- Linearly split local integral descent of Cohen–Macaulayness under maximal-localization
equidimensionality. -/
theorem isCohenMacaulay_of_isIntegral_of_ringKrullDim_eq
    {R : Type u} {S : Type v} [CommRing R] [IsLocalRing R]
    [CommRing S] [Algebra R S] [Algebra.IsIntegral R S]
    [Algebra.IsLinearlySplit R S] [TauCeti.Ring.IsCohenMacaulay S]
    (hdim : ∀ (N : Ideal S) [N.IsMaximal],
      ringKrullDim (Localization.AtPrime N) = ringKrullDim R) :
    TauCeti.Ring.IsCohenMacaulay R :=
  (Algebra.IsLinearlySplit.isCyclicallyPure_algebraMap R S)
    |>.isCohenMacaulay_of_isIntegral_of_ringKrullDim_eq hdim

/-- **Localization preserves linear splitting.** If `S` is a linearly split commutative `R`-algebra
and `M` is a multiplicative submonoid of `R`, then `Localization (Algebra.algebraMapSubmonoid S M)`
is linearly split over `Localization M`. -/
instance instLocalization (R : Type u) (S : Type v)
    [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsLinearlySplit R S] (M : Submonoid R) :
    Algebra.IsLinearlySplit (Localization M) (Localization (Algebra.algebraMapSubmonoid S M)) := by
  let Rₘ := Localization M
  let Sₘ := Localization (Algebra.algebraMapSubmonoid S M)
  let e : Rₘ ⊗[R] S ≃ₐ[Rₘ] Sₘ := Localization.tensorRightAlgEquiv M S
  refine .of_retraction_one
    ((_root_.TensorProduct.AlgebraTensorModule.rid R Rₘ Rₘ).toLinearMap.comp
      ((Algebra.IsLinearlySplit.retraction R S).baseChange Rₘ |>.comp e.symm.toLinearMap)) ?_
  have he1 : e.symm (1 : Sₘ) = (1 : Rₘ) ⊗ₜ[R] (1 : S) := e.injective <| by
    rw [AlgEquiv.apply_symm_apply]
    change (1 : Sₘ) = Localization.tensorRightAlgEquiv M S ((1 : Rₘ) ⊗ₜ[R] (1 : S))
    rw [Localization.tensorRightAlgEquiv_apply_one_tmul, map_one]
  simp [he1]

section GlobalIntegralDescent

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
  [Algebra.IsIntegral R S] [Algebra.IsLinearlySplit R S] [TauCeti.Ring.IsCohenMacaulay S]

/-- **Hochster–Eagon global linearly split integral descent.** Let `R → S` be an integral,
`R`-linearly split homomorphism of commutative rings such that `S` is Cohen–Macaulay and
`Q.height = (Q.under R).height` for every prime ideal `Q` of `S`. Then `R` is a Cohen–Macaulay
ring. -/
theorem isCohenMacaulay_of_isIntegral_of_height_eq
    (hht : ∀ (Q : Ideal S) [Q.IsPrime], Q.height = (Q.under R).height) :
    TauCeti.Ring.IsCohenMacaulay R := by
  have : IsNoetherianRing R := Algebra.IsLinearlySplit.isNoetherianRing S
  refine TauCeti.Ring.isCohenMacaulay_iff_forall_localization.mpr fun p _ ↦ ?_
  let Rₚ := Localization.AtPrime p
  let Sₚ := Localization (Algebra.algebraMapSubmonoid S p.primeCompl)
  have : Algebra.IsIntegral Rₚ Sₚ := ⟨isIntegral_localization (M := p.primeCompl) (S := S)⟩
  have hpure : (algebraMap Rₚ Sₚ).IsCyclicallyPure :=
    Algebra.IsLinearlySplit.isCyclicallyPure_algebraMap Rₚ Sₚ
  refine TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mp
    (hpure.isCohenMacaulay_of_isIntegral_of_ringKrullDim_eq fun N _ ↦ ?_)
  let Q : Ideal S := N.under S
  have hQ_under_R : Q.under R = p := by
    have htower : Q.under R = (N.under Rₚ).under R := by
      ext r; change algebraMap R S r ∈ Q ↔ algebraMap Rₚ Sₚ (algebraMap R Rₚ r) ∈ N
      rw [← IsScalarTower.algebraMap_apply R Rₚ Sₚ, IsScalarTower.algebraMap_apply R S Sₚ]; rfl
    rw [htower, eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal N),
      Localization.AtPrime.under_maximalIdeal]
  have : IsLocalization.AtPrime (Localization.AtPrime N) Q :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (Algebra.algebraMapSubmonoid S p.primeCompl) (Localization.AtPrime N) N
  let eQN : Localization.AtPrime N ≃+* Localization.AtPrime Q :=
    (IsLocalization.algEquiv Q.primeCompl
      (Localization.AtPrime N) (Localization.AtPrime Q)).toRingEquiv
  rw [ringKrullDim_eq_of_ringEquiv eQN, IsLocalization.AtPrime.ringKrullDim_eq_height Q,
    hht Q, hQ_under_R, ← IsLocalization.AtPrime.ringKrullDim_eq_height p Rₚ]

/-- Global linearly split integral descent under `Algebra.HasGoingDown R S` (no prime-height
hypothesis needed). -/
theorem isCohenMacaulay_of_isIntegral_of_hasGoingDown [Algebra.HasGoingDown R S] :
    TauCeti.Ring.IsCohenMacaulay R :=
  isCohenMacaulay_of_isIntegral_of_height_eq (S := S) fun Q _ ↦
    Ideal.height_eq_height_under_of_isIntegral_of_hasGoingDown (R := R) Q

/-- Global linearly split integral descent over an integrally closed domain `R` when `S` is
torsion-free over `R`. -/
theorem isCohenMacaulay_of_isIntegral_of_isTorsionFree
    [IsDomain R] [IsIntegrallyClosed R] [Module.IsTorsionFree R S] :
    TauCeti.Ring.IsCohenMacaulay R :=
  isCohenMacaulay_of_isIntegral_of_hasGoingDown (S := S)

end GlobalIntegralDescent

end Algebra.IsLinearlySplit

/-! ### Reynolds averaging operator and the Hochster–Eagon invariant-ring theorem -/

namespace MulSemiringAction

private lemma smul_inv_natCard_fixed {G : Type u} {S : Type v}
    [Group G] [CommRing S] [MulSemiringAction G S] (hG : IsUnit (Nat.card G : S)) (h : G) :
    h • (↑hG.unit⁻¹ : S) = ↑hG.unit⁻¹ := by
  have hcard : h • (Nat.card G : S) = (Nat.card G : S) :=
    map_natCast (MulSemiringAction.toRingHom G S h) (Nat.card G)
  apply hG.mul_left_cancel
  calc (Nat.card G : S) * (h • (↑hG.unit⁻¹ : S))
      = (h • (Nat.card G : S)) * (h • (↑hG.unit⁻¹ : S)) := by rw [hcard]
    _ = h • ((Nat.card G : S) * (↑hG.unit⁻¹ : S)) := (smul_mul' h _ _).symm
    _ = (Nat.card G : S) * (↑hG.unit⁻¹ : S) := by rw [hG.mul_val_inv, smul_one]

section ReynoldsAndHeight

variable (G : Type u) (S : Type v) [Group G] [Finite G] [CommRing S] [MulSemiringAction G S]

/-- **Reynolds averaging operator** `S →ₗ[FixedPoints.subring S G] FixedPoints.subring S G` for a
finite group `G` acting on a commutative ring `S` in which `Nat.card G` is invertible, sending
`s ↦ |G|⁻¹ ∑_{g ∈ G} g • s`. -/
noncomputable def reynoldsLinearMap (hG : IsUnit (Nat.card G : S)) :
    S →ₗ[FixedPoints.subring S G] FixedPoints.subring S G where
  toFun s :=
    ⟨(↑hG.unit⁻¹ : S) * (let _ := Fintype.ofFinite G; ∑ g : G, g • s), by
      intro h; let _ := Fintype.ofFinite G
      rw [smul_mul', smul_inv_natCard_fixed hG h, TauCeti.smul_sum_smul]⟩
  map_add' s₁ s₂ := by
    let _ := Fintype.ofFinite G; ext; simp [smul_add, Finset.sum_add_distrib, mul_add]
  map_smul' r s := by
    let _ := Fintype.ofFinite G; ext
    simp only [RingHom.id_apply, smul_eq_mul, Subring.coe_mul]
    have hsum : (∑ g : G, g • (r • s)) = (r : S) * ∑ g : G, g • s := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ ↦ ?_
      change g • ((r : S) * s) = (r : S) * (g • s); rw [smul_mul', r.2 g]
    rw [hsum]; ring

/-- Unfolding formula for `MulSemiringAction.reynoldsLinearMap` coerced to `S` using
`Fintype.ofFinite G`. -/
theorem reynoldsLinearMap_def (hG : IsUnit (Nat.card G : S)) (s : S) :
    (reynoldsLinearMap G S hG s : S) =
      (↑hG.unit⁻¹ : S) * (let _ := Fintype.ofFinite G; ∑ g : G, g • s) :=
  rfl

/-- The Reynolds averaging operator `MulSemiringAction.reynoldsLinearMap` acts as a retraction on
the invariant subring `FixedPoints.subring S G`. -/
@[simp, grind =]
theorem reynoldsLinearMap_algebraMap (hG : IsUnit (Nat.card G : S))
    (r : FixedPoints.subring S G) :
    reynoldsLinearMap G S hG (algebraMap (FixedPoints.subring S G) S r) = r := by
  let _ := Fintype.ofFinite G; ext; rw [reynoldsLinearMap_def]
  change (↑hG.unit⁻¹ : S) * ∑ g : G, g • (r : S) = (r : S)
  have hfix : ∀ g : G, g • (r : S) = (r : S) := r.2
  simp_rw [hfix]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul,
    ← mul_assoc, hG.val_inv_mul, one_mul]

/-- The Reynolds averaging operator `MulSemiringAction.reynoldsLinearMap` maps `1` to `1`. -/
@[simp, grind =] theorem reynoldsLinearMap_one (hG : IsUnit (Nat.card G : S)) :
    reynoldsLinearMap G S hG 1 = 1 := reynoldsLinearMap_algebraMap G S hG 1

/-- When `Nat.card G` is invertible in `S`, `S` is linearly split over its invariant subring
`FixedPoints.subring S G` via `MulSemiringAction.reynoldsLinearMap`. -/
theorem isLinearlySplit_fixedPoints (hG : IsUnit (Nat.card G : S)) :
    Algebra.IsLinearlySplit (FixedPoints.subring S G) S :=
  .of_retraction_one (reynoldsLinearMap G S hG) (reynoldsLinearMap_one G S hG)

/-- **Prime-height invariance for finite-group invariant subrings.** For any finite group `G`
acting on a commutative ring `S` by ring automorphisms (in arbitrary characteristic, without
requiring `Nat.card G` to be a unit) and every prime ideal `Q` of `S`,
`Q.height = (Q.under (FixedPoints.subring S G)).height`. -/
theorem height_eq_height_under_fixedPoints (Q : Ideal S) [Q.IsPrime] :
    Q.height = (Q.under (FixedPoints.subring S G)).height := by
  let R := FixedPoints.subring S G
  have : Algebra.IsIntegral R S := Algebra.IsInvariant.isIntegral R S G
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr Subtype.val_injective
  have h := Order.height_eq_of_strictMono (PrimeSpectrum.comap (algebraMap R S))
    TauCeti.primeSpectrumComap_strictMono_of_isIntegral (fun a b hb ↦ ?_) ⟨Q, ‹_›⟩
  · rwa [← PrimeSpectrum.height_eq_orderHeight, ← PrimeSpectrum.height_eq_orderHeight] at h
  · obtain ⟨P₀, hP₀⟩ := Algebra.IsIntegral.comap_surjective R S b
    have hP₀_under : P₀.asIdeal.under R = b.asIdeal := congrArg PrimeSpectrum.asIdeal hP₀
    have hlt_R : b.asIdeal < a.asIdeal.under R := (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr hb
    obtain ⟨Q₁, hP₀Q₁, hQ₁prime, hQ₁over⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime (a.asIdeal.under R) P₀.asIdeal
        (hP₀_under.trans_le hlt_R.le)
    have := hQ₁prime
    obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_under_eq R G a.asIdeal Q₁ hQ₁over.symm
    let Q₀ : Ideal S := g⁻¹ • P₀.asIdeal
    have hP₀_lt_Q₁ : P₀.asIdeal < Q₁ :=
      lt_of_le_of_ne hP₀Q₁ fun heq ↦ hlt_R.ne (by rw [← hP₀_under, heq, hQ₁over])
    have hle_S : Q₀ ≤ a.asIdeal := fun x hx ↦ by
      rw [show a.asIdeal = g⁻¹ • Q₁ by rw [hg, inv_smul_smul], Ideal.mem_inv_pointwise_smul_iff]
      exact hP₀_lt_Q₁.le (Ideal.mem_inv_pointwise_smul_iff.mp hx)
    have hlt_S : Q₀ < a.asIdeal := lt_of_le_of_ne hle_S fun heq ↦ hP₀_lt_Q₁.ne <| by
      rw [← smul_inv_smul g P₀.asIdeal, show g⁻¹ • P₀.asIdeal = Q₀ from rfl, heq, hg]
    refine ⟨⟨Q₀, P₀.isPrime.smul g⁻¹⟩, (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp hlt_S, ?_⟩
    ext1; change Q₀.under R = b.asIdeal; rw [P₀.asIdeal.under_smul R g⁻¹, hP₀_under]

/-- **Krull dimension invariance for finite-group invariant subrings** (in arbitrary
characteristic, without requiring `Nat.card G` to be invertible in `S`). -/
theorem ringKrullDim_fixedPoints_eq :
    ringKrullDim (FixedPoints.subring S G) = ringKrullDim S := by
  let R := FixedPoints.subring S G
  have : Algebra.IsIntegral R S := Algebra.IsInvariant.isIntegral R S G
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr Subtype.val_injective
  exact TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul.symm

end ReynoldsAndHeight

/-- Evaluation formula for `MulSemiringAction.reynoldsLinearMap` coerced to `S` when `[Fintype G]`
is explicitly available. -/
@[simp, grind =]
theorem coe_reynoldsLinearMap_apply (G : Type u) (S : Type v)
    [Group G] [Fintype G] [CommRing S] [MulSemiringAction G S]
    (hG : IsUnit (Nat.card G : S)) (s : S) :
    (reynoldsLinearMap G S hG s : S) = (↑hG.unit⁻¹ : S) * ∑ g : G, g • s := by
  rw [reynoldsLinearMap_def]
  let fsum : Fintype G → S := fun ft ↦ @Finset.sum G S _ (@Finset.univ G ft) fun g ↦ g • s
  change (↑hG.unit⁻¹ : S) * fsum (Fintype.ofFinite G) = (↑hG.unit⁻¹ : S) * fsum ‹Fintype G›
  rw [Subsingleton.elim (Fintype.ofFinite G) ‹Fintype G›]

section HochsterEagon

variable (G : Type u) (S : Type v) [Group G] [Finite G] [CommRing S] [MulSemiringAction G S]

/-- If `S` is Noetherian and `Nat.card G` is invertible in `S`, then `FixedPoints.subring S G` is
Noetherian. -/
theorem isNoetherianRing_fixedPoints [IsNoetherianRing S] (hG : IsUnit (Nat.card G : S)) :
    IsNoetherianRing (FixedPoints.subring S G) := by
  have : Algebra.IsLinearlySplit (FixedPoints.subring S G) S := isLinearlySplit_fixedPoints G S hG
  exact Algebra.IsLinearlySplit.isNoetherianRing S

/-- **Hochster–Eagon theorem for finite-group invariant rings.** Let `S` be a Cohen–Macaulay ring
and let `G` be a finite group acting on `S` by ring automorphisms such that `Nat.card G` is a unit
in `S`. Then the invariant subring `FixedPoints.subring S G` is a Cohen–Macaulay ring. -/
theorem isCohenMacaulay_fixedPoints [TauCeti.Ring.IsCohenMacaulay S]
    (hG : IsUnit (Nat.card G : S)) :
    TauCeti.Ring.IsCohenMacaulay (FixedPoints.subring S G) := by
  let R := FixedPoints.subring S G
  have : Algebra.IsIntegral R S := Algebra.IsInvariant.isIntegral R S G
  have : Algebra.IsLinearlySplit R S := isLinearlySplit_fixedPoints G S hG
  exact Algebra.IsLinearlySplit.isCohenMacaulay_of_isIntegral_of_height_eq
    (height_eq_height_under_fixedPoints G S)

/-- Under the hypotheses of the Hochster–Eagon theorem, `FixedPoints.subring S G` is universally
catenary. -/
theorem isUniversallyCatenary_fixedPoints [TauCeti.Ring.IsCohenMacaulay S]
    (hG : IsUnit (Nat.card G : S)) :
    TauCeti.Excellence.IsUniversallyCatenary (FixedPoints.subring S G) := by
  have hCM := isCohenMacaulay_fixedPoints G S hG
  exact TauCeti.Excellence.isUniversallyCatenary_of_forall_isCohenMacaulay
    hCM.isCohenMacaulay_localization

end HochsterEagon

/-- For any group `G` acting by ring automorphisms on an integrally closed integral domain `A`, the
invariant subring `FixedPoints.subring A G` is an integrally closed domain. -/
theorem isIntegrallyClosed_fixedPoints (G : Type u) (A : Type v)
    [Group G] [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [MulSemiringAction G A] :
    IsIntegrallyClosed (FixedPoints.subring A G) := by
  let R := FixedPoints.subring A G
  rw [isIntegrallyClosed_iff (FractionRing R)]; intro x hx
  obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) x
  obtain ⟨p, hp_monic, hp_eval⟩ := hx
  have hs0 : ((s : R) : A) ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero s.2 (Subtype.ext h0)
  have hsA : ((s : R) : A) ∈ nonZeroDivisors A := mem_nonZeroDivisors_iff_ne_zero.mpr hs0
  let y : FractionRing A := IsLocalization.mk' (FractionRing A) (r : A) ⟨(s : R), hsA⟩
  have hle : nonZeroDivisors R ≤ (nonZeroDivisors A).comap R.subtype := fun u hu ↦
    mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 ↦ nonZeroDivisors.ne_zero hu (Subtype.ext h0)
  let ι : FractionRing R →+* FractionRing A := IsLocalization.map (FractionRing A) R.subtype hle
  have hι : ι (IsLocalization.mk' (FractionRing R) r s) = y := IsLocalization.map_mk' hle r s
  have hy_int : IsIntegral A y := by
    refine ⟨p.map R.subtype, hp_monic.map _, ?_⟩
    rw [← hι, Polynomial.eval₂_map]
    have heval : ∀ q : Polynomial R,
        Polynomial.eval₂ ((algebraMap A (FractionRing A)).comp R.subtype)
          (ι (IsLocalization.mk' (FractionRing R) r s)) q =
        ι (Polynomial.eval₂ (algebraMap R (FractionRing R))
          (IsLocalization.mk' (FractionRing R) r s) q) := fun q ↦ by
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ h₁ h₂ => rw [Polynomial.eval₂_add, Polynomial.eval₂_add, map_add, h₁, h₂]
      | monomial k c =>
        rw [Polynomial.eval₂_monomial, Polynomial.eval₂_monomial, map_mul, map_pow,
          RingHom.comp_apply, IsLocalization.map_eq hle c]
    rw [heval p, hp_eval, map_zero]
  obtain ⟨a, ha⟩ := (isIntegrallyClosed_iff (FractionRing A)).mp ‹IsIntegrallyClosed A› hy_int
  have has : a * ((s : R) : A) = (r : A) :=
    IsFractionRing.injective A (FractionRing A) (by rw [map_mul, ha, IsLocalization.mk'_spec])
  refine ⟨⟨a, fun g ↦ mul_right_cancel₀ hs0 ?_⟩, ?_⟩
  · rw [← (s : R).2 g, ← smul_mul' g, has, r.2 g, ← has, (s : R).2 g]
  · rw [IsLocalization.eq_mk'_iff_mul_eq, ← map_mul]
    exact congrArg (algebraMap R (FractionRing R)) (Subtype.ext has)

end MulSemiringAction

/-- **General `Algebra.IsInvariant` form of the Hochster–Eagon theorem.** If `R → S` is an
injective `G`-equivariant invariant extension for a finite group `G` (`[SMulCommClass G R S]`,
`[Algebra.IsInvariant R S G]`, `[FaithfulSMul R S]`) with `IsUnit (Nat.card G : S)` and `S` is
Cohen–Macaulay, then `R` is a Cohen–Macaulay ring. -/
theorem Algebra.IsInvariant.isCohenMacaulay (R : Type u) (S : Type v) (G : Type w)
    [CommRing R] [CommRing S] [Algebra R S] [Group G] [Finite G] [MulSemiringAction G S]
    [SMulCommClass G R S] [Algebra.IsInvariant R S G] [FaithfulSMul R S]
    [TauCeti.Ring.IsCohenMacaulay S] (hG : IsUnit (Nat.card G : S)) :
    TauCeti.Ring.IsCohenMacaulay R := by
  have hinj : Function.Injective (algebraMap R S) := FaithfulSMul.algebraMap_injective R S
  have hrange : (algebraMap R S).range = FixedPoints.subring S G := by
    ext s; refine ⟨?_, fun hs ↦ Algebra.IsInvariant.isInvariant (A := R) (G := G) s hs⟩
    rintro ⟨r, rfl⟩ g; rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]
  have := MulSemiringAction.isCohenMacaulay_fixedPoints G S hG
  exact ((RingEquiv.ofBijective (algebraMap R S).rangeRestrict
    ⟨fun _ _ hxy ↦ hinj (congrArg Subtype.val hxy), (algebraMap R S).rangeRestrict_surjective⟩
      |>.trans (RingEquiv.subringCongr hrange)).symm).isCohenMacaulay

end
