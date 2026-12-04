/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisAction
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact

import Mathlib.NumberTheory.NumberField.ClassNumber
import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteSIdeles
import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
import TauCeti.RingTheory.ClassGroup.HeightOneSpectrum
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology
import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
import TauCeti.Topology.Algebra.Group.ClosedSubgroup
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# `S`-Local Ideles, `S`-Idele Class Groups, and `S`-Local Quotients

Let `K` be a number field and `S` a finite set of finite places of `K`. Under standard Lean axioms,
this module develops the topological group structure of the `S`-ideles `I_{K,S}`
(`TauCeti.GlobalNumberFields.sIdeles K S`), the `S`-idele class group `C_{K,S} = I_{K,S} / U_{K,S}`,
the compact subgroup `Γ_S = {1} × ∏_{v ∉ S} 𝒪_{K_v}ˣ`, and the `S`-local quotients
`J_{K,S} = C_{K,S} / Γ̄_S` and `J_{K,S}¹ = C_{K,S}¹ / Γ̄_S`. When the classes of the primes in `S`
generate `ClassGroup (𝓞 K)`, the open embedding `C_{K,S} → C_K` is a topological group isomorphism
restricting to `C_{K,S}¹ ≃ₜ* C_K¹`.

## Main declarations

* `NumberField.AdelicTheta.Global.sPrincipalSubgroup`: the subgroup `Kˣ ∩ I_{K,S} = U_{K,S}` inside
  `TauCeti.GlobalNumberFields.sIdeles K S`.
* `NumberField.AdelicTheta.Global.sIdeleClassGroup` and
  `NumberField.AdelicTheta.Global.sIdeleClassNormOne`: the `S`-idele class group `C_{K,S}` and its
  compact norm-one subgroup `C_{K,S}¹`.
* `NumberField.AdelicTheta.Global.sIdeleClassToIdeleClass` and
  `NumberField.AdelicTheta.Global.sIdeleClassNormOneToNormOne`: the open embedding `C_{K,S} →ₜ* C_K`
  and closed embedding `C_{K,S}¹ →ₜ* C_K¹`.
* `NumberField.AdelicTheta.Global.sIdeleClassEquivIdeleClass` and
  `NumberField.AdelicTheta.Global.sIdeleClassNormOneEquivNormOne`: the topological group
  isomorphisms `C_{K,S} ≃ₜ* C_K` and `C_{K,S}¹ ≃ₜ* C_K¹` when `S` generates `ClassGroup (𝓞 K)`.
* `NumberField.AdelicTheta.Global.awayIntegralUnitsIdele`,
  `NumberField.AdelicTheta.Global.sLocalIdeleClassGroup`, and
  `NumberField.AdelicTheta.Global.sLocalIdeleClassNormOne`: the compact subgroup `Γ_S` and the
  `S`-local quotients `J_{K,S}` and `J_{K,S}¹`.
* `NumberField.AdelicTheta.Global.sLocalIdeleGroup` and
  `NumberField.AdelicTheta.Global.sIdelesQuotientAwayUnitsEquiv`: the `S`-local idele group
  `K_∞ˣ × ∏_{v ∈ S} K_vˣ` and the topological isomorphism `I_{K,S} / Γ_S ≃ₜ* sLocalIdeleGroup K S`.

## Source correspondence

* Textbook references: J. Neukirch, *Algebraic Number Theory* (Springer, 1999), Ch. VI §1; A. Weil,
  *Basic Number Theory* (Springer, 1974), Ch. IV §4.
* Blueprint labels: `prop:s-local-ideles:coord-cont`, `def:s-local-ideles:s-ideles`,
  `def:s-local-ideles:s-class`, `thm:s-local-ideles:class-iso`, `def:s-local-ideles:gamma-s-local`,
  `thm:s-local-ideles:local-iso`.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.InfinitePlace
  Topology Filter TauCeti.GlobalNumberFields
open scoped NumberField NNReal

namespace NumberField.AdelicTheta.Global

variable (K : Type*) [Field K] [NumberField K]

/-! ### Continuity helpers for idele projections and embeddings -/

private lemma continuous_units_of_val {G M : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Monoid M] [TopologicalSpace M]
    (f : G →* Mˣ) (hf : Continuous fun x : G ↦ (f x : M)) : Continuous f :=
  Units.continuous_iff.mpr ⟨hf, (hf.comp continuous_inv).congr fun x ↦ by simp⟩

/-- `IdeleGroup.toFiniteIdele` is continuous for the units topologies. -/
@[scoped continuity, scoped fun_prop]
theorem continuous_toFiniteIdele : Continuous (IdeleGroup.toFiniteIdele (𝓞 K) K) :=
  continuous_units_of_val (IdeleGroup.toFiniteIdele (𝓞 K) K)
    ((continuous_snd.comp Units.continuous_val).congr fun x ↦
      (IdeleGroup.coe_toFiniteIdele (𝓞 K) K x).symm)

/-- `IdeleGroup.ofFiniteIdele` is continuous for the units topologies. -/
@[scoped continuity, scoped fun_prop]
theorem continuous_ofFiniteIdele : Continuous (IdeleGroup.ofFiniteIdele (𝓞 K) K) :=
  continuous_units_of_val (IdeleGroup.ofFiniteIdele (𝓞 K) K)
    ((continuous_const.prodMk Units.continuous_val).congr fun a ↦
      (IdeleGroup.coe_ofFiniteIdele (𝓞 K) K a).symm)

/-- `IdeleGroup.ofInfiniteIdele` is continuous for the units topologies. -/
@[scoped continuity, scoped fun_prop]
theorem continuous_ofInfiniteIdele : Continuous (IdeleGroup.ofInfiniteIdele (𝓞 K) K) :=
  continuous_units_of_val (IdeleGroup.ofInfiniteIdele (𝓞 K) K)
    ((Units.continuous_val.prodMk continuous_const).congr fun a ↦
      (IdeleGroup.coe_ofInfiniteIdele (𝓞 K) K a).symm)

/-- The finite coordinate projection `v.ideleFiniteCoord` is continuous. -/
@[scoped continuity, scoped fun_prop]
theorem continuous_ideleFiniteCoord (v : HeightOneSpectrum (𝓞 K)) :
    Continuous (v.ideleFiniteCoord (K := K)) :=
  continuous_units_of_val (v.ideleFiniteCoord (K := K))
    ((((RestrictedProduct.continuous_eval v).comp
        (continuous_snd (X := InfiniteAdeleRing K) (Y := FiniteAdeleRing (𝓞 K) K))).comp
        (Units.continuous_val (M := AdeleRing (𝓞 K) K))).congr
      fun x ↦ (v.coe_ideleFiniteCoord x).symm)

/-- The infinite coordinate projection `w.ideleInfiniteCoord` is continuous. -/
@[scoped continuity, scoped fun_prop]
theorem continuous_ideleInfiniteCoord (w : InfinitePlace K) :
    Continuous (w.ideleInfiniteCoord (R := 𝓞 K)) :=
  continuous_units_of_val (w.ideleInfiniteCoord (R := 𝓞 K))
    ((((continuous_apply w).comp
        (continuous_fst (X := InfiniteAdeleRing K) (Y := FiniteAdeleRing (𝓞 K) K))).comp
        (Units.continuous_val (M := AdeleRing (𝓞 K) K))).congr
      fun x ↦ (w.coe_ideleInfiniteCoord x).symm)

/-! ### 1. `S`-ideles and `S`-units -/

/-- Contraction of a height-one prime ideal of `R` to `R` itself is the identity. -/
private lemma under_ringOfIntegers_self {R : Type*} [CommRing R] [IsDedekindDomain R]
    (v : HeightOneSpectrum R) : v.under R = v := by
  ext1
  exact Ideal.comap_id v.asIdeal

/-- The primes of `R` lying above a set `S` of primes of `R` coincide with `S`. -/
private lemma primesAbove_ringOfIntegers_self {R : Type*} [CommRing R]
    [IsDedekindDomain R] (S : Set (HeightOneSpectrum R)) :
    HeightOneSpectrum.primesAbove R R S = S := by
  ext v
  simp [HeightOneSpectrum.mem_primesAbove_iff, under_ringOfIntegers_self]

variable {K} in
/-- Membership of an idele of `K` in `sIdeles K S` over the base field `K` itself. -/
private lemma mem_sIdeles_self_iff {S : Set (HeightOneSpectrum (𝓞 K))}
    {x : IdeleGroup (𝓞 K) K} :
    x ∈ TauCeti.GlobalNumberFields.sIdeles K S ↔
      ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
        Valued.v (v.ideleFiniteCoord x : v.adicCompletion K) = 1 := by
  rw [TauCeti.GlobalNumberFields.mem_sIdeles_iff]
  refine forall_congr' fun v ↦ imp_congr_left ?_
  refine not_congr <| Iff.of_eq <| congrArg (· ∈ S) ?_
  ext1
  ext a
  change _ ∈ v.asIdeal ↔ a ∈ v.asIdeal
  have ha : algebraMap (𝓞 K) (𝓞 K) a = a := by ext; rfl
  exact Iff.of_eq (congrArg (· ∈ v.asIdeal) ha)

/-- The `S`-ideles `sIdeles K S` form an open subgroup of the idele group. -/
theorem isOpen_sIdeles (S : Finset (HeightOneSpectrum (𝓞 K))) :
    IsOpen (TauCeti.GlobalNumberFields.sIdeles K
      (S : Set (HeightOneSpectrum (𝓞 K))) : Set (IdeleGroup (𝓞 K) K)) := by
  have hpre :
      (TauCeti.GlobalNumberFields.sIdeles K
        (S : Set (HeightOneSpectrum (𝓞 K))) : Set (IdeleGroup (𝓞 K) K)) =
      IdeleGroup.toFiniteIdele (𝓞 K) K ⁻¹'
        (TauCeti.finiteSIdeles K S : Set (FiniteAdeleRing (𝓞 K) K)ˣ) := by
    ext x
    exact (TauCeti.toFiniteIdele_mem_finiteSIdeles_iff (K := K) (L := K) (S := S)).symm
  rw [hpre, TauCeti.finiteSIdeles_eq_sIntegralUnits]
  exact (TauCeti.isOpen_sIntegralUnits (𝓞 K) K _).preimage (continuous_toFiniteIdele K)

/-- The `S`-ideles `sIdeles K S` form a closed subgroup of the idele group. -/
theorem isClosed_sIdeles (S : Finset (HeightOneSpectrum (𝓞 K))) :
    IsClosed (TauCeti.GlobalNumberFields.sIdeles K
      (S : Set (HeightOneSpectrum (𝓞 K))) : Set (IdeleGroup (𝓞 K) K)) :=
  Subgroup.isClosed_of_isOpen _ (isOpen_sIdeles K S)

/-- The subgroup of principal `S`-ideles inside `sIdeles K S`; by
`TauCeti.GlobalNumberFields.unitEmbedding_mem_sIdeles_iff` and
`TauCeti.GlobalNumberFields.mem_principalSubgroup_iff_exists_mem_unit_of_mem_sIdeles`, its
elements are precisely the principal ideles of `S`-units of `K`. -/
def sPrincipalSubgroup (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Subgroup (TauCeti.GlobalNumberFields.sIdeles K (S : Set (HeightOneSpectrum (𝓞 K)))) :=
  (IdeleGroup.principalSubgroup (𝓞 K) K).subgroupOf
    (TauCeti.GlobalNumberFields.sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))))

/-- The subgroup of principal `S`-ideles is closed in `sIdeles K S`. -/
theorem isClosed_sPrincipalSubgroup (S : Finset (HeightOneSpectrum (𝓞 K))) :
    IsClosed (sPrincipalSubgroup K S :
      Set (TauCeti.GlobalNumberFields.sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))))) :=
  (IdeleGroup.isClosed_principalSubgroup K).preimage continuous_subtype_val

/-! ### 2. The `S`-idele class group `C_{K,S}` and open embedding `C_{K,S} → C_K` -/

/-- The `S`-idele class group `C_{K,S} = I_{K,S} / U_{K,S}`. -/
abbrev sIdeleClassGroup (S : Finset (HeightOneSpectrum (𝓞 K))) :=
  TauCeti.GlobalNumberFields.sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))) ⧸
    sPrincipalSubgroup K S

/-- `sIdeles K S` is locally compact as a closed subgroup of the idele group. -/
scoped instance instLocallyCompactSpaceSIdeles (S : Finset (HeightOneSpectrum (𝓞 K))) :
    LocallyCompactSpace
      (TauCeti.GlobalNumberFields.sIdeles K (S : Set (HeightOneSpectrum (𝓞 K)))) :=
  (isClosed_sIdeles K S).isClosedEmbedding_subtypeVal.locallyCompactSpace

/-- `sIdeleClassGroup K S` is regular and Hausdorff, since `sPrincipalSubgroup K S` is closed. -/
scoped instance instT3SpaceSIdeleClassGroup (S : Finset (HeightOneSpectrum (𝓞 K))) :
    T3Space (sIdeleClassGroup K S) :=
  @QuotientGroup.instT3Space _ _ _ _ (sPrincipalSubgroup K S) inferInstance
    (isClosed_sPrincipalSubgroup K S)

/-- `sIdeleClassGroup K S` is locally compact as a quotient by a closed subgroup. -/
scoped instance instLocallyCompactSpaceSIdeleClassGroup
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    LocallyCompactSpace (sIdeleClassGroup K S) :=
  QuotientGroup.instLocallyCompactSpace (sPrincipalSubgroup K S)

/-- The natural continuous homomorphism `C_{K,S} →ₜ* C_K` induced by `I_{K,S} ↪ I_K → C_K`. -/
def sIdeleClassToIdeleClass (S : Finset (HeightOneSpectrum (𝓞 K))) :
    sIdeleClassGroup K S →ₜ* IdeleClassGroup (𝓞 K) K :=
  ContinuousMonoidHom.quotientLift
    ((Subgroup.quotientMkContinuousMonoidHom (IdeleGroup.principalSubgroup (𝓞 K) K)).comp
      (TauCeti.ContinuousMonoidHom.subgroupSubtype
        (TauCeti.GlobalNumberFields.sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))))))
    (sPrincipalSubgroup K S)
    (fun x hx ↦ by
      rw [MonoidHom.mem_ker]
      have hx' : (x : IdeleGroup (𝓞 K) K) ∈ IdeleGroup.principalSubgroup (𝓞 K) K := hx
      change (Subgroup.quotientMkContinuousMonoidHom (IdeleGroup.principalSubgroup (𝓞 K) K))
        (TauCeti.ContinuousMonoidHom.subgroupSubtype
          (TauCeti.GlobalNumberFields.sIdeles K (S : Set (HeightOneSpectrum (𝓞 K)))) x) = 1
      rw [TauCeti.ContinuousMonoidHom.subgroupSubtype_apply,
        Subgroup.quotientMkContinuousMonoidHom_apply]
      exact (QuotientGroup.eq_one_iff (x : IdeleGroup (𝓞 K) K)).mpr hx')

/-- `sIdeleClassToIdeleClass` maps the `S`-idele class of `x` to the idele class of `x`. -/
@[simp]
theorem sIdeleClassToIdeleClass_mk (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : TauCeti.GlobalNumberFields.sIdeles K (S : Set (HeightOneSpectrum (𝓞 K)))) :
    sIdeleClassToIdeleClass K S (x : sIdeleClassGroup K S) =
      ((x : IdeleGroup (𝓞 K) K) : IdeleClassGroup (𝓞 K) K) := by
  rw [sIdeleClassToIdeleClass, ContinuousMonoidHom.quotientLift_mk]
  change (Subgroup.quotientMkContinuousMonoidHom (IdeleGroup.principalSubgroup (𝓞 K) K))
    (TauCeti.ContinuousMonoidHom.subgroupSubtype
      (TauCeti.GlobalNumberFields.sIdeles K (S : Set (HeightOneSpectrum (𝓞 K)))) x) = _
  rw [TauCeti.ContinuousMonoidHom.subgroupSubtype_apply,
    Subgroup.quotientMkContinuousMonoidHom_apply]

/-- The natural homomorphism `C_{K,S} → C_K` is injective; equivalently, an `S`-idele whose
principal-idele class is trivial belongs to `sPrincipalSubgroup K S` (hence comes from an
`S`-unit by `mem_principalSubgroup_iff_exists_mem_unit_of_mem_sIdeles` and
`unitEmbedding_mem_sIdeles_iff`). -/
theorem sIdeleClassToIdeleClass_injective (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Function.Injective (sIdeleClassToIdeleClass K S) := by
  change Function.Injective (sIdeleClassToIdeleClass K S).toMonoidHom
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro c hc
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
  rw [MonoidHom.mem_ker] at hc
  change sIdeleClassToIdeleClass K S (x : sIdeleClassGroup K S) = 1 at hc
  rw [sIdeleClassToIdeleClass_mk, QuotientGroup.eq_one_iff] at hc
  obtain ⟨a, ha, hax⟩ :=
    (TauCeti.GlobalNumberFields.mem_principalSubgroup_iff_exists_mem_unit_of_mem_sIdeles
      (K := K) (L := K) x.2).mp hc
  have hx_mem : (x : IdeleGroup (𝓞 K) K) ∈ IdeleGroup.principalSubgroup (𝓞 K) K :=
    ⟨a, hax⟩
  have _ : IdeleGroup.unitEmbedding (𝓞 K) K a ∈
      TauCeti.GlobalNumberFields.sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))) :=
    (TauCeti.GlobalNumberFields.unitEmbedding_mem_sIdeles_iff
      (K := K) (L := K) (S : Set (HeightOneSpectrum (𝓞 K))) a).mpr ha
  exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff x).mpr hx_mem)

/-- The natural homomorphism `C_{K,S} → C_K` is an open embedding. -/
theorem isOpenEmbedding_sIdeleClassToIdeleClass (S : Finset (HeightOneSpectrum (𝓞 K))) :
    IsOpenEmbedding (sIdeleClassToIdeleClass K S) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (sIdeleClassToIdeleClass K S).continuous (sIdeleClassToIdeleClass_injective K S) ?_
  intro U hU
  let IS := TauCeti.GlobalNumberFields.sIdeles K (S : Set (HeightOneSpectrum (𝓞 K)))
  have hpre : IsOpen ((QuotientGroup.mk : IS → sIdeleClassGroup K S) ⁻¹' U) :=
    hU.preimage QuotientGroup.continuous_mk
  have himg_open : IsOpen ((Subtype.val : IS → IdeleGroup (𝓞 K) K) ''
      ((QuotientGroup.mk : IS → sIdeleClassGroup K S) ⁻¹' U)) :=
    (isOpen_sIdeles K S).isOpenMap_subtype_val _ hpre
  have hEq : sIdeleClassToIdeleClass K S '' U =
      (QuotientGroup.mk : IdeleGroup (𝓞 K) K → IdeleClassGroup (𝓞 K) K) ''
        ((Subtype.val : IS → IdeleGroup (𝓞 K) K) ''
          ((QuotientGroup.mk : IS → sIdeleClassGroup K S) ⁻¹' U)) := by
    ext c
    constructor
    · rintro ⟨q, hqU, rfl⟩
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨x.1, ⟨x, hqU, rfl⟩, (sIdeleClassToIdeleClass_mk K S x).symm⟩
    · rintro ⟨_, ⟨x, hxU, rfl⟩, rfl⟩
      exact ⟨(x : sIdeleClassGroup K S), hxU, sIdeleClassToIdeleClass_mk K S x⟩
  rw [hEq]
  exact QuotientGroup.isOpenMap_coe _ himg_open

/-- The idele norm on `C_{K,S}`, obtained by composing `ideleClassNorm` with `C_{K,S} → C_K`. -/
def sIdeleClassNorm (S : Finset (HeightOneSpectrum (𝓞 K))) :
    sIdeleClassGroup K S →* ℝ≥0ˣ :=
  ideleClassNorm.comp (sIdeleClassToIdeleClass K S).toMonoidHom

/-- `sIdeleClassNorm` evaluates `ideleClassNorm` after mapping into `IdeleClassGroup (𝓞 K) K`. -/
@[simp]
theorem sIdeleClassNorm_apply (S : Finset (HeightOneSpectrum (𝓞 K))) (c : sIdeleClassGroup K S) :
    sIdeleClassNorm K S c = ideleClassNorm (sIdeleClassToIdeleClass K S c) := by
  rw [sIdeleClassNorm]
  rfl

/-- On the `S`-idele class of `x`, `sIdeleClassNorm` equals the idele norm `ideleNorm x`. -/
theorem sIdeleClassNorm_mk (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : TauCeti.GlobalNumberFields.sIdeles K (S : Set (HeightOneSpectrum (𝓞 K)))) :
    sIdeleClassNorm K S (x : sIdeleClassGroup K S) = ideleNorm (x : IdeleGroup (𝓞 K) K) := by
  simp [sIdeleClassNorm_apply]

/-- The idele norm on `sIdeleClassGroup K S` is continuous. -/
@[continuity, fun_prop]
theorem continuous_sIdeleClassNorm (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Continuous (sIdeleClassNorm K S) :=
  continuous_ideleClassNorm.comp (sIdeleClassToIdeleClass K S).continuous

/-- The norm-one `S`-idele class group `C_{K,S}¹`. -/
def sIdeleClassNormOne (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Subgroup (sIdeleClassGroup K S) :=
  (sIdeleClassNorm K S).ker

variable {K} in
/-- An `S`-idele class lies in `sIdeleClassNormOne K S` iff its idele norm is `1`. -/
@[simp]
theorem mem_sIdeleClassNormOne_iff
    {S : Finset (HeightOneSpectrum (𝓞 K))} {c : sIdeleClassGroup K S} :
    c ∈ sIdeleClassNormOne K S ↔ sIdeleClassNorm K S c = 1 :=
  MonoidHom.mem_ker

/-- `sIdeleClassNormOne K S` is closed in `sIdeleClassGroup K S`. -/
theorem isClosed_sIdeleClassNormOne (S : Finset (HeightOneSpectrum (𝓞 K))) :
    IsClosed (sIdeleClassNormOne K S : Set (sIdeleClassGroup K S)) :=
  isClosed_singleton.preimage (continuous_sIdeleClassNorm K S)

/-- The continuous inclusion `C_{K,S}¹ →ₜ* C_K¹` induced by `sIdeleClassToIdeleClass`. -/
def sIdeleClassNormOneToNormOne (S : Finset (HeightOneSpectrum (𝓞 K))) :
    sIdeleClassNormOne K S →ₜ* IdeleClassGroup.normOne K where
  toMonoidHom :=
    ((sIdeleClassToIdeleClass K S).toMonoidHom.comp
        (sIdeleClassNormOne K S).subtype).codRestrict
      (IdeleClassGroup.normOne K)
      (fun x ↦ IdeleClassGroup.mem_normOne_iff.mpr (mem_sIdeleClassNormOne_iff.mp x.2))
  continuous_toFun :=
    ((sIdeleClassToIdeleClass K S).continuous.comp continuous_subtype_val).subtype_mk _

/-- Coercing `sIdeleClassNormOneToNormOne K S x` to `C_K` agrees with `sIdeleClassToIdeleClass`
applied to `x.1`. -/
@[simp]
theorem coe_sIdeleClassNormOneToNormOne (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : sIdeleClassNormOne K S) :
    ((sIdeleClassNormOneToNormOne K S x : IdeleClassGroup.normOne K) :
      IdeleClassGroup (𝓞 K) K) = sIdeleClassToIdeleClass K S x.1 := by
  rw [sIdeleClassNormOneToNormOne]
  rfl

/-- The natural homomorphism `C_{K,S}¹ → C_K¹` is injective. -/
theorem sIdeleClassNormOneToNormOne_injective (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Function.Injective (sIdeleClassNormOneToNormOne K S) := by
  intro x y hxy
  apply Subtype.ext
  apply sIdeleClassToIdeleClass_injective K S
  have hval := congrArg (Subtype.val : IdeleClassGroup.normOne K → IdeleClassGroup (𝓞 K) K) hxy
  rwa [coe_sIdeleClassNormOneToNormOne, coe_sIdeleClassNormOneToNormOne] at hval

/-- The natural homomorphism `C_{K,S}¹ → C_K¹` is a topological embedding. -/
theorem isEmbedding_sIdeleClassNormOneToNormOne (S : Finset (HeightOneSpectrum (𝓞 K))) :
    IsEmbedding (sIdeleClassNormOneToNormOne K S) :=
  IsEmbedding.of_comp (sIdeleClassNormOneToNormOne K S).continuous continuous_subtype_val <|
    (isOpenEmbedding_sIdeleClassToIdeleClass K S).isEmbedding.comp IsEmbedding.subtypeVal

/-- The natural homomorphism `C_{K,S}¹ → C_K¹` is a closed embedding. -/
theorem isClosedEmbedding_sIdeleClassNormOneToNormOne (S : Finset (HeightOneSpectrum (𝓞 K))) :
    IsClosedEmbedding (sIdeleClassNormOneToNormOne K S) := by
  refine ⟨isEmbedding_sIdeleClassNormOneToNormOne K S, ?_⟩
  let f := sIdeleClassNormOneToNormOne K S
  have hr : Set.range f =
      (Subtype.val : IdeleClassGroup.normOne K → IdeleClassGroup (𝓞 K) K) ⁻¹'
        ((sIdeleClassToIdeleClass K S).toMonoidHom.range : Set (IdeleClassGroup (𝓞 K) K)) := by
    ext ⟨y, hy⟩
    constructor
    · rintro ⟨x, hxy⟩; exact ⟨x.1, congrArg Subtype.val hxy⟩
    · rintro ⟨x, hxy⟩
      have hxy' : sIdeleClassToIdeleClass K S x = y := hxy
      have hx1 : x ∈ sIdeleClassNormOne K S := by
        rw [mem_sIdeleClassNormOne_iff, sIdeleClassNorm_apply, hxy']
        exact IdeleClassGroup.mem_normOne_iff.mp hy
      exact ⟨⟨x, hx1⟩, Subtype.ext hxy'⟩
  rw [hr]
  have hopen_range : IsOpen ((sIdeleClassToIdeleClass K S).toMonoidHom.range :
      Set (IdeleClassGroup (𝓞 K) K)) :=
    (isOpenEmbedding_sIdeleClassToIdeleClass K S).isOpen_range
  exact (Subgroup.isClosed_of_isOpen _ hopen_range).preimage continuous_subtype_val

/-- `sIdeleClassNormOne K S` is compact, since it embeds as a closed subset of the compact
group `IdeleClassGroup.normOne K`. -/
scoped instance instCompactSpaceSIdeleClassNormOne (S : Finset (HeightOneSpectrum (𝓞 K))) :
    CompactSpace (sIdeleClassNormOne K S) :=
  (isClosedEmbedding_sIdeleClassNormOneToNormOne K S).compactSpace

variable {K} in
/-- When the classes of the primes in `S` generate `ClassGroup (𝓞 K)`, the map `C_{K,S} → C_K`
is surjective. -/
theorem sIdeleClassToIdeleClass_surjective
    {S : Finset (HeightOneSpectrum (𝓞 K))}
    (hS : Subgroup.closure (HeightOneSpectrum.classGroupMk ''
      (S : Set (HeightOneSpectrum (𝓞 K)))) = ⊤) :
    Function.Surjective (sIdeleClassToIdeleClass K S) := by
  intro c
  have hS' : Subgroup.closure (HeightOneSpectrum.classGroupMk ''
      HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 K) (S : Set (HeightOneSpectrum (𝓞 K)))) = ⊤ := by
    rwa [primesAbove_ringOfIntegers_self]
  obtain ⟨x, hx, hxc⟩ :=
    TauCeti.GlobalNumberFields.exists_mem_sIdeles_mk_eq (K := K) (L := K) hS' c
  exact ⟨((⟨x, hx⟩ : TauCeti.GlobalNumberFields.sIdeles K (S : Set (HeightOneSpectrum (𝓞 K)))) :
    sIdeleClassGroup K S), by rw [sIdeleClassToIdeleClass_mk, hxc]⟩

/-- **The `Pic(𝓞_{K,S}) = 1` isomorphism**: when the classes of the primes in `S` generate the
ideal class group of `K`, `C_{K,S} ≃ₜ* C_K`. -/
def sIdeleClassEquivIdeleClass (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : Subgroup.closure (HeightOneSpectrum.classGroupMk ''
      (S : Set (HeightOneSpectrum (𝓞 K)))) = ⊤) :
    sIdeleClassGroup K S ≃ₜ* IdeleClassGroup (𝓞 K) K :=
  ContinuousMulEquiv.mk'
    ((isOpenEmbedding_sIdeleClassToIdeleClass K S).toHomeomorphOfSurjective
      (sIdeleClassToIdeleClass_surjective hS))
    (fun x y ↦ map_mul (sIdeleClassToIdeleClass K S) x y)

/-- `sIdeleClassEquivIdeleClass` agrees in the forward direction with
`sIdeleClassToIdeleClass`. -/
@[simp]
theorem sIdeleClassEquivIdeleClass_apply (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : Subgroup.closure (HeightOneSpectrum.classGroupMk ''
      (S : Set (HeightOneSpectrum (𝓞 K)))) = ⊤)
    (c : sIdeleClassGroup K S) :
    sIdeleClassEquivIdeleClass K S hS c = sIdeleClassToIdeleClass K S c := by
  rw [sIdeleClassEquivIdeleClass]
  rfl

/-- Applying `(sIdeleClassEquivIdeleClass K S hS).symm` to `sIdeleClassToIdeleClass K S c`
recovers `c`. -/
@[simp]
theorem sIdeleClassEquivIdeleClass_symm_apply (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : Subgroup.closure (HeightOneSpectrum.classGroupMk ''
      (S : Set (HeightOneSpectrum (𝓞 K)))) = ⊤)
    (c : sIdeleClassGroup K S) :
    (sIdeleClassEquivIdeleClass K S hS).symm (sIdeleClassToIdeleClass K S c) = c := by
  rw [← sIdeleClassEquivIdeleClass_apply K S hS]
  exact (sIdeleClassEquivIdeleClass K S hS).symm_apply_apply c

/-- When `S` generates the ideal class group of `K`, `C_{K,S}¹ ≃ₜ* C_K¹`. -/
def sIdeleClassNormOneEquivNormOne (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : Subgroup.closure (HeightOneSpectrum.classGroupMk ''
      (S : Set (HeightOneSpectrum (𝓞 K)))) = ⊤) :
    sIdeleClassNormOne K S ≃ₜ* IdeleClassGroup.normOne K :=
  have hmap : (sIdeleClassNormOne K S).map
      (sIdeleClassEquivIdeleClass K S hS).toMulEquiv.toMonoidHom =
      IdeleClassGroup.normOne K := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact IdeleClassGroup.mem_normOne_iff.mpr (mem_sIdeleClassNormOne_iff.mp hx)
    · intro hy
      refine ⟨(sIdeleClassEquivIdeleClass K S hS).symm y, ?_,
        (sIdeleClassEquivIdeleClass K S hS).apply_symm_apply y⟩
      rw [SetLike.mem_coe, mem_sIdeleClassNormOne_iff, sIdeleClassNorm_apply,
        ← sIdeleClassEquivIdeleClass_apply K S hS,
        (sIdeleClassEquivIdeleClass K S hS).apply_symm_apply]
      exact IdeleClassGroup.mem_normOne_iff.mp hy
  ((sIdeleClassEquivIdeleClass K S hS).subgroupMap (sIdeleClassNormOne K S)).trans
    { toMulEquiv := MulEquiv.subgroupCongr hmap
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }

/-- `sIdeleClassNormOneEquivNormOne` agrees in the forward direction with
`sIdeleClassNormOneToNormOne`. -/
@[simp]
theorem sIdeleClassNormOneEquivNormOne_apply (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : Subgroup.closure (HeightOneSpectrum.classGroupMk ''
      (S : Set (HeightOneSpectrum (𝓞 K)))) = ⊤)
    (c : sIdeleClassNormOne K S) :
    sIdeleClassNormOneEquivNormOne K S hS c = sIdeleClassNormOneToNormOne K S c := by
  apply Subtype.ext
  rw [sIdeleClassNormOneEquivNormOne, ContinuousMulEquiv.trans_apply,
    coe_sIdeleClassNormOneToNormOne]
  change ((sIdeleClassEquivIdeleClass K S hS).subgroupMap (sIdeleClassNormOne K S) c :
    IdeleClassGroup (𝓞 K) K) = _
  rw [ContinuousMulEquiv.coe_subgroupMap_apply, sIdeleClassEquivIdeleClass_apply]

/-- Coercing `(sIdeleClassNormOneEquivNormOne K S hS).symm y` to `sIdeleClassGroup K S` agrees
with `(sIdeleClassEquivIdeleClass K S hS).symm y.1`. -/
@[simp]
theorem sIdeleClassNormOneEquivNormOne_symm_apply (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : Subgroup.closure (HeightOneSpectrum.classGroupMk ''
      (S : Set (HeightOneSpectrum (𝓞 K)))) = ⊤)
    (y : IdeleClassGroup.normOne K) :
    (((sIdeleClassNormOneEquivNormOne K S hS).symm y : sIdeleClassNormOne K S) :
      sIdeleClassGroup K S) = (sIdeleClassEquivIdeleClass K S hS).symm y.1 := by
  apply (sIdeleClassEquivIdeleClass K S hS).injective
  rw [(sIdeleClassEquivIdeleClass K S hS).apply_symm_apply,
    sIdeleClassEquivIdeleClass_apply, ← coe_sIdeleClassNormOneToNormOne,
    ← sIdeleClassNormOneEquivNormOne_apply K S hS,
    (sIdeleClassNormOneEquivNormOne K S hS).apply_symm_apply]

/-- Coercing `sIdeleClassNormOneEquivNormOne K S hS c` to `IdeleClassGroup (𝓞 K) K` equals
`sIdeleClassToIdeleClass K S c.1`. -/
theorem coe_sIdeleClassNormOneEquivNormOne_apply (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : Subgroup.closure (HeightOneSpectrum.classGroupMk ''
      (S : Set (HeightOneSpectrum (𝓞 K)))) = ⊤)
    (c : sIdeleClassNormOne K S) :
    ((sIdeleClassNormOneEquivNormOne K S hS c : IdeleClassGroup.normOne K) :
      IdeleClassGroup (𝓞 K) K) = sIdeleClassToIdeleClass K S c.1 := by
  rw [sIdeleClassNormOneEquivNormOne_apply, coe_sIdeleClassNormOneToNormOne]

/-- There exists a finite set `S` of finite places of `K` whose classes generate the ideal class
group of `K`. -/
theorem exists_finset_classGroup_closure_eq_top :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)),
      Subgroup.closure (HeightOneSpectrum.classGroupMk ''
        (S : Set (HeightOneSpectrum (𝓞 K)))) = ⊤ := by
  obtain ⟨T, hT, hgen⟩ :=
    ClassGroup.exists_finite_closure_classGroupMk_image_eq_top (R := 𝓞 K)
  exact ⟨hT.toFinset, by simpa only [Set.Finite.coe_toFinset] using hgen⟩

/-! ### 3. Compact subgroup `Γ_S` and `S`-local quotients `J_{K,S}` and `J_{K,S}¹` -/

/-- The compact subgroup `Γ_S = {1} × ∏_{v ∉ S} 𝒪_{K_v}ˣ` of `IdeleGroup (𝓞 K) K`:
ideles that are `1` at every infinite place and at every place in `S`, and local units at every
finite place outside `S`. -/
def awayIntegralUnitsIdele (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Subgroup (IdeleGroup (𝓞 K) K) where
  carrier := {x |
    (∀ w : InfinitePlace K, w.ideleInfiniteCoord x = 1) ∧
    (∀ v ∈ S, v.ideleFiniteCoord x = 1) ∧
    (∀ v ∉ S, Valued.v (v.ideleFiniteCoord x : v.adicCompletion K) = 1)}
  one_mem' := ⟨fun _ ↦ map_one _, fun _ _ ↦ map_one _, fun _ _ ↦ by simp⟩
  mul_mem' {x y} hx hy := ⟨
    fun w ↦ by rw [map_mul, hx.1 w, hy.1 w, one_mul],
    fun v hv ↦ by rw [map_mul, hx.2.1 v hv, hy.2.1 v hv, one_mul],
    fun v hv ↦ by rw [map_mul, Units.val_mul, map_mul, hx.2.2 v hv, hy.2.2 v hv, one_mul]⟩
  inv_mem' {x} hx := ⟨
    fun w ↦ by rw [map_inv, hx.1 w, inv_one],
    fun v hv ↦ by rw [map_inv, hx.2.1 v hv, inv_one],
    fun v hv ↦ by rw [map_inv, Units.val_inv_eq_inv_val, map_inv₀, hx.2.2 v hv, inv_one]⟩

variable {K} in
/-- An idele lies in `awayIntegralUnitsIdele K S` iff it is `1` at infinite places and at `S`,
and has valuation `1` at every finite place outside `S`. -/
@[simp]
theorem mem_awayIntegralUnitsIdele_iff
    {S : Finset (HeightOneSpectrum (𝓞 K))} {x : IdeleGroup (𝓞 K) K} :
    x ∈ awayIntegralUnitsIdele K S ↔
      (∀ w : InfinitePlace K, w.ideleInfiniteCoord x = 1) ∧
      (∀ v ∈ S, v.ideleFiniteCoord x = 1) ∧
      (∀ v ∉ S, Valued.v (v.ideleFiniteCoord x : v.adicCompletion K) = 1) :=
  Iff.rfl

/-- `Γ_S` is contained in the `S`-ideles `I_{K,S}`. -/
theorem awayIntegralUnitsIdele_le_sIdeles (S : Finset (HeightOneSpectrum (𝓞 K))) :
    awayIntegralUnitsIdele K S ≤
      TauCeti.GlobalNumberFields.sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))) := by
  intro x hx
  exact mem_sIdeles_self_iff.mpr hx.2.2

/-- Every element of `Γ_S` has idele norm `1`. -/
theorem awayIntegralUnitsIdele_le_ker_ideleNorm (S : Finset (HeightOneSpectrum (𝓞 K))) :
    awayIntegralUnitsIdele K S ≤ (ideleNorm (K := K)).ker := by
  intro x hx
  rw [MonoidHom.mem_ker]
  ext
  rw [coe_ideleNorm]
  have hinf : ∀ w : InfinitePlace K,
      completionNormalizedAbsValue w (w.ideleInfiniteCoord x) = 1 := fun w ↦ by
    rw [hx.1 w, Units.val_one, map_one]
  have hfin : ∀ v : HeightOneSpectrum (𝓞 K),
      ‖(v.ideleFiniteCoord x : v.adicCompletion K)‖ = 1 := fun v ↦ by
    by_cases hv : v ∈ S
    · rw [hx.2.1 v hv, Units.val_one, norm_one]
    · rw [FinitePlace.norm_def, hx.2.2 v hv, map_one, NNReal.coe_one]
  rw [Finset.prod_eq_one (fun w _ ↦ hinf w), finprod_congr hfin, finprod_one, mul_one,
    Units.val_one, NNReal.coe_one]

/-- `Γ_S` is a compact subgroup of `IdeleGroup (𝓞 K) K`. -/
theorem isCompact_awayIntegralUnitsIdele (S : Finset (HeightOneSpectrum (𝓞 K))) :
    IsCompact (awayIntegralUnitsIdele K S : Set (IdeleGroup (𝓞 K) K)) := by
  have hClosed : IsClosed (awayIntegralUnitsIdele K S : Set (IdeleGroup (𝓞 K) K)) := by
    have hEq : (awayIntegralUnitsIdele K S : Set (IdeleGroup (𝓞 K) K)) =
        (⋂ w : InfinitePlace K, (w.ideleInfiniteCoord (R := 𝓞 K)) ⁻¹' {1}) ∩
        ((⋂ v ∈ S, (v.ideleFiniteCoord (K := K)) ⁻¹' {1}) ∩
          (TauCeti.GlobalNumberFields.sIdeles K
            (S : Set (HeightOneSpectrum (𝓞 K))) : Set (IdeleGroup (𝓞 K) K))) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
        SetLike.mem_coe, mem_awayIntegralUnitsIdele_iff, mem_sIdeles_self_iff]
    rw [hEq]
    refine (isClosed_iInter fun w ↦
      isClosed_singleton.preimage (continuous_ideleInfiniteCoord K w)).inter ?_
    refine (isClosed_biInter fun v _ ↦
      isClosed_singleton.preimage (continuous_ideleFiniteCoord K v)).inter
      (isClosed_sIdeles K S)
  have hSub : (awayIntegralUnitsIdele K S : Set (IdeleGroup (𝓞 K) K)) ⊆
      IdeleGroup.ofFiniteIdele (𝓞 K) K ''
        (FiniteAdeleRing.integralUnits (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K)ˣ) := by
    intro x hx
    refine ⟨IdeleGroup.toFiniteIdele (𝓞 K) K x, ?_, ?_⟩
    · refine FiniteAdeleRing.mem_integralUnits_iff.mpr fun v ↦ ?_
      rw [IdeleGroup.coe_toFiniteIdele, ← HeightOneSpectrum.coe_ideleFiniteCoord]
      by_cases hv : v ∈ S
      · rw [hx.2.1 v hv, Units.val_one, map_one]
      · exact hx.2.2 v hv
    · refine IdeleGroup.ext (fun w ↦ ?_) (fun v ↦ ?_)
      · rw [InfinitePlace.ideleInfiniteCoord_ofFiniteIdele, hx.1 w]
      · apply Units.ext
        rw [HeightOneSpectrum.coe_ideleFiniteCoord, IdeleGroup.coe_ofFiniteIdele,
          IdeleGroup.coe_toFiniteIdele, HeightOneSpectrum.coe_ideleFiniteCoord]
  have hComp : IsCompact (IdeleGroup.ofFiniteIdele (𝓞 K) K ''
      (FiniteAdeleRing.integralUnits (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K)ˣ)) :=
    (TauCeti.isCompact_integralUnits (𝓞 K) K).image (continuous_ofFiniteIdele K)
  exact hComp.of_isClosed_subset hClosed hSub

/-- `Γ_S` viewed as a subgroup of `sIdeles K S`. -/
def awayIntegralUnitsInSIdeles (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Subgroup (TauCeti.GlobalNumberFields.sIdeles K (S : Set (HeightOneSpectrum (𝓞 K)))) :=
  (awayIntegralUnitsIdele K S).subgroupOf
    (TauCeti.GlobalNumberFields.sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))))

variable {K} in
/-- Membership of an `S`-idele in `awayIntegralUnitsInSIdeles K S` is membership in `Γ_S`. -/
@[simp]
theorem mem_awayIntegralUnitsInSIdeles_iff
    {S : Finset (HeightOneSpectrum (𝓞 K))}
    {x : TauCeti.GlobalNumberFields.sIdeles K (S : Set (HeightOneSpectrum (𝓞 K)))} :
    x ∈ awayIntegralUnitsInSIdeles K S ↔ (x : IdeleGroup (𝓞 K) K) ∈ awayIntegralUnitsIdele K S :=
  Iff.rfl

/-- `awayIntegralUnitsInSIdeles K S` is compact in `sIdeles K S`. -/
theorem isCompact_awayIntegralUnitsInSIdeles (S : Finset (HeightOneSpectrum (𝓞 K))) :
    IsCompact (awayIntegralUnitsInSIdeles K S :
      Set (TauCeti.GlobalNumberFields.sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))))) :=
  (isClosed_sIdeles K S).isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_awayIntegralUnitsIdele K S)

/-- The image `Γ̄_S` of `Γ_S` in the `S`-idele class group `C_{K,S}`. -/
def awayUnitsImageInSClass (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Subgroup (sIdeleClassGroup K S) :=
  (awayIntegralUnitsInSIdeles K S).map (QuotientGroup.mk' (sPrincipalSubgroup K S))

variable {K} in
/-- Membership in `awayUnitsImageInSClass K S` is existence of a representative in `Γ_S`. -/
@[simp]
theorem mem_awayUnitsImageInSClass_iff
    {S : Finset (HeightOneSpectrum (𝓞 K))} {c : sIdeleClassGroup K S} :
    c ∈ awayUnitsImageInSClass K S ↔
      ∃ x : TauCeti.GlobalNumberFields.sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))),
        (x : IdeleGroup (𝓞 K) K) ∈ awayIntegralUnitsIdele K S ∧
          (x : sIdeleClassGroup K S) = c :=
  Subgroup.mem_map

/-- `Γ̄_S` is compact in `C_{K,S}`. -/
theorem isCompact_awayUnitsImageInSClass (S : Finset (HeightOneSpectrum (𝓞 K))) :
    IsCompact (awayUnitsImageInSClass K S : Set (sIdeleClassGroup K S)) :=
  Subgroup.isCompact_map (isCompact_awayIntegralUnitsInSIdeles K S) _ QuotientGroup.continuous_mk

/-- `Γ̄_S` is closed in `C_{K,S}`. -/
theorem isClosed_awayUnitsImageInSClass (S : Finset (HeightOneSpectrum (𝓞 K))) :
    IsClosed (awayUnitsImageInSClass K S : Set (sIdeleClassGroup K S)) :=
  (isCompact_awayUnitsImageInSClass K S).isClosed

/-- `Γ̄_S` lies inside `C_{K,S}¹`. -/
theorem awayUnitsImageInSClass_le_sIdeleClassNormOne (S : Finset (HeightOneSpectrum (𝓞 K))) :
    awayUnitsImageInSClass K S ≤ sIdeleClassNormOne K S := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_sIdeleClassNormOne_iff, QuotientGroup.mk'_apply, sIdeleClassNorm_mk]
  exact MonoidHom.mem_ker.mp (awayIntegralUnitsIdele_le_ker_ideleNorm K S hx)

/-- The image `Γ̄_S` viewed as a subgroup of the norm-one `S`-idele class group `C_{K,S}¹`. -/
def awayUnitsImageInSClassNormOne (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Subgroup (sIdeleClassNormOne K S) :=
  (awayUnitsImageInSClass K S).subgroupOf (sIdeleClassNormOne K S)

variable {K} in
/-- Membership in `awayUnitsImageInSClassNormOne K S` is membership of the underlying `S`-idele
class in `awayUnitsImageInSClass K S`. -/
@[simp]
theorem mem_awayUnitsImageInSClassNormOne_iff
    {S : Finset (HeightOneSpectrum (𝓞 K))} {c : sIdeleClassNormOne K S} :
    c ∈ awayUnitsImageInSClassNormOne K S ↔
      (c : sIdeleClassGroup K S) ∈ awayUnitsImageInSClass K S :=
  Iff.rfl

/-- `awayUnitsImageInSClassNormOne K S` is compact in `C_{K,S}¹`. -/
theorem isCompact_awayUnitsImageInSClassNormOne (S : Finset (HeightOneSpectrum (𝓞 K))) :
    IsCompact (awayUnitsImageInSClassNormOne K S : Set (sIdeleClassNormOne K S)) :=
  (isClosed_sIdeleClassNormOne K S).isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_awayUnitsImageInSClass K S)

/-- `awayUnitsImageInSClassNormOne K S` is closed in `C_{K,S}¹`. -/
theorem isClosed_awayUnitsImageInSClassNormOne (S : Finset (HeightOneSpectrum (𝓞 K))) :
    IsClosed (awayUnitsImageInSClassNormOne K S : Set (sIdeleClassNormOne K S)) :=
  (isCompact_awayUnitsImageInSClassNormOne K S).isClosed

/-- The `S`-local idele class group `J_{K,S} = C_{K,S} / Γ̄_S`. -/
abbrev sLocalIdeleClassGroup (S : Finset (HeightOneSpectrum (𝓞 K))) :=
  sIdeleClassGroup K S ⧸ awayUnitsImageInSClass K S

/-- The norm-one `S`-local idele class group `J_{K,S}¹ = C_{K,S}¹ / Γ̄_S`. -/
abbrev sLocalIdeleClassNormOne (S : Finset (HeightOneSpectrum (𝓞 K))) :=
  sIdeleClassNormOne K S ⧸ awayUnitsImageInSClassNormOne K S

/-- `sLocalIdeleClassGroup K S` is regular and Hausdorff, as `awayUnitsImageInSClass K S` is
closed. -/
scoped instance instT3SpaceSLocalIdeleClassGroup (S : Finset (HeightOneSpectrum (𝓞 K))) :
    T3Space (sLocalIdeleClassGroup K S) :=
  @QuotientGroup.instT3Space _ _ _ _ (awayUnitsImageInSClass K S) inferInstance
    (isClosed_awayUnitsImageInSClass K S)

/-- `sLocalIdeleClassGroup K S` is locally compact as a quotient of `sIdeleClassGroup K S`. -/
scoped instance instLocallyCompactSpaceSLocalIdeleClassGroup
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    LocallyCompactSpace (sLocalIdeleClassGroup K S) :=
  QuotientGroup.instLocallyCompactSpace (awayUnitsImageInSClass K S)

/-- `sLocalIdeleClassNormOne K S` is regular and Hausdorff, as `awayUnitsImageInSClassNormOne K S`
is closed. -/
scoped instance instT3SpaceSLocalIdeleClassNormOne (S : Finset (HeightOneSpectrum (𝓞 K))) :
    T3Space (sLocalIdeleClassNormOne K S) :=
  @QuotientGroup.instT3Space _ _ _ _ (awayUnitsImageInSClassNormOne K S) inferInstance
    (isClosed_awayUnitsImageInSClassNormOne K S)

/-- `sLocalIdeleClassNormOne K S` is compact as a continuous quotient of the compact group
`sIdeleClassNormOne K S`. -/
scoped instance instCompactSpaceSLocalIdeleClassNormOne
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    CompactSpace (sLocalIdeleClassNormOne K S) :=
  QuotientGroup.mk_surjective.compactSpace QuotientGroup.continuous_mk

/-- The `S`-local idele group `K_∞ˣ × ∏_{v ∈ S} K_vˣ`. -/
abbrev sLocalIdeleGroup (S : Finset (HeightOneSpectrum (𝓞 K))) :=
  (InfiniteAdeleRing K)ˣ × ∀ v : S, (v.1.adicCompletion K)ˣ

/-- The natural continuous projection `I_{K,S} →ₜ* K_∞ˣ × ∏_{v ∈ S} K_vˣ`. -/
def sIdelesToSLocalIdele (S : Finset (HeightOneSpectrum (𝓞 K))) :
    TauCeti.GlobalNumberFields.sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))) →ₜ*
      sLocalIdeleGroup K S where
  toMonoidHom :=
    MonoidHom.prod
      ((Units.map (MonoidHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K))).comp
        (TauCeti.GlobalNumberFields.sIdeles K (S : Set (HeightOneSpectrum (𝓞 K)))).subtype)
      (MonoidHom.pi fun v : S ↦
        v.1.ideleFiniteCoord.comp
          (TauCeti.GlobalNumberFields.sIdeles K (S : Set (HeightOneSpectrum (𝓞 K)))).subtype)
  continuous_toFun := by
    refine Continuous.prodMk ?_ (continuous_pi fun v ↦ ?_)
    · exact continuous_units_of_val _
        ((continuous_fst.comp Units.continuous_val).comp continuous_subtype_val)
    · exact (continuous_ideleFiniteCoord K v.1).comp continuous_subtype_val

/-- The archimedean component of `sIdelesToSLocalIdele K S x` is the infinite part of `x`. -/
@[simp]
theorem sIdelesToSLocalIdele_fst (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : TauCeti.GlobalNumberFields.sIdeles K (S : Set (HeightOneSpectrum (𝓞 K)))) :
    ((sIdelesToSLocalIdele K S x).1 : InfiniteAdeleRing K) =
      ((x : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K).1 := by
  rw [sIdelesToSLocalIdele]
  rfl

/-- The finite `S`-component of `sIdelesToSLocalIdele K S x` at `v ∈ S` is
`v.ideleFiniteCoord x`. -/
@[simp]
theorem sIdelesToSLocalIdele_snd (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : TauCeti.GlobalNumberFields.sIdeles K (S : Set (HeightOneSpectrum (𝓞 K)))) (v : S) :
    (sIdelesToSLocalIdele K S x).2 v = v.1.ideleFiniteCoord (x : IdeleGroup (𝓞 K) K) := by
  rw [sIdelesToSLocalIdele]
  rfl

/-- Continuous section `K_∞ˣ × ∏_{v ∈ S} K_vˣ →ₜ* I_{K,S}` of `sIdelesToSLocalIdele`,
putting `1` at every finite place outside `S`. -/
def sLocalIdeleToSIdeles (S : Finset (HeightOneSpectrum (𝓞 K))) :
    sLocalIdeleGroup K S →ₜ*
      TauCeti.GlobalNumberFields.sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))) where
  toMonoidHom :=
    MonoidHom.codRestrict
      { toFun p := IdeleGroup.ofInfiniteIdele (𝓞 K) K p.1 *
          ∏ u : S, IdeleGroup.ofAdicCompletion (𝓞 K) K u.1 (p.2 u)
        map_one' := by simp
        map_mul' p q := by
          simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, map_mul,
            Finset.prod_mul_distrib]
          ac_rfl }
      (TauCeti.GlobalNumberFields.sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))))
      (fun p ↦ by
        rw [mem_sIdeles_self_iff]
        intro v hv
        have hcoord : v.ideleFiniteCoord
            (IdeleGroup.ofInfiniteIdele (𝓞 K) K p.1 *
              ∏ u : S, IdeleGroup.ofAdicCompletion (𝓞 K) K u.1 (p.2 u)) = 1 := by
          rw [map_mul, map_prod]
          have hinf : v.ideleFiniteCoord (IdeleGroup.ofInfiniteIdele (𝓞 K) K p.1) = 1 :=
            Units.ext (by simp [HeightOneSpectrum.coe_ideleFiniteCoord])
          rw [hinf, one_mul]
          exact Finset.prod_eq_one fun u _ ↦
            v.ideleFiniteCoord_ofAdicCompletion_of_ne (fun h ↦ hv (h ▸ u.2)) _
        change Valued.v (v.ideleFiniteCoord
          (IdeleGroup.ofInfiniteIdele (𝓞 K) K p.1 *
            ∏ u : S, IdeleGroup.ofAdicCompletion (𝓞 K) K u.1 (p.2 u)) :
          v.adicCompletion K) = 1
        rw [hcoord, Units.val_one, map_one])
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_ofInfiniteIdele K).comp continuous_fst).mul <|
      continuous_finsetProd _ fun u _ ↦
        (IdeleGroup.continuous_ofAdicCompletion (𝓞 K) K u.1).comp
          ((continuous_apply u).comp continuous_snd)

/-- Formula for `sLocalIdeleToSIdeles K S p` as an element of `IdeleGroup (𝓞 K) K`. -/
theorem coe_sLocalIdeleToSIdeles (S : Finset (HeightOneSpectrum (𝓞 K)))
    (p : sLocalIdeleGroup K S) :
    (sLocalIdeleToSIdeles K S p : IdeleGroup (𝓞 K) K) =
      IdeleGroup.ofInfiniteIdele (𝓞 K) K p.1 *
        ∏ u : S, IdeleGroup.ofAdicCompletion (𝓞 K) K u.1 (p.2 u) := by
  rw [sLocalIdeleToSIdeles]
  rfl

/-- `sLocalIdeleToSIdeles` is a right inverse to `sIdelesToSLocalIdele`. -/
theorem sIdelesToSLocalIdele_comp_sLocalIdeleToSIdeles (S : Finset (HeightOneSpectrum (𝓞 K)))
    (p : sLocalIdeleGroup K S) :
    sIdelesToSLocalIdele K S (sLocalIdeleToSIdeles K S p) = p := by
  refine Prod.ext ?_ (funext fun v ↦ ?_)
  · apply Units.ext
    rw [sIdelesToSLocalIdele_fst, coe_sLocalIdeleToSIdeles]
    funext w
    have h1 : w.ideleInfiniteCoord
        (IdeleGroup.ofInfiniteIdele (𝓞 K) K p.1 *
          ∏ u : S, IdeleGroup.ofAdicCompletion (𝓞 K) K u.1 (p.2 u)) =
        w.ideleInfiniteCoord (IdeleGroup.ofInfiniteIdele (𝓞 K) K p.1) := by
      rw [map_mul, map_prod]
      simp only [InfinitePlace.ideleInfiniteCoord_ofAdicCompletion,
        Finset.prod_const_one, mul_one]
    have h2 := congrArg Units.val h1
    rw [InfinitePlace.coe_ideleInfiniteCoord, InfinitePlace.coe_ideleInfiniteCoord,
      IdeleGroup.coe_ofInfiniteIdele] at h2
    exact h2
  · rw [sIdelesToSLocalIdele_snd, coe_sLocalIdeleToSIdeles, map_mul, map_prod]
    have hinf : v.1.ideleFiniteCoord (IdeleGroup.ofInfiniteIdele (𝓞 K) K p.1) = 1 :=
      Units.ext (by simp [HeightOneSpectrum.coe_ideleFiniteCoord])
    rw [hinf, one_mul, Finset.prod_eq_single v]
    · exact v.1.ideleFiniteCoord_ofAdicCompletion_self (p.2 v)
    · intro u _ huv
      exact v.1.ideleFiniteCoord_ofAdicCompletion_of_ne (fun h ↦ huv (Subtype.ext h.symm)) _
    · intro hv; exact (hv (Finset.mem_univ v)).elim

/-- `sIdelesToSLocalIdele K S` is surjective. -/
theorem sIdelesToSLocalIdele_surjective (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Function.Surjective (sIdelesToSLocalIdele K S) :=
  Function.RightInverse.surjective (sIdelesToSLocalIdele_comp_sLocalIdeleToSIdeles K S)

/-- The kernel of `sIdelesToSLocalIdele K S` is `awayIntegralUnitsInSIdeles K S`. -/
theorem ker_sIdelesToSLocalIdele (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (sIdelesToSLocalIdele K S).toMonoidHom.ker = awayIntegralUnitsInSIdeles K S := by
  ext x
  rw [MonoidHom.mem_ker]
  change sIdelesToSLocalIdele K S x = 1 ↔ (x : IdeleGroup (𝓞 K) K) ∈ awayIntegralUnitsIdele K S
  rw [Prod.ext_iff, mem_awayIntegralUnitsIdele_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun w ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ (mem_sIdeles_self_iff.mp x.2) v hv⟩
    · apply Units.ext
      rw [InfinitePlace.coe_ideleInfiniteCoord, Units.val_one]
      have h1' := congrArg (fun u : (InfiniteAdeleRing K)ˣ ↦ (u : InfiniteAdeleRing K) w) h1
      rw [sIdelesToSLocalIdele_fst] at h1'
      exact h1'
    · simpa [sIdelesToSLocalIdele_snd] using congrFun h2 ⟨v, hv⟩
  · rintro ⟨h1, h2, _⟩
    refine ⟨Units.ext ?_, funext fun v ↦ ?_⟩
    · rw [sIdelesToSLocalIdele_fst]
      funext w
      have hw := congrArg Units.val (h1 w)
      rw [InfinitePlace.coe_ideleInfiniteCoord, Units.val_one] at hw
      exact hw
    · rw [sIdelesToSLocalIdele_snd]
      exact h2 v.1 v.2

/-- **Topological group isomorphism `I_{K,S} / Γ_S ≃ₜ* K_∞ˣ × ∏_{v ∈ S} K_vˣ`**. -/
def sIdelesQuotientAwayUnitsEquiv (S : Finset (HeightOneSpectrum (𝓞 K))) :
    TauCeti.GlobalNumberFields.sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))) ⧸
      awayIntegralUnitsInSIdeles K S ≃ₜ* sLocalIdeleGroup K S := by
  let IS := TauCeti.GlobalNumberFields.sIdeles K (S : Set (HeightOneSpectrum (𝓞 K)))
  have hq : IsOpenQuotientMap (sIdelesToSLocalIdele K S) :=
    MonoidHom.isOpenQuotientMap_of_isQuotientMap <|
      Topology.IsQuotientMap.of_inverse (sLocalIdeleToSIdeles K S).continuous
        (sIdelesToSLocalIdele K S).continuous
        (sIdelesToSLocalIdele_comp_sLocalIdeleToSIdeles K S)
  have hmap : (awayIntegralUnitsInSIdeles K S).map
      (ContinuousMulEquiv.refl IS).toMulEquiv.toMonoidHom =
      (sIdelesToSLocalIdele K S).toMonoidHom.ker := by
    rw [ker_sIdelesToSLocalIdele]
    exact Subgroup.map_id _
  exact ((ContinuousMulEquiv.refl IS).quotientCongr
      (awayIntegralUnitsInSIdeles K S)
      (sIdelesToSLocalIdele K S).toMonoidHom.ker hmap).trans <|
    ContinuousMulEquiv.quotientKerEquivOfSurjective (sIdelesToSLocalIdele K S).toMonoidHom
      (hq.isOpenMap.isStrictMap (sIdelesToSLocalIdele K S).continuous)
      (sIdelesToSLocalIdele_surjective K S)

/-- `sIdelesQuotientAwayUnitsEquiv` sends the coset of `x` to `sIdelesToSLocalIdele K S x`. -/
@[simp]
theorem sIdelesQuotientAwayUnitsEquiv_mk (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : TauCeti.GlobalNumberFields.sIdeles K (S : Set (HeightOneSpectrum (𝓞 K)))) :
    sIdelesQuotientAwayUnitsEquiv K S
      (x : TauCeti.GlobalNumberFields.sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))) ⧸
        awayIntegralUnitsInSIdeles K S) =
      sIdelesToSLocalIdele K S x := by
  rw [sIdelesQuotientAwayUnitsEquiv, ContinuousMulEquiv.trans_apply,
    ContinuousMulEquiv.quotientCongr_mk,
    ContinuousMulEquiv.quotientKerEquivOfSurjective_apply_mk, ContinuousMulEquiv.refl_apply]
  rfl

/-- `(sIdelesQuotientAwayUnitsEquiv K S).symm` sends `p` to the coset of
`sLocalIdeleToSIdeles K S p`. -/
@[simp]
theorem sIdelesQuotientAwayUnitsEquiv_symm_apply (S : Finset (HeightOneSpectrum (𝓞 K)))
    (p : sLocalIdeleGroup K S) :
    (sIdelesQuotientAwayUnitsEquiv K S).symm p =
      (sLocalIdeleToSIdeles K S p :
        TauCeti.GlobalNumberFields.sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))) ⧸
          awayIntegralUnitsInSIdeles K S) := by
  apply (sIdelesQuotientAwayUnitsEquiv K S).injective
  rw [(sIdelesQuotientAwayUnitsEquiv K S).apply_symm_apply,
    sIdelesQuotientAwayUnitsEquiv_mk, sIdelesToSLocalIdele_comp_sLocalIdeleToSIdeles]

end NumberField.AdelicTheta.Global
