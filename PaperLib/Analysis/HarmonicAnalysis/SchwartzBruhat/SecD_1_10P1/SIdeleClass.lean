/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteIdeal
public import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisAction
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology
public import TauCeti.RingTheory.DedekindDomain.SInteger.ClassGroup
public import TauCeti.Topology.Algebra.Group.Connected

import Mathlib.Topology.Algebra.Group.Quotient
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.RingTheory.ClassGroup.Basic

/-!
# Global and `S`-local ideles and idele classes

For a number field `K` and a set `S` of finite places (`IsDedekindDomain.HeightOneSpectrum (𝓞 K)`),
this file develops the topological group theory of the `S`-idele subgroup `I_{K,S}` and the
`S`-idele class group `I_{K,S} / 𝒪_{K,S}ˣ`, together with their canonical open embeddings into
the global idele group `GL₁(𝔸_K) = NumberField.IdeleGroup (𝓞 K) K` and global idele class group
`C_K = NumberField.IdeleClassGroup (𝓞 K) K`.

## Main definitions

* `NumberField.sIdeleGroup K S`: the subgroup `I_{K,S}` of ideles that are local units at every
  finite place outside `S`, defined as the preimage of `FiniteAdeleRing.sIntegralUnits (𝓞 K) K S`
  under `IdeleGroup.toFiniteIdele (𝓞 K) K`.
* `NumberField.sIdeleInclusion K S`: the canonical inclusion `I_{K,S} →* IdeleGroup (𝓞 K) K`.
* `NumberField.sUnitEmbedding K S`: the diagonal embedding `S.unit K →* sIdeleGroup K S` of the
  `S`-units into the `S`-ideles.
* `NumberField.SIdeleClassGroup K S`: the `S`-idele class group
  `sIdeleGroup K S ⧸ (sUnitEmbedding K S).range`.
* `NumberField.sIdeleClassInclusion K S`: the canonical homomorphism
  `SIdeleClassGroup K S →* IdeleClassGroup (𝓞 K) K`.
* `NumberField.cokernelSIdeleClassInclusionEquiv K S`: the cokernel isomorphism
  `IdeleClassGroup (𝓞 K) K ⧸ (sIdeleClassInclusion K S).range ≃* ClassGroup (S.integer K)`.
* `NumberField.sIdeleClassConnectedComponentEquiv K S`: the topological group isomorphism
  between the identity components of `SIdeleClassGroup K S` and `IdeleClassGroup (𝓞 K) K`.
* `NumberField.sIdeleClassInclusionEquivOfBijective`: the topological group isomorphism
  `SIdeleClassGroup K S ≃ₜ* IdeleClassGroup (𝓞 K) K` when `sIdeleClassInclusion K S` is bijective.

## Main results

* `NumberField.isOpen_sIdeleGroup`, `NumberField.isClosed_sIdeleGroup`,
  `NumberField.sIdeleInclusion_isOpenEmbedding`: `I_{K,S}` is clopen in `IdeleGroup (𝓞 K) K` and
  its inclusion is an open embedding.
* `NumberField.sIdeleInclusion_sUnitEmbedding`, `NumberField.principalSubgroup_inter_sIdeleGroup`:
  equivariance for the diagonal `S`-unit action and `Kˣ ∩ I_{K,S} = 𝒪_{K,S}ˣ`.
* `NumberField.exists_finset_mem_sIdeleGroup`, `NumberField.iSup_sIdeleGroup`,
  `NumberField.continuous_iff_forall_finset_sIdeleInclusion`,
  `NumberField.existsUnique_continuousMonoidHom_of_sIdeleGroup`: `IdeleGroup (𝓞 K) K` is the
  topological direct limit `lim_{→ S} I_{K,S}` over finite sets `S` of finite places.
* `NumberField.SIdeleClassGroup.instLocallyCompactSpace`,
  `NumberField.SIdeleClassGroup.instT2Space`,
  `NumberField.sIdeleClassInclusion_isOpenEmbedding`: `SIdeleClassGroup K S` is locally compact
  and Hausdorff, and `sIdeleClassInclusion K S` is an open embedding.
* `NumberField.finite_cokernel_sIdeleClassInclusion`: the cokernel of `sIdeleClassInclusion K S`
  is finite.
* `NumberField.sIdeleClassInclusion_bijective_iff`,
  `NumberField.exists_finset_sIdeleClassInclusion_equiv`: `sIdeleClassInclusion K S` is bijective
  iff `S.integer K` is a principal ideal domain, and every finite set `S₀` enlarges to a finite
  set `S` for which `SIdeleClassGroup K S ≃ₜ* IdeleClassGroup (𝓞 K) K`.
* `NumberField.sIdeleClassInclusion_rat_empty_bijective`: bijectivity for `K = ℚ`, `S = ∅`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField

namespace NumberField

section SIdeleGroup

variable (K : Type*) [Field K] [NumberField K]

/-- The `S`-idele subgroup `I_{K,S}` of a number field `K`, consisting of ideles whose finite
component is a local unit at every finite place outside `S`. -/
def sIdeleGroup (S : Set (HeightOneSpectrum (𝓞 K))) : Subgroup (IdeleGroup (𝓞 K) K) :=
  (FiniteAdeleRing.sIntegralUnits (𝓞 K) K S).comap (IdeleGroup.toFiniteIdele (𝓞 K) K)

/-- An idele belongs to `sIdeleGroup K S` if and only if its component at every finite place
outside `S` has valuation `1`. -/
theorem mem_sIdeleGroup_iff {S : Set (HeightOneSpectrum (𝓞 K))} {x : IdeleGroup (𝓞 K) K} :
    x ∈ sIdeleGroup K S ↔
      ∀ v ∉ S, Valued.v (v.ideleFiniteCoord x : v.adicCompletion K) = 1 := by
  simp only [sIdeleGroup, Subgroup.mem_comap, FiniteAdeleRing.mem_sIntegralUnits_iff,
    IdeleGroup.coe_toFiniteIdele, HeightOneSpectrum.coe_ideleFiniteCoord]

/-- Enlarging `S` enlarges the `S`-idele subgroup `sIdeleGroup K S`. -/
theorem sIdeleGroup_mono : Monotone (sIdeleGroup K) := by
  intro S T hST x hx
  rw [mem_sIdeleGroup_iff] at hx ⊢
  exact fun v hv ↦ hx v fun hvS ↦ hv (hST hvS)

/-- `sIdeleGroup K S` coincides with `TauCeti.GlobalNumberFields.sIdeles K S` for `K/K`. -/
theorem sIdeleGroup_eq_sIdeles (S : Set (HeightOneSpectrum (𝓞 K))) :
    sIdeleGroup K S = TauCeti.GlobalNumberFields.sIdeles (K := K) K S := by
  ext x
  simp only [mem_sIdeleGroup_iff, TauCeti.GlobalNumberFields.mem_sIdeles_iff]
  refine forall_congr' fun v ↦ imp_congr (not_congr ?_) Iff.rfl
  refine Iff.of_eq (congrArg (· ∈ S) (HeightOneSpectrum.ext ?_))
  have hid : ∀ f : 𝓞 K →+* 𝓞 K, (∀ a : 𝓞 K, (f a : K) = a) → f = RingHom.id (𝓞 K) := by
    intro f hf
    ext a
    exact hf a
  have hf : Ideal.comap (RingHom.id (𝓞 K)) v.asIdeal = v.asIdeal := Ideal.comap_id v.asIdeal
  rw [← hf]
  refine congrArg (fun f ↦ Ideal.comap f v.asIdeal) (hid _ fun a ↦ ?_).symm
  exact IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 K) K a

/-- The finite-part projection `IdeleGroup.toFiniteIdele` is continuous in the units topology. -/
@[continuity, fun_prop]
theorem continuous_toFiniteIdele : Continuous (IdeleGroup.toFiniteIdele (𝓞 K) K) := by
  have heq : ⇑(IdeleGroup.toFiniteIdele (𝓞 K) K) =
      ⇑(Units.map (MonoidHom.snd (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K))) := by
    funext x
    exact Units.ext (IdeleGroup.coe_toFiniteIdele (𝓞 K) K x)
  rw [heq]
  exact continuous_snd.units_map (MonoidHom.snd (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K))

/-- The `S`-idele subgroup `sIdeleGroup K S` is open in `IdeleGroup (𝓞 K) K`. -/
theorem isOpen_sIdeleGroup (S : Set (HeightOneSpectrum (𝓞 K))) :
    IsOpen (sIdeleGroup K S : Set (IdeleGroup (𝓞 K) K)) :=
  (TauCeti.isOpen_sIntegralUnits (𝓞 K) K S).preimage (continuous_toFiniteIdele K)

/-- The `S`-idele subgroup `sIdeleGroup K S` is closed in `IdeleGroup (𝓞 K) K`. -/
theorem isClosed_sIdeleGroup (S : Set (HeightOneSpectrum (𝓞 K))) :
    IsClosed (sIdeleGroup K S : Set (IdeleGroup (𝓞 K) K)) :=
  (sIdeleGroup K S).isClosed_of_isOpen (isOpen_sIdeleGroup K S)

/-- The canonical inclusion homomorphism `I_{K,S} →* IdeleGroup (𝓞 K) K`. -/
def sIdeleInclusion (S : Set (HeightOneSpectrum (𝓞 K))) :
    sIdeleGroup K S →* IdeleGroup (𝓞 K) K :=
  (sIdeleGroup K S).subtype

/-- Evaluating `sIdeleInclusion K S` returns the underlying idele. -/
@[simp, grind =]
theorem sIdeleInclusion_apply {S : Set (HeightOneSpectrum (𝓞 K))} (x : sIdeleGroup K S) :
    sIdeleInclusion K S x = (x : IdeleGroup (𝓞 K) K) := by
  rfl

/-- The inclusion `sIdeleInclusion K S` is continuous. -/
@[continuity, fun_prop]
theorem sIdeleInclusion_continuous (S : Set (HeightOneSpectrum (𝓞 K))) :
    Continuous (sIdeleInclusion K S) :=
  continuous_subtype_val

/-- The inclusion `sIdeleInclusion K S` is injective. -/
theorem sIdeleInclusion_injective (S : Set (HeightOneSpectrum (𝓞 K))) :
    Function.Injective (sIdeleInclusion K S) :=
  Subtype.coe_injective

/-- The inclusion `sIdeleInclusion K S` is an open embedding. -/
theorem sIdeleInclusion_isOpenEmbedding (S : Set (HeightOneSpectrum (𝓞 K))) :
    Topology.IsOpenEmbedding (sIdeleInclusion K S) :=
  (isOpen_sIdeleGroup K S).isOpenEmbedding_subtypeVal

/-- The inclusion `sIdeleInclusion K S` is an open map. -/
theorem sIdeleInclusion_isOpenMap (S : Set (HeightOneSpectrum (𝓞 K))) :
    IsOpenMap (sIdeleInclusion K S) :=
  (sIdeleInclusion_isOpenEmbedding K S).isOpenMap

/-- The `S`-idele group `sIdeleGroup K S` is locally compact. -/
instance sIdeleGroup_locallyCompactSpace (S : Set (HeightOneSpectrum (𝓞 K))) :
    LocallyCompactSpace (sIdeleGroup K S) :=
  (isOpen_sIdeleGroup K S).locallyCompactSpace

/-- The diagonal embedding of the `S`-units `𝒪_{K,S}ˣ = S.unit K` into `sIdeleGroup K S`. -/
def sUnitEmbedding (S : Set (HeightOneSpectrum (𝓞 K))) :
    S.unit K →* sIdeleGroup K S :=
  ((IdeleGroup.unitEmbedding (𝓞 K) K).comp (S.unit K).subtype).codRestrict (sIdeleGroup K S)
    fun u ↦ (mem_sIdeleGroup_iff K).mpr
      ((IdeleGroup.forall_valued_ideleFiniteCoord_unitEmbedding_eq_one_iff u.1).mpr u.2)

/-- The underlying idele of `sUnitEmbedding K S u` is `IdeleGroup.unitEmbedding (𝓞 K) K u`. -/
@[simp, grind =]
theorem coe_sUnitEmbedding (S : Set (HeightOneSpectrum (𝓞 K))) (u : S.unit K) :
    ((sUnitEmbedding K S u : sIdeleGroup K S) : IdeleGroup (𝓞 K) K) =
      IdeleGroup.unitEmbedding (𝓞 K) K (u : Kˣ) := by
  rfl

/-- The inclusion `sIdeleInclusion K S` intertwines the diagonal embedding of `S`-units with the
global diagonal embedding `IdeleGroup.unitEmbedding (𝓞 K) K`. -/
theorem sIdeleInclusion_sUnitEmbedding (S : Set (HeightOneSpectrum (𝓞 K))) (u : S.unit K) :
    sIdeleInclusion K S (sUnitEmbedding K S u) = IdeleGroup.unitEmbedding (𝓞 K) K (u : Kˣ) := by
  rfl

/-- `sIdeleInclusion K S` is equivariant for the left-translation action of `S.unit K`. -/
theorem sIdeleInclusion_mul_sUnitEmbedding (S : Set (HeightOneSpectrum (𝓞 K)))
    (u : S.unit K) (x : sIdeleGroup K S) :
    sIdeleInclusion K S (sUnitEmbedding K S u * x) =
      IdeleGroup.unitEmbedding (𝓞 K) K (u : Kˣ) * sIdeleInclusion K S x := by
  rw [map_mul, sIdeleInclusion_sUnitEmbedding]

/-- **Intersection of principal ideles with `S`-ideles (`Kˣ ∩ I_{K,S} = 𝒪_{K,S}ˣ`)**: an `S`-idele
is principal if and only if it lies in the image of `sUnitEmbedding K S`. -/
theorem principalSubgroup_inter_sIdeleGroup {S : Set (HeightOneSpectrum (𝓞 K))}
    {x : IdeleGroup (𝓞 K) K} (hx : x ∈ sIdeleGroup K S) :
    x ∈ IdeleGroup.principalSubgroup (𝓞 K) K ↔
      ∃ u : S.unit K, sUnitEmbedding K S u = ⟨x, hx⟩ := by
  rw [IdeleGroup.mem_principalSubgroup_iff_exists_mem_unit ((mem_sIdeleGroup_iff K).mp hx)]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, Subtype.ext rfl⟩
  · rintro ⟨u, hu⟩
    exact ⟨u.1, u.2, congrArg Subtype.val hu⟩

/-- The subgroup `(sUnitEmbedding K S).range` is the preimage of `IdeleGroup.principalSubgroup`
under `sIdeleInclusion K S`. -/
theorem range_sUnitEmbedding_eq_comap (S : Set (HeightOneSpectrum (𝓞 K))) :
    (sUnitEmbedding K S).range =
      (IdeleGroup.principalSubgroup (𝓞 K) K).comap (sIdeleInclusion K S) := by
  ext ⟨x, hx⟩
  simp only [MonoidHom.mem_range, Subgroup.mem_comap, sIdeleInclusion_apply]
  exact (principalSubgroup_inter_sIdeleGroup K hx).symm

/-- The image of the `S`-units in `sIdeleGroup K S` is a closed subgroup. -/
theorem isClosed_range_sUnitEmbedding (S : Set (HeightOneSpectrum (𝓞 K))) :
    IsClosed ((sUnitEmbedding K S).range : Set (sIdeleGroup K S)) := by
  rw [range_sUnitEmbedding_eq_comap]
  exact (IdeleGroup.isClosed_principalSubgroup K).preimage (sIdeleInclusion_continuous K S)

/-! ### Direct limit presentation `IdeleGroup (𝓞 K) K = lim_{→ S} I_{K,S}` -/

/-- Every idele belongs to `sIdeleGroup K S` for some finite set `S` of finite places. -/
theorem exists_finset_mem_sIdeleGroup (x : IdeleGroup (𝓞 K) K) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)),
      x ∈ sIdeleGroup K (S : Set (HeightOneSpectrum (𝓞 K))) :=
  FiniteAdeleRing.exists_finset_mem_sIntegralUnits (IdeleGroup.toFiniteIdele (𝓞 K) K x)

/-- The idele group is the directed union of its `S`-idele subgroups over finite sets `S` of
finite places. -/
theorem iSup_sIdeleGroup :
    ⨆ S : Finset (HeightOneSpectrum (𝓞 K)),
      sIdeleGroup K (S : Set (HeightOneSpectrum (𝓞 K))) = ⊤ :=
  eq_top_iff.mpr fun x _ ↦
    let ⟨S, hS⟩ := exists_finset_mem_sIdeleGroup K x
    Subgroup.mem_iSup_of_mem S hS

/-- **Topological direct limit property**: a map out of `IdeleGroup (𝓞 K) K` is continuous if and
only if its restriction along `sIdeleInclusion K S` is continuous for every finite set `S` of
finite places. -/
theorem continuous_iff_forall_finset_sIdeleInclusion {Y : Type*} [TopologicalSpace Y]
    {f : IdeleGroup (𝓞 K) K → Y} :
    Continuous f ↔
      ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
        Continuous (f ∘ sIdeleInclusion K (S : Set (HeightOneSpectrum (𝓞 K)))) := by
  refine ⟨fun hf S ↦ hf.comp (sIdeleInclusion_continuous K _), fun hf ↦ ?_⟩
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨S, hxS⟩ := exists_finset_mem_sIdeleGroup K x
  have hcomp : ContinuousAt (f ∘ sIdeleInclusion K (S : Set (HeightOneSpectrum (𝓞 K))))
      ⟨x, hxS⟩ := (hf S).continuousAt
  exact ((sIdeleInclusion_isOpenEmbedding K (S : Set (HeightOneSpectrum (𝓞 K)))).continuousAt_iff
    (x := ⟨x, hxS⟩)).mp hcomp

/-- **Universal property of the topological direct limit for continuous homomorphisms**: a
compatible directed family of continuous homomorphisms `φ_S : sIdeleGroup K S →ₜ* H` over finite
sets `S` extends uniquely to a continuous homomorphism `Φ : IdeleGroup (𝓞 K) K →ₜ* H`. -/
theorem existsUnique_continuousMonoidHom_of_sIdeleGroup {H : Type*} [Monoid H]
    [TopologicalSpace H]
    (φ : ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      sIdeleGroup K (S : Set (HeightOneSpectrum (𝓞 K))) →ₜ* H)
    (hcompat : ∀ {S T : Finset (HeightOneSpectrum (𝓞 K))} (hST : S ⊆ T)
      (x : sIdeleGroup K (S : Set (HeightOneSpectrum (𝓞 K)))),
      φ T (Subgroup.inclusion (sIdeleGroup_mono K (Finset.coe_subset.mpr hST)) x) = φ S x) :
    ∃! Φ : IdeleGroup (𝓞 K) K →ₜ* H,
      ∀ (S : Finset (HeightOneSpectrum (𝓞 K)))
        (x : sIdeleGroup K (S : Set (HeightOneSpectrum (𝓞 K)))),
        Φ (sIdeleInclusion K (S : Set (HeightOneSpectrum (𝓞 K))) x) = φ S x := by
  classical
  -- Value independent of the chosen finite set `S` containing `x`.
  have hval : ∀ {S₁ S₂ : Finset (HeightOneSpectrum (𝓞 K))} {x : IdeleGroup (𝓞 K) K}
      (hx₁ : x ∈ sIdeleGroup K (S₁ : Set (HeightOneSpectrum (𝓞 K))))
      (hx₂ : x ∈ sIdeleGroup K (S₂ : Set (HeightOneSpectrum (𝓞 K)))),
      φ S₁ ⟨x, hx₁⟩ = φ S₂ ⟨x, hx₂⟩ := by
    intro S₁ S₂ x hx₁ hx₂
    have h₁ := hcompat (S := S₁) (T := S₁ ∪ S₂) Finset.subset_union_left ⟨x, hx₁⟩
    have h₂ := hcompat (S := S₂) (T := S₁ ∪ S₂) Finset.subset_union_right ⟨x, hx₂⟩
    exact h₁.symm.trans h₂
  let toFun : IdeleGroup (𝓞 K) K → H := fun x ↦
    φ (exists_finset_mem_sIdeleGroup K x).choose
      ⟨x, (exists_finset_mem_sIdeleGroup K x).choose_spec⟩
  have htoFun : ∀ (S : Finset (HeightOneSpectrum (𝓞 K)))
      (x : sIdeleGroup K (S : Set (HeightOneSpectrum (𝓞 K)))),
      toFun (sIdeleInclusion K (S : Set (HeightOneSpectrum (𝓞 K))) x) = φ S x := fun S x ↦
    hval _ x.2
  let Φhom : IdeleGroup (𝓞 K) K →* H :=
    { toFun := toFun
      map_one' := by
        simpa only [sIdeleInclusion_apply, OneMemClass.coe_one, map_one] using
          htoFun ∅ (1 : sIdeleGroup K ((∅ : Finset (HeightOneSpectrum (𝓞 K))) : Set _))
      map_mul' := fun x y ↦ by
        obtain ⟨S₁, hx₁⟩ := exists_finset_mem_sIdeleGroup K x
        obtain ⟨S₂, hy₂⟩ := exists_finset_mem_sIdeleGroup K y
        let S := S₁ ∪ S₂
        have hx : x ∈ sIdeleGroup K (S : Set (HeightOneSpectrum (𝓞 K))) :=
          sIdeleGroup_mono K (Finset.coe_subset.mpr Finset.subset_union_left) hx₁
        have hy : y ∈ sIdeleGroup K (S : Set (HeightOneSpectrum (𝓞 K))) :=
          sIdeleGroup_mono K (Finset.coe_subset.mpr Finset.subset_union_right) hy₂
        have hxy := htoFun S (⟨x, hx⟩ * ⟨y, hy⟩)
        have hx' : toFun x = φ S ⟨x, hx⟩ := htoFun S ⟨x, hx⟩
        have hy' : toFun y = φ S ⟨y, hy⟩ := htoFun S ⟨y, hy⟩
        rw [hx', hy', ← map_mul]
        exact hxy }
  have hcont : Continuous Φhom :=
    (continuous_iff_forall_finset_sIdeleInclusion K).mpr fun S ↦
      (φ S).continuous.congr fun x ↦ (htoFun S x).symm
  refine ⟨⟨Φhom, hcont⟩, htoFun, fun Ψ hΨ ↦ ?_⟩
  ext x
  obtain ⟨S, hxS⟩ := exists_finset_mem_sIdeleGroup K x
  exact (hΨ S ⟨x, hxS⟩).trans (htoFun S ⟨x, hxS⟩).symm

end SIdeleGroup

/-! ### The `S`-idele class group and its inclusion into `IdeleClassGroup (𝓞 K) K` -/

section SIdeleClassGroup

variable (K : Type*) [Field K] [NumberField K]

/-- The `S`-idele class group `I_{K,S} / 𝒪_{K,S}ˣ` of a number field `K`. -/
abbrev SIdeleClassGroup (S : Set (HeightOneSpectrum (𝓞 K))) : Type _ :=
  sIdeleGroup K S ⧸ (sUnitEmbedding K S).range

/-- The `S`-idele class group is locally compact. -/
instance SIdeleClassGroup.instLocallyCompactSpace (S : Set (HeightOneSpectrum (𝓞 K))) :
    LocallyCompactSpace (SIdeleClassGroup K S) :=
  inferInstance

/-- The `S`-idele class group is Hausdorff. -/
instance SIdeleClassGroup.instT2Space (S : Set (HeightOneSpectrum (𝓞 K))) :
    T2Space (SIdeleClassGroup K S) := by
  have _ : IsClosed ((sUnitEmbedding K S).range : Set (sIdeleGroup K S)) :=
    isClosed_range_sUnitEmbedding K S
  infer_instance

/-- The canonical homomorphism `SIdeleClassGroup K S →* IdeleClassGroup (𝓞 K) K` induced by
`sIdeleInclusion K S`. -/
def sIdeleClassInclusion (S : Set (HeightOneSpectrum (𝓞 K))) :
    SIdeleClassGroup K S →* IdeleClassGroup (𝓞 K) K :=
  QuotientGroup.map (sUnitEmbedding K S).range (IdeleGroup.principalSubgroup (𝓞 K) K)
    (sIdeleInclusion K S) (by rw [range_sUnitEmbedding_eq_comap])

/-- On cosets, `sIdeleClassInclusion K S` sends the class of an `S`-idele to its global idele
class. -/
@[simp, grind =]
theorem sIdeleClassInclusion_mk (S : Set (HeightOneSpectrum (𝓞 K))) (x : sIdeleGroup K S) :
    sIdeleClassInclusion K S (x : SIdeleClassGroup K S) =
      ((x : IdeleGroup (𝓞 K) K) : IdeleClassGroup (𝓞 K) K) := by
  rfl

/-- The homomorphism `sIdeleClassInclusion K S` is continuous. -/
@[continuity, fun_prop]
theorem sIdeleClassInclusion_continuous (S : Set (HeightOneSpectrum (𝓞 K))) :
    Continuous (sIdeleClassInclusion K S) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
    (continuous_quot_mk.comp (sIdeleInclusion_continuous K S))

/-- The homomorphism `sIdeleClassInclusion K S` is injective. -/
theorem sIdeleClassInclusion_injective (S : Set (HeightOneSpectrum (𝓞 K))) :
    Function.Injective (sIdeleClassInclusion K S) := by
  rw [injective_iff_map_eq_one]
  intro q hq
  induction q using QuotientGroup.induction_on with
  | H x =>
    rw [sIdeleClassInclusion_mk, QuotientGroup.eq_one_iff] at hq
    rw [QuotientGroup.eq_one_iff, range_sUnitEmbedding_eq_comap]
    exact hq

/-- The homomorphism `sIdeleClassInclusion K S` is an open map. -/
theorem sIdeleClassInclusion_isOpenMap (S : Set (HeightOneSpectrum (𝓞 K))) :
    IsOpenMap (sIdeleClassInclusion K S) := by
  intro U hU
  have hpre : IsOpen ((QuotientGroup.mk : sIdeleGroup K S → SIdeleClassGroup K S) ⁻¹' U) :=
    hU.preimage continuous_quot_mk
  have himg : sIdeleClassInclusion K S '' U =
      (QuotientGroup.mk : IdeleGroup (𝓞 K) K → IdeleClassGroup (𝓞 K) K) ''
        (sIdeleInclusion K S ''
          ((QuotientGroup.mk : sIdeleGroup K S → SIdeleClassGroup K S) ⁻¹' U)) := by
    ext c
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨sIdeleInclusion K S x, ⟨x, hq, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨(x : SIdeleClassGroup K S), hx, rfl⟩
  rw [himg]
  exact QuotientGroup.isOpenMap_coe _ (sIdeleInclusion_isOpenMap K S _ hpre)

/-- The homomorphism `sIdeleClassInclusion K S` is an open embedding. -/
theorem sIdeleClassInclusion_isOpenEmbedding (S : Set (HeightOneSpectrum (𝓞 K))) :
    Topology.IsOpenEmbedding (sIdeleClassInclusion K S) :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (sIdeleClassInclusion_continuous K S)
    (sIdeleClassInclusion_injective K S)
    (sIdeleClassInclusion_isOpenMap K S)

/-- The range of `sIdeleClassInclusion K S` is open in `IdeleClassGroup (𝓞 K) K`. -/
theorem isOpen_range_sIdeleClassInclusion (S : Set (HeightOneSpectrum (𝓞 K))) :
    IsOpen ((sIdeleClassInclusion K S).range : Set (IdeleClassGroup (𝓞 K) K)) :=
  (sIdeleClassInclusion_isOpenEmbedding K S).isOpen_range

/-- The range of `sIdeleClassInclusion K S` is the image of `sIdeleGroup K S` under the quotient
map `IdeleGroup (𝓞 K) K →* IdeleClassGroup (𝓞 K) K`. -/
theorem range_sIdeleClassInclusion_eq_map (S : Set (HeightOneSpectrum (𝓞 K))) :
    (sIdeleClassInclusion K S).range =
      (sIdeleGroup K S).map (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K)) := by
  ext c
  simp only [MonoidHom.mem_range, Subgroup.mem_map, QuotientGroup.mk'_apply]
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨x.1, x.2, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(⟨x, hx⟩ : sIdeleGroup K S), rfl⟩

/-! ### Cokernel isomorphism with the `S`-class group -/

/-- The composite homomorphism `IdeleGroup (𝓞 K) K →* ClassGroup (S.integer K)` given by passing
to the finite idele, then to `ClassGroup (𝓞 K)`, and then extending ideals to `S.integer K`. -/
private def ideleToSClassGroup (S : Set (HeightOneSpectrum (𝓞 K))) :
    IdeleGroup (𝓞 K) K →* ClassGroup (S.integer K) :=
  ((ClassGroup.extendedHom (𝓞 K) (S.integer K)).comp
    (FiniteAdeleRing.toClassGroup (𝓞 K) K)).comp (IdeleGroup.toFiniteIdele (𝓞 K) K)

private theorem ideleToSClassGroup_surjective (S : Set (HeightOneSpectrum (𝓞 K))) :
    Function.Surjective (ideleToSClassGroup K S) := by
  intro c
  obtain ⟨d, rfl⟩ := IsDedekindDomain.integer_extendedHom_surjective (R := 𝓞 K) K S c
  obtain ⟨f, rfl⟩ := FiniteAdeleRing.toClassGroup_surjective (R := 𝓞 K) (K := K) d
  exact ⟨IdeleGroup.ofFiniteIdele (𝓞 K) K f, by
    simp [ideleToSClassGroup, IdeleGroup.toFiniteIdele_ofFiniteIdele]⟩

private theorem ker_ideleToSClassGroup (S : Set (HeightOneSpectrum (𝓞 K))) :
    (ideleToSClassGroup K S).ker =
      sIdeleGroup K S ⊔ IdeleGroup.principalSubgroup (𝓞 K) K := by
  ext x
  simp only [MonoidHom.mem_ker, ideleToSClassGroup, MonoidHom.comp_apply]
  rw [← MonoidHom.mem_ker, IsDedekindDomain.ker_integer_extendedHom (R := 𝓞 K) K S,
    FiniteAdeleRing.toClassGroup_mem_closure_iff]
  constructor
  · rintro ⟨a, ha⟩
    have hmem : x * IdeleGroup.unitEmbedding (𝓞 K) K a ∈ sIdeleGroup K S := by
      rw [mem_sIdeleGroup_iff]
      intro v hv
      have h := ha v hv
      rw [HeightOneSpectrum.coe_ideleFiniteCoord, ← IdeleGroup.coe_toFiniteIdele, map_mul,
        IdeleGroup.toFiniteIdele_unitEmbedding]
      exact h
    have hx : x * IdeleGroup.unitEmbedding (𝓞 K) K a *
        (IdeleGroup.unitEmbedding (𝓞 K) K a)⁻¹ ∈
        sIdeleGroup K S ⊔ IdeleGroup.principalSubgroup (𝓞 K) K :=
      Subgroup.mul_mem_sup hmem (inv_mem ⟨a, rfl⟩)
    simpa only [mul_inv_cancel_right] using hx
  · intro hx
    obtain ⟨y, hy, _, ⟨a, rfl⟩, rfl⟩ := Subgroup.mem_sup.mp hx
    refine ⟨a⁻¹, fun v hv ↦ ?_⟩
    have hmul : IdeleGroup.toFiniteIdele (𝓞 K) K (y * IdeleGroup.unitEmbedding (𝓞 K) K a) *
        FiniteAdeleRing.unitEmbedding (𝓞 K) K a⁻¹ =
        IdeleGroup.toFiniteIdele (𝓞 K) K y := by
      rw [map_mul, IdeleGroup.toFiniteIdele_unitEmbedding, map_inv, mul_inv_cancel_right]
    rw [hmul, IdeleGroup.coe_toFiniteIdele, ← HeightOneSpectrum.coe_ideleFiniteCoord]
    exact (mem_sIdeleGroup_iff K).mp hy v hv

/-- The canonical homomorphism `IdeleClassGroup (𝓞 K) K →* ClassGroup (S.integer K)` descending
from `ideleToSClassGroup K S`. -/
def ideleClassToSClassGroup (S : Set (HeightOneSpectrum (𝓞 K))) :
    IdeleClassGroup (𝓞 K) K →* ClassGroup (S.integer K) :=
  QuotientGroup.lift (IdeleGroup.principalSubgroup (𝓞 K) K) (ideleToSClassGroup K S)
    (by
      rw [ker_ideleToSClassGroup]
      exact le_sup_right)

/-- Evaluating `ideleClassToSClassGroup K S` on the class of an idele. -/
@[simp, grind =]
theorem ideleClassToSClassGroup_mk (S : Set (HeightOneSpectrum (𝓞 K))) (x : IdeleGroup (𝓞 K) K) :
    ideleClassToSClassGroup K S (x : IdeleClassGroup (𝓞 K) K) =
      ClassGroup.extendedHom (𝓞 K) (S.integer K)
        (FiniteAdeleRing.toClassGroup (𝓞 K) K (IdeleGroup.toFiniteIdele (𝓞 K) K x)) := by
  rfl

/-- `ideleClassToSClassGroup K S` is surjective. -/
theorem ideleClassToSClassGroup_surjective (S : Set (HeightOneSpectrum (𝓞 K))) :
    Function.Surjective (ideleClassToSClassGroup K S) := by
  intro c
  obtain ⟨x, rfl⟩ := ideleToSClassGroup_surjective K S c
  exact ⟨(x : IdeleClassGroup (𝓞 K) K), rfl⟩

/-- The kernel of `ideleClassToSClassGroup K S` is precisely the range of
`sIdeleClassInclusion K S`. -/
theorem ker_ideleClassToSClassGroup (S : Set (HeightOneSpectrum (𝓞 K))) :
    (ideleClassToSClassGroup K S).ker = (sIdeleClassInclusion K S).range := by
  ext c
  induction c using QuotientGroup.induction_on with
  | H x =>
    rw [MonoidHom.mem_ker, range_sIdeleClassInclusion_eq_map, Subgroup.mem_map]
    change ideleToSClassGroup K S x = 1 ↔ _
    rw [← MonoidHom.mem_ker, ker_ideleToSClassGroup]
    constructor
    · intro hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup.mp hx
      refine ⟨y, hy, ?_⟩
      rw [QuotientGroup.mk'_apply]
      exact (QuotientGroup.mk_mul_of_mem y hz).symm
    · rintro ⟨y, hy, hyx⟩
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq] at hyx
      have hmul : y * (y⁻¹ * x) ∈ sIdeleGroup K S ⊔ IdeleGroup.principalSubgroup (𝓞 K) K :=
        Subgroup.mul_mem_sup hy hyx
      simpa only [mul_inv_cancel_left] using hmul

/-- **Cokernel isomorphism**: the cokernel
`IdeleClassGroup (𝓞 K) K ⧸ (sIdeleClassInclusion K S).range` is canonically isomorphic to the
`S`-class group `ClassGroup (S.integer K)`. -/
def cokernelSIdeleClassInclusionEquiv (S : Set (HeightOneSpectrum (𝓞 K))) :
    IdeleClassGroup (𝓞 K) K ⧸ (sIdeleClassInclusion K S).range ≃* ClassGroup (S.integer K) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_ideleClassToSClassGroup K S).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (ideleClassToSClassGroup K S)
      (ideleClassToSClassGroup_surjective K S))

/-- Evaluating `cokernelSIdeleClassInclusionEquiv K S` on a class in the cokernel. -/
@[simp, grind =]
theorem cokernelSIdeleClassInclusionEquiv_mk (S : Set (HeightOneSpectrum (𝓞 K)))
    (c : IdeleClassGroup (𝓞 K) K) :
    cokernelSIdeleClassInclusionEquiv K S
        (QuotientGroup.mk (s := (sIdeleClassInclusion K S).range) c) =
      ideleClassToSClassGroup K S c := by
  rfl

/-- **Finiteness of the cokernel**: the cokernel of `sIdeleClassInclusion K S` is finite. -/
theorem finite_cokernel_sIdeleClassInclusion (S : Set (HeightOneSpectrum (𝓞 K))) :
    Finite (IdeleClassGroup (𝓞 K) K ⧸ (sIdeleClassInclusion K S).range) :=
  Finite.of_equiv (ClassGroup (S.integer K)) (cokernelSIdeleClassInclusionEquiv K S).symm.toEquiv

/-! ### Identity component isomorphism -/

/-- **Identity component isomorphism**: for every set `S` of finite places,
`sIdeleClassInclusion K S` restricts to a topological group isomorphism between the identity
components of `SIdeleClassGroup K S` and `IdeleClassGroup (𝓞 K) K`. -/
def sIdeleClassConnectedComponentEquiv (S : Set (HeightOneSpectrum (𝓞 K))) :
    Subgroup.connectedComponentOfOne (SIdeleClassGroup K S) ≃ₜ*
      Subgroup.connectedComponentOfOne (IdeleClassGroup (𝓞 K) K) :=
  let f := sIdeleClassInclusion K S
  have hf_cont : Continuous f := sIdeleClassInclusion_continuous K S
  have hf_open : Topology.IsOpenEmbedding f := sIdeleClassInclusion_isOpenEmbedding K S
  have hmaps : ∀ x : Subgroup.connectedComponentOfOne (SIdeleClassGroup K S),
      f x.1 ∈ Subgroup.connectedComponentOfOne (IdeleClassGroup (𝓞 K) K) :=
    fun x ↦ Subgroup.map_connectedComponentOfOne_le hf_cont ⟨x.1, x.2, rfl⟩
  let toMonoidHom :
      Subgroup.connectedComponentOfOne (SIdeleClassGroup K S) →*
        Subgroup.connectedComponentOfOne (IdeleClassGroup (𝓞 K) K) :=
    (f.comp (Subgroup.connectedComponentOfOne (SIdeleClassGroup K S)).subtype).codRestrict _ hmaps
  have hinj : Function.Injective toMonoidHom := fun x y hxy ↦
    Subtype.ext (sIdeleClassInclusion_injective K S (congrArg Subtype.val hxy))
  have hsurj : Function.Surjective toMonoidHom := by
    intro y
    have hy_range : y.1 ∈ f.range :=
      Subgroup.connectedComponentOfOne_le_of_isOpen (isOpen_range_sIdeleClassInclusion K S) y.2
    obtain ⟨x, hx⟩ := hy_range
    have hx_conn : x ∈ Subgroup.connectedComponentOfOne (SIdeleClassGroup K S) := by
      have hpre : f ⁻¹' (Subgroup.connectedComponentOfOne (IdeleClassGroup (𝓞 K) K) :
          Set (IdeleClassGroup (𝓞 K) K)) ⊆ connectedComponent (1 : SIdeleClassGroup K S) := by
        have hsub : (Subgroup.connectedComponentOfOne (IdeleClassGroup (𝓞 K) K) :
            Set (IdeleClassGroup (𝓞 K) K)) ⊆ Set.range f :=
          Subgroup.connectedComponentOfOne_le_of_isOpen (isOpen_range_sIdeleClassInclusion K S)
        have hpre_conn : IsPreconnected
            (f ⁻¹' (Subgroup.connectedComponentOfOne (IdeleClassGroup (𝓞 K) K) :
              Set (IdeleClassGroup (𝓞 K) K))) := by
          have himg : f '' (f ⁻¹' (Subgroup.connectedComponentOfOne (IdeleClassGroup (𝓞 K) K) :
              Set (IdeleClassGroup (𝓞 K) K))) =
              (Subgroup.connectedComponentOfOne (IdeleClassGroup (𝓞 K) K) :
                Set (IdeleClassGroup (𝓞 K) K)) := Set.image_preimage_eq_iff.mpr hsub
          exact hf_open.isInducing.isPreconnected_image.mp
            (himg.symm ▸ isPreconnected_connectedComponent)
        refine hpre_conn.subset_connectedComponent ?_
        change f 1 ∈ connectedComponent (1 : IdeleClassGroup (𝓞 K) K)
        rw [map_one]
        exact mem_connectedComponent
      have hx_mem : x ∈ f ⁻¹' (Subgroup.connectedComponentOfOne (IdeleClassGroup (𝓞 K) K) :
          Set (IdeleClassGroup (𝓞 K) K)) := by
        rw [Set.mem_preimage, hx]
        exact y.2
      exact hpre hx_mem
    exact ⟨⟨x, hx_conn⟩, Subtype.ext hx⟩
  let e : Subgroup.connectedComponentOfOne (SIdeleClassGroup K S) ≃*
      Subgroup.connectedComponentOfOne (IdeleClassGroup (𝓞 K) K) :=
    MulEquiv.ofBijective toMonoidHom ⟨hinj, hsurj⟩
  have he_cont : Continuous e :=
    (hf_cont.comp continuous_subtype_val).subtype_mk hmaps
  have he_open : IsOpenMap e := by
    intro U hU
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
    have hV' : IsOpen (f '' V) := hf_open.isOpenMap V hV
    have himg : e '' ((Subtype.val : Subgroup.connectedComponentOfOne (SIdeleClassGroup K S) →
        SIdeleClassGroup K S) ⁻¹' V) =
        (Subtype.val : Subgroup.connectedComponentOfOne (IdeleClassGroup (𝓞 K) K) →
          IdeleClassGroup (𝓞 K) K) ⁻¹' (f '' V) := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨x, hxV, rfl⟩
        exact ⟨x.1, hxV, rfl⟩
      · rintro ⟨x, hxV, hfx⟩
        obtain ⟨z, hz⟩ := hsurj y
        have hzx : z.1 = x := sIdeleClassInclusion_injective K S
          ((congrArg Subtype.val hz).trans hfx.symm)
        exact ⟨z, hzx ▸ hxV, hz⟩
    rw [himg]
    exact hV'.preimage continuous_subtype_val
  ContinuousMulEquiv.mk' (e.toEquiv.toHomeomorphOfContinuousOpen he_cont he_open) e.map_mul

/-- Evaluating `sIdeleClassConnectedComponentEquiv K S` on an element of the identity
component returns its image under `sIdeleClassInclusion K S`. -/
@[simp, grind =]
theorem coe_sIdeleClassConnectedComponentEquiv (S : Set (HeightOneSpectrum (𝓞 K)))
    (x : Subgroup.connectedComponentOfOne (SIdeleClassGroup K S)) :
    (sIdeleClassConnectedComponentEquiv K S x : IdeleClassGroup (𝓞 K) K) =
      sIdeleClassInclusion K S x := by
  rfl

/-! ### Bijectivity and topological isomorphism for sufficiently large finite `S` -/

/-- **Characterization of bijectivity**: `sIdeleClassInclusion K S` is bijective if and only if
the ring of `S`-integers `S.integer K` is a principal ideal domain. -/
theorem sIdeleClassInclusion_bijective_iff (S : Set (HeightOneSpectrum (𝓞 K))) :
    Function.Bijective (sIdeleClassInclusion K S) ↔ IsPrincipalIdealRing (S.integer K) := by
  rw [TauCeti.isPrincipalIdealRing_iff_subsingleton_classGroup,
    ← (cokernelSIdeleClassInclusionEquiv K S).toEquiv.subsingleton_congr,
    QuotientGroup.subsingleton_iff, MonoidHom.range_eq_top]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨sIdeleClassInclusion_injective K S, h⟩⟩

/-- When `sIdeleClassInclusion K S` is bijective, it upgrades to a topological group isomorphism
`SIdeleClassGroup K S ≃ₜ* IdeleClassGroup (𝓞 K) K`. -/
def sIdeleClassInclusionEquivOfBijective {S : Set (HeightOneSpectrum (𝓞 K))}
    (h : Function.Bijective (sIdeleClassInclusion K S)) :
    SIdeleClassGroup K S ≃ₜ* IdeleClassGroup (𝓞 K) K :=
  let e : SIdeleClassGroup K S ≃* IdeleClassGroup (𝓞 K) K :=
    MulEquiv.ofBijective (sIdeleClassInclusion K S) h
  ContinuousMulEquiv.mk'
    (e.toEquiv.toHomeomorphOfContinuousOpen
      (sIdeleClassInclusion_continuous K S)
      (sIdeleClassInclusion_isOpenMap K S))
    e.map_mul

/-- Evaluating `sIdeleClassInclusionEquivOfBijective` agrees with `sIdeleClassInclusion K S`. -/
@[simp, grind =]
theorem sIdeleClassInclusionEquivOfBijective_apply {S : Set (HeightOneSpectrum (𝓞 K))}
    (h : Function.Bijective (sIdeleClassInclusion K S)) (q : SIdeleClassGroup K S) :
    sIdeleClassInclusionEquivOfBijective K h q = sIdeleClassInclusion K S q := by
  rfl

/-- **Isomorphism for sufficiently large finite `S`**: every finite set `S₀` of finite places is
contained in a finite set `S` for which `sIdeleClassInclusion K S` is bijective, yielding a
topological group isomorphism `SIdeleClassGroup K S ≃ₜ* IdeleClassGroup (𝓞 K) K`. -/
theorem exists_finset_sIdeleClassInclusion_equiv (S₀ : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), S₀ ⊆ S ∧
      Function.Bijective (sIdeleClassInclusion K (S : Set (HeightOneSpectrum (𝓞 K)))) ∧
      Nonempty (SIdeleClassGroup K (S : Set (HeightOneSpectrum (𝓞 K))) ≃ₜ*
        IdeleClassGroup (𝓞 K) K) := by
  obtain ⟨S, hS₀, hPID⟩ :=
    IsDedekindDomain.exists_finset_superset_isPrincipalIdealRing_integer (R := 𝓞 K) K S₀
  have hbij : Function.Bijective (sIdeleClassInclusion K (S : Set (HeightOneSpectrum (𝓞 K)))) :=
    (sIdeleClassInclusion_bijective_iff K _).mpr hPID
  exact ⟨S, hS₀, hbij, ⟨sIdeleClassInclusionEquivOfBijective K hbij⟩⟩

end SIdeleClassGroup

/-! ### The case `K = ℚ`, `S = ∅` -/

/-- For `K = ℚ` and `S = ∅`, `sIdeleClassInclusion ℚ ∅` is bijective, reflecting the trivial
class group of `𝓞 ℚ`. -/
theorem sIdeleClassInclusion_rat_empty_bijective :
    Function.Bijective (sIdeleClassInclusion ℚ (∅ : Set (HeightOneSpectrum (𝓞 ℚ)))) := by
  rw [sIdeleClassInclusion_bijective_iff, IsDedekindDomain.isPrincipalIdealRing_integer_iff]
  have hsub : Subsingleton (ClassGroup (𝓞 ℚ)) :=
    TauCeti.isPrincipalIdealRing_iff_subsingleton_classGroup.mp
      Rat.RingOfIntegers.isPrincipalIdealRing
  exact eq_top_iff.mpr fun x _ ↦ by
    rw [Subsingleton.elim x 1]
    exact one_mem _

end NumberField
