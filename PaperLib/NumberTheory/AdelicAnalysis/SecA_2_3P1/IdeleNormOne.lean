module

public import PaperLib.NumberTheory.AdelicAnalysis.SecA_2_3P1.Regulator
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.One

import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteIdeal
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# The Norm-One Idele Group, Ideal Class Representatives, and Lifting Fundamental Domains

For a number field `K`, the norm-one idele group `GL₁(𝔸_K)¹ := normOneIdeles K` is the closed,
Hausdorff, locally compact kernel of the idele norm homomorphism
`ideleNorm : IdeleGroup (𝓞 K) K →* ℝ≥0ˣ`. Under the topological group splitting
`ideleProdEquiv K : IdeleGroup (𝓞 K) K ≃ₜ* (InfiniteAdeleRing K)ˣ × (FiniteAdeleRing (𝓞 K) K)ˣ`,
the everywhere-integral finite units `FiniteAdeleRing.integralUnits (𝓞 K) K` form a compact open
subgroup, and `mkNormOneIdele K : infiniteNormOne K × integralUnits (𝓞 K) K →* normOneIdeles K` is
a continuous open group embedding whose image consists of all norm-one ideles that are local units
at every finite place.

The diagonal embedding of `Kˣ` lands in `normOneIdeles K` by the product formula, defining
`principalNormOneEmbedding K : Kˣ →* normOneIdeles K` with image `principalNormOneSubgroup K`. A
principal idele lies in the range of `mkNormOneIdele K` precisely when it arises from a global unit
in `(𝓞 K)ˣ`. Composing with the finite-idele class group map gives a surjective homomorphism
`ideleNormOneToClassGroup K : normOneIdeles K →* ClassGroup (𝓞 K)` with normalized section
`classRep K`.

Given any archimedean fundamental domain `E₀ ⊆ infiniteNormOne K` for the diagonal action of
`(𝓞 K)ˣ` and any norm-one ideal class representatives `g : ClassGroup (𝓞 K) → normOneIdeles K`, the
finite union `idelicDomainOf E₀ g := ⋃ c, (g c * ·) '' (mkNormOneIdele K '' (E₀ ×ˢ Set.univ))`
lifts `E₀` to a fundamental domain for `principalNormOneSubgroup K` in `normOneIdeles K`, inheriting
relative compactness, nonempty interior, Borel measurability, disjoint tiling, and bijectivity
under `normOneQuotientMap K : normOneIdeles K →* IdeleClassGroup.normOne K`.

## Main definitions

* `NumberField.AdelicAnalysis.normOneIdeles`: the norm-one idele group `GL₁(𝔸_K)¹`.
* `NumberField.AdelicAnalysis.ideleProdEquiv`: topological group splitting
  `IdeleGroup (𝓞 K) K ≃ₜ* (InfiniteAdeleRing K)ˣ × (FiniteAdeleRing (𝓞 K) K)ˣ`.
* `NumberField.AdelicAnalysis.mkNormOneIdele`: open group embedding
  `infiniteNormOne K × integralUnits (𝓞 K) K →* normOneIdeles K`.
* `NumberField.AdelicAnalysis.principalNormOneEmbedding`,
  `NumberField.AdelicAnalysis.principalNormOneSubgroup`: diagonal embedding of `Kˣ` into
  `normOneIdeles K` and its image.
* `NumberField.AdelicAnalysis.ideleToClassGroup`,
  `NumberField.AdelicAnalysis.ideleNormOneToClassGroup`, `NumberField.AdelicAnalysis.classRep`:
  ideal class homomorphisms and normalized norm-one representatives.
* `NumberField.AdelicAnalysis.idelicBlock`, `NumberField.AdelicAnalysis.idelicDomainOf`: lifting
  of an archimedean set `E₀ ⊆ infiniteNormOne K` to `normOneIdeles K`.
* `NumberField.AdelicAnalysis.normOneQuotientMap`: quotient homomorphism
  `normOneIdeles K →* IdeleClassGroup.normOne K`.

## Main results

* `NumberField.AdelicAnalysis.isClosed_normOneIdeles`,
  `NumberField.AdelicAnalysis.instLocallyCompactSpaceNormOneIdeles`,
  `NumberField.AdelicAnalysis.isOpen_integralUnits`,
  `NumberField.AdelicAnalysis.isCompact_integralUnits`,
  `NumberField.AdelicAnalysis.isOpenEmbedding_mkNormOneIdele`: topological structure of
  `normOneIdeles K`, `integralUnits (𝓞 K) K`, and `mkNormOneIdele K`.
* `NumberField.AdelicAnalysis.exists_unit_of_toFiniteIdele_principal_mem_integralUnits`,
  `NumberField.AdelicAnalysis.principalNormOneEmbedding_unitMap`,
  `NumberField.AdelicAnalysis.ideleNormOneToClassGroup_surjective`,
  `NumberField.AdelicAnalysis.exists_fin_classRep`: global units and class representatives.
* `NumberField.AdelicAnalysis.isCompact_closure_idelicDomainOf`,
  `NumberField.AdelicAnalysis.nonempty_interior_idelicDomainOf`,
  `NumberField.AdelicAnalysis.existsUnique_principal_mul_mem_idelicDomainOf`,
  `NumberField.AdelicAnalysis.measurableSet_idelicDomainOf`,
  `NumberField.AdelicAnalysis.isFundamentalDomain_idelicDomainOf`,
  `NumberField.AdelicAnalysis.bijective_normOneQuotientMap_restrict_idelicDomainOf`: topological,
  tiling, measure-theoretic, and quotient-bijection properties of `idelicDomainOf E₀ g`.

## References

* J. W. S. Cassels and A. Fröhlich, eds., *Algebraic Number Theory*, Chapter II, §16.
* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §1.
* A. Weil, *Basic Number Theory*, Chapter IV, §§3–4.
-/

public section

noncomputable section

open IsDedekindDomain MeasureTheory NumberField NumberField.InfinitePlace Set Topology
open scoped NNReal

namespace NumberField.AdelicAnalysis

section NormOneAndSplitting

variable {K : Type*} [Field K] [NumberField K]

variable (K) in
/-- The norm-one idele group `GL₁(𝔸_K)¹ := ker | · |`, consisting of all ideles of norm one. -/
def normOneIdeles : Subgroup (IdeleGroup (𝓞 K) K) :=
  (TauCeti.GlobalNumberFields.ideleNorm (K := K)).ker

@[simp]
theorem mem_normOneIdeles_iff {x : IdeleGroup (𝓞 K) K} :
    x ∈ normOneIdeles K ↔ TauCeti.GlobalNumberFields.ideleNorm x = 1 :=
  MonoidHom.mem_ker

/-- The norm-one idele group is closed in `IdeleGroup (𝓞 K) K`. -/
theorem isClosed_normOneIdeles : IsClosed (normOneIdeles K : Set (IdeleGroup (𝓞 K) K)) :=
  isClosed_singleton.preimage TauCeti.GlobalNumberFields.continuous_ideleNorm

/-- The norm-one idele group is Hausdorff in the subspace topology. -/
instance instT2SpaceNormOneIdeles : T2Space (normOneIdeles K) :=
  let _ : T2Space (IdeleGroup (𝓞 K) K) := Units.isEmbedding_embedProduct.t2Space
  inferInstance

/-- The norm-one idele group is locally compact in the subspace topology. -/
instance instLocallyCompactSpaceNormOneIdeles : LocallyCompactSpace (normOneIdeles K) :=
  (isClosed_normOneIdeles (K := K)).isClosedEmbedding_subtypeVal.locallyCompactSpace

variable (K) in
/-- Topological group splitting of the idele group into its infinite and finite parts. -/
def ideleProdEquiv :
    IdeleGroup (𝓞 K) K ≃ₜ* (InfiniteAdeleRing K)ˣ × (FiniteAdeleRing (𝓞 K) K)ˣ :=
  ContinuousMulEquiv.prodUnits _ _

@[simp]
theorem ideleProdEquiv_apply_snd (x : IdeleGroup (𝓞 K) K) :
    (ideleProdEquiv K x).2 = IdeleGroup.toFiniteIdele (𝓞 K) K x := by
  apply Units.ext
  rw [IdeleGroup.coe_toFiniteIdele]
  rfl

@[simp]
theorem ideleProdEquiv_symm_apply (g : (InfiniteAdeleRing K)ˣ) (f : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    (ideleProdEquiv K).symm (g, f) =
      IdeleGroup.ofInfiniteIdele (𝓞 K) K g * IdeleGroup.ofFiniteIdele (𝓞 K) K f := by
  apply Units.ext
  rw [Units.val_mul, IdeleGroup.coe_ofInfiniteIdele, IdeleGroup.coe_ofFiniteIdele]
  exact Prod.ext
    (by change (g : InfiniteAdeleRing K) = (g : InfiniteAdeleRing K) * 1; rw [mul_one])
    (by change (f : FiniteAdeleRing (𝓞 K) K) = 1 * (f : FiniteAdeleRing (𝓞 K) K); rw [one_mul])

@[simp]
theorem ideleProdEquiv_ofInfiniteIdele (g : (InfiniteAdeleRing K)ˣ) :
    ideleProdEquiv K (IdeleGroup.ofInfiniteIdele (𝓞 K) K g) = (g, 1) := by
  rw [← mul_one (IdeleGroup.ofInfiniteIdele (𝓞 K) K g),
    ← map_one (IdeleGroup.ofFiniteIdele (𝓞 K) K), ← ideleProdEquiv_symm_apply,
    ContinuousMulEquiv.apply_symm_apply]

@[simp]
theorem ideleProdEquiv_ofFiniteIdele (f : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    ideleProdEquiv K (IdeleGroup.ofFiniteIdele (𝓞 K) K f) = (1, f) := by
  rw [← one_mul (IdeleGroup.ofFiniteIdele (𝓞 K) K f),
    ← map_one (IdeleGroup.ofInfiniteIdele (𝓞 K) K), ← ideleProdEquiv_symm_apply,
    ContinuousMulEquiv.apply_symm_apply]

/-- At each infinite place `w`, the local coordinate of the infinite part of an idele agrees with
`w.ideleInfiniteCoord`. -/
theorem infinitePlaceUnit_ideleProdEquiv_fst (w : InfinitePlace K) (x : IdeleGroup (𝓞 K) K) :
    infinitePlaceUnit w (ideleProdEquiv K x).1 = w.ideleInfiniteCoord x := by
  apply Units.ext
  rw [coe_infinitePlaceUnit, InfinitePlace.coe_ideleInfiniteCoord]
  rfl

private lemma mem_integralUnits_iff_embedProduct {f : (FiniteAdeleRing (𝓞 K) K)ˣ} :
    f ∈ FiniteAdeleRing.integralUnits (𝓞 K) K ↔
      (f : FiniteAdeleRing (𝓞 K) K) ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K ∧
      ((f⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) ∈
        FiniteAdeleRing.integralAdeles (𝓞 K) K := by
  rw [← FiniteAdeleRing.sIntegralUnits_empty,
    FiniteAdeleRing.mem_sIntegralUnits_iff_mem_sIntegralAdeles,
    FiniteAdeleRing.sIntegralAdeles_empty]

/-- The subgroup of everywhere-integral finite ideles is open in `(FiniteAdeleRing (𝓞 K) K)ˣ`. -/
theorem isOpen_integralUnits :
    IsOpen (FiniteAdeleRing.integralUnits (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K)ˣ) := by
  have hset : (FiniteAdeleRing.integralUnits (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K)ˣ) =
      (fun f : (FiniteAdeleRing (𝓞 K) K)ˣ ↦ (f : FiniteAdeleRing (𝓞 K) K)) ⁻¹'
        (FiniteAdeleRing.integralAdeles (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K)) ∩
      (fun f : (FiniteAdeleRing (𝓞 K) K)ˣ ↦
        ((f⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K)) ⁻¹'
        (FiniteAdeleRing.integralAdeles (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K)) :=
    Set.ext fun _ ↦ mem_integralUnits_iff_embedProduct
  rw [hset]
  exact ((FiniteAdeleRing.isOpen_integralAdeles (𝓞 K) K).preimage Units.continuous_val).inter
    ((FiniteAdeleRing.isOpen_integralAdeles (𝓞 K) K).preimage Units.continuous_coe_inv)

/-- The subgroup of everywhere-integral finite ideles is compact in
`(FiniteAdeleRing (𝓞 K) K)ˣ`. -/
theorem isCompact_integralUnits :
    IsCompact (FiniteAdeleRing.integralUnits (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K)ˣ) := by
  let O : Set (FiniteAdeleRing (𝓞 K) K) := FiniteAdeleRing.integralAdeles (𝓞 K) K
  have hO : IsCompact O := FiniteAdeleRing.isCompact_integralAdeles
  have hset : (FiniteAdeleRing.integralUnits (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K)ˣ) =
      Units.embedProduct (FiniteAdeleRing (𝓞 K) K) ⁻¹'
        (O ×ˢ (MulOpposite.opHomeomorph.symm ⁻¹' O)) :=
    Set.ext fun _ ↦ mem_integralUnits_iff_embedProduct
  rw [hset]
  exact Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (hO.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr hO))

/-- The group of everywhere-integral finite ideles is a compact space. -/
scoped instance instCompactSpaceIntegralUnits :
    CompactSpace (FiniteAdeleRing.integralUnits (𝓞 K) K) :=
  isCompact_iff_compactSpace.mp (isCompact_integralUnits (K := K))

/-- Multiplying an infinite idele by an everywhere-integral finite idele preserves the archimedean
idele norm. -/
theorem ideleNorm_ofInfiniteIdele_mul_ofFiniteIdele_of_mem_integralUnits
    (g : (InfiniteAdeleRing K)ˣ) {f : (FiniteAdeleRing (𝓞 K) K)ˣ}
    (hf : f ∈ FiniteAdeleRing.integralUnits (𝓞 K) K) :
    TauCeti.GlobalNumberFields.ideleNorm
        (IdeleGroup.ofInfiniteIdele (𝓞 K) K g * IdeleGroup.ofFiniteIdele (𝓞 K) K f) =
      infiniteNorm K g := by
  set z : IdeleGroup (𝓞 K) K :=
    IdeleGroup.ofInfiniteIdele (𝓞 K) K g * IdeleGroup.ofFiniteIdele (𝓞 K) K f
  have hzf : IdeleGroup.toFiniteIdele (𝓞 K) K z ∈ FiniteAdeleRing.integralUnits (𝓞 K) K := by
    simpa [z] using hf
  have hfst : (z : AdeleRing (𝓞 K) K).1 = (g : InfiniteAdeleRing K) := by simp [z]
  apply Units.ext
  apply NNReal.eq
  rw [← TauCeti.GlobalNumberFields.mixedEmbedding_norm_eq_ideleNorm hzf, hfst,
    InfiniteAdeleRing.ringEquiv_mixedSpace_apply,
    InfiniteAdeleRing.mixedEmbedding_norm_ringEquiv_mixedSpace, coe_infiniteNorm_eq_norm]

variable (K) in
/-- Group homomorphism embedding `GL₁(𝔸_{K, ∞})¹ × ∏_v 𝒪_vˣ` into the norm-one idele group
`GL₁(𝔸_K)¹`. -/
def mkNormOneIdele :
    infiniteNormOne K × FiniteAdeleRing.integralUnits (𝓞 K) K →* normOneIdeles K where
  toFun p :=
    ⟨IdeleGroup.ofInfiniteIdele (𝓞 K) K p.1.1 * IdeleGroup.ofFiniteIdele (𝓞 K) K p.2.1, by
      rw [mem_normOneIdeles_iff,
        ideleNorm_ofInfiniteIdele_mul_ofFiniteIdele_of_mem_integralUnits p.1.1 p.2.2,
        mem_infiniteNormOne_iff.mp p.1.2]⟩
  map_one' := by ext1; simp
  map_mul' p q := by
    ext1
    simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul, map_mul]
    ac_rfl

@[simp]
theorem coe_mkNormOneIdele (p : infiniteNormOne K × FiniteAdeleRing.integralUnits (𝓞 K) K) :
    (mkNormOneIdele K p : IdeleGroup (𝓞 K) K) =
      IdeleGroup.ofInfiniteIdele (𝓞 K) K p.1.1 * IdeleGroup.ofFiniteIdele (𝓞 K) K p.2.1 :=
  (rfl)

/-- Applying `ideleProdEquiv K` to `mkNormOneIdele K p` recovers the pair of underlying units. -/
theorem ideleProdEquiv_mkNormOneIdele
    (p : infiniteNormOne K × FiniteAdeleRing.integralUnits (𝓞 K) K) :
    ideleProdEquiv K (mkNormOneIdele K p) = (p.1.1, p.2.1) := by
  simp

/-- The finite component of `mkNormOneIdele K p` is `p.2`. -/
theorem toFiniteIdele_mkNormOneIdele
    (p : infiniteNormOne K × FiniteAdeleRing.integralUnits (𝓞 K) K) :
    IdeleGroup.toFiniteIdele (𝓞 K) K (mkNormOneIdele K p) = p.2.1 := by
  simp

@[continuity, fun_prop]
theorem continuous_mkNormOneIdele : Continuous (mkNormOneIdele K) :=
  (((ideleProdEquiv K).symm.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).congr
    fun p ↦ ideleProdEquiv_symm_apply p.1.1 p.2.1).subtype_mk _

/-- The homomorphism `mkNormOneIdele K` is injective. -/
theorem mkNormOneIdele_injective : Function.Injective (mkNormOneIdele K) := by
  intro p q h
  have hprod : (p.1.1, p.2.1) = (q.1.1, q.2.1) := by
    simpa only [ideleProdEquiv_mkNormOneIdele] using
      congrArg (fun x : normOneIdeles K ↦ ideleProdEquiv K x.1) h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hprod)) (Subtype.ext (congrArg Prod.snd hprod))

/-- A norm-one idele lies in the range of `mkNormOneIdele K` if and only if its finite part is an
everywhere-integral unit. -/
theorem mem_range_mkNormOneIdele_iff {x : normOneIdeles K} :
    x ∈ Set.range (mkNormOneIdele K) ↔
      IdeleGroup.toFiniteIdele (𝓞 K) K x.1 ∈ FiniteAdeleRing.integralUnits (𝓞 K) K := by
  constructor
  · rintro ⟨p, rfl⟩
    rw [toFiniteIdele_mkNormOneIdele]
    exact p.2.2
  · intro hx
    set g : (InfiniteAdeleRing K)ˣ := (ideleProdEquiv K x.1).1
    set f : (FiniteAdeleRing (𝓞 K) K)ˣ := IdeleGroup.toFiniteIdele (𝓞 K) K x.1
    have hsplit : IdeleGroup.ofInfiniteIdele (𝓞 K) K g * IdeleGroup.ofFiniteIdele (𝓞 K) K f =
        x.1 := by
      rw [← ideleProdEquiv_symm_apply,
        show (g, f) = ideleProdEquiv K x.1 from Prod.ext rfl (ideleProdEquiv_apply_snd x.1).symm,
        (ideleProdEquiv K).symm_apply_apply]
    have hg : g ∈ infiniteNormOne K := by
      rw [mem_infiniteNormOne_iff,
        ← ideleNorm_ofInfiniteIdele_mul_ofFiniteIdele_of_mem_integralUnits g hx, hsplit]
      exact mem_normOneIdeles_iff.mp x.2
    exact ⟨(⟨g, hg⟩, ⟨f, hx⟩), Subtype.ext hsplit⟩

/-- `mkNormOneIdele K` is an open topological embedding of `GL₁(𝔸_{K, ∞})¹ × ∏_v 𝒪_vˣ` into
`GL₁(𝔸_K)¹`. -/
theorem isOpenEmbedding_mkNormOneIdele : Topology.IsOpenEmbedding (mkNormOneIdele K) := by
  have hcomp : ((Subtype.val : normOneIdeles K → IdeleGroup (𝓞 K) K) ∘ mkNormOneIdele K) =
      (ideleProdEquiv K).symm ∘
        Prod.map (Subtype.val : infiniteNormOne K → (InfiniteAdeleRing K)ˣ)
          (Subtype.val : FiniteAdeleRing.integralUnits (𝓞 K) K → (FiniteAdeleRing (𝓞 K) K)ˣ) :=
    funext fun ⟨g, f⟩ ↦ by simp
  have hemb : Topology.IsEmbedding (mkNormOneIdele K) :=
    (Topology.IsEmbedding.of_comp_iff Topology.IsEmbedding.subtypeVal).mp <| hcomp ▸
      (ideleProdEquiv K).symm.toHomeomorph.isEmbedding.comp
        (Topology.IsEmbedding.subtypeVal.prodMap Topology.IsEmbedding.subtypeVal)
  have htoFin : Continuous fun x : normOneIdeles K ↦ IdeleGroup.toFiniteIdele (𝓞 K) K x.1 :=
    (continuous_snd.comp ((ideleProdEquiv K).continuous.comp continuous_subtype_val)).congr
      fun x ↦ ideleProdEquiv_apply_snd x.1
  have hopen : IsOpen (Set.range (mkNormOneIdele K)) := by
    have hset : Set.range (mkNormOneIdele K) =
        (fun x : normOneIdeles K ↦ IdeleGroup.toFiniteIdele (𝓞 K) K x.1) ⁻¹'
          (FiniteAdeleRing.integralUnits (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K)ˣ) :=
      Set.ext fun _ ↦ mem_range_mkNormOneIdele_iff
    rw [hset]
    exact (isOpen_integralUnits (K := K)).preimage htoFin
  exact ⟨hemb, hopen⟩

end NormOneAndSplitting

section PrincipalNormOne

variable {K : Type*} [Field K] [NumberField K]

variable (K) in
/-- Diagonal embedding of `Kˣ` into the norm-one idele group `normOneIdeles K`. -/
def principalNormOneEmbedding : Kˣ →* normOneIdeles K :=
  (IdeleGroup.unitEmbedding (𝓞 K) K).codRestrict (normOneIdeles K)
    TauCeti.GlobalNumberFields.ideleNorm_unitEmbedding

@[simp]
theorem coe_principalNormOneEmbedding (ξ : Kˣ) :
    (principalNormOneEmbedding K ξ : IdeleGroup (𝓞 K) K) =
      IdeleGroup.unitEmbedding (𝓞 K) K ξ :=
  (rfl)

/-- The diagonal embedding of `Kˣ` into `normOneIdeles K` is injective. -/
theorem principalNormOneEmbedding_injective : Function.Injective (principalNormOneEmbedding K) := by
  intro ξ₁ ξ₂ h
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hw := congrArg (fun x : normOneIdeles K ↦ (w.ideleInfiniteCoord x.1 : w.Completion)) h
  simp only [coe_principalNormOneEmbedding, InfinitePlace.ideleInfiniteCoord_unitEmbedding,
    Units.coe_map, MonoidHom.coe_ofClass, RingHom.toMonoidHom_eq_coe] at hw
  exact Units.ext ((algebraMap K w.Completion).injective hw)

variable (K) in
/-- The subgroup of principal norm-one ideles in `normOneIdeles K`. -/
def principalNormOneSubgroup : Subgroup (normOneIdeles K) :=
  (principalNormOneEmbedding K).range

@[simp]
theorem mem_principalNormOneSubgroup_iff {x : normOneIdeles K} :
    x ∈ principalNormOneSubgroup K ↔ ∃ ξ : Kˣ, principalNormOneEmbedding K ξ = x :=
  Iff.rfl

/-- If the finite component of a principal idele is an everywhere-integral unit, then it arises
from a global unit of `𝓞 K`. -/
theorem exists_unit_of_toFiniteIdele_principal_mem_integralUnits {ξ : Kˣ}
    (hξ : IdeleGroup.toFiniteIdele (𝓞 K) K (IdeleGroup.unitEmbedding (𝓞 K) K ξ) ∈
      FiniteAdeleRing.integralUnits (𝓞 K) K) :
    ∃ u : (𝓞 K)ˣ, Units.map (algebraMap (𝓞 K) K).toMonoidHom u = ξ := by
  rw [IdeleGroup.toFiniteIdele_unitEmbedding] at hξ
  obtain ⟨h1, h2⟩ := mem_integralUnits_iff_embedProduct.mp hξ
  have hcoe (η : Kˣ) :
      (FiniteAdeleRing.unitEmbedding (𝓞 K) K η : FiniteAdeleRing (𝓞 K) K) =
        algebraMap K (FiniteAdeleRing (𝓞 K) K) (η : K) :=
    FiniteAdeleRing.ext K fun v ↦ by
      rw [FiniteAdeleRing.unitEmbedding_apply, FiniteAdeleRing.algebraMap_apply]
  obtain ⟨a, ha⟩ := (FiniteAdeleRing.algebraMap_mem_integralAdeles_iff (R := 𝓞 K) (ξ : K)).mp
    (hcoe ξ ▸ h1)
  obtain ⟨b, hb⟩ :=
    (FiniteAdeleRing.algebraMap_mem_integralAdeles_iff (R := 𝓞 K) ((ξ⁻¹ : Kˣ) : K)).mp
      (by rw [← hcoe ξ⁻¹, map_inv]; exact h2)
  have hab : a * b = 1 :=
    IsFractionRing.injective (𝓞 K) K (by rw [map_mul, ha, hb, map_one]; exact Units.mul_inv ξ)
  exact ⟨⟨a, b, hab, mul_comm a b ▸ hab⟩, Units.ext (by simpa using ha)⟩

/-- On a global unit `u : (𝓞 K)ˣ`, the principal norm-one idele embedding agrees with
`mkNormOneIdele K` applied to the infinite and finite unit embeddings of `u`. -/
theorem principalNormOneEmbedding_unitMap (u : (𝓞 K)ˣ) :
    principalNormOneEmbedding K (Units.map (algebraMap (𝓞 K) K).toMonoidHom u) =
      mkNormOneIdele K
        (unitToInfiniteNormOne K u,
          ⟨FiniteAdeleRing.unitEmbedding (𝓞 K) K (Units.map (algebraMap (𝓞 K) K).toMonoidHom u),
            FiniteAdeleRing.unitEmbedding_map_algebraMap_mem_integralUnits u⟩) := by
  apply Subtype.ext
  apply (ideleProdEquiv K).injective
  rw [ideleProdEquiv_mkNormOneIdele]
  refine Prod.ext (infiniteAdeleUnits_ext fun w ↦ Units.ext ?_) ?_
  · rw [infinitePlaceUnit_ideleProdEquiv_fst, coe_principalNormOneEmbedding,
      InfinitePlace.ideleInfiniteCoord_unitEmbedding, coe_unitToInfiniteNormOne,
      coe_infinitePlaceUnit_unitToInfiniteAdele]
    rfl
  · rw [ideleProdEquiv_apply_snd, coe_principalNormOneEmbedding,
      IdeleGroup.toFiniteIdele_unitEmbedding]

end PrincipalNormOne

section ClassGroupReps

variable {K : Type*} [Field K] [NumberField K]

variable (K) in
/-- Homomorphism sending an idele to the ideal class of its finite component. -/
def ideleToClassGroup : IdeleGroup (𝓞 K) K →* ClassGroup (𝓞 K) :=
  (FiniteAdeleRing.toClassGroup (𝓞 K) K).comp (IdeleGroup.toFiniteIdele (𝓞 K) K)

@[simp]
theorem ideleToClassGroup_apply (x : IdeleGroup (𝓞 K) K) :
    ideleToClassGroup K x =
      FiniteAdeleRing.toClassGroup (𝓞 K) K (IdeleGroup.toFiniteIdele (𝓞 K) K x) :=
  (rfl)

variable (K) in
/-- Homomorphism sending a norm-one idele to the ideal class of its finite component. -/
def ideleNormOneToClassGroup : normOneIdeles K →* ClassGroup (𝓞 K) :=
  (ideleToClassGroup K).comp (normOneIdeles K).subtype

/-- Evaluating `ideleNormOneToClassGroup K` on a norm-one idele gives the ideal class of its
finite component. -/
theorem ideleNormOneToClassGroup_apply (x : normOneIdeles K) :
    ideleNormOneToClassGroup K x =
      FiniteAdeleRing.toClassGroup (𝓞 K) K (IdeleGroup.toFiniteIdele (𝓞 K) K x.1) :=
  (rfl)

/-- Every ideal class of `𝓞 K` is represented by a norm-one idele. -/
theorem ideleNormOneToClassGroup_surjective :
    Function.Surjective (ideleNormOneToClassGroup K) := by
  intro c
  obtain ⟨b, hb1, hbc⟩ := ClassGroup.exists_ideleNorm_eq_one_and_toClassGroup_eq c
  exact ⟨⟨b, mem_normOneIdeles_iff.mpr hb1⟩, hbc⟩

@[simp]
theorem ideleNormOneToClassGroup_principalNormOneEmbedding (ξ : Kˣ) :
    ideleNormOneToClassGroup K (principalNormOneEmbedding K ξ) = 1 := by
  rw [ideleNormOneToClassGroup_apply, coe_principalNormOneEmbedding,
    IdeleGroup.toFiniteIdele_unitEmbedding, FiniteAdeleRing.toClassGroup_apply,
    FiniteAdeleRing.toFractionalIdeal_unitEmbedding, ClassGroup.mk_toPrincipalIdeal]

@[simp]
theorem ideleNormOneToClassGroup_mkNormOneIdele
    (p : infiniteNormOne K × FiniteAdeleRing.integralUnits (𝓞 K) K) :
    ideleNormOneToClassGroup K (mkNormOneIdele K p) = 1 := by
  rw [ideleNormOneToClassGroup_apply, toFiniteIdele_mkNormOneIdele, ← MonoidHom.mem_ker,
    FiniteAdeleRing.ker_toClassGroup]
  exact Subgroup.mem_sup_left p.2.2

variable (K) in
/-- A chosen norm-one idele representative of each ideal class in `ClassGroup (𝓞 K)`, normalized
so that `classRep K 1 = 1`. -/
def classRep (c : ClassGroup (𝓞 K)) : normOneIdeles K :=
  let := Classical.decEq (ClassGroup (𝓞 K))
  if c = 1 then 1 else Classical.choose (ideleNormOneToClassGroup_surjective (K := K) c)

@[simp]
theorem classRep_one : classRep K 1 = 1 := by
  let := Classical.decEq (ClassGroup (𝓞 K))
  change (if (1 : ClassGroup (𝓞 K)) = 1 then 1 else _) = 1
  simp

@[simp]
theorem ideleNormOneToClassGroup_classRep (c : ClassGroup (𝓞 K)) :
    ideleNormOneToClassGroup K (classRep K c) = c := by
  let := Classical.decEq (ClassGroup (𝓞 K))
  change ideleNormOneToClassGroup K
      (if c = 1 then 1 else Classical.choose (ideleNormOneToClassGroup_surjective (K := K) c)) = c
  split_ifs with hc
  · rw [hc, map_one]
  · exact Classical.choose_spec (ideleNormOneToClassGroup_surjective (K := K) c)

variable (K) in
/-- Existence of `NumberField.classNumber K` norm-one ideles representing every ideal class
bijectively, with the initial representative equal to `1`. -/
theorem exists_fin_classRep :
    ∃ g : Fin (NumberField.classNumber K) → normOneIdeles K,
      g ⟨0, NumberField.classNumber_pos K⟩ = 1 ∧
      Function.Bijective (fun i ↦ ideleNormOneToClassGroup K (g i)) := by
  classical
  let e₀ : Fin (NumberField.classNumber K) ≃ ClassGroup (𝓞 K) :=
    (Fintype.equivFin (ClassGroup (𝓞 K))).symm
  let i₀ : Fin (NumberField.classNumber K) := ⟨0, NumberField.classNumber_pos K⟩
  let e : Fin (NumberField.classNumber K) ≃ ClassGroup (𝓞 K) :=
    (Equiv.swap i₀ (e₀.symm 1)).trans e₀
  refine ⟨fun i ↦ classRep K (e i), ?_, ?_⟩
  · dsimp only
    rw [show e ⟨0, NumberField.classNumber_pos K⟩ = 1 from by change e i₀ = 1; simp [e],
      classRep_one]
  · have hcomp : (fun i ↦ ideleNormOneToClassGroup K (classRep K (e i))) = e :=
      funext fun i ↦ ideleNormOneToClassGroup_classRep (e i)
    rw [hcomp]
    exact e.bijective

end ClassGroupReps

section IdelicDomainLifting

variable {K : Type*} [Field K] [NumberField K]

/-- The norm-one idelic block `mkNormOneIdele K '' (E₀ ×ˢ Set.univ)` above an archimedean subset
`E₀ ⊆ infiniteNormOne K`. -/
def idelicBlock (E₀ : Set (infiniteNormOne K)) : Set (normOneIdeles K) :=
  mkNormOneIdele K '' (E₀ ×ˢ Set.univ)

/-- Membership criterion for `idelicBlock E₀`. -/
theorem mem_idelicBlock_iff {E₀ : Set (infiniteNormOne K)} {x : normOneIdeles K} :
    x ∈ idelicBlock E₀ ↔
      ∃ (a : infiniteNormOne K) (f : FiniteAdeleRing.integralUnits (𝓞 K) K),
        a ∈ E₀ ∧ mkNormOneIdele K (a, f) = x := by
  constructor
  · rintro ⟨⟨a, f⟩, ⟨ha, -⟩, rfl⟩
    exact ⟨a, f, ha, rfl⟩
  · rintro ⟨a, f, ha, rfl⟩
    exact ⟨(a, f), ⟨ha, Set.mem_univ _⟩, rfl⟩

@[simp]
theorem mkNormOneIdele_mem_idelicBlock_iff {E₀ : Set (infiniteNormOne K)}
    (a : infiniteNormOne K) (f : FiniteAdeleRing.integralUnits (𝓞 K) K) :
    mkNormOneIdele K (a, f) ∈ idelicBlock E₀ ↔ a ∈ E₀ := by
  constructor
  · rintro ⟨⟨a', f'⟩, ⟨ha', -⟩, h⟩
    have ha : a' = a := congrArg Prod.fst (mkNormOneIdele_injective h)
    exact ha ▸ ha'
  · exact fun ha ↦ ⟨(a, f), ⟨ha, Set.mem_univ _⟩, rfl⟩

/-- The idelic domain obtained by taking the union of class-representative translates of
`idelicBlock E₀`. -/
def idelicDomainOf (E₀ : Set (infiniteNormOne K)) (g : ClassGroup (𝓞 K) → normOneIdeles K) :
    Set (normOneIdeles K) :=
  ⋃ c : ClassGroup (𝓞 K), (g c * ·) '' idelicBlock E₀

/-- Membership criterion for `idelicDomainOf E₀ g`. -/
theorem mem_idelicDomainOf_iff {E₀ : Set (infiniteNormOne K)}
    {g : ClassGroup (𝓞 K) → normOneIdeles K} {x : normOneIdeles K} :
    x ∈ idelicDomainOf E₀ g ↔ ∃ c : ClassGroup (𝓞 K), ∃ y ∈ idelicBlock E₀, g c * y = x := by
  simp only [idelicDomainOf, Set.mem_iUnion, Set.mem_image]

/-- If `1 ∈ E₀`, then `1` belongs to `idelicBlock E₀`. -/
theorem one_mem_idelicBlock {E₀ : Set (infiniteNormOne K)} (h1 : (1 : infiniteNormOne K) ∈ E₀) :
    (1 : normOneIdeles K) ∈ idelicBlock E₀ :=
  ⟨(1, 1), ⟨h1, Set.mem_univ _⟩, map_one (mkNormOneIdele K)⟩

/-- If `1 ∈ E₀` and `g 1 = 1`, then `1` belongs to `idelicDomainOf E₀ g`. -/
theorem one_mem_idelicDomainOf {E₀ : Set (infiniteNormOne K)}
    {g : ClassGroup (𝓞 K) → normOneIdeles K} (h1 : (1 : infiniteNormOne K) ∈ E₀) (hg1 : g 1 = 1) :
    (1 : normOneIdeles K) ∈ idelicDomainOf E₀ g :=
  mem_idelicDomainOf_iff.mpr ⟨1, 1, one_mem_idelicBlock h1, by rw [hg1, mul_one]⟩

/-- If `E₀` is relatively compact in `infiniteNormOne K`, then `idelicBlock E₀` is relatively
compact in `normOneIdeles K`. -/
theorem isCompact_closure_idelicBlock {E₀ : Set (infiniteNormOne K)}
    (hE₀ : IsCompact (closure E₀)) :
    IsCompact (closure (idelicBlock E₀)) := by
  have hcomp : IsCompact (mkNormOneIdele K '' (closure E₀ ×ˢ Set.univ)) :=
    (hE₀.prod isCompact_univ).image (continuous_mkNormOneIdele (K := K))
  exact hcomp.of_isClosed_subset isClosed_closure
    (closure_minimal (Set.image_mono (Set.prod_mono subset_closure Subset.rfl)) hcomp.isClosed)

/-- If `E₀` is relatively compact in `infiniteNormOne K`, then `idelicDomainOf E₀ g` is
relatively compact in `normOneIdeles K`. -/
theorem isCompact_closure_idelicDomainOf {E₀ : Set (infiniteNormOne K)}
    (g : ClassGroup (𝓞 K) → normOneIdeles K) (hE₀ : IsCompact (closure E₀)) :
    IsCompact (closure (idelicDomainOf E₀ g)) := by
  have hcomp : IsCompact (⋃ c : ClassGroup (𝓞 K), (g c * ·) '' closure (idelicBlock E₀)) :=
    isCompact_iUnion fun c ↦
      (isCompact_closure_idelicBlock hE₀).image (continuous_const.mul continuous_id)
  exact hcomp.of_isClosed_subset isClosed_closure
    (closure_minimal (Set.iUnion_mono fun _ ↦ Set.image_mono subset_closure) hcomp.isClosed)

/-- If `E₀` is relatively compact in `infiniteNormOne K`, then the image of `idelicDomainOf E₀ g`
in `IdeleGroup (𝓞 K) K` is relatively compact. -/
theorem isCompact_closure_coe_idelicDomainOf {E₀ : Set (infiniteNormOne K)}
    (g : ClassGroup (𝓞 K) → normOneIdeles K) (hE₀ : IsCompact (closure E₀)) :
    IsCompact (closure ((Subtype.val : normOneIdeles K → IdeleGroup (𝓞 K) K) ''
      idelicDomainOf E₀ g)) := by
  let _ : T2Space (IdeleGroup (𝓞 K) K) := Units.isEmbedding_embedProduct.t2Space
  have hcomp : IsCompact ((Subtype.val : normOneIdeles K → IdeleGroup (𝓞 K) K) ''
      closure (idelicDomainOf E₀ g)) :=
    (isCompact_closure_idelicDomainOf g hE₀).image continuous_subtype_val
  exact hcomp.of_isClosed_subset isClosed_closure
    (closure_minimal (Set.image_mono subset_closure) hcomp.isClosed)

/-- If `E₀` has nonempty interior in `infiniteNormOne K`, then `idelicBlock E₀` has nonempty
interior in `normOneIdeles K`. -/
theorem nonempty_interior_idelicBlock {E₀ : Set (infiniteNormOne K)}
    (hE₀ : (interior E₀).Nonempty) :
    (interior (idelicBlock E₀)).Nonempty := by
  obtain ⟨a, ha⟩ := hE₀
  have hU_open : IsOpen (mkNormOneIdele K '' (interior E₀ ×ˢ Set.univ)) :=
    (isOpenEmbedding_mkNormOneIdele (K := K)).isOpenMap _ (isOpen_interior.prod isOpen_univ)
  have hU_sub : mkNormOneIdele K '' (interior E₀ ×ˢ Set.univ) ⊆ idelicBlock E₀ :=
    Set.image_mono (Set.prod_mono interior_subset Subset.rfl)
  exact ⟨mkNormOneIdele K (a, 1), interior_maximal hU_sub hU_open ⟨(a, 1), ⟨ha, trivial⟩, rfl⟩⟩

/-- If `E₀` has nonempty interior in `infiniteNormOne K`, then `idelicDomainOf E₀ g` has nonempty
interior in `normOneIdeles K`. -/
theorem nonempty_interior_idelicDomainOf {E₀ : Set (infiniteNormOne K)}
    (g : ClassGroup (𝓞 K) → normOneIdeles K) (hE₀ : (interior E₀).Nonempty) :
    (interior (idelicDomainOf E₀ g)).Nonempty := by
  obtain ⟨x, hx⟩ := nonempty_interior_idelicBlock hE₀
  have hU_open : IsOpen ((g 1 * ·) '' interior (idelicBlock E₀)) :=
    (Homeomorph.mulLeft (g 1)).isOpenMap _ isOpen_interior
  have hU_sub : (g 1 * ·) '' interior (idelicBlock E₀) ⊆ idelicDomainOf E₀ g :=
    (Set.image_mono interior_subset).trans
      (Set.subset_iUnion (fun c : ClassGroup (𝓞 K) ↦ (g c * ·) '' idelicBlock E₀) 1)
  exact ⟨g 1 * x, interior_maximal hU_sub hU_open ⟨x, hx, rfl⟩⟩

private lemma exists_principal_mul_mem_idelicDomainOf
    {E₀ : Set (infiniteNormOne K)} {g : ClassGroup (𝓞 K) → normOneIdeles K}
    (hE₀ : ∀ a : infiniteNormOne K, ∃ u : (𝓞 K)ˣ, unitToInfiniteNormOne K u * a ∈ E₀)
    (hg : ∀ c : ClassGroup (𝓞 K), ideleNormOneToClassGroup K (g c) = c)
    (x : normOneIdeles K) :
    ∃ ξ : principalNormOneSubgroup K, (ξ : normOneIdeles K) * x ∈ idelicDomainOf E₀ g := by
  set c : ClassGroup (𝓞 K) := ideleNormOneToClassGroup K x
  set z : normOneIdeles K := (g c)⁻¹ * x
  have hz_ker : IdeleGroup.toFiniteIdele (𝓞 K) K z.1 ∈
      FiniteAdeleRing.integralUnits (𝓞 K) K ⊔ (FiniteAdeleRing.unitEmbedding (𝓞 K) K).range := by
    rw [← FiniteAdeleRing.ker_toClassGroup, MonoidHom.mem_ker, ← ideleNormOneToClassGroup_apply,
      map_mul, map_inv, hg c, inv_mul_cancel]
  obtain ⟨f₀, hf₀, _, ⟨α₀, rfl⟩, hα₀⟩ := Subgroup.mem_sup.mp hz_ker
  set y₀ : normOneIdeles K := principalNormOneEmbedding K α₀⁻¹ * z
  have hy₀_fin : IdeleGroup.toFiniteIdele (𝓞 K) K y₀.1 ∈
      FiniteAdeleRing.integralUnits (𝓞 K) K := by
    have hmul : IdeleGroup.toFiniteIdele (𝓞 K) K y₀.1 = f₀ := by
      rw [Subgroup.coe_mul, map_mul, coe_principalNormOneEmbedding,
        IdeleGroup.toFiniteIdele_unitEmbedding, map_inv, ← hα₀,
        mul_left_comm, inv_mul_cancel, mul_one]
    rwa [hmul]
  obtain ⟨⟨a, f⟩, haf⟩ := mem_range_mkNormOneIdele_iff.mpr hy₀_fin
  obtain ⟨u, hu⟩ := hE₀ a
  set α : Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom u * α₀⁻¹
  refine ⟨⟨principalNormOneEmbedding K α, ⟨α, rfl⟩⟩, mem_idelicDomainOf_iff.mpr ⟨c,
    principalNormOneEmbedding K (Units.map (algebraMap (𝓞 K) K).toMonoidHom u) *
      mkNormOneIdele K (a, f), ?_, ?_⟩⟩
  · rw [principalNormOneEmbedding_unitMap u, ← map_mul]
    exact (mkNormOneIdele_mem_idelicBlock_iff _ _).mpr hu
  · have hy₀_eq : principalNormOneEmbedding K α₀⁻¹ * x = g c * mkNormOneIdele K (a, f) := by
      rw [haf]
      simp only [y₀, z]
      rw [mul_left_comm (g c), mul_inv_cancel_left]
    rw [mul_left_comm, ← hy₀_eq, ← mul_assoc, ← map_mul]

/-- Every norm-one idele admits a unique principal translate lying in `idelicDomainOf E₀ g`,
whenever `E₀` is an exact set of `(𝓞 K)ˣ`-coset representatives in `infiniteNormOne K` and `g`
selects a norm-one representative for every ideal class. -/
theorem existsUnique_principal_mul_mem_idelicDomainOf
    {E₀ : Set (infiniteNormOne K)} {g : ClassGroup (𝓞 K) → normOneIdeles K}
    (hE₀ : ∀ a : infiniteNormOne K, ∃! u : (𝓞 K)ˣ, unitToInfiniteNormOne K u * a ∈ E₀)
    (hg : ∀ c : ClassGroup (𝓞 K), ideleNormOneToClassGroup K (g c) = c)
    (x : normOneIdeles K) :
    ∃! ξ : principalNormOneSubgroup K, (ξ : normOneIdeles K) * x ∈ idelicDomainOf E₀ g := by
  obtain ⟨ξ₁, hξ₁⟩ := exists_principal_mul_mem_idelicDomainOf (fun a ↦ (hE₀ a).exists) hg x
  refine ⟨ξ₁, hξ₁, fun ξ₂ hξ₂ ↦ ?_⟩
  obtain ⟨α₁, hα₁⟩ := ξ₁.2
  obtain ⟨α₂, hα₂⟩ := ξ₂.2
  obtain ⟨c₁, _, hy₁, h₁⟩ := mem_idelicDomainOf_iff.mp hξ₁
  obtain ⟨c₂, _, hy₂, h₂⟩ := mem_idelicDomainOf_iff.mp hξ₂
  obtain ⟨a₁, f₁, ha₁, rfl⟩ := mem_idelicBlock_iff.mp hy₁
  obtain ⟨a₂, f₂, ha₂, rfl⟩ := mem_idelicBlock_iff.mp hy₂
  have hc₁ : c₁ = ideleNormOneToClassGroup K x := by
    have h := congrArg (ideleNormOneToClassGroup K) h₁
    simp only [← hα₁, map_mul, hg, ideleNormOneToClassGroup_mkNormOneIdele, mul_one,
      ideleNormOneToClassGroup_principalNormOneEmbedding, one_mul] at h
    exact h
  have hc₂ : c₂ = ideleNormOneToClassGroup K x := by
    have h := congrArg (ideleNormOneToClassGroup K) h₂
    simp only [← hα₂, map_mul, hg, ideleNormOneToClassGroup_mkNormOneIdele, mul_one,
      ideleNormOneToClassGroup_principalNormOneEmbedding, one_mul] at h
    exact h
  have hceq : c₁ = c₂ := hc₁.trans hc₂.symm
  subst hceq
  set β : Kˣ := α₂ * α₁⁻¹
  have hβ_eq : principalNormOneEmbedding K β * mkNormOneIdele K (a₁, f₁) =
      mkNormOneIdele K (a₂, f₂) := by
    apply mul_left_cancel (a := g c₁)
    calc
      g c₁ * (principalNormOneEmbedding K β * mkNormOneIdele K (a₁, f₁))
        = principalNormOneEmbedding K β * (principalNormOneEmbedding K α₁ * x) := by
          rw [mul_left_comm, h₁, ← hα₁]
      _ = g c₁ * mkNormOneIdele K (a₂, f₂) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel_right, hα₂, ← h₂]
  have hβ_fin : IdeleGroup.toFiniteIdele (𝓞 K) K (IdeleGroup.unitEmbedding (𝓞 K) K β) ∈
      FiniteAdeleRing.integralUnits (𝓞 K) K := by
    have h := congrArg (fun t : normOneIdeles K ↦ IdeleGroup.toFiniteIdele (𝓞 K) K t.1) hβ_eq
    simp only [Subgroup.coe_mul, map_mul, coe_principalNormOneEmbedding,
      toFiniteIdele_mkNormOneIdele] at h
    rw [eq_mul_inv_of_mul_eq h]
    exact mul_mem f₂.2 (inv_mem f₁.2)
  obtain ⟨v, hv⟩ := exists_unit_of_toFiniteIdele_principal_mem_integralUnits hβ_fin
  have hmul_a : unitToInfiniteNormOne K v * a₁ = a₂ := by
    have hmk : mkNormOneIdele K
        (unitToInfiniteNormOne K v * a₁,
          ⟨FiniteAdeleRing.unitEmbedding (𝓞 K) K (Units.map (algebraMap (𝓞 K) K).toMonoidHom v),
            FiniteAdeleRing.unitEmbedding_map_algebraMap_mem_integralUnits v⟩ * f₁) =
        mkNormOneIdele K (a₂, f₂) := by
      rw [← hβ_eq, ← hv, principalNormOneEmbedding_unitMap v, ← map_mul]
      rfl
    exact congrArg Prod.fst (mkNormOneIdele_injective hmk)
  have hv_one : v = 1 :=
    (hE₀ a₁).unique (hmul_a.symm ▸ ha₂) (by simpa only [map_one, one_mul] using ha₁)
  have hβ_one : β = 1 := by rw [← hv, hv_one, map_one]
  exact Subtype.ext (by rw [← hα₁, ← hα₂, mul_inv_eq_one.mp hβ_one])

/-- Every norm-one idele decomposes as a product of a principal norm-one idele and an element of
`idelicDomainOf E₀ g`. -/
theorem principal_mul_idelicDomainOf
    {E₀ : Set (infiniteNormOne K)} {g : ClassGroup (𝓞 K) → normOneIdeles K}
    (hE₀ : ∀ a : infiniteNormOne K, ∃! u : (𝓞 K)ˣ, unitToInfiniteNormOne K u * a ∈ E₀)
    (hg : ∀ c : ClassGroup (𝓞 K), ideleNormOneToClassGroup K (g c) = c)
    (x : normOneIdeles K) :
    ∃ ξ ∈ principalNormOneSubgroup K, ∃ p ∈ idelicDomainOf E₀ g, ξ * p = x := by
  obtain ⟨ξ, hξ, _⟩ := existsUnique_principal_mul_mem_idelicDomainOf hE₀ hg x
  exact ⟨(ξ : normOneIdeles K)⁻¹, inv_mem ξ.2, (ξ : normOneIdeles K) * x, hξ,
    inv_mul_cancel_left _ _⟩

/-- The `principalNormOneSubgroup K`-translates of `idelicDomainOf E₀ g` cover
`normOneIdeles K`. -/
theorem iUnion_principal_mul_idelicDomainOf
    {E₀ : Set (infiniteNormOne K)} {g : ClassGroup (𝓞 K) → normOneIdeles K}
    (hE₀ : ∀ a : infiniteNormOne K, ∃! u : (𝓞 K)ˣ, unitToInfiniteNormOne K u * a ∈ E₀)
    (hg : ∀ c : ClassGroup (𝓞 K), ideleNormOneToClassGroup K (g c) = c) :
    (⋃ ξ : principalNormOneSubgroup K,
      ((ξ : normOneIdeles K) * ·) '' idelicDomainOf E₀ g) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
  obtain ⟨ξ, hξ, p, hp, hmul⟩ := principal_mul_idelicDomainOf hE₀ hg x
  exact ⟨⟨ξ, hξ⟩, p, hp, hmul⟩

/-- Any nontrivial `principalNormOneSubgroup K`-translate of `idelicDomainOf E₀ g` is disjoint
from `idelicDomainOf E₀ g`. -/
theorem disjoint_principal_mul_idelicDomainOf
    {E₀ : Set (infiniteNormOne K)} {g : ClassGroup (𝓞 K) → normOneIdeles K}
    (hE₀ : ∀ a : infiniteNormOne K, ∃! u : (𝓞 K)ˣ, unitToInfiniteNormOne K u * a ∈ E₀)
    (hg : ∀ c : ClassGroup (𝓞 K), ideleNormOneToClassGroup K (g c) = c)
    {ξ : normOneIdeles K} (hξ : ξ ∈ principalNormOneSubgroup K) (hξ1 : ξ ≠ 1) :
    Disjoint ((ξ * ·) '' idelicDomainOf E₀ g) (idelicDomainOf E₀ g) := by
  rw [Set.disjoint_left]
  rintro x ⟨p, hp, rfl⟩ hx
  have h1 : (⟨ξ⁻¹, inv_mem hξ⟩ : principalNormOneSubgroup K).1 * (ξ * p) ∈
      idelicDomainOf E₀ g := by
    simpa only [inv_mul_cancel_left] using hp
  have h2 : (⟨1, one_mem _⟩ : principalNormOneSubgroup K).1 * (ξ * p) ∈
      idelicDomainOf E₀ g := by
    simpa only [one_mul] using hx
  have heq := (existsUnique_principal_mul_mem_idelicDomainOf hE₀ hg (ξ * p)).unique h1 h2
  exact hξ1 (inv_eq_one.mp (congrArg Subtype.val heq))

/-- Distinct `principalNormOneSubgroup K`-translates of `idelicDomainOf E₀ g` are pairwise
disjoint. -/
theorem pairwise_disjoint_principal_mul_idelicDomainOf
    {E₀ : Set (infiniteNormOne K)} {g : ClassGroup (𝓞 K) → normOneIdeles K}
    (hE₀ : ∀ a : infiniteNormOne K, ∃! u : (𝓞 K)ˣ, unitToInfiniteNormOne K u * a ∈ E₀)
    (hg : ∀ c : ClassGroup (𝓞 K), ideleNormOneToClassGroup K (g c) = c) :
    Pairwise fun ξ₁ ξ₂ : principalNormOneSubgroup K ↦
      Disjoint (((ξ₁ : normOneIdeles K) * ·) '' idelicDomainOf E₀ g)
        (((ξ₂ : normOneIdeles K) * ·) '' idelicDomainOf E₀ g) := by
  intro ξ₁ ξ₂ hne
  rw [Set.disjoint_left]
  rintro x ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, hx⟩
  have h1 : (⟨(ξ₁ : normOneIdeles K)⁻¹, inv_mem ξ₁.2⟩ : principalNormOneSubgroup K).1 *
      ((ξ₁ : normOneIdeles K) * p₁) ∈ idelicDomainOf E₀ g := by
    simpa only [inv_mul_cancel_left] using hp₁
  have h2 : (⟨(ξ₂ : normOneIdeles K)⁻¹, inv_mem ξ₂.2⟩ : principalNormOneSubgroup K).1 *
      ((ξ₁ : normOneIdeles K) * p₁) ∈ idelicDomainOf E₀ g := by
    simpa only [← hx, inv_mul_cancel_left] using hp₂
  have heq := (existsUnique_principal_mul_mem_idelicDomainOf hE₀ hg
    ((ξ₁ : normOneIdeles K) * p₁)).unique h1 h2
  exact hne (Subtype.ext (inv_injective (congrArg Subtype.val heq)))

/-- If `E₀` is Borel measurable in `infiniteNormOne K`, then `idelicBlock E₀` is measurable in
`normOneIdeles K`. -/
theorem measurableSet_idelicBlock
    [MeasurableSpace (infiniteNormOne K)] [BorelSpace (infiniteNormOne K)]
    [MeasurableSpace (normOneIdeles K)] [OpensMeasurableSpace (normOneIdeles K)]
    {E₀ : Set (infiniteNormOne K)} (hE₀ : MeasurableSet E₀) :
    MeasurableSet (idelicBlock E₀) := by
  let U : Set (normOneIdeles K) := Set.range (mkNormOneIdele K)
  have hU_open : IsOpen U := (isOpenEmbedding_mkNormOneIdele (K := K)).isOpen_range
  let e : (infiniteNormOne K × FiniteAdeleRing.integralUnits (𝓞 K) K) ≃ₜ U :=
    (isOpenEmbedding_mkNormOneIdele (K := K)).isEmbedding.toHomeomorph
  let ψ : U → infiniteNormOne K := fun u ↦ (e.symm u).1
  have himg_meas : MeasurableSet ((Subtype.val : U → normOneIdeles K) '' (ψ ⁻¹' E₀)) :=
    (MeasurableEmbedding.subtype_coe hU_open.measurableSet).measurableSet_image.mpr
      (hE₀.preimage (continuous_fst.comp e.symm.continuous).measurable)
  have heq : (Subtype.val : U → normOneIdeles K) '' (ψ ⁻¹' E₀) = idelicBlock E₀ := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨e.symm u, ⟨hu, trivial⟩, ?_⟩
      have h1 : (e (e.symm u) : normOneIdeles K) = mkNormOneIdele K (e.symm u) :=
        IsEmbedding.toHomeomorph_apply_coe _ (e.symm u)
      rw [← h1, e.apply_symm_apply]
    · rintro ⟨p, ⟨hp, -⟩, rfl⟩
      refine ⟨e p, ?_, IsEmbedding.toHomeomorph_apply_coe _ p⟩
      change (e.symm (e p)).1 ∈ E₀
      simpa only [e.symm_apply_apply] using hp
  rwa [heq] at himg_meas

/-- If `E₀` is Borel measurable in `infiniteNormOne K`, then `idelicDomainOf E₀ g` is Borel
measurable in `normOneIdeles K`. -/
theorem measurableSet_idelicDomainOf
    [MeasurableSpace (infiniteNormOne K)] [BorelSpace (infiniteNormOne K)]
    [MeasurableSpace (normOneIdeles K)] [BorelSpace (normOneIdeles K)]
    {E₀ : Set (infiniteNormOne K)} (g : ClassGroup (𝓞 K) → normOneIdeles K)
    (hE₀ : MeasurableSet E₀) :
    MeasurableSet (idelicDomainOf E₀ g) := by
  refine MeasurableSet.iUnion fun c ↦ ?_
  have himg : (g c * ·) '' idelicBlock E₀ = ((g c)⁻¹ * ·) ⁻¹' idelicBlock E₀ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa only [Set.mem_preimage, inv_mul_cancel_left] using hy
    · exact fun hx ↦ ⟨(g c)⁻¹ * x, hx, mul_inv_cancel_left _ _⟩
  rw [himg]
  exact (measurableSet_idelicBlock hE₀).preimage (continuous_const.mul continuous_id).measurable

/-- `idelicDomainOf E₀ g` is a fundamental domain for `principalNormOneSubgroup K` in
`normOneIdeles K` with respect to any measure `μ`. -/
theorem isFundamentalDomain_idelicDomainOf
    [MeasurableSpace (infiniteNormOne K)] [BorelSpace (infiniteNormOne K)]
    [MeasurableSpace (normOneIdeles K)] [BorelSpace (normOneIdeles K)]
    {E₀ : Set (infiniteNormOne K)} {g : ClassGroup (𝓞 K) → normOneIdeles K}
    (hE₀_meas : MeasurableSet E₀)
    (hE₀ : ∀ a : infiniteNormOne K, ∃! u : (𝓞 K)ˣ, unitToInfiniteNormOne K u * a ∈ E₀)
    (hg : ∀ c : ClassGroup (𝓞 K), ideleNormOneToClassGroup K (g c) = c)
    (μ : Measure (normOneIdeles K)) :
    IsFundamentalDomain (principalNormOneSubgroup K) (idelicDomainOf E₀ g) μ :=
  IsFundamentalDomain.mk' (measurableSet_idelicDomainOf g hE₀_meas).nullMeasurableSet
    (existsUnique_principal_mul_mem_idelicDomainOf hE₀ hg)

variable (K) in
/-- The canonical quotient homomorphism from the norm-one idele group `GL₁(𝔸_K)¹` onto the
norm-one idele class group `C_K¹`. -/
def normOneQuotientMap :
    normOneIdeles K →* TauCeti.GlobalNumberFields.IdeleClassGroup.normOne K :=
  ((QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K)).comp
    (normOneIdeles K).subtype).codRestrict
    (TauCeti.GlobalNumberFields.IdeleClassGroup.normOne K) fun x ↦
      TauCeti.GlobalNumberFields.IdeleClassGroup.mk_mem_normOne_iff.mpr
        (mem_normOneIdeles_iff.mp x.2)

@[simp]
theorem coe_normOneQuotientMap (x : normOneIdeles K) :
    (normOneQuotientMap K x : IdeleClassGroup (𝓞 K) K) = (x.1 : IdeleClassGroup (𝓞 K) K) :=
  (rfl)

@[continuity, fun_prop]
theorem continuous_normOneQuotientMap : Continuous (normOneQuotientMap K) :=
  (QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _

/-- The quotient map `normOneQuotientMap K` is surjective onto `IdeleClassGroup.normOne K`. -/
theorem normOneQuotientMap_surjective : Function.Surjective (normOneQuotientMap K) := by
  rintro ⟨c, hc⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
  refine ⟨⟨x, mem_normOneIdeles_iff.mpr
    (TauCeti.GlobalNumberFields.IdeleClassGroup.mk_mem_normOne_iff.mp hc)⟩, rfl⟩

/-- The kernel of `normOneQuotientMap K` is `principalNormOneSubgroup K`. -/
theorem ker_normOneQuotientMap : (normOneQuotientMap K).ker = principalNormOneSubgroup K := by
  ext x
  rw [MonoidHom.mem_ker, Subtype.ext_iff, coe_normOneQuotientMap, OneMemClass.coe_one,
    QuotientGroup.eq_one_iff, mem_principalNormOneSubgroup_iff]
  exact ⟨fun ⟨ξ, hξ⟩ ↦ ⟨ξ, Subtype.ext hξ⟩, fun ⟨ξ, hξ⟩ ↦ ⟨ξ, hξ ▸ rfl⟩⟩

/-- The restriction of `normOneQuotientMap K` to `idelicDomainOf E₀ g` is a bijection onto the
norm-one idele class group `IdeleClassGroup.normOne K`. -/
theorem bijective_normOneQuotientMap_restrict_idelicDomainOf
    {E₀ : Set (infiniteNormOne K)} {g : ClassGroup (𝓞 K) → normOneIdeles K}
    (hE₀ : ∀ a : infiniteNormOne K, ∃! u : (𝓞 K)ˣ, unitToInfiniteNormOne K u * a ∈ E₀)
    (hg : ∀ c : ClassGroup (𝓞 K), ideleNormOneToClassGroup K (g c) = c) :
    Function.Bijective ((idelicDomainOf E₀ g).domRestrict (normOneQuotientMap K)) := by
  constructor
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    change normOneQuotientMap K x = normOneQuotientMap K y at hxy
    have hmem : y * x⁻¹ ∈ principalNormOneSubgroup K := by
      rw [← ker_normOneQuotientMap, MonoidHom.mem_ker, map_mul, map_inv, ← hxy, mul_inv_cancel]
    have h1 : (⟨y * x⁻¹, hmem⟩ : principalNormOneSubgroup K).1 * x ∈ idelicDomainOf E₀ g := by
      simpa only [inv_mul_cancel_right] using hy
    have h2 : (⟨1, one_mem _⟩ : principalNormOneSubgroup K).1 * x ∈ idelicDomainOf E₀ g := by
      simpa only [one_mul] using hx
    have heq := (existsUnique_principal_mul_mem_idelicDomainOf hE₀ hg x).unique h1 h2
    exact Subtype.ext (mul_inv_eq_one.mp (congrArg Subtype.val heq)).symm
  · intro c
    obtain ⟨x, rfl⟩ := normOneQuotientMap_surjective c
    obtain ⟨ξ, hξ, -⟩ := existsUnique_principal_mul_mem_idelicDomainOf hE₀ hg x
    refine ⟨⟨(ξ : normOneIdeles K) * x, hξ⟩, ?_⟩
    change normOneQuotientMap K ((ξ : normOneIdeles K) * x) = normOneQuotientMap K x
    have hξ1 : normOneQuotientMap K ξ.1 = 1 := by
      rw [← MonoidHom.mem_ker, ker_normOneQuotientMap]
      exact ξ.2
    rw [map_mul, hξ1, one_mul]

end IdelicDomainLifting

end NumberField.AdelicAnalysis
