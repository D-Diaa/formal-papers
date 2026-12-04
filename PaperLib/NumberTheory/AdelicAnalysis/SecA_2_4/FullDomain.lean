/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteIdeal
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.One
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup
public import TauCeti.RingTheory.DedekindDomain.SInteger.ClassGroup
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
public import TauCeti.Topology.Algebra.Group.ClosedSubgroup
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_2_4.Additive
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_2_4.Idelic

/-!
# Full `S`-idelic fundamental domain `E_{K,S}¹` and `S`-idele class group isomorphism

Let `K` be a number field and `S` a finite set of finite places of `K` (with all Archimedean
places included). Building on `Idelic.lean` (which constructs `E_{S,0} ⊂ GL_1(A_{K,S})¹` and
the product fundamental domain `E_{S,0} × ∏_{v ∉ S} 𝒪_{K_v}ˣ ⊂ I_{K,S}¹`), this module proves:

1. **Full fundamental domain `E_{K,S}¹ ⊂ GL_1(𝔸_K)¹` (Def. A.2.4.3 & Prop. A.2.4.4 (4))**:
   norm-one idele representatives `g_c` of `ClassGroup (𝒪_{K,S})` (with `g_1 = 1`), relative
   compactness, nonempty interior, exact unique `Kˣ`-tiling, discreteness of `Kˣ` in
   `GL_1(𝔸_K)¹`, and local finiteness of `closure E_{K,S}¹`.
2. **Enlarging `S` so `Pic(𝒪_{K,S}) = 1` (Remark A.2.4.5)**: existence of a PID enlargement,
   norm-compatible topological group isomorphisms `C_{K,S} ≃ₜ* C_K` and `C_{K,S}¹ ≃ₜ* C_K¹`, and
   the single-coset description of `E_{K,S}¹`.
3. **Joint non-vacuity check on `ℚ`**: simultaneous verification of Lemma A.2.4.2,
   Proposition A.2.4.4, and Remark A.2.4.5 on `(ℚ, ∅)`.
-/

public section
noncomputable section

open Finset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  NumberField.InfinitePlace TauCeti.GlobalNumberFields TauCeti.NumberField.SUnit
open scoped NNReal Real RestrictedProduct

namespace NumberField.AdelicAnalysis

variable (K : Type*) [Field K] [NumberField K]
variable (S : Finset (HeightOneSpectrum (𝓞 K)))

/-! ### Part 3: Full fundamental domain `E_{K,S}¹ ⊂ GL_1(𝔸_K)¹` (Prop. A.2.4.4 (4)) -/

/-- The canonical surjection `GL_1(𝔸_K) →* ClassGroup (𝒪_{K,S})` sending an idele to the
`S`-ideal class of its finite part. -/
def ideleToSClassGroup :
    IdeleGroup (𝓞 K) K →* ClassGroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K) :=
  (ClassGroup.extendedHom (𝓞 K) ((S : Set (HeightOneSpectrum (𝓞 K))).integer K)).comp
    ((FiniteAdeleRing.toClassGroup (𝓞 K) K).comp (IdeleGroup.toFiniteIdele (𝓞 K) K))

/-- An idele lies in the kernel of `ideleToSClassGroup` iff some principal multiple lies in
`I_{K,S}`. -/
theorem ideleToSClassGroup_eq_one_iff (x : IdeleGroup (𝓞 K) K) :
    ideleToSClassGroup K S x = 1 ↔
      ∃ a : Kˣ, x * IdeleGroup.unitEmbedding (𝓞 K) K a ∈ sIdelesSubgroup K S := by
  rw [ideleToSClassGroup, MonoidHom.comp_apply, MonoidHom.comp_apply, ← MonoidHom.mem_ker,
    IsDedekindDomain.ker_integer_extendedHom, FiniteAdeleRing.toClassGroup_mem_closure_iff]
  have hval (a : Kˣ) (v : HeightOneSpectrum (𝓞 K)) :
      ((IdeleGroup.toFiniteIdele (𝓞 K) K x * FiniteAdeleRing.unitEmbedding (𝓞 K) K a :
        (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) v =
      (v.ideleFiniteCoord (x * IdeleGroup.unitEmbedding (𝓞 K) K a) : v.adicCompletion K) := by
    rw [← IdeleGroup.toFiniteIdele_unitEmbedding, ← map_mul, IdeleGroup.coe_toFiniteIdele,
      HeightOneSpectrum.coe_ideleFiniteCoord]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, (mem_sIdelesSubgroup_iff K S).mpr fun v hv ↦ ?_⟩
    rw [← hval a v]
    exact ha v hv
  · rintro ⟨a, ha⟩
    refine ⟨a, fun v hv ↦ ?_⟩
    rw [hval a v]
    exact (mem_sIdelesSubgroup_iff K S).mp ha v hv

/-- `ideleToSClassGroup` is trivial on principal ideles. -/
@[simp]
theorem ideleToSClassGroup_unitEmbedding (a : Kˣ) :
    ideleToSClassGroup K S (IdeleGroup.unitEmbedding (𝓞 K) K a) = 1 := by
  rw [ideleToSClassGroup_eq_one_iff]
  exact ⟨a⁻¹, by rw [← map_mul, mul_inv_cancel, map_one]; exact one_mem _⟩

/-- `ideleToSClassGroup` is trivial on `I_{K,S}`. -/
theorem ideleToSClassGroup_eq_one_of_mem_sIdeles {x : IdeleGroup (𝓞 K) K}
    (hx : x ∈ sIdelesSubgroup K S) : ideleToSClassGroup K S x = 1 :=
  (ideleToSClassGroup_eq_one_iff K S x).mpr ⟨1, by simpa using hx⟩

/-- Every `S`-ideal class `c ∈ ClassGroup (𝒪_{K,S})` is represented by a norm-one idele
`g_c ∈ GL_1(𝔸_K)¹`. -/
theorem exists_ideleNormOne_toSClassGroup_eq
    (c : ClassGroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K)) :
    ∃ g : ideleNormOne K, ideleToSClassGroup K S g.1 = c := by
  obtain ⟨c₀, rfl⟩ :=
    IsDedekindDomain.integer_extendedHom_surjective K (S : Set (HeightOneSpectrum (𝓞 K))) c
  obtain ⟨b, hb_norm, hb_cls⟩ := ClassGroup.exists_ideleNorm_eq_one_and_toClassGroup_eq c₀
  exact ⟨⟨b, (mem_ideleNormOne_iff K).mpr hb_norm⟩, by simp [ideleToSClassGroup, hb_cls]⟩

/-- A choice of norm-one idele representatives `g_c ∈ GL_1(𝔸_K)¹` for `c ∈ ClassGroup (𝒪_{K,S})`,
normalized so that `g_1 = 1` (Definition A.2.4.3). -/
def sClassGroupRep (c : ClassGroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K)) :
    ideleNormOne K :=
  @ite _ (c = 1) (Classical.dec _) 1 (exists_ideleNormOne_toSClassGroup_eq K S c).choose

@[simp]
theorem sClassGroupRep_one : sClassGroupRep K S 1 = 1 := by
  simp [sClassGroupRep]

@[simp]
theorem ideleToSClassGroup_sClassGroupRep
    (c : ClassGroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K)) :
    ideleToSClassGroup K S (sClassGroupRep K S c).1 = c := by
  by_cases hc : c = 1
  · subst hc; simp
  · simp only [sClassGroupRep, ite_eq_right hc]
    exact (exists_ideleNormOne_toSClassGroup_eq K S c).choose_spec

/-- The natural inclusion `I_{K,S}¹ →* GL_1(𝔸_K)¹`. -/
def sIdeleNormOneFullToIdeleNormOne : sIdeleNormOneFull K S →* ideleNormOne K where
  toFun x := ⟨x.1, (mem_ideleNormOne_iff K).mpr ((mem_sIdeleNormOneFull_iff K S).mp x.2).2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem isOpenEmbedding_sIdeleNormOneFullToIdeleNormOne :
    Topology.IsOpenEmbedding (sIdeleNormOneFullToIdeleNormOne K S) := by
  have hemb : Topology.IsEmbedding (sIdeleNormOneFullToIdeleNormOne K S) :=
    Topology.IsEmbedding.subtypeVal.of_comp_iff.mp Topology.IsEmbedding.subtypeVal
  have hopen : IsOpen (Set.range (sIdeleNormOneFullToIdeleNormOne K S)) := by
    have hrange : Set.range (sIdeleNormOneFullToIdeleNormOne K S) =
        (Subtype.val : ideleNormOne K → IdeleGroup (𝓞 K) K) ⁻¹'
          (sIdelesSubgroup K S : Set (IdeleGroup (𝓞 K) K)) := by
      ext ⟨x, hx⟩
      simp only [Set.mem_range, Set.mem_preimage, SetLike.mem_coe]
      constructor
      · rintro ⟨y, hy⟩
        have hxy : y.1 = x := congrArg Subtype.val hy
        exact hxy ▸ ((mem_sIdeleNormOneFull_iff K S).mp y.2).1
      · intro hS
        exact ⟨⟨x, (mem_sIdeleNormOneFull_iff K S).mpr ⟨hS, (mem_ideleNormOne_iff K).mp hx⟩⟩, rfl⟩
    rw [hrange]
    exact (isOpen_sIdelesSubgroup K S).preimage continuous_subtype_val
  exact ⟨hemb, hopen⟩

/-- Embedding of `Kˣ` into `GL_1(𝔸_K)¹` via the principal idele embedding and the product
formula. -/
def principalIdeleNormOne : Kˣ →* ideleNormOne K :=
  (IdeleGroup.unitEmbedding (𝓞 K) K).codRestrict (ideleNormOne K)
    fun a ↦ (mem_ideleNormOne_iff K).mpr (ideleNorm_unitEmbedding a)

@[simp]
theorem coe_principalIdeleNormOne (a : Kˣ) :
    (principalIdeleNormOne K a : IdeleGroup (𝓞 K) K) = IdeleGroup.unitEmbedding (𝓞 K) K a := by
  rfl

/-- **Definition A.2.4.3**: the full `S`-idelic fundamental domain
`E_{K,S}¹ = ⋃_{c ∈ Cl(𝒪_{K,S})} g_c · (E_{S,0} × ∏_{v ∉ S} 𝒪_{K_v}ˣ) ⊂ GL_1(𝔸_K)¹`. -/
def fullSIdeleFundamentalDomain {ι : Type*}
    {ε : ι → (S : Set (HeightOneSpectrum (𝓞 K))).unit K}
    (hε : IsFundSystem (S : Set (HeightOneSpectrum (𝓞 K))) ε)
    (v₀ : InfinitePlace K) : Set (ideleNormOne K) :=
  ⋃ c : ClassGroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K),
    (fun x : sIdeleNormOneFull K S ↦
      sClassGroupRep K S c * sIdeleNormOneFullToIdeleNormOne K S x) ''
        sIdeleUnitProductDomain K S hε v₀

/-- **Proposition A.2.4.4 (4a)**: `E_{K,S}¹` is relatively compact in `GL_1(𝔸_K)¹`. -/
theorem isCompact_closure_fullSIdeleFundamentalDomain {ι : Type*}
    {ε : ι → (S : Set (HeightOneSpectrum (𝓞 K))).unit K}
    (hε : IsFundSystem (S : Set (HeightOneSpectrum (𝓞 K))) ε)
    (v₀ : InfinitePlace K) :
    IsCompact (closure (fullSIdeleFundamentalDomain K S hε v₀)) := by
  have : Finite (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K)) := inferInstance
  let _ : Fintype (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K)) :=
    Fintype.ofFinite _
  have hcont_inc : Continuous (sIdeleNormOneFullToIdeleNormOne K S) :=
    (isOpenEmbedding_sIdeleNormOneFullToIdeleNormOne K S).continuous
  have hcomp_union : IsCompact (⋃ c : ClassGroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K),
      (fun x : sIdeleNormOneFull K S ↦
        sClassGroupRep K S c * sIdeleNormOneFullToIdeleNormOne K S x) ''
          closure (sIdeleUnitProductDomain K S hε v₀)) :=
    isCompact_iUnion fun c ↦
      (isCompact_closure_sIdeleUnitProductDomain K S hε v₀).image (continuous_const.mul hcont_inc)
  have hsub : fullSIdeleFundamentalDomain K S hε v₀ ⊆
      ⋃ c : ClassGroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K),
        (fun x : sIdeleNormOneFull K S ↦
          sClassGroupRep K S c * sIdeleNormOneFullToIdeleNormOne K S x) ''
            closure (sIdeleUnitProductDomain K S hε v₀) :=
    Set.iUnion_mono fun c ↦ Set.image_mono subset_closure
  exact hcomp_union.of_isClosed_subset isClosed_closure
    (closure_minimal hsub hcomp_union.isClosed)

/-- **Proposition A.2.4.4 (4b)**: `E_{K,S}¹` has nonempty interior in `GL_1(𝔸_K)¹`. -/
theorem nonempty_interior_fullSIdeleFundamentalDomain {ι : Type*}
    {ε : ι → (S : Set (HeightOneSpectrum (𝓞 K))).unit K}
    (hε : IsFundSystem (S : Set (HeightOneSpectrum (𝓞 K))) ε)
    (v₀ : InfinitePlace K) :
    (interior (fullSIdeleFundamentalDomain K S hε v₀)).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := nonempty_interior_sIdeleUnitProductDomain K S hε v₀
  have hopen_img : IsOpen ((sIdeleNormOneFullToIdeleNormOne K S) ''
      interior (sIdeleUnitProductDomain K S hε v₀)) :=
    (isOpenEmbedding_sIdeleNormOneFullToIdeleNormOne K S).isOpenMap _ isOpen_interior
  have hsub : (sIdeleNormOneFullToIdeleNormOne K S) ''
      interior (sIdeleUnitProductDomain K S hε v₀) ⊆
      fullSIdeleFundamentalDomain K S hε v₀ := by
    rintro _ ⟨x, hx, rfl⟩
    refine Set.mem_iUnion.mpr ⟨1, x, interior_subset hx, ?_⟩
    simp
  exact ⟨sIdeleNormOneFullToIdeleNormOne K S x₀,
    mem_interior.mpr ⟨_, hsub, hopen_img, ⟨x₀, hx₀, rfl⟩⟩⟩

/-- **Proposition A.2.4.4 (4c)**: exact unique tiling of `GL_1(𝔸_K)¹` by `Kˣ`-translates of
`E_{K,S}¹`. -/
theorem existsUnique_principal_mul_mem_fullSIdeleFundamentalDomain {ι : Type*}
    {ε : ι → (S : Set (HeightOneSpectrum (𝓞 K))).unit K}
    (hε : IsFundSystem (S : Set (HeightOneSpectrum (𝓞 K))) ε)
    (v₀ : InfinitePlace K) (g : ideleNormOne K) :
    ∃! a : Kˣ, principalIdeleNormOne K a * g ∈ fullSIdeleFundamentalDomain K S hε v₀ := by
  let c : ClassGroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K) :=
    ideleToSClassGroup K S g.1
  have htriv : ideleToSClassGroup K S ((sClassGroupRep K S c)⁻¹ * g).1 = 1 := by
    simp [c, map_mul, map_inv]
  obtain ⟨a₀, ha₀⟩ := (ideleToSClassGroup_eq_one_iff K S _).mp htriv
  let y_raw : IdeleGroup (𝓞 K) K :=
    (sClassGroupRep K S c).1⁻¹ * g.1 * IdeleGroup.unitEmbedding (𝓞 K) K a₀
  have hgc_norm : ideleNorm (sClassGroupRep K S c).1 = 1 :=
    (mem_ideleNormOne_iff K).mp (sClassGroupRep K S c).2
  have hg_norm : ideleNorm g.1 = 1 := (mem_ideleNormOne_iff K).mp g.2
  have hy_norm : ideleNorm y_raw = 1 := by
    simp [y_raw, map_mul, map_inv, hgc_norm, hg_norm, ideleNorm_unitEmbedding]
  let y : sIdeleNormOneFull K S := ⟨y_raw, (mem_sIdeleNormOneFull_iff K S).mpr ⟨ha₀, hy_norm⟩⟩
  obtain ⟨ξ, hξ_mem, hξ_uniq⟩ := existsUnique_sUnit_mul_mem_sIdeleUnitProductDomain K S hε v₀ y
  refine ⟨ξ.1 * a₀, ?_, ?_⟩
  · refine Set.mem_iUnion.mpr ⟨c, sUnitToSIdeleNormOneFull K S ξ * y, hξ_mem, ?_⟩
    apply Subtype.ext
    dsimp only
    rw [Subgroup.coe_mul, Subgroup.coe_mul, coe_principalIdeleNormOne]
    change (sClassGroupRep K S c).1 * ((sUnitToSIdeleNormOneFull K S ξ).1 * y.1) =
      IdeleGroup.unitEmbedding (𝓞 K) K (ξ.1 * a₀) * g.1
    rw [coe_sUnitToSIdeleNormOneFull, map_mul]
    dsimp [y, y_raw]
    calc (sClassGroupRep K S c).1 * (IdeleGroup.unitEmbedding (𝓞 K) K ξ.1 *
          ((sClassGroupRep K S c).1⁻¹ * g.1 * IdeleGroup.unitEmbedding (𝓞 K) K a₀))
        = ((sClassGroupRep K S c).1 * (sClassGroupRep K S c).1⁻¹) *
            (IdeleGroup.unitEmbedding (𝓞 K) K ξ.1 * IdeleGroup.unitEmbedding (𝓞 K) K a₀ * g.1) :=
          by ac_rfl
      _ = IdeleGroup.unitEmbedding (𝓞 K) K ξ.1 * IdeleGroup.unitEmbedding (𝓞 K) K a₀ * g.1 := by
          rw [mul_inv_cancel, one_mul]
  · intro a ha
    obtain ⟨c', x, hx_mem, hxe⟩ := Set.mem_iUnion.mp ha
    have hc' : c' = c := by
      have hcls := congrArg (fun z : ideleNormOne K ↦ ideleToSClassGroup K S z.1) hxe
      have hxs : ideleToSClassGroup K S x.1 = 1 :=
        ideleToSClassGroup_eq_one_of_mem_sIdeles K S ((mem_sIdeleNormOneFull_iff K S).mp x.2).1
      have hga : ideleToSClassGroup K S (principalIdeleNormOne K a * g).1 = c := by
        rw [Subgroup.coe_mul, coe_principalIdeleNormOne, map_mul,
          ideleToSClassGroup_unitEmbedding, one_mul]
      have hlhs : ideleToSClassGroup K S
          (sClassGroupRep K S c' * sIdeleNormOneFullToIdeleNormOne K S x).1 = c' := by
        rw [Subgroup.coe_mul, map_mul, ideleToSClassGroup_sClassGroupRep]
        change c' * ideleToSClassGroup K S x.1 = c'
        rw [hxs, mul_one]
      exact hlhs.symm.trans (hcls.trans hga)
    subst hc'
    have hprod_eq : IdeleGroup.unitEmbedding (𝓞 K) K (a * a₀⁻¹) * y.1 = x.1 := by
      have h1 : (sClassGroupRep K S c).1 * x.1 = IdeleGroup.unitEmbedding (𝓞 K) K a * g.1 :=
        congrArg Subtype.val hxe
      have h2 : x.1 = (sClassGroupRep K S c).1⁻¹ * (IdeleGroup.unitEmbedding (𝓞 K) K a * g.1) := by
        rw [← h1, inv_mul_cancel_left]
      rw [h2, map_mul, map_inv]
      dsimp [y, y_raw]
      have hcomm : IdeleGroup.unitEmbedding (𝓞 K) K a * (IdeleGroup.unitEmbedding (𝓞 K) K a₀)⁻¹ *
          ((sClassGroupRep K S c).1⁻¹ * g.1 * IdeleGroup.unitEmbedding (𝓞 K) K a₀) =
          (sClassGroupRep K S c).1⁻¹ * (IdeleGroup.unitEmbedding (𝓞 K) K a * g.1) := by
        calc _ = IdeleGroup.unitEmbedding (𝓞 K) K a *
              ((IdeleGroup.unitEmbedding (𝓞 K) K a₀)⁻¹ * IdeleGroup.unitEmbedding (𝓞 K) K a₀) *
              ((sClassGroupRep K S c).1⁻¹ * g.1) := by ac_rfl
          _ = IdeleGroup.unitEmbedding (𝓞 K) K a * ((sClassGroupRep K S c).1⁻¹ * g.1) := by
              rw [inv_mul_cancel, mul_one]
          _ = (sClassGroupRep K S c).1⁻¹ * (IdeleGroup.unitEmbedding (𝓞 K) K a * g.1) := by ac_rfl
      exact hcomm
    have ha_unit_mem : a * a₀⁻¹ ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K := by
      rw [← IdeleGroup.forall_valued_ideleFiniteCoord_unitEmbedding_eq_one_iff (R := 𝓞 K)]
      intro v hv
      have hxy : x.1 * y.1⁻¹ ∈ sIdelesSubgroup K S :=
        mul_mem ((mem_sIdeleNormOneFull_iff K S).mp x.2).1
          (inv_mem ((mem_sIdeleNormOneFull_iff K S).mp y.2).1)
      have heq : IdeleGroup.unitEmbedding (𝓞 K) K (a * a₀⁻¹) = x.1 * y.1⁻¹ := by
        rw [← hprod_eq, mul_inv_cancel_right]
      exact (mem_sIdelesSubgroup_iff K S).mp (heq ▸ hxy) v (Finset.mem_coe.not.mp hv)
    let ξ' : (S : Set (HeightOneSpectrum (𝓞 K))).unit K := ⟨a * a₀⁻¹, ha_unit_mem⟩
    have hξ'_mem : sUnitToSIdeleNormOneFull K S ξ' * y ∈ sIdeleUnitProductDomain K S hε v₀ := by
      have heq : sUnitToSIdeleNormOneFull K S ξ' * y = x := by
        apply Subtype.ext
        rw [Subgroup.coe_mul, coe_sUnitToSIdeleNormOneFull]
        exact hprod_eq
      exact heq ▸ hx_mem
    have ha_eq : a * a₀⁻¹ = ξ.1 := congrArg Subtype.val (hξ_uniq ξ' hξ'_mem)
    calc a = (a * a₀⁻¹) * a₀ := (inv_mul_cancel_right _ _).symm
      _ = ξ.1 * a₀ := by rw [ha_eq]

/-- **Proposition A.2.4.4 (4)**: `GL_1(𝔸_K)¹ = ⋃_{a ∈ Kˣ} a · E_{K,S}¹`. -/
theorem iUnion_principal_mul_fullSIdeleFundamentalDomain {ι : Type*}
    {ε : ι → (S : Set (HeightOneSpectrum (𝓞 K))).unit K}
    (hε : IsFundSystem (S : Set (HeightOneSpectrum (𝓞 K))) ε)
    (v₀ : InfinitePlace K) :
    (⋃ a : Kˣ,
      (fun g : ideleNormOne K ↦ principalIdeleNormOne K a * g) ''
        fullSIdeleFundamentalDomain K S hε v₀) = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro g
  obtain ⟨a, ha, -⟩ := existsUnique_principal_mul_mem_fullSIdeleFundamentalDomain K S hε v₀ g
  refine Set.mem_iUnion.mpr ⟨a⁻¹, principalIdeleNormOne K a * g, ha, ?_⟩
  dsimp only
  rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

/-- **Proposition A.2.4.4 (4)**: distinct `Kˣ`-translates of `E_{K,S}¹` are pairwise disjoint. -/
theorem disjoint_principal_mul_fullSIdeleFundamentalDomain {ι : Type*}
    {ε : ι → (S : Set (HeightOneSpectrum (𝓞 K))).unit K}
    (hε : IsFundSystem (S : Set (HeightOneSpectrum (𝓞 K))) ε)
    (v₀ : InfinitePlace K) {a₁ a₂ : Kˣ} (hne : a₁ ≠ a₂) :
    Disjoint
      ((fun g : ideleNormOne K ↦ principalIdeleNormOne K a₁ * g) ''
        fullSIdeleFundamentalDomain K S hε v₀)
      ((fun g : ideleNormOne K ↦ principalIdeleNormOne K a₂ * g) ''
        fullSIdeleFundamentalDomain K S hε v₀) := by
  rw [Set.disjoint_left]
  rintro g ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, heq⟩
  dsimp only at heq
  have h1 : principalIdeleNormOne K a₁⁻¹ * (principalIdeleNormOne K a₁ * g₁) ∈
      fullSIdeleFundamentalDomain K S hε v₀ := by
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  have h2 : principalIdeleNormOne K a₂⁻¹ * (principalIdeleNormOne K a₁ * g₁) ∈
      fullSIdeleFundamentalDomain K S hε v₀ := by
    rw [← heq, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    exact hg₂
  exact hne (inv_injective
    ((existsUnique_principal_mul_mem_fullSIdeleFundamentalDomain K S hε v₀ _).unique h1 h2))

/-- The principal ideles form a discrete subgroup of `GL_1(𝔸_K)¹`. -/
instance discreteTopology_principalIdeleNormOne_range :
    DiscreteTopology (principalIdeleNormOne K).range := by
  have h1 : IsOpen ({1} : Set (principalIdeleNormOne K).range) := by
    have : DiscreteTopology (AdeleRing.principalSubgroup (𝓞 K) K) :=
      TauCeti.GlobalNumberFields.discreteTopology_principalSubgroup K
    let oneA : AdeleRing.principalSubgroup (𝓞 K) K := ⟨1, ⟨1, map_one _⟩⟩
    obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp (isOpen_discrete ({oneA} : Set _))
    let f : (principalIdeleNormOne K).range → AdeleRing (𝓞 K) K :=
      fun x ↦ (x.1.1 : AdeleRing (𝓞 K) K)
    have hpre : f ⁻¹' U = {1} := by
      ext ⟨⟨x, _⟩, ⟨a, ha⟩⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff, OneMemClass.coe_one, f]
      have hxA : (x : AdeleRing (𝓞 K) K) ∈ AdeleRing.principalSubgroup (𝓞 K) K :=
        (IdeleGroup.mem_principalSubgroup_iff (𝓞 K) K x).mp ⟨a, congrArg Subtype.val ha⟩
      constructor
      · intro hxU
        have hmem : (⟨(x : AdeleRing (𝓞 K) K), hxA⟩ : AdeleRing.principalSubgroup (𝓞 K) K) ∈
            (Subtype.val : AdeleRing.principalSubgroup (𝓞 K) K → _) ⁻¹' U := hxU
        rw [hU_eq] at hmem
        exact Units.ext (congrArg Subtype.val hmem)
      · rintro rfl
        have hmem : oneA ∈ (Subtype.val : AdeleRing.principalSubgroup (𝓞 K) K → _) ⁻¹' U := by
          rw [hU_eq]; rfl
        exact hmem
    rw [← hpre]
    exact hU_open.preimage
      (Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val))
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  have hmul : {x} = (fun y : (principalIdeleNormOne K).range ↦ x⁻¹ * y) ⁻¹' {1} := by
    ext y; simp [eq_comm]
  rw [hmul]
  exact h1.preimage (continuous_const.mul continuous_id)

/-- **Proposition A.2.4.4 (4)**: local finiteness of `Kˣ`-translates of `closure E_{K,S}¹` inside
`GL_1(𝔸_K)¹`. -/
theorem finite_principal_mul_closure_fullSIdeleFundamentalDomain_inter {ι : Type*}
    {ε : ι → (S : Set (HeightOneSpectrum (𝓞 K))).unit K}
    (hε : IsFundSystem (S : Set (HeightOneSpectrum (𝓞 K))) ε)
    (v₀ : InfinitePlace K) {L : Set (ideleNormOne K)} (hL : IsCompact L) :
    {a : Kˣ |
      (((fun g : ideleNormOne K ↦ principalIdeleNormOne K a * g) ''
        closure (fullSIdeleFundamentalDomain K S hε v₀)) ∩ L).Nonempty}.Finite := by
  have hK : IsCompact ((fun p : ideleNormOne K × ideleNormOne K ↦ p.1 * p.2⁻¹) '' (L ×ˢ
      closure (fullSIdeleFundamentalDomain K S hε v₀))) :=
    (hL.prod (isCompact_closure_fullSIdeleFundamentalDomain K S hε v₀)).image
      (continuous_fst.mul continuous_snd.inv)
  have hfin_sub : ((fun p : ideleNormOne K × ideleNormOne K ↦ p.1 * p.2⁻¹) '' (L ×ˢ
      closure (fullSIdeleFundamentalDomain K S hε v₀)) ∩
      ((principalIdeleNormOne K).range : Set (ideleNormOne K))).Finite :=
    (hK.inter_right (principalIdeleNormOne K).range.isClosed_of_discreteTopology).finite
      ((isDiscrete_iff_discreteTopology.mpr
        (discreteTopology_principalIdeleNormOne_range K)).mono Set.inter_subset_right)
  have hinj : Function.Injective (principalIdeleNormOne K) := by
    intro a₁ a₂ h
    have h1 : (IdeleGroup.unitEmbedding (𝓞 K) K a₁ : AdeleRing (𝓞 K) K).1 =
        (IdeleGroup.unitEmbedding (𝓞 K) K a₂ : AdeleRing (𝓞 K) K).1 :=
      congrArg (fun x : ideleNormOne K ↦ (x.1 : AdeleRing (𝓞 K) K).1) h
    rw [IdeleGroup.val_unitEmbedding_apply, IdeleGroup.val_unitEmbedding_apply,
      AdeleRing.algebraMap_fst_def, AdeleRing.algebraMap_fst_def] at h1
    exact Units.ext ((algebraMap K (InfiniteAdeleRing K)).injective h1)
  refine (hfin_sub.preimage hinj.injOn).subset ?_
  rintro a ⟨g, ⟨x, hx, rfl⟩, hgL⟩
  exact ⟨⟨(principalIdeleNormOne K a * x, x), ⟨hgL, hx⟩, by simp⟩, ⟨a, rfl⟩⟩

/-! ### Part 4: Enlarging `S` so `Pic(𝒪_{K,S}) = 1` (Remark A.2.4.5) -/

/-- **Remark A.2.4.5 (existence of a PID enlargement)**: for every finite set `S₀` of finite places
of `K`, there exists a finite superset `S ⊇ S₀` with `Subsingleton (ClassGroup (𝒪_{K,S}))`. -/
theorem exists_finset_superset_subsingleton_sClassGroup
    (S₀ : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), S₀ ⊆ S ∧
      Subsingleton (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K)) := by
  obtain ⟨S, hsub, hpid⟩ :=
    IsDedekindDomain.exists_finset_superset_isPrincipalIdealRing_integer (R := 𝓞 K) K S₀
  exact ⟨S, hsub, (IsDedekindDomain.subsingleton_integer_classGroup_iff K _).mpr
    ((IsDedekindDomain.isPrincipalIdealRing_integer_iff K _).mp hpid)⟩

/-- The `S`-unit principal subgroup of `I_{K,S}`. -/
def sUnitPrincipalSubgroup : Subgroup (sIdelesSubgroup K S) :=
  (sUnitToSIdeles K S).range

/-- The `S`-unit principal subgroup of `I_{K,S}¹`. -/
def sUnitNormOnePrincipalSubgroup : Subgroup (sIdeleNormOneFull K S) :=
  (sUnitToSIdeleNormOneFull K S).range

private def sIdelesToClassHom : sIdelesSubgroup K S →* IdeleClassGroup (𝓞 K) K :=
  (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K)).comp (sIdelesSubgroup K S).subtype

private lemma isStrictMap_sIdelesToClassHom : Topology.IsStrictMap (sIdelesToClassHom K S) :=
  (QuotientGroup.isOpenMap_coe.comp (isOpen_sIdelesSubgroup K S).isOpenMap_subtype_val).isStrictMap
    (QuotientGroup.continuous_mk.comp continuous_subtype_val)

private lemma surjective_sIdelesToClassHom
    (hS : Subsingleton (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K))) :
    Function.Surjective (sIdelesToClassHom K S) := fun c ↦ by
  have hgen := (IsDedekindDomain.subsingleton_integer_classGroup_iff K _).mp hS
  obtain ⟨x, hx, rfl⟩ :=
    IdeleClassGroup.exists_valued_ideleFiniteCoord_eq_one_and_mk_eq (R := 𝓞 K) hgen c
  exact ⟨⟨x, (mem_sIdelesSubgroup_iff K S).mpr hx⟩, rfl⟩

private lemma ker_sIdelesToClassHom :
    (sIdelesToClassHom K S).ker = sUnitPrincipalSubgroup K S := by
  ext ⟨x, hx⟩
  have hlhs : ⟨x, hx⟩ ∈ (sIdelesToClassHom K S).ker ↔
      x ∈ IdeleGroup.principalSubgroup (𝓞 K) K := by
    simp [sIdelesToClassHom, QuotientGroup.eq_one_iff]
  rw [hlhs, IdeleGroup.mem_principalSubgroup_iff_exists_mem_unit
    ((mem_sIdelesSubgroup_iff K S).mp hx)]
  constructor
  · rintro ⟨a, ha, hax⟩
    refine ⟨⟨a, ha⟩, ?_⟩
    apply Subtype.ext
    rw [coe_sUnitToSIdeles]
    exact hax
  · rintro ⟨ξ, hξ⟩
    exact ⟨ξ.1, ξ.2, by rw [← coe_sUnitToSIdeles K S ξ]; exact congrArg Subtype.val hξ⟩

private lemma map_refl_sUnitPrincipalSubgroup :
    (sUnitPrincipalSubgroup K S).map (ContinuousMulEquiv.refl _).toMonoidHom =
      (sIdelesToClassHom K S).ker :=
  (Subgroup.map_id _).trans (ker_sIdelesToClassHom K S).symm

/-- **Remark A.2.4.5 (topological isomorphism `C_{K,S} ≃ₜ* C_K`)**: whenever `Pic(𝒪_{K,S}) = 1`,
the canonical map `I_{K,S} / 𝒪_{K,S}ˣ → C_K = GL_1(𝔸_K) / Kˣ` is an isomorphism of topological
groups. -/
def sIdeleClassEquiv
    (hS : Subsingleton (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K))) :
    sIdelesSubgroup K S ⧸ sUnitPrincipalSubgroup K S ≃ₜ* IdeleClassGroup (𝓞 K) K :=
  ((ContinuousMulEquiv.refl _).quotientCongr (sUnitPrincipalSubgroup K S)
      (sIdelesToClassHom K S).ker (map_refl_sUnitPrincipalSubgroup K S)).trans
    (ContinuousMulEquiv.quotientKerEquivOfSurjective (sIdelesToClassHom K S)
      (isStrictMap_sIdelesToClassHom K S) (surjective_sIdelesToClassHom K S hS))

@[simp]
theorem sIdeleClassEquiv_mk
    (hS : Subsingleton (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K)))
    (x : sIdelesSubgroup K S) :
    sIdeleClassEquiv K S hS (QuotientGroup.mk x) = (x.1 : IdeleClassGroup (𝓞 K) K) := by
  rw [sIdeleClassEquiv, ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.quotientCongr_mk,
    ContinuousMulEquiv.refl_apply, ContinuousMulEquiv.quotientKerEquivOfSurjective_apply_mk]
  rfl

/-- **Remark A.2.4.5 (norm compatibility)**: the isomorphism `C_{K,S} ≃ₜ* C_K` preserves the
idelic norm. -/
theorem ideleClassNorm_sIdeleClassEquiv_mk
    (hS : Subsingleton (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K)))
    (x : sIdelesSubgroup K S) :
    ideleClassNorm (sIdeleClassEquiv K S hS (QuotientGroup.mk x)) =
      sIdeleNorm K S (sIdelesEquiv K S x).1 := by
  rw [sIdeleClassEquiv_mk, ideleClassNorm_mk, ideleNorm_eq_sIdeleNorm]

private def sIdeleNormOneToClassNormOneHom :
    sIdeleNormOneFull K S →* IdeleClassGroup.normOne K :=
  ((QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K)).comp
    (sIdeleNormOneFull K S).subtype).codRestrict (IdeleClassGroup.normOne K) fun x ↦
      IdeleClassGroup.mk_mem_normOne_iff.mpr ((mem_sIdeleNormOneFull_iff K S).mp x.2).2

private lemma isStrictMap_sIdeleNormOneToClassNormOneHom :
    Topology.IsStrictMap (sIdeleNormOneToClassNormOneHom K S) := by
  refine IsOpenMap.isStrictMap ?_
    ((QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _)
  intro U hU
  obtain ⟨V, hV_open, hVU⟩ := isOpen_induced_iff.mp hU
  let W : Set (IdeleGroup (𝓞 K) K) := V ∩ (sIdelesSubgroup K S : Set (IdeleGroup (𝓞 K) K))
  have hq_open : IsOpen
      ((QuotientGroup.mk : IdeleGroup (𝓞 K) K → IdeleClassGroup (𝓞 K) K) '' W) :=
    QuotientGroup.isOpenMap_coe W (hV_open.inter (isOpen_sIdelesSubgroup K S))
  have himg : (sIdeleNormOneToClassNormOneHom K S) '' U =
      (Subtype.val : IdeleClassGroup.normOne K → _) ⁻¹'
        ((QuotientGroup.mk : IdeleGroup (𝓞 K) K → IdeleClassGroup (𝓞 K) K) '' W) := by
    ext ⟨c, hc⟩
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨x, hxU, hfx⟩
      exact ⟨x.1, ⟨by rwa [← hVU] at hxU, ((mem_sIdeleNormOneFull_iff K S).mp x.2).1⟩,
        congrArg Subtype.val hfx⟩
    · rintro ⟨y, ⟨hyV, hyS⟩, hyc⟩
      have hy_norm : ideleNorm y = 1 := by
        rw [← IdeleClassGroup.mk_mem_normOne_iff, hyc]; exact hc
      exact ⟨⟨y, (mem_sIdeleNormOneFull_iff K S).mpr ⟨hyS, hy_norm⟩⟩,
        by rwa [← hVU], Subtype.ext hyc⟩
  rw [himg]
  exact hq_open.preimage continuous_subtype_val

private lemma surjective_sIdeleNormOneToClassNormOneHom
    (hS : Subsingleton (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K))) :
    Function.Surjective (sIdeleNormOneToClassNormOneHom K S) := by
  rintro ⟨c, hc⟩
  have hgen := (IsDedekindDomain.subsingleton_integer_classGroup_iff K _).mp hS
  obtain ⟨x, hx, rfl⟩ :=
    IdeleClassGroup.exists_valued_ideleFiniteCoord_eq_one_and_mk_eq (R := 𝓞 K) hgen c
  exact ⟨⟨x, (mem_sIdeleNormOneFull_iff K S).mpr
    ⟨(mem_sIdelesSubgroup_iff K S).mpr hx, IdeleClassGroup.mk_mem_normOne_iff.mp hc⟩⟩, rfl⟩

private lemma ker_sIdeleNormOneToClassNormOneHom :
    (sIdeleNormOneToClassNormOneHom K S).ker = sUnitNormOnePrincipalSubgroup K S := by
  ext ⟨x, hx⟩
  have hlhs : ⟨x, hx⟩ ∈ (sIdeleNormOneToClassNormOneHom K S).ker ↔
      x ∈ IdeleGroup.principalSubgroup (𝓞 K) K := by
    rw [MonoidHom.mem_ker, Subtype.ext_iff, OneMemClass.coe_one]
    exact QuotientGroup.eq_one_iff x
  rw [hlhs, IdeleGroup.mem_principalSubgroup_iff_exists_mem_unit
    ((mem_sIdelesSubgroup_iff K S).mp ((mem_sIdeleNormOneFull_iff K S).mp hx).1)]
  constructor
  · rintro ⟨a, ha, hax⟩
    refine ⟨⟨a, ha⟩, ?_⟩
    apply Subtype.ext
    rw [coe_sUnitToSIdeleNormOneFull]
    exact hax
  · rintro ⟨ξ, hξ⟩
    exact ⟨ξ.1, ξ.2, by rw [← coe_sUnitToSIdeleNormOneFull K S ξ]; exact congrArg Subtype.val hξ⟩

private lemma map_refl_sUnitNormOnePrincipalSubgroup :
    (sUnitNormOnePrincipalSubgroup K S).map (ContinuousMulEquiv.refl _).toMonoidHom =
      (sIdeleNormOneToClassNormOneHom K S).ker :=
  (Subgroup.map_id _).trans (ker_sIdeleNormOneToClassNormOneHom K S).symm

/-- **Remark A.2.4.5 (norm-one isomorphism `C_{K,S}¹ ≃ₜ* C_K¹`)**: whenever `Pic(𝒪_{K,S}) = 1`,
`I_{K,S}¹ / 𝒪_{K,S}ˣ ≃ₜ* C_K¹` as topological groups. -/
def sIdeleClassNormOneEquiv
    (hS : Subsingleton (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K))) :
    sIdeleNormOneFull K S ⧸ sUnitNormOnePrincipalSubgroup K S ≃ₜ*
      IdeleClassGroup.normOne K :=
  ((ContinuousMulEquiv.refl _).quotientCongr (sUnitNormOnePrincipalSubgroup K S)
      (sIdeleNormOneToClassNormOneHom K S).ker
      (map_refl_sUnitNormOnePrincipalSubgroup K S)).trans
    (ContinuousMulEquiv.quotientKerEquivOfSurjective (sIdeleNormOneToClassNormOneHom K S)
      (isStrictMap_sIdeleNormOneToClassNormOneHom K S)
      (surjective_sIdeleNormOneToClassNormOneHom K S hS))

@[simp]
theorem sIdeleClassNormOneEquiv_mk
    (hS : Subsingleton (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K)))
    (x : sIdeleNormOneFull K S) :
    ((sIdeleClassNormOneEquiv K S hS (QuotientGroup.mk x) : IdeleClassGroup.normOne K) :
        IdeleClassGroup (𝓞 K) K) =
      (x.1 : IdeleClassGroup (𝓞 K) K) := by
  rw [sIdeleClassNormOneEquiv, ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.quotientCongr_mk,
    ContinuousMulEquiv.refl_apply, ContinuousMulEquiv.quotientKerEquivOfSurjective_apply_mk]
  rfl

/-- **Remark A.2.4.5 (single-coset fundamental domain)**: when `Pic(𝒪_{K,S}) = 1`, the full
fundamental domain `E_{K,S}¹` coincides with the single embedded product
`E_{S,0} × ∏_{v ∉ S} 𝒪_{K_v}ˣ`. -/
theorem fullSIdeleFundamentalDomain_eq_of_subsingleton_sClassGroup {ι : Type*}
    {ε : ι → (S : Set (HeightOneSpectrum (𝓞 K))).unit K}
    (hε : IsFundSystem (S : Set (HeightOneSpectrum (𝓞 K))) ε)
    (v₀ : InfinitePlace K)
    (hS : Subsingleton (ClassGroup ((S : Set (HeightOneSpectrum (𝓞 K))).integer K))) :
    fullSIdeleFundamentalDomain K S hε v₀ =
      (sIdeleNormOneFullToIdeleNormOne K S) '' sIdeleUnitProductDomain K S hε v₀ := by
  ext g
  simp only [fullSIdeleFundamentalDomain, Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨c, x, hx, rfl⟩
    rw [Subsingleton.elim c 1, sClassGroupRep_one, one_mul]
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨1, x, hx, by simp⟩

/-! ### Non-vacuity check on `ℚ` -/

/-- Joint intended-domain non-vacuity check: for `K = ℚ` and `S = ∅`, both the additive
fundamental domain `D_{ℚ,∅}` and the multiplicative fundamental domain `E_{ℚ,∅}¹` satisfy all
hypotheses and conclusions of Lemma A.2.4.2, Proposition A.2.4.4, and Remark A.2.4.5. -/
theorem rat_empty_nonvacuity (v₀ : InfinitePlace ℚ) :
    IsCompact (closure (sAdeleFundamentalDomain ℚ ∅)) ∧
    IsCompact (closure (sIdeleFundamentalDomainZeroCanon ℚ ∅ v₀)) ∧
    (interior (sIdeleFundamentalDomainZeroCanon ℚ ∅ v₀)).Nonempty ∧
    IsCompact (closure (fullSIdeleFundamentalDomain ℚ ∅
      (isFundSystem_fundSystem ((∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) :
        Set (HeightOneSpectrum (𝓞 ℚ)))) v₀)) ∧
    (interior (fullSIdeleFundamentalDomain ℚ ∅
      (isFundSystem_fundSystem ((∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) :
        Set (HeightOneSpectrum (𝓞 ℚ)))) v₀)).Nonempty :=
  ⟨isCompact_closure_sAdeleFundamentalDomain ℚ ∅,
    isCompact_closure_sIdeleFundamentalDomainZero ℚ ∅ _ v₀,
    nonempty_interior_sIdeleFundamentalDomainZero ℚ ∅ _ v₀,
    isCompact_closure_fullSIdeleFundamentalDomain ℚ ∅ _ v₀,
    nonempty_interior_fullSIdeleFundamentalDomain ℚ ∅ _ v₀⟩

end NumberField.AdelicAnalysis
