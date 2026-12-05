/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Reciprocity
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Transfer
public import TauCeti.NumberTheory.LocalField.WorkedExamples.UnramifiedQuadratic

import TauCeti.Topology.Algebra.Group.Transfer

/-!
# Relative Local Weil Groups and Norm–Transfer Duality

For a finite valuative extension `L/K` of nonarchimedean local fields embedded via
`ι : L →ₐ[K] SeparableClosure K`, we prove unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) that `weilTransfer K L ι` is an open topological embedding,
construct covariant (`PaperLib.NumberTheory.ClassFieldTheory.weilTransferAbelianization`) and
contravariant (`PaperLib.NumberTheory.ClassFieldTheory.weilAbelianizationTransfer`) maps between
`W_L^{ab}` and `W_K^{ab}` satisfying the `[L : K]`-power law and norm/inclusion/restriction
compatibility with `weilArtinMap`, and construct the relative local Weil group
`PaperLib.NumberTheory.ClassFieldTheory.RelativeWeilGroup K L ι`
(`1 → W_L^{ab} → W(L/K) → Gal(L/K) → 1`) for finite Galois `L/K` with
`W_K^{ab} ≃ₜ* W(L/K)^{ab}` (and `Kˣ ≃ₜ* W(L/K)^{ab}`, open subgroup `Lˣ`, in `CharZero K`).

## Main definitions

* `PaperLib.NumberTheory.ClassFieldTheory.weilTransferRangeEquiv`: the topological group isomorphism
  `W_L ≃ₜ* range (weilTransfer K L ι)`.
* `PaperLib.NumberTheory.ClassFieldTheory.weilTransferAbelianization`: the covariant continuous
  homomorphism `W_L^{ab} →ₜ* W_K^{ab}` induced by `weilTransfer K L ι`.
* `PaperLib.NumberTheory.ClassFieldTheory.weilAbelianizationTransfer`: the contravariant continuous
  transfer `W_K^{ab} →ₜ* W_L^{ab}`.
* `PaperLib.NumberTheory.ClassFieldTheory.weilRestrictAbelianization`: the abelianized Weil
  restriction `W_K^{ab} →* Gal(L/K)^{ab}` for normal `L/K`.
* `PaperLib.NumberTheory.ClassFieldTheory.relativeWeilCommutator` and
  `PaperLib.NumberTheory.ClassFieldTheory.RelativeWeilGroup`: the closed commutator subgroup
  `C_{L/K} = closure [Ω_{L/K}, Ω_{L/K}] ≤ W_K` and the relative local Weil group
  `W(L/K) = W_K ⧸ C_{L/K}`.
* `PaperLib.NumberTheory.ClassFieldTheory.relativeWeilMk`,
  `PaperLib.NumberTheory.ClassFieldTheory.relativeWeilInl`,
  `PaperLib.NumberTheory.ClassFieldTheory.relativeWeilProj`: the quotient projection
  `W_K →ₜ* W(L/K)` and exact-sequence maps `1 → W_L^{ab} → W(L/K) → Gal(L/K) → 1`.
* `PaperLib.NumberTheory.ClassFieldTheory.relativeWeilAbelianizationEquiv`: the topological
  abelianization isomorphism `W_K^{ab} ≃ₜ* W(L/K)^{ab}`.
* `PaperLib.NumberTheory.ClassFieldTheory.unitsToRelativeWeil` and
  `PaperLib.NumberTheory.ClassFieldTheory.localRelativeWeilArtinEquiv`: the reciprocity map
  `Lˣ →ₜ* W(L/K)` and isomorphism `Kˣ ≃ₜ* W(L/K)^{ab}` in characteristic zero.

## Main results

* `PaperLib.NumberTheory.ClassFieldTheory.isOpenEmbedding_weilTransfer`: `weilTransfer K L ι` is an
  open topological embedding onto an open subgroup of index `[L : K]`.
* `PaperLib.NumberTheory.ClassFieldTheory.weilTransferAbelianization_weilAbelianizationTransfer`:
  the degree power law `τ_{L/K}^{ab} (Ver (z)) = z ^ [L : K]`.
* `PaperLib.NumberTheory.ClassFieldTheory.weilTransferAbelianization_weilArtinMap`,
  `PaperLib.NumberTheory.ClassFieldTheory.weilAbelianizationTransfer_weilArtinMap`,
  `PaperLib.NumberTheory.ClassFieldTheory.weilRestrictAbelianization_weilArtinMap`, and
  `PaperLib.NumberTheory.ClassFieldTheory.ker_weilRestrictAbelianization`: norm, inclusion–transfer,
  and restriction compatibility of `weilArtinMap` and exactness of
  `W_L^{ab} → W_K^{ab} → Gal(L/K)^{ab} → 1`.
* `PaperLib.NumberTheory.ClassFieldTheory.isOpenEmbedding_relativeWeilInl`,
  `PaperLib.NumberTheory.ClassFieldTheory.surjective_relativeWeilProj`, and
  `PaperLib.NumberTheory.ClassFieldTheory.ker_relativeWeilProj`: exactness and topology of
  `1 → W_L^{ab} → W(L/K) → Gal(L/K) → 1`.
* `PaperLib.NumberTheory.ClassFieldTheory.isOpenEmbedding_unitsToRelativeWeil`,
  `PaperLib.NumberTheory.ClassFieldTheory.localRelativeWeilArtinEquiv_symm_mk_unitsToRelativeWeil`,
  and
  `PaperLib.NumberTheory.ClassFieldTheory.not_isMulCommutative_relativeWeilGroup_of_even_finrank`:
  characteristic-zero reciprocity and non-commutativity of even-degree relative Weil groups,
  illustrated over `ℚ_[2]` and `UnramifiedQuadratic`.

## References

* [J.-P. Serre, *Corps locaux*][serre1968] (1968), Publications de l'Université de Nancago VIII, Ch.
  XI & Ch. XIII, MR354618.
* [J. W. S. Cassels, *Local Fields*][cassels1986local] (1986), London Mathematical Society Student
  Texts, Ch. 7--8, doi:10.1017/cbo9781139171885.
* [J. Neukirch, *Algebraic Number Theory*][Neukirch1992] (1999), Grundlehren der mathematischen
  Wissenschaften 322, Ch. V, §2 & Ch. VII, doi:10.1007/978-3-662-03983-0, ISBN 3-540-65399-6.

## Tags

local class field theory, Weil group, relative Weil group, transfer, Artin reciprocity
-/

public section

namespace PaperLib.NumberTheory.ClassFieldTheory

open Topology TauCeti TauCeti.ClassFieldTheory
open scoped commutatorElement

noncomputable section

private theorem transfer_comap_eq_of_index_eq {G₁ G₂ A : Type*} [Group G₁] [Group G₂] [CommGroup A]
    (f : G₁ →* G₂) {H₁ : Subgroup G₁} {H₂ : Subgroup G₂} [H₁.FiniteIndex] [H₂.FiniteIndex]
    (hH : H₁ = H₂.comap f) (hind : H₁.index = H₂.index) (φ₁ : H₁ →* A) (φ₂ : H₂ →* A)
    (hφ : ∀ u : H₁, φ₁ u = φ₂ ⟨f u, Subgroup.mem_comap.mp (hH ▸ u.2)⟩) (g : G₁) :
    φ₁.transfer g = φ₂.transfer (f g) := by
  let _ := H₁.fintypeQuotientOfFiniteIndex
  let _ := H₂.fintypeQuotientOfFiniteIndex
  have hinj : Function.Injective (fun q : G₁ ⧸ H₁ ↦ (f q.out : G₂ ⧸ H₂)) := fun q₁ q₂ h ↦ by
    have hrel : (f q₁.out)⁻¹ * f q₂.out ∈ H₂ := QuotientGroup.eq.mp h
    rw [← map_inv, ← map_mul, ← Subgroup.mem_comap, ← hH] at hrel
    rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂]; exact QuotientGroup.eq.mpr hrel
  have hcard : Fintype.card (G₁ ⧸ H₁) = Fintype.card (G₂ ⧸ H₂) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Subgroup.index, ← Subgroup.index,
      hind]
  have hbij := (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩
  have hπ₁ := QuotientGroup.mk_out_smul (H := H₁) g
  have hπ₂ (q : G₁ ⧸ H₁) : (f (g • q).out : G₂ ⧸ H₂) = (f g * f q.out : G₂) := by
    have h : f ((g • q).out⁻¹ * (g * q.out)) ∈ H₂ :=
      Subgroup.mem_comap.mp (hH ▸ QuotientGroup.eq.mp (hπ₁ q))
    rw [map_mul, map_inv, map_mul] at h; exact QuotientGroup.eq.mpr h
  rw [MonoidHom.transfer_eq_prod_of_bijective φ₁ (fun q : G₁ ⧸ H₁ ↦ q.out) (by simp) g (g • ·) hπ₁,
    MonoidHom.transfer_eq_prod_of_bijective φ₂ (fun q : G₁ ⧸ H₁ ↦ f q.out) hbij (f g) (g • ·) hπ₂]
  exact Fintype.prod_congr _ _ fun q ↦ (hφ _).trans (congrArg φ₂ (Subtype.ext (by simp)))

/-! ### Topological open embedding of `weilTransfer` and abelianized transfer -/

section WeilTransferTopology

universe u v

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (L : Type v) [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] (ι : L →ₐ[K] SeparableClosure K)

/-- The image of `weilTransfer K L ι` has finite index `[L : K]` in `W_K`. -/
scoped instance instFiniteIndexRangeWeilTransfer : (weilTransfer K L ι).range.FiniteIndex :=
  ⟨by rw [index_range_weilTransfer]; exact Module.finrank_pos.ne'⟩

/-- The Weil transfer `W_L →* W_K` is a topological embedding. -/
theorem isEmbedding_weilTransfer : IsEmbedding (weilTransfer K L ι) := by
  have : CompactSpace (inertiaSubgroup L) :=
    isCompact_iff_compactSpace.1 (isClosed_inertiaSubgroup L).isCompact
  have hpre : (weilTransfer K L ι) ⁻¹' Set.range (inertiaToWeil K) = Set.range (inertiaToWeil L) :=
    Set.ext fun w ↦ by
      rw [← MonoidHom.coe_range, ← MonoidHom.coe_range, range_inertiaToWeil, range_inertiaToWeil,
        Set.mem_preimage, SetLike.mem_coe, SetLike.mem_coe, Subgroup.mem_comap, Subgroup.mem_comap,
        weilToAbsolute_weilTransfer, absoluteGaloisGroupExtend_mem_inertiaSubgroup_iff]
  exact (weilTransfer K L ι).isEmbedding_of_isCompact_preimage (continuous_weilTransfer K L ι)
    (injective_weilTransfer K L ι) ((isOpenEmbedding_inertiaToWeil K).isOpen_range.mem_nhds
      ⟨1, map_one _⟩) (hpre ▸ isCompact_range (isOpenEmbedding_inertiaToWeil L).continuous)

/-- The Weil transfer `W_L →* W_K` along a finite valuative extension `L/K` is an open topological
embedding onto an open subgroup of index `[L : K]`. -/
theorem isOpenEmbedding_weilTransfer : IsOpenEmbedding (weilTransfer K L ι) :=
  ⟨isEmbedding_weilTransfer K L ι,
    MonoidHom.coe_range (weilTransfer K L ι) ▸ isOpen_range_weilTransfer K L ι⟩

/-- The Weil transfer `W_L →* W_K` is an open map for the Weil topologies. -/
theorem isOpenMap_weilTransfer : IsOpenMap (weilTransfer K L ι) :=
  (isOpenEmbedding_weilTransfer K L ι).isOpenMap

/-- The topological group isomorphism `W_L ≃ₜ* range (weilTransfer K L ι)`. -/
def weilTransferRangeEquiv : WeilGroup L ≃ₜ* (weilTransfer K L ι).range :=
  ContinuousMonoidHom.equivRangeOfIsEmbedding
    ⟨weilTransfer K L ι, continuous_weilTransfer K L ι⟩ (isEmbedding_weilTransfer K L ι)

/-- Unfolded formula for `weilTransferRangeEquiv`. -/
theorem weilTransferRangeEquiv_def :
    weilTransferRangeEquiv K L ι = ContinuousMonoidHom.equivRangeOfIsEmbedding
      ⟨weilTransfer K L ι, continuous_weilTransfer K L ι⟩ (isEmbedding_weilTransfer K L ι) := (rfl)

/-- Coercing `weilTransferRangeEquiv K L ι w` to `WeilGroup K` recovers `weilTransfer K L ι w`. -/
@[simp, grind =] theorem coe_weilTransferRangeEquiv_apply (w : WeilGroup L) :
    (weilTransferRangeEquiv K L ι w : WeilGroup K) = weilTransfer K L ι w :=
  congrArg Subtype.val (ContinuousMonoidHom.equivRangeOfIsEmbedding_apply
    ⟨weilTransfer K L ι, continuous_weilTransfer K L ι⟩ (isEmbedding_weilTransfer K L ι) w)

/-- Applying `(weilTransferRangeEquiv K L ι).symm` to the image of `w` recovers `w`. -/
@[simp, grind =] theorem weilTransferRangeEquiv_symm_apply_weilTransfer (w : WeilGroup L) :
    (weilTransferRangeEquiv K L ι).symm ⟨weilTransfer K L ι w, ⟨w, rfl⟩⟩ = w :=
  ContinuousMonoidHom.equivRangeOfIsEmbedding_symm_apply
    ⟨weilTransfer K L ι, continuous_weilTransfer K L ι⟩ (isEmbedding_weilTransfer K L ι) w

/-- Applying `weilTransfer K L ι` to `(weilTransferRangeEquiv K L ι).symm u` recovers `u`. -/
@[simp, grind =] theorem weilTransfer_weilTransferRangeEquiv_symm (u : (weilTransfer K L ι).range) :
    weilTransfer K L ι ((weilTransferRangeEquiv K L ι).symm u) = u := by
  rw [← coe_weilTransferRangeEquiv_apply, ContinuousMulEquiv.apply_symm_apply]

/-- The covariant continuous map `W_L^{ab} →ₜ* W_K^{ab}` induced by `weilTransfer K L ι`. -/
def weilTransferAbelianization :
    TopologicalAbelianization (WeilGroup L) →ₜ* TopologicalAbelianization (WeilGroup K) :=
  ⟨TopologicalAbelianization.map (weilTransfer K L ι) (continuous_weilTransfer K L ι),
    TopologicalAbelianization.continuous_map (weilTransfer K L ι) (continuous_weilTransfer K L ι)⟩

/-- Unfolded formula for the underlying monoid homomorphism of `weilTransferAbelianization`. -/
theorem weilTransferAbelianization_def : (weilTransferAbelianization K L ι).toMonoidHom =
    TopologicalAbelianization.map (weilTransfer K L ι) (continuous_weilTransfer K L ι) := (rfl)

/-- Evaluating `weilTransferAbelianization` on the abelianization class of `w : WeilGroup L`. -/
@[simp, grind =] theorem weilTransferAbelianization_mk (w : WeilGroup L) :
    weilTransferAbelianization K L ι (w : TopologicalAbelianization (WeilGroup L)) =
      (weilTransfer K L ι w : TopologicalAbelianization (WeilGroup K)) :=
  TopologicalAbelianization.map_mk _ _ w

/-- `weilTransferAbelianization` commutes with `W_L^{ab} → G_L^{ab}` and `W_K^{ab} → G_K^{ab}`. -/
@[simp, grind =] theorem weilToAbsoluteAbelianization_weilTransferAbelianization
    (z : TopologicalAbelianization (WeilGroup L)) :
    weilToAbsoluteAbelianization K (weilTransferAbelianization K L ι z) =
      TopologicalAbelianization.map (absoluteGaloisGroupExtend K L ι)
        (continuous_absoluteGaloisGroupExtend K L ι) (weilToAbsoluteAbelianization L z) :=
  QuotientGroup.induction_on z fun w ↦ by
    rw [weilTransferAbelianization_mk, weilToAbsoluteAbelianization_mk,
      weilToAbsoluteAbelianization_mk, TopologicalAbelianization.map_mk,
      weilToAbsolute_weilTransfer]

/-- Along `weilTransferAbelianization`, the abelianized Weil degree is raised to `f(L/K)`. -/
@[simp, grind =] theorem weilDegreeAbelianization_weilTransferAbelianization
    (z : TopologicalAbelianization (WeilGroup L)) :
    weilDegreeAbelianization K (weilTransferAbelianization K L ι z) =
      weilDegreeAbelianization L z ^ inertiaDegree K L :=
  QuotientGroup.induction_on z fun w ↦ by
    rw [weilTransferAbelianization_mk, weilDegreeAbelianization_mk, weilDegreeAbelianization_mk,
      weilDegree_weilTransfer]

/-- The closed commutator subgroup of `W_K` lies in the kernel of the transfer into `W_L^{ab}`. -/
theorem topologicalClosure_commutator_le_ker_transfer :
    (commutator (WeilGroup K)).topologicalClosure ≤
      (MonoidHom.transfer
        ((QuotientGroup.mk' (commutator (WeilGroup L)).topologicalClosure).comp
          (weilTransferRangeEquiv K L ι).symm.toMulEquiv.toMonoidHom)).ker :=
  TopologicalAbelianization.topologicalClosure_commutator_le_ker
    ⟨_, TauCeti.continuous_transfer (isOpen_range_weilTransfer K L ι)
      (QuotientGroup.continuous_mk.comp (weilTransferRangeEquiv K L ι).symm.continuous)⟩

/-- The contravariant continuous transfer `W_K^{ab} →ₜ* W_L^{ab}` lifted from `MonoidHom.transfer`
into `range (weilTransfer K L ι) ≃ₜ* W_L`. -/
def weilAbelianizationTransfer :
    TopologicalAbelianization (WeilGroup K) →ₜ* TopologicalAbelianization (WeilGroup L) :=
  TopologicalAbelianization.lift ⟨MonoidHom.transfer
      ((QuotientGroup.mk' (commutator (WeilGroup L)).topologicalClosure).comp
        (weilTransferRangeEquiv K L ι).symm.toMulEquiv.toMonoidHom),
    TauCeti.continuous_transfer (isOpen_range_weilTransfer K L ι)
      (QuotientGroup.continuous_mk.comp (weilTransferRangeEquiv K L ι).symm.continuous)⟩

/-- Unfolded formula for the underlying monoid homomorphism of `weilAbelianizationTransfer`. -/
theorem weilAbelianizationTransfer_def : (weilAbelianizationTransfer K L ι).toMonoidHom =
    QuotientGroup.lift (commutator (WeilGroup K)).topologicalClosure
      (MonoidHom.transfer
        ((QuotientGroup.mk' (commutator (WeilGroup L)).topologicalClosure).comp
          (weilTransferRangeEquiv K L ι).symm.toMulEquiv.toMonoidHom))
      (topologicalClosure_commutator_le_ker_transfer K L ι) :=
  MonoidHom.ext fun z ↦ QuotientGroup.induction_on z fun w ↦
    (TopologicalAbelianization.lift_mk _ w).trans (QuotientGroup.lift_mk' _ _ w).symm

/-- Evaluating `weilAbelianizationTransfer` on the abelianization class of `w : WeilGroup K`. -/
@[simp, grind =] theorem weilAbelianizationTransfer_mk (w : WeilGroup K) :
    weilAbelianizationTransfer K L ι (w : TopologicalAbelianization (WeilGroup K)) =
      MonoidHom.transfer
        ((QuotientGroup.mk' (commutator (WeilGroup L)).topologicalClosure).comp
          (weilTransferRangeEquiv K L ι).symm.toMulEquiv.toMonoidHom) w :=
  TopologicalAbelianization.lift_mk _ w

/-- **Degree power law for the abelianized Weil transfer**: composing `weilAbelianizationTransfer`
with `weilTransferAbelianization` raises every element of `W_K^{ab}` to `[L : K]`. -/
@[simp, grind =] theorem weilTransferAbelianization_weilAbelianizationTransfer
    (z : TopologicalAbelianization (WeilGroup K)) :
    weilTransferAbelianization K L ι (weilAbelianizationTransfer K L ι z) =
      z ^ Module.finrank K L :=
  QuotientGroup.induction_on z fun w ↦ by
    let Ω := (weilTransfer K L ι).range
    let _ := Ω.fintypeQuotientOfFiniteIndex
    have hcard : Fintype.card (WeilGroup K ⧸ Ω) = Module.finrank K L := by
      rw [← Nat.card_eq_fintype_card, ← Subgroup.index, index_range_weilTransfer]
    let φ := (QuotientGroup.mk' (commutator (WeilGroup L)).topologicalClosure).comp
      (weilTransferRangeEquiv K L ι).symm.toMulEquiv.toMonoidHom
    have hcoe : weilTransferAbelianization K L ι (φ.transfer w) =
        (weilTransferAbelianization K L ι).toMonoidHom (φ.transfer w) := rfl
    rw [weilAbelianizationTransfer_mk, hcoe, weilTransferAbelianization_def, ← MonoidHom.comp_apply,
      ← MonoidHom.transfer_comp,
      MonoidHom.transfer_eq_prod_of_bijective _ (fun q : WeilGroup K ⧸ Ω ↦ q.out) (by simp) w
        (w • ·) (QuotientGroup.mk_out_smul w)]
    have hterm (q : WeilGroup K ⧸ Ω) :
        ((TopologicalAbelianization.map (weilTransfer K L ι) (continuous_weilTransfer K L ι)).comp
          φ) ⟨(w • q).out⁻¹ * (w * q.out), QuotientGroup.eq.mp (QuotientGroup.mk_out_smul w q)⟩ =
          ((w • q).out : TopologicalAbelianization (WeilGroup K))⁻¹ *
            ((w : TopologicalAbelianization (WeilGroup K)) *
              (q.out : TopologicalAbelianization (WeilGroup K))) := by
      simp only [φ, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        TopologicalAbelianization.map_mk, MulEquiv.coe_toMonoidHom]
      exact (congrArg _ (weilTransfer_weilTransferRangeEquiv_symm K L ι _)).trans (by
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_mul])
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    have hperm : ∏ q : WeilGroup K ⧸ Ω, ((w • q).out : TopologicalAbelianization (WeilGroup K)) =
        ∏ q : WeilGroup K ⧸ Ω, (q.out : TopologicalAbelianization (WeilGroup K)) :=
      Fintype.prod_equiv (MulAction.toPerm w) _ _ fun _ ↦ rfl
    rw [hperm, Finset.prod_const, Finset.card_univ, hcard, mul_left_comm, inv_mul_cancel, mul_one]

end WeilTransferTopology

/-! ### Norm, inclusion–transfer, and restriction compatibility of `weilArtinMap` -/

section GaloisTransferHelper

open NormalLayer

variable {K : Type} [Field K] (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
  (ι : L →ₐ[K] SeparableClosure K)

private def galoisTransferBase :
    AbsoluteGaloisGroup K →* TopologicalAbelianization (AbsoluteGaloisGroup L) :=
  MonoidHom.transfer
    ((QuotientGroup.mk' (commutator (AbsoluteGaloisGroup L)).topologicalClosure).comp
      (galoisSubgroupEquiv K L ι).symm.toMulEquiv.toMonoidHom)

private theorem abelianizationRestrict_galoisTransferBase_eq
    (W : OpenNormalSubgroup (AbsoluteGaloisGroup K)) (hW : W ≤ (galoisSubgroup K L ι).toSubgroup)
    (σ : AbsoluteGaloisGroup K) :
    (localFormationLayerEquiv K L ι
        (ofOpenNormal (W.comap (localFormationHom K L ι)
          (continuous_localFormationHom K L ι)))).galEquiv.abelianizationCongr.toAdditive
      (abelianizationRestrict (W.comap (localFormationHom K L ι)
        (continuous_localFormationHom K L ι)) (Additive.ofMul (galoisTransferBase L ι σ))) =
      (layerRestriction_localFormationMap K L ι W hW).transferHom
        (Additive.ofMul (Group.Abelianization.of
          ((⟨σ, by simp⟩ : (ofOpenNormal W).ground) : (ofOpenNormal W).Gal))) := by
  -- Step 1: Align the open-normal subgroups of `G_L` and `G_K` along `localFormationHom` and `qW`.
  let V' := W.comap (localFormationHom K L ι) (continuous_localFormationHom K L ι)
  let T := layerRestriction_localFormationMap K L ι W hW
  let eL := (localFormationLayerEquiv K L ι (ofOpenNormal V')).galEquiv
  let ρ := MonoidHom.toAdditive.symm (abelianizationRestrict V')
  let qW := (galOfOpenNormalEquiv W).symm.toMonoidHom.comp (QuotientGroup.mk' W.toSubgroup)
  have hq (g : AbsoluteGaloisGroup K) :
      qW g = ((⟨g, by simp⟩ : (ofOpenNormal W).ground) : (ofOpenNormal W).Gal) :=
    (galOfOpenNormalEquiv W).symm_apply_eq.mpr (galOfOpenNormalEquiv_mk W ⟨g, by simp⟩).symm
  have hcomap : (galoisSubgroup K L ι).toSubgroup = T.galHom.range.comap qW :=
    Subgroup.ext fun u ↦ by
      rw [Subgroup.mem_comap, hq u, T.mk_mem_range_galHom_iff, ← OpenSubgroup.mem_toSubgroup,
        localFormationMap_ofOpenNormal_ground_toSubgroup]
  have hind : (galoisSubgroup K L ι).toSubgroup.index = T.galHom.range.index := by
    rw [hcomap, Subgroup.index_comap_of_surjective _
      ((galOfOpenNormalEquiv W).symm.surjective.comp (QuotientGroup.mk'_surjective W.toSubgroup))]
  let _ : T.galHom.range.FiniteIndex := inferInstance
  -- Step 2: Transport the profinite transfer along `qW` into the finite quotient layer.
  let θ := (QuotientGroup.mk' (commutator (AbsoluteGaloisGroup L)).topologicalClosure).comp
    (galoisSubgroupEquiv K L ι).symm.toMulEquiv.toMonoidHom
  let χ := eL.abelianizationCongr.toMonoidHom.comp ρ
  let ψ₂ := Group.Abelianization.of.comp (MonoidHom.ofInjective T.galHom_injective).symm.toMonoidHom
  have htrc : (χ.comp θ).transfer σ = χ (θ.transfer σ) :=
    DFunLike.congr_fun (MonoidHom.transfer_comp θ χ) σ
  have htr : (χ.comp θ).transfer σ = ψ₂.transfer (qW σ) := by
    refine transfer_comap_eq_of_index_eq qW hcomap hind (χ.comp θ) ψ₂ (fun u ↦ ?_) σ
    dsimp only [χ, θ, ψ₂]
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, QuotientGroup.mk'_apply]
    change eL.abelianizationCongr (ρ (((galoisSubgroupEquiv K L ι).symm u : AbsoluteGaloisGroup L) :
      TopologicalAbelianization (AbsoluteGaloisGroup L))) = _
    have hρ : ρ (((galoisSubgroupEquiv K L ι).symm u : AbsoluteGaloisGroup L) :
        TopologicalAbelianization (AbsoluteGaloisGroup L)) =
        Group.Abelianization.of ((⟨(galoisSubgroupEquiv K L ι).symm u, by simp⟩ :
          (ofOpenNormal V').ground) : (ofOpenNormal V').Gal) :=
      congrArg Additive.toMul
        (abelianizationRestrict_mk V' ⟨(galoisSubgroupEquiv K L ι).symm u, by simp⟩)
    rw [hρ, Group.abelianizationCongr_of]
    refine congrArg Group.Abelianization.of (T.galHom_injective ?_)
    rw [MonoidHom.apply_ofInjective_symm]
    have heL := localFormationLayerEquiv_galEquiv_mk K L ι (ofOpenNormal V')
      ⟨(galoisSubgroupEquiv K L ι).symm u, by simp⟩
      ⟨u, by
        rw [← OpenSubgroup.mem_toSubgroup, localFormationMap_ofOpenNormal_ground_toSubgroup]
        exact u.2⟩ (by simp [localFormationHom_apply])
    exact ((congrArg T.galHom heL).trans (T.galHom_mk _)).trans (hq u).symm
  -- Step 3: Conclude by identifying `ψ₂.transfer (qW σ)` with `T.transferHom`.
  have h1 : eL.abelianizationCongr.toAdditive
      (abelianizationRestrict V' (Additive.ofMul (galoisTransferBase L ι σ))) =
      Additive.ofMul (χ (θ.transfer σ)) := by rw [MulEquiv.toAdditive_apply_apply]; rfl
  exact (h1.trans (congrArg Additive.ofMul
    (htrc.symm.trans (htr.trans (congrArg ψ₂.transfer (hq σ)))))).trans (T.transferHom_of _).symm

end GaloisTransferHelper

section WeilArtinFunctoriality

open NormalLayer

variable (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
  [ValuativeExtension K L] [FiniteDimensional K L] (ι : L →ₐ[K] SeparableClosure K)

/-- **Norm compatibility of the local Weil Artin map**: `weilTransferAbelianization K L ι` maps
`weilArtinMap L y` to `weilArtinMap K (Algebra.normUnits K y)`. -/
@[simp, grind =] theorem weilTransferAbelianization_weilArtinMap (y : Lˣ) :
    weilTransferAbelianization K L ι (weilArtinMap L y) =
      weilArtinMap K (Algebra.normUnits K y) := by
  apply injective_weilToAbsoluteAbelianization K
  obtain ⟨τ, hτ⟩ := QuotientGroup.mk_surjective (artinMap L y)
  rw [weilToAbsoluteAbelianization_weilTransferAbelianization,
    weilToAbsoluteAbelianization_weilArtinMap, weilToAbsoluteAbelianization_weilArtinMap, ← hτ,
    TopologicalAbelianization.map_mk]; exact artinMap_norm L ι y τ hτ

private theorem galoisTransferBase_eq_absoluteArtinMap (x : Kˣ) (σ : Field.absoluteGaloisGroup K)
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization K) = artinMap K x) :
    Additive.ofMul (galoisTransferBase L ι (absoluteGaloisGroupRestrictEquiv K σ)) =
      (localClassFormation L).absoluteArtinMap
        (unitsLevelEquiv (Algebra.ofId L (SeparableClosure L))
          (fixedField_toSubgroup_top_eq_fieldRange L)
          (Additive.ofMul (Units.map (algebraMap K L : K →* L) x))) := by
  -- Step 1: Identify `σ'` with `(localClassFormation K).absoluteArtinMap x` and reduce to `U'`.
  set σ' := absoluteGaloisGroupRestrictEquiv K σ
  have habs : (localClassFormation K).absoluteArtinMap
      (unitsLevelEquiv (Algebra.ofId K (SeparableClosure K))
        (fixedField_toSubgroup_top_eq_fieldRange K) (Additive.ofMul x)) =
      Additive.ofMul ((σ' : AbsoluteGaloisGroup K) :
        TopologicalAbelianization (AbsoluteGaloisGroup K)) :=
    Additive.toMul.injective <|
      (absoluteGaloisGroupRestrictEquiv K).symm.topologicalAbelianizationCongr.injective <| by
        rw [← artinMap_apply, ← hσ, toMul_ofMul,
          ContinuousMulEquiv.topologicalAbelianizationCongr_mk, ContinuousMulEquiv.symm_apply_apply]
  have : T2Space (AbsoluteGaloisGroup K) := krullTopology_t2
  have : WeaklyLocallyCompactSpace (AbsoluteGaloisGroup K) :=
    ⟨fun _ ↦ ⟨Set.univ, isCompact_univ, Filter.univ_mem⟩⟩
  refine eq_of_forall_abelianizationRestrict_eq fun U' ↦ ?_
  -- Step 2: Refine `U'` by an open normal subgroup `W ≤ galoisSubgroup K L ι` of `G_K`.
  have hopen : IsOpen ((U'.toSubgroup.map (localFormationHom K L ι) :
      Subgroup (AbsoluteGaloisGroup K)) : Set (AbsoluteGaloisGroup K)) :=
    Subgroup.coe_map (localFormationHom K L ι) U'.toSubgroup ▸
      isOpenMap_localFormationHom K L ι _ U'.isOpen
  obtain ⟨W, hWsub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hopen
    (Subgroup.one_mem _)
  have hW : W ≤ (galoisSubgroup K L ι).toSubgroup := fun g hg ↦ by
    obtain ⟨u, _, rfl⟩ := hWsub hg; exact (range_localFormationHom K L ι).le ⟨u, rfl⟩
  let V' := W.comap (localFormationHom K L ι) (continuous_localFormationHom K L ι)
  have hV'U' : V' ≤ U' := OpenNormalSubgroup.toSubgroup_le.mp fun u hu ↦ by
    obtain ⟨u', hu', heq⟩ := hWsub (OpenNormalSubgroup.mem_comap.mp hu)
    exact injective_localFormationHom K L ι heq ▸ hu'
  have R := LayerRefinement.ofOpenNormal hV'U'
  rw [← R.quotientHom_abelianizationRestrict, ← R.quotientHom_abelianizationRestrict]; congr 1
  -- Step 3: Match both projections at `V'` via Artin–Tate ground-inclusion transfer functoriality.
  let T := layerRestriction_localFormationMap K L ι W hW
  let eL := (localFormationLayerEquiv K L ι (ofOpenNormal V')).galEquiv
  apply eL.abelianizationCongr.toAdditive.injective
  rw [abelianizationRestrict_galoisTransferBase_eq L ι W hW σ']
  have hInc : T.groundInclusion (unitsFormation K) (localGroundEquiv K W (Additive.ofMul x)) =
      (localFormationLayerEquiv K L ι (ofOpenNormal V')).groundEquiv
        (localGroundEquiv L V' (Additive.ofMul (Units.map (algebraMap K L : K →* L) x))) := by
    refine Eq.trans (Subtype.ext ?_) (groundEquiv_localFormationLayerEquiv_localGroundEquiv K L ι V'
      (Additive.ofMul (Units.map (algebraMap K L : K →* L) x))).symm
    rw [LayerRestriction.groundInclusion_apply_coe, localGroundEquiv_apply_coe,
      unitsLevelEquiv_apply_coe]
    exact congrArg _ (Additive.toMul.injective (Units.ext (by simp [Algebra.ofId_apply])))
  have hK : (localClassFormation K).artinMap (ofOpenNormal W)
      (localGroundEquiv K W (Additive.ofMul x)) = Additive.ofMul (Group.Abelianization.of
        ((⟨σ', by simp⟩ : (ofOpenNormal W).ground) : (ofOpenNormal W).Gal)) :=
    (congrArg _ (groundEquivOfOpenNormal_unitsLevelEquiv K W x).symm).trans
      (((localClassFormation K).abelianizationRestrict_absoluteArtinMap W _).symm.trans
        ((congrArg _ habs).trans (abelianizationRestrict_mk W ⟨σ', by simp⟩)))
  symm
  exact (congrArg eL.abelianizationCongr.toAdditive
      (((localClassFormation L).abelianizationRestrict_absoluteArtinMap V' _).trans
        (congrArg _ (groundEquivOfOpenNormal_unitsLevelEquiv L V' _)))).trans
      ((artinMap_localFormationLayerEquiv K L ι (ofOpenNormal V') _).symm.trans
        ((congrArg _ hInc.symm).trans
          (((localClassFormation K).artinMap_groundInclusion T _).trans
            (congrArg T.transferHom hK))))

/-- **Inclusion–transfer compatibility of the local Weil Artin map**: `weilAbelianizationTransfer`
maps `weilArtinMap K x` to `weilArtinMap L (Units.map (algebraMap K L) x)`. -/
@[simp, grind =] theorem weilAbelianizationTransfer_weilArtinMap (x : Kˣ) :
    weilAbelianizationTransfer K L ι (weilArtinMap K x) =
      weilArtinMap L (Units.map (algebraMap K L : K →* L) x) := by
  -- Step 1: Inject into `G_L^{ab}` and choose a Weil representative `w` of `weilArtinMap K x`.
  apply injective_weilToAbsoluteAbelianization L
  rw [weilToAbsoluteAbelianization_weilArtinMap]
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (weilArtinMap K x)
  have hσ : (weilToAbsolute K w : Field.absoluteGaloisGroupAbelianization K) = artinMap K x := by
    rw [← weilToAbsoluteAbelianization_mk, hw, weilToAbsoluteAbelianization_weilArtinMap]
  rw [← hw]
  -- Step 2: Compare Weil transfer with `galoisTransferBase` along `f : W_K → G_K`.
  let f := (absoluteGaloisGroupRestrictEquiv K).toMulEquiv.toMonoidHom.comp (weilToAbsolute K)
  have hcomap : (weilTransfer K L ι).range = (galoisSubgroup K L ι).toSubgroup.comap f :=
    Subgroup.ext fun v ↦ by
      rw [range_weilTransfer, Subgroup.mem_comap, Subgroup.mem_comap,
        mem_range_absoluteGaloisGroupExtend_iff, OpenSubgroup.mem_toSubgroup]; rfl
  have hind : (weilTransfer K L ι).range.index = (galoisSubgroup K L ι).toSubgroup.index := by
    rw [index_range_weilTransfer, galoisSubgroup_index]
  let eGL := (absoluteGaloisGroupRestrictEquiv L).topologicalAbelianizationCongr
  apply eGL.injective
  have hLHS : eGL (weilToAbsoluteAbelianization L (weilAbelianizationTransfer K L ι w)) =
      galoisTransferBase L ι (f w) := by
    let φW := (QuotientGroup.mk' (commutator (WeilGroup L)).topologicalClosure).comp
      (weilTransferRangeEquiv K L ι).symm.toMulEquiv.toMonoidHom
    let ψ := eGL.toMulEquiv.toMonoidHom.comp (weilToAbsoluteAbelianization L).toMonoidHom
    rw [weilAbelianizationTransfer_mk]
    have hψ : eGL (weilToAbsoluteAbelianization L (φW.transfer w)) = ψ (φW.transfer w) := rfl
    rw [hψ, ← MonoidHom.comp_apply, ← MonoidHom.transfer_comp]
    refine transfer_comap_eq_of_index_eq f hcomap hind (ψ.comp φW) _ (fun u ↦ ?_) w
    dsimp only [ψ, φW]
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ContinuousMonoidHom.coe_toMonoidHom,
      QuotientGroup.mk'_apply]
    change eGL (weilToAbsoluteAbelianization L
      (((weilTransferRangeEquiv K L ι).symm u : WeilGroup L) :
        TopologicalAbelianization (WeilGroup L))) =
      (((galoisSubgroupEquiv K L ι).symm ⟨f u, Subgroup.mem_comap.mp (hcomap ▸ u.2)⟩ :
        AbsoluteGaloisGroup L) : TopologicalAbelianization (AbsoluteGaloisGroup L))
    rw [weilToAbsoluteAbelianization_mk, ContinuousMulEquiv.topologicalAbelianizationCongr_mk]
    refine congrArg QuotientGroup.mk ((galoisSubgroupEquiv K L ι).injective (Subtype.ext ?_))
    rw [ContinuousMulEquiv.apply_symm_apply,
      ← absoluteGaloisGroupRestrictEquiv_absoluteGaloisGroupExtend, ← weilToAbsolute_weilTransfer,
      weilTransfer_weilTransferRangeEquiv_symm]; rfl
  -- Step 3: Apply `galoisTransferBase_eq_absoluteArtinMap`.
  rw [hLHS, artinMap_apply]
  change galoisTransferBase L ι (f w) =
    (absoluteGaloisGroupRestrictEquiv L).topologicalAbelianizationCongr
      ((absoluteGaloisGroupRestrictEquiv L).symm.topologicalAbelianizationCongr _)
  rw [← ContinuousMulEquiv.topologicalAbelianizationCongr_symm,
    ContinuousMulEquiv.apply_symm_apply]
  exact Additive.ofMul.injective
    ((ofMul_toMul _).symm ▸ galoisTransferBase_eq_absoluteArtinMap K L ι x (weilToAbsolute K w) hσ)

/-- In characteristic zero, `localWeilArtinEquiv` intertwines `weilTransferAbelianization` with the
field norm `Lˣ →* Kˣ`. -/
theorem weilTransferAbelianization_comp_localWeilArtinEquiv [CharZero K] :
    (localWeilArtinEquiv K).symm ∘ weilTransferAbelianization K L ι ∘
      (weilArtinMap L : Lˣ → TopologicalAbelianization (WeilGroup L)) =
      (Algebra.normUnits K : Lˣ → Kˣ) :=
  funext fun y ↦ by
    rw [Function.comp_apply, Function.comp_apply, weilTransferAbelianization_weilArtinMap,
      ← localWeilArtinEquiv_apply, ContinuousMulEquiv.symm_apply_apply]

/-- In characteristic zero, `localWeilArtinEquiv` intertwines `weilAbelianizationTransfer` with
scalar inclusion `Kˣ →* Lˣ`. -/
@[grind =] theorem weilAbelianizationTransfer_localWeilArtinEquiv [CharZero K] (x : Kˣ) :
    weilAbelianizationTransfer K L ι (localWeilArtinEquiv K x) =
      weilArtinMap L (Units.map (algebraMap K L : K →* L) x) := by
  rw [localWeilArtinEquiv_apply, weilAbelianizationTransfer_weilArtinMap]

end WeilArtinFunctoriality

section WeilRestrictAbelianization

universe u v

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (L : Type v) [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [Normal K L]
  (ι : L →ₐ[K] SeparableClosure K)

/-- The Weil restriction `W_K →* Gal(L/K)` of a finite normal extension is continuous. -/
@[scoped fun_prop] theorem continuous_weilRestrict : Continuous (weilRestrict K L ι) := by
  rw [(weilRestrict K L ι).continuous_iff_isOpen_ker, ← range_weilTransfer_eq_ker_weilRestrict]
  exact isOpen_range_weilTransfer K L ι

/-- The closed commutator subgroup of `W_K` lies in `ker (Abelianization.of ∘ weilRestrict)`. -/
theorem topologicalClosure_commutator_le_ker_ab_weilRestrict :
    (commutator (WeilGroup K)).topologicalClosure ≤
      (Group.Abelianization.of.comp (weilRestrict K L ι)).ker := by
  have hopen : IsOpen (((Group.Abelianization.of.comp (weilRestrict K L ι)).ker :
      Subgroup (WeilGroup K)) : Set (WeilGroup K)) := by
    refine Subgroup.isOpen_mono (H₁ := (weilTransfer K L ι).range) ?_
      (isOpen_range_weilTransfer K L ι)
    rw [range_weilTransfer_eq_ker_weilRestrict]
    exact fun w hw ↦ by rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hw]; simp
  exact (commutator (WeilGroup K)).topologicalClosure_minimal
    (Group.Abelianization.commutator_le_ker _) (Subgroup.isClosed_of_isOpen _ hopen)

/-- The abelianized Weil restriction `W_K^{ab} →* Gal(L/K)^{ab}` induced by `weilRestrict K L ι`. -/
def weilRestrictAbelianization :
    TopologicalAbelianization (WeilGroup K) →* Group.Abelianization Gal(L/K) :=
  QuotientGroup.lift (commutator (WeilGroup K)).topologicalClosure
    (Group.Abelianization.of.comp (weilRestrict K L ι))
    (topologicalClosure_commutator_le_ker_ab_weilRestrict K L ι)

/-- Unfolded formula for `weilRestrictAbelianization`. -/
theorem weilRestrictAbelianization_def : weilRestrictAbelianization K L ι =
    QuotientGroup.lift (commutator (WeilGroup K)).topologicalClosure
      (Group.Abelianization.of.comp (weilRestrict K L ι))
      (topologicalClosure_commutator_le_ker_ab_weilRestrict K L ι) := (rfl)

/-- Evaluating `weilRestrictAbelianization` on the abelianization class of `w : WeilGroup K`. -/
@[simp, grind =] theorem weilRestrictAbelianization_mk (w : WeilGroup K) :
    weilRestrictAbelianization K L ι (w : TopologicalAbelianization (WeilGroup K)) =
      Group.Abelianization.of (weilRestrict K L ι w) :=
  QuotientGroup.lift_mk _ _ w

/-- The abelianized Weil restriction `W_K^{ab} →* Gal(L/K)^{ab}` is surjective. -/
theorem surjective_weilRestrictAbelianization :
    Function.Surjective (weilRestrictAbelianization K L ι) := fun g ↦ by
  obtain ⟨σ, rfl⟩ : ∃ σ, Group.Abelianization.of σ = g := QuotientGroup.mk_surjective g
  obtain ⟨w, rfl⟩ := surjective_weilRestrict K L ι σ
  exact ⟨w, weilRestrictAbelianization_mk K L ι w⟩

/-- Composing `weilTransferAbelianization` with `weilRestrictAbelianization` is trivial. -/
@[simp, grind =] theorem weilRestrictAbelianization_weilTransferAbelianization
    (z : TopologicalAbelianization (WeilGroup L)) :
    weilRestrictAbelianization K L ι (weilTransferAbelianization K L ι z) = 1 :=
  QuotientGroup.induction_on z fun w ↦ by
    have hw : weilRestrict K L ι (weilTransfer K L ι w) = 1 :=
      MonoidHom.mem_ker.mp (range_weilTransfer_eq_ker_weilRestrict K L ι ▸ ⟨w, rfl⟩)
    rw [weilTransferAbelianization_mk, weilRestrictAbelianization_mk, hw, map_one]

/-- `range (weilTransferAbelianization)` lies in `ker (weilRestrictAbelianization)`. -/
theorem range_weilTransferAbelianization_le_ker_weilRestrictAbelianization :
    (weilTransferAbelianization K L ι).toMonoidHom.range ≤ (weilRestrictAbelianization K L ι).ker :=
  fun _ ⟨z, hz⟩ ↦ hz ▸ weilRestrictAbelianization_weilTransferAbelianization K L ι z

end WeilRestrictAbelianization

section WeilRestrictArtin

variable (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
  [ValuativeExtension K L] [FiniteDimensional K L] [IsGalois K L] (ι : L →ₐ[K] SeparableClosure K)

/-- **Restriction compatibility of the local Weil Artin map**: for a finite Galois extension `L/K`,
`weilRestrictAbelianization` maps `weilArtinMap K x` to `localArtinMap K L ι` in `Gal(L/K)^{ab}`. -/
@[simp, grind =] theorem weilRestrictAbelianization_weilArtinMap (x : Kˣ) :
    weilRestrictAbelianization K L ι (weilArtinMap K x) =
      (localArtinMap K L ι (Additive.ofMul x)).toMul := by
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (weilArtinMap K x)
  have hσ : (weilToAbsolute K w : Field.absoluteGaloisGroupAbelianization K) = artinMap K x := by
    rw [← weilToAbsoluteAbelianization_mk, hw, weilToAbsoluteAbelianization_weilArtinMap]
  rw [← hw, weilRestrictAbelianization_mk, weilRestrict_apply,
    artinMap_restrict K L ι x (weilToAbsolute K w) hσ, toMul_ofMul]

/-- Multiplicative form of `weilRestrictAbelianization_weilArtinMap` via `normResidue K L`. -/
theorem weilRestrictAbelianization_weilArtinMap_eq_normResidue (x : Kˣ) :
    weilRestrictAbelianization K L ι (weilArtinMap K x) =
      normResidue K L (x : Kˣ ⧸ normGroup K L) := by
  rw [weilRestrictAbelianization_weilArtinMap, ← normResidue_mk K L ι]

/-- **Exactness of `W_L^{ab} → W_K^{ab} → Gal(L/K)^{ab} → 1` in the middle**: for a finite Galois
extension `L/K`, `ker (weilRestrictAbelianization)` equals `range (weilTransferAbelianization)`. -/
theorem ker_weilRestrictAbelianization : (weilRestrictAbelianization K L ι).ker =
    (weilTransferAbelianization K L ι).toMonoidHom.range := by
  refine le_antisymm (fun z hz ↦ ?_)
    (range_weilTransferAbelianization_le_ker_weilRestrictAbelianization K L ι)
  obtain ⟨x, rfl⟩ := surjective_weilArtinMap K z
  rw [MonoidHom.mem_ker, weilRestrictAbelianization_weilArtinMap, toMul_eq_one,
    localArtinMap_eq_zero_iff, mem_normGroup_iff_exists_normUnits] at hz
  obtain ⟨y, rfl⟩ := hz; exact ⟨weilArtinMap L y, weilTransferAbelianization_weilArtinMap K L ι y⟩

end WeilRestrictArtin

/-! ### The relative local Weil group `W(L/K)` -/

section RelativeWeilCommutator

universe u v

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (L : Type v) [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] (ι : L →ₐ[K] SeparableClosure K)

/-- The closed commutator subgroup `C_{L/K} = closure [Ω_{L/K}, Ω_{L/K}]` inside `W_K`. -/
def relativeWeilCommutator : Subgroup (WeilGroup K) :=
  ⁅(weilTransfer K L ι).range, (weilTransfer K L ι).range⁆.topologicalClosure

/-- Unfolded formula for `relativeWeilCommutator`. -/
theorem relativeWeilCommutator_def : relativeWeilCommutator K L ι =
    ⁅(weilTransfer K L ι).range, (weilTransfer K L ι).range⁆.topologicalClosure := (rfl)

/-- `relativeWeilCommutator K L ι` is a closed subgroup of `WeilGroup K`. -/
instance instIsClosedRelativeWeilCommutator :
    IsClosed ((relativeWeilCommutator K L ι : Subgroup (WeilGroup K)) : Set (WeilGroup K)) := by
  rw [relativeWeilCommutator_def]; exact Subgroup.isClosed_topologicalClosure _

/-- Under `weilTransfer K L ι`, `closure [W_L, W_L]` maps onto `relativeWeilCommutator K L ι`. -/
theorem map_topologicalClosure_commutator_weilTransfer :
    (commutator (WeilGroup L)).topologicalClosure.map (weilTransfer K L ι) =
      relativeWeilCommutator K L ι := by
  let Ω := (weilTransfer K L ι).range
  have hclosed : IsClosed (Ω : Set (WeilGroup K)) :=
    Ω.isClosed_of_isOpen (isOpen_range_weilTransfer K L ι)
  have heq : weilTransfer K L ι =
      Ω.subtype.comp (weilTransferRangeEquiv K L ι).toMulEquiv.toMonoidHom :=
    MonoidHom.ext fun w ↦ (coe_weilTransferRangeEquiv_apply K L ι w).symm
  have hmap : (commutator (WeilGroup L)).topologicalClosure.map (weilTransfer K L ι) =
      (commutator Ω).topologicalClosure.map Ω.subtype := by
    rw [heq, ← Subgroup.map_map, (weilTransferRangeEquiv K L ι).map_topologicalClosure_commutator]
  rw [hmap, relativeWeilCommutator_def, ← Ω.map_subtype_commutator]; apply SetLike.coe_injective
  rw [Subgroup.coe_map, Subgroup.topologicalClosure_coe, Subgroup.topologicalClosure_coe,
    Subgroup.coe_map, Subgroup.coe_subtype]
  exact (hclosed.isClosedEmbedding_subtypeVal.closure_image_eq _).symm

private theorem relativeWeilCommutator_le_topologicalClosure_commutator :
    relativeWeilCommutator K L ι ≤ (commutator (WeilGroup K)).topologicalClosure := by
  rw [relativeWeilCommutator_def]
  exact Subgroup.topologicalClosure_mono
    ((Subgroup.commutator_mono le_top le_top).trans (commutator_def (WeilGroup K)).symm.le)

end RelativeWeilCommutator

section RelativeWeilGroup

universe u v

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (L : Type v) [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsGalois K L]
  (ι : L →ₐ[K] SeparableClosure K)

/-- For a finite Galois extension `L/K`, the image of `weilTransfer K L ι` is normal in `W_K`. -/
scoped instance instNormalRangeWeilTransfer : (weilTransfer K L ι).range.Normal := by
  rw [range_weilTransfer_eq_ker_weilRestrict]; exact (weilRestrict K L ι).normal_ker

/-- The commutator subgroup of `range (weilTransfer K L ι)` is normal in `W_K`. -/
scoped instance instNormalCommutatorRangeWeilTransfer :
    ⁅(weilTransfer K L ι).range, (weilTransfer K L ι).range⁆.Normal :=
  Subgroup.commutator_normal _ _

/-- `relativeWeilCommutator K L ι` is a normal subgroup of `WeilGroup K`. -/
instance instNormalRelativeWeilCommutator : (relativeWeilCommutator K L ι).Normal := by
  rw [relativeWeilCommutator_def]; exact Subgroup.is_normal_topologicalClosure _

/-- **The relative local Weil group** `W(L/K) = W_K ⧸ C_{L/K}` of a finite Galois extension. -/
abbrev RelativeWeilGroup : Type u := WeilGroup K ⧸ relativeWeilCommutator K L ι

/-- The relative local Weil group is locally compact, being an open quotient of `W_K`. -/
instance instLocallyCompactSpaceRelativeWeilGroup :
    LocallyCompactSpace (RelativeWeilGroup K L ι) :=
  (QuotientGroup.isOpenQuotientMap_mk (N := relativeWeilCommutator K L ι)).locallyCompactSpace

/-- The canonical continuous quotient projection `q_{L/K} : W_K →ₜ* W(L/K)`. -/
def relativeWeilMk : WeilGroup K →ₜ* RelativeWeilGroup K L ι :=
  Subgroup.quotientMkContinuousMonoidHom (relativeWeilCommutator K L ι)

/-- Unfolded formula for `relativeWeilMk`. -/
theorem relativeWeilMk_def : relativeWeilMk K L ι =
    Subgroup.quotientMkContinuousMonoidHom (relativeWeilCommutator K L ι) := (rfl)

/-- Underlying monoid homomorphism of `relativeWeilMk`. -/
theorem relativeWeilMk_toMonoidHom :
    (relativeWeilMk K L ι).toMonoidHom = QuotientGroup.mk' (relativeWeilCommutator K L ι) :=
  Subgroup.coe_quotientMkContinuousMonoidHom (relativeWeilCommutator K L ι)

/-- Pointwise evaluation of `relativeWeilMk` gives the quotient coset in `W(L/K)`. -/
@[simp, grind =] theorem relativeWeilMk_apply (w : WeilGroup K) :
    relativeWeilMk K L ι w = (w : RelativeWeilGroup K L ι) :=
  Subgroup.quotientMkContinuousMonoidHom_apply (relativeWeilCommutator K L ι) w

/-- Surjectivity of `relativeWeilMk`. -/
theorem surjective_relativeWeilMk : Function.Surjective (relativeWeilMk K L ι) := fun q ↦
  let ⟨w, hw⟩ := QuotientGroup.mk_surjective q; ⟨w, (relativeWeilMk_apply K L ι w).trans hw⟩

/-- `relativeWeilMk` is an open quotient map. -/
theorem isOpenMap_relativeWeilMk : IsOpenMap (relativeWeilMk K L ι) := by
  have h : ⇑(relativeWeilMk K L ι) = QuotientGroup.mk := funext (relativeWeilMk_apply K L ι)
  exact h ▸ (QuotientGroup.isOpenQuotientMap_mk (N := relativeWeilCommutator K L ι)).isOpenMap

/-- The kernel of `relativeWeilMk` is `relativeWeilCommutator K L ι`. -/
@[simp, grind =] theorem ker_relativeWeilMk :
    (relativeWeilMk K L ι : WeilGroup K →* RelativeWeilGroup K L ι).ker =
      relativeWeilCommutator K L ι :=
  Subgroup.ext fun w ↦ by
    simp [MonoidHom.mem_ker, relativeWeilMk_apply, QuotientGroup.eq_one_iff]

/-- `closure [W_L, W_L]` lies in the kernel of `relativeWeilMk ∘ weilTransfer`. -/
theorem topologicalClosure_commutator_le_ker_relativeWeilMk_comp :
    (commutator (WeilGroup L)).topologicalClosure ≤
      ((QuotientGroup.mk' (relativeWeilCommutator K L ι)).comp (weilTransfer K L ι)).ker :=
  fun w hw ↦ by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
      ← map_topologicalClosure_commutator_weilTransfer]; exact ⟨w, hw, rfl⟩

/-- The canonical continuous homomorphism `ι_{L/K} : W_L^{ab} →ₜ* W(L/K)` descended from
`relativeWeilMk ∘ weilTransfer`. -/
def relativeWeilInl : TopologicalAbelianization (WeilGroup L) →ₜ* RelativeWeilGroup K L ι :=
  ContinuousMonoidHom.quotientLift
    ((relativeWeilMk K L ι).comp ⟨weilTransfer K L ι, continuous_weilTransfer K L ι⟩)
    (commutator (WeilGroup L)).topologicalClosure
    (fun w hw ↦ by
      have h := topologicalClosure_commutator_le_ker_relativeWeilMk_comp K L ι hw
      simpa [MonoidHom.mem_ker, relativeWeilMk_apply] using h)

/-- Unfolded formula for the underlying monoid homomorphism of `relativeWeilInl`. -/
theorem relativeWeilInl_def : (relativeWeilInl K L ι).toMonoidHom =
    QuotientGroup.lift (commutator (WeilGroup L)).topologicalClosure
      ((QuotientGroup.mk' (relativeWeilCommutator K L ι)).comp (weilTransfer K L ι))
      (topologicalClosure_commutator_le_ker_relativeWeilMk_comp K L ι) :=
  MonoidHom.ext fun z ↦ QuotientGroup.induction_on z fun w ↦ by
    change relativeWeilInl K L ι w = _
    rw [relativeWeilInl, ContinuousMonoidHom.quotientLift_mk, QuotientGroup.lift_mk']
    exact relativeWeilMk_apply K L ι _

/-- Evaluating `relativeWeilInl` on the abelianization class of `w : WeilGroup L`. -/
@[simp, grind =] theorem relativeWeilInl_mk (w : WeilGroup L) :
    relativeWeilInl K L ι (w : TopologicalAbelianization (WeilGroup L)) =
      (weilTransfer K L ι w : RelativeWeilGroup K L ι) :=
  (ContinuousMonoidHom.quotientLift_mk _ _ _ w).trans (relativeWeilMk_apply K L ι _)

/-- `relativeWeilInl : W_L^{ab} →ₜ* W(L/K)` is injective. -/
theorem injective_relativeWeilInl : Function.Injective (relativeWeilInl K L ι) :=
  (injective_iff_map_eq_one _).mpr fun z ↦ QuotientGroup.induction_on z fun w hz ↦ by
    rw [relativeWeilInl_mk, QuotientGroup.eq_one_iff,
      ← map_topologicalClosure_commutator_weilTransfer] at hz
    obtain ⟨w', hw', heq⟩ := hz
    exact (QuotientGroup.eq_one_iff w).mpr (injective_weilTransfer K L ι heq ▸ hw')

/-- `relativeWeilInl : W_L^{ab} →ₜ* W(L/K)` is an open map. -/
theorem isOpenMap_relativeWeilInl : IsOpenMap (relativeWeilInl K L ι) := fun U hU ↦ by
  have himg : (relativeWeilInl K L ι) '' U = (relativeWeilMk K L ι) '' (weilTransfer K L ι ''
      ((QuotientGroup.mk : WeilGroup L → TopologicalAbelianization (WeilGroup L)) ⁻¹' U)) :=
    Set.ext fun x ↦ ⟨fun ⟨z, hz, hzx⟩ ↦ by
      obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective z
      exact ⟨weilTransfer K L ι w, ⟨w, hz, rfl⟩,
        (relativeWeilMk_apply K L ι _).trans ((relativeWeilInl_mk K L ι w).symm.trans hzx)⟩,
      fun ⟨_, ⟨w, hw, rfl⟩, hwx⟩ ↦ ⟨w, hw,
        (relativeWeilInl_mk K L ι w).trans ((relativeWeilMk_apply K L ι _).symm.trans hwx)⟩⟩
  exact himg ▸ isOpenMap_relativeWeilMk K L ι _
    (isOpenMap_weilTransfer K L ι _ (hU.preimage QuotientGroup.continuous_mk))

/-- `relativeWeilInl : W_L^{ab} →ₜ* W(L/K)` is an open topological embedding. -/
theorem isOpenEmbedding_relativeWeilInl : IsOpenEmbedding (relativeWeilInl K L ι) :=
  .of_continuous_injective_isOpenMap (relativeWeilInl K L ι).continuous
    (injective_relativeWeilInl K L ι) (isOpenMap_relativeWeilInl K L ι)

/-- The topological abelianization `W_E^{ab}` of a local Weil group is totally disconnected. -/
scoped instance instTotallyDisconnectedSpaceTopologicalAbelianizationWeilGroup (E : Type*) [Field E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] :
    TotallyDisconnectedSpace (TopologicalAbelianization (WeilGroup E)) := by
  have : T2Space (Field.absoluteGaloisGroup E) := krullTopology_t2
  have : TotallyDisconnectedSpace (Field.absoluteGaloisGroupAbelianization E) :=
    TauCeti.QuotientGroup.instTotallyDisconnectedSpace
  exact (isEmbedding_weilToAbsoluteAbelianization_prod_weilDegreeAbelianization E
    ).isTotallyDisconnected_range.1 (isTotallyDisconnected_of_totallyDisconnectedSpace _)

/-- The relative local Weil group `W(L/K)` is totally disconnected. -/
instance instTotallyDisconnectedSpaceRelativeWeilGroup :
    TotallyDisconnectedSpace (RelativeWeilGroup K L ι) := by
  refine totallyDisconnectedSpace_iff_connectedComponent_one.mpr ?_
  have hopen := isOpenEmbedding_relativeWeilInl K L ι
  let H := (relativeWeilInl K L ι).toMonoidHom.range
  have hH : IsOpen (H : Set (RelativeWeilGroup K L ι)) :=
    MonoidHom.coe_range (relativeWeilInl K L ι).toMonoidHom ▸ hopen.isOpen_range
  have hclopen : IsClopen (H : Set (RelativeWeilGroup K L ι)) :=
    ⟨Subgroup.isClosed_of_isOpen H hH, hH⟩
  have htd : IsTotallyDisconnected (H : Set (RelativeWeilGroup K L ι)) :=
    MonoidHom.coe_range (relativeWeilInl K L ι).toMonoidHom ▸
      hopen.isEmbedding.isTotallyDisconnected_range.2 inferInstance
  exact Set.Subset.antisymm (fun _ hx ↦ htd _ (hclopen.connectedComponent_subset H.one_mem)
      isPreconnected_connectedComponent hx mem_connectedComponent)
    (Set.singleton_subset_iff.mpr mem_connectedComponent)

/-- `relativeWeilCommutator K L ι` lies in `ker (weilRestrict K L ι)`. -/
theorem relativeWeilCommutator_le_ker_weilRestrict :
    relativeWeilCommutator K L ι ≤ (weilRestrict K L ι).ker := by
  rw [← range_weilTransfer_eq_ker_weilRestrict, ← map_topologicalClosure_commutator_weilTransfer]
  exact Subgroup.map_le_range _ _

/-- The canonical continuous Galois projection `π_{L/K} : W(L/K) →ₜ* Gal(L/K)` descended from
`weilRestrict K L ι`. -/
def relativeWeilProj : RelativeWeilGroup K L ι →ₜ* Gal(L/K) :=
  ContinuousMonoidHom.quotientLift ⟨weilRestrict K L ι, continuous_weilRestrict K L ι⟩
    (relativeWeilCommutator K L ι) (relativeWeilCommutator_le_ker_weilRestrict K L ι)

/-- Unfolded formula for the underlying monoid homomorphism of `relativeWeilProj`. -/
theorem relativeWeilProj_def : (relativeWeilProj K L ι).toMonoidHom = QuotientGroup.lift
    (relativeWeilCommutator K L ι) (weilRestrict K L ι)
      (relativeWeilCommutator_le_ker_weilRestrict K L ι) :=
  ContinuousMonoidHom.coe_quotientLift _ _ _

/-- Evaluating `relativeWeilProj` on the coset of `w : WeilGroup K` gives `weilRestrict K L ι w`. -/
@[simp, grind =] theorem relativeWeilProj_mk (w : WeilGroup K) :
    relativeWeilProj K L ι (w : RelativeWeilGroup K L ι) = weilRestrict K L ι w :=
  ContinuousMonoidHom.quotientLift_mk _ _ _ w

/-- `relativeWeilProj : W(L/K) →ₜ* Gal(L/K)` is surjective. -/
theorem surjective_relativeWeilProj : Function.Surjective (relativeWeilProj K L ι) := fun g ↦ by
  obtain ⟨w, rfl⟩ := surjective_weilRestrict K L ι g; exact ⟨w, relativeWeilProj_mk K L ι w⟩

/-- `relativeWeilProj : W(L/K) →ₜ* Gal(L/K)` is an open map onto the discrete group `Gal(L/K)`. -/
theorem isOpenMap_relativeWeilProj :
    IsOpenMap (relativeWeilProj K L ι) := fun _ _ ↦ isOpen_discrete _

/-- Composing `relativeWeilInl` with `relativeWeilProj` is trivial. -/
@[simp, grind =] theorem relativeWeilProj_relativeWeilInl
    (z : TopologicalAbelianization (WeilGroup L)) :
    relativeWeilProj K L ι (relativeWeilInl K L ι z) = 1 :=
  QuotientGroup.induction_on z fun w ↦ by
    rw [relativeWeilInl_mk, relativeWeilProj_mk]
    exact MonoidHom.mem_ker.mp (range_weilTransfer_eq_ker_weilRestrict K L ι ▸ ⟨w, rfl⟩)

/-- **Exactness of `1 → W_L^{ab} → W(L/K) → Gal(L/K) → 1` in the middle**: the kernel of
`relativeWeilProj` is precisely the image of `relativeWeilInl`. -/
theorem ker_relativeWeilProj :
    (relativeWeilProj K L ι).toMonoidHom.ker = (relativeWeilInl K L ι).toMonoidHom.range := by
  ext z; refine QuotientGroup.induction_on z fun w ↦ ?_
  have hker : w ∈ (weilRestrict K L ι).ker ↔
      (w : RelativeWeilGroup K L ι) ∈ (relativeWeilProj K L ι).toMonoidHom.ker := by
    simp [MonoidHom.mem_ker, relativeWeilProj_mk]
  rw [← hker, ← range_weilTransfer_eq_ker_weilRestrict]
  refine ⟨fun ⟨wL, hwL⟩ ↦ ⟨wL, (relativeWeilInl_mk K L ι wL).trans (congrArg _ hwL)⟩,
    fun ⟨zL, hzL⟩ ↦ QuotientGroup.induction_on zL (fun wL hzL ↦ ?_) hzL⟩
  have hrel : (weilTransfer K L ι wL)⁻¹ * w ∈ relativeWeilCommutator K L ι :=
    QuotientGroup.eq.mp ((relativeWeilInl_mk K L ι wL).symm.trans hzL)
  rw [← map_topologicalClosure_commutator_weilTransfer] at hrel; obtain ⟨c, _, hc⟩ := hrel
  exact ⟨wL * c, by rw [map_mul, hc, mul_inv_cancel_left]⟩

/-- **Topological abelianization of the relative local Weil group**: `relativeWeilMk` induces an
isomorphism of topological groups `W_K^{ab} ≃ₜ* W(L/K)^{ab}`. -/
def relativeWeilAbelianizationEquiv :
    TopologicalAbelianization (WeilGroup K) ≃ₜ*
      TopologicalAbelianization (RelativeWeilGroup K L ι) :=
  let hmk := (relativeWeilMk K L ι).continuous
  let hker : relativeWeilCommutator K L ι ≤
      (Subgroup.quotientMkContinuousMonoidHom
        (commutator (WeilGroup K)).topologicalClosure).ker := by
    intro w hw
    simpa [MonoidHom.mem_ker, QuotientGroup.eq_one_iff] using
      relativeWeilCommutator_le_topologicalClosure_commutator K L ι hw
  let f := TopologicalAbelianization.map (relativeWeilMk K L ι).toMonoidHom hmk
  let g₀ : RelativeWeilGroup K L ι →ₜ* TopologicalAbelianization (WeilGroup K) :=
    ContinuousMonoidHom.quotientLift
      (Subgroup.quotientMkContinuousMonoidHom (commutator (WeilGroup K)).topologicalClosure)
      (relativeWeilCommutator K L ι) hker
  let g := TopologicalAbelianization.lift g₀
  { toFun := f, invFun := g, map_mul' := map_mul f
    left_inv := fun z ↦ QuotientGroup.induction_on z fun w ↦ by
      dsimp only [f, g, g₀]
      rw [TopologicalAbelianization.map_mk, relativeWeilMk_toMonoidHom, QuotientGroup.mk'_apply,
        TopologicalAbelianization.lift_mk, ContinuousMonoidHom.quotientLift_mk,
        Subgroup.quotientMkContinuousMonoidHom_apply]
    right_inv := fun z ↦ QuotientGroup.induction_on z fun q ↦
      QuotientGroup.induction_on q fun w ↦ by
        dsimp only [f, g, g₀]
        rw [TopologicalAbelianization.lift_mk, ContinuousMonoidHom.quotientLift_mk,
          Subgroup.quotientMkContinuousMonoidHom_apply, TopologicalAbelianization.map_mk,
          relativeWeilMk_toMonoidHom, QuotientGroup.mk'_apply]
    continuous_toFun := TopologicalAbelianization.continuous_map _ hmk
    continuous_invFun := g.continuous }

/-- Unfolded formula for the underlying monoid homomorphism of
`relativeWeilAbelianizationEquiv`. -/
theorem relativeWeilAbelianizationEquiv_def :
    (relativeWeilAbelianizationEquiv K L ι).toMulEquiv.toMonoidHom =
      TopologicalAbelianization.map (relativeWeilMk K L ι).toMonoidHom
        (relativeWeilMk K L ι).continuous := (rfl)

/-- Evaluating `relativeWeilAbelianizationEquiv` on the abelianization class of
`w : WeilGroup K`. -/
@[simp, grind =] theorem relativeWeilAbelianizationEquiv_mk (w : WeilGroup K) :
    relativeWeilAbelianizationEquiv K L ι (w : TopologicalAbelianization (WeilGroup K)) =
      ((w : RelativeWeilGroup K L ι) : TopologicalAbelianization (RelativeWeilGroup K L ι)) :=
  (TopologicalAbelianization.map_mk _ _ w).trans (congrArg QuotientGroup.mk
    (relativeWeilMk_apply K L ι w))

/-- Evaluating `(relativeWeilAbelianizationEquiv K L ι).symm` on the abelianization class of
`(w : RelativeWeilGroup K L ι)`. -/
@[simp, grind =] theorem relativeWeilAbelianizationEquiv_symm_mk (w : WeilGroup K) :
    (relativeWeilAbelianizationEquiv K L ι).symm
      ((w : RelativeWeilGroup K L ι) : TopologicalAbelianization (RelativeWeilGroup K L ι)) =
      (w : TopologicalAbelianization (WeilGroup K)) :=
  (relativeWeilAbelianizationEquiv K L ι).symm_apply_eq.mpr
    (relativeWeilAbelianizationEquiv_mk K L ι w).symm

/-- Composing `relativeWeilInl` with the abelianization of `W(L/K)` recovers
`weilTransferAbelianization` under `relativeWeilAbelianizationEquiv`. -/
@[simp, grind =] theorem relativeWeilAbelianizationEquiv_symm_mk_relativeWeilInl
    (z : TopologicalAbelianization (WeilGroup L)) :
    (relativeWeilAbelianizationEquiv K L ι).symm
      (relativeWeilInl K L ι z : TopologicalAbelianization (RelativeWeilGroup K L ι)) =
      weilTransferAbelianization K L ι z :=
  QuotientGroup.induction_on z fun w ↦ by
    rw [relativeWeilInl_mk, relativeWeilAbelianizationEquiv_symm_mk, weilTransferAbelianization_mk]

end RelativeWeilGroup

/-! ### Characteristic-zero reciprocity structure of `W(L/K)` -/

section RelativeWeilUnits

variable (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
  [ValuativeExtension K L] [FiniteDimensional K L] [IsGalois K L] (ι : L →ₐ[K] SeparableClosure K)

/-- The continuous homomorphism `Lˣ →ₜ* W(L/K)` obtained by composing `weilArtinMap L` with
`relativeWeilInl : W_L^{ab} →ₜ* W(L/K)`. -/
def unitsToRelativeWeil : Lˣ →ₜ* RelativeWeilGroup K L ι :=
  ⟨(relativeWeilInl K L ι).toMonoidHom.comp (weilArtinMap L),
    (relativeWeilInl K L ι).continuous.comp (continuous_weilArtinMap L)⟩

/-- Unfolded formula for the underlying monoid homomorphism of `unitsToRelativeWeil`. -/
theorem unitsToRelativeWeil_def : (unitsToRelativeWeil K L ι).toMonoidHom =
    (relativeWeilInl K L ι).toMonoidHom.comp (weilArtinMap L) := (rfl)

/-- Pointwise evaluation of `unitsToRelativeWeil K L ι` on `y : Lˣ`. -/
@[simp, grind =] theorem unitsToRelativeWeil_apply (y : Lˣ) :
    unitsToRelativeWeil K L ι y = relativeWeilInl K L ι (weilArtinMap L y) := (rfl)

/-- The image of `unitsToRelativeWeil : Lˣ →ₜ* W(L/K)` is `ker (relativeWeilProj K L ι)`. -/
theorem range_unitsToRelativeWeil_eq_ker_relativeWeilProj :
    (unitsToRelativeWeil K L ι).toMonoidHom.range = (relativeWeilProj K L ι).toMonoidHom.ker := by
  rw [ker_relativeWeilProj]; ext z
  simp only [MonoidHom.mem_range, ContinuousMonoidHom.coe_toMonoidHom]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨weilArtinMap L y, hy⟩, fun ⟨w, hw⟩ ↦ ?_⟩
  obtain ⟨y, rfl⟩ := surjective_weilArtinMap L w; exact ⟨y, hw⟩

end RelativeWeilUnits

section RelativeWeilCharZero

variable (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [CharZero K] [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsGalois K L]
  (ι : L →ₐ[K] SeparableClosure K)

/-- In characteristic zero, `unitsToRelativeWeil : Lˣ →ₜ* W(L/K)` is an open topological embedding.
Note `[CharZero L]` is derived automatically from `[Algebra K L]` and `[CharZero K]`. -/
theorem isOpenEmbedding_unitsToRelativeWeil : IsOpenEmbedding (unitsToRelativeWeil K L ι) := by
  let _ : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have heq : ⇑(unitsToRelativeWeil K L ι) = ⇑(relativeWeilInl K L ι) ∘ ⇑(localWeilArtinEquiv L) :=
    funext fun y ↦ (unitsToRelativeWeil_apply K L ι y).trans
      (congrArg _ (localWeilArtinEquiv_apply L y).symm)
  exact heq ▸ (isOpenEmbedding_relativeWeilInl K L ι).comp
    (localWeilArtinEquiv L).toHomeomorph.isOpenEmbedding

/-- **Local reciprocity for the relative Weil group**: in characteristic zero, composing
`localWeilArtinEquiv K` with `relativeWeilAbelianizationEquiv` yields `Kˣ ≃ₜ* W(L/K)^{ab}`. -/
def localRelativeWeilArtinEquiv : Kˣ ≃ₜ* TopologicalAbelianization (RelativeWeilGroup K L ι) :=
  (localWeilArtinEquiv K).trans (relativeWeilAbelianizationEquiv K L ι)

/-- Unfolded formula for `localRelativeWeilArtinEquiv`. -/
theorem localRelativeWeilArtinEquiv_def : localRelativeWeilArtinEquiv K L ι =
    (localWeilArtinEquiv K).trans (relativeWeilAbelianizationEquiv K L ι) := (rfl)

/-- Pointwise evaluation of `localRelativeWeilArtinEquiv K L ι` on `x : Kˣ`. -/
@[simp, grind =] theorem localRelativeWeilArtinEquiv_apply (x : Kˣ) :
    localRelativeWeilArtinEquiv K L ι x =
      relativeWeilAbelianizationEquiv K L ι (weilArtinMap K x) := by
  rw [localRelativeWeilArtinEquiv_def, ContinuousMulEquiv.trans_apply, localWeilArtinEquiv_apply]

/-- Pointwise evaluation of `(localRelativeWeilArtinEquiv K L ι).symm`. -/
@[simp, grind =] theorem localRelativeWeilArtinEquiv_symm_apply
    (z : TopologicalAbelianization (RelativeWeilGroup K L ι)) :
    (localRelativeWeilArtinEquiv K L ι).symm z =
      (localWeilArtinEquiv K).symm ((relativeWeilAbelianizationEquiv K L ι).symm z) := (rfl)

/-- Under `localRelativeWeilArtinEquiv`, the abelianization class of `unitsToRelativeWeil y` in
`W(L/K)^{ab}` corresponds to the norm `N_{L/K}(y) ∈ Kˣ`. -/
@[grind =] theorem localRelativeWeilArtinEquiv_symm_mk_unitsToRelativeWeil (y : Lˣ) :
    (localRelativeWeilArtinEquiv K L ι).symm
      (unitsToRelativeWeil K L ι y : TopologicalAbelianization (RelativeWeilGroup K L ι)) =
      Algebra.normUnits K y := by
  rw [localRelativeWeilArtinEquiv_symm_apply, unitsToRelativeWeil_apply,
    relativeWeilAbelianizationEquiv_symm_mk_relativeWeilInl,
    weilTransferAbelianization_weilArtinMap, ← localWeilArtinEquiv_apply,
    ContinuousMulEquiv.symm_apply_apply]

/-- Every relative local Weil group in characteristic zero is nontrivial. -/
instance instNontrivialRelativeWeilGroup : Nontrivial (RelativeWeilGroup K L ι) :=
  let _ : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  ⟨unitsToRelativeWeil K L ι (-1), unitsToRelativeWeil K L ι 1, fun h ↦ by
    have h1 := congrArg Units.val ((isOpenEmbedding_unitsToRelativeWeil K L ι).injective h)
    norm_num at h1⟩

end RelativeWeilCharZero

/-! ### Non-commutativity and concrete examples over `ℚ_[2]` -/

section Examples

/-- Over any nonarchimedean local field `K` of characteristic zero and any even-degree Galois
extension `L/K`, the relative Weil group `W(L/K)` is non-commutative. -/
theorem not_isMulCommutative_relativeWeilGroup_of_even_finrank (K L : Type) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K] [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [ValuativeExtension K L] [FiniteDimensional K L] [IsGalois K L]
    (ι : L →ₐ[K] SeparableClosure K) (heven : Even (Module.finrank K L)) :
    ¬ IsMulCommutative (RelativeWeilGroup K L ι) := by
  let _ : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  intro hcomm
  have hclos_bot : (commutator (RelativeWeilGroup K L ι)).topologicalClosure = ⊥ := by
    rw [commutator_eq_bot]; exact IsClosed.subgroup_topologicalClosure_eq isClosed_singleton
  have hinj_mk : Function.Injective
      (QuotientGroup.mk' (commutator (RelativeWeilGroup K L ι)).topologicalClosure) :=
    (MonoidHom.ker_eq_bot_iff _).mp ((QuotientGroup.ker_mk' _).trans hclos_bot)
  have hnorm_neg_one : Algebra.normUnits K (-1 : Lˣ) = 1 := Units.ext <| by
    rw [Algebra.coe_normUnits, Units.val_neg, Units.val_one, ← map_one (algebraMap K L),
      ← map_neg, Algebra.norm_algebraMap, Even.neg_one_pow heven, Units.val_one]
  have hmk_eq : (unitsToRelativeWeil K L ι (-1 : Lˣ) :
      TopologicalAbelianization (RelativeWeilGroup K L ι)) =
      (unitsToRelativeWeil K L ι 1 : TopologicalAbelianization (RelativeWeilGroup K L ι)) :=
    (localRelativeWeilArtinEquiv K L ι).symm.injective (by simp [hnorm_neg_one])
  have hval := congrArg Units.val
    ((isOpenEmbedding_unitsToRelativeWeil K L ι).injective (hinj_mk hmk_eq))
  norm_num at hval

/-- Trivial-extension example over `ℚ_[2]`: `W(ℚ_[2]/ℚ_[2])` is nontrivial and commutative. -/
theorem nontrivial_and_commutative_relativeWeilGroup_padicTwo_self :
    let ι : ℚ_[2] →ₐ[ℚ_[2]] SeparableClosure ℚ_[2] := Algebra.ofId ℚ_[2] (SeparableClosure ℚ_[2])
    Nontrivial (RelativeWeilGroup ℚ_[2] ℚ_[2] ι) ∧
      IsMulCommutative (RelativeWeilGroup ℚ_[2] ℚ_[2] ι) := by
  intro ι
  have hsub : Subsingleton Gal(ℚ_[2]/ℚ_[2]) :=
    (Nat.card_eq_one_iff_unique.mp (by rw [IsGalois.card_aut_eq_finrank, Module.finrank_self])).1
  have hsurj : Function.Surjective (relativeWeilInl ℚ_[2] ℚ_[2] ι) := fun z ↦ by
    have hz : z ∈ (relativeWeilProj ℚ_[2] ℚ_[2] ι).toMonoidHom.ker :=
      MonoidHom.mem_ker.mpr (Subsingleton.elim _ _)
    rwa [ker_relativeWeilProj] at hz
  exact ⟨inferInstance, ⟨⟨fun a b ↦ by
    obtain ⟨x, rfl⟩ := hsurj a; obtain ⟨y, rfl⟩ := hsurj b
    rw [← map_mul, ← map_mul, mul_comm x y]⟩⟩⟩

/-- Nontrivial Galois extension example over `ℚ_[2]`: for `UnramifiedQuadratic = ℚ₂(ζ₃)`, both
`Gal(ℚ₂(ζ₃)/ℚ₂)` and `W(ℚ₂(ζ₃)/ℚ₂)` are nontrivial, and `W(ℚ₂(ζ₃)/ℚ₂)` is non-commutative. -/
theorem nontrivial_and_noncommutative_relativeWeilGroup_unramifiedQuadratic :
    let ι : UnramifiedQuadratic →ₐ[ℚ_[2]] SeparableClosure ℚ_[2] := IsSepClosed.lift
    Nontrivial Gal(UnramifiedQuadratic/ℚ_[2]) ∧
      Nontrivial (RelativeWeilGroup ℚ_[2] UnramifiedQuadratic ι) ∧
      ¬ IsMulCommutative (RelativeWeilGroup ℚ_[2] UnramifiedQuadratic ι) := by
  intro ι
  exact ⟨nontrivial_algEquiv_unramifiedQuadratic, inferInstance,
    not_isMulCommutative_relativeWeilGroup_of_even_finrank ℚ_[2] UnramifiedQuadratic ι
      (by rw [UnramifiedQuadratic.finrank_eq_two]; exact even_two)⟩

end Examples

end

end PaperLib.NumberTheory.ClassFieldTheory
