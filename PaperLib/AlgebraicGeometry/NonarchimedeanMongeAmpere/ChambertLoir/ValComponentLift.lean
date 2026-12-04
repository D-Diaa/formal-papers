module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.ValComponentBound

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.AmplePositivity
import PaperLib.AlgebraicGeometry.Picard.Ample
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.FinitePresentation
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Stalk
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk

/-!
# Special-Fiber Section Lifting and Quotient-Isolation Stalk Morphism

Provides the two geometric/sheaf-theoretic inputs for the component lower bound:
1. `exists_global_lifts_of_specialFiber_stalks`: simultaneously lifts a finite tuple of stalk
   elements at a special-fiber point `z : specialFiber R 𝒳` to global sections of a single
   tensor power `ℋ^Dτ` on `𝒳`, matching `u k * g k` in a trivialization coordinate at `z`.
2. `exists_quotient_isolation_stalk_hom`: constructs a global morphism
   `η_ξ : 𝟙_ 𝒳.Modules ⟶ (ℋ.npow D_ξ).obj ⊗ 𝒬_ξ` whose stalk map at `ξ` kills precisely
   `(algebraMap R A_ξ π)`.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace Filter
open TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.ValEuler AlgebraicGeometry.ValSnapper AlgebraicGeometry.ValPositivity
open AlgebraicGeometry.ValVanishing AlgebraicGeometry.ValSerre AlgebraicGeometry.ValLength
open AlgebraicGeometry.ValLocalization AlgebraicGeometry.ValLocalizationEval
open AlgebraicGeometry.ValComponentEval AlgebraicGeometry.ValComponentBound
open scoped BigOperators TensorProduct ZeroObject

namespace AlgebraicGeometry.ValComponentLift

section SpecialFiberLifting

/-- Lift any finite tuple `g : Fin m → 𝒪_{𝒳_s, z}` of stalk elements at a special-fiber
point `z` to global sections `τ k : Γ(ℋ^Dτ, ⊤)` on the projective flat model `𝒳` (for a
single positive tensor power `Dτ`), matching `u k * g k` in a coordinate at `z`. -/
theorem exists_global_lifts_of_specialFiber_stalks (K : Type u) [NormedField K]
    [IsUltrametricDist K] (𝒳 : Scheme.{u})
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    (ℋ : InvertibleSheaf 𝒳) (hℋ : ℋ.IsVeryAmple (NormedField.valuationSubring K))
    (z : specialFiber (NormedField.valuationSubring K) 𝒳)
    {m : ℕ} (g : Fin m →
      (specialFiber (NormedField.valuationSubring K) 𝒳).presheaf.stalk z) :
    ∃ (Dτ : ℕ) (τ : Fin m → Γ((ℋ.npow Dτ).obj, ⊤))
      (e_s : ((InvertibleSheaf.pullback (specialFiberFst (NormedField.valuationSubring K) 𝒳)).obj
        (ℋ.npow Dτ)).obj.presheaf.stalk z ≃ₗ[
          (specialFiber (NormedField.valuationSubring K) 𝒳).presheaf.stalk z]
        (specialFiber (NormedField.valuationSubring K) 𝒳).presheaf.stalk z)
      (u : Fin m →
        ((specialFiber (NormedField.valuationSubring K) 𝒳).presheaf.stalk z)ˣ),
      ∀ k : Fin m,
        e_s (((InvertibleSheaf.pullback
          (specialFiberFst (NormedField.valuationSubring K) 𝒳)).obj
            (ℋ.npow Dτ)).obj.presheaf.germ ⊤ z trivial
              ((specialFiberFst (NormedField.valuationSubring K) 𝒳).pullbackSections
                (ℋ.npow Dτ).obj ⊤ (τ k))) =
          (u k : (specialFiber (NormedField.valuationSubring K) 𝒳).presheaf.stalk z) *
            g k := by
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let iκ : Spec (.of κ) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  let p𝒳 : 𝒳 ⟶ Spec (.of R) := 𝒳 ↘ Spec (.of R)
  let 𝒳s := specialFiber R 𝒳
  let fst : 𝒳s ⟶ 𝒳 := specialFiberFst R 𝒳
  let snd : 𝒳s ⟶ Spec (.of κ) := specialFiberSnd R 𝒳
  let ξ : 𝒳 := fst z
  let A_s := 𝒳s.presheaf.stalk z
  have hpb_s : IsPullback fst snd p𝒳 iκ := IsPullback.of_hasPullback p𝒳 iκ
  have _ : IsClosedImmersion iκ :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have _ : IsClosedImmersion fst :=
    MorphismProperty.of_isPullback hpb_s.flip ‹IsClosedImmersion iκ›
  have _ : IsProper p𝒳 := inferInstance
  have _ : CompactSpace 𝒳 := QuasiCompact.compactSpace_of_compactSpace p𝒳
  have _ : IsSeparated (terminal.from 𝒳) := isSeparated_terminal_of_isProjectiveOver (R := R)
  have _ : QuasiSeparatedSpace 𝒳 := quasiSeparatedSpace_of_quasiSeparated (terminal.from 𝒳)
  have _ : IsProper snd := MorphismProperty.of_isPullback hpb_s ‹IsProper p𝒳›
  have _ : CompactSpace 𝒳s := QuasiCompact.compactSpace_of_compactSpace snd
  have _ : QuasiSeparated (terminal.from 𝒳s) := by
    rw [Subsingleton.elim (terminal.from 𝒳s) (fst ≫ terminal.from 𝒳)]
    exact MorphismProperty.comp_mem _ fst (terminal.from 𝒳) inferInstance inferInstance
  have _ : QuasiSeparatedSpace 𝒳s := quasiSeparatedSpace_of_quasiSeparated (terminal.from 𝒳s)
  choose U_k hzU_k r_k hr_k using fun k : Fin m ↦ 𝒳s.presheaf.exists_germ_eq (g k)
  let U : 𝒳s.Opens := ⟨⋂ k : Fin m, (U_k k : Set 𝒳s),
    isOpen_iInter_of_finite fun k ↦ (U_k k).2⟩
  have hzU : z ∈ U := Set.mem_iInter.mpr fun k ↦ hzU_k k
  have hU_le : ∀ k : Fin m, U ≤ U_k k := fun k ↦
    Set.iInter_subset (fun j ↦ (U_k j : Set 𝒳s)) k
  let r' : Fin m → Γ(𝒳s, U) := fun k ↦
    𝒳s.presheaf.map (homOfLE (hU_le k)).op (r_k k)
  have hr'_germ : ∀ k, 𝒳s.presheaf.germ U z hzU (r' k) = g k := fun k ↦ by
    dsimp only [r']
    rw [TopCat.Presheaf.germ_res_apply 𝒳s.presheaf (homOfLE (hU_le k)) z hzU (r_k k)]
    exact hr_k k
  obtain ⟨W_set, hW_open, hW_eq⟩ := fst.isClosedEmbedding.isInducing.isOpen_iff.mp U.2
  let W : 𝒳.Opens := ⟨W_set, hW_open⟩
  have hfstW : fst ⁻¹ᵁ W = U := Opens.ext hW_eq
  have hξW : ξ ∈ W := by
    change fst.base z ∈ W_set
    have : z ∈ fst.base ⁻¹' W_set := hW_eq.symm ▸ hzU
    exact this
  obtain ⟨D₀, hD₀_pos, L₀, hL₀_mk, s₀_L, hξs₀, hs₀W, -⟩ :=
    (InvertibleSheaf.isAmple_iff.mp hℋ.isAmple).exists_mem_nonvanishingLocus_le hξW
  obtain ⟨eL₀_obj⟩ := LineBundleClass.mk_eq_mk_iff.mp
    (hL₀_mk.trans (InvertibleSheaf.mk_npow ℋ D₀).symm)
  let s₀ : Γ((ℋ.npow D₀).obj, ⊤) := eL₀_obj.hom.app ⊤ s₀_L
  have hnv_s₀ : (ℋ.npow D₀).obj.nonvanishingLocus s₀ = L₀.obj.nonvanishingLocus s₀_L :=
    Scheme.Modules.nonvanishingLocus_hom_app eL₀_obj s₀_L
  have hξ_nv₀ : ξ ∈ (ℋ.npow D₀).obj.nonvanishingLocus s₀ := hnv_s₀.symm ▸ hξs₀
  have hnv₀_le : (ℋ.npow D₀).obj.nonvanishingLocus s₀ ≤ W := hnv_s₀.symm ▸ hs₀W
  let L_s : InvertibleSheaf 𝒳s := (InvertibleSheaf.pullback fst).obj (ℋ.npow D₀)
  let s_s : Γ(L_s.obj, ⊤) := fst.pullbackSections (ℋ.npow D₀).obj ⊤ s₀
  let V_s : 𝒳s.Opens := L_s.obj.nonvanishingLocus s_s
  have hV_s_eq : V_s = fst ⁻¹ᵁ (ℋ.npow D₀).obj.nonvanishingLocus s₀ := by
    dsimp only [V_s, L_s, s_s]
    exact InvertibleSheaf.nonvanishingLocus_pullbackSections fst (ℋ.npow D₀) ⊤ s₀
  have hzV_s : z ∈ V_s := hV_s_eq.symm ▸ hξ_nv₀
  have hV_s_le : V_s ≤ U := by
    rw [hV_s_eq, ← hfstW]
    exact fun y hy ↦ hnv₀_le hy
  let t_k : Fin m → Γ((InvertibleSheaf.trivial 𝒳s).obj, V_s) := fun k ↦
    (InvertibleSheaf.trivialObjIsoUnit 𝒳s).inv.app V_s
      (𝒳s.presheaf.map (homOfLE hV_s_le).op (r' k))
  choose p_k hp_k u_k hu_k_res _ using fun k : Fin m ↦
    InvertibleSheaf.exists_tensorPowLeftSection_nonvanishingLocus_eq
      L_s (InvertibleSheaf.trivial 𝒳s) s_s (t_k k)
  let p : ℕ := max 1 (Finset.univ.sup p_k)
  have hp_ge : ∀ k : Fin m, p_k k ≤ p := fun k ↦
    (Finset.le_sup (Finset.mem_univ k)).trans (le_max_right 1 _)
  let D_L : ℕ := D₀ * p
  let M_L : InvertibleSheaf 𝒳s := (InvertibleSheaf.pullback fst).obj (ℋ.npow D_L)
  let e_iso : ∀ k : Fin m,
      (InvertibleSheaf.tensorPowLeft L_s
        (InvertibleSheaf.tensorPowLeft L_s (InvertibleSheaf.trivial 𝒳s) (p_k k))
        (p - p_k k)).obj ≅ M_L.obj := fun k ↦ by
    have hmk : LineBundleClass.mk (InvertibleSheaf.tensorPowLeft L_s
        (InvertibleSheaf.tensorPowLeft L_s (InvertibleSheaf.trivial 𝒳s) (p_k k))
        (p - p_k k)) = LineBundleClass.mk M_L := by
      rw [InvertibleSheaf.mk_tensorPowLeft, InvertibleSheaf.mk_tensorPowLeft,
        LineBundleClass.mk_trivial, mul_one, ← pow_add, Nat.sub_add_cancel (hp_ge k)]
      dsimp only [L_s, M_L, D_L]
      rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
        InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow, ← LineBundleClass.pullbackHom_apply,
        ← LineBundleClass.pullbackHom_apply, ← map_pow, ← pow_mul]
    exact Classical.choice (LineBundleClass.mk_eq_mk_iff.mp hmk)
  let σ : Fin m → Γ(M_L.obj, ⊤) := fun k ↦
    (e_iso k).hom.app ⊤ (InvertibleSheaf.tensorPowLeftSection L_s
      (InvertibleSheaf.tensorPowLeft L_s (InvertibleSheaf.trivial 𝒳s) (p_k k))
      (p - p_k k) ⊤ s_s (u_k k))
  obtain ⟨m₀, hm₀⟩ :=
    surjective_pullbackSections_specialFiber_of_isVeryAmple 𝒳 (ℋ.npow D_L) ℋ hℋ
  let m₁ : ℕ := max 1 m₀
  have hm₁_ge : m₀ ≤ m₁ := le_max_right 1 m₀
  have hm₁_pos : 0 < m₁ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 m₀)
  obtain ⟨s_gg, hξ_gg⟩ :=
    (InvertibleSheaf.isGloballyGenerated_iff.mp hℋ.isGloballyGenerated) ξ
  let Mb := InvertibleSheaf.tensorPowLeft ℋ (InvertibleSheaf.trivial 𝒳) m₁
  let one_top : Γ(𝟙_ 𝒳.Modules, ⊤) := (1 : Γ(𝒳, ⊤))
  let b_raw : Γ(Mb.obj, ⊤) := InvertibleSheaf.tensorPowLeftSection ℋ
    (InvertibleSheaf.trivial 𝒳) m₁ ⊤ s_gg
    ((InvertibleSheaf.trivialObjIsoUnit 𝒳).inv.app ⊤ one_top)
  have hξ_braw : ξ ∈ Mb.obj.nonvanishingLocus b_raw := by
    dsimp only [Mb, b_raw]
    rw [InvertibleSheaf.nonvanishingLocus_tensorPowLeftSection_of_pos _ _ hm₁_pos]
    refine ⟨hξ_gg, ?_⟩
    change ξ ∈ (InvertibleSheaf.trivial 𝒳).obj.nonvanishingLocus
      ((InvertibleSheaf.trivialObjIsoUnit 𝒳).symm.hom.app ⊤ one_top)
    rw [Scheme.Modules.nonvanishingLocus_hom_app (InvertibleSheaf.trivialObjIsoUnit 𝒳).symm one_top]
    change ξ ∈ Scheme.Modules.nonvanishingLocus (SheafOfModules.unit 𝒳.ringCatSheaf) one_top
    rw [Scheme.Modules.nonvanishingLocus_unit one_top]
    exact (Scheme.mem_basicOpen 𝒳 one_top ξ trivial).mpr
      (by change IsUnit (𝒳.presheaf.germ ⊤ ξ trivial (1 : Γ(𝒳, ⊤))); rw [map_one]; exact isUnit_one)
  have hmk_Mb : LineBundleClass.mk Mb = LineBundleClass.mk (ℋ.npow m₁) := by
    rw [InvertibleSheaf.mk_tensorPowLeft, LineBundleClass.mk_trivial, mul_one,
      InvertibleSheaf.mk_npow]
  let eMb_obj : Mb.obj ≅ (ℋ.npow m₁).obj :=
    Classical.choice (LineBundleClass.mk_eq_mk_iff.mp hmk_Mb)
  let b_X : Γ((ℋ.npow m₁).obj, ⊤) := eMb_obj.hom.app ⊤ b_raw
  have hξ_bX : ξ ∈ (ℋ.npow m₁).obj.nonvanishingLocus b_X :=
    (Scheme.Modules.nonvanishingLocus_hom_app eMb_obj b_raw).symm ▸ hξ_braw
  let b_s : Γ(((InvertibleSheaf.pullback fst).obj (ℋ.npow m₁)).obj, ⊤) :=
    fst.pullbackSections (ℋ.npow m₁).obj ⊤ b_X
  let Dτ : ℕ := D_L + m₁
  have hmk_pb_prod : LineBundleClass.mk
      (M_L.tensorProduct ((InvertibleSheaf.pullback fst).obj (ℋ.npow m₁))) =
      LineBundleClass.mk ((InvertibleSheaf.pullback fst).obj
        ((ℋ.npow D_L).tensorProduct (ℋ.npow m₁))) := by
    dsimp only [M_L]
    rw [LineBundleClass.mk_tensorProduct, ← LineBundleClass.pullback_mk,
      ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
      LineBundleClass.mk_tensorProduct, ← LineBundleClass.pullbackHom_apply,
      ← LineBundleClass.pullbackHom_apply, ← LineBundleClass.pullbackHom_apply, ← map_mul]
  let e_pb_prod_obj :
      (M_L.tensorProduct ((InvertibleSheaf.pullback fst).obj (ℋ.npow m₁))).obj ≅
        ((InvertibleSheaf.pullback fst).obj
          ((ℋ.npow D_L).tensorProduct (ℋ.npow m₁))).obj :=
    Classical.choice (LineBundleClass.mk_eq_mk_iff.mp hmk_pb_prod)
  have hmk_Dτ : LineBundleClass.mk ((ℋ.npow D_L).tensorProduct (ℋ.npow m₁)) =
      LineBundleClass.mk (ℋ.npow Dτ) := by
    dsimp only [Dτ]
    rw [LineBundleClass.mk_tensorProduct, InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow,
      InvertibleSheaf.mk_npow, ← pow_add]
  let e_Dτ_obj : ((ℋ.npow D_L).tensorProduct (ℋ.npow m₁)).obj ≅ (ℋ.npow Dτ).obj :=
    Classical.choice (LineBundleClass.mk_eq_mk_iff.mp hmk_Dτ)
  let e_Dτ : (ℋ.npow D_L).tensorProduct (ℋ.npow m₁) ≅ ℋ.npow Dτ :=
    ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible 𝒳) e_Dτ_obj
  let target_s : Fin m → Γ(((InvertibleSheaf.pullback fst).obj
      ((ℋ.npow D_L).tensorProduct (ℋ.npow m₁))).obj, ⊤) :=
    fun k ↦ e_pb_prod_obj.hom.app ⊤ (InvertibleSheaf.tmulSection M_L _ ⊤ (σ k) b_s)
  choose τ_prod hτ_prod using fun k : Fin m ↦ hm₀ m₁ hm₁_ge (target_s k)
  let τ : Fin m → Γ((ℋ.npow Dτ).obj, ⊤) := fun k ↦ e_Dτ_obj.hom.app ⊤ (τ_prod k)
  obtain ⟨e_L⟩ := stalk_invertible_coord_equiv L_s z
  obtain ⟨e_triv⟩ := stalk_invertible_coord_equiv (InvertibleSheaf.trivial 𝒳s) z
  obtain ⟨e_ML⟩ := stalk_invertible_coord_equiv M_L z
  obtain ⟨e_bm⟩ := stalk_invertible_coord_equiv
    ((InvertibleSheaf.pullback fst).obj (ℋ.npow m₁)) z
  obtain ⟨e_prod_s⟩ := stalk_invertible_coord_equiv
    (M_L.tensorProduct ((InvertibleSheaf.pullback fst).obj (ℋ.npow m₁))) z
  obtain ⟨e_pb_D⟩ := stalk_invertible_coord_equiv
    ((InvertibleSheaf.pullback fst).obj ((ℋ.npow D_L).tensorProduct (ℋ.npow m₁))) z
  obtain ⟨e_s⟩ := stalk_invertible_coord_equiv
    ((InvertibleSheaf.pullback fst).obj (ℋ.npow Dτ)) z
  obtain ⟨u_pb_eDτ, hu_pb_eDτ⟩ := stalk_iso_compat z e_pb_D e_s
    ((Scheme.Modules.pullback fst).mapIso e_Dτ_obj)
  obtain ⟨u_pb_prod, hu_pb_prod⟩ := stalk_iso_compat z e_prod_s e_pb_D e_pb_prod_obj
  obtain ⟨u_mul, hu_mul⟩ := stalk_mult_compat M_L
    ((InvertibleSheaf.pullback fst).obj (ℋ.npow m₁)) z e_ML e_bm e_prod_s
  obtain ⟨e_unit_s⟩ := stalk_invertible_coord_equiv ⟨𝟙_ 𝒳s.Modules, inferInstance⟩ z
  obtain ⟨u_triv, hu_triv⟩ := stalk_iso_compat z e_unit_s e_triv
    (InvertibleSheaf.trivialObjIsoUnit 𝒳s).symm
  let one_top_s : Γ((⟨𝟙_ 𝒳s.Modules, inferInstance⟩ : InvertibleSheaf 𝒳s).obj, ⊤) :=
    (1 : Γ(𝒳s, ⊤))
  have hz_one_s : z ∈ (⟨𝟙_ 𝒳s.Modules, inferInstance⟩ : InvertibleSheaf 𝒳s).obj.nonvanishingLocus
      one_top_s := by
    change z ∈ Scheme.Modules.nonvanishingLocus (SheafOfModules.unit 𝒳s.ringCatSheaf)
      (1 : Γ(𝒳s, ⊤))
    rw [Scheme.Modules.nonvanishingLocus_unit]
    exact (Scheme.mem_basicOpen 𝒳s 1 z trivial).mpr (by rw [map_one]; exact isUnit_one)
  have hu_one_s := isUnit_stalk_coord_of_mem_nonvanishingLocus
    ⟨𝟙_ 𝒳s.Modules, inferInstance⟩ z e_unit_s trivial one_top_s hz_one_s
  have hs_unit : IsUnit (e_L (L_s.obj.presheaf.germ ⊤ z trivial s_s)) :=
    isUnit_stalk_coord_of_mem_nonvanishingLocus L_s z e_L trivial s_s hzV_s
  have hbs_nv : z ∈ ((InvertibleSheaf.pullback fst).obj (ℋ.npow m₁)).obj.nonvanishingLocus
      b_s :=
    (InvertibleSheaf.nonvanishingLocus_pullbackSections fst (ℋ.npow m₁) ⊤ b_X).symm ▸ hξ_bX
  have hb_unit : IsUnit (e_bm (((InvertibleSheaf.pullback fst).obj
      (ℋ.npow m₁)).obj.presheaf.germ ⊤ z trivial b_s)) :=
    isUnit_stalk_coord_of_mem_nonvanishingLocus _ z e_bm trivial b_s hbs_nv
  have hu_k_exists : ∀ k : Fin m, ∃ u : A_sˣ,
      e_s (((InvertibleSheaf.pullback fst).obj (ℋ.npow Dτ)).obj.presheaf.germ ⊤ z trivial
        (fst.pullbackSections (ℋ.npow Dτ).obj ⊤ (τ k))) = (u : A_s) * g k := by
    intro k
    let P_k := InvertibleSheaf.tensorPowLeft L_s (InvertibleSheaf.trivial 𝒳s) (p_k k)
    let Q_k := InvertibleSheaf.tensorPowLeft L_s P_k (p - p_k k)
    obtain ⟨e_Pk⟩ := stalk_invertible_coord_equiv P_k z
    obtain ⟨e_Qk⟩ := stalk_invertible_coord_equiv Q_k z
    obtain ⟨u_pow1, hu_pow1⟩ :=
      stalk_tensorPowLeftSection_compat L_s (InvertibleSheaf.trivial 𝒳s) z (p_k k) e_L e_triv e_Pk
    obtain ⟨u_pow2, hu_pow2⟩ :=
      stalk_tensorPowLeftSection_compat L_s P_k z (p - p_k k) e_L e_Pk e_Qk
    obtain ⟨u_ek, hu_ek⟩ := stalk_iso_compat z e_Qk e_ML (e_iso k)
    have hnat_pb : fst.pullbackSections (ℋ.npow Dτ).obj ⊤ (τ k) =
        ((Scheme.Modules.pullback fst).map e_Dτ_obj.hom).app (fst ⁻¹ᵁ ⊤)
          (fst.pullbackSections ((ℋ.npow D_L).tensorProduct (ℋ.npow m₁)).obj ⊤
            (τ_prod k)) := by
      dsimp only [τ]
      rw [Scheme.Hom.pullbackSections_naturality]
    have hτ_germ : e_s (((InvertibleSheaf.pullback fst).obj (ℋ.npow Dτ)).obj.presheaf.germ
          ⊤ z trivial (fst.pullbackSections (ℋ.npow Dτ).obj ⊤ (τ k))) =
        (u_pb_eDτ : A_s) * e_pb_D (((InvertibleSheaf.pullback fst).obj
          ((ℋ.npow D_L).tensorProduct (ℋ.npow m₁))).obj.presheaf.germ ⊤ z trivial
            (target_s k)) := by
      have hnat' : fst.pullbackSections (ℋ.npow Dτ).obj ⊤ (τ k) =
          ((Scheme.Modules.pullback fst).map e_Dτ_obj.hom).app ⊤
            (fst.pullbackSections ((ℋ.npow D_L).tensorProduct (ℋ.npow m₁)).obj ⊤
              (τ_prod k)) :=
        hnat_pb
      rw [hnat', ← hτ_prod k]
      erw [← stalkMapLinear_germ]
      exact hu_pb_eDτ _
    have htarget_germ : e_pb_D (((InvertibleSheaf.pullback fst).obj
          ((ℋ.npow D_L).tensorProduct (ℋ.npow m₁))).obj.presheaf.germ ⊤ z trivial
            (target_s k)) =
        (u_pb_prod : A_s) * (u_mul : A_s) *
          (e_ML (M_L.obj.presheaf.germ ⊤ z trivial (σ k)) *
            e_bm (((InvertibleSheaf.pullback fst).obj (ℋ.npow m₁)).obj.presheaf.germ
              ⊤ z trivial b_s)) := by
      dsimp only [target_s]
      erw [← stalkMapLinear_germ, hu_pb_prod, hu_mul trivial (σ k) b_s]
      ring
    have hσ_germ : e_ML (M_L.obj.presheaf.germ ⊤ z trivial (σ k)) =
        (u_ek : A_s) * ((e_L (L_s.obj.presheaf.germ ⊤ z trivial s_s)) ^ (p - p_k k) *
          e_Pk (P_k.obj.presheaf.germ ⊤ z trivial (u_k k)) * (u_pow2 : A_s)) := by
      dsimp only [σ]
      erw [← stalkMapLinear_germ, hu_ek, hu_pow2 trivial]
    have hu_k_germ : e_Pk (P_k.obj.presheaf.germ ⊤ z trivial (u_k k)) =
        (e_L (L_s.obj.presheaf.germ ⊤ z trivial s_s)) ^ (p_k k) *
          ((u_triv : A_s) * (hu_one_s.unit : A_s) * g k) * (u_pow1 : A_s) := by
      have hres_u : P_k.obj.presheaf.germ ⊤ z trivial (u_k k) =
          P_k.obj.presheaf.germ V_s z hzV_s (P_k.obj.presheaf.map V_s.leTop.op (u_k k)) :=
        (TopCat.Presheaf.germ_res_apply P_k.obj.presheaf V_s.leTop z hzV_s (u_k k)).symm
      rw [hres_u, hu_k_res k, hu_pow1 hzV_s]
      have hs_res : L_s.obj.presheaf.germ V_s z hzV_s (L_s.obj.presheaf.map V_s.leTop.op s_s) =
          L_s.obj.presheaf.germ ⊤ z trivial s_s :=
        TopCat.Presheaf.germ_res_apply L_s.obj.presheaf V_s.leTop z hzV_s s_s
      have ht_res :
          e_triv ((InvertibleSheaf.trivial 𝒳s).obj.presheaf.germ V_s z hzV_s (t_k k)) =
            (u_triv : A_s) * (hu_one_s.unit : A_s) * g k := by
        dsimp only [t_k]
        erw [← stalkMapLinear_germ, hu_triv]
        let rV : Γ(𝒳s, V_s) := 𝒳s.presheaf.map (homOfLE hV_s_le).op (r' k)
        have hrV_eq : (rV : Γ((𝟙_ 𝒳s.Modules), V_s)) =
            rV • ((𝟙_ 𝒳s.Modules).presheaf.map V_s.leTop.op one_top_s) := by
          change rV = rV * (𝒳s.presheaf.map V_s.leTop.op (1 : Γ(𝒳s, ⊤)))
          rw [map_one, mul_one]
        have he_rV : e_unit_s ((𝟙_ 𝒳s.Modules).presheaf.germ V_s z hzV_s rV) =
            𝒳s.presheaf.germ V_s z hzV_s rV * (hu_one_s.unit : A_s) := by
          conv_lhs => rw [hrV_eq]
          rw [(𝟙_ 𝒳s.Modules).germ_smul z V_s hzV_s,
            TopCat.Presheaf.germ_res_apply (𝟙_ 𝒳s.Modules).presheaf V_s.leTop z hzV_s one_top_s,
            e_unit_s.map_smul, smul_eq_mul, hu_one_s.unit_spec]
        change (u_triv : A_s) * e_unit_s ((𝟙_ 𝒳s.Modules).presheaf.germ V_s z hzV_s rV) = _
        rw [he_rV]
        have hrg : 𝒳s.presheaf.germ V_s z hzV_s rV = g k := by
          dsimp only [rV]
          rw [TopCat.Presheaf.germ_res_apply 𝒳s.presheaf _ z hzV_s, hr'_germ k]
        rw [hrg]; ring
      rw [hs_res, ht_res]
    let u_tot : A_sˣ := u_pb_eDτ * u_pb_prod * u_mul * u_ek * u_pow2 * u_pow1 *
      u_triv * hu_one_s.unit * (hs_unit.unit ^ p) * hb_unit.unit
    refine ⟨u_tot, ?_⟩
    rw [hτ_germ, htarget_germ, hσ_germ, hu_k_germ]
    have hpow : e_L (L_s.obj.presheaf.germ ⊤ z trivial s_s) ^ (p - p_k k) *
        e_L (L_s.obj.presheaf.germ ⊤ z trivial s_s) ^ (p_k k) =
        ((hs_unit.unit ^ p : A_sˣ) : A_s) := by
      rw [← pow_add, Nat.sub_add_cancel (hp_ge k), Units.val_pow_eq_pow_val, hs_unit.unit_spec]
    dsimp only [u_tot]
    rw [Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul,
      Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val]
    have hb_spec : (hb_unit.unit : A_s) = e_bm (((InvertibleSheaf.pullback fst).obj
        (ℋ.npow m₁)).obj.presheaf.germ ⊤ z trivial b_s) := hb_unit.unit_spec
    conv_rhs => rw [hb_spec]
    calc (u_pb_eDτ : A_s) * ((u_pb_prod : A_s) * (u_mul : A_s) *
          ((u_ek : A_s) * (e_L (L_s.obj.presheaf.germ ⊤ z trivial s_s) ^ (p - p_k k) *
            (e_L (L_s.obj.presheaf.germ ⊤ z trivial s_s) ^ p_k k *
              ((u_triv : A_s) * (hu_one_s.unit : A_s) * g k) *
              (u_pow1 : A_s)) * (u_pow2 : A_s)) *
            e_bm (((InvertibleSheaf.pullback fst).obj (ℋ.npow m₁)).obj.presheaf.germ
              ⊤ z trivial b_s)))
        = (u_pb_eDτ : A_s) * (u_pb_prod : A_s) * (u_mul : A_s) * (u_ek : A_s) *
            (u_pow2 : A_s) * (u_pow1 : A_s) * (u_triv : A_s) * (hu_one_s.unit : A_s) *
            (e_L (L_s.obj.presheaf.germ ⊤ z trivial s_s) ^ (p - p_k k) *
              e_L (L_s.obj.presheaf.germ ⊤ z trivial s_s) ^ p_k k) *
            e_bm (((InvertibleSheaf.pullback fst).obj (ℋ.npow m₁)).obj.presheaf.germ
              ⊤ z trivial b_s) * g k := by ring
      _ = (u_pb_eDτ : A_s) * (u_pb_prod : A_s) * (u_mul : A_s) * (u_ek : A_s) *
            (u_pow2 : A_s) * (u_pow1 : A_s) * (u_triv : A_s) * (hu_one_s.unit : A_s) *
            ((hs_unit.unit ^ p : A_sˣ) : A_s) *
            e_bm (((InvertibleSheaf.pullback fst).obj (ℋ.npow m₁)).obj.presheaf.germ
              ⊤ z trivial b_s) * g k := by rw [hpow]
  choose u hu using hu_k_exists
  exact ⟨Dτ, τ, e_s, u, hu⟩

end SpecialFiberLifting

section QuotientIsolationStalk

private noncomputable def tensorStalkEquivLocal {Y : Scheme.{u}} (M N : Y.Modules) (x : Y) :
    (M ⊗ N).presheaf.stalk x ≃ₗ[Y.presheaf.stalk x]
      M.presheaf.stalk x ⊗[Y.presheaf.stalk x] N.presheaf.stalk x :=
  let iso : M ⊗ N ≅ SheafOfModules.tensorProduct Y.sheaf M N :=
    M.tensorUnderlyingIso N ≪≫ (SheafOfModules.tensorProductIso Y.sheaf M N).symm
  let e₁ := LinearEquiv.ofLinearMap (stalkMapLinear x iso.hom) (stalkMapLinear x iso.inv)
    (by erw [ValLocalizationEval.stalkMapLinear_comp, iso.inv_hom_id,
      ValLocalizationEval.stalkMapLinear_id])
    (by erw [ValLocalizationEval.stalkMapLinear_comp, iso.hom_inv_id,
      ValLocalizationEval.stalkMapLinear_id])
  let e₂ := SheafOfModules.tensorStalkEquiv Y.sheaf M N x
  { toFun := fun z ↦ e₂ (e₁ z)
    invFun := fun z ↦ e₁.symm (e₂.symm z)
    map_add' := fun a b ↦
      (congrArg e₂ (e₁.map_add a b)).trans (e₂.map_add (e₁ a) (e₁ b))
    map_smul' := fun r a ↦ (congrArg e₂ (e₁.map_smul r a)).trans (e₂.map_smul r (e₁ a))
    left_inv := fun z ↦
      (congrArg e₁.symm (e₂.symm_apply_apply (e₁ z))).trans (e₁.symm_apply_apply z)
    right_inv := fun z ↦
      (congrArg e₂ (e₁.apply_symm_apply (e₂.symm z))).trans (e₂.apply_symm_apply z) }

private lemma shortExact_sections_of_isQuasicoherent_local {Y : Scheme.{u}}
    {S : ShortComplex Y.Modules} (hS : S.ShortExact)
    [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent]
    (U : Y.Opens) (hU : IsAffineOpen U) :
    let fU := ((Scheme.Modules.sectionsFunctor U).map S.f).hom
    let gU := ((Scheme.Modules.sectionsFunctor U).map S.g).hom
    Function.Injective fU ∧ Function.Surjective gU ∧ Function.Exact fU gU := by
  let E := Scheme.Modules.sectionsFunctor U
  have _ : PreservesFiniteLimits E := inferInstanceAs (PreservesFiniteLimits
    (SheafOfModules.forget Y.ringCatSheaf ⋙ PresheafOfModules.evaluation _ (op U)))
  have _ : E.Additive := E.additive_of_preserves_binary_products
  have hleft :=
    (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono E).mp inferInstance S hS
  have _ : Epi S.g := hS.epi_g
  have hsurj : Function.Surjective (E.map S.g).hom :=
    Scheme.Modules.Hom.app_surjective_of_epi_of_isAffineOpen S.g U hU
  exact ⟨(ModuleCat.mono_iff_injective (E.map S.f)).mp hleft.2, hsurj,
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (S.map E)).mp hleft.1⟩

private lemma stalk_shortExact_linear_local {Y : Scheme.{u}}
    {S : ShortComplex Y.Modules} (hS : S.ShortExact)
    [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent] (x : Y) :
    Function.Exact (stalkMapLinear x S.f) (stalkMapLinear x S.g) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  obtain ⟨_, _, hexU⟩ := shortExact_sections_of_isQuasicoherent_local hS U hU
  let η : U := ⟨x, hxU⟩
  let _ := TopCat.Presheaf.algebra_section_stalk Y.presheaf η
  let _ := S.X₁.moduleSectionStalk η
  let _ := S.X₂.moduleSectionStalk η
  let _ := S.X₃.moduleSectionStalk η
  have _ := S.X₁.isScalarTower_sectionStalk η
  have _ := S.X₂.isScalarTower_sectionStalk η
  have _ := S.X₃.isScalarTower_sectionStalk η
  have _ := hU.isLocalization_stalk η
  have hloc₂ := S.X₂.isLocalizedModule_germₗ η hU
  have hloc₃ := S.X₃.isLocalizedModule_germₗ η hU
  let f := stalkMapLinear x S.f
  let g := stalkMapLinear x S.g
  rw [LinearMap.exact_iff]
  ext y
  constructor
  · intro hy
    obtain ⟨⟨m₂, s⟩, hms⟩ := hloc₂.surj y
    have hgm : S.X₃.germₗ η (S.g.app U m₂) = 0 := by
      have h1 : g (S.X₂.germₗ η m₂) = S.X₃.germₗ η (S.g.app U m₂) := by
        rw [Scheme.Modules.germₗ_apply, Scheme.Modules.germₗ_apply]
        exact stalkMapLinear_germ x S.g U hxU m₂
      rw [← h1, ← hms]
      change g (algebraMap Γ(Y, U) (Y.presheaf.stalk x) s.1 • y) = 0
      rw [map_smul, hy, smul_zero]
    obtain ⟨c, hc⟩ := hloc₃.exists_of_eq (x₁ := S.g.app U m₂) (x₂ := 0) (by
      simpa [map_zero] using hgm)
    have hcg : ((Scheme.Modules.sectionsFunctor U).map S.g).hom (c.1 • m₂) = 0 := by
      change S.g.app U (c.1 • m₂) = 0
      rw [Scheme.Modules.Hom.app_smul]
      simpa [Submonoid.smul_def] using hc
    obtain ⟨m₁, hm₁⟩ := (hexU (c.1 • m₂)).mp hcg
    let u : (Y.presheaf.stalk x)ˣ :=
      (IsLocalization.map_units (Y.presheaf.stalk x) (c * s)).unit
    refine ⟨(u⁻¹ : (Y.presheaf.stalk x)ˣ) • S.X₁.germₗ η m₁, ?_⟩
    rw [Units.smul_def, map_smul]
    let m₁' : Γ(S.X₁, U) := m₁
    have hfm : f (S.X₁.germₗ η m₁') = S.X₂.germₗ η (c.1 • m₂) := by
      rw [Scheme.Modules.germₗ_apply, Scheme.Modules.germₗ_apply]
      exact (stalkMapLinear_germ x S.f U hxU m₁').trans (by rw [← hm₁]; rfl)
    have hms' :
        (algebraMap Γ(Y, U) (Y.presheaf.stalk x) s.1) • y = S.X₂.germₗ η m₂ := hms
    rw [hfm, map_smul]
    change (↑u⁻¹ : Y.presheaf.stalk x) •
        ((algebraMap Γ(Y, U) (Y.presheaf.stalk x) c.1) • S.X₂.germₗ η m₂) = y
    have hu : algebraMap Γ(Y, U) (Y.presheaf.stalk x) c.1 *
        algebraMap Γ(Y, U) (Y.presheaf.stalk x) s.1 = (u : Y.presheaf.stalk x) := by
      rw [← map_mul]; rfl
    rw [← hms', smul_smul, smul_smul, mul_assoc, hu, Units.inv_mul, one_smul]
  · rintro ⟨z, rfl⟩
    change (g.comp f) z = 0
    have hzero : stalkMapLinear x (0 : S.X₁ ⟶ S.X₃) = 0 := by
      ext w
      obtain ⟨U', hxU', s', rfl⟩ := S.X₁.presheaf.exists_germ_eq w
      rw [stalkMapLinear_germ]
      simp
    rw [stalkMapLinear_comp, S.zero, hzero]
    rfl

private lemma stalkMapLinear_surjective_of_not_mem_cokernel_local {Y : Scheme.{u}} (x : Y)
    {A B : Y.Modules} [B.IsQuasicoherent] (φ : A ⟶ B)
    [(cokernel φ).IsQuasicoherent] (hnot : x ∉ supportSet (cokernel φ)) :
    Function.Surjective (stalkMapLinear x (Abelian.image.ι φ)) := by
  let I := Abelian.image φ
  let S : ShortComplex Y.Modules :=
    ShortComplex.mk (Abelian.image.ι φ) (cokernel.π φ) (by
      rw [← cancel_epi (Abelian.factorThruImage φ), ← Category.assoc, Abelian.image.fac,
        cokernel.condition, Limits.comp_zero])
  have hS : S.ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ inferInstance inferInstance
    refine ShortComplex.exact_of_g_is_cokernel _ (CokernelCofork.IsColimit.ofπ _ _
      (fun {T} k hk ↦ cokernel.desc φ k (by rw [← Abelian.image.fac φ, Category.assoc, hk,
        Limits.comp_zero]))
      (fun k hk ↦ cokernel.π_desc _ _ _)
      (fun k hk m hm ↦ by rw [← cancel_epi (cokernel.π φ), hm, cokernel.π_desc]))
  have _ : I.IsQuasicoherent := inferInstance
  have hex := stalk_shortExact_linear_local hS x
  rw [mem_supportSet_iff, ← not_subsingleton_iff_nontrivial, not_not] at hnot
  intro b
  have hb : b ∈ LinearMap.ker (stalkMapLinear x S.g) := hnot.elim _ 0
  exact (LinearMap.exact_iff.mp hex).le hb

/-- Given a projective flat model `𝒳 / Spec K°`, a uniformizer/nonzero nonunit `π ∈ K°`,
`M := ℋ.npow D_ξ`, and a global section `F : Γ(M.obj, ⊤)` nonvanishing at `ξ`, there exists
a morphism `η_ξ : 𝟙_ 𝒳.Modules ⟶ M.obj ⊗ 𝒬_ξ` (where `𝒬_ξ := Abelian.image (multSectionMor
M F 𝒬)` and `𝒬 := cokernel (π ·)`) whose stalk map at `ξ` has kernel contained in `(π)`. -/
theorem exists_quotient_isolation_stalk_hom (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    {π : NormedField.valuationSubring K} (hπ0 : (π : K) ≠ 0) (hπ1 : ‖(π : K)‖ < 1)
    {M : InvertibleSheaf 𝒳} {F : Γ(M.obj, ⊤)}
    {ξ : 𝒳} (hξ_mem : ξ ∈ topSpecialFiberPoints K X 𝒳 h𝒳)
    (hξ_nv : ξ ∈ M.obj.nonvanishingLocus F) :
    let R := NormedField.valuationSubring K
    let fπ := (InvertibleSheaf.trivial 𝒳).obj.globalSectionsSmul
      (Scheme.Modules.baseRingToGlobalSections R 𝒳 π)
    let 𝒬 := cokernel fπ
    let 𝒬_ξ := Abelian.image (multSectionMor M F 𝒬)
    ∃ (η_ξ : 𝟙_ 𝒳.Modules ⟶ M.obj ⊗ 𝒬_ξ),
      ∀ a : (𝟙_ 𝒳.Modules).presheaf.stalk ξ,
        stalkMapLinear ξ η_ξ a = 0 →
          ∃ b : (𝟙_ 𝒳.Modules).presheaf.stalk ξ,
            a = algebraMap R (𝒳.presheaf.stalk ξ) π • b := by
  intro R fπ 𝒬 𝒬_ξ
  have _ : Flat (𝒳 ↘ Spec (.of R)) := h𝒳.flat_model
  have _ : IsIntegral 𝒳 := isIntegral_of_isProperFlatModelOver K h𝒳
  have _ : 𝒳.IsOkaCoherent := isOkaCoherent_of_isProjective_flat (R := R)
  have _ : (InvertibleSheaf.trivial 𝒳).obj.IsFinitePresentation :=
    TauCeti.SheafOfModules.IsInvertible.isFinitePresentation
      (M := (InvertibleSheaf.trivial 𝒳).obj)
  have _ : M.obj.IsFinitePresentation :=
    TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := M.obj)
  have _ : (InvertibleSheaf.dual M).obj.IsFinitePresentation :=
    TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := (InvertibleSheaf.dual M).obj)
  have _ : 𝒬.IsCoherent := inferInstance
  have _ : ((InvertibleSheaf.dual M).obj ⊗ 𝒬).IsCoherent := inferInstance
  have _ : (cokernel (multSectionMor M F 𝒬)).IsCoherent := inferInstance
  have _ : (kernel (multSectionMor M F 𝒬)).IsCoherent := inferInstance
  have hπ_ne : π ≠ 0 := fun h ↦ hπ0 (congrArg Subtype.val h)
  have _ : Mono fπ := mono_globalSectionsSmul_of_invertible (InvertibleSheaf.trivial 𝒳) hπ_ne
  have hmk_dual : LineBundleClass.mk (M.tensorProduct (InvertibleSheaf.dual M)) = 1 := by
    rw [LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk, mul_inv_cancel]
  let e_dual_tp : (M.tensorProduct (InvertibleSheaf.dual M)).obj ≅ 𝟙_ 𝒳.Modules :=
    Classical.choice (LineBundleClass.mk_eq_one_iff.mp hmk_dual)
  let e_dual : M.obj ⊗ (InvertibleSheaf.dual M).obj ≅ 𝟙_ 𝒳.Modules :=
    (InvertibleSheaf.tensorProductObjIso M (InvertibleSheaf.dual M)).symm ≪≫ e_dual_tp
  let p_triv : 𝟙_ 𝒳.Modules ⟶ 𝒬 :=
    (InvertibleSheaf.trivialObjIsoUnit 𝒳).inv ≫ cokernel.π fπ
  let q_ξ : (InvertibleSheaf.dual M).obj ⊗ 𝒬 ⟶ 𝒬_ξ :=
    Abelian.factorThruImage (multSectionMor M F 𝒬)
  let η_ξ : 𝟙_ 𝒳.Modules ⟶ M.obj ⊗ 𝒬_ξ :=
    e_dual.inv ≫
      (𝟙 M.obj ⊗ₘ (ρ_ (InvertibleSheaf.dual M).obj).inv) ≫
      (𝟙 M.obj ⊗ₘ (𝟙 (InvertibleSheaf.dual M).obj ⊗ₘ p_triv)) ≫
      (𝟙 M.obj ⊗ₘ q_ξ)
  refine ⟨η_ξ, fun a ha ↦ ?_⟩
  let i_ξ : M.obj ⊗ 𝒬_ξ ⟶ M.obj ⊗ 𝒬 := 𝟙 M.obj ⊗ₘ Abelian.image.ι (multSectionMor M F 𝒬)
  have hsurj_e : Function.Surjective (stalkMapLinear ξ e_dual.inv) := by
    intro w
    refine ⟨stalkMapLinear ξ e_dual.hom w, ?_⟩
    change (stalkMapLinear ξ e_dual.inv ∘ₗ stalkMapLinear ξ e_dual.hom) w = w
    rw [stalkMapLinear_comp, e_dual.hom_inv_id, stalkMapLinear_id]
    rfl
  have hsurj_ρ : Function.Surjective
      (stalkMapLinear ξ (ρ_ (InvertibleSheaf.dual M).obj).inv) := by
    intro w
    refine ⟨stalkMapLinear ξ (ρ_ (InvertibleSheaf.dual M).obj).hom w, ?_⟩
    change (stalkMapLinear ξ (ρ_ (InvertibleSheaf.dual M).obj).inv ∘ₗ
      stalkMapLinear ξ (ρ_ (InvertibleSheaf.dual M).obj).hom) w = w
    rw [stalkMapLinear_comp, Iso.hom_inv_id, stalkMapLinear_id]
    rfl
  have hsurj_p : Function.Surjective (stalkMapLinear ξ p_triv) := by
    have _ : Epi p_triv := epi_comp _ _
    exact stalkMapLinear_surjective_of_epi_of_isAffine p_triv ξ
  have hsurj_q : Function.Surjective (stalkMapLinear ξ q_ξ) :=
    stalkMapLinear_surjective_of_epi_of_isAffine q_ξ ξ
  have hnot_cok : ξ ∉ supportSet (cokernel (multSectionMor M F 𝒬)) := fun hm ↦
    ((supportSet_kernel_cokernel_multSectionMor_subset M F 𝒬).2 hm).2 hξ_nv
  have hsurj_iota : Function.Surjective
      (stalkMapLinear ξ (Abelian.image.ι (multSectionMor M F 𝒬))) :=
    stalkMapLinear_surjective_of_not_mem_cokernel_local ξ (multSectionMor M F 𝒬) hnot_cok
  have hsurj_id : ∀ N : 𝒳.Modules, Function.Surjective (stalkMapLinear ξ (𝟙 N)) := by
    intro N w
    refine ⟨w, ?_⟩
    rw [stalkMapLinear_id]
    rfl
  have hsurj_ηi : Function.Surjective (stalkMapLinear ξ (η_ξ ≫ i_ξ)) := by
    have h1 : Function.Surjective (stalkMapLinear ξ
        (𝟙 M.obj ⊗ₘ Abelian.image.ι (multSectionMor M F 𝒬))) :=
      stalkMapLinear_tensor_surjective _ _ ξ (hsurj_id M.obj) hsurj_iota
    have h2 : Function.Surjective (stalkMapLinear ξ (𝟙 M.obj ⊗ₘ q_ξ)) :=
      stalkMapLinear_tensor_surjective _ _ ξ (hsurj_id M.obj) hsurj_q
    have h3 : Function.Surjective
        (stalkMapLinear ξ (𝟙 M.obj ⊗ₘ (𝟙 (InvertibleSheaf.dual M).obj ⊗ₘ p_triv))) :=
      stalkMapLinear_tensor_surjective _ _ ξ (hsurj_id M.obj)
        (stalkMapLinear_tensor_surjective _ _ ξ (hsurj_id _) hsurj_p)
    have h4 : Function.Surjective
        (stalkMapLinear ξ (𝟙 M.obj ⊗ₘ (ρ_ (InvertibleSheaf.dual M).obj).inv)) :=
      stalkMapLinear_tensor_surjective _ _ ξ (hsurj_id M.obj) hsurj_ρ
    dsimp only [η_ξ, i_ξ]
    rw [← stalkMapLinear_comp, ← stalkMapLinear_comp, ← stalkMapLinear_comp,
      ← stalkMapLinear_comp]
    exact h1.comp (h2.comp (h3.comp (h4.comp hsurj_e)))
  obtain ⟨eM_unit⟩ := stalk_invertible_linearEquiv M ξ
  let eMQ : (M.obj ⊗ 𝒬).presheaf.stalk ξ ≃ₗ[𝒳.presheaf.stalk ξ] 𝒬.presheaf.stalk ξ :=
    (tensorStalkEquivLocal M.obj 𝒬 ξ).trans
      ((TensorProduct.congr eM_unit (LinearEquiv.refl _ _)).trans
        ((tensorStalkEquivLocal (𝟙_ 𝒳.Modules) 𝒬 ξ).symm.trans
          (ValLocalizationEval.stalkLinearEquivOfIso ξ (λ_ 𝒬))))
  let eTriv : (InvertibleSheaf.trivial 𝒳).obj.presheaf.stalk ξ ≃ₗ[𝒳.presheaf.stalk ξ]
      (𝟙_ 𝒳.Modules).presheaf.stalk ξ :=
    ValLocalizationEval.stalkLinearEquivOfIso ξ (InvertibleSheaf.trivialObjIsoUnit 𝒳)
  let φ : (𝟙_ 𝒳.Modules).presheaf.stalk ξ →ₗ[𝒳.presheaf.stalk ξ] 𝒬.presheaf.stalk ξ :=
    eMQ.toLinearMap.comp (stalkMapLinear ξ (η_ξ ≫ i_ξ))
  let p_ξ : (𝟙_ 𝒳.Modules).presheaf.stalk ξ →ₗ[𝒳.presheaf.stalk ξ] 𝒬.presheaf.stalk ξ :=
    (stalkMapLinear ξ (cokernel.π fπ)).comp eTriv.symm.toLinearMap
  have hφ_surj : Function.Surjective φ := eMQ.surjective.comp hsurj_ηi
  have hp_surj : Function.Surjective p_ξ :=
    (stalkMapLinear_surjective_of_epi_of_isAffine (cokernel.π fπ) ξ).comp eTriv.symm.surjective
  let Sπ : ShortComplex 𝒳.Modules := ShortComplex.mk fπ (cokernel.π fπ) (cokernel.condition fπ)
  have hSπ : Sπ.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel fπ))
      inferInstance inferInstance
  have hex_π := stalk_shortExact_linear_local hSπ ξ
  have hker_p : ∀ z : (𝟙_ 𝒳.Modules).presheaf.stalk ξ,
      p_ξ z = 0 → ∃ y : (𝟙_ 𝒳.Modules).presheaf.stalk ξ,
        z = algebraMap R (𝒳.presheaf.stalk ξ) π • y := by
    intro z hz
    have hz' : eTriv.symm z ∈ LinearMap.ker (stalkMapLinear ξ Sπ.g) := hz
    obtain ⟨w, hw⟩ := (LinearMap.exact_iff.mp hex_π).le hz'
    refine ⟨eTriv w, ?_⟩
    have hfπ_smul : stalkMapLinear ξ fπ w = algebraMap R (𝒳.presheaf.stalk ξ) π • w := by
      obtain ⟨U, hξU, s, rfl⟩ := (InvertibleSheaf.trivial 𝒳).obj.presheaf.exists_germ_eq w
      rw [stalkMapLinear_germ]
      dsimp only [fπ]
      rw [Scheme.Modules.globalSectionsSmul_app]
      change (InvertibleSheaf.trivial 𝒳).obj.presheaf.germ U ξ hξU
        (𝒳.presheaf.map U.leTop.op (Scheme.Modules.baseRingToGlobalSections R 𝒳 π) • s) = _
      rw [(InvertibleSheaf.trivial 𝒳).obj.germ_smul ξ U hξU]
      congr 1
      rw [𝒳.presheaf.germ_res_apply, Scheme.algebraMap_stalk_eq_baseRingToStalk,
        Scheme.baseRingToStalk_apply, Scheme.Modules.baseRingToGlobalSections_apply]
    have hew : eTriv (stalkMapLinear ξ fπ w) = z := by
      change stalkMapLinear ξ Sπ.f w = eTriv.symm z at hw
      simpa using congrArg eTriv hw
    rw [← hew, hfπ_smul, eTriv.map_smul]
  have hφ_a : φ a = 0 := by
    change eMQ (stalkMapLinear ξ (η_ξ ≫ i_ξ) a) = 0
    rw [← stalkMapLinear_comp, LinearMap.comp_apply, ha, map_zero, map_zero]
  obtain ⟨e_unit⟩ := stalk_invertible_coord_equiv ⟨𝟙_ 𝒳.Modules, inferInstance⟩ ξ
  let one_u : (𝟙_ 𝒳.Modules).presheaf.stalk ξ := e_unit.symm 1
  have hone_smul : ∀ r : 𝒳.presheaf.stalk ξ, r • one_u = e_unit.symm r := fun r ↦ by
    rw [← e_unit.symm.map_smul, smul_eq_mul, mul_one]
  obtain ⟨u_ring, hu_ring⟩ := hp_surj (φ one_u)
  obtain ⟨w_ring, hw_ring⟩ : ∃ w : 𝒳.presheaf.stalk ξ, u_ring = w • one_u :=
    ⟨e_unit u_ring, by rw [hone_smul, e_unit.symm_apply_apply]⟩
  obtain ⟨v_pre, hv_pre⟩ := hφ_surj (p_ξ one_u)
  obtain ⟨v_ring, hv_ring⟩ : ∃ v : 𝒳.presheaf.stalk ξ, v_pre = v • one_u :=
    ⟨e_unit v_pre, by rw [hone_smul, e_unit.symm_apply_apply]⟩
  have hvw_ker : p_ξ ((v_ring * w_ring - 1) • one_u) = 0 := by
    rw [sub_smul, one_smul, map_sub, mul_smul, map_smul, ← hw_ring, hu_ring, ← map_smul,
      ← hv_ring, hv_pre, sub_self]
  obtain ⟨b_vw, hb_vw⟩ := hker_p _ hvw_ker
  have hπ_max : algebraMap R (𝒳.presheaf.stalk ξ) π ∈
      IsLocalRing.maximalIdeal (𝒳.presheaf.stalk ξ) := by
    rw [IsLocalRing.mem_maximalIdeal]
    intro hunit
    let p𝒳 : 𝒳 ⟶ Spec (.of R) := 𝒳 ↘ Spec (.of R)
    let π𝒳 : Γ(𝒳, ⊤) := p𝒳.app ⊤ ((Scheme.ΓSpecIso (.of R)).inv π)
    have hπ_eq : algebraMap R (𝒳.presheaf.stalk ξ) π = 𝒳.presheaf.germ ⊤ ξ trivial π𝒳 := by
      rw [Scheme.algebraMap_stalk_eq_baseRingToStalk, Scheme.baseRingToStalk_apply,
        Scheme.Modules.baseRingToGlobalSections_apply]
      rfl
    have hξ_bo : ξ ∈ 𝒳.basicOpen π𝒳 :=
      (Scheme.mem_basicOpen 𝒳 π𝒳 ξ trivial).mpr (hπ_eq ▸ hunit)
    have hpre : p𝒳 ⁻¹ᵁ ((Spec (.of R)).basicOpen ((Scheme.ΓSpecIso (.of R)).inv π)) =
        𝒳.basicOpen π𝒳 :=
      Scheme.Hom.preimage_basicOpen p𝒳 ((Scheme.ΓSpecIso (.of R)).inv π)
    have hbo' : (Spec (.of R)).basicOpen ((Scheme.ΓSpecIso (.of R)).inv π) =
        PrimeSpectrum.basicOpen (R := CommRingCat.of R) π :=
      basicOpen_eq_of_affine (R := CommRingCat.of R) π
    have hp_bo : p𝒳 ξ ∈ PrimeSpectrum.basicOpen (R := CommRingCat.of R) π := by
      rw [← hbo']
      change ξ ∈ p𝒳 ⁻¹ᵁ ((Spec (.of R)).basicOpen ((Scheme.ΓSpecIso (.of R)).inv π))
      rw [hpre]
      exact hξ_bo
    have hnot_mem : π ∉ IsLocalRing.maximalIdeal R := by
      have hξ_pt := closedPoint_of_mem_topSpecialFiberPoints h𝒳 hξ_mem
      change π ∉ (p𝒳 ξ).asIdeal at hp_bo
      rwa [hξ_pt] at hp_bo
    have hunitR : IsUnit π := IsLocalRing.notMem_maximalIdeal.mp hnot_mem
    obtain ⟨u, hu⟩ := hunitR
    have hinv : ((u⁻¹ : Rˣ) : K) * (π : K) = 1 := by
      have h1 : ((u⁻¹ : Rˣ) : R) * π = 1 := by rw [← hu]; exact Units.inv_mul u
      exact_mod_cast congrArg Subtype.val h1
    have hle : ‖((u⁻¹ : Rˣ) : K)‖ ≤ 1 :=
      NormedField.mem_valuationSubring_iff.mp ((u⁻¹ : Rˣ) : R).2
    have h1 : (1 : ℝ) < 1 := calc
      (1 : ℝ) = ‖(1 : K)‖ := norm_one.symm
      _ = ‖((u⁻¹ : Rˣ) : K) * (π : K)‖ := by rw [hinv]
      _ = ‖((u⁻¹ : Rˣ) : K)‖ * ‖(π : K)‖ := norm_mul _ _
      _ ≤ 1 * ‖(π : K)‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
      _ < 1 * 1 := mul_lt_mul_of_pos_left hπ1 one_pos
      _ = 1 := mul_one 1
    exact lt_irrefl 1 h1
  have hvw_m : v_ring * w_ring - 1 ∈ IsLocalRing.maximalIdeal (𝒳.presheaf.stalk ξ) := by
    have h_eq : v_ring * w_ring - 1 = algebraMap R (𝒳.presheaf.stalk ξ) π * e_unit b_vw := by
      have := congrArg e_unit hb_vw
      rwa [hone_smul, e_unit.apply_symm_apply, map_smul, smul_eq_mul] at this
    rw [h_eq]
    exact Ideal.mul_mem_right _ _ hπ_max
  have hw_unit : IsUnit w_ring := by
    have hvw_not_m : v_ring * w_ring ∉ IsLocalRing.maximalIdeal (𝒳.presheaf.stalk ξ) := by
      intro hmem
      have h1 : (1 : 𝒳.presheaf.stalk ξ) ∈ IsLocalRing.maximalIdeal (𝒳.presheaf.stalk ξ) := by
        simpa using sub_mem hmem hvw_m
      exact (IsLocalRing.maximalIdeal (𝒳.presheaf.stalk ξ)).ne_top_iff_one.mp
        Ideal.IsPrime.ne_top' h1
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hwm
    exact hvw_not_m (Ideal.mul_mem_left _ v_ring hwm)
  obtain ⟨a_ring, ha_ring⟩ : ∃ r : 𝒳.presheaf.stalk ξ, a = r • one_u :=
    ⟨e_unit a, by rw [hone_smul, e_unit.symm_apply_apply]⟩
  have hker_aw : p_ξ ((a_ring * w_ring) • one_u) = 0 := by
    rw [mul_smul, map_smul, ← hw_ring, hu_ring, ← map_smul, ← ha_ring, hφ_a]
  obtain ⟨b_aw, hb_aw⟩ := hker_p _ hker_aw
  have h_eq_aw : a_ring * w_ring = algebraMap R (𝒳.presheaf.stalk ξ) π * e_unit b_aw := by
    have := congrArg e_unit hb_aw
    rwa [hone_smul, e_unit.apply_symm_apply, map_smul, smul_eq_mul] at this
  obtain ⟨u_w, rfl⟩ := hw_unit
  refine ⟨((u_w⁻¹ : (𝒳.presheaf.stalk ξ)ˣ) * e_unit b_aw) • one_u, ?_⟩
  rw [smul_smul, ha_ring]
  congr 1
  calc a_ring = (a_ring * (u_w : 𝒳.presheaf.stalk ξ)) * (u_w⁻¹ : (𝒳.presheaf.stalk ξ)ˣ) := by
        rw [mul_assoc, Units.mul_inv, mul_one]
    _ = algebraMap R (𝒳.presheaf.stalk ξ) π * ((u_w⁻¹ : (𝒳.presheaf.stalk ξ)ˣ) * e_unit b_aw) := by
        rw [h_eq_aw]; ring

end QuotientIsolationStalk

end AlgebraicGeometry.ValComponentLift
