module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.ValLocalization

import PaperLib.AlgebraicGeometry.Modules.Coherent.WeakSerre
import PaperLib.AlgebraicGeometry.Picard.Ample
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Stalk
import TauCeti.AlgebraicGeometry.Cohomology.Cech.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct

/-!
# Splitting `valSnapperSheaf` over Top Special-Fiber Points

Defines the finite set `topSpecialFiberPoints` of top-dimensional special-fiber points of a proper
flat `Spec K°`-model `(𝒳, j)` of an integral proper `K`-variety `X`, constructs isolating global
sections of powers of a very ample invertible sheaf at these points, and splits `valSnapperSheaf`
of `𝒬 = 𝒪_𝒳 / π 𝒪_𝒳` into a sum over `topSpecialFiberPoints`.

## Main definitions and results

* `topSpecialFiberPoints`: the finite set of top-dimensional special-fiber points of `𝒳`.
* `topologicalKrullDim_lt_of_miss_topSpecialFiberPoints`: closed subsets of the special fiber
  missing `topSpecialFiberPoints` have topological Krull dimension strictly less than `dim_K X`.
* `exists_isolating_section_of_kill_pow_of_isVeryAmple`,
  `exists_isolating_section_of_isVeryAmple`: isolating global sections of powers of a very ample
  invertible sheaf separating a top special-fiber point from the others.
* `valSnapperSheaf_biprod`, `valSnapperSheaf_biproduct`: additivity of `valSnapperSheaf` over
  finite biproducts.
* `valSnapperSheaf_biproduct_split_core`,
  `valSnapperSheaf_quotient_eq_sum_topSpecialFiberPoints`: decomposition of `valSnapperSheaf`
  into a sum over `topSpecialFiberPoints` of localized image components.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace Filter
open TauCeti TauCeti.AlgebraicGeometry PaperLib.AlgebraicGeometry
open AlgebraicGeometry.ValEuler AlgebraicGeometry.ValSnapper AlgebraicGeometry.ValPositivity
open AlgebraicGeometry.ValVanishing AlgebraicGeometry.ValSerre AlgebraicGeometry.ValLocalization
open scoped BigOperators TensorProduct ZeroObject

namespace AlgebraicGeometry.ValLocalizationEval

section TopSpecialFiber

/-- The finite set of top-dimensional special-fiber points of a proper flat `Spec K°`-model
`(𝒳, j)` of an integral proper `K`-variety `X`. -/
noncomputable def topSpecialFiberPoints (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] (X 𝒳 : Scheme.{u}) [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral X]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) : Finset 𝒳 :=
  have _ : IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) := h𝒳.isProper_model
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let _ := Classical.propDecidable
  (finite_maximal_specialFiber K 𝒳).toFinset.filter fun ξ ↦
    ∃ hξ : (𝒳 ↘ Spec (.of R)) ξ = IsLocalRing.closedPoint R,
      let _ := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra
      Algebra.trdeg κ (𝒳.residueField ξ) = (X.varietyDim K : Cardinal)

@[simp] lemma mem_topSpecialFiberPoints_iff {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral X]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) {ξ : 𝒳} :
    ξ ∈ topSpecialFiberPoints K X 𝒳 h𝒳 ↔
      ∃ hξ : (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ξ =
        IsLocalRing.closedPoint (NormedField.valuationSubring K),
        Maximal (fun w : 𝒳 ↦ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) w =
          IsLocalRing.closedPoint (NormedField.valuationSubring K)) ξ ∧
        (let _ := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra;
          Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
            (𝒳.residueField ξ) = (X.varietyDim K : Cardinal)) := by
  classical
  have _ : IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) := h𝒳.isProper_model
  simp only [topSpecialFiberPoints, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hξ, hmax⟩, hξ', htr⟩
    exact ⟨hξ, hmax, by convert htr⟩
  · rintro ⟨hξ, hmax, htr⟩
    exact ⟨⟨hξ, hmax⟩, hξ, htr⟩

lemma maximal_of_mem_topSpecialFiberPoints {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) {ξ : 𝒳}
    (hmem : ξ ∈ topSpecialFiberPoints K X 𝒳 h𝒳) :
    Maximal (fun w : 𝒳 ↦ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) w =
      IsLocalRing.closedPoint (NormedField.valuationSubring K)) ξ :=
  ((mem_topSpecialFiberPoints_iff h𝒳).mp hmem).2.1

lemma closedPoint_of_mem_topSpecialFiberPoints {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) {ξ : 𝒳}
    (hmem : ξ ∈ topSpecialFiberPoints K X 𝒳 h𝒳) :
    (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ξ =
      IsLocalRing.closedPoint (NormedField.valuationSubring K) :=
  ((mem_topSpecialFiberPoints_iff h𝒳).mp hmem).1

lemma trdeg_of_mem_topSpecialFiberPoints {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) {ξ : 𝒳}
    (hmem : ξ ∈ topSpecialFiberPoints K X 𝒳 h𝒳) :
    let hξ := closedPoint_of_mem_topSpecialFiberPoints h𝒳 hmem
    let _ := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra
    Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
      (𝒳.residueField ξ) = (X.varietyDim K : Cardinal) :=
  ((mem_topSpecialFiberPoints_iff h𝒳).mp hmem).2.2

/-- A closed subset of the special fiber of `𝒳` disjoint from `topSpecialFiberPoints` has
topological Krull dimension strictly less than `dim_K X`. -/
lemma topologicalKrullDim_lt_of_miss_topSpecialFiberPoints {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (Z : Closeds (specialFiber (NormedField.valuationSubring K) 𝒳))
    (hmiss : ∀ z ∈ (Z : Set (specialFiber (NormedField.valuationSubring K) 𝒳)),
      specialFiberFst (NormedField.valuationSubring K) 𝒳 z ∉
        topSpecialFiberPoints K X 𝒳 h𝒳) :
    topologicalKrullDim (Z : Set (specialFiber (NormedField.valuationSubring K) 𝒳)) <
      (X.varietyDim K : WithBot ℕ∞) := by
  classical
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let 𝒳s := specialFiber R 𝒳
  let fst : 𝒳s ⟶ 𝒳 := specialFiberFst R 𝒳
  let snd : 𝒳s ⟶ Spec (.of κ) := specialFiberSnd R 𝒳
  let iκ : Spec (.of κ) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  have _ : IsIntegral 𝒳 := isIntegral_of_isProperFlatModelOver K h𝒳
  have _ : IsProper (𝒳 ↘ Spec (.of R)) := h𝒳.isProper_model
  have hpb_s : IsPullback fst snd (𝒳 ↘ Spec (.of R)) iκ := IsPullback.of_hasPullback _ _
  have _ : IsProper snd := MorphismProperty.of_isPullback hpb_s h𝒳.isProper_model
  have _ : LocallyOfFiniteType (𝒳 ↘ Spec (.of R)) := inferInstance
  have _ : LocallyOfFiniteType snd := inferInstance
  have _ : IsClosedImmersion iκ :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have _ : IsClosedImmersion fst :=
    MorphismProperty.of_isPullback hpb_s.flip ‹IsClosedImmersion iκ›
  have _ : IsNoetherian 𝒳s := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType snd
  have _ : NoetherianSpace 𝒳s := inferInstance
  have _ : QuasiSober 𝒳s := inferInstance
  rcases Set.eq_empty_or_nonempty (Z : Set 𝒳s) with hemp | hne
  · have hEmpZ : IsEmpty (Z : Set 𝒳s) := Set.isEmpty_coe_sort.mpr hemp
    have _ : IsEmpty (IrreducibleCloseds (Z : Set 𝒳s)) :=
      ⟨fun C ↦ hEmpZ.elim C.isIrreducible.nonempty.some⟩
    change Order.krullDim (IrreducibleCloseds (Z : Set 𝒳s)) < _
    rw [Order.krullDim_eq_bot]
    exact WithBot.bot_lt_coe _
  · change Order.krullDim (IrreducibleCloseds (Z : Set 𝒳s)) < (X.varietyDim K : WithBot ℕ∞)
    have hlt_series : ∀ c : LTSeries (IrreducibleCloseds (Z : Set 𝒳s)),
        (c.length : WithBot ℕ∞) < (X.varietyDim K : WithBot ℕ∞) := by
      intro c
      let C_sub : IrreducibleCloseds (Z : Set 𝒳s) := c (Fin.last c.length)
      let C_set : Set 𝒳s := Subtype.val '' (C_sub : Set (Z : Set 𝒳s))
      have hC_irred : IsIrreducible C_set :=
        C_sub.isIrreducible.image _ continuous_subtype_val.continuousOn
      have hC_closed : IsClosed C_set :=
        Z.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ C_sub.isClosed
      obtain ⟨z, hz⟩ := QuasiSober.sober hC_irred hC_closed
      have hcl_z : closure ({z} : Set 𝒳s) = C_set := isGenericPoint_def.mp hz
      have hz_memC : z ∈ C_set := hcl_z ▸ subset_closure (Set.mem_singleton z)
      have hz_memZ : z ∈ (Z : Set 𝒳s) := by
        obtain ⟨⟨z', hz'⟩, _, rfl⟩ := hz_memC
        exact hz'
      have hξ : (𝒳 ↘ Spec (.of R)) (fst z) = IsLocalRing.closedPoint R := by
        have hcomm := congrArg (fun f : 𝒳s ⟶ Spec (.of R) ↦ f z) hpb_s.w
        change (𝒳 ↘ Spec (.of R)) (fst z) = iκ (snd z) at hcomm
        rw [hcomm]
        exact residue_map_pt_eq_closedPoint snd z
      have htr_lt : let _ := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra
          Algebra.trdeg κ (𝒳.residueField (fst z)) < (X.varietyDim K : Cardinal) := by
        refine lt_of_le_of_ne (trdeg_residueField_le_varietyDim_of_model K h𝒳 hξ) fun heq ↦ ?_
        apply hmiss z hz_memZ
        exact (mem_topSpecialFiberPoints_iff h𝒳).mpr ⟨hξ,
          GraphCompactification.maximal_specialFiber_of_trdeg_ge K 𝒳 (X.varietyDim K)
            (fun w hw ↦ trdeg_residueField_le_varietyDim_of_model K h𝒳 hw) hξ heq.ge,
          heq⟩
      obtain ⟨V, _, _, ι, _, _, hfacV, hgenV, htrV⟩ :=
        exists_integral_specialFiber_component K 𝒳 hξ
      have hV_lt : V.varietyDim κ < X.varietyDim K := by
        let _ := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra
        exact Nat.cast_lt.mp (htrV.trans_lt htr_lt)
      let ι' : V ⟶ 𝒳s := hpb_s.lift ι (V ↘ Spec (.of κ)) hfacV
      have hι'_fst : ι' ≫ fst = ι := hpb_s.lift_fst _ _ _
      have _ : IsClosedImmersion ι' := by
        have _ : IsClosedImmersion (ι' ≫ fst) := by rw [hι'_fst]; infer_instance
        exact IsClosedImmersion.of_comp ι' fst
      have hι'_gen : ι' (genericPoint V) = z := by
        apply fst.isClosedEmbedding.injective
        change (ι' ≫ fst) (genericPoint V) = fst z
        rw [hι'_fst, hgenV]
      have hι'_range : Set.range ι' = C_set := by
        rw [← hcl_z]
        have hcl_gen : closure ({genericPoint V} : Set V) = Set.univ := genericPoint_spec V
        rw [← Set.image_univ, ← hcl_gen,
          ← ι'.isClosedEmbedding.isClosedMap.closure_image_eq_of_continuous ι'.continuous]
        simp [hι'_gen]
      let c' : LTSeries (IrreducibleCloseds V) :=
        { length := c.length
          toFun := fun i ↦
            have hne_i : ((c i : Set (Z : Set 𝒳s))).Nonempty := (c i).isIrreducible.nonempty
            let S_i : Set 𝒳s := Subtype.val '' (c i : Set (Z : Set 𝒳s))
            have hS_i_sub : S_i ⊆ Set.range ι' := by
              rw [hι'_range]
              exact Set.image_mono (c.monotone (Fin.le_last i))
            have hne_Si : S_i.Nonempty := hne_i.image _
            let v := (hS_i_sub hne_Si.some_mem).choose
            have hv_mem : ι' v ∈ S_i := by
              have hv_eq : ι' v = hne_Si.some := (hS_i_sub hne_Si.some_mem).choose_spec
              rw [hv_eq]
              exact hne_Si.some_mem
            ⟨ι' ⁻¹' S_i,
              ⟨⟨v, hv_mem⟩, fun u v' hu hv huv₁ huv₂ ↦ by
                obtain ⟨U₁, hU₁, rfl⟩ := ι'.isClosedEmbedding.isInducing.isOpen_iff.mp hu
                obtain ⟨U₂, hU₂, rfl⟩ := ι'.isClosedEmbedding.isInducing.isOpen_iff.mp hv
                obtain ⟨w₁, hw₁, hw₁U⟩ := huv₁
                obtain ⟨w₂, hw₂, hw₂U⟩ := huv₂
                have hSi_irred : IsIrreducible S_i :=
                  (c i).isIrreducible.image _ continuous_subtype_val.continuousOn
                obtain ⟨y, hyc, hy₁, hy₂⟩ :=
                  hSi_irred.isPreirreducible U₁ U₂ hU₁ hU₂
                    ⟨ι' w₁, hw₁, hw₁U⟩ ⟨ι' w₂, hw₂, hw₂U⟩
                obtain ⟨w, rfl⟩ := hS_i_sub hyc
                exact ⟨w, hyc, hy₁, hy₂⟩⟩,
              (Z.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _
                (c i).isClosed).preimage ι'.continuous⟩
          step := fun i ↦ by
            have hlt := c.strictMono (Fin.castSucc_lt_succ (n := c.length) (i := i))
            change ι' ⁻¹' (Subtype.val '' (c i.castSucc : Set (Z : Set 𝒳s))) ⊂
              ι' ⁻¹' (Subtype.val '' (c i.succ : Set (Z : Set 𝒳s)))
            refine ⟨Set.preimage_mono (Set.image_mono hlt.le), fun hrev ↦ hlt.not_ge ?_⟩
            intro x hx
            have hx_range : (x : 𝒳s) ∈ Set.range ι' := by
              rw [hι'_range]
              exact Set.mem_image_of_mem _ (c.monotone (Fin.le_last i.succ) hx)
            obtain ⟨v, hv⟩ := hx_range
            have hv_succ : v ∈ ι' ⁻¹' (Subtype.val '' (c i.succ : Set (Z : Set 𝒳s))) := by
              rw [Set.mem_preimage, hv]
              exact Set.mem_image_of_mem _ hx
            have hv_cast := hrev hv_succ
            rw [Set.mem_preimage, hv] at hv_cast
            obtain ⟨x', hx', hxx'⟩ := hv_cast
            have : x = x' := Subtype.ext hxx'.symm
            exact this ▸ hx' }
      have hc'_le : (c'.length : WithBot ℕ∞) ≤ topologicalKrullDim V :=
        Order.LTSeries.length_le_krullDim c'
      rw [Scheme.topologicalKrullDim_eq_varietyDim κ] at hc'_le
      exact lt_of_le_of_lt hc'_le (WithBot.coe_lt_coe.mpr (Nat.cast_lt.mpr hV_lt))
    have hbd : Order.krullDim (IrreducibleCloseds (Z : Set 𝒳s)) ≤
        ((X.varietyDim K - 1 : ℕ) : WithBot ℕ∞) := by
      rw [Order.krullDim, iSup_le_iff]
      intro c
      have hlt := hlt_series c
      have hlt_nat : c.length < X.varietyDim K := by
        have := WithBot.coe_lt_coe.mp hlt
        exact Nat.cast_lt.mp this
      have hle_nat : c.length ≤ X.varietyDim K - 1 := Nat.le_pred_of_lt hlt_nat
      exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr hle_nat)
    have hpos : 0 < X.varietyDim K := by
      obtain ⟨z, hz⟩ := hne
      have hlt := hlt_series (RelSeries.singleton _
        ⟨closure ({⟨z, hz⟩} : Set (Z : Set 𝒳s)),
          isIrreducible_singleton.closure, isClosed_closure⟩)
      have hlt_nat : 0 < X.varietyDim K := by
        simpa using WithBot.coe_lt_coe.mp hlt
      exact hlt_nat
    exact lt_of_le_of_lt hbd
      (WithBot.coe_lt_coe.mpr (Nat.cast_lt.mpr (Nat.sub_lt hpos zero_lt_one)))

end TopSpecialFiber

section ComponentSplitting

/-- The `𝒪_{Y,x}`-linear map on stalks induced by a morphism `f : M ⟶ N` in `Y.Modules`. -/
noncomputable def stalkMapLinear {Y : Scheme.{u}} (x : Y) {M N : Y.Modules}
    (f : M ⟶ N) : M.presheaf.stalk x →ₗ[Y.presheaf.stalk x] N.presheaf.stalk x where
  toFun := (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map ((Scheme.Modules.toPresheaf Y).map f)
  map_add' := map_add _
  map_smul' r m := by
    obtain ⟨U, hxU, r₀, rfl⟩ := Y.presheaf.exists_germ_eq r
    obtain ⟨V, hxV, m₀, rfl⟩ := M.presheaf.exists_germ_eq m
    let W : Y.Opens := U ⊓ V
    have hxW : x ∈ W := ⟨hxU, hxV⟩
    let iU : W ⟶ U := homOfLE inf_le_left
    let iV : W ⟶ V := homOfLE inf_le_right
    rw [← Y.presheaf.germ_res_apply iU x hxW r₀, ← M.presheaf.germ_res_apply iV x hxW m₀,
      ← M.germ_smul x W hxW]
    simp only [RingHom.id_apply]
    have hnat (s : Γ(M, W)) :
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map ((Scheme.Modules.toPresheaf Y).map f)
          (M.presheaf.germ W x hxW s) =
        N.presheaf.germ W x hxW (f.app W s) :=
      TopCat.Presheaf.stalkFunctor_map_germ_apply W x hxW
        ((Scheme.Modules.toPresheaf Y).map f) s
    change (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
      ((Scheme.Modules.toPresheaf Y).map f) _ = _
    rw [hnat, hnat, Scheme.Modules.Hom.app_smul f, N.germ_smul x W hxW]

@[simp] lemma stalkMapLinear_germ {Y : Scheme.{u}} (x : Y) {M N : Y.Modules} (f : M ⟶ N)
    (U : Y.Opens) (hxU : x ∈ U) (s : Γ(M, U)) :
    stalkMapLinear x f (M.presheaf.germ U x hxU s) = N.presheaf.germ U x hxU (f.app U s) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hxU ((Scheme.Modules.toPresheaf Y).map f) s

lemma stalkMapLinear_comp {Y : Scheme.{u}} (x : Y) {M N P : Y.Modules}
    (f : M ⟶ N) (g : N ⟶ P) :
    (stalkMapLinear x g).comp (stalkMapLinear x f) = stalkMapLinear x (f ≫ g) := by
  ext m
  obtain ⟨U, hxU, s, rfl⟩ := M.presheaf.exists_germ_eq m
  change stalkMapLinear x g (stalkMapLinear x f _) = _
  rw [stalkMapLinear_germ, stalkMapLinear_germ, stalkMapLinear_germ]
  rfl

@[simp] lemma stalkMapLinear_id {Y : Scheme.{u}} (x : Y) (M : Y.Modules) :
    stalkMapLinear x (𝟙 M) = LinearMap.id := by
  ext m
  obtain ⟨U, hxU, s, rfl⟩ := M.presheaf.exists_germ_eq m
  exact stalkMapLinear_germ x (𝟙 M) U hxU s

/-- The `𝒪_{Y,x}`-linear equivalence on stalks induced by an isomorphism `e : M ≅ N`. -/
noncomputable def stalkLinearEquivOfIso {Y : Scheme.{u}} (x : Y) {M N : Y.Modules}
    (e : M ≅ N) : M.presheaf.stalk x ≃ₗ[Y.presheaf.stalk x] N.presheaf.stalk x :=
  LinearEquiv.ofLinearMap (stalkMapLinear x e.hom) (stalkMapLinear x e.inv)
    (by rw [stalkMapLinear_comp, e.inv_hom_id, stalkMapLinear_id])
    (by rw [stalkMapLinear_comp, e.hom_inv_id, stalkMapLinear_id])

lemma stalkMapLinear_surjective_of_epi_of_isAffine {Y : Scheme.{u}}
    {M N : Y.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] (f : M ⟶ N) [Epi f] (x : Y) :
    Function.Surjective (stalkMapLinear x f) := by
  intro q
  obtain ⟨U, hxU, q₀, rfl⟩ := N.presheaf.exists_germ_eq q
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hxU U.isOpen
  have hsurj : Function.Surjective (f.app V) :=
    Scheme.Modules.Hom.app_surjective_of_epi_of_isAffineOpen f V hV
  obtain ⟨m₀, hm₀⟩ := hsurj (N.presheaf.map (homOfLE hVU).op q₀)
  refine ⟨M.presheaf.germ V x hxV m₀, ?_⟩
  rw [stalkMapLinear_germ, hm₀]
  exact ConcreteCategory.congr_hom (N.presheaf.germ_res (homOfLE hVU) x hxV) q₀

private lemma globalSectionsSmul_stalk_eq_zero_of_kill {R : Type u} [CommRing R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] {r : R} {𝒬 : 𝒳.Modules}
    (hkill : 𝒬.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections R 𝒳 r) = 0)
    (η : 𝒳) (q : 𝒬.presheaf.stalk η) :
    algebraMap R (𝒳.presheaf.stalk η) r • q = 0 := by
  obtain ⟨U, hηU, s, rfl⟩ := 𝒬.presheaf.exists_germ_eq q
  have h1 : (stalkMapLinear η (𝒬.globalSectionsSmul
      (Scheme.Modules.baseRingToGlobalSections R 𝒳 r))) (𝒬.presheaf.germ U η hηU s) = 0 := by
    rw [stalkMapLinear_germ, hkill]; simp
  have hsmul : stalkMapLinear η (𝒬.globalSectionsSmul
      (Scheme.Modules.baseRingToGlobalSections R 𝒳 r)) (𝒬.presheaf.germ U η hηU s) =
      algebraMap R (𝒳.presheaf.stalk η) r • 𝒬.presheaf.germ U η hηU s := by
    rw [stalkMapLinear_germ, Scheme.Modules.globalSectionsSmul_app]
    change 𝒬.presheaf.germ U η hηU
        (𝒳.presheaf.map U.leTop.op (Scheme.Modules.baseRingToGlobalSections R 𝒳 r) • s) = _
    rw [𝒬.germ_smul η U hηU]
    congr 1
    rw [𝒳.presheaf.germ_res_apply, Scheme.algebraMap_stalk_eq_baseRingToStalk,
      Scheme.baseRingToStalk_apply, Scheme.Modules.baseRingToGlobalSections_apply]
  exact hsmul.symm.trans h1

private noncomputable def tensorStalkLinearEquiv {Y : Scheme.{u}} (M N : Y.Modules) (x : Y) :
    (M ⊗ N).presheaf.stalk x ≃ₗ[Y.presheaf.stalk x]
      M.presheaf.stalk x ⊗[Y.presheaf.stalk x] N.presheaf.stalk x :=
  let iso : M ⊗ N ≅ SheafOfModules.tensorProduct Y.sheaf M N :=
    M.tensorUnderlyingIso N ≪≫ (SheafOfModules.tensorProductIso Y.sheaf M N).symm
  let e₁ := stalkLinearEquivOfIso x iso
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

private lemma stalkMapLinear_eq_stalkMapCommRing {Y : Scheme.{u}} (x : Y) {M N : Y.Modules}
    (f : M ⟶ N) :
    (stalkMapLinear x f : M.presheaf.stalk x → N.presheaf.stalk x) =
      PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x f.val := by
  funext m
  obtain ⟨U, hxU, s, rfl⟩ := M.presheaf.exists_germ_eq m
  rw [stalkMapLinear_germ]
  erw [PresheafOfModules.stalkMapCommRing_germ]
  rfl

private lemma tensorStalkLinearEquiv_naturality_aux {Y : Scheme.{u}}
    {M M' N N' : SheafOfModules (SheafOfModules.ringCatSheaf Y.sheaf)}
    (f : M ⟶ M') (g : N ⟶ N') (x : Y)
    (m : ↑(TopCat.Presheaf.stalk (M ⊗ N).val.presheaf x)) :
    (SheafOfModules.tensorStalkEquiv Y.sheaf M' N' x)
        (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x
          (M'.tensorUnderlyingIso N' ≪≫
            (SheafOfModules.tensorProductIso Y.sheaf M' N').symm).hom.val
          (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x (f ⊗ₘ g).val m)) =
      TensorProduct.map
        (show ↑(TopCat.Presheaf.stalk M.val.presheaf x) →ₗ[
            ↑(TopCat.Presheaf.stalk Y.sheaf.obj x)]
          ↑(TopCat.Presheaf.stalk M'.val.presheaf x) from
          PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x f.val)
        (show ↑(TopCat.Presheaf.stalk N.val.presheaf x) →ₗ[
            ↑(TopCat.Presheaf.stalk Y.sheaf.obj x)]
          ↑(TopCat.Presheaf.stalk N'.val.presheaf x) from
          PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x g.val)
        ((SheafOfModules.tensorStalkEquiv Y.sheaf M N x)
          (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x
            (M.tensorUnderlyingIso N ≪≫
              (SheafOfModules.tensorProductIso Y.sheaf M N).symm).hom.val
            m)) := by
  obtain ⟨U, hxU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (M ⊗ N).val.presheaf m
  let iso : M ⊗ N ≅ SheafOfModules.tensorProduct Y.sheaf M N :=
    M.tensorUnderlyingIso N ≪≫ (SheafOfModules.tensorProductIso Y.sheaf M N).symm
  let iso' : M' ⊗ N' ≅ SheafOfModules.tensorProduct Y.sheaf M' N' :=
    M'.tensorUnderlyingIso N' ≪≫ (SheafOfModules.tensorProductIso Y.sheaf M' N').symm
  let φ : SheafOfModules.tensorProduct Y.sheaf M N ⟶
      SheafOfModules.tensorProduct Y.sheaf M' N' :=
    (SheafOfModules.tensorProductIso Y.sheaf M N).hom ≫
      (PresheafOfModules.sheafification (𝟙 (SheafOfModules.ringCatSheaf Y.sheaf).obj)).map
        (f.val ⊗ₘ g.val) ≫
      (SheafOfModules.tensorProductIso Y.sheaf M' N').inv
  have hnat_u := SheafOfModules.tensorUnderlyingIso_naturality f g
  have hcomp : (f ⊗ₘ g) ≫ iso'.hom = iso.hom ≫ φ := by
    dsimp only [iso, iso', φ, Iso.trans_hom, Iso.symm_hom]
    rw [← Category.assoc, hnat_u]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hsec :
      iso'.hom.val.app (Opposite.op U) ((f ⊗ₘ g).val.app (Opposite.op U) s) =
        φ.val.app (Opposite.op U) (iso.hom.val.app (Opposite.op U) s) :=
    congrArg (fun k ↦ k.val.app (Opposite.op U) s) hcomp
  have hg1 := PresheafOfModules.stalkMapCommRing_germ (S := Y.sheaf.obj) x (f ⊗ₘ g).val U hxU s
  have hg2 := PresheafOfModules.stalkMapCommRing_germ (S := Y.sheaf.obj) x iso'.hom.val U hxU
    ((f ⊗ₘ g).val.app (Opposite.op U) s)
  have hg3 := PresheafOfModules.stalkMapCommRing_germ (S := Y.sheaf.obj) x iso.hom.val U hxU s
  have hg4 := PresheafOfModules.stalkMapCommRing_germ (S := Y.sheaf.obj) x φ.val U hxU
    (iso.hom.val.app (Opposite.op U) s)
  have h1 :
      PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x iso'.hom.val
          (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x (f ⊗ₘ g).val
            (TopCat.Presheaf.germ (M ⊗ N).val.presheaf U x hxU s)) =
        PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x φ.val
          (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x iso.hom.val
            (TopCat.Presheaf.germ (M ⊗ N).val.presheaf U x hxU s)) := by
    refine (congrArg
      (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x iso'.hom.val) hg1).trans ?_
    refine hg2.trans ?_
    refine (congrArg
      (TopCat.Presheaf.germ (SheafOfModules.tensorProduct Y.sheaf M' N').val.presheaf U x hxU)
      hsec).trans ?_
    refine hg4.symm.trans ?_
    exact congrArg (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x φ.val) hg3.symm
  refine (congrArg (SheafOfModules.tensorStalkEquiv Y.sheaf M' N' x) h1).trans ?_
  exact LinearMap.congr_fun (SheafOfModules.tensorStalkEquiv_naturality Y.sheaf M N x f g)
    (PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x iso.hom.val
      (TopCat.Presheaf.germ (M ⊗ N).val.presheaf U x hxU s))

private lemma tensorStalkLinearEquiv_naturality {Y : Scheme.{u}} {M M' N N' : Y.Modules}
    (f : M ⟶ M') (g : N ⟶ N') (x : Y) :
    (tensorStalkLinearEquiv M' N' x).toLinearMap.comp (stalkMapLinear x (f ⊗ₘ g)) =
      (TensorProduct.map (stalkMapLinear x f) (stalkMapLinear x g)).comp
        (tensorStalkLinearEquiv M N x).toLinearMap := by
  ext m
  let iso : M ⊗ N ≅ SheafOfModules.tensorProduct Y.sheaf M N :=
    M.tensorUnderlyingIso N ≪≫ (SheafOfModules.tensorProductIso Y.sheaf M N).symm
  let iso' : M' ⊗ N' ≅ SheafOfModules.tensorProduct Y.sheaf M' N' :=
    M'.tensorUnderlyingIso N' ≪≫ (SheafOfModules.tensorProductIso Y.sheaf M' N').symm
  change (SheafOfModules.tensorStalkEquiv Y.sheaf M' N' x)
      (stalkMapLinear x iso'.hom (stalkMapLinear x (f ⊗ₘ g) m)) =
    TensorProduct.map (stalkMapLinear x f) (stalkMapLinear x g)
      ((SheafOfModules.tensorStalkEquiv Y.sheaf M N x) (stalkMapLinear x iso.hom m))
  have hnat := tensorStalkLinearEquiv_naturality_aux f g x m
  have hf :
      (show (M.presheaf.stalk x) →ₗ[Y.presheaf.stalk x] M'.presheaf.stalk x from
        PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x f.val) =
      stalkMapLinear x f := by
    ext z; exact (congrFun (stalkMapLinear_eq_stalkMapCommRing x f) z).symm
  have hg :
      (show (N.presheaf.stalk x) →ₗ[Y.presheaf.stalk x] N'.presheaf.stalk x from
        PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x g.val) =
      stalkMapLinear x g := by
    ext z; exact (congrFun (stalkMapLinear_eq_stalkMapCommRing x g) z).symm
  have h1 : stalkMapLinear x (f ⊗ₘ g) m =
      PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x (f ⊗ₘ g).val m :=
    congrFun (stalkMapLinear_eq_stalkMapCommRing x (f ⊗ₘ g)) m
  have h2 : ∀ z, stalkMapLinear x iso'.hom z =
      PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x iso'.hom.val z :=
    congrFun (stalkMapLinear_eq_stalkMapCommRing x iso'.hom)
  have h3 : stalkMapLinear x iso.hom m =
      PresheafOfModules.stalkMapCommRing (S := Y.sheaf.obj) x iso.hom.val m :=
    congrFun (stalkMapLinear_eq_stalkMapCommRing x iso.hom) m
  erw [h1, h2, h3, ← hf, ← hg]
  exact hnat

private lemma stalkMapLinear_multSectionMor_eq_zero_of_germ_mem_span {R : Type u} [CommRing R]
    {𝒳 : Scheme.{u}} [𝒳.Over (Spec (.of R))] (r : R) (𝒬 : 𝒳.Modules)
    (hkill : 𝒬.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections R 𝒳 r) = 0)
    (M : InvertibleSheaf 𝒳) (s : Γ(M.obj, ⊤)) {η : 𝒳}
    (hmem : ∀ (V : 𝒳.Opens) (tr : SheafOfModules.free (R := 𝒳.ringCatSheaf.over V) PUnit ≅
        M.obj.over V) (_hηV : η ∈ V),
      ∃ (W : 𝒳.Opens) (hηW : η ∈ W) (hWV : W ≤ V),
        𝒳.presheaf.germ W η hηW (Scheme.Modules.trivializationCoordinate M.obj tr (homOfLE hWV)
          (M.obj.presheaf.map W.leTop.op s)) ∈
          Ideal.span ({algebraMap R (𝒳.presheaf.stalk η) r} : Set (𝒳.presheaf.stalk η))) :
    stalkMapLinear η (multSectionMor M s 𝒬) = 0 := by
  ext z
  simp only [LinearMap.zero_apply]
  obtain ⟨V, tr, hηV⟩ := Scheme.Modules.exists_mem_trivialization M.obj η
  obtain ⟨W, hηW, hWV, hc_mem⟩ := hmem V tr hηV
  have hc_span := hc_mem
  rw [Ideal.mem_span_singleton] at hc_span
  obtain ⟨a, ha⟩ := hc_span
  have hz_image : ∀ w : ((InvertibleSheaf.dual M).obj ⊗ 𝒬).presheaf.stalk η,
      (stalkMapLinear η (λ_ 𝒬).hom)
        ((stalkMapLinear η (InvertibleSheaf.dualEvaluationHom M s ⊗ₘ 𝟙 𝒬)) w) = 0 := by
    intro w
    let eTensor := tensorStalkLinearEquiv (InvertibleSheaf.dual M).obj 𝒬 η
    let eUnit := tensorStalkLinearEquiv (𝟙_ 𝒳.Modules) 𝒬 η
    have hnat :
        eUnit (stalkMapLinear η (InvertibleSheaf.dualEvaluationHom M s ⊗ₘ 𝟙 𝒬) w) =
          TensorProduct.map (stalkMapLinear η (InvertibleSheaf.dualEvaluationHom M s))
            (stalkMapLinear η (𝟙 𝒬)) (eTensor w) := by
      have hcomp := LinearMap.congr_fun
        (tensorStalkLinearEquiv_naturality (InvertibleSheaf.dualEvaluationHom M s) (𝟙 𝒬) η) w
      simpa [eTensor, eUnit] using hcomp
    rw [← eUnit.symm_apply_apply (stalkMapLinear η
      (InvertibleSheaf.dualEvaluationHom M s ⊗ₘ 𝟙 𝒬) w), hnat]
    suffices hz_t :
        ∀ t : (InvertibleSheaf.dual M).obj.presheaf.stalk η ⊗[𝒳.presheaf.stalk η]
          𝒬.presheaf.stalk η,
        (stalkMapLinear η (λ_ 𝒬).hom) (eUnit.symm
          (TensorProduct.map (stalkMapLinear η (InvertibleSheaf.dualEvaluationHom M s))
            (stalkMapLinear η (𝟙 𝒬)) t)) = 0 from hz_t (eTensor w)
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul m q =>
      dsimp only [TensorProduct.map_tmul]
      have h_id : stalkMapLinear η (𝟙 𝒬) q = q := by rw [stalkMapLinear_id]; rfl
      rw [h_id]
      obtain ⟨U, hηU, m₀, hm₀⟩ := (InvertibleSheaf.dual M).obj.presheaf.exists_germ_eq m
      let UW : 𝒳.Opens := U ⊓ W
      have hηUW : η ∈ UW := ⟨hηU, hηW⟩
      have hm₀' : (InvertibleSheaf.dual M).obj.presheaf.germ UW η hηUW
          ((InvertibleSheaf.dual M).obj.presheaf.map (homOfLE inf_le_left).op m₀) = m := by
        rw [← hm₀]
        exact ConcreteCategory.congr_hom
          ((InvertibleSheaf.dual M).obj.presheaf.germ_res (homOfLE inf_le_left) η hηUW) m₀
      let eD := InvertibleSheaf.dualEvaluationHom M s
      let y₀ : Γ(𝒳, UW) := eD.app UW
        ((InvertibleSheaf.dual M).obj.presheaf.map (homOfLE inf_le_left).op m₀)
      have him : y₀ ∈ eD.imageIdeal UW := by
        rw [Scheme.Modules.Hom.mem_imageIdeal]
        exact ⟨_, rfl⟩
      rw [InvertibleSheaf.imageIdeal_dualEvaluationHom_eq_span M tr
          (homOfLE (inf_le_right.trans hWV)) s] at him
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp him
      let b1 : Γ(𝟙_ 𝒳.Modules, UW) := b
      have heD_eq : stalkMapLinear η eD m =
          (𝒳.presheaf.germ UW η hηUW
            (Scheme.Modules.trivializationCoordinate M.obj tr (homOfLE (inf_le_right.trans hWV))
              (M.obj.presheaf.map UW.leTop.op s))) •
            ((𝟙_ 𝒳.Modules).presheaf.germ UW η hηUW b1) := by
        rw [← hm₀', stalkMapLinear_germ]
        have hb' : eD.app UW
            ((InvertibleSheaf.dual M).obj.presheaf.map (homOfLE inf_le_left).op m₀) =
            (Scheme.Modules.trivializationCoordinate M.obj tr (homOfLE (inf_le_right.trans hWV))
              (M.obj.presheaf.map UW.leTop.op s)) • b1 := by
          change y₀ = _ * b
          exact hb
        rw [hb']
        exact (𝟙_ 𝒳.Modules).germ_smul η UW hηUW _ b1
      have hcoord_res :
          Scheme.Modules.trivializationCoordinate M.obj tr (homOfLE (inf_le_right.trans hWV))
            (M.obj.presheaf.map UW.leTop.op s) =
          𝒳.presheaf.map (homOfLE inf_le_right).op
            (Scheme.Modules.trivializationCoordinate M.obj tr (homOfLE hWV)
              (M.obj.presheaf.map W.leTop.op s)) := by
        have htr := Scheme.Modules.trivializationCoordinate_map M.obj tr (homOfLE hWV)
          (homOfLE (inf_le_right : UW ≤ W)) (M.obj.presheaf.map W.leTop.op s)
        have hle : homOfLE (inf_le_right : UW ≤ W) ≫ Opens.leTop W = Opens.leTop UW := rfl
        rw [← hle, op_comp, Functor.map_comp_apply]
        exact htr
      have hgerm_coord :
          𝒳.presheaf.germ UW η hηUW
            (Scheme.Modules.trivializationCoordinate M.obj tr (homOfLE (inf_le_right.trans hWV))
              (M.obj.presheaf.map UW.leTop.op s)) =
          algebraMap R (𝒳.presheaf.stalk η) r * a := by
        rw [hcoord_res]
        exact (ConcreteCategory.congr_hom
          (𝒳.presheaf.germ_res (homOfLE (inf_le_right : UW ≤ W)) η hηUW) _).trans ha
      rw [heD_eq, hgerm_coord]
      rw [← smul_smul, TensorProduct.smul_tmul, ← TensorProduct.smul_tmul',
        globalSectionsSmul_stalk_eq_zero_of_kill hkill η q, TensorProduct.tmul_zero,
        smul_zero, map_zero, map_zero]
    | add x y hx hy =>
      rw [map_add, map_add, map_add, hx, hy, add_zero]
  have heq : stalkMapLinear η (multSectionMor M s 𝒬) z =
      (stalkMapLinear η (λ_ 𝒬).hom)
        ((stalkMapLinear η (InvertibleSheaf.dualEvaluationHom M s ⊗ₘ 𝟙 𝒬)) z) := by
    change stalkMapLinear η
        ((InvertibleSheaf.dualEvaluationHom M s ⊗ₘ 𝟙 𝒬) ≫ (λ_ 𝒬).hom) z = _
    rw [← stalkMapLinear_comp]
    rfl
  exact heq.trans (hz_image z)

private lemma exists_projSpace_embedding_of_isVeryAmple_eval {R : Type u} [CommRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    {H : InvertibleSheaf X} (hH : H.IsVeryAmple R) :
    ∃ (n : ℕ) (i : X ⟶ projSpace R n) (_ : IsClosedImmersion i)
      (_ : i.IsOver (Spec (.of R))),
      LineBundleClass.mk H = LineBundleClass.pullback i (LineBundleClass.mk
        ⟨Proj.twistingSheaf (projGrading R n) (1 : ℤ),
          TauCeti.SymmetricAlgebra.isInvertible_twistingSheaf R (projMod R n) 1⟩) := by
  obtain ⟨n, i₀, _, _, ⟨e₀⟩⟩ :=
    (InvertibleSheaf.isVeryAmple_iff_exists_isClosedImmersion R).mp hH
  let eSym := projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun R (Fin (n + 1)))
  have _ : IsClosedImmersion eSym.inv := inferInstance
  let i : X ⟶ projSpace R n := i₀ ≫ eSym.inv
  have _ : IsClosedImmersion i := inferInstance
  have he_over : eSym.inv ≫ (projSpace R n ↘ Spec (.of R)) =
      (projectiveSpace R n ↘ Spec (.of R)) := by
    have hhom : eSym.hom ≫ (projectiveSpace R n ↘ Spec (.of R)) =
        (projSpace R n ↘ Spec (.of R)) := CategoryTheory.comp_over eSym.hom (Spec (.of R))
    rw [← hhom, ← Category.assoc, eSym.inv_hom_id, Category.id_comp]
  have hi_over : i.IsOver (Spec (.of R)) := by
    refine ⟨?_⟩
    change (i₀ ≫ eSym.inv) ≫ (projSpace R n ↘ Spec (.of R)) = _
    rw [Category.assoc, he_over, CategoryTheory.comp_over i₀ (Spec (.of R))]
  let O1_proj : InvertibleSheaf (projSpace R n) :=
    ⟨Proj.twistingSheaf (projGrading R n) (1 : ℤ),
      TauCeti.SymmetricAlgebra.isInvertible_twistingSheaf R (projMod R n) 1⟩
  have hH_mk :
      LineBundleClass.mk H = LineBundleClass.pullback i (LineBundleClass.mk O1_proj) := by
    have he0 : LineBundleClass.mk H =
        LineBundleClass.pullback i₀ (LineBundleClass.mk (projectiveSpaceTwistingOne R n)) := by
      rw [LineBundleClass.pullback_mk]
      exact LineBundleClass.mk_eq_mk_iff.mpr ⟨e₀⟩
    have he1 : LineBundleClass.mk (projectiveSpaceTwistingOne R n) =
        LineBundleClass.pullback eSym.inv (LineBundleClass.mk O1_proj) := by
      rw [projectiveSpaceTwistingOne_def, LineBundleClass.pullback_mk]
      rfl
    rw [he0, he1]
    simp only [i, LineBundleClass.pullback_comp]
  exact ⟨n, i, inferInstance, hi_over, hH_mk⟩

lemma exists_npow_affineOpen_containing_finset_of_isVeryAmple (R : Type u) [CommRing R]
    {𝒳 : Scheme.{u}} [𝒳.Over (Spec (.of R))] [IsProper (𝒳 ↘ Spec (.of R))]
    {ℋ : InvertibleSheaf 𝒳} (hℋ : ℋ.IsVeryAmple R) (S_pt : Finset 𝒳) :
    ∃ (D₀ : ℕ) (_ : 1 ≤ D₀) (s₀ : Γ((ℋ.npow D₀).obj, ⊤)),
      IsAffineOpen ((ℋ.npow D₀).obj.nonvanishingLocus s₀) ∧
      (∀ x ∈ S_pt, x ∈ (ℋ.npow D₀).obj.nonvanishingLocus s₀) := by
  classical
  obtain ⟨n, i, _, _, hH_mk⟩ := exists_projSpace_embedding_of_isVeryAmple_eval hℋ
  let T : Finset (projSpace R n) := S_pt.image i.base
  have hiSup_fin :
      ⨆ j : Fin (n + 1), Proj.basicOpen (projGrading R n) (projCoord (R := R) n j) = ⊤ := by
    simpa only [← projChart_def] using iSup_projChart_eq_top (R := R) n
  have hiSup : ⨆ j : ULift.{u} (Fin (n + 1)),
      Proj.basicOpen (projGrading R n) (projCoord (R := R) n j.down) = ⊤ :=
    Equiv.ulift.iSup_comp.trans hiSup_fin
  obtain ⟨D₀, hD₀_pos, g, hg⟩ := exists_homogeneous_avoiding_finset
    (fun j : ULift.{u} (Fin (n + 1)) ↦ projCoord (R := R) n j.down)
    (fun j ↦ projCoord_mem (R := R) n j.down) hiSup T
  let OD : InvertibleSheaf (projSpace R n) :=
    ⟨Proj.twistingSheaf (projGrading R n) (D₀ : ℤ),
      TauCeti.SymmetricAlgebra.isInvertible_twistingSheaf R (projMod R n) (D₀ : ℤ)⟩
  let s_proj : Γ(OD.obj, ⊤) := Proj.toTwistingSheaf (projGrading R n) rfl ⊤ g
  have hnv_proj : OD.obj.nonvanishingLocus s_proj = Proj.basicOpen (projGrading R n) g.1 :=
    Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf
      (fun j : ULift.{u} (Fin (n + 1)) ↦ projCoord (R := R) n j.down)
      (fun j ↦ projCoord_mem (R := R) n j.down) hiSup D₀ g
  have haff_proj : IsAffineOpen (OD.obj.nonvanishingLocus s_proj) := by
    rw [hnv_proj]
    exact Proj.isAffineOpen_basicOpen (projGrading R n) g.1 g.2 hD₀_pos
  let L₀ : InvertibleSheaf 𝒳 := (InvertibleSheaf.pullback i).obj OD
  let O1 : InvertibleSheaf (projSpace R n) :=
    ⟨Proj.twistingSheaf (projGrading R n) (1 : ℤ),
      TauCeti.SymmetricAlgebra.isInvertible_twistingSheaf R (projMod R n) 1⟩
  have hmk_OD : LineBundleClass.mk OD = LineBundleClass.mk O1 ^ D₀ := by
    rw [← zpow_natCast]
    exact Proj.lineBundleClass_twistingSheaf_eq_zpow
      (fun j : ULift.{u} (Fin (n + 1)) ↦ projCoord (R := R) n j.down)
      (fun j ↦ projCoord_mem (R := R) n j.down) hiSup (D₀ : ℤ)
  have hmk_eq : LineBundleClass.mk L₀ = LineBundleClass.mk (ℋ.npow D₀) := by
    rw [InvertibleSheaf.mk_npow, hH_mk, ← LineBundleClass.pullbackHom_apply, ← map_pow,
      LineBundleClass.pullbackHom_apply, ← hmk_OD, LineBundleClass.pullback_mk]
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk_eq
  let s_pb : Γ(L₀.obj, ⊤) := i.pullbackSections OD.obj ⊤ s_proj
  let s₀ : Γ((ℋ.npow D₀).obj, ⊤) := e.hom.app ⊤ s_pb
  have hnv_e : (ℋ.npow D₀).obj.nonvanishingLocus s₀ = L₀.obj.nonvanishingLocus s_pb :=
    Scheme.Modules.nonvanishingLocus_hom_app e s_pb
  have hnv_pb : L₀.obj.nonvanishingLocus s_pb = i ⁻¹ᵁ OD.obj.nonvanishingLocus s_proj :=
    InvertibleSheaf.nonvanishingLocus_pullbackSections i OD ⊤ s_proj
  refine ⟨D₀, hD₀_pos, s₀, ?_, fun x hx ↦ ?_⟩
  · rw [hnv_e, hnv_pb]; exact haff_proj.preimage i
  · rw [hnv_e, hnv_pb, Scheme.Hom.mem_preimage, hnv_proj]
    exact hg (i.base x) (Finset.mem_image_of_mem i.base hx)

/-- Generalization of `exists_isolating_section_of_isVeryAmple` to any module `𝒬` annihilated by
`π ^ N`. -/
lemma exists_isolating_section_of_kill_pow_of_isVeryAmple {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    {ℋ : InvertibleSheaf 𝒳} (hℋ : ℋ.IsVeryAmple (NormedField.valuationSubring K))
    {π : NormedField.valuationSubring K} (hπ0 : (π : K) ≠ 0) (hπ1 : ‖(π : K)‖ < 1)
    (N : ℕ) (𝒬 : 𝒳.Modules)
    (hkill : 𝒬.globalSectionsSmul
      (Scheme.Modules.baseRingToGlobalSections (NormedField.valuationSubring K) 𝒳 (π ^ N)) = 0)
    {ξ : 𝒳} (hξ_mem : ξ ∈ topSpecialFiberPoints K X 𝒳 h𝒳) :
    ∃ (D : ℕ) (_ : 1 ≤ D) (F : Γ((ℋ.npow D).obj, ⊤)),
      ξ ∈ (ℋ.npow D).obj.nonvanishingLocus F ∧
      ∀ η ∈ topSpecialFiberPoints K X 𝒳 h𝒳, η ≠ ξ →
        stalkMapLinear η (multSectionMor (ℋ.npow D) F 𝒬) = 0 := by
  classical
  let _ := Classical.decEq 𝒳
  let R := NormedField.valuationSubring K
  have _ : IsProper (𝒳 ↘ Spec (.of R)) := h𝒳.isProper_model
  have _ : CompactSpace 𝒳 := QuasiCompact.compactSpace_of_compactSpace (𝒳 ↘ Spec (.of R))
  have _ : IsSeparated (terminal.from 𝒳) := isSeparated_terminal_of_isProjectiveOver (R := R)
  have _ : QuasiSeparatedSpace 𝒳 := quasiSeparatedSpace_of_quasiSeparated (terminal.from 𝒳)
  let M_top := topSpecialFiberPoints K X 𝒳 h𝒳
  obtain ⟨D₀, hD₀, s₀, hUaff, hM_U⟩ :=
    exists_npow_affineOpen_containing_finset_of_isVeryAmple R hℋ M_top
  let L₀ := ℋ.npow D₀
  let U : 𝒳.Opens := L₀.obj.nonvanishingLocus s₀
  have hξU : ξ ∈ U := hM_U ξ hξ_mem
  let pOf (w : 𝒳) (hw : w ∈ U) : PrimeSpectrum Γ(𝒳, U) := hUaff.primeIdealOf ⟨w, hw⟩
  have hf_exists : ∀ η ∈ M_top.erase ξ, ∃ f : Γ(𝒳, U),
      ∃ hη_mem : η ∈ M_top, f ∈ (pOf η (hM_U η hη_mem)).asIdeal ∧
      f ∉ (pOf ξ hξU).asIdeal := by
    intro η hη
    have hne : η ≠ ξ := (Finset.mem_erase.mp hη).1
    have hη_mem : η ∈ M_top := Finset.mem_of_mem_erase hη
    have hηU : η ∈ U := hM_U η hη_mem
    have hnot_le : ¬ ((pOf η hηU).asIdeal ≤ (pOf ξ hξU).asIdeal) := fun hle ↦ by
      have hsp_pt : pOf η hηU ⤳ pOf ξ hξU := (PrimeSpectrum.le_iff_specializes _ _).mp hle
      have hsp_U : (⟨η, hηU⟩ : U) ⤳ ⟨ξ, hξU⟩ := by
        have h1 := hsp_pt.map hUaff.isoSpec.inv.continuous
        have h2 : ∀ w : U, hUaff.isoSpec.inv (hUaff.primeIdealOf w) = w := fun w ↦ by
          change (hUaff.isoSpec.hom ≫ hUaff.isoSpec.inv) w = w; rw [Iso.hom_inv_id]; rfl
        rwa [h2 ⟨η, hηU⟩, h2 ⟨ξ, hξU⟩] at h1
      have hsp_𝒳 : η ⤳ ξ := hsp_U.map continuous_subtype_val
      have hle_rev := (maximal_of_mem_topSpecialFiberPoints h𝒳 hξ_mem).2
        (closedPoint_of_mem_topSpecialFiberPoints h𝒳 hη_mem) (Scheme.le_iff_specializes.mpr hsp_𝒳)
      exact hne ((hsp_𝒳.antisymm (Scheme.le_iff_specializes.mp hle_rev)).eq)
    obtain ⟨f, hf1, hf2⟩ := Set.not_subset.mp hnot_le
    exact ⟨f, hη_mem, hf1, hf2⟩
  choose f_comp hf_mem hf_in hf_not using
    fun η : {w // w ∈ M_top.erase ξ} ↦ hf_exists η.1 η.2
  let f : Γ(𝒳, U) := ∏ η : {w // w ∈ M_top.erase ξ}, f_comp η
  have hf_not_ξ : f ∉ (pOf ξ hξU).asIdeal := fun hmem ↦ by
    obtain ⟨η, _, hmem_η⟩ := (pOf ξ hξU).isPrime.prod_mem_iff.mp hmem
    exact hf_not η hmem_η
  have hf_in_η : ∀ η ∈ M_top.erase ξ, ∀ (hηU : η ∈ U), f ∈ (pOf η hηU).asIdeal := fun η hη hηU ↦ by
    have heq : Finset.prod Finset.univ f_comp =
        f_comp ⟨η, hη⟩ * ∏ η' ∈ Finset.univ.erase ⟨η, hη⟩, f_comp η' :=
      (Finset.mul_prod_erase Finset.univ f_comp (Finset.mem_univ ⟨η, hη⟩)).symm
    change Finset.prod Finset.univ f_comp ∈ _; rw [heq]
    exact (pOf η hηU).asIdeal.mul_mem_right _ (hf_in ⟨η, hη⟩)
  have hf_pow : ∀ η : {w // w ∈ M_top.erase ξ}, ∃ e : ℕ, 1 ≤ e ∧
      𝒳.presheaf.germ U η.1 (hM_U η.1 (Finset.mem_of_mem_erase η.2)) (f ^ e) ∈
        Ideal.span ({algebraMap R (𝒳.presheaf.stalk η.1) π} : Set _) := fun η ↦ by
    have hη_mem := Finset.mem_of_mem_erase η.2
    have hηU := hM_U η.1 hη_mem
    have hgerm_max : 𝒳.presheaf.germ U η.1 hηU f ∈
        IsLocalRing.maximalIdeal (𝒳.presheaf.stalk η.1) := by
      let _ := TopCat.Presheaf.algebra_section_stalk 𝒳.presheaf (⟨η.1, hηU⟩ : U)
      let _ := hUaff.isLocalization_stalk (⟨η.1, hηU⟩ : U)
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have hb : hUaff.fromSpec (pOf η.1 hηU) ∈ 𝒳.basicOpen f := by
        rw [hUaff.fromSpec_primeIdealOf]; exact (Scheme.mem_basicOpen 𝒳 f η.1 hηU).mpr hu
      change pOf η.1 hηU ∈ hUaff.fromSpec ⁻¹ᵁ 𝒳.basicOpen f at hb
      rw [hUaff.fromSpec_preimage_basicOpen f] at hb
      exact (PrimeSpectrum.mem_basicOpen f _).mp hb (hf_in_η η.1 η.2 hηU)
    have hrad : (Ideal.span ({algebraMap R (𝒳.presheaf.stalk η.1) π} : Set _)).radical =
        IsLocalRing.maximalIdeal (𝒳.presheaf.stalk η.1) := by
      convert radical_span_pseudoUniformizer_eq_maximalIdeal h𝒳
        (closedPoint_of_mem_topSpecialFiberPoints h𝒳 hη_mem)
        (trdeg_of_mem_topSpecialFiberPoints h𝒳 hη_mem) hπ0 hπ1 using 2
    obtain ⟨e, he⟩ := Ideal.mem_radical_iff.mp (hrad.symm ▸ hgerm_max)
    refine ⟨max e 1, le_max_right _ _, ?_⟩
    rw [map_pow]
    rcases le_total e 1 with he1 | h1e
    · rw [max_eq_right he1]
      rcases Nat.eq_zero_or_pos e with rfl | _
      · simp only [pow_zero] at he
        simpa using Ideal.mul_mem_left _ ((𝒳.presheaf.germ U η.1 hηU) f) he
      · have : e = 1 := by omega
        subst this; simpa using he
    · rw [max_eq_left h1e]; simpa [map_pow] using he
  choose e_η _ he_span using hf_pow
  let E : ℕ := Finset.univ.sup e_η + 1
  let f' : Γ(𝒳, U) := f ^ (E * N)
  have hf'_not_ξ : f' ∉ (pOf ξ hξU).asIdeal := fun hm ↦ by
    rcases Nat.eq_zero_or_pos N with rfl | hN_pos
    · simp only [f', mul_zero, pow_zero] at hm
      exact (pOf ξ hξU).isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hm)
    · exact hf_not_ξ ((pOf ξ hξU).isPrime.mem_of_pow_mem (E * N) hm)
  have hf'_germ_ξ : ξ ∈ 𝒳.basicOpen f' := by
    let _ := TopCat.Presheaf.algebra_section_stalk 𝒳.presheaf (⟨ξ, hξU⟩ : U)
    have hloc := hUaff.isLocalization_stalk (⟨ξ, hξU⟩ : U)
    exact (Scheme.mem_basicOpen 𝒳 f' ξ hξU).mpr
      (@IsLocalization.map_units Γ(𝒳, U) _ (pOf ξ hξU).asIdeal.primeCompl
        (𝒳.presheaf.stalk ξ) _ _ hloc ⟨f', hf'_not_ξ⟩)
  let t : Γ((InvertibleSheaf.trivial 𝒳).obj, U) :=
    (InvertibleSheaf.trivialObjIsoUnit 𝒳).inv.app U f'
  obtain ⟨k, hk_pos, u, hu_res, hu_nv⟩ :=
    InvertibleSheaf.exists_tensorPowLeftSection_nonvanishingLocus_eq
      L₀ (InvertibleSheaf.trivial 𝒳) s₀ t
  let D : ℕ := D₀ * k
  have hD_pos : 1 ≤ D := Nat.mul_pos hD₀ hk_pos
  let Mk := InvertibleSheaf.tensorPowLeft L₀ (InvertibleSheaf.trivial 𝒳) k
  have hmk_Mk : LineBundleClass.mk Mk = LineBundleClass.mk (ℋ.npow D) := by
    rw [InvertibleSheaf.mk_tensorPowLeft, LineBundleClass.mk_trivial, mul_one,
      InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow]
    dsimp only [D]
    rw [pow_mul]
  obtain ⟨eMk⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk_Mk
  let F : Γ((ℋ.npow D).obj, ⊤) := eMk.hom.app ⊤ u
  refine ⟨D, hD_pos, F, ?_, fun η hη_mem hne ↦ ?_⟩
  · rw [Scheme.Modules.nonvanishingLocus_hom_app eMk u, hu_nv]
    have htriv_nv : (InvertibleSheaf.trivial 𝒳).obj.nonvanishingLocus t = 𝒳.basicOpen f' :=
      (Scheme.Modules.nonvanishingLocus_hom_app
        (InvertibleSheaf.trivialObjIsoUnit 𝒳).symm f').trans
        (Scheme.Modules.nonvanishingLocus_unit f')
    rw [htriv_nv]
    exact hf'_germ_ξ
  · have hη : η ∈ M_top.erase ξ := Finset.mem_erase.mpr ⟨hne, hη_mem⟩
    have hF_eval : ∀ (V : 𝒳.Opens)
        (tr : SheafOfModules.free (R := 𝒳.ringCatSheaf.over V) PUnit ≅ (ℋ.npow D).obj.over V)
        (hηV : η ∈ V),
        ∃ (W : 𝒳.Opens) (hηW : η ∈ W) (hWV : W ≤ V),
          𝒳.presheaf.germ W η hηW (Scheme.Modules.trivializationCoordinate (ℋ.npow D).obj tr
            (homOfLE hWV) ((ℋ.npow D).obj.presheaf.map W.leTop.op F)) ∈
            Ideal.span ({algebraMap R (𝒳.presheaf.stalk η) (π ^ N)} :
              Set (𝒳.presheaf.stalk η)) := by
      intro V tr hηV
      have hηU := hM_U η hη_mem
      let W : 𝒳.Opens := U ⊓ V
      have hηW : η ∈ W := ⟨hηU, hηV⟩
      refine ⟨W, hηW, inf_le_right, ?_⟩
      let iWU : W ⟶ U := homOfLE inf_le_left
      let iWV : W ⟶ V := homOfLE inf_le_right
      let oneU : Γ(𝟙_ 𝒳.Modules, U) := (1 : Γ(𝒳, U))
      let u_base : Γ(Mk.obj, W) := Mk.obj.presheaf.map iWU.op
        (InvertibleSheaf.tensorPowLeftSection L₀ (InvertibleSheaf.trivial 𝒳) k U
          (L₀.obj.presheaf.map U.leTop.op s₀)
          ((InvertibleSheaf.trivialObjIsoUnit 𝒳).inv.app U oneU))
      have hu_W : Mk.obj.presheaf.map W.leTop.op u = 𝒳.presheaf.map iWU.op f' • u_base := by
        have hres_top : Mk.obj.presheaf.map W.leTop.op u =
            Mk.obj.presheaf.map iWU.op (Mk.obj.presheaf.map U.leTop.op u) := by
          rw [← Functor.map_comp_apply]; rfl
        rw [hres_top, hu_res]
        have ht_eq : t = f' • ((InvertibleSheaf.trivialObjIsoUnit 𝒳).inv.app U oneU) := by
          have hf'_smul : (f' : Γ(𝟙_ 𝒳.Modules, U)) = f' • oneU :=
            ((smul_eq_mul f' (1 : Γ(𝒳, U))).trans (mul_one f')).symm
          dsimp only [t]
          conv_lhs => rw [hf'_smul]
          exact Scheme.Modules.Hom.app_smul (InvertibleSheaf.trivialObjIsoUnit 𝒳).inv f' oneU
        rw [ht_eq, InvertibleSheaf.tensorPowLeftSection_smul_right, Mk.obj.map_smul]
      have hF_W : (ℋ.npow D).obj.presheaf.map W.leTop.op F =
          𝒳.presheaf.map iWU.op f' • (eMk.hom.app W u_base) := by
        have hnat : (ℋ.npow D).obj.presheaf.map W.leTop.op F =
            eMk.hom.app W (Mk.obj.presheaf.map W.leTop.op u) :=
          (eMk.hom.mapPresheaf.naturality_apply W.leTop.op u).symm
        rw [hnat, hu_W, Scheme.Modules.Hom.app_smul]
      rw [hF_W, LinearEquiv.map_smul, smul_eq_mul, map_mul]
      have hgerm_f' : 𝒳.presheaf.germ W η hηW (𝒳.presheaf.map iWU.op f') =
          𝒳.presheaf.germ U η hηU f' :=
        ConcreteCategory.congr_hom (𝒳.presheaf.germ_res iWU η hηW) f'
      rw [hgerm_f']
      have hle_E : e_η ⟨η, hη⟩ ≤ E :=
        Nat.le_trans (Finset.le_sup (f := e_η) (Finset.mem_univ _)) (Nat.le_succ _)
      have hf'_mem : 𝒳.presheaf.germ U η hηU f' ∈
          Ideal.span ({algebraMap R (𝒳.presheaf.stalk η) (π ^ N)} :
            Set (𝒳.presheaf.stalk η)) := by
        obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp (he_span ⟨η, hη⟩)
        have hpowN : (𝒳.presheaf.germ U η hηU (f ^ e_η ⟨η, hη⟩)) ^ N ∈
            Ideal.span ({algebraMap R (𝒳.presheaf.stalk η) (π ^ N)} :
              Set (𝒳.presheaf.stalk η)) := by
          rw [ha, mul_pow, ← map_pow]
          exact Ideal.mem_span_singleton.mpr ⟨a ^ N, rfl⟩
        dsimp only [f']
        have hsub : E * N = e_η ⟨η, hη⟩ * N + (E - e_η ⟨η, hη⟩) * N := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hle_E]
        rw [hsub, pow_add, pow_mul, pow_mul, map_mul, map_pow]
        exact Ideal.mul_mem_right _ _ (by simpa [map_pow] using hpowN)
      exact Ideal.mul_mem_right _ _ hf'_mem
    exact stalkMapLinear_multSectionMor_eq_zero_of_germ_mem_span (π ^ N) 𝒬 hkill (ℋ.npow D) F
      hF_eval

/-- Isolating global section of a power of a very ample sheaf vanishing at all other
top special-fiber points in `𝒪_𝒳 / π 𝒪_𝒳`. -/
lemma exists_isolating_section_of_isVeryAmple {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    {ℋ : InvertibleSheaf 𝒳} (hℋ : ℋ.IsVeryAmple (NormedField.valuationSubring K))
    {π : NormedField.valuationSubring K} (hπ0 : (π : K) ≠ 0) (hπ1 : ‖(π : K)‖ < 1)
    {ξ : 𝒳} (hξ_mem : ξ ∈ topSpecialFiberPoints K X 𝒳 h𝒳) :
    let R := NormedField.valuationSubring K
    let 𝒬 := cokernel ((InvertibleSheaf.trivial 𝒳).obj.globalSectionsSmul
      (Scheme.Modules.baseRingToGlobalSections R 𝒳 π))
    ∃ (D : ℕ) (_ : 1 ≤ D) (F : Γ((ℋ.npow D).obj, ⊤)),
      ξ ∈ (ℋ.npow D).obj.nonvanishingLocus F ∧
      ∀ η ∈ topSpecialFiberPoints K X 𝒳 h𝒳, η ≠ ξ →
        stalkMapLinear η (multSectionMor (ℋ.npow D) F 𝒬) = 0 := by
  intro R 𝒬
  have hkill : 𝒬.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections R 𝒳 (π ^ 1)) = 0 := by
    rw [pow_one, ← cancel_epi (cokernel.π _), ← Scheme.Modules.globalSectionsSmul_naturality]
    exact cokernel.condition _
  exact exists_isolating_section_of_kill_pow_of_isVeryAmple h𝒳 hℋ hπ0 hπ1 1 𝒬 hkill hξ_mem

end ComponentSplitting

section BiproductSplitting

private lemma stalkMapLinear_add {Y : Scheme.{u}} (x : Y) {M N : Y.Modules}
    (f g : M ⟶ N) :
    stalkMapLinear x (f + g) = stalkMapLinear x f + stalkMapLinear x g := by
  ext m
  obtain ⟨U, hxU, s, rfl⟩ := M.presheaf.exists_germ_eq m
  simp only [LinearMap.add_apply, stalkMapLinear_germ]
  exact map_add (N.presheaf.germ U x hxU).hom (f.app U s) (g.app U s)

private lemma stalkMapLinear_zero {Y : Scheme.{u}} (x : Y) {M N : Y.Modules} :
    stalkMapLinear x (0 : M ⟶ N) = 0 := by
  ext m
  obtain ⟨U, hxU, s, rfl⟩ := M.presheaf.exists_germ_eq m
  simp only [LinearMap.zero_apply, stalkMapLinear_germ]
  exact map_zero (N.presheaf.germ U x hxU).hom

private lemma stalkMapLinear_sum {Y : Scheme.{u}} (x : Y) {M N : Y.Modules}
    {ι : Type*} (s : Finset ι) (f : ι → (M ⟶ N)) :
    stalkMapLinear x (∑ i ∈ s, f i) = ∑ i ∈ s, stalkMapLinear x (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [stalkMapLinear_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, stalkMapLinear_add, ih, Finset.sum_insert ha]

/-- `stalkMapLinear x f` is injective whenever `f` is a monomorphism. -/
lemma stalkMapLinear_injective_of_mono {Y : Scheme.{u}} (x : Y) {M N : Y.Modules}
    (f : M ⟶ N) [Mono f] :
    Function.Injective (stalkMapLinear x f) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨U, hxU, s, rfl⟩ := M.presheaf.exists_germ_eq z
  rw [stalkMapLinear_germ] at hz
  have hz' : N.presheaf.germ U x hxU (f.app U s) = N.presheaf.germ U x hxU 0 := by
    simpa [map_zero] using hz
  obtain ⟨V, hxV, iVU, _, hmap⟩ := (TopCat.Presheaf.germ_eq N.presheaf x hxU hxU _ _) hz'
  rw [map_zero] at hmap
  have hnat : f.app V (M.presheaf.map iVU.op s) = N.presheaf.map iVU.op (f.app U s) := by
    simpa [ConcreteCategory.comp_apply] using
      ConcreteCategory.congr_hom ((Scheme.Modules.Hom.mapPresheaf f).naturality iVU.op) s
  have _ : PreservesFiniteLimits (Scheme.Modules.sectionsFunctor V) :=
    inferInstanceAs (PreservesFiniteLimits
      (SheafOfModules.forget Y.ringCatSheaf ⋙ PresheafOfModules.evaluation _ (op V)))
  have _ : Mono ((Scheme.Modules.sectionsFunctor V).map f) := inferInstance
  have hfV : Function.Injective (f.app V) :=
    (ModuleCat.mono_iff_injective ((Scheme.Modules.sectionsFunctor V).map f)).mp inferInstance
  have hsV : M.presheaf.map iVU.op s = 0 := hfV (by rw [hnat, hmap, map_zero])
  calc M.presheaf.germ U x hxU s
      = M.presheaf.germ V x hxV (M.presheaf.map iVU.op s) :=
        (ConcreteCategory.congr_hom (M.presheaf.germ_res iVU x hxV) s).symm
    _ = M.presheaf.germ V x hxV 0 := by rw [hsV]
    _ = 0 := map_zero _

private lemma stalkMapLinear_surjective_of_shortExact_subsingleton_right {Y : Scheme.{u}} (x : Y)
    {S : ShortComplex Y.Modules} (hS : S.ShortExact) [Subsingleton (S.X₃.presheaf.stalk x)] :
    Function.Surjective (stalkMapLinear x S.f) := by
  intro y
  obtain ⟨U, hxU, y₀, rfl⟩ := S.X₂.presheaf.exists_germ_eq y
  have hy3 : S.X₃.presheaf.germ U x hxU (S.g.app U y₀) = S.X₃.presheaf.germ U x hxU 0 :=
    Subsingleton.elim _ _
  obtain ⟨V, hxV, iVU, _, hmap⟩ := (TopCat.Presheaf.germ_eq S.X₃.presheaf x hxU hxU _ _) hy3
  rw [map_zero] at hmap
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWV⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hxV V.isOpen
  let iWV : W ⟶ V := homOfLE hWV
  let iWU : W ⟶ U := iWV ≫ iVU
  let yW : Γ(S.X₂, W) := S.X₂.presheaf.map iWU.op y₀
  have hgW : S.g.app W yW = 0 := by
    have hnat1 : S.g.app W (S.X₂.presheaf.map iWV.op (S.X₂.presheaf.map iVU.op y₀)) =
        S.X₃.presheaf.map iWV.op (S.g.app V (S.X₂.presheaf.map iVU.op y₀)) := by
      simpa [ConcreteCategory.comp_apply] using ConcreteCategory.congr_hom
        ((Scheme.Modules.Hom.mapPresheaf S.g).naturality iWV.op) (S.X₂.presheaf.map iVU.op y₀)
    have hnat2 : S.g.app V (S.X₂.presheaf.map iVU.op y₀) =
        S.X₃.presheaf.map iVU.op (S.g.app U y₀) := by
      simpa [ConcreteCategory.comp_apply] using
        ConcreteCategory.congr_hom ((Scheme.Modules.Hom.mapPresheaf S.g).naturality iVU.op) y₀
    have hyW_eq : yW = S.X₂.presheaf.map iWV.op (S.X₂.presheaf.map iVU.op y₀) := by
      dsimp only [yW, iWU]
      rw [op_comp, Functor.map_comp_apply]
    rw [hyW_eq, hnat1, hnat2, hmap, map_zero]
  let E := Scheme.Modules.sectionsFunctor W
  have _ : PreservesFiniteLimits E := inferInstanceAs (PreservesFiniteLimits
    (SheafOfModules.forget Y.ringCatSheaf ⋙ PresheafOfModules.evaluation _ (op W)))
  have _ : E.Additive := E.additive_of_preserves_binary_products
  have hleft :=
    (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono E).mp inferInstance S hS
  have hex : Function.Exact (E.map S.f).hom (E.map S.g).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (S.map E)).mp hleft.1
  obtain ⟨xW, hxW_eq⟩ := (hex yW).mp hgW
  let xW' : Γ(S.X₁, W) := xW
  refine ⟨S.X₁.presheaf.germ W x hxW xW', ?_⟩
  rw [stalkMapLinear_germ]
  change S.X₂.presheaf.germ W x hxW ((E.map S.f).hom xW) = _
  rw [hxW_eq]
  exact ConcreteCategory.congr_hom (S.X₂.presheaf.germ_res iWU x hxW) y₀

/-- `Abelian.image φ` is coherent when `cokernel (kernel.ι φ)` is coherent. -/
lemma isCoherent_image_eval {Y : Scheme.{u}} {A B : Y.Modules}
    (φ : A ⟶ B) [(cokernel (kernel.ι φ)).IsCoherent] : (Abelian.image φ).IsCoherent :=
  Scheme.Modules.IsCoherent.of_iso (asIso (Abelian.coimageImageComparison φ))

private noncomputable abbrev imageCokernelShortComplex {C : Type*} [Category C] [Abelian C]
    {A B : C} (φ : A ⟶ B) : ShortComplex C :=
  ShortComplex.mk (Abelian.image.ι φ) (cokernel.π φ) (by
    rw [← cancel_epi (Abelian.factorThruImage φ), ← Category.assoc, Abelian.image.fac,
      cokernel.condition, Limits.comp_zero])

private lemma shortExact_image_cokernel_eval {C : Type*} [Category C] [Abelian C]
    {A B : C} (φ : A ⟶ B) : (imageCokernelShortComplex φ).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ inferInstance inferInstance
  refine ShortComplex.exact_of_g_is_cokernel _ (CokernelCofork.IsColimit.ofπ _ _
    (fun {T} k hk ↦ cokernel.desc φ k (by rw [← Abelian.image.fac φ, Category.assoc, hk,
      Limits.comp_zero]))
    (fun k hk ↦ cokernel.π_desc _ _ _)
    (fun k hk m hm ↦ by rw [← cancel_epi (cokernel.π φ), hm, cokernel.π_desc]))

/-- `stalkMapLinear x (Abelian.image.ι φ)` is surjective when `x ∉ supportSet (cokernel φ)`. -/
lemma stalkMapLinear_image_surj_of_not_mem_cokernel {Y : Scheme.{u}} (x : Y)
    {A B : Y.Modules} (φ : A ⟶ B) (hnot : x ∉ supportSet (cokernel φ)) :
    Function.Surjective (stalkMapLinear x (Abelian.image.ι φ)) := by
  rw [mem_supportSet_iff, ← not_subsingleton_iff_nontrivial, not_not] at hnot
  exact @stalkMapLinear_surjective_of_shortExact_subsingleton_right Y x
    (imageCokernelShortComplex φ) (shortExact_image_cokernel_eval φ) hnot

lemma isBaseTorsion_sub_mono_eval {R : Type u} [CommRing R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] {A B : 𝒳.Modules} (f : A ⟶ B) [Mono f]
    (ht : IsBaseTorsion R 𝒳 B) : IsBaseTorsion R 𝒳 A := by
  obtain ⟨r, hr0, hr⟩ := ht
  refine ⟨r, hr0, (cancel_mono f).mp ?_⟩
  rw [Scheme.Modules.globalSectionsSmul_naturality, hr, Limits.comp_zero, Limits.zero_comp]

lemma isBaseTorsion_biprod_eval {R : Type u} [CommRing R] [IsDomain R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] {A B : 𝒳.Modules}
    (htA : IsBaseTorsion R 𝒳 A) (htB : IsBaseTorsion R 𝒳 B) :
    IsBaseTorsion R 𝒳 (A ⊞ B) := by
  obtain ⟨r₁, hr₁0, hr₁⟩ := htA
  obtain ⟨r₂, hr₂0, hr₂⟩ := htB
  refine ⟨r₁ * r₂, mul_ne_zero hr₁0 hr₂0, ?_⟩
  let g₁ := Scheme.Modules.baseRingToGlobalSections R 𝒳 r₁
  let g₂ := Scheme.Modules.baseRingToGlobalSections R 𝒳 r₂
  apply biprod.hom_ext'
  · rw [Limits.comp_zero]
    calc biprod.inl ≫
          (A ⊞ B).globalSectionsSmul
            (Scheme.Modules.baseRingToGlobalSections R 𝒳 (r₁ * r₂))
        = biprod.inl ≫
            ((A ⊞ B).globalSectionsSmul g₁ ≫ (A ⊞ B).globalSectionsSmul g₂) := by
            rw [mul_comm, map_mul, Scheme.Modules.globalSectionsSmul_mul]
      _ = (A.globalSectionsSmul g₁ ≫ biprod.inl) ≫
            (A ⊞ B).globalSectionsSmul g₂ := by
            rw [← Category.assoc, Scheme.Modules.globalSectionsSmul_naturality]
      _ = 0 := by rw [hr₁, Limits.zero_comp, Limits.zero_comp]
  · rw [Limits.comp_zero]
    calc biprod.inr ≫
          (A ⊞ B).globalSectionsSmul
            (Scheme.Modules.baseRingToGlobalSections R 𝒳 (r₁ * r₂))
        = biprod.inr ≫
            ((A ⊞ B).globalSectionsSmul g₂ ≫ (A ⊞ B).globalSectionsSmul g₁) := by
            rw [map_mul, Scheme.Modules.globalSectionsSmul_mul]
      _ = (B.globalSectionsSmul g₂ ≫ biprod.inr) ≫
            (A ⊞ B).globalSectionsSmul g₁ := by
            rw [← Category.assoc, Scheme.Modules.globalSectionsSmul_naturality]
      _ = 0 := by rw [hr₂, Limits.zero_comp, Limits.zero_comp]

lemma isBaseTorsion_biproduct_eval {R : Type u} [CommRing R] [IsDomain R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] [HasFiniteBiproducts 𝒳.Modules] {ι : Type*} [Finite ι]
    (F : ι → 𝒳.Modules) (htF : ∀ i, IsBaseTorsion R 𝒳 (F i)) :
    IsBaseTorsion R 𝒳 (biproduct F) := by
  classical
  let _ := Fintype.ofFinite ι
  choose r hr0 hr using htF
  refine ⟨∏ i : ι, r i, Finset.prod_ne_zero_iff.mpr fun i _ ↦ hr0 i, ?_⟩
  apply biproduct.hom_ext'
  intro i
  rw [Limits.comp_zero]
  have hprod : ∏ j : ι, r j = (∏ j ∈ Finset.univ.erase i, r j) * r i := by
    rw [mul_comm]
    exact (Finset.mul_prod_erase Finset.univ r (Finset.mem_univ i)).symm
  let g₁ := Scheme.Modules.baseRingToGlobalSections R 𝒳 (r i)
  let g₂ := Scheme.Modules.baseRingToGlobalSections R 𝒳 (∏ j ∈ Finset.univ.erase i, r j)
  calc biproduct.ι F i ≫ (biproduct F).globalSectionsSmul
          (Scheme.Modules.baseRingToGlobalSections R 𝒳 (∏ j : ι, r j))
      = biproduct.ι F i ≫
          ((biproduct F).globalSectionsSmul g₁ ≫ (biproduct F).globalSectionsSmul g₂) := by
          rw [hprod, map_mul, Scheme.Modules.globalSectionsSmul_mul]
    _ = ((F i).globalSectionsSmul g₁ ≫ biproduct.ι F i) ≫
          (biproduct F).globalSectionsSmul g₂ := by
          rw [← Category.assoc, Scheme.Modules.globalSectionsSmul_naturality]
    _ = 0 := by rw [hr i, Limits.zero_comp, Limits.zero_comp]

lemma isCoherent_biproduct_eval {𝒳 : Scheme.{u}} [HasFiniteBiproducts 𝒳.Modules]
    {ι : Type*} [Finite ι] (F : ι → 𝒳.Modules) [∀ i, (F i).IsCoherent] :
    (biproduct F).IsCoherent :=
  (Scheme.Modules.isCoherent_apply _).mp
    ((Scheme.Modules.isCoherent 𝒳).prop_of_isLimit (biproduct.isLimit F) fun ⟨i⟩ ↦
      (Scheme.Modules.isCoherent_apply _).mpr (inferInstanceAs ((F i).IsCoherent)))

/-- `valSnapperSheaf` is additive on binary biproducts `A ⊞ B`. -/
theorem valSnapperSheaf_biprod (K : Type u) [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    (n : ℕ) (A B : 𝒳.Modules) [A.IsCoherent] [B.IsCoherent]
    (htA : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 A)
    (htB : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 B)
    (ℒs : Fin n → InvertibleSheaf 𝒳) :
    valSnapperSheaf K 𝒳 n (A ⊞ B) (isBaseTorsion_biprod_eval htA htB) ℒs =
      valSnapperSheaf K 𝒳 n A htA ℒs + valSnapperSheaf K 𝒳 n B htB ℒs := by
  let S : ShortComplex 𝒳.Modules := ShortComplex.mk (biprod.inl : A ⟶ A ⊞ B)
    (biprod.snd : A ⊞ B ⟶ B) biprod.inl_snd
  have hS : S.ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ inferInstance inferInstance
    refine ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι _ _
      (fun {T} k hk ↦ k ≫ biprod.fst)
      (fun {T} k hk ↦ by
        calc (k ≫ biprod.fst) ≫ biprod.inl
            = k ≫ (biprod.fst ≫ biprod.inl) := Category.assoc _ _ _
          _ = k ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) := by
              rw [Preadditive.comp_add, ← Category.assoc k biprod.snd, hk, Limits.zero_comp,
                add_zero]
          _ = k := by rw [biprod.total, Category.comp_id])
      (fun {T} k hk m hm ↦ by
        rw [← hm, Category.assoc, biprod.inl_fst, Category.comp_id]))
  exact valSnapperSheaf_add_of_shortExact K 𝒳 n hS htA htB ℒs

private lemma valSnapperSheaf_biproduct_fin (K : Type u) [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    [HasFiniteBiproducts 𝒳.Modules] (n : ℕ) :
    ∀ (m : ℕ) (F : Fin m → 𝒳.Modules) [∀ i, (F i).IsCoherent]
      (htF : ∀ i, IsBaseTorsion (NormedField.valuationSubring K) 𝒳 (F i))
      (ℒs : Fin n → InvertibleSheaf 𝒳),
      @valSnapperSheaf K _ _ 𝒳 _ _ _ n (biproduct F) (isCoherent_biproduct_eval F)
        (isBaseTorsion_biproduct_eval F htF) ℒs =
        ∑ i : Fin m, valSnapperSheaf K 𝒳 n (F i) (htF i) ℒs := by
  intro m
  induction m with
  | zero =>
    intro F _ htF ℒs
    have hz : IsZero (biproduct F) := by
      rw [Limits.IsZero.iff_id_eq_zero]
      apply biproduct.hom_ext
      intro i
      exact Fin.elim0 i
    rw [@valSnapperSheaf_isZero K _ _ 𝒳 _ _ _ n (biproduct F) (isCoherent_biproduct_eval F)
      hz (isBaseTorsion_biproduct_eval F htF) ℒs, Finset.univ_eq_empty, Finset.sum_empty]
  | succ m ih =>
    intro F _ htF ℒs
    let _ : (biproduct F).IsCoherent := isCoherent_biproduct_eval F
    let _ : (biproduct (fun j : Fin m ↦ F j.succ)).IsCoherent :=
      isCoherent_biproduct_eval (fun (j : Fin m) ↦ F j.succ)
    let e : biproduct F ≅ F 0 ⊞ biproduct (fun j : Fin m ↦ F j.succ) :=
      { hom := biprod.lift (biproduct.π F 0)
          (biproduct.lift fun (j : Fin m) ↦ biproduct.π F j.succ)
        inv := biproduct.lift
          (Fin.cases biprod.fst fun (j : Fin m) ↦
            biprod.snd ≫ biproduct.π (fun k : Fin m ↦ F k.succ) j)
        hom_inv_id := by
          apply biproduct.hom_ext
          intro i
          refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
        inv_hom_id := by
          apply biprod.hom_ext
          · simp
          · apply biproduct.hom_ext
            intro j
            simp }
    have hcongr := @valSnapperSheaf_congr_iso K _ _ 𝒳 _ _ _ n _ _
      (isCoherent_biproduct_eval F) inferInstance e (isBaseTorsion_biproduct_eval F htF)
      (isBaseTorsion_biprod_eval (htF 0) (isBaseTorsion_biproduct_eval _ fun j ↦ htF j.succ)) ℒs
    rw [hcongr, valSnapperSheaf_biprod K 𝒳 n (F 0) (biproduct fun j : Fin m ↦ F j.succ)
      (htF 0) (isBaseTorsion_biproduct_eval _ fun j ↦ htF j.succ) ℒs,
      ih (fun j ↦ F j.succ) (fun j ↦ htF j.succ) ℒs, Fin.sum_univ_succ]

/-- `valSnapperSheaf` is additive over finite biproducts `biproduct F`. -/
theorem valSnapperSheaf_biproduct (K : Type u) [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    [HasFiniteBiproducts 𝒳.Modules] (n : ℕ) {ι : Type*} [Fintype ι] (F : ι → 𝒳.Modules)
    [∀ i, (F i).IsCoherent]
    (htF : ∀ i, IsBaseTorsion (NormedField.valuationSubring K) 𝒳 (F i))
    (ℒs : Fin n → InvertibleSheaf 𝒳) :
    @valSnapperSheaf K _ _ 𝒳 _ _ _ n (biproduct F) (isCoherent_biproduct_eval F)
      (isBaseTorsion_biproduct_eval F htF) ℒs =
      ∑ i : ι, valSnapperSheaf K 𝒳 n (F i) (htF i) ℒs := by
  classical
  let ev := Fintype.equivFin ι
  let G : Fin (Fintype.card ι) → 𝒳.Modules := fun j ↦ F (ev.symm j)
  have hpi : ∀ {a b : ι} (hab : a = b),
      biproduct.π F a ≫ eqToHom (congrArg F hab) = biproduct.π F b := fun {a b} hab ↦ by
    subst hab; simp
  have hpiG : ∀ {a b : Fin (Fintype.card ι)} (hab : a = b),
      biproduct.π G a ≫ eqToHom (congrArg G hab) = biproduct.π G b := fun {a b} hab ↦ by
    subst hab; simp
  let e : biproduct F ≅ biproduct G :=
    { hom := biproduct.lift fun j ↦ biproduct.π F (ev.symm j)
      inv := biproduct.lift fun i ↦
        biproduct.π G (ev i) ≫ eqToHom (congrArg F (ev.symm_apply_apply i))
      hom_inv_id := by
        apply biproduct.hom_ext
        intro i
        rw [Category.assoc, biproduct.lift_π, ← Category.assoc, biproduct.lift_π,
          hpi (ev.symm_apply_apply i), Category.id_comp]
      inv_hom_id := by
        apply biproduct.hom_ext
        intro j
        rw [Category.assoc, biproduct.lift_π, biproduct.lift_π]
        have hg : G (ev (ev.symm j)) = G j := congrArg G (ev.apply_symm_apply j)
        calc biproduct.π G (ev (ev.symm j)) ≫
              eqToHom (congrArg F (ev.symm_apply_apply (ev.symm j)))
            = biproduct.π G (ev (ev.symm j)) ≫ eqToHom hg := rfl
          _ = biproduct.π G j := hpiG (ev.apply_symm_apply j)
          _ = 𝟙 _ ≫ biproduct.π G j := (Category.id_comp _).symm }
  have hcongr := @valSnapperSheaf_congr_iso K _ _ 𝒳 _ _ _ n _ _
    (isCoherent_biproduct_eval F) (isCoherent_biproduct_eval G) e
    (isBaseTorsion_biproduct_eval F htF)
    (isBaseTorsion_biproduct_eval G fun j ↦ htF (ev.symm j)) ℒs
  rw [hcongr,
    valSnapperSheaf_biproduct_fin K 𝒳 n (Fintype.card ι) G (fun j ↦ htF (ev.symm j)) ℒs]
  exact Equiv.sum_comp ev.symm fun i ↦ valSnapperSheaf K 𝒳 n (F i) (htF i) ℒs

/-- Splitting `valSnapperSheaf K 𝒳 d 𝒬` into the sum of components `𝒬_comp ξ` that map
injectively into `𝒬` with stalk isomorphism at `ξ` and zero stalk at every other `η ∈ M_top`. -/
lemma valSnapperSheaf_biproduct_split_core (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] (X 𝒳 : Scheme.{u})
    [X.Over (Spec (.of K))] [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    [HasFiniteBiproducts 𝒳.Modules]
    (𝒬 : 𝒳.Modules) [𝒬.IsCoherent]
    (ht𝒬 : IsBaseTorsion (NormedField.valuationSubring K) 𝒳 𝒬)
    (𝒬_comp : topSpecialFiberPoints K X 𝒳 h𝒳 → 𝒳.Modules)
    [∀ ξ, (𝒬_comp ξ).IsCoherent]
    (ht_comp : ∀ ξ, IsBaseTorsion (NormedField.valuationSubring K) 𝒳 (𝒬_comp ξ))
    (φ : ∀ ξ, 𝒬_comp ξ ⟶ 𝒬) [∀ ξ, Mono (φ ξ)]
    (him_zero : ∀ ξ η : topSpecialFiberPoints K X 𝒳 h𝒳, η ≠ ξ →
      stalkMapLinear η.1 (φ ξ) = 0)
    (him_surj : ∀ η : topSpecialFiberPoints K X 𝒳 h𝒳,
      Function.Surjective (stalkMapLinear η.1 (φ η)))
    (ℒs : Fin (X.varietyDim K) → InvertibleSheaf 𝒳) :
    valSnapperSheaf K 𝒳 (X.varietyDim K) 𝒬 ht𝒬 ℒs =
      ∑ ξ : topSpecialFiberPoints K X 𝒳 h𝒳,
        valSnapperSheaf K 𝒳 (X.varietyDim K) (𝒬_comp ξ) (ht_comp ξ) ℒs := by
  classical
  let R := NormedField.valuationSubring K
  let _ : 𝒳.IsOkaCoherent := isOkaCoherent_of_isProjective_flat (R := R)
  let _ : (biproduct 𝒬_comp).IsCoherent := isCoherent_biproduct_eval 𝒬_comp
  let Φ : biproduct 𝒬_comp ⟶ 𝒬 := biproduct.desc φ
  have ht_sum := isBaseTorsion_biproduct_eval 𝒬_comp ht_comp
  have hcomp_sub : ∀ ξ η : topSpecialFiberPoints K X 𝒳 h𝒳, η ≠ ξ →
      Subsingleton ((𝒬_comp ξ).presheaf.stalk η.1) := by
    intro ξ η hne
    have hinj := stalkMapLinear_injective_of_mono η.1 (φ ξ)
    have hz := him_zero ξ η hne
    refine ⟨fun a b ↦ hinj ?_⟩
    rw [hz, LinearMap.zero_apply, LinearMap.zero_apply]
  have hΦ_bij : ∀ η : topSpecialFiberPoints K X 𝒳 h𝒳,
      Function.Bijective (stalkMapLinear η.1 Φ) := by
    intro η
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro z hz
      have htotal : z = ∑ ξ : topSpecialFiberPoints K X 𝒳 h𝒳,
          stalkMapLinear η.1 (biproduct.ι 𝒬_comp ξ)
            (stalkMapLinear η.1 (biproduct.π 𝒬_comp ξ) z) := by
        calc z = stalkMapLinear η.1 (𝟙 (biproduct 𝒬_comp)) z := by
                rw [stalkMapLinear_id]; rfl
          _ = stalkMapLinear η.1
                (∑ ξ, biproduct.π 𝒬_comp ξ ≫ biproduct.ι 𝒬_comp ξ) z := by
                rw [biproduct.total]
          _ = ∑ ξ, stalkMapLinear η.1
                (biproduct.π 𝒬_comp ξ ≫ biproduct.ι 𝒬_comp ξ) z := by
                rw [stalkMapLinear_sum, LinearMap.sum_apply]
          _ = ∑ ξ, stalkMapLinear η.1 (biproduct.ι 𝒬_comp ξ)
                (stalkMapLinear η.1 (biproduct.π 𝒬_comp ξ) z) := by
                refine Finset.sum_congr rfl fun ξ _ ↦ ?_
                rw [← stalkMapLinear_comp]; rfl
      have hπ_zero : ∀ ξ : topSpecialFiberPoints K X 𝒳 h𝒳,
          stalkMapLinear η.1 (biproduct.π 𝒬_comp ξ) z = 0 := by
        intro ξ
        by_cases hξη : ξ = η
        · subst hξη
          have hcomp : stalkMapLinear ξ.1 Φ z =
              stalkMapLinear ξ.1 (φ ξ) (stalkMapLinear ξ.1 (biproduct.π 𝒬_comp ξ) z) := by
            conv_lhs => rw [htotal]
            rw [map_sum, Finset.sum_eq_single ξ]
            · change (stalkMapLinear ξ.1 Φ).comp
                  (stalkMapLinear ξ.1 (biproduct.ι 𝒬_comp ξ)) _ = _
              rw [stalkMapLinear_comp, biproduct.ι_desc]
            · intro ζ _ hζξ
              have _ := hcomp_sub ζ ξ (Ne.symm hζξ)
              rw [Subsingleton.elim (stalkMapLinear ξ.1 (biproduct.π 𝒬_comp ζ) z) 0,
                map_zero, map_zero]
            · intro hm; exact absurd (Finset.mem_univ ξ) hm
          have him_inj := stalkMapLinear_injective_of_mono ξ.1 (φ ξ)
          exact him_inj (by rw [← hcomp, hz, map_zero])
        · have _ := hcomp_sub ξ η (Ne.symm hξη)
          exact Subsingleton.elim _ _
      rw [htotal]
      exact Finset.sum_eq_zero fun ξ _ ↦ by rw [hπ_zero ξ, map_zero]
    · intro q
      obtain ⟨w, hw⟩ := him_surj η q
      refine ⟨stalkMapLinear η.1 (biproduct.ι 𝒬_comp η) w, ?_⟩
      change (stalkMapLinear η.1 Φ).comp (stalkMapLinear η.1 (biproduct.ι 𝒬_comp η)) w = q
      rw [stalkMapLinear_comp, biproduct.ι_desc]
      exact hw
  have hker_dim : topologicalKrullDim (specialFiberSupport R (kernel Φ) :
      Set (specialFiber R 𝒳)) < (X.varietyDim K : WithBot ℕ∞) := by
    refine topologicalKrullDim_lt_of_miss_topSpecialFiberPoints h𝒳 _ fun z hz hm ↦ ?_
    let η : topSpecialFiberPoints K X 𝒳 h𝒳 := ⟨specialFiberFst R 𝒳 z, hm⟩
    have hinj_ι := stalkMapLinear_injective_of_mono η.1 (kernel.ι Φ)
    have hcomp_k : stalkMapLinear η.1 Φ ∘ₗ stalkMapLinear η.1 (kernel.ι Φ) = 0 := by
      rw [stalkMapLinear_comp, kernel.condition, stalkMapLinear_zero]
    have hzero_ι : ∀ a, stalkMapLinear η.1 (kernel.ι Φ) a = 0 := fun a ↦
      (hΦ_bij η).1 (by
        have h1 : (stalkMapLinear η.1 Φ ∘ₗ stalkMapLinear η.1 (kernel.ι Φ)) a = 0 := by
          rw [hcomp_k, LinearMap.zero_apply]
        exact h1.trans (map_zero _).symm)
    have hsub : Subsingleton ((kernel Φ).presheaf.stalk η.1) :=
      ⟨fun a b ↦ hinj_ι ((hzero_ι a).trans (hzero_ι b).symm)⟩
    exact not_nontrivial_iff_subsingleton.mpr hsub hz
  have hcok_dim : topologicalKrullDim (specialFiberSupport R (cokernel Φ) :
      Set (specialFiber R 𝒳)) < (X.varietyDim K : WithBot ℕ∞) := by
    refine topologicalKrullDim_lt_of_miss_topSpecialFiberPoints h𝒳 _ fun z hz hm ↦ ?_
    let η : topSpecialFiberPoints K X 𝒳 h𝒳 := ⟨specialFiberFst R 𝒳 z, hm⟩
    have hsurj_π : Function.Surjective (stalkMapLinear η.1 (cokernel.π Φ)) :=
      stalkMapLinear_surjective_of_epi_of_isAffine (cokernel.π Φ) η.1
    have hcomp_c : stalkMapLinear η.1 (cokernel.π Φ) ∘ₗ stalkMapLinear η.1 Φ = 0 := by
      rw [stalkMapLinear_comp, cokernel.condition, stalkMapLinear_zero]
    have hsub : Subsingleton ((cokernel Φ).presheaf.stalk η.1) := by
      refine ⟨fun a b ↦ ?_⟩
      suffices h0 : ∀ c : (cokernel Φ).presheaf.stalk η.1, c = 0 from (h0 a).trans (h0 b).symm
      intro c; obtain ⟨w, rfl⟩ := hsurj_π c; obtain ⟨u, rfl⟩ := (hΦ_bij η).2 w
      change (stalkMapLinear η.1 (cokernel.π Φ) ∘ₗ stalkMapLinear η.1 Φ) u = 0
      rw [hcomp_c, LinearMap.zero_apply]
    exact not_nontrivial_iff_subsingleton.mpr hsub hz
  have hcongr := valSnapperSheaf_congr_of_support_dim_lt K 𝒳 (X.varietyDim K) Φ
    ht_sum ht𝒬 hker_dim hcok_dim ℒs
  rw [← hcongr]
  exact valSnapperSheaf_biproduct K 𝒳 (X.varietyDim K) 𝒬_comp ht_comp ℒs

/-- Splitting `valSnapperSheaf K 𝒳 d 𝒬` of `𝒬 = 𝒪_𝒳 / π 𝒪_𝒳` into the sum over
`topSpecialFiberPoints` of its localized image components `Abelian.image (multSectionMor ...)`. -/
theorem valSnapperSheaf_quotient_eq_sum_topSpecialFiberPoints (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] (X 𝒳 : Scheme.{u})
    [X.Over (Spec (.of K))] [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    {π : NormedField.valuationSubring K} (hπ0 : π ≠ 0)
    (M : topSpecialFiberPoints K X 𝒳 h𝒳 → InvertibleSheaf 𝒳)
    (F : ∀ ξ : topSpecialFiberPoints K X 𝒳 h𝒳, Γ((M ξ).obj, ⊤))
    (hξ_nv : ∀ ξ : topSpecialFiberPoints K X 𝒳 h𝒳,
      ξ.1 ∈ (M ξ).obj.nonvanishingLocus (F ξ))
    (hη_zero : ∀ ξ η : topSpecialFiberPoints K X 𝒳 h𝒳, η ≠ ξ →
      stalkMapLinear η.1 (multSectionMor (M ξ) (F ξ)
        (cokernel ((InvertibleSheaf.trivial 𝒳).obj.globalSectionsSmul
          (Scheme.Modules.baseRingToGlobalSections
            (NormedField.valuationSubring K) 𝒳 π)))) = 0)
    (ℒs : Fin (X.varietyDim K) → InvertibleSheaf 𝒳) :
    let R := NormedField.valuationSubring K
    let fπ := (InvertibleSheaf.trivial 𝒳).obj.globalSectionsSmul
      (Scheme.Modules.baseRingToGlobalSections R 𝒳 π)
    let 𝒬 := cokernel fπ
    let _ : Flat (𝒳 ↘ Spec (.of R)) := h𝒳.flat_model
    let _ : 𝒳.IsOkaCoherent := isOkaCoherent_of_isProjective_flat (R := R)
    let _ : (InvertibleSheaf.trivial 𝒳).obj.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation
        (M := (InvertibleSheaf.trivial 𝒳).obj)
    let _ : 𝒬.IsCoherent := inferInstance
    let ht𝒬 : IsBaseTorsion R 𝒳 𝒬 := ⟨π, hπ0, by
      rw [← cancel_epi (cokernel.π fπ), ← Scheme.Modules.globalSectionsSmul_naturality,
        cokernel.condition, Limits.comp_zero]⟩
    have hcomp_coh : ∀ ξ : topSpecialFiberPoints K X 𝒳 h𝒳,
        (Abelian.image (multSectionMor (M ξ) (F ξ) 𝒬)).IsCoherent := fun ξ ↦ by
      have _ : (M ξ).obj.IsFinitePresentation :=
        TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := (M ξ).obj)
      have _ : (InvertibleSheaf.dual (M ξ)).obj.IsFinitePresentation :=
        TauCeti.SheafOfModules.IsInvertible.isFinitePresentation
          (M := (InvertibleSheaf.dual (M ξ)).obj)
      have _ : ((InvertibleSheaf.dual (M ξ)).obj ⊗ 𝒬).IsCoherent := inferInstance
      exact isCoherent_image_eval _
    valSnapperSheaf K 𝒳 (X.varietyDim K) 𝒬 ht𝒬 ℒs =
      ∑ ξ : topSpecialFiberPoints K X 𝒳 h𝒳,
        @valSnapperSheaf K _ _ 𝒳 _ _ _ (X.varietyDim K)
          (Abelian.image (multSectionMor (M ξ) (F ξ) 𝒬)) (hcomp_coh ξ)
          (isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht𝒬) ℒs := by
  intro R fπ 𝒬 _ _ _ _ ht𝒬 hcomp_coh
  let _ : HasFiniteBiproducts 𝒳.Modules := .of_hasFiniteProducts
  let _ : ∀ ξ, (Abelian.image (multSectionMor (M ξ) (F ξ) 𝒬)).IsCoherent := hcomp_coh
  let 𝒬_comp : topSpecialFiberPoints K X 𝒳 h𝒳 → 𝒳.Modules := fun ξ ↦
    Abelian.image (multSectionMor (M ξ) (F ξ) 𝒬)
  let ht_comp : ∀ ξ, IsBaseTorsion R 𝒳 (𝒬_comp ξ) := fun ξ ↦
    isBaseTorsion_sub_mono_eval (Abelian.image.ι _) ht𝒬
  have him_zero : ∀ ξ η : topSpecialFiberPoints K X 𝒳 h𝒳, η ≠ ξ →
      stalkMapLinear η.1 (Abelian.image.ι (multSectionMor (M ξ) (F ξ) 𝒬)) = 0 := by
    intro ξ η hne
    have _ : (M ξ).obj.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := (M ξ).obj)
    have _ : (InvertibleSheaf.dual (M ξ)).obj.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation
        (M := (InvertibleSheaf.dual (M ξ)).obj)
    have _ : ((InvertibleSheaf.dual (M ξ)).obj ⊗ 𝒬).IsCoherent := inferInstance
    have hsurj : Function.Surjective
        (stalkMapLinear η.1 (Abelian.factorThruImage (multSectionMor (M ξ) (F ξ) 𝒬))) :=
      stalkMapLinear_surjective_of_epi_of_isAffine _ η.1
    ext w
    obtain ⟨u, rfl⟩ := hsurj w
    change (stalkMapLinear η.1 (Abelian.image.ι _)).comp
      (stalkMapLinear η.1 (Abelian.factorThruImage _)) u = 0
    rw [stalkMapLinear_comp, Abelian.image.fac, hη_zero ξ η hne]
    rfl
  have him_surj : ∀ η : topSpecialFiberPoints K X 𝒳 h𝒳,
      Function.Surjective (stalkMapLinear η.1
        (Abelian.image.ι (multSectionMor (M η) (F η) 𝒬))) := by
    intro η
    have _ : (M η).obj.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := (M η).obj)
    have _ : (InvertibleSheaf.dual (M η)).obj.IsFinitePresentation :=
      TauCeti.SheafOfModules.IsInvertible.isFinitePresentation
        (M := (InvertibleSheaf.dual (M η)).obj)
    have _ : ((InvertibleSheaf.dual (M η)).obj ⊗ 𝒬).IsCoherent := inferInstance
    have hsub := (supportSet_kernel_cokernel_multSectionMor_subset (M η) (F η) 𝒬).2
    have hnot : η.1 ∉ supportSet (cokernel (multSectionMor (M η) (F η) 𝒬)) := fun hm ↦
      (hsub hm).2 (hξ_nv η)
    exact stalkMapLinear_image_surj_of_not_mem_cokernel η.1
      (multSectionMor (M η) (F η) 𝒬) hnot
  exact valSnapperSheaf_biproduct_split_core K X 𝒳 h𝒳 𝒬 ht𝒬 𝒬_comp ht_comp
    (fun ξ ↦ Abelian.image.ι (multSectionMor (M ξ) (F ξ) 𝒬)) him_zero him_surj ℒs

end BiproductSplitting

end AlgebraicGeometry.ValLocalizationEval
