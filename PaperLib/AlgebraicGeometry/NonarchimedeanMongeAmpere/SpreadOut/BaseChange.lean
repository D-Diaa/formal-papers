module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.SubringGluing

/-!
# Base-Change Pullback Square for Glued Spread-Out Models

Identifies an integral `K`-scheme `X` covered by affine opens `U i` as the pullback
`G.glued ×_{Spec R} Spec K` of a glued subring model `G : SubringGlueInput X.functionField`
whenever each affine chart satisfies the `R`-coefficient kernel-generation condition.

## Main declarations

- `AlgebraicGeometry.SpreadOut.spreadOut_baseChange_isPullback`: base-change pullback square
  identifying `X` with `G.glued ×_{Spec R} Spec K`.
-/

@[expose] public section

universe u

open CategoryTheory Limits TopologicalSpace Opposite
open scoped TensorProduct

namespace AlgebraicGeometry

namespace SpreadOut

section BaseChange

private lemma le_preimage_top {X Y : Scheme.{u}} (f : X ⟶ Y) (V : X.Opens) :
    V ≤ f ⁻¹ᵁ ⊤ := le_top

/-- Given an integral `Spec K`-scheme `X` covered by nonempty affine opens `U : G.J → X.Opens`
with nonempty affine pairwise intersections, a subring `R : Subring K`, gluing data
`G : SubringGlueInput X.functionField` with `eRF : R ≃+* G.R` compatible with
`algebraMap K X.functionField`, and identifications `Γ(X, U i) ≃+* A i` compatible with the
function-field germs, the basic-open covers `G.T i j`, and tensor isomorphisms
`(G.A i ⊗[R] K) ≃+* A i`, there exists a morphism `g : X ⟶ G.glued` fitting into a pullback
square `IsPullback g (X ↘ Spec (.of K)) (G.toSpecR ≫ Spec.map eRF.toCommRingCatIso.hom)
(Spec.map (CommRingCat.ofHom R.subtype))`. -/
lemma spreadOut_baseChange_isPullback {K : Type u} [Field K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [IsIntegral X]
    [Algebra K X.functionField]
    (hU_alg_compat : ∀ (V : X.Opens) [Nonempty V],
      (X.germToFunctionField V).hom.comp
        (((Scheme.ΓSpecIso (.of K)).inv ≫
          (X ↘ Spec (.of K)).appLE ⊤ V le_top).hom) =
        algebraMap K X.functionField)
    (R : Subring K) (G : SubringGlueInput X.functionField)
    (eRF : R ≃+* G.R) (heRF : ∀ c : R, (eRF c : X.functionField) = algebraMap K X.functionField c.1)
    (U : G.J → X.Opens) (hU_aff : ∀ i, IsAffineOpen (U i)) (hU_ne : ∀ i, Nonempty (U i))
    (hUij_aff : ∀ i j, IsAffineOpen (U i ⊓ U j))
    (hUij_ne : ∀ i j, Nonempty (U i ⊓ U j : X.Opens))
    (hU_cov : ⨆ i, U i = ⊤)
    (A : G.J → Subalgebra K X.functionField)
    (hU_ringEquiv : ∀ i, Γ(X, U i) ≃+* A i)
    (hU_ringEquiv_val : ∀ (i : G.J) (a : Γ(X, U i)),
      have _ : Nonempty (U i) := hU_ne i
      (hU_ringEquiv i a : X.functionField) = X.germToFunctionField (U i) a)
    (hA₀_le_A : ∀ i, G.A i ≤ (A i).toSubring)
    (hT_cov : ∀ i j : G.J, U i ⊓ U j =
      ⨆ f ∈ G.T i j, X.basicOpen ((hU_ringEquiv i).symm ⟨f.1, hA₀_le_A i f.2⟩))
    (hAlgIso : ∀ i : G.J,
      let _ : Algebra R (G.A i) :=
        ((Subring.inclusion (G.hRA i)).comp eRF.toRingHom).toAlgebra
      let _ : Algebra R K := R.subtype.toAlgebra
      ∃ eAlg : (G.A i ⊗[R] K) ≃+* A i,
        ∀ (a : G.A i) (k : K), eAlg (a ⊗ₜ[R] k) = k • ⟨a.1, hA₀_le_A i a.2⟩) :
    ∃ g : X ⟶ G.glued,
      IsPullback g (X ↘ Spec (.of K))
        (G.toSpecR ≫ Spec.map eRF.toCommRingCatIso.hom)
        (Spec.map (CommRingCat.ofHom R.subtype)) := by
  let F := X.functionField
  let X₀ : Scheme.{u} := G.glued
  have _ : ∀ i : G.J, IsOpenImmersion (G.glueData.ι i) := fun i ↦ G.glueData.ι_isOpenImmersion i
  let fR : X₀ ⟶ Spec (.of R) := G.toSpecR ≫ Spec.map eRF.toCommRingCatIso.hom
  have hfR_sep : IsSeparated fR := by
    have _ : IsSeparated G.toSpecR := G.isSeparated_toSpecR
    infer_instance
  have _ : X₀.IsSeparated := ⟨by
    have h : terminal.from X₀ = fR ≫ terminal.from (Spec (.of R)) := Subsingleton.elim _ _
    rw [h]; infer_instance⟩
  let iA : ∀ i : G.J, G.A i →+* A i := fun i ↦ Subring.inclusion (hA₀_le_A i)
  let gChart : ∀ i : G.J, (U i).toScheme ⟶ Spec (.of (G.A i)) := fun i ↦
    (hU_aff i).isoSpec.hom ≫
      Spec.map (hU_ringEquiv i).symm.toCommRingCatIso.hom ≫
      Spec.map (CommRingCat.ofHom (iA i))
  let gLocal : ∀ i : G.J, (U i).toScheme ⟶ X₀ := fun i ↦ gChart i ≫ G.glueData.ι i
  let 𝒰X : X.OpenCover := X.openCoverOfIsOpenCover U hU_cov
  have hg_compat : ∀ i j : G.J,
      pullback.fst (𝒰X.f i) (𝒰X.f j) ≫ gLocal i =
        pullback.snd (𝒰X.f i) (𝒰X.f j) ≫ gLocal j := by
    intro i j
    have _ : Nonempty (U i) := hU_ne i
    have _ : Nonempty (U j) := hU_ne j
    have _ : Nonempty (U i ⊓ U j : X.Opens) := hUij_ne i j
    have hpb_inf : IsPullback (X.homOfLE (inf_le_left : U i ⊓ U j ≤ U i))
        (X.homOfLE (inf_le_right : U i ⊓ U j ≤ U j)) (U i).ι (U j).ι :=
      isPullback_opens_inf (U i) (U j)
    dsimp only [𝒰X, Scheme.openCoverOfIsOpenCover]
    rw [← cancel_epi hpb_inf.isoPullback.hom]
    rw [IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc]
    let ηij : Spec (.of F) ⟶ (U i ⊓ U j : X.Opens).toScheme :=
      Spec.map (X.germToFunctionField (U i ⊓ U j : X.Opens)) ≫ (hUij_aff i j).isoSpec.inv
    have hη_chart : ∀ (k : G.J) (hle : U i ⊓ U j ≤ U k),
        ηij ≫ X.homOfLE hle ≫ gChart k = Spec.map (CommRingCat.ofHom (G.A k).subtype) := by
      intro k hle
      have _ : Nonempty (U k) := hU_ne k
      have hspec : ηij ≫ X.homOfLE hle ≫ (hU_aff k).isoSpec.hom =
          Spec.map (X.germToFunctionField (U k)) := by
        dsimp only [ηij]
        rw [Category.assoc]
        have hnat : (hUij_aff i j).isoSpec.inv ≫ X.homOfLE hle ≫ (hU_aff k).isoSpec.hom =
            Spec.map (X.presheaf.map (homOfLE hle).op) := by
          rw [Iso.inv_comp_eq, ← cancel_mono (hU_aff k).fromSpec, Category.assoc,
            (hU_aff k).isoSpec_hom_fromSpec, Scheme.homOfLE_ι, Category.assoc,
            (hU_aff k).map_fromSpec (hUij_aff i j) (homOfLE hle).op,
            (hUij_aff i j).isoSpec_hom_fromSpec]
        rw [hnat, ← Spec.map_comp, TopCat.Presheaf.germ_res]
      dsimp only [gChart]
      rw [← Category.assoc, ← Category.assoc, Category.assoc ηij, hspec]
      simp only [Category.assoc, ← Spec.map_comp]
      congr 1
      ext a
      change X.germToFunctionField (U k) ((hU_ringEquiv k).symm (iA k a)) = (a : F)
      rw [← hU_ringEquiv_val k]
      exact congrArg Subtype.val ((hU_ringEquiv k).apply_symm_apply (iA k a))
    have hη_eq : ηij ≫ X.homOfLE inf_le_left ≫ gLocal i =
        ηij ≫ X.homOfLE inf_le_right ≫ gLocal j := by
      dsimp only [gLocal]
      rw [← Category.assoc (X.homOfLE inf_le_left), ← Category.assoc ηij, hη_chart i inf_le_left,
        ← Category.assoc (X.homOfLE inf_le_right), ← Category.assoc ηij, hη_chart j inf_le_right]
      let ηF2 : Spec (.of F) ⟶ Spec (.of (G.A i ⊔ G.A j : Subring F)) :=
        Spec.map (CommRingCat.ofHom (G.A i ⊔ G.A j : Subring F).subtype)
      have hL : ηF2 ≫ G.fMap i j = Spec.map (CommRingCat.ofHom (G.A i).subtype) :=
        G.spec_subtype_comp_fMap i j
      have hR : ηF2 ≫ G.tMap i j ≫ G.fMap j i = Spec.map (CommRingCat.ofHom (G.A j).subtype) := by
        rw [← Category.assoc, G.spec_subtype_comp_tMap i j, G.spec_subtype_comp_fMap j i]
      rw [← hL, ← hR, Category.assoc, Category.assoc]
      exact congrArg (ηF2 ≫ ·) (G.glueData.glue_condition i j).symm
    have _ : IsDominant ηij := by
      refine ⟨fun x ↦ mem_closure_iff.mpr fun W hW hxW ↦ ?_⟩
      have hgen := genericPoint_spec (U i ⊓ U j : X.Opens).toScheme
      have hmem : genericPoint (U i ⊓ U j : X.Opens).toScheme ∈ W :=
        (hgen.mem_open_set_iff hW).mpr ⟨x, trivial, hxW⟩
      let botF : Spec (.of F) := (⊥ : PrimeSpectrum F)
      refine ⟨_, hmem, ⟨botF, ?_⟩⟩
      apply (hUij_aff i j).isoSpec.hom.isOpenEmbedding.injective
      have h1 : (hUij_aff i j).isoSpec.hom (ηij botF) =
          (⊥ : PrimeSpectrum Γ(X, U i ⊓ U j)) := by
        rw [← Scheme.Hom.comp_apply]
        have hc : ηij ≫ (hUij_aff i j).isoSpec.hom =
            Spec.map (X.germToFunctionField (U i ⊓ U j : X.Opens)) := by
          dsimp only [ηij]; rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rw [hc]
        refine PrimeSpectrum.ext (Ideal.ext fun a ↦ ?_)
        change X.germToFunctionField (U i ⊓ U j : X.Opens) a = 0 ↔ a = 0
        exact ⟨fun h0 ↦ X.germToFunctionField_injective (U i ⊓ U j : X.Opens)
            (h0.trans (map_zero _).symm),
          fun h0 ↦ by rw [h0, map_zero]⟩
      have h2 : (hUij_aff i j).isoSpec.hom (genericPoint (U i ⊓ U j : X.Opens).toScheme) =
          (⊥ : PrimeSpectrum Γ(X, U i ⊓ U j)) := by
        rw [genericPoint_eq_of_isOpenImmersion (hUij_aff i j).isoSpec.hom,
          genericPoint_eq_bot_of_affine]
      exact h1.trans h2.symm
    have _ : IsReduced (U i ⊓ U j : X.Opens).toScheme :=
      isReduced_of_isOpenImmersion (U i ⊓ U j).ι
    exact AlgebraicGeometry.ext_of_isDominant ηij hη_eq
  let g : X ⟶ X₀ := 𝒰X.glueMorphisms gLocal hg_compat
  have hg_chart : ∀ i : G.J, (U i).ι ≫ g = gChart i ≫ G.glueData.ι i :=
    fun i ↦ 𝒰X.ι_glueMorphisms gLocal hg_compat i
  have hg_comm : g ≫ fR = (X ↘ Spec (.of K)) ≫ Spec.map (CommRingCat.ofHom R.subtype) := by
    refine 𝒰X.hom_ext _ _ fun i ↦ ?_
    dsimp only [𝒰X, Scheme.openCoverOfIsOpenCover]
    rw [← Category.assoc, hg_chart i, Category.assoc]
    dsimp only [fR]
    rw [← Category.assoc (G.glueData.ι i), G.ι_toSpecR i]
    have _ : Nonempty (U i) := hU_ne i
    have h1 : (U i).ι ≫ (X ↘ Spec (.of K)) =
        (hU_aff i).isoSpec.hom ≫
          Spec.map ((Scheme.ΓSpecIso (.of K)).inv ≫
            (X ↘ Spec (.of K)).appLE ⊤ (U i) (le_preimage_top _ _)) := by
      rw [← (hU_aff i).isoSpec_hom_fromSpec, Category.assoc]
      congr 1
      rw [← (isAffineOpen_top (Spec (.of K))).SpecMap_appLE_fromSpec (X ↘ Spec (.of K))
        (hU_aff i) (le_preimage_top _ _), IsAffineOpen.fromSpec_top,
        Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
    rw [← Category.assoc ((U i).ι), h1, Category.assoc]
    dsimp only [gChart]
    simp only [Category.assoc, ← Spec.map_comp]
    congr 2
    ext c
    apply (hU_ringEquiv i).injective
    apply Subtype.ext
    have hL' : (hU_ringEquiv i ((hU_ringEquiv i).symm
        ⟨(eRF c : F), hA₀_le_A i (G.hRA i (eRF c).2)⟩) : F) = algebraMap K F c.1 := by
      rw [congrArg Subtype.val ((hU_ringEquiv i).apply_symm_apply _)]
      exact heRF c
    have hR' : (hU_ringEquiv i (((Scheme.ΓSpecIso (.of K)).inv ≫
        (X ↘ Spec (.of K)).appLE ⊤ (U i) (le_preimage_top _ _)) c.1) : F) =
        algebraMap K F c.1 := by
      rw [hU_ringEquiv_val i]
      exact congrFun (congrArg DFunLike.coe (hU_alg_compat (U i))) c.1
    exact hL'.trans hR'.symm
  have hg_pre : ∀ i : G.J, g ⁻¹ᵁ (G.glueData.ι i).opensRange = U i := by
    intro i
    apply le_antisymm
    · intro x hx
      obtain ⟨j, hxj⟩ := Opens.mem_iSup.mp (hU_cov ▸ (Opens.mem_top x : x ∈ (⊤ : X.Opens)))
      have hxg : g x = G.glueData.ι j (gChart j ⟨x, hxj⟩) :=
        congrFun (congrArg (fun φ : (U j).toScheme ⟶ X₀ ↦ (φ : _ → _)) (hg_chart j)) ⟨x, hxj⟩
      obtain ⟨y, hy⟩ := hx
      have hrel : G.glueData.ι j (gChart j ⟨x, hxj⟩) = G.glueData.ι i y := hxg.symm.trans hy.symm
      rw [G.glueData.ι_eq_iff] at hrel
      obtain ⟨z, hz1, _⟩ := hrel
      have hmem_f : gChart j ⟨x, hxj⟩ ∈ (G.fMap j i).opensRange := ⟨z, hz1⟩
      rw [G.fMap_opensRange j i] at hmem_f
      obtain ⟨f0, hf0⟩ := Opens.mem_iSup.mp hmem_f
      obtain ⟨hf0T, hxf0⟩ := Opens.mem_iSup.mp hf0
      have hxb : x ∈ X.basicOpen ((hU_ringEquiv j).symm ⟨f0.1, hA₀_le_A j f0.2⟩) := by
        have hnot : (hU_ringEquiv j).symm ⟨f0.1, hA₀_le_A j f0.2⟩ ∉
            ((hU_aff j).isoSpec.hom ⟨x, hxj⟩).asIdeal := by
          intro hmem
          apply hxf0
          change (iA j f0) ∈
            (PrimeSpectrum.comap (hU_ringEquiv j).symm.toRingHom
              ((hU_aff j).isoSpec.hom ⟨x, hxj⟩)).asIdeal
          exact hmem
        rw [← (hU_aff j).fromSpec_image_basicOpen]
        refine ⟨(hU_aff j).isoSpec.hom ⟨x, hxj⟩, hnot, ?_⟩
        exact congrFun (congrArg (fun φ : (U j).toScheme ⟶ X ↦ (φ : _ → _))
          (hU_aff j).isoSpec_hom_fromSpec) ⟨x, hxj⟩
      have hcov_ji : x ∈ U j ⊓ U i := by
        rw [hT_cov j i]
        exact Opens.mem_iSup.mpr ⟨f0, Opens.mem_iSup.mpr ⟨hf0T, hxb⟩⟩
      exact hcov_ji.2
    · intro x hxi
      refine ⟨gChart i ⟨x, hxi⟩, ?_⟩
      exact (congrFun (congrArg (fun φ : (U i).toScheme ⟶ X₀ ↦ (φ : _ → _))
        (hg_chart i)) ⟨x, hxi⟩).symm
  let α : Spec (.of K) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom R.subtype)
  let φ : X ⟶ pullback fR α := pullback.lift g (X ↘ Spec (.of K)) hg_comm
  have hcov_pb : (⨆ i : G.J, pullback.fst fR α ⁻¹ᵁ (G.glueData.ι i).opensRange) = ⊤ := by
    rw [eq_top_iff]
    intro p _
    obtain ⟨i, y, hy⟩ := G.glueData.ι_jointly_surjective (pullback.fst fR α p)
    exact Opens.mem_iSup.mpr ⟨i, ⟨y, hy⟩⟩
  have hφ_iso : IsIso φ := by
    rw [← MorphismProperty.isomorphisms.iff,
      IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := .isomorphisms Scheme) _ hcov_pb]
    intro i
    let Wi : (pullback fR α).Opens := pullback.fst fR α ⁻¹ᵁ (G.glueData.ι i).opensRange
    have hpre_Wi : φ ⁻¹ᵁ Wi = U i := by
      dsimp only [Wi, φ]
      rw [← Scheme.Hom.comp_preimage, pullback.lift_fst, hg_pre i]
    let iR_A₀ : R →+* G.A i := (Subring.inclusion (G.hRA i)).comp eRF.toRingHom
    let _ : Algebra R (G.A i) := iR_A₀.toAlgebra
    let _ : Algebra R K := R.subtype.toAlgebra
    have hι_fR : G.glueData.ι i ≫ fR =
        Spec.map (CommRingCat.ofHom (algebraMap R (G.A i))) := by
      dsimp only [fR]
      rw [← Category.assoc, G.ι_toSpecR i, ← Spec.map_comp]
      rfl
    have hα : α = Spec.map (CommRingCat.ofHom (algebraMap R K)) := rfl
    let toWi_amb : pullback (G.glueData.ι i ≫ fR) α ⟶ pullback fR α :=
      pullback.lift (pullback.fst _ _ ≫ G.glueData.ι i) (pullback.snd _ _)
        (by rw [Category.assoc, pullback.condition])
    have hsq_Wi : IsPullback (pullback.fst (G.glueData.ι i ≫ fR) α) toWi_amb
        (G.glueData.ι i) (pullback.fst fR α) :=
      IsPullback.of_bot (t := IsPullback.of_hasPullback fR α)
        (by simpa [toWi_amb] using IsPullback.of_hasPullback (G.glueData.ι i ≫ fR) α)
        (pullback.lift_fst _ _ _).symm
    have _ : IsOpenImmersion toWi_amb := MorphismProperty.of_isPullback hsq_Wi inferInstance
    have hrange_toWi : Set.range toWi_amb = Set.range Wi.ι := by
      rw [Scheme.Opens.range_ι]
      ext p
      constructor
      · rintro ⟨q, rfl⟩
        refine ⟨(pullback.fst (G.glueData.ι i ≫ fR) α) q, ?_⟩
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
        dsimp only [toWi_amb]
        rw [pullback.lift_fst]
      · rintro ⟨y, hy⟩
        obtain ⟨q, _, hq2⟩ := Scheme.Pullback.exists_preimage_pullback y p hy
        have h1 : toWi_amb = hsq_Wi.isoPullback.hom ≫
            pullback.snd (G.glueData.ι i) (pullback.fst fR α) :=
          (IsPullback.isoPullback_hom_snd hsq_Wi).symm
        rw [h1]
        exact ⟨hsq_Wi.isoPullback.inv q, by
          rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc]; exact hq2⟩
    let eWi_pb : Wi.toScheme ≅ pullback (G.glueData.ι i ≫ fR) α :=
      (IsOpenImmersion.isoOfRangeEq toWi_amb Wi.ι hrange_toWi).symm
    have heWi_inv : eWi_pb.inv ≫ Wi.ι = toWi_amb :=
      IsOpenImmersion.isoOfRangeEq_hom_fac toWi_amb Wi.ι hrange_toWi
    let eWi_spec : Wi.toScheme ≅ Spec (.of (G.A i ⊗[R] K)) :=
      eWi_pb ≪≫ pullback.congrHom hι_fR hα ≪≫ pullbackSpecIso R (G.A i) K
    obtain ⟨eAlg, heAlg⟩ := hAlgIso i
    have hcomp_iso : (X.isoOfEq hpre_Wi).inv ≫ (φ ∣_ Wi) ≫ eWi_spec.hom =
        (hU_aff i).isoSpec.hom ≫
          Spec.map (hU_ringEquiv i).symm.toCommRingCatIso.hom ≫
          Spec.map eAlg.toCommRingCatIso.hom := by
      rw [← cancel_mono (pullbackSpecIso R (G.A i) K).inv]
      apply pullback.hom_ext
      · simp only [eWi_spec, Iso.trans_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id,
          pullbackSpecIso_inv_fst, pullback.congrHom_hom, pullback.lift_fst]
        have hfst : eWi_pb.hom ≫ pullback.fst (G.glueData.ι i ≫ fR) α ≫ G.glueData.ι i =
            Wi.ι ≫ pullback.fst fR α := by
          rw [← cancel_epi eWi_pb.inv, Iso.inv_hom_id_assoc, ← Category.assoc eWi_pb.inv,
            heWi_inv]
          exact (pullback.lift_fst _ _ _).symm
        rw [← cancel_mono (G.glueData.ι i), Category.assoc, Category.assoc, Category.assoc,
          hfst, morphismRestrict_ι_assoc, Scheme.isoOfEq_inv_ι_assoc, pullback.lift_fst,
          hg_chart i]
        dsimp only [gChart]
        simp only [Category.assoc, ← Spec.map_comp]
        congr 2
        apply congrArg Spec.map
        ext a
        exact congrArg (hU_ringEquiv i).symm ((heAlg a 1).trans (one_smul K _)).symm
      · simp only [eWi_spec, Iso.trans_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id,
          pullbackSpecIso_inv_snd, pullback.congrHom_hom, pullback.lift_snd]
        have hsnd : eWi_pb.hom ≫ pullback.snd (G.glueData.ι i ≫ fR) α =
            Wi.ι ≫ pullback.snd fR α := by
          rw [← cancel_epi eWi_pb.inv, Iso.inv_hom_id_assoc, ← Category.assoc eWi_pb.inv,
            heWi_inv]
          exact (pullback.lift_snd _ _ _).symm
        rw [hsnd, morphismRestrict_ι_assoc, Scheme.isoOfEq_inv_ι_assoc, pullback.lift_snd]
        have _ : Nonempty (U i) := hU_ne i
        have h1 : (U i).ι ≫ (X ↘ Spec (.of K)) =
            (hU_aff i).isoSpec.hom ≫
              Spec.map ((Scheme.ΓSpecIso (.of K)).inv ≫
                (X ↘ Spec (.of K)).appLE ⊤ (U i) (le_preimage_top _ _)) := by
          rw [← (hU_aff i).isoSpec_hom_fromSpec, Category.assoc]
          congr 1
          rw [← (isAffineOpen_top (Spec (.of K))).SpecMap_appLE_fromSpec (X ↘ Spec (.of K))
            (hU_aff i) (le_preimage_top _ _), IsAffineOpen.fromSpec_top,
            Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
        rw [h1]
        simp only [Category.assoc, ← Spec.map_comp]
        congr 1
        apply congrArg Spec.map
        ext k
        apply (hU_ringEquiv i).injective
        apply Subtype.ext
        have hL : (hU_ringEquiv i (((Scheme.ΓSpecIso (.of K)).inv ≫
            (X ↘ Spec (.of K)).appLE ⊤ (U i) (le_preimage_top _ _)) k) : F) =
            algebraMap K F k := by
          rw [hU_ringEquiv_val i]
          exact congrFun (congrArg DFunLike.coe (hU_alg_compat (U i))) k
        have hR : (hU_ringEquiv i ((hU_ringEquiv i).symm (eAlg (1 ⊗ₜ[R] k))) : F) =
            algebraMap K F k := by
          rw [(hU_ringEquiv i).apply_symm_apply, heAlg 1 k]
          change k • (1 : F) = algebraMap K F k
          rw [Algebra.smul_def, mul_one]
        exact hL.trans hR.symm
    have _ : IsIso ((X.isoOfEq hpre_Wi).inv ≫ (φ ∣_ Wi) ≫ eWi_spec.hom) := by
      rw [hcomp_iso]; infer_instance
    have _ : IsIso ((φ ∣_ Wi) ≫ eWi_spec.hom) :=
      IsIso.of_isIso_comp_left (X.isoOfEq hpre_Wi).inv _
    exact (MorphismProperty.isomorphisms.iff _).mpr
      (IsIso.of_isIso_comp_right (φ ∣_ Wi) eWi_spec.hom)
  refine ⟨g, ?_⟩
  have h1 := IsPullback.of_hasPullback fR α
  exact h1.of_iso (asIso φ).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [φ]) (by simp [φ]) (by simp [fR]) (by simp [α])

end BaseChange

end SpreadOut

end AlgebraicGeometry
