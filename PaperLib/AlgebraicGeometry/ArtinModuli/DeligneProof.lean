module

public import PaperLib.AlgebraicGeometry.ArtinModuli.EtaleAtlasDescent

import TauCeti.AlgebraicGeometry.Morphisms.StalkMap

/-!
# Proof of Artin's Deligne–Mumford Characterization Theorem

This module completes the proof of Artin's unramified-diagonal characterization of Deligne–Mumford
stacks (`artin_deligneMumford_of_hasUnramifiedDiagonal_proof`; Artin 1974; Laumon–Moret-Bailly
2000, Thm. 8.1; Stacks Project, Tag 06N3), combining the commutative-algebra slicing core
(`SliceAlgebra`) and the 2-fiber-product groupoid saturation engine (`EtaleAtlasDescent`):

1. **Open shrinking of a locally étale slice (`exists_open_slice_etale_of_local_etale`)**: shrinks
   a locally finitely presented slice `i_Z : Z ⟶ U` with an open étale neighborhood
   `W_et ⊆ Z ×_U W₁` around `w_Z` to the open image `V := q_Z(W_et) ⊆ Z` and invokes
   `etale_snd_of_open_etale_cover` to conclude global étaleness of `V ×_U W₁ ⟶ U`.
2. **Étale stack atlas descent (`stackEtaleAtlas_of_pullback_etale_surjective`)**: descends an
   étale surjective cover `V ×_U W₁ ⟶ U` to a `StackEtaleAtlas 𝒳 v` on `V` via stalk-wise flat and
   unramified descent.
3. **Local étale slices at closed points (`exists_local_etale_slice_at_closed`)**: at every closed
   point `u₀` of an affine open `U₀ ⊆ U` of a locally finitely presented scheme `U`, constructs a
   locally finitely presented slice `V ⟶ U` with `V ×_U W₁ ⟶ U` étale whose image contains `u₀`.
4. **Global Deligne–Mumford atlas (`artin_deligneMumford_of_hasUnramifiedDiagonal_proof`)**: takes
   the disjoint union `V = ∐ V_p` over all closed points of affine opens of `U` to produce a global
   locally finitely presented étale stack atlas of `𝒳`.

## Main declarations

- `TauCeti.AlgebraicGeometry.exists_open_slice_etale_of_local_etale`: shrinks a locally finitely
  presented slice `i_Z : Z ⟶ U` carrying an open étale neighborhood `W_et ⊆ pullback i_Z s₁` to an
  open subscheme `V ⊆ Z` with `pullback.snd i_V s₁ ≫ t₁` globally étale.
- `TauCeti.AlgebraicGeometry.stackEtaleAtlas_of_pullback_etale_surjective`: descends an étale
  surjective pullback `pullback.snd i_V s₁ ≫ t₁` along a locally finitely presented morphism
  `i_V : V ⟶ U` to an étale stack atlas on `V`.
- `TauCeti.AlgebraicGeometry.eq_univ_of_forall_closedInAffine`: an open subset of a scheme
  containing every closed point of every affine open is the entire scheme.
- `TauCeti.AlgebraicGeometry.isMaximal_primeIdealOf_of_le`: shrinking an affine open neighborhood
  preserves maximality of `primeIdealOf`.
- `TauCeti.AlgebraicGeometry.finite_quotient_of_lfp_terminal`: residue fields at maximal ideals of
  affine opens of a scheme locally of finite presentation over `⊤` are finite.
- `TauCeti.AlgebraicGeometry.exists_local_etale_slice_at_closed`: constructs a locally finitely
  presented slice `i_V : V ⟶ U` at any closed point `u₀` of an affine open `U₀ ⊆ U` with
  `pullback.snd i_V s₁ ≫ t₁` étale and hitting `u₀`.
- `TauCeti.AlgebraicGeometry.artin_deligneMumford_of_hasUnramifiedDiagonal_proof`: pure-proof in
  standard Lean axioms
  that every locally finitely presented algebraic stack with unramified diagonal is a locally
  finitely presented Deligne–Mumford stack.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open scoped TensorProduct

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open PaperLib.AlgebraicGeometry.Stack
open PaperLib.CategoryTheory.Pseudofunctor (IsInGroupoids)
open scoped PaperLib.CategoryTheory.Pseudofunctor

universe u

attribute [local instance] uliftCategory

/-! ### 1. Stage 3b: Open Shrinking of a Locally Étale Slice -/

/-- Given an étale atlas `a₁ : yoneda.obj W₁ ⟶ twoFiberPresheaf 𝒳 u u` whose projections
`s₁, t₁ : W₁ ⟶ U` are both smooth, a locally finitely presented morphism `i_Z : Z ⟶ U`, and an
open subscheme `W_et ⊆ pullback i_Z s₁` containing a point `w_Z` such that
`W_et.ι ≫ pullback.snd i_Z s₁ ≫ t₁` is étale, there exist a scheme `V` and a locally finitely
presented morphism `i_V : V ⟶ U` such that `pullback.snd i_V s₁ ≫ t₁` is étale and its range
contains `(pullback.snd i_Z s₁ ≫ t₁) w_Z`. -/
theorem exists_open_slice_etale_of_local_etale (𝒳 : SchPseudofunctor.{u})
    {U W₁ : Scheme.{u}} {u : 𝒳.obj (.mk (op U))}
    (a₁ : yoneda.obj W₁ ⟶ twoFiberPresheaf 𝒳 u u) (ha₁ : Spaces.EtaleAtlas a₁)
    [Smooth (yoneda.preimage (a₁ ≫ twoFiberFst 𝒳 u u))]
    [Smooth (yoneda.preimage (a₁ ≫ twoFiberSnd 𝒳 u u))]
    {Z : Scheme.{u}} (i_Z : Z ⟶ U) [LocallyOfFinitePresentation i_Z]
    (W_et : (pullback i_Z (yoneda.preimage (a₁ ≫ twoFiberFst 𝒳 u u))).Opens)
    (w_Z : (pullback i_Z (yoneda.preimage (a₁ ≫ twoFiberFst 𝒳 u u)) : Scheme.{u}))
    (hw_Z : w_Z ∈ W_et)
    [Etale (W_et.ι ≫ pullback.snd i_Z (yoneda.preimage (a₁ ≫ twoFiberFst 𝒳 u u)) ≫
      yoneda.preimage (a₁ ≫ twoFiberSnd 𝒳 u u))] :
    ∃ (V : Scheme.{u}) (i_V : V ⟶ U),
      LocallyOfFinitePresentation i_V ∧
      Etale (pullback.snd i_V (yoneda.preimage (a₁ ≫ twoFiberFst 𝒳 u u)) ≫
        yoneda.preimage (a₁ ≫ twoFiberSnd 𝒳 u u)) ∧
      (pullback.snd i_Z (yoneda.preimage (a₁ ≫ twoFiberFst 𝒳 u u)) ≫
        yoneda.preimage (a₁ ≫ twoFiberSnd 𝒳 u u)) w_Z ∈
        Set.range (pullback.snd i_V (yoneda.preimage (a₁ ≫ twoFiberFst 𝒳 u u)) ≫
          yoneda.preimage (a₁ ≫ twoFiberSnd 𝒳 u u)) := by
  let s₁ : W₁ ⟶ U := yoneda.preimage (a₁ ≫ twoFiberFst 𝒳 u u)
  let t₁ : W₁ ⟶ U := yoneda.preimage (a₁ ≫ twoFiberSnd 𝒳 u u)
  let W_Z := pullback i_Z s₁
  let q_Z : W_Z ⟶ Z := pullback.fst i_Z s₁
  let r_Z : W_Z ⟶ W₁ := pullback.snd i_Z s₁
  have : Flat s₁ := inferInstance
  have : Flat q_Z := MorphismProperty.of_isPullback (IsPullback.of_hasPullback i_Z s₁).flip ‹_›
  have : LocallyOfFinitePresentation q_Z :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback i_Z s₁).flip inferInstance
  have : UniversallyOpen q_Z := UniversallyOpen.of_flat q_Z
  have hqZ_open : IsOpenMap q_Z := q_Z.isOpenMap
  let V_open : Z.Opens := ⟨q_Z '' (W_et : Set W_Z), hqZ_open _ W_et.isOpen⟩
  let V : Scheme.{u} := V_open.toScheme
  let i_V : V ⟶ U := V_open.ι ≫ i_Z
  have : LocallyOfFinitePresentation i_V := inferInstance
  let W_V := pullback i_V s₁
  let q_V : W_V ⟶ V := pullback.fst i_V s₁
  let r_V : W_V ⟶ W₁ := pullback.snd i_V s₁
  let j_V : W_V ⟶ W_Z :=
    pullback.lift (q_V ≫ V_open.ι) r_V (by rw [Category.assoc, pullback.condition])
  have hj_fst : j_V ≫ q_Z = q_V ≫ V_open.ι := pullback.lift_fst _ _ _
  have hj_snd : j_V ≫ r_Z = r_V := pullback.lift_snd _ _ _
  have hj_pb : IsPullback q_V j_V V_open.ι q_Z := by
    have hbig : IsPullback q_V (j_V ≫ r_Z) (V_open.ι ≫ i_Z) s₁ := by
      rw [hj_snd]
      exact IsPullback.of_hasPullback i_V s₁
    exact hbig.of_bot hj_fst.symm (IsPullback.of_hasPullback i_Z s₁)
  have : IsOpenImmersion j_V := MorphismProperty.of_isPullback hj_pb inferInstance
  let q_et_V : W_et.toScheme ⟶ V :=
    IsOpenImmersion.lift V_open.ι (W_et.ι ≫ q_Z) (by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact ⟨x.1, x.2, rfl⟩)
  have hq_et_V : q_et_V ≫ V_open.ι = W_et.ι ≫ q_Z := IsOpenImmersion.lift_fac _ _ _
  let k_et : W_et.toScheme ⟶ W_V :=
    pullback.lift q_et_V (W_et.ι ≫ r_Z) (by
      rw [← Category.assoc q_et_V V_open.ι i_Z, hq_et_V, Category.assoc, Category.assoc,
        pullback.condition])
  have hk_fst : k_et ≫ q_V = q_et_V := pullback.lift_fst _ _ _
  have hk_snd : k_et ≫ r_V = W_et.ι ≫ r_Z := pullback.lift_snd _ _ _
  have hk_jV : k_et ≫ j_V = W_et.ι := by
    apply pullback.hom_ext
    · rw [Category.assoc, hj_fst, ← Category.assoc, hk_fst, hq_et_V]
    · rw [Category.assoc, hj_snd, hk_snd]
  let O_et : W_V.Opens := j_V ⁻¹ᵁ W_et
  let f_et : W_et.toScheme ⟶ O_et.toScheme :=
    IsOpenImmersion.lift O_et.ι k_et (by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι]
      change j_V (k_et x) ∈ (W_et : Set W_Z)
      rw [← Scheme.Hom.comp_apply, hk_jV]
      exact x.2)
  have hf_et : f_et ≫ O_et.ι = k_et := IsOpenImmersion.lift_fac _ _ _
  let g_et : O_et.toScheme ⟶ W_et.toScheme :=
    IsOpenImmersion.lift W_et.ι (O_et.ι ≫ j_V) (by
      rintro _ ⟨y, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact y.2)
  have hg_et : g_et ≫ W_et.ι = O_et.ι ≫ j_V := IsOpenImmersion.lift_fac _ _ _
  let e_et : W_et.toScheme ≅ O_et.toScheme :=
    { hom := f_et
      inv := g_et
      hom_inv_id := by
        rw [← cancel_mono W_et.ι, Category.assoc, hg_et, ← Category.assoc, hf_et, hk_jV,
          Category.id_comp]
      inv_hom_id := by
        rw [← cancel_mono O_et.ι, ← cancel_mono j_V, Category.assoc, Category.assoc,
          ← Category.assoc f_et O_et.ι j_V, hf_et, hk_jV, hg_et, Category.id_comp] }
  have hO_k : O_et.ι = e_et.inv ≫ k_et := by
    rw [← hf_et, Iso.inv_hom_id_assoc]
  have hO_surj : Surjective (O_et.ι ≫ q_V) := by
    refine ⟨fun v ↦ ?_⟩
    obtain ⟨x, hxW, hqx⟩ := v.2
    let x_et : W_et.toScheme := ⟨x, hxW⟩
    refine ⟨e_et.hom x_et, ?_⟩
    apply V_open.ι.isOpenEmbedding.injective
    have h1 : (O_et.ι ≫ q_V) (e_et.hom x_et) = q_et_V x_et := by
      rw [← Scheme.Hom.comp_apply, hO_k, ← Category.assoc, ← Category.assoc,
        Iso.hom_inv_id, Category.id_comp, hk_fst]
    rw [h1, ← Scheme.Hom.comp_apply, hq_et_V]
    exact hqx
  have hO_et : Etale (O_et.ι ≫ r_V ≫ t₁) := by
    have : IsIso e_et.inv := e_et.isIso_inv
    have : Etale (W_et.ι ≫ r_Z ≫ t₁) := ‹_›
    rw [hO_k, Category.assoc, ← Category.assoc k_et r_V t₁, hk_snd, Category.assoc]
    exact Etale.etale_comp e_et.inv (W_et.ι ≫ r_Z ≫ t₁)
  have hWV_et : Etale (r_V ≫ t₁) :=
    etale_snd_of_open_etale_cover a₁ ha₁ i_V O_et
  let w_et : W_et.toScheme := ⟨w_Z, hw_Z⟩
  refine ⟨V, i_V, inferInstance, hWV_et, ⟨k_et w_et, ?_⟩⟩
  change (r_V ≫ t₁) (k_et w_et) = (r_Z ≫ t₁) w_Z
  rw [← Scheme.Hom.comp_apply, ← Category.assoc, hk_snd, Category.assoc]
  rfl

/-! ### 2. Stage 5: Étale Stack Atlas Descent -/

/-- If `u : 𝒳.obj (.mk (op U))` is a smooth stack atlas of a groupoid stack `𝒳` with
algebraic-space diagonal, `a₁ : yoneda.obj W₁ ⟶ twoFiberPresheaf 𝒳 u u` is an étale atlas with
projections `s₁, t₁ : W₁ ⟶ U`, and `i_V : V ⟶ U` is locally of finite presentation such that
`pullback.snd i_V s₁ ≫ t₁` is étale and surjective, then the pulled-back object
`(𝒳.map i_V.op.toLoc).toFunctor.obj u` is an étale stack atlas of `𝒳`. -/
theorem stackEtaleAtlas_of_pullback_etale_surjective (𝒳 : SchPseudofunctor.{u})
    [IsInGroupoids 𝒳] [hDiag : HasAlgSpaceDiagonal 𝒳]
    {U W₁ V : Scheme.{u}} {u : 𝒳.obj (.mk (op U))} (hu : StackSmoothAtlas 𝒳 u)
    (a₁ : yoneda.obj W₁ ⟶ twoFiberPresheaf 𝒳 u u) (ha₁ : Spaces.EtaleAtlas a₁)
    (i_V : V ⟶ U) [LocallyOfFinitePresentation i_V]
    (hW_et : Etale (pullback.snd i_V (yoneda.preimage (a₁ ≫ twoFiberFst 𝒳 u u)) ≫
      yoneda.preimage (a₁ ≫ twoFiberSnd 𝒳 u u)))
    (hW_surj : Surjective (pullback.snd i_V (yoneda.preimage (a₁ ≫ twoFiberFst 𝒳 u u)) ≫
      yoneda.preimage (a₁ ≫ twoFiberSnd 𝒳 u u))) :
    StackEtaleAtlas 𝒳 ((𝒳.map i_V.op.toLoc).toFunctor.obj u) := by
  let s₁ : W₁ ⟶ U := yoneda.preimage (a₁ ≫ twoFiberFst 𝒳 u u)
  let t₁ : W₁ ⟶ U := yoneda.preimage (a₁ ≫ twoFiberSnd 𝒳 u u)
  let v : 𝒳.obj (.mk (op V)) := (𝒳.map i_V.op.toLoc).toFunctor.obj u
  let W_V := pullback i_V s₁
  let p_V : W_V ⟶ U := pullback.snd i_V s₁ ≫ t₁
  let a_V : yoneda.obj W_V ⟶ twoFiberPresheaf 𝒳 v u := pullbackTwoFiberAtlas a₁ i_V
  have ha_V : Spaces.EtaleAtlas a_V := etaleAtlas_pullbackTwoFiberAtlas ha₁ i_V
  have haV_snd : yoneda.preimage (a_V ≫ twoFiberSnd 𝒳 v u) = p_V := by
    apply yoneda.map_injective
    rw [yoneda.map_preimage]
    exact pullbackTwoFiberAtlas_comp_twoFiberSnd a₁ i_V
  refine ⟨fun T t ↦ hDiag.isAlgebraicSpace_twoFiberPresheaf v t, fun T t ↦ ?_⟩
  obtain ⟨W_T, a_T, ha_T, hpT_sm, hpT_surj⟩ := hu.exists_etaleAtlas_smooth_surjective t
  let s_T : W_T ⟶ U := yoneda.preimage (a_T ≫ twoFiberFst 𝒳 u t)
  let p_T : W_T ⟶ T := yoneda.preimage (a_T ≫ twoFiberSnd 𝒳 u t)
  let W' := pullback i_V s_T
  let a' : yoneda.obj W' ⟶ twoFiberPresheaf 𝒳 v t := pullbackTwoFiberAtlas a_T i_V
  have ha' : Spaces.EtaleAtlas a' := etaleAtlas_pullbackTwoFiberAtlas ha_T i_V
  let p' : W' ⟶ T := yoneda.preimage (a' ≫ twoFiberSnd 𝒳 v t)
  have hp'_eq : p' = pullback.snd i_V s_T ≫ p_T := by
    apply yoneda.map_injective
    rw [yoneda.map_preimage]
    exact pullbackTwoFiberAtlas_comp_twoFiberSnd a_T i_V
  have : LocallyOfFinitePresentation (pullback.snd i_V s_T) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback i_V s_T) inferInstance
  have : LocallyOfFinitePresentation p' := by rw [hp'_eq]; infer_instance
  -- Isomorphism between `s_T^* u` and `p_T^* t` supplied by `a_T(id)`
  let pt : TwoFiberPoint 𝒳 u t W_T := a_T.app (op W_T) (𝟙 W_T)
  have hpt_fst : pt.fst = s_T := by
    have h := congrArg (fun η : yoneda.obj W_T ⟶ yoneda.obj U ↦ η.app (op W_T) (𝟙 W_T))
      (yoneda.map_preimage (a_T ≫ twoFiberFst 𝒳 u t))
    change 𝟙 W_T ≫ s_T = pt.fst at h
    rw [Category.id_comp] at h
    exact h.symm
  have hpt_snd : pt.snd = p_T := by
    have h := congrArg (fun η : yoneda.obj W_T ⟶ yoneda.obj T ↦ η.app (op W_T) (𝟙 W_T))
      (yoneda.map_preimage (a_T ≫ twoFiberSnd 𝒳 u t))
    change 𝟙 W_T ≫ p_T = pt.snd at h
    rw [Category.id_comp] at h
    exact h.symm
  let e_iso : (𝒳.map s_T.op.toLoc).toFunctor.obj u ≅ (𝒳.map p_T.op.toLoc).toFunctor.obj t :=
    eqToIso (by rw [hpt_fst]) ≪≫ pt.iso ≪≫ eqToIso (by rw [hpt_snd])
  let e_W := twoFiberMapSndIso 𝒳 v e_iso
  -- Compare base-changed étale atlases of `V ×_𝒳 W_T`
  let b₁ := pullbackTwoFiberAtlasSnd a' p_T
  have hb₁ : Spaces.EtaleAtlas b₁ := etaleAtlas_pullbackTwoFiberAtlasSnd ha' p_T
  let b₂ := pullbackTwoFiberAtlasSnd a_V s_T ≫ e_W.hom
  have hb₂ : Spaces.EtaleAtlas b₂ := (etaleAtlas_pullbackTwoFiberAtlasSnd ha_V s_T).comp_iso e_W
  let Q := hb₁.relativelyRepresentable.pullback b₂
  let q₁ : Q ⟶ pullback p_T p' := hb₁.relativelyRepresentable.fst' b₂
  let q₂ : Q ⟶ pullback s_T (yoneda.preimage (a_V ≫ twoFiberSnd 𝒳 v u)) :=
    hb₁.relativelyRepresentable.snd b₂
  have : Etale q₂ := hb₁.etale_snd b₂
  have : Surjective q₂ := hb₁.surjective_snd b₂
  have : Etale q₁ :=
    hb₂.etale.property b₁ _ _ (hb₁.relativelyRepresentable.isPullback' b₂).flip
  have : Surjective q₁ :=
    hb₂.surjective.property b₁ _ _ (hb₁.relativelyRepresentable.isPullback' b₂).flip
  have hproj : q₁ ≫ pullback.fst p_T p' =
      q₂ ≫ pullback.fst s_T (yoneda.preimage (a_V ≫ twoFiberSnd 𝒳 v u)) := by
    apply yoneda.map_injective
    calc yoneda.map (q₁ ≫ pullback.fst p_T p')
        = yoneda.map q₁ ≫ b₁ ≫ twoFiberSnd 𝒳 v ((𝒳.map p_T.op.toLoc).toFunctor.obj t) := by
          rw [yoneda.map_comp, pullbackTwoFiberAtlasSnd_comp_twoFiberSnd]
      _ = (yoneda.map q₁ ≫ b₁) ≫ twoFiberSnd 𝒳 v ((𝒳.map p_T.op.toLoc).toFunctor.obj t) := by
          rw [Category.assoc]
      _ = (yoneda.map q₂ ≫ b₂) ≫ twoFiberSnd 𝒳 v ((𝒳.map p_T.op.toLoc).toFunctor.obj t) := by
          rw [(hb₁.relativelyRepresentable.isPullback' b₂).w]
      _ = yoneda.map q₂ ≫ pullbackTwoFiberAtlasSnd a_V s_T ≫
            (e_W.hom ≫ twoFiberSnd 𝒳 v ((𝒳.map p_T.op.toLoc).toFunctor.obj t)) := by
          simp only [b₂, Category.assoc]
      _ = yoneda.map q₂ ≫ pullbackTwoFiberAtlasSnd a_V s_T ≫
            twoFiberSnd 𝒳 v ((𝒳.map s_T.op.toLoc).toFunctor.obj u) := by
          rw [twoFiberMapSndIso_hom_comp_twoFiberSnd]
      _ = yoneda.map (q₂ ≫ pullback.fst s_T (yoneda.preimage (a_V ≫ twoFiberSnd 𝒳 v u))) := by
          rw [pullbackTwoFiberAtlasSnd_comp_twoFiberSnd, ← yoneda.map_comp]
  have : Etale (yoneda.preimage (a_V ≫ twoFiberSnd 𝒳 v u)) := haV_snd.symm ▸ hW_et
  have : Surjective (yoneda.preimage (a_V ≫ twoFiberSnd 𝒳 v u)) := haV_snd.symm ▸ hW_surj
  have : Etale (pullback.fst s_T (yoneda.preimage (a_V ≫ twoFiberSnd 𝒳 v u))) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback s_T _).flip inferInstance
  have : Surjective (pullback.fst s_T (yoneda.preimage (a_V ≫ twoFiberSnd 𝒳 v u))) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback s_T _).flip inferInstance
  have hcomp_et : Etale (q₁ ≫ pullback.fst p_T p') := by rw [hproj]; infer_instance
  have hcomp_surj : Surjective (q₁ ≫ pullback.fst p_T p') := by rw [hproj]; infer_instance
  -- Surjectivity of `p'`
  have hp_fst_surj : Surjective (pullback.fst p_T p') := Surjective.of_comp q₁ (pullback.fst p_T p')
  have hp'_surj : Surjective p' := by
    have : Surjective (pullback.snd p_T p' ≫ p') := by
      rw [← pullback.condition]
      infer_instance
    exact Surjective.of_comp (pullback.snd p_T p') p'
  -- Étaleness of `p'` via stalk-wise flat + unramified descent along smooth surjective `p_T`
  have : Flat p_T := inferInstance
  have hpb_snd_surj : Surjective (pullback.snd p_T p') :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback p_T p') inferInstance
  have : Flat (pullback.snd p_T p') :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback p_T p') inferInstance
  have : LocallyOfFinitePresentation (pullback.fst p_T p') :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback p_T p').flip inferInstance
  have H : ∀ w' : W', ∃ U_w : W'.Opens, w' ∈ U_w ∧ Etale (U_w.ι ≫ p') := fun w' ↦ by
    obtain ⟨z, rfl⟩ := hpb_snd_surj.surj w'
    obtain ⟨q, rfl⟩ := ‹Surjective q₁›.surj z
    obtain ⟨U₁, hzU₁, hU₁_et⟩ := q₁.exists_etale_of_etale_comp (pullback.fst p_T p') q
      (Flat.stalkMap q₁ q)
    have hfst_st : ((pullback.fst p_T p').stalkMap (q₁ q)).hom.Flat ∧
        ((pullback.fst p_T p').stalkMap (q₁ q)).hom.FormallyUnramified :=
      ((pullback.fst p_T p').etaleAt_iff_stalkMap (q₁ q)).mp ⟨U₁, hzU₁, hU₁_et⟩
    have hp'_flat : (p'.stalkMap (pullback.snd p_T p' (q₁ q))).hom.Flat := by
      refine Scheme.Hom.flat_stalkMap_of_comp (pullback.snd p_T p') p' (q₁ q)
        (Flat.stalkMap (pullback.snd p_T p') (q₁ q)) ?_
      rw [← pullback.condition]
      have hcomp_st : ((pullback.fst p_T p' ≫ p_T).stalkMap (q₁ q)).hom =
          ((pullback.fst p_T p').stalkMap (q₁ q)).hom.comp
            (p_T.stalkMap (pullback.fst p_T p' (q₁ q))).hom := by
        rw [← CommRingCat.hom_comp, ← Scheme.Hom.stalkMap_comp]; rfl
      rw [hcomp_st]
      exact RingHom.Flat.comp (Flat.stalkMap p_T (pullback.fst p_T p' (q₁ q))) hfst_st.1
    have hp'_unram : (p'.stalkMap (pullback.snd p_T p' (q₁ q))).hom.FormallyUnramified :=
      formallyUnramified_stalkMap_of_isPullback_flat
        (IsPullback.of_hasPullback p_T p').flip (q₁ q) hfst_st.2
    exact (p'.etaleAt_iff_stalkMap (pullback.snd p_T p' (q₁ q))).mpr ⟨hp'_flat, hp'_unram⟩
  choose U_w hwU hU_et using H
  have : IsZariskiLocalAtSource @Etale.{u} := HasRingHomProperty.instIsZariskiLocalAtSource
  have hp'_et : Etale p' := IsZariskiLocalAtSource.of_iSup_eq_top U_w
    (eq_top_iff.mpr fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hwU x⟩) hU_et
  exact ⟨W', a', ha', hp'_et, hp'_surj⟩

/-! ### 3. Stage 2: Affine Closed Points and Local Transverse Slicing -/

/-- An open subset `O ⊆ U` containing every closed point of every affine open of `U` is all of
`U`. -/
theorem eq_univ_of_forall_closedInAffine {U : Scheme.{u}} (O : U.Opens)
    (hO : ∀ (U₀ : U.Opens) (hU₀ : IsAffineOpen U₀) (u₀ : U) (hu₀ : u₀ ∈ U₀),
      (hU₀.primeIdealOf ⟨u₀, hu₀⟩).asIdeal.IsMaximal → u₀ ∈ O) :
    (O : Set U) = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  by_contra hxO
  obtain ⟨_, ⟨(U₀ : U.Opens), hU₀, rfl⟩, hxU₀, -⟩ :=
    U.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hU₀ : IsAffineOpen U₀ := hU₀
  let Z : Set (Spec Γ(U, U₀)) := hU₀.fromSpec ⁻¹' (O : Set U)ᶜ
  have hZ_closed : IsClosed Z := O.isOpen.isClosed_compl.preimage hU₀.fromSpec.continuous
  obtain ⟨I, hZI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal Z).mp hZ_closed
  have hI_ne : I ≠ ⊤ := by
    intro htop
    have hmem : hU₀.primeIdealOf ⟨x, hxU₀⟩ ∈ Z := by
      change hU₀.fromSpec (hU₀.primeIdealOf ⟨x, hxU₀⟩) ∉ (O : Set U)
      rw [hU₀.fromSpec_primeIdealOf]
      exact hxO
    have hempty : PrimeSpectrum.zeroLocus (I : Set Γ(U, U₀)) = ∅ :=
      PrimeSpectrum.zeroLocus_empty_iff_eq_top.mpr htop
    rw [hZI, hempty] at hmem
    exact hmem
  obtain ⟨𝔪, h𝔪_max, hI𝔪⟩ := Ideal.exists_le_maximal I hI_ne
  let q : Spec Γ(U, U₀) := ⟨𝔪, h𝔪_max.isPrime⟩
  have hqZ : q ∈ Z := by
    rw [hZI]
    exact hI𝔪
  let u₀ : U := hU₀.fromSpec q
  have hu₀_mem : u₀ ∈ U₀ := by
    rw [← SetLike.mem_coe, ← hU₀.range_fromSpec]
    exact Set.mem_range_self q
  have hprime_eq : hU₀.primeIdealOf ⟨u₀, hu₀_mem⟩ = q := by
    have h1 : U₀.ι (hU₀.isoSpec.inv q) = u₀ := rfl
    have h2 : hU₀.isoSpec.inv q = ⟨u₀, hu₀_mem⟩ := Subtype.ext h1
    change hU₀.isoSpec.hom ⟨u₀, hu₀_mem⟩ = q
    rw [← h2, ← Scheme.Hom.comp_apply, Iso.inv_hom_id]
    rfl
  have hmax : (hU₀.primeIdealOf ⟨u₀, hu₀_mem⟩).asIdeal.IsMaximal := by
    rw [hprime_eq]
    exact h𝔪_max
  exact hqZ (hO U₀ hU₀ u₀ hu₀_mem hmax)

/-- Shrinking an affine open neighborhood `U' ≤ U₀` preserves maximality of `primeIdealOf`. -/
theorem isMaximal_primeIdealOf_of_le {U : Scheme.{u}} {U₀ U' : U.Opens}
    (hU₀ : IsAffineOpen U₀) (hU' : IsAffineOpen U') (hle : U' ≤ U₀)
    {u₀ : U} (hu₀' : u₀ ∈ U')
    (hmax : (hU₀.primeIdealOf ⟨u₀, hle hu₀'⟩).asIdeal.IsMaximal) :
    (hU'.primeIdealOf ⟨u₀, hu₀'⟩).asIdeal.IsMaximal := by
  have hclosed_spec : IsClosed ({hU₀.primeIdealOf ⟨u₀, hle hu₀'⟩} : Set (PrimeSpectrum Γ(U, U₀))) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr hmax
  let x₀ : U₀.toScheme := ⟨u₀, hle hu₀'⟩
  let x' : U'.toScheme := ⟨u₀, hu₀'⟩
  have hclosed_U₀ : IsClosed ({x₀} : Set U₀.toScheme) := by
    have hpre : IsClosed (hU₀.isoSpec.hom ⁻¹' {hU₀.isoSpec.hom x₀}) :=
      hclosed_spec.preimage hU₀.isoSpec.hom.continuous
    convert hpre using 1
    ext y
    exact hU₀.isoSpec.hom.isOpenEmbedding.injective.eq_iff.symm
  let ι_inc : U'.toScheme → U₀.toScheme := fun y ↦ ⟨y.1, hle y.2⟩
  have hcont : Continuous ι_inc :=
    Continuous.subtype_mk continuous_subtype_val _
  have hclosed_U' : IsClosed ({x'} : Set U'.toScheme) := by
    have hpre : IsClosed (ι_inc ⁻¹' {x₀}) := hclosed_U₀.preimage hcont
    convert hpre using 1
    ext y
    simp only [Set.mem_singleton_iff, Set.mem_preimage]
    constructor
    · intro hy; subst hy; rfl
    · intro hy; exact Subtype.ext (congrArg (fun z : U₀.toScheme ↦ z.1) hy)
  apply (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp
  have hhomeo : IsHomeomorph hU'.isoSpec.hom.base :=
    (TopCat.isIso_iff_isHomeomorph _).mp inferInstance
  have hclosed_img : IsClosed (hU'.isoSpec.hom '' ({x'} : Set U'.toScheme)) :=
    hhomeo.isClosedEmbedding.isClosed_iff_image_isClosed.mp hclosed_U'
  have hclosed_sing : IsClosed ({hU'.isoSpec.hom x'} : Set (Spec Γ(U, U'))) := by
    rwa [Set.image_singleton] at hclosed_img
  exact hclosed_sing

/-- If `U` is locally of finite presentation over `⊤` and `U' ⊆ U` is an affine open, then the
residue field `Γ(U, U') ⧸ 𝔪` at every maximal ideal `𝔪` is finite. -/
theorem finite_quotient_of_lfp_terminal {U : Scheme.{u}}
    [LocallyOfFinitePresentation (terminal.from U)]
    {U' : U.Opens} (hU' : IsAffineOpen U') (𝔪 : Ideal Γ(U, U')) [𝔪.IsMaximal] :
    Finite (Γ(U, U') ⧸ 𝔪) := by
  let R₀ := ULift.{u} ℤ
  let e_term : ⊤_ Scheme.{u} ≅ Spec (CommRingCat.of R₀) :=
    terminalIsoIsTerminal specULiftZIsTerminal
  let f_Z : U ⟶ Spec (CommRingCat.of R₀) := terminal.from U ≫ e_term.hom
  have : LocallyOfFinitePresentation f_Z := inferInstance
  have : LocallyOfFiniteType f_Z := inferInstance
  have hft_app : (f_Z.appLE ⊤ U' le_top).hom.FiniteType :=
    HasRingHomProperty.appLE @LocallyOfFiniteType f_Z inferInstance
      ⟨⊤, isAffineOpen_top _⟩ ⟨U', hU'⟩ le_top
  let e_Γ : CommRingCat.of R₀ ≅ Γ(Spec (CommRingCat.of R₀), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of R₀)).symm
  let e_ulift : ℤ ≃+* R₀ := ULift.ringEquiv.symm
  have hft_R₀ : ((f_Z.appLE ⊤ U' le_top).hom.comp e_Γ.hom.hom).FiniteType :=
    RingHom.finiteType_respectsIso.2 (f_Z.appLE ⊤ U' le_top).hom
      e_Γ.commRingCatIsoToRingEquiv hft_app
  have hft_ulift : e_ulift.toRingHom.FiniteType := by
    let _ : Algebra ℤ R₀ := e_ulift.toRingHom.toAlgebra
    exact RingHom.finiteType_algebraMap.mpr
      (Algebra.FiniteType.of_surjective
        { toRingHom := e_ulift.toRingHom, commutes' := fun _ ↦ rfl }
        e_ulift.surjective)
  have hft_comp : (Int.castRingHom Γ(U, U')).FiniteType := by
    have hcomp' := hft_R₀.comp hft_ulift
    rwa [RingHom.ext_int (((f_Z.appLE ⊤ U' le_top).hom.comp e_Γ.hom.hom).comp e_ulift.toRingHom)
      (Int.castRingHom Γ(U, U'))] at hcomp'
  let _ : Field (Γ(U, U') ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  have hft_mk : (Ideal.Quotient.mk 𝔪).FiniteType := by
    let _ : Algebra Γ(U, U') (Γ(U, U') ⧸ 𝔪) := (Ideal.Quotient.mk 𝔪).toAlgebra
    exact RingHom.finiteType_algebraMap.mpr
      (Algebra.FiniteType.of_surjective
        { toRingHom := Ideal.Quotient.mk 𝔪, commutes' := fun _ ↦ rfl }
        Ideal.Quotient.mk_surjective)
  have hft_quot : (Int.castRingHom (Γ(U, U') ⧸ 𝔪)).FiniteType := by
    have hcomp' := hft_mk.comp hft_comp
    rwa [RingHom.ext_int ((Ideal.Quotient.mk 𝔪).comp (Int.castRingHom Γ(U, U')))
      (Int.castRingHom (Γ(U, U') ⧸ 𝔪))] at hcomp'
  have hft_alg : Algebra.FiniteType ℤ (Γ(U, U') ⧸ 𝔪) := by
    rw [← RingHom.finiteType_algebraMap]
    rwa [RingHom.ext_int (algebraMap ℤ (Γ(U, U') ⧸ 𝔪)) (Int.castRingHom (Γ(U, U') ⧸ 𝔪))]
  exact @finite_of_finiteType_int_field (Γ(U, U') ⧸ 𝔪) _ hft_alg

/-- Given a scheme `U` locally of finite presentation over `⊤`, an étale atlas
`a₁ : yoneda.obj W₁ ⟶ twoFiberPresheaf 𝒳 u u` with smooth projections `s₁, t₁ : W₁ ⟶ U`, formally
unramified product `prod.lift s₁ t₁`, and diagonal lifts for all points of `U`, at every closed
point `u₀` of an affine open `U₀ ⊆ U` there exist a scheme `V` and a locally finitely presented
morphism `i_V : V ⟶ U` such that `pullback.snd i_V s₁ ≫ t₁` is étale and contains `u₀` in its
range. -/
theorem exists_local_etale_slice_at_closed (𝒳 : SchPseudofunctor.{u})
    {U W₁ : Scheme.{u}} {u : 𝒳.obj (.mk (op U))}
    [LocallyOfFinitePresentation (terminal.from U)]
    (a₁ : yoneda.obj W₁ ⟶ twoFiberPresheaf 𝒳 u u) (ha₁ : Spaces.EtaleAtlas a₁)
    [Smooth (yoneda.preimage (a₁ ≫ twoFiberFst 𝒳 u u))]
    [Smooth (yoneda.preimage (a₁ ≫ twoFiberSnd 𝒳 u u))]
    (hunram : FormallyUnramified (prod.lift
      (yoneda.preimage (a₁ ≫ twoFiberFst 𝒳 u u))
      (yoneda.preimage (a₁ ≫ twoFiberSnd 𝒳 u u))))
    (hdiag : ∀ u₀ : U, ∃ w₀ : W₁,
      yoneda.preimage (a₁ ≫ twoFiberFst 𝒳 u u) w₀ = u₀ ∧
      yoneda.preimage (a₁ ≫ twoFiberSnd 𝒳 u u) w₀ = u₀)
    (U₀ : U.Opens) (hU₀ : IsAffineOpen U₀) (u₀ : U) (hu₀ : u₀ ∈ U₀)
    (hmax₀ : (hU₀.primeIdealOf ⟨u₀, hu₀⟩).asIdeal.IsMaximal) :
    ∃ (V : Scheme.{u}) (i_V : V ⟶ U),
      LocallyOfFinitePresentation i_V ∧
      Etale (pullback.snd i_V (yoneda.preimage (a₁ ≫ twoFiberFst 𝒳 u u)) ≫
        yoneda.preimage (a₁ ≫ twoFiberSnd 𝒳 u u)) ∧
      u₀ ∈ Set.range (pullback.snd i_V (yoneda.preimage (a₁ ≫ twoFiberFst 𝒳 u u)) ≫
        yoneda.preimage (a₁ ≫ twoFiberSnd 𝒳 u u)) := by
  let s₁ : W₁ ⟶ U := yoneda.preimage (a₁ ≫ twoFiberFst 𝒳 u u)
  let t₁ : W₁ ⟶ U := yoneda.preimage (a₁ ≫ twoFiberSnd 𝒳 u u)
  obtain ⟨w₀, hs₁_w₀, ht₁_w₀⟩ := hdiag u₀
  -- Step 1: Shrink affine neighborhoods `U' ≤ U₀` and `W' ≤ s₁ ⁻¹ᵁ U' ⊓ t₁ ⁻¹ᵁ U'` with
  -- `t₁.appLE U' W'` standard smooth
  obtain ⟨U₂, hU₂, W₂, hW₂, hw₀₂, e₂, hsm₂⟩ := Smooth.exists_isStandardSmooth t₁ w₀
  obtain ⟨_, ⟨(W_aff : W₁.Opens), hW_aff, rfl⟩, hw₀_aff, hW_aff_s⟩ :=
    W₁.isBasis_affineOpens.exists_subset_of_mem_open (hs₁_w₀.symm ▸ hu₀)
      (U₀.isOpen.preimage s₁.continuous)
  have hW_aff : IsAffineOpen W_aff := hW_aff
  obtain ⟨r, s, hw₀_s, e_rs, hsm_rs⟩ := exists_basicOpen_le_appLE_of_appLE_of_isAffine
    RingHom.isStandardSmooth_stableUnderCompositionWithLocalizationAway.right
    RingHom.isStandardSmooth_localizationPreserves.away
    w₀ ⟨U₀, hU₀⟩ ⟨U₂, hU₂⟩ ⟨W_aff, hW_aff⟩ ⟨W₂, hW₂⟩
    hw₀_aff hw₀₂ e₂ hsm₂ (ht₁_w₀.symm ▸ hu₀)
  let U' : U.Opens := U.basicOpen r
  have hU' : IsAffineOpen U' := hU₀.basicOpen r
  have hU'_le : U' ≤ U₀ := U.basicOpen_le r
  have hu₀' : u₀ ∈ U' := by
    rw [← ht₁_w₀]
    exact e_rs hw₀_s
  let W_s : W₁.Opens := W₁.basicOpen s
  have hW_s : IsAffineOpen W_s := hW_aff.basicOpen s
  have hW_s_s₁ : W_s ≤ s₁ ⁻¹ᵁ U₀ := le_trans (W₁.basicOpen_le s) hW_aff_s
  let r_s : Γ(W₁, W_s) := s₁.appLE U₀ W_s hW_s_s₁ r
  let W' : W₁.Opens := W₁.basicOpen r_s
  have hW'_eq : W' = W_s ⊓ s₁ ⁻¹ᵁ U' := Scheme.basicOpen_appLE s₁ W_s U₀ hW_s_s₁ r
  have hW' : IsAffineOpen W' := hW_s.basicOpen r_s
  have hw₀' : w₀ ∈ W' := by
    rw [hW'_eq]
    refine ⟨hw₀_s, ?_⟩
    change s₁ w₀ ∈ U'
    rw [show s₁ w₀ = u₀ from hs₁_w₀]
    exact hu₀'
  have hs' : W' ≤ s₁ ⁻¹ᵁ U' := by rw [hW'_eq]; exact inf_le_right
  have ht' : W' ≤ t₁ ⁻¹ᵁ U' := le_trans (W₁.basicOpen_le r_s) e_rs
  have hsm_t' : (t₁.appLE U' W' ht').hom.IsStandardSmooth := by
    have hcomp : t₁.appLE U' W' ht' =
        t₁.appLE U' W_s e_rs ≫ W₁.presheaf.map (homOfLE (W₁.basicOpen_le r_s)).op := by
      simp only [Scheme.Hom.appLE, Category.assoc, ← Functor.map_comp]
      rfl
    rw [hcomp]
    have : IsLocalization.Away r_s Γ(W₁, W') := hW_s.isLocalization_basicOpen r_s
    exact RingHom.isStandardSmooth_stableUnderCompositionWithLocalizationAway.right
      _ r_s _ hsm_rs
  -- Step 2: Obtain étale coordinates `ψ : MvPolynomial (Fin n) A →+* B` over `τ`
  let A := Γ(U, U')
  let B := Γ(W₁, W')
  let σ : A →+* B := (s₁.appLE U' W' hs').hom
  let τ : A →+* B := (t₁.appLE U' W' ht').hom
  obtain ⟨n, ψ, hψC, hψ_et⟩ := hsm_t'.exists_etale_mvPolynomial
  -- Step 3: Formal unramifiedness of `μ : A ⊗[ULift ℤ] A →+* B` and derivation vanishing
  let R₀ := ULift.{u} ℤ
  let _ : Algebra R₀ A := ULift.algebra' ℤ A
  let _ : Algebra R₀ B := ULift.algebra' ℤ B
  let σ_alg : A →ₐ[R₀] B :=
    { toRingHom := σ
      commutes' := fun x ↦ by
        change σ ((x.down : ℤ) : A) = ((x.down : ℤ) : B)
        simp }
  let τ_alg : A →ₐ[R₀] B :=
    { toRingHom := τ
      commutes' := fun x ↦ by
        change τ ((x.down : ℤ) : A) = ((x.down : ℤ) : B)
        simp }
  let μ : A ⊗[R₀] A →+* B :=
    (Algebra.TensorProduct.lift σ_alg τ_alg fun _ _ ↦ Commute.all _ _).toRingHom
  have hμL : ∀ a : A, μ (a ⊗ₜ[R₀] 1) = σ a := fun a ↦ by
    change Algebra.TensorProduct.lift σ_alg τ_alg (fun _ _ ↦ Commute.all _ _) (a ⊗ₜ[R₀] 1) = σ a
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    rfl
  have hμR : ∀ a : A, μ (1 ⊗ₜ[R₀] a) = τ a := fun a ↦ by
    change Algebra.TensorProduct.lift σ_alg τ_alg (fun _ _ ↦ Commute.all _ _) (1 ⊗ₜ[R₀] a) = τ a
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  let inl_A : A →+* A ⊗[R₀] A :=
    (Algebra.TensorProduct.includeLeft (R := R₀) (S := R₀) (A := A) (B := A)).toRingHom
  let inr_A : A →+* A ⊗[R₀] A :=
    (Algebra.TensorProduct.includeRight (R := R₀) (A := A) (B := A)).toRingHom
  let j_UU : Spec (CommRingCat.of (A ⊗[R₀] A)) ⟶ U ⨯ U :=
    prod.lift
      (Spec.map (CommRingCat.ofHom inl_A) ≫ hU'.fromSpec)
      (Spec.map (CommRingCat.ofHom inr_A) ≫ hU'.fromSpec)
  have hcomm_μ : Spec.map (CommRingCat.ofHom μ) ≫ j_UU = hW'.fromSpec ≫ prod.lift s₁ t₁ := by
    apply prod.hom_ext
    · rw [Category.assoc, prod.lift_fst, Category.assoc, prod.lift_fst,
        ← Spec.map_comp_assoc]
      have h1 : CommRingCat.ofHom inl_A ≫ CommRingCat.ofHom μ = s₁.appLE U' W' hs' := by
        ext a; exact hμL a
      rw [h1, IsAffineOpen.SpecMap_appLE_fromSpec s₁ hU' hW' hs']
    · rw [Category.assoc, prod.lift_snd, Category.assoc, prod.lift_snd,
        ← Spec.map_comp_assoc]
      have h2 : CommRingCat.ofHom inr_A ≫ CommRingCat.ofHom μ = t₁.appLE U' W' ht' := by
        ext a; exact hμR a
      rw [h2, IsAffineOpen.SpecMap_appLE_fromSpec t₁ hU' hW' ht']
  have : FormallyUnramified (Spec.map (CommRingCat.ofHom μ) ≫ j_UU) := by
    rw [hcomm_μ]
    exact MorphismProperty.comp_mem @FormallyUnramified _ _ inferInstance hunram
  have : FormallyUnramified (Spec.map (CommRingCat.ofHom μ)) :=
    FormallyUnramified.of_comp (Spec.map (CommRingCat.ofHom μ)) j_UU
  have hμ_unram : μ.FormallyUnramified :=
    (HasRingHomProperty.Spec_iff (P := @FormallyUnramified) (φ := CommRingCat.ofHom μ)).mp
      inferInstance
  -- Step 4: Apply pure-algebra transverse slicing (`exists_slice_etale_of_etale_mvPolynomial`)
  let 𝔪' : Ideal A := (hU'.primeIdealOf ⟨u₀, hu₀'⟩).asIdeal
  have : 𝔪'.IsMaximal := isMaximal_primeIdealOf_of_le hU₀ hU' hU'_le hu₀' hmax₀
  have : Finite (A ⧸ 𝔪') := finite_quotient_of_lfp_terminal hU' 𝔪'
  let 𝔮 : Ideal B := (hW'.primeIdealOf ⟨w₀, hw₀'⟩).asIdeal
  have : 𝔮.IsPrime := (hW'.primeIdealOf ⟨w₀, hw₀'⟩).isPrime
  have h𝔮_comap_σ : 𝔮.comap σ = 𝔪' := by
    have h1 := IsAffineOpen.comap_primeIdealOf_appLE (f := s₁) U' hU' W' hW' hs' hw₀'
    have h2 : (⟨s₁ w₀, hs' hw₀'⟩ : U') = ⟨u₀, hu₀'⟩ := Subtype.ext hs₁_w₀
    rw [h2] at h1
    exact congrArg PrimeSpectrum.asIdeal h1
  have h𝔮_comap_τ : 𝔮.comap τ = 𝔪' := by
    have h1 := IsAffineOpen.comap_primeIdealOf_appLE (f := t₁) U' hU' W' hW' ht' hw₀'
    have h2 : (⟨t₁ w₀, ht' hw₀'⟩ : U') = ⟨u₀, hu₀'⟩ := Subtype.ext ht₁_w₀
    rw [h2] at h1
    exact congrArg PrimeSpectrum.asIdeal h1
  obtain ⟨g, h, hg_mem, hh_not_mem, hφ_et⟩ :=
    exists_slice_etale_of_etale_mvPolynomial σ τ 𝔪' 𝔮 h𝔮_comap_σ ψ hψC hψ_et
      (fun L _ _ D hDσ hDτ ↦
        derivation_eq_zero_of_formallyUnramified_tensor σ τ μ hμ_unram hμL hμR D hDσ hDτ)
  -- Step 5: Construct the lfp closed slice `i_Z : Z = Spec (A ⧸ I) ⟶ U`
  let I : Ideal A := Ideal.span (Set.range g)
  let Z : Scheme.{u} := Spec (CommRingCat.of (A ⧸ I))
  let f_I : Z ⟶ Spec A := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let i_Z : Z ⟶ U := f_I ≫ hU'.fromSpec
  have hmk_fp : (Ideal.Quotient.mk I).FinitePresentation :=
    RingHom.FinitePresentation.of_surjective (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact Submodule.fg_span (Set.finite_range g))
  have : LocallyOfFinitePresentation f_I :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr hmk_fp
  have : LocallyOfFinitePresentation i_Z := inferInstance
  -- Step 6: Identify `W_et := r_Z ⁻¹ᵁ W₁.basicOpen h ≅ Spec (Localization.Away h ⧸ J_h)`
  let W_h : W₁.Opens := W₁.basicOpen h
  have hW_h : IsAffineOpen W_h := hW'.basicOpen h
  have hWh_le : W_h ≤ W' := W₁.basicOpen_le h
  let B_h := Γ(W₁, W_h)
  have : IsLocalization.Away h B_h := hW'.isLocalization_basicOpen h
  let res_h : B →+* B_h := (W₁.presheaf.map (homOfLE hWh_le).op).hom
  let e_loc : Localization.Away h ≃ₐ[B] B_h :=
    IsLocalization.algEquiv (.powers h) (Localization.Away h) B_h
  have hs_h : W_h ≤ s₁ ⁻¹ᵁ U' := le_trans hWh_le hs'
  have ht_h : W_h ≤ t₁ ⁻¹ᵁ U' := le_trans hWh_le ht'
  let f_s : Spec B_h ⟶ Spec A := Spec.map (s₁.appLE U' W_h hs_h)
  let W_Z := pullback i_Z s₁
  let q_Z : W_Z ⟶ Z := pullback.fst i_Z s₁
  let r_Z : W_Z ⟶ W₁ := pullback.snd i_Z s₁
  let W_et : W_Z.Opens := r_Z ⁻¹ᵁ W_h
  let p_h : W_et.toScheme ⟶ W_h.toScheme :=
    IsOpenImmersion.lift W_h.ι (W_et.ι ≫ r_Z) (by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact x.2)
  have hp_h : p_h ≫ W_h.ι = W_et.ι ≫ r_Z := IsOpenImmersion.lift_fac _ _ _
  have hf_s_comm : hW_h.fromSpec ≫ s₁ = f_s ≫ hU'.fromSpec :=
    (IsAffineOpen.SpecMap_appLE_fromSpec s₁ hU' hW_h hs_h).symm
  have hfwd_comm : (W_et.ι ≫ q_Z) ≫ f_I = (p_h ≫ hW_h.isoSpec.hom) ≫ f_s := by
    rw [← cancel_mono hU'.fromSpec, Category.assoc, Category.assoc, Category.assoc,
      ← hf_s_comm, Category.assoc p_h, IsAffineOpen.isoSpec_hom_fromSpec_assoc,
      ← Category.assoc p_h, hp_h, Category.assoc]
    change W_et.ι ≫ q_Z ≫ i_Z = W_et.ι ≫ r_Z ≫ s₁
    rw [pullback.condition]
  let fwd : W_et.toScheme ⟶ pullback f_I f_s :=
    pullback.lift (W_et.ι ≫ q_Z) (p_h ≫ hW_h.isoSpec.hom) hfwd_comm
  let ι_Z : pullback f_I f_s ⟶ W_Z :=
    pullback.lift (pullback.fst f_I f_s) (pullback.snd f_I f_s ≫ hW_h.fromSpec) (by
      rw [Category.assoc, hf_s_comm, pullback.condition_assoc])
  let bwd : pullback f_I f_s ⟶ W_et.toScheme :=
    IsOpenImmersion.lift W_et.ι ι_Z (by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι]
      change r_Z (ι_Z x) ∈ (W_h : Set W₁)
      have h1 : r_Z (ι_Z x) = hW_h.fromSpec (pullback.snd f_I f_s x) := by
        have hι : ι_Z ≫ r_Z = pullback.snd f_I f_s ≫ hW_h.fromSpec := pullback.lift_snd _ _ _
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hι]
      rw [h1, ← hW_h.range_fromSpec]
      exact Set.mem_range_self _)
  have hbwd_fac : bwd ≫ W_et.ι = ι_Z := IsOpenImmersion.lift_fac _ _ _
  let e_fb : W_et.toScheme ≅ pullback f_I f_s :=
    { hom := fwd
      inv := bwd
      hom_inv_id := by
        rw [← cancel_mono W_et.ι, Category.assoc, hbwd_fac, Category.id_comp]
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
            Category.assoc, IsAffineOpen.isoSpec_hom_fromSpec, hp_h]
      inv_hom_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hbwd_fac,
            pullback.lift_fst, Category.id_comp]
        · rw [Category.assoc, pullback.lift_snd, Category.id_comp,
            ← cancel_mono hW_h.fromSpec, Category.assoc, Category.assoc,
            IsAffineOpen.isoSpec_hom_fromSpec, hp_h, ← Category.assoc, hbwd_fac,
            pullback.lift_snd] }
  let _ : Algebra A B_h := (s₁.appLE U' W_h hs_h).hom.toAlgebra
  let e_pb : pullback f_I f_s ≅ Spec (CommRingCat.of ((A ⧸ I) ⊗[A] B_h)) :=
    pullbackSpecIso A (A ⧸ I) B_h
  let J_h : Ideal (Localization.Away h) :=
    Ideal.span (Set.range (fun i ↦ algebraMap B (Localization.Away h) (σ (g i))))
  have hres_σ : ∀ a : A, e_loc (algebraMap B (Localization.Away h) (σ a)) =
      algebraMap A B_h a := fun a ↦ by
    rw [e_loc.commutes]
    have hmap : s₁.appLE U' W' hs' ≫ W₁.presheaf.map (homOfLE hWh_le).op =
        s₁.appLE U' W_h hs_h := by
      simp only [Scheme.Hom.appLE, Category.assoc, ← Functor.map_comp]
      rfl
    exact congrArg (fun f : Γ(U, U') ⟶ Γ(W₁, W_h) ↦ f a) hmap
  have hmap_J : J_h.map e_loc.toRingHom = I.map (algebraMap A B_h) := by
    simp only [J_h, I, Ideal.map_span]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, (hres_σ (g i)).symm⟩
    · rintro ⟨i, rfl⟩; exact ⟨i, hres_σ (g i)⟩
  let e_ring : (Localization.Away h ⧸ J_h) ≃+* (B_h ⧸ I.map (algebraMap A B_h)) :=
    Ideal.quotientEquiv J_h (I.map (algebraMap A B_h)) e_loc.toRingEquiv hmap_J.symm
  let e_quot : (B_h ⧸ I.map (algebraMap A B_h)) ≃ₐ[A ⧸ I] ((A ⧸ I) ⊗[A] B_h) :=
    Algebra.TensorProduct.quotIdealMapEquivQuotTensor B_h I
  let e_alg : (Localization.Away h ⧸ J_h) ≃+* ((A ⧸ I) ⊗[A] B_h) :=
    e_ring.trans e_quot.toRingEquiv
  let e_et : W_et.toScheme ≅ Spec (CommRingCat.of (Localization.Away h ⧸ J_h)) :=
    e_fb ≪≫ e_pb ≪≫ Scheme.Spec.mapIso e_alg.toCommRingCatIso.op
  let φ_et : A →+* (Localization.Away h ⧸ J_h) :=
    (Ideal.Quotient.mk J_h).comp ((algebraMap B (Localization.Away h)).comp τ)
  have he_et_inv_t : e_et.inv ≫ W_et.ι ≫ r_Z ≫ t₁ =
      Spec.map (CommRingCat.ofHom φ_et) ≫ hU'.fromSpec := by
    have h1 : e_et.inv ≫ W_et.ι ≫ r_Z =
        Spec.map (CommRingCat.ofHom e_alg.symm.toRingHom) ≫
          (pullbackSpecIso A (A ⧸ I) B_h).inv ≫ pullback.snd f_I f_s ≫ hW_h.fromSpec := by
      change (Spec.map (CommRingCat.ofHom e_alg.symm.toRingHom) ≫ e_pb.inv ≫ bwd) ≫
          W_et.ι ≫ r_Z = _
      simp only [Category.assoc]
      rw [← Category.assoc bwd W_et.ι r_Z, hbwd_fac, pullback.lift_snd]
    have h2 : e_et.inv ≫ W_et.ι ≫ r_Z ≫ t₁ =
        Spec.map (CommRingCat.ofHom e_alg.symm.toRingHom) ≫
          Spec.map (CommRingCat.ofHom
            (Algebra.TensorProduct.includeRight (R := A) (A := A ⧸ I) (B := B_h)).toRingHom) ≫
          Spec.map (t₁.appLE U' W_h ht_h) ≫ hU'.fromSpec := by
      rw [← Category.assoc W_et.ι r_Z t₁, ← Category.assoc e_et.inv (W_et.ι ≫ r_Z) t₁,
        h1, Category.assoc, Category.assoc, Category.assoc,
        ← IsAffineOpen.SpecMap_appLE_fromSpec t₁ hU' hW_h ht_h]
      exact congrArg (Spec.map (CommRingCat.ofHom e_alg.symm.toRingHom) ≫ ·)
        (pullbackSpecIso_inv_snd_assoc A (A ⧸ I) B_h
          (Spec.map (t₁.appLE U' W_h ht_h) ≫ hU'.fromSpec))
    rw [h2, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    congr 2
    ext a
    change e_alg.symm (1 ⊗ₜ[A] (t₁.appLE U' W_h ht_h).hom a) =
      Ideal.Quotient.mk J_h (algebraMap B (Localization.Away h) (τ a))
    have hres_τ : (t₁.appLE U' W_h ht_h).hom a =
        e_loc (algebraMap B (Localization.Away h) (τ a)) := by
      rw [e_loc.commutes]
      have hmap : t₁.appLE U' W_h ht_h =
          t₁.appLE U' W' ht' ≫ W₁.presheaf.map (homOfLE hWh_le).op := by
        simp only [Scheme.Hom.appLE, Category.assoc, ← Functor.map_comp]
        rfl
      exact congrArg (fun f : Γ(U, U') ⟶ Γ(W₁, W_h) ↦ f a) hmap
    rw [hres_τ]
    apply e_alg.injective
    rw [RingEquiv.apply_symm_apply]
    change e_quot (Ideal.Quotient.mk (I.map (algebraMap A B_h))
        (e_loc (algebraMap B (Localization.Away h) (τ a)))) =
      1 ⊗ₜ[A] e_loc (algebraMap B (Localization.Away h) (τ a))
    exact Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk B_h I _
  have : Etale (Spec.map (CommRingCat.ofHom φ_et)) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hφ_et
  have : Etale (W_et.ι ≫ r_Z ≫ t₁) := by
    have hfac : W_et.ι ≫ r_Z ≫ t₁ =
        e_et.hom ≫ (Spec.map (CommRingCat.ofHom φ_et) ≫ hU'.fromSpec) := by
      rw [← he_et_inv_t, Iso.hom_inv_id_assoc]
    rw [hfac]
    infer_instance
  -- Step 7: Construct the point `w_Z ∈ W_et` mapping to `u₀`
  have hdisj : Disjoint (Submonoid.powers h : Set B) (𝔮 : Set B) :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime h).mpr hh_not_mem
  let 𝔮_loc : Ideal (Localization.Away h) := Ideal.map (algebraMap B (Localization.Away h)) 𝔮
  have : 𝔮_loc.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (.powers h) (Localization.Away h) 𝔮 ‹_› hdisj
  have hJ_le : J_h ≤ 𝔮_loc := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    refine Ideal.mem_map_of_mem _ ?_
    rw [← Ideal.mem_comap, h𝔮_comap_σ]
    exact hg_mem i
  let 𝔭_et : Ideal (Localization.Away h ⧸ J_h) := Ideal.map (Ideal.Quotient.mk J_h) 𝔮_loc
  have h𝔭_prime : 𝔭_et.IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  let z_et : Spec (CommRingCat.of (Localization.Away h ⧸ J_h)) := ⟨𝔭_et, h𝔭_prime⟩
  let w_Z : W_Z := W_et.ι (e_et.inv z_et)
  have hw_Z : w_Z ∈ W_et := (e_et.inv z_et).2
  have hw_Z_img : (r_Z ≫ t₁) w_Z = u₀ := by
    have h1 : (r_Z ≫ t₁) w_Z = (e_et.inv ≫ W_et.ι ≫ r_Z ≫ t₁) z_et := by
      simp [w_Z]
    rw [h1, he_et_inv_t, Scheme.Hom.comp_apply]
    have hpt_eq : Spec.map (CommRingCat.ofHom φ_et) z_et = hU'.primeIdealOf ⟨u₀, hu₀'⟩ := by
      apply PrimeSpectrum.ext
      change 𝔭_et.comap ((Ideal.Quotient.mk J_h).comp
        ((algebraMap B (Localization.Away h)).comp τ)) = 𝔪'
      rw [← Ideal.comap_comap, ← Ideal.comap_comap]
      have hcomap_mk : 𝔭_et.comap (Ideal.Quotient.mk J_h) = 𝔮_loc := by
        rw [Ideal.comap_map_of_surjective (Ideal.Quotient.mk J_h) Ideal.Quotient.mk_surjective,
          ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hJ_le]
      rw [hcomap_mk]
      have hcomap_loc : 𝔮_loc.comap (algebraMap B (Localization.Away h)) = 𝔮 :=
        IsLocalization.under_map_of_isPrimary_disjoint (.powers h) (Localization.Away h)
          (‹𝔮.IsPrime›.isPrimary) hdisj
      rw [hcomap_loc, h𝔮_comap_τ]
    rw [hpt_eq, hU'.fromSpec_primeIdealOf]
  -- Step 8: Apply Stage 3b (`exists_open_slice_etale_of_local_etale`)
  obtain ⟨V, i_V, hlfp_V, het_V, hmem_V⟩ :=
    exists_open_slice_etale_of_local_etale 𝒳 a₁ ha₁ i_Z W_et w_Z hw_Z
  exact ⟨V, i_V, hlfp_V, het_V, hw_Z_img ▸ hmem_V⟩

/-! ### 4. Stage 4: Main Proof of Artin's Deligne–Mumford Characterization Theorem -/

/-- Pure-proof under standard Lean axioms of **Artin–Laumon–Moret-Bailly's Deligne–Mumford
characterization theorem**:
every locally finitely presented algebraic stack with unramified diagonal admits a locally finitely
presented étale stack atlas and is therefore a locally finitely presented Deligne–Mumford stack. -/
theorem artin_deligneMumford_of_hasUnramifiedDiagonal_proof (𝒳 : SchPseudofunctor.{u})
    (h𝒳 : IsLfpAlgebraicStack 𝒳) [hUnram : HasUnramifiedDiagonal 𝒳] :
    IsLfpDeligneMumfordStack 𝒳 := by
  have : IsInGroupoids 𝒳 := ((satisfiesArtinStackAxiom_iff 𝒳).mp
    h𝒳.isAlgebraicStack.artinStackAxiom).2
  obtain ⟨U, u, hlfp_U, hu_sm⟩ := h𝒳.exists_lfp_smoothAtlas
  -- Stage 1: Symmetric smooth unramified étale atlas on `U ×_𝒳 U`
  obtain ⟨W₁, a₁, ha₁, hs₁_sm, _, ht₁_sm, _, _, hunram_diag, hdiag⟩ :=
    exists_symmetric_smooth_unramified_atlas 𝒳 u hu_sm
  let s₁ : W₁ ⟶ U := yoneda.preimage (a₁ ≫ twoFiberFst 𝒳 u u)
  let t₁ : W₁ ⟶ U := yoneda.preimage (a₁ ≫ twoFiberSnd 𝒳 u u)
  -- Stage 2 + 3: Choose an lfp étale slice `(V_p, i_p)` at every closed point of every affine open
  let ι : Type u :=
    { p : U.Opens × U // ∃ (hU₀ : IsAffineOpen p.1) (hu₀ : p.2 ∈ p.1),
      (hU₀.primeIdealOf ⟨p.2, hu₀⟩).asIdeal.IsMaximal }
  have hex : ∀ p : ι, ∃ (V : Scheme.{u}) (i_V : V ⟶ U),
      LocallyOfFinitePresentation i_V ∧
      Etale (pullback.snd i_V s₁ ≫ t₁) ∧
      p.1.2 ∈ Set.range (pullback.snd i_V s₁ ≫ t₁) := fun p ↦ by
    obtain ⟨hU₀, hu₀, hmax₀⟩ := p.2
    exact exists_local_etale_slice_at_closed 𝒳 a₁ ha₁ hunram_diag hdiag
      p.1.1 hU₀ p.1.2 hu₀ hmax₀
  choose V_p i_p hlfp_p het_p hmem_p using hex
  -- Stage 4: Disjoint union `V := ∐ V_p` with `i_V : V ⟶ U`
  let V : Scheme.{u} := ∐ V_p
  let i_V : V ⟶ U := Sigma.desc i_p
  have hiV_lfp : LocallyOfFinitePresentation i_V := by
    have : IsZariskiLocalAtSource @LocallyOfFinitePresentation.{u} :=
      HasRingHomProperty.instIsZariskiLocalAtSource
    rw [IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFinitePresentation)
      (sigmaOpenCover V_p)]
    intro p
    have hf : (sigmaOpenCover V_p).f p ≫ i_V = i_p p := Sigma.ι_comp_desc i_p p
    rw [hf]
    exact hlfp_p p
  have hV_term_lfp : LocallyOfFinitePresentation (terminal.from V) := by
    have hcomp : terminal.from V = i_V ≫ terminal.from U := terminal.hom_ext _ _
    rw [hcomp]
    infer_instance
  have hWV_et : Etale (pullback.snd i_V s₁ ≫ t₁) := by
    have : IsZariskiLocalAtSource @Etale.{u} := HasRingHomProperty.instIsZariskiLocalAtSource
    let 𝒰 := (sigmaOpenCover V_p).pullback₁ (pullback.fst i_V s₁)
    rw [IsZariskiLocalAtSource.iff_of_openCover (P := @Etale) 𝒰]
    intro (p : ι)
    let q₁ : pullback (pullback.fst i_V s₁) (Sigma.ι V_p p) ⟶ pullback i_V s₁ :=
      pullback.fst (pullback.fst i_V s₁) (Sigma.ι V_p p)
    let q₂ : pullback (pullback.fst i_V s₁) (Sigma.ι V_p p) ⟶ V_p p :=
      pullback.snd (pullback.fst i_V s₁) (Sigma.ι V_p p)
    let fwd : pullback (pullback.fst i_V s₁) (Sigma.ι V_p p) ⟶ pullback (i_p p) s₁ :=
      pullback.lift q₂ (q₁ ≫ pullback.snd i_V s₁)
        (by
          rw [← Sigma.ι_comp_desc i_p p, ← Category.assoc, ← pullback.condition,
            Category.assoc, pullback.condition, ← Category.assoc])
    let j_p : pullback (i_p p) s₁ ⟶ pullback i_V s₁ :=
      pullback.lift (pullback.fst (i_p p) s₁ ≫ Sigma.ι V_p p) (pullback.snd (i_p p) s₁)
        (by rw [Category.assoc, Sigma.ι_comp_desc, pullback.condition])
    let bwd : pullback (i_p p) s₁ ⟶ pullback (pullback.fst i_V s₁) (Sigma.ι V_p p) :=
      pullback.lift j_p (pullback.fst (i_p p) s₁) (by rw [pullback.lift_fst])
    let e_p : pullback (pullback.fst i_V s₁) (Sigma.ι V_p p) ≅ pullback (i_p p) s₁ :=
      { hom := fwd
        inv := bwd
        hom_inv_id := by
          apply pullback.hom_ext
          · apply pullback.hom_ext
            · rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, pullback.lift_fst,
                pullback.lift_fst_assoc, Category.id_comp, ← pullback.condition]
            · rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd,
                pullback.lift_snd, Category.id_comp]
          · rw [Category.assoc, pullback.lift_snd, pullback.lift_fst, Category.id_comp]
        inv_hom_id := by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.id_comp]
          · rw [Category.assoc, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd,
              Category.id_comp] }
    have hfac : 𝒰.f p ≫ pullback.snd i_V s₁ ≫ t₁ = e_p.hom ≫ (pullback.snd (i_p p) s₁ ≫ t₁) := by
      change q₁ ≫ pullback.snd i_V s₁ ≫ t₁ = fwd ≫ pullback.snd (i_p p) s₁ ≫ t₁
      rw [← Category.assoc fwd, pullback.lift_snd, Category.assoc]
    rw [hfac]
    have : IsIso e_p.hom := e_p.isIso_hom
    have : Etale (pullback.snd (i_p p) s₁ ≫ t₁) := het_p p
    exact Etale.etale_comp e_p.hom (pullback.snd (i_p p) s₁ ≫ t₁)
  have hWV_surj : Surjective (pullback.snd i_V s₁ ≫ t₁) := by
    have : Flat (pullback.snd i_V s₁ ≫ t₁) := inferInstance
    have : LocallyOfFinitePresentation (pullback.snd i_V s₁ ≫ t₁) := inferInstance
    have : UniversallyOpen (pullback.snd i_V s₁ ≫ t₁) := UniversallyOpen.of_flat _
    have hopen : IsOpenMap (pullback.snd i_V s₁ ≫ t₁) := Scheme.Hom.isOpenMap _
    let O : U.Opens := ⟨Set.range (pullback.snd i_V s₁ ≫ t₁), hopen.isOpen_range⟩
    have hO_univ : (O : Set U) = Set.univ := by
      refine eq_univ_of_forall_closedInAffine O fun U₀ hU₀ u₀ hu₀ hmax₀ ↦ ?_
      let p : ι := ⟨⟨U₀, u₀⟩, hU₀, hu₀, hmax₀⟩
      obtain ⟨w, hw⟩ := hmem_p p
      let j_p : pullback (i_p p) s₁ ⟶ pullback i_V s₁ :=
        pullback.lift (pullback.fst (i_p p) s₁ ≫ Sigma.ι V_p p) (pullback.snd (i_p p) s₁)
          (by rw [Category.assoc, Sigma.ι_comp_desc, pullback.condition])
      refine ⟨j_p w, ?_⟩
      have hj_snd : j_p ≫ pullback.snd i_V s₁ ≫ t₁ = pullback.snd (i_p p) s₁ ≫ t₁ := by
        rw [← Category.assoc, pullback.lift_snd]
      rw [← Scheme.Hom.comp_apply, hj_snd]
      exact hw
    refine ⟨fun x ↦ ?_⟩
    have hx : x ∈ (O : Set U) := by rw [hO_univ]; trivial
    exact hx
  -- Stage 5: Descend to a global lfp étale stack atlas on `V`
  let v : 𝒳.obj (.mk (op V)) := (𝒳.map i_V.op.toLoc).toFunctor.obj u
  have hv_et : StackEtaleAtlas 𝒳 v :=
    stackEtaleAtlas_of_pullback_etale_surjective 𝒳 hu_sm a₁ ha₁ i_V hWV_et hWV_surj
  exact ⟨⟨h𝒳.isAlgebraicStack.artinStackAxiom, h𝒳.isAlgebraicStack.algSpaceDiagonal,
      V, v, hv_et⟩,
    h𝒳.lfpDiagonal, V, v, hV_term_lfp, hv_et⟩

end TauCeti.AlgebraicGeometry
