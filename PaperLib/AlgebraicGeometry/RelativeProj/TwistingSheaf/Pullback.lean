module

public import PaperLib.AlgebraicGeometry.ProjectiveBundle.Basic
public import PaperLib.AlgebraicGeometry.RelativeProj.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Surjective
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.Map

import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback

/-!
# Pullback Isomorphisms of Twisting Sheaves on Relative `Proj`

For a morphism `φ : B ⟶ A` of graded quasi-coherent algebras on a scheme `X` whose affine sections
carry the irrelevant ideal of `A` into the extension of that of `B`, this module proves the
functorial pullback isomorphism and Picard-class identity for twisting sheaves along
`g = Proj_X(φ) : Proj_X(A) ⟶ Proj_X(B)`:

* Whenever the degree-one standard opens `D_+(b)` (`b ∈ Γ(B₁, U)`) cover `Proj(⨁ k, Γ(B_k, U))`
  over every affine open `U ⊆ X` — and in particular whenever `B` is generated in degree one —
  the canonical comparison morphism `g^* 𝒪_{Proj_X(B)}(n) ⟶ 𝒪_{Proj_X(A)}(n)` is an isomorphism
  for every `n : ℤ` (`CategoryTheory.CommMon.isIso_relativeProjTwistingSheafMap_of_iSup_eq_top`,
  `CategoryTheory.CommMon.isIso_relativeProjTwistingSheafMap`,
  `CategoryTheory.CommMon.relativeProjTwistingSheafIsoOfISup`,
  `CategoryTheory.CommMon.relativeProjTwistingSheafIso`), inducing
  `g^* [𝒪_{Proj_X(B)}(n)] = [𝒪_{Proj_X(A)}(n)]` in `Pic(Proj_X(A))`.
* Specializing to the canonical morphism `Sym_{𝒪_X}(A₁) ⟶ A` when `A` is generated in degree one
  identifies `𝒪_{Proj_X(A)}(n)` and its Picard class with the pullback of `𝒪_{ℙ_X(A₁)}(n)` along
  the closed immersion `Proj_X(A) ↪ ℙ_X(A₁)`.

## Main declarations

* `CategoryTheory.CommMon.isIso_relativeProjTwistingSheafMap_of_iSup_eq_top`,
  `CategoryTheory.CommMon.isIso_relativeProjTwistingSheafMap`,
  `CategoryTheory.CommMon.relativeProjTwistingSheafIsoOfISup`,
  `CategoryTheory.CommMon.relativeProjTwistingSheafIso`,
  `CategoryTheory.CommMon.pullback_relativeProjMap_relativeProjTwistingClass_of_iSup_eq_top`,
  `CategoryTheory.CommMon.pullback_relativeProjMap_relativeProjTwistingClass`: functorial pullback
  isomorphisms and Picard identities along `Proj_X(φ)`.
* In `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra`:
  `isIso_relativeProjTwistingSheafMap_gradedSymmetricAlgebraLift`,
  `pullbackGradedSymmetricAlgebraLiftTwistingSheafIso`, and
  `pullback_relativeProjMap_gradedSymmetricAlgebraLift_twistingClass` for the pullback of
  `𝒪_{ℙ_X(A₁)}(n)` along `Proj_X(A) ↪ ℙ_X(A₁)`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry DirectSum Opposite TopologicalSpace

universe u

namespace CategoryTheory.CommMon

/-! ### Functorial pullback isomorphism of twisting sheaves along morphisms of relative `Proj` -/

section PullbackIso

private lemma homEquiv_app_eq_app_pullbackSections
    {Y Z : Scheme.{u}} (g : Y ⟶ Z) (MB : Z.Modules) (MA : Y.Modules)
    (θ : (Scheme.Modules.pullback g).obj MB ⟶ MA) (W : Z.Opens) (s : Γ(MB, W)) :
    (((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv MB MA θ).app W) s =
      θ.app (g ⁻¹ᵁ W) (g.pullbackSections MB W s) := by
  have hu : (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv MB MA θ =
      (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app MB ≫
        (Scheme.Modules.pushforward g).map θ :=
    (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv_unit MB MA θ
  have happ := ConcreteCategory.congr_hom (congrArg (fun α ↦ α.app W) hu) s
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.pushforward_map_app] at happ
  exact happ.trans (congrArg (θ.app (g ⁻¹ᵁ W)) (g.pullbackSections_apply MB W s)).symm

private lemma pushforward_comp_app_apply
    {Y Z : Scheme.{u}} (g : Y ⟶ Z) {MB : Z.Modules} {MA MC : Y.Modules}
    (η : MB ⟶ (Scheme.Modules.pushforward g).obj MA) (π : MA ⟶ MC)
    (W : Z.Opens) (s : Γ(MB, W)) :
    (η ≫ (Scheme.Modules.pushforward g).map π).app W s =
      π.app (g ⁻¹ᵁ W) (η.app W s) := by
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.pushforward_map_app]
  rfl

private lemma twistingSheafMap_res_chartGenerator
    {R S σ τ : Type u} [CommRing R] [SetLike σ R] [AddSubgroupClass σ R]
    [CommRing S] [SetLike τ S] [AddSubgroupClass τ S]
    {ℬ : ℕ → σ} {𝒜 : ℕ → τ} [GradedRing ℬ] [GradedRing 𝒜]
    (f : ℬ →+*ᵍ 𝒜) (hf : HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant ℬ).map f)
    (n : ℤ) (b : R) (hb : b ∈ ℬ 1)
    {VB : (Proj ℬ).Opens} (hVB : VB ≤ Proj.basicOpen ℬ b)
    {VA : (Proj 𝒜).Opens} (hVA_eq : VA = Proj.map f hf ⁻¹ᵁ VB) :
    (Proj.twistingSheaf 𝒜 n).presheaf.map (eqToHom hVA_eq).op
        ((Proj.twistingSheafMap f hf n).app VB
          (Proj.twistingSheaf.chartGenerator n b hb VB hVB)) =
      Proj.twistingSheaf.chartGenerator n (f b) (Graded.map_mem f hb) VA
        (fun _ hy ↦ hVB (hVA_eq ▸ hy)) := by
  have hc : (Proj.twistingSheafMap f hf n).app VB
        (Proj.twistingSheaf.chartGenerator n b hb VB hVB) =
      Proj.twistingSheaf.chartGenerator n (f b) (Graded.map_mem f hb) (Proj.map f hf ⁻¹ᵁ VB)
        (fun _ hy ↦ hVB hy) :=
    Proj.twistingSheafMap_app_chartGenerator f hf n hb hVB
  rw [hc]
  exact Proj.twistingSheaf.res_chartGenerator n (f b) (Graded.map_mem f hb)
    (Proj.map f hf ⁻¹ᵁ VB) (fun _ hy ↦ hVB hy) (eqToHom hVA_eq)

private lemma bijective_of_chart_generator
    {PA PB CA CB : Scheme.{u}} (g : PA ⟶ PB)
    (MB : PB.Modules) (MA : PA.Modules) [MB.IsQuasicoherent]
    (OB : CB.Modules) (OA : CA.Modules)
    (θ : (Scheme.Modules.pullback g).obj MB ⟶ MA)
    {WB : PB.Opens} (hWB_aff : IsAffineOpen WB) (hWA_aff : IsAffineOpen (g ⁻¹ᵁ WB))
    {VB : CB.Opens} {VA : CA.Opens}
    (πB : Γ(MB, WB) → Γ(OB, VB)) (hπB : Function.Bijective πB)
    (πA : Γ(MA, g ⁻¹ᵁ WB) → Γ(OA, VA)) (hπA : Function.Bijective πA)
    (resB : Γ(PB, WB) → Γ(CB, VB)) (hresB : Function.Bijective resB)
    (resA : Γ(PA, g ⁻¹ᵁ WB) → Γ(CA, VA)) (hresA : Function.Bijective resA)
    (hπB_smul : ∀ (r : Γ(PB, WB)) (m : Γ(MB, WB)), πB (r • m) = resB r • πB m)
    (hπA_smul : ∀ (r : Γ(PA, g ⁻¹ᵁ WB)) (m : Γ(MA, g ⁻¹ᵁ WB)), πA (r • m) = resA r • πA m)
    (genB : Γ(OB, VB)) (genA : Γ(OA, VA))
    (cB : Γ(CB, VB) ≃ₗ[Γ(CB, VB)] Γ(OB, VB)) (hcB : ∀ r, cB r = r • genB)
    (cA : Γ(CA, VA) ≃ₗ[Γ(CA, VA)] Γ(OA, VA)) (hcA : ∀ r, cA r = r • genA)
    (hθ_gen : ∀ gB : Γ(MB, WB), πB gB = genB →
      πA (θ.app (g ⁻¹ᵁ WB) (g.pullbackSections MB WB gB)) = genA) :
    Function.Bijective (θ.app (g ⁻¹ᵁ WB)) := by
  obtain ⟨gB, hgB⟩ := hπB.2 genB
  obtain ⟨p, hp⟩ : ∃ p, g.pullbackSections MB WB gB = p := ⟨_, rfl⟩
  have hspanB : Submodule.span Γ(PB, WB) {gB} = ⊤ := by
    refine eq_top_iff.mpr fun m _ ↦ Submodule.mem_span_singleton.mpr ?_
    obtain ⟨rB, hrB⟩ := hresB.2 (cB.symm (πB m))
    refine ⟨rB, hπB.1 ?_⟩
    rw [hπB_smul, hrB, hgB, ← hcB, cB.apply_symm_apply]
  have hp_gen (x : Γ((Scheme.Modules.pullback g).obj MB, g ⁻¹ᵁ WB)) :
      ∃ rA : Γ(PA, g ⁻¹ᵁ WB), x = rA • p := by
    have hspan := g.span_singleton_pullbackSections_eq_top MB hWB_aff hWA_aff hspanB
    rw [hp] at hspan
    obtain ⟨rA, hrA⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top (x := x))
    exact ⟨rA, hrA.symm⟩
  have hθ_p : πA (θ.app (g ⁻¹ᵁ WB) p) = genA := by
    rw [← hp]
    exact hθ_gen gB hgB
  have hθ_smul (rA : Γ(PA, g ⁻¹ᵁ WB)) :
      πA (θ.app (g ⁻¹ᵁ WB) (rA • p)) = cA (resA rA) := by
    rw [Scheme.Modules.Hom.app_smul, hπA_smul, hθ_p, hcA]
  refine ⟨fun x x' hxx' ↦ ?_, fun t ↦ ?_⟩
  · obtain ⟨rA, rfl⟩ := hp_gen x
    obtain ⟨rA', rfl⟩ := hp_gen x'
    have h' : cA (resA rA) = cA (resA rA') := by
      rw [← hθ_smul rA, ← hθ_smul rA', hxx']
    rw [hresA.1 (cA.injective h')]
  · obtain ⟨rA, hrA⟩ := hresA.2 (cA.symm (πA t))
    refine ⟨rA • p, hπA.1 ?_⟩
    rw [hθ_smul rA, hrA, cA.apply_symm_apply]

private noncomputable def relBasicOpen {X : Scheme.{u}} (C : CommMon (GradedObject ℕ X.Modules))
    [∀ k, (C.X k).IsQuasicoherent] (U : X.AffineZariskiSite)
    (c : ⨁ k, Γ(C.X k, U.toOpens)) : C.relativeProj.Opens :=
  C.relativeProjCover.f U ''ᵁ Proj.basicOpen (C.gradedSectionsGrading U.toOpens) c

private lemma relBasicOpen_le_opensRange {X : Scheme.{u}} (C : CommMon (GradedObject ℕ X.Modules))
    [∀ k, (C.X k).IsQuasicoherent] (U : X.AffineZariskiSite)
    (c : ⨁ k, Γ(C.X k, U.toOpens)) :
    relBasicOpen C U c ≤ (colimit.ι C.relativeProjGluingData.functor U).opensRange :=
  Scheme.Hom.image_le_opensRange _ _

private lemma chartOpen_relBasicOpen_le {X : Scheme.{u}} (C : CommMon (GradedObject ℕ X.Modules))
    [∀ k, (C.X k).IsQuasicoherent] (U : X.AffineZariskiSite)
    (c : ⨁ k, Γ(C.X k, U.toOpens)) :
    colimit.ι C.relativeProjGluingData.functor U ⁻¹ᵁ relBasicOpen C U c ≤
      Proj.basicOpen (C.gradedSectionsGrading U.toOpens) c :=
  (@Scheme.Hom.preimage_image_eq _ _ (C.relativeProjCover.f U)
    (C.isOpenImmersion_relativeProjCover_f U) _).le

private lemma isAffineOpen_relBasicOpen {X : Scheme.{u}} (C : CommMon (GradedObject ℕ X.Modules))
    [∀ k, (C.X k).IsQuasicoherent] (U : X.AffineZariskiSite)
    {c : ⨁ k, Γ(C.X k, U.toOpens)} (hc : c ∈ C.gradedSectionsGrading U.toOpens 1) :
    IsAffineOpen (relBasicOpen C U c) :=
  @IsAffineOpen.image_of_isOpenImmersion _ _ _
    (Proj.isAffineOpen_basicOpen (C.gradedSectionsGrading U.toOpens) c hc one_pos)
    (C.relativeProjCover.f U) (C.isOpenImmersion_relativeProjCover_f U)

variable {X : Scheme.{u}} {A B : CommMon (GradedObject ℕ X.Modules)}
  [∀ n, (A.X n).IsQuasicoherent] [∀ n, (B.X n).IsQuasicoherent] (φ : B ⟶ A)
  (hφ : ∀ U : X.Opens, IsAffineOpen U →
    HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U) ≤
      (HomogeneousIdeal.irrelevant (B.gradedSectionsGrading U)).map
        (CommMon.gradedSectionsGradedHom φ U))

private lemma preimage_relBasicOpen_eq (U : X.AffineZariskiSite)
    (b : ⨁ k, Γ(B.X k, U.toOpens)) :
    CommMon.relativeProjMap φ hφ ⁻¹ᵁ relBasicOpen B U b =
      relBasicOpen A U (CommMon.gradedSectionsGradedHom φ U.toOpens b) := by
  have himg := (@IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
    _ _ _ _ (CommMon.relativeProjMap φ hφ) ((CommMon.relativeProjFunctorMap φ hφ).app U)
    (A.relativeProjCover.f U) (B.relativeProjCover.f U)
    (B.isOpenImmersion_relativeProjCover_f U) (A.isOpenImmersion_relativeProjCover_f U)
    (CommMon.isPullback_relativeProjMap φ hφ U).flip
    (Proj.basicOpen (B.gradedSectionsGrading U.toOpens) b)).symm
  have hpre : ((CommMon.relativeProjFunctorMap φ hφ).app U) ⁻¹ᵁ
      Proj.basicOpen (B.gradedSectionsGrading U.toOpens) b =
      Proj.basicOpen (A.gradedSectionsGrading U.toOpens)
        (CommMon.gradedSectionsGradedHom φ U.toOpens b) :=
    (congrArg (· ⁻¹ᵁ Proj.basicOpen (B.gradedSectionsGrading U.toOpens) b)
      (CommMon.relativeProjFunctorMap_app φ hφ U)).trans
      (Proj.map_preimage_basicOpen (CommMon.gradedSectionsGradedHom φ U.toOpens)
        (hφ U.toOpens U.2) b)
  exact himg.trans (congrArg (A.relativeProjCover.f U ''ᵁ ·) hpre)

private lemma iSup_relBasicOpen_eq_top
    (hB : ∀ U : X.Opens, IsAffineOpen U →
      ⨆ b : B.gradedSectionsGrading U 1, Proj.basicOpen (B.gradedSectionsGrading U) b = ⊤) :
    ⨆ (p : Σ U : X.AffineZariskiSite, B.gradedSectionsGrading U.toOpens 1),
      CommMon.relativeProjMap φ hφ ⁻¹ᵁ relBasicOpen B p.1 p.2.1 = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨U, y, rfl⟩ := A.relativeProjCover.exists_eq x
  let py := (Proj.map (CommMon.gradedSectionsGradedHom φ U.toOpens) (hφ U.toOpens U.2)).base y
  obtain ⟨b, hb⟩ := Opens.mem_iSup.mp ((hB U.toOpens U.2).ge (Set.mem_univ py))
  refine Opens.mem_iSup.mpr ⟨⟨U, b⟩, ?_⟩
  rw [preimage_relBasicOpen_eq φ hφ U b.1]
  refine ⟨y, ?_, rfl⟩
  rwa [← Proj.map_preimage_basicOpen (CommMon.gradedSectionsGradedHom φ U.toOpens)
    (hφ U.toOpens U.2) b.1]

private lemma π_app_relativeProjTwistingSheafMap_app_pullbackSections
    (n : ℤ) (U : X.AffineZariskiSite) (W : B.relativeProj.Opens)
    (s : Γ(B.relativeProjTwistingSheaf n, W)) :
    ((A.relativeProjTwistingSheafGlueData n).π U).app (CommMon.relativeProjMap φ hφ ⁻¹ᵁ W)
        ((CommMon.relativeProjTwistingSheafMap φ hφ n).app (CommMon.relativeProjMap φ hφ ⁻¹ᵁ W)
          ((CommMon.relativeProjMap φ hφ).pullbackSections (B.relativeProjTwistingSheaf n) W s)) =
      (CommMon.relativeProjTwistingSheafMapChart φ hφ n U).app W
        (((B.relativeProjTwistingSheafGlueData n).π U).app W s) := by
  let g : colimit A.relativeProjGluingData.functor ⟶ colimit B.relativeProjGluingData.functor :=
    CommMon.relativeProjMap φ hφ
  let MB : (colimit B.relativeProjGluingData.functor).Modules :=
    (B.relativeProjTwistingSheafGlueData n).glued
  let MA : (colimit A.relativeProjGluingData.functor).Modules :=
    (A.relativeProjTwistingSheafGlueData n).glued
  let θ : (Scheme.Modules.pullback g).obj MB ⟶ MA := CommMon.relativeProjTwistingSheafMap φ hφ n
  let W' : (colimit B.relativeProjGluingData.functor).Opens := W
  let s' : Γ(MB, W') := s
  have hcomp := ConcreteCategory.congr_hom
    (congrArg (fun α ↦ α.app W') (CommMon.homEquiv_relativeProjTwistingSheafMap_comp_π φ hφ n U)) s'
  have hLHS :
      ((((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv MB MA θ) ≫
          (Scheme.Modules.pushforward g).map ((A.relativeProjTwistingSheafGlueData n).π U)).app W')
        s' =
      ((A.relativeProjTwistingSheafGlueData n).π U).app (g ⁻¹ᵁ W')
        (θ.app (g ⁻¹ᵁ W') (g.pullbackSections MB W' s')) :=
    (pushforward_comp_app_apply g _ ((A.relativeProjTwistingSheafGlueData n).π U) W' s').trans
      (congrArg (((A.relativeProjTwistingSheafGlueData n).π U).app (g ⁻¹ᵁ W'))
        (homEquiv_app_eq_app_pullbackSections g MB MA θ W' s'))
  have hRHS :
      (((B.relativeProjTwistingSheafGlueData n).π U ≫
          CommMon.relativeProjTwistingSheafMapChart φ hφ n U).app W') s' =
      (CommMon.relativeProjTwistingSheafMapChart φ hφ n U).app W'
        (((B.relativeProjTwistingSheafGlueData n).π U).app W' s') := by
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  exact hLHS.symm.trans (hcomp.trans hRHS)

private theorem bijective_relativeProjTwistingSheafMap_app_relBasicOpen
    (U : X.AffineZariskiSite) (b : B.gradedSectionsGrading U.toOpens 1) (n : ℤ) :
    Function.Bijective
      ((CommMon.relativeProjTwistingSheafMap φ hφ n).app
        (CommMon.relativeProjMap φ hφ ⁻¹ᵁ relBasicOpen B U b.1)) := by
  let g := CommMon.relativeProjMap φ hφ
  let φU := CommMon.gradedSectionsGradedHom φ U.toOpens
  let hφU := hφ U.toOpens U.2
  let WB : B.relativeProj.Opens := relBasicOpen B U b.1
  have hWB_aff : IsAffineOpen WB := isAffineOpen_relBasicOpen B U b.2
  have hWA_aff : IsAffineOpen (g ⁻¹ᵁ WB) := by
    rw [show g ⁻¹ᵁ WB = relBasicOpen A U (φU b.1) from preimage_relBasicOpen_eq φ hφ U b.1]
    exact isAffineOpen_relBasicOpen A U (Graded.map_mem φU b.2)
  have hWB_range : WB ≤ (colimit.ι B.relativeProjGluingData.functor U).opensRange :=
    relBasicOpen_le_opensRange B U b.1
  have hWA_range : g ⁻¹ᵁ WB ≤ (colimit.ι A.relativeProjGluingData.functor U).opensRange := by
    rw [show g ⁻¹ᵁ WB = relBasicOpen A U (φU b.1) from preimage_relBasicOpen_eq φ hφ U b.1]
    exact relBasicOpen_le_opensRange A U (φU b.1)
  let VB : (Proj (B.gradedSectionsGrading U.toOpens)).Opens :=
    colimit.ι B.relativeProjGluingData.functor U ⁻¹ᵁ WB
  let VA : (Proj (A.gradedSectionsGrading U.toOpens)).Opens :=
    colimit.ι A.relativeProjGluingData.functor U ⁻¹ᵁ (g ⁻¹ᵁ WB)
  have hVB_le : VB ≤ Proj.basicOpen (B.gradedSectionsGrading U.toOpens) b.1 :=
    chartOpen_relBasicOpen_le B U b.1
  have hVA_eq_map : VA = Proj.map φU hφU ⁻¹ᵁ VB :=
    congrArg (· ⁻¹ᵁ WB) (CommMon.ι_relativeProjMap φ hφ U)
  have hVA_le : VA ≤ Proj.basicOpen (A.gradedSectionsGrading U.toOpens) (φU b.1) :=
    fun _ hy ↦ hVB_le (hVA_eq_map ▸ hy)
  have hresB_bij : Function.Bijective ((colimit.ι B.relativeProjGluingData.functor U).app WB) := by
    have : IsOpenImmersion (colimit.ι B.relativeProjGluingData.functor U) :=
      B.isOpenImmersion_relativeProjCover_f U
    have := (colimit.ι B.relativeProjGluingData.functor U).isIso_app WB hWB_range
    exact ConcreteCategory.bijective_of_isIso _
  have hresA_bij :
      Function.Bijective ((colimit.ι A.relativeProjGluingData.functor U).app (g ⁻¹ᵁ WB)) := by
    have : IsOpenImmersion (colimit.ι A.relativeProjGluingData.functor U) :=
      A.isOpenImmersion_relativeProjCover_f U
    have := (colimit.ι A.relativeProjGluingData.functor U).isIso_app (g ⁻¹ᵁ WB) hWA_range
    exact ConcreteCategory.bijective_of_isIso _
  exact bijective_of_chart_generator g
    (B.relativeProjTwistingSheaf n) (A.relativeProjTwistingSheaf n)
    (Proj.twistingSheaf (B.gradedSectionsGrading U.toOpens) n)
    (Proj.twistingSheaf (A.gradedSectionsGrading U.toOpens) n)
    (CommMon.relativeProjTwistingSheafMap φ hφ n)
    hWB_aff hWA_aff
    (((B.relativeProjTwistingSheafGlueData n).π U).app WB)
    ((B.relativeProjTwistingSheafGlueData n).bijective_π_app
      (B.bijective_relativeProjTwistingSheafGlueData_map_app n) hWB_range)
    (((A.relativeProjTwistingSheafGlueData n).π U).app (g ⁻¹ᵁ WB))
    ((A.relativeProjTwistingSheafGlueData n).bijective_π_app
      (A.bijective_relativeProjTwistingSheafGlueData_map_app n) hWA_range)
    ((colimit.ι B.relativeProjGluingData.functor U).app WB) hresB_bij
    ((colimit.ι A.relativeProjGluingData.functor U).app (g ⁻¹ᵁ WB)) hresA_bij
    (fun r m ↦ Scheme.Modules.Hom.app_smul ((B.relativeProjTwistingSheafGlueData n).π U) r m)
    (fun r m ↦ Scheme.Modules.Hom.app_smul ((A.relativeProjTwistingSheafGlueData n).π U) r m)
    (Proj.twistingSheaf.chartGenerator n b.1 b.2 VB hVB_le)
    (Proj.twistingSheaf.chartGenerator n (φU b.1) (Graded.map_mem φU b.2) VA hVA_le)
    (Proj.twistingSheaf.chartSectionsLinearEquiv n b.1 b.2 VB hVB_le)
    (fun r ↦ Proj.twistingSheaf.chartSectionsLinearEquiv_apply n b.1 b.2 VB hVB_le r)
    (Proj.twistingSheaf.chartSectionsLinearEquiv n (φU b.1) (Graded.map_mem φU b.2) VA hVA_le)
    (fun r ↦ Proj.twistingSheaf.chartSectionsLinearEquiv_apply n (φU b.1)
      (Graded.map_mem φU b.2) VA hVA_le r)
    (fun gB hgB ↦ (π_app_relativeProjTwistingSheafMap_app_pullbackSections φ hφ n U WB gB).trans
      ((congrArg ((CommMon.relativeProjTwistingSheafMapChart φ hφ n U).app WB) hgB).trans
        ((CommMon.relativeProjTwistingSheafMapChart_app_apply φ hφ n U WB _).trans
          (twistingSheafMap_res_chartGenerator φU hφU n b.1 b.2 hVB_le hVA_eq_map))))

/-- **Pullback isomorphism of twisting sheaves along `Proj_X(φ)` (chartwise covering form).** If
over every affine open `U` of `X` the degree-one standard opens `D_+(b)` (`b ∈ Γ(B₁, U)`) cover
`Proj (⨁ k, Γ(B_k, U))`, then for every `n : ℤ` the canonical twisting-sheaf comparison morphism
`CommMon.relativeProjTwistingSheafMap φ hφ n` is an isomorphism of `𝒪_{Proj_X(A)}`-modules. -/
theorem isIso_relativeProjTwistingSheafMap_of_iSup_eq_top
    (hB : ∀ U : X.Opens, IsAffineOpen U →
      ⨆ b : B.gradedSectionsGrading U 1, Proj.basicOpen (B.gradedSectionsGrading U) b = ⊤)
    (n : ℤ) :
    IsIso (CommMon.relativeProjTwistingSheafMap φ hφ n) :=
  (CommMon.relativeProjTwistingSheafMap φ hφ n).isIso_of_bijective_app
    (U := fun p : (Σ U : X.AffineZariskiSite, B.gradedSectionsGrading U.toOpens 1) ↦
      CommMon.relativeProjMap φ hφ ⁻¹ᵁ relBasicOpen B p.1 p.2.1)
    (fun p ↦ by
      rw [preimage_relBasicOpen_eq φ hφ p.1 p.2.1]
      exact isAffineOpen_relBasicOpen A p.1 (Graded.map_mem _ p.2.2))
    (iSup_relBasicOpen_eq_top φ hφ hB)
    fun p ↦ bijective_relativeProjTwistingSheafMap_app_relBasicOpen φ hφ p.1 p.2 n

/-- **Pullback isomorphism of twisting sheaves along `Proj_X(φ)`** when `B` is generated in degree
one: for every `n : ℤ`, `CommMon.relativeProjTwistingSheafMap φ hφ n` is an isomorphism. -/
theorem isIso_relativeProjTwistingSheafMap (hB : B.IsGeneratedInDegreeOne) (n : ℤ) :
    IsIso (CommMon.relativeProjTwistingSheafMap φ hφ n) :=
  isIso_relativeProjTwistingSheafMap_of_iSup_eq_top φ hφ
    (fun U hU ↦ Proj.iSup_basicOpen_eq_top_of_adjoin_eq_top _
      (CommMon.isGeneratedInDegreeOne_iff.mp hB U hU)) n

/-- Canonical `𝒪_{Proj_X(A)}`-module isomorphism
`g^* 𝒪_{Proj_X(B)}(n) ≅ 𝒪_{Proj_X(A)}(n)` along `g = CommMon.relativeProjMap φ hφ` when the
degree-one standard opens cover every affine chart of `B`. -/
noncomputable def relativeProjTwistingSheafIsoOfISup
    (hB : ∀ U : X.Opens, IsAffineOpen U →
      ⨆ b : B.gradedSectionsGrading U 1, Proj.basicOpen (B.gradedSectionsGrading U) b = ⊤)
    (n : ℤ) :
    (Scheme.Modules.pullback (CommMon.relativeProjMap φ hφ)).obj
        (B.relativeProjTwistingSheaf n) ≅
      A.relativeProjTwistingSheaf n :=
  @asIso _ _ _ _ (CommMon.relativeProjTwistingSheafMap φ hφ n)
    (isIso_relativeProjTwistingSheafMap_of_iSup_eq_top φ hφ hB n)

/-- Definitional expansion of `CommMon.relativeProjTwistingSheafIsoOfISup`. -/
theorem relativeProjTwistingSheafIsoOfISup_def
    (hB : ∀ U : X.Opens, IsAffineOpen U →
      ⨆ b : B.gradedSectionsGrading U 1, Proj.basicOpen (B.gradedSectionsGrading U) b = ⊤)
    (n : ℤ) :
    relativeProjTwistingSheafIsoOfISup φ hφ hB n =
      @asIso _ _ _ _ (CommMon.relativeProjTwistingSheafMap φ hφ n)
        (isIso_relativeProjTwistingSheafMap_of_iSup_eq_top φ hφ hB n) := by
  rfl

/-- The forward morphism of `relativeProjTwistingSheafIsoOfISup` is
`CommMon.relativeProjTwistingSheafMap φ hφ n`. -/
@[simp, grind =]
theorem relativeProjTwistingSheafIsoOfISup_hom
    (hB : ∀ U : X.Opens, IsAffineOpen U →
      ⨆ b : B.gradedSectionsGrading U 1, Proj.basicOpen (B.gradedSectionsGrading U) b = ⊤)
    (n : ℤ) :
    (relativeProjTwistingSheafIsoOfISup φ hφ hB n).hom =
      CommMon.relativeProjTwistingSheafMap φ hφ n := by
  rw [relativeProjTwistingSheafIsoOfISup_def]
  exact @asIso_hom _ _ _ _ (CommMon.relativeProjTwistingSheafMap φ hφ n)
    (isIso_relativeProjTwistingSheafMap_of_iSup_eq_top φ hφ hB n)

/-- Canonical `𝒪_{Proj_X(A)}`-module isomorphism
`g^* 𝒪_{Proj_X(B)}(n) ≅ 𝒪_{Proj_X(A)}(n)` along `g = CommMon.relativeProjMap φ hφ` when `B` is
generated in degree one. -/
noncomputable def relativeProjTwistingSheafIso (hB : B.IsGeneratedInDegreeOne) (n : ℤ) :
    (Scheme.Modules.pullback (CommMon.relativeProjMap φ hφ)).obj
        (B.relativeProjTwistingSheaf n) ≅
      A.relativeProjTwistingSheaf n :=
  @asIso _ _ _ _ (CommMon.relativeProjTwistingSheafMap φ hφ n)
    (isIso_relativeProjTwistingSheafMap φ hφ hB n)

/-- Definitional expansion of `CommMon.relativeProjTwistingSheafIso`. -/
theorem relativeProjTwistingSheafIso_def (hB : B.IsGeneratedInDegreeOne) (n : ℤ) :
    relativeProjTwistingSheafIso φ hφ hB n =
      @asIso _ _ _ _ (CommMon.relativeProjTwistingSheafMap φ hφ n)
        (isIso_relativeProjTwistingSheafMap φ hφ hB n) := by
  rfl

/-- The forward morphism of `relativeProjTwistingSheafIso` is
`CommMon.relativeProjTwistingSheafMap φ hφ n`. -/
@[simp, grind =]
theorem relativeProjTwistingSheafIso_hom (hB : B.IsGeneratedInDegreeOne) (n : ℤ) :
    (relativeProjTwistingSheafIso φ hφ hB n).hom =
      CommMon.relativeProjTwistingSheafMap φ hφ n := by
  rw [relativeProjTwistingSheafIso_def]
  exact @asIso_hom _ _ _ _ (CommMon.relativeProjTwistingSheafMap φ hφ n)
    (isIso_relativeProjTwistingSheafMap φ hφ hB n)

/-- **Picard pullback identity along `Proj_X(φ)` (chartwise covering form).** When degree-one
standard opens cover every affine chart of both `B` and `A`, pulling back
`[𝒪_{Proj_X(B)}(n)]` along `CommMon.relativeProjMap φ hφ` gives `[𝒪_{Proj_X(A)}(n)]` for every
`n : ℤ`. -/
theorem pullback_relativeProjMap_relativeProjTwistingClass_of_iSup_eq_top
    (hB : ∀ U : X.Opens, IsAffineOpen U →
      ⨆ b : B.gradedSectionsGrading U 1, Proj.basicOpen (B.gradedSectionsGrading U) b = ⊤)
    (hA : ∀ U : X.Opens, IsAffineOpen U →
      ⨆ a : A.gradedSectionsGrading U 1, Proj.basicOpen (A.gradedSectionsGrading U) a = ⊤)
    (n : ℤ) :
    TauCeti.AlgebraicGeometry.LineBundleClass.pullback (CommMon.relativeProjMap φ hφ)
        (B.relativeProjTwistingClassOfISup hB n) =
      A.relativeProjTwistingClassOfISup hA n := by
  rw [relativeProjTwistingClassOfISup_def, relativeProjTwistingClassOfISup_def,
    TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk]
  exact TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff.mpr
    ⟨relativeProjTwistingSheafIsoOfISup φ hφ hB n⟩

/-- **Picard pullback identity along `Proj_X(φ)`.** When both `B` and `A` are generated in degree
one, pulling back `[𝒪_{Proj_X(B)}(n)]` along `CommMon.relativeProjMap φ hφ` gives
`[𝒪_{Proj_X(A)}(n)]` in `Pic(Proj_X(A))` for every `n : ℤ`. -/
theorem pullback_relativeProjMap_relativeProjTwistingClass
    (hB : B.IsGeneratedInDegreeOne) (hA : A.IsGeneratedInDegreeOne) (n : ℤ) :
    TauCeti.AlgebraicGeometry.LineBundleClass.pullback (CommMon.relativeProjMap φ hφ)
        (B.relativeProjTwistingClass hB n) =
      A.relativeProjTwistingClass hA n := by
  rw [relativeProjTwistingClass_def, relativeProjTwistingClass_def,
    TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk]
  exact TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff.mpr
    ⟨relativeProjTwistingSheafIso φ hφ hB n⟩

end PullbackIso

end CategoryTheory.CommMon

namespace TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra

open _root_.AlgebraicGeometry

section SymmetricAlgebraPullback

variable {X : Scheme.{u}} (A : GradedQuasicoherentAlgebra X)

/-- For a graded quasi-coherent algebra `A` generated in degree one, the twisting-sheaf comparison
morphism along the canonical closed immersion `Proj_X(A) ↪ ℙ_X(A₁)` induced by
`Sym_{𝒪_X}(A₁) ⟶ A` is an isomorphism in every degree `n : ℤ`. -/
theorem isIso_relativeProjTwistingSheafMap_gradedSymmetricAlgebraLift
    (hA : A.obj.IsGeneratedInDegreeOne) (n : ℤ) :
    IsIso (CommMon.relativeProjTwistingSheafMap
      (gradedSymmetricAlgebraLift (𝟙 (degreeOne.obj A))).hom
      (fun U hU ↦ HomogeneousIdeal.irrelevant_le_map_of_grade_subset_range _
        (grade_subset_range_gradedSymmetricAlgebraLift A U hU
          (CommMon.isGeneratedInDegreeOne_iff_adjoin_zero_union_one_eq_top.mp hA U hU)))
      n) :=
  CommMon.isIso_relativeProjTwistingSheafMap _ _
    (X.isGeneratedInDegreeOne_gradedSymmetricAlgebra (degreeOne.obj A)) n

/-- Canonical `𝒪_{Proj_X(A)}`-module isomorphism
`ι_A^* 𝒪_{ℙ_X(A₁)}(n) ≅ 𝒪_{Proj_X(A)}(n)` along the canonical closed immersion
`ι_A : Proj_X(A) ↪ ℙ_X(A₁)` when `A` is generated in degree one. -/
noncomputable def pullbackGradedSymmetricAlgebraLiftTwistingSheafIso
    (hA : A.obj.IsGeneratedInDegreeOne) (n : ℤ) :
    (Scheme.Modules.pullback
      (CommMon.relativeProjMap (gradedSymmetricAlgebraLift (𝟙 (degreeOne.obj A))).hom
        fun U hU ↦ HomogeneousIdeal.irrelevant_le_map_of_grade_subset_range _
          (grade_subset_range_gradedSymmetricAlgebraLift A U hU
            (CommMon.isGeneratedInDegreeOne_iff_adjoin_zero_union_one_eq_top.mp hA U hU)))).obj
      (X.projectiveBundleTwistingSheaf (degreeOne.obj A) n) ≅
      A.obj.relativeProjTwistingSheaf n :=
  CommMon.relativeProjTwistingSheafIso
    (gradedSymmetricAlgebraLift (𝟙 (degreeOne.obj A))).hom
    (fun U hU ↦ HomogeneousIdeal.irrelevant_le_map_of_grade_subset_range _
      (grade_subset_range_gradedSymmetricAlgebraLift A U hU
        (CommMon.isGeneratedInDegreeOne_iff_adjoin_zero_union_one_eq_top.mp hA U hU)))
    (X.isGeneratedInDegreeOne_gradedSymmetricAlgebra (degreeOne.obj A)) n

/-- Definitional expansion of `pullbackGradedSymmetricAlgebraLiftTwistingSheafIso`. -/
theorem pullbackGradedSymmetricAlgebraLiftTwistingSheafIso_def
    (hA : A.obj.IsGeneratedInDegreeOne) (n : ℤ) :
    pullbackGradedSymmetricAlgebraLiftTwistingSheafIso A hA n =
      CommMon.relativeProjTwistingSheafIso
        (gradedSymmetricAlgebraLift (𝟙 (degreeOne.obj A))).hom
        (fun U hU ↦ HomogeneousIdeal.irrelevant_le_map_of_grade_subset_range _
          (grade_subset_range_gradedSymmetricAlgebraLift A U hU
            (CommMon.isGeneratedInDegreeOne_iff_adjoin_zero_union_one_eq_top.mp hA U hU)))
        (X.isGeneratedInDegreeOne_gradedSymmetricAlgebra (degreeOne.obj A)) n := by
  rfl

/-- The forward morphism of `pullbackGradedSymmetricAlgebraLiftTwistingSheafIso` is
`CommMon.relativeProjTwistingSheafMap`. -/
@[simp, grind =]
theorem pullbackGradedSymmetricAlgebraLiftTwistingSheafIso_hom
    (hA : A.obj.IsGeneratedInDegreeOne) (n : ℤ) :
    (pullbackGradedSymmetricAlgebraLiftTwistingSheafIso A hA n).hom =
      CommMon.relativeProjTwistingSheafMap
        (gradedSymmetricAlgebraLift (𝟙 (degreeOne.obj A))).hom
        (fun U hU ↦ HomogeneousIdeal.irrelevant_le_map_of_grade_subset_range _
          (grade_subset_range_gradedSymmetricAlgebraLift A U hU
            (CommMon.isGeneratedInDegreeOne_iff_adjoin_zero_union_one_eq_top.mp hA U hU)))
        n := by
  rw [pullbackGradedSymmetricAlgebraLiftTwistingSheafIso_def]
  exact CommMon.relativeProjTwistingSheafIso_hom _ _ _ n

/-- Pulling back the projective-bundle twisting class `[𝒪_{ℙ_X(A₁)}(n)]` along the canonical closed
immersion `Proj_X(A) ↪ ℙ_X(A₁)` recovers `[𝒪_{Proj_X(A)}(n)]` in `Pic(Proj_X(A))` for every
`n : ℤ`. -/
theorem pullback_relativeProjMap_gradedSymmetricAlgebraLift_twistingClass
    (hA : A.obj.IsGeneratedInDegreeOne) (n : ℤ) :
    LineBundleClass.pullback
        (CommMon.relativeProjMap (gradedSymmetricAlgebraLift (𝟙 (degreeOne.obj A))).hom
          fun U hU ↦ HomogeneousIdeal.irrelevant_le_map_of_grade_subset_range _
            (grade_subset_range_gradedSymmetricAlgebraLift A U hU
              (CommMon.isGeneratedInDegreeOne_iff_adjoin_zero_union_one_eq_top.mp hA U hU)))
        (X.projectiveBundleTwistingClass (degreeOne.obj A) n) =
      A.obj.relativeProjTwistingClass hA n := by
  have hcl :
      (X.projectiveBundleTwistingClass (degreeOne.obj A) n :
        LineBundleClass ((gradedSymmetricAlgebra X).obj (degreeOne.obj A)).obj.relativeProj) =
      ((gradedSymmetricAlgebra X).obj (degreeOne.obj A)).obj.relativeProjTwistingClass
        (X.isGeneratedInDegreeOne_gradedSymmetricAlgebra (degreeOne.obj A)) n := by
    rw [Scheme.projectiveBundleTwistingClass_def, CommMon.relativeProjTwistingClass_def]
    rfl
  exact (congrArg (LineBundleClass.pullback _) hcl).trans
    (CommMon.pullback_relativeProjMap_relativeProjTwistingClass
      (gradedSymmetricAlgebraLift (𝟙 (degreeOne.obj A))).hom
      (fun U hU ↦ HomogeneousIdeal.irrelevant_le_map_of_grade_subset_range _
        (grade_subset_range_gradedSymmetricAlgebraLift A U hU
          (CommMon.isGeneratedInDegreeOne_iff_adjoin_zero_union_one_eq_top.mp hA U hU)))
      (X.isGeneratedInDegreeOne_gradedSymmetricAlgebra (degreeOne.obj A)) hA n)

end SymmetricAlgebraPullback

end TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra
