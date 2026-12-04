module

public import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.PencilSmoothness
public import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.CurveSeesaw
public import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.CurveCohomology
public import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.CurveFiniteness
public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.AlgebraicGeometry.Scheme.SectionsBaseChange

/-!
# Geometrically Integral Curve Pencil via Upper Semicontinuity

Starting from the smooth integral pencil family `p : 𝒞 ⟶ B` constructed in `PencilSmoothness`, we
pass to the nonempty open locus `B' ⊆ B` where `h⁰(𝒞_b, 𝒪) < 2` via two-affine Grauert upper
semicontinuity (`isOpen_h0_lt_of_twoAffineGrauert`). On `B'`, every fibre has `H⁰(𝒞_b, 𝒪) = κ(b)`,
hence is geometrically connected (by flat base change of global sections and sheaf gluing of
idempotents) and therefore geometrically integral (since `p` is smooth). Every `K`-rational fibre
is then a smooth, proper, geometrically integral curve over `K` with a `K`-rational point over `x₀`,
and `f : 𝒞' ⟶ X` admits a section on a nonempty open `U_X ⊆ X`.

## Main declaration

* `TauCeti.AlgebraicGeometry.AbelianVariety.exists_smooth_curve_pencil`: produces a smooth, proper,
  geometrically integral curve pencil `p : 𝒞 ⟶ B` over a nonempty integral smooth Noetherian base
  `B` with section `σ` over `x₀`, morphism `f : 𝒞 ⟶ X` admitting a section `s_X` on a nonempty open
  `U_X ⊆ X`, finite projection `π : 𝒞 ⟶ ℙ¹_K ×_K B`, and every `K`-rational fibre a smooth proper
  geometrically integral curve over `K`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

noncomputable section

section CurvePencilHelpers

/-- A nonempty scheme whose ring of global sections is isomorphic to a field is connected. -/
private lemma connectedSpace_of_ringEquiv_field {L : Type u} [Field L] {Z : Scheme.{u}}
    [Nonempty Z] (e : L ≃+* Γ(Z, ⊤)) : ConnectedSpace Z := by
  refine { toPreconnectedSpace := ⟨fun U V hU hV hUV hUne hVne ↦ ?_⟩, toNonempty := inferInstance }
  by_contra hdisj
  rw [Set.not_nonempty_iff_eq_empty] at hdisj
  rw [Set.univ_inter] at hUne hVne hdisj
  let U' : Z.Opens := ⟨U, hU⟩
  let V' : Z.Opens := ⟨V, hV⟩
  let cov : Bool → Z.Opens := fun b ↦ if b then U' else V'
  let sf : ∀ b : Bool, Γ(Z, cov b) := fun b ↦
    match b with
    | true => (1 : Γ(Z, U'))
    | false => (0 : Γ(Z, V'))
  have hUV_bot : U' ⊓ V' = ⊥ := by
    ext z
    exact ⟨fun hz ↦ by change z ∈ U ∩ V at hz; rwa [hdisj] at hz, False.elim⟩
  have hVU_bot : V' ⊓ U' = ⊥ := by rw [inf_comm]; exact hUV_bot
  have hcompat : TopCat.Presheaf.IsCompatible Z.sheaf.1 cov sf := by
    intro i j
    cases i <;> cases j
    · rfl
    · have : Subsingleton (Z.sheaf.obj.obj (op (cov false ⊓ cov true))) := by
        change Subsingleton Γ(Z, V' ⊓ U'); rw [hVU_bot]; infer_instance
      exact Subsingleton.elim _ _
    · have : Subsingleton (Z.sheaf.obj.obj (op (cov true ⊓ cov false))) := by
        change Subsingleton Γ(Z, U' ⊓ V'); rw [hUV_bot]; infer_instance
      exact Subsingleton.elim _ _
    · rfl
  have hcover : (⊤ : Z.Opens) ≤ iSup cov := fun z _ ↦ by
    rcases hUV (Set.mem_univ z) with hzU | hzV
    · exact Opens.mem_iSup.mpr ⟨true, hzU⟩
    · exact Opens.mem_iSup.mpr ⟨false, hzV⟩
  obtain ⟨s, hs_spec, hs_uniq⟩ :=
    Z.sheaf.existsUnique_gluing' cov ⊤ (fun _ ↦ homOfLE le_top) hcover sf hcompat
  let s' : Γ(Z, ⊤) := s
  have hs_true : (Z.presheaf.map (homOfLE le_top : U' ⟶ ⊤).op).hom s' = 1 := hs_spec true
  have hs_false : (Z.presheaf.map (homOfLE le_top : V' ⟶ ⊤).op).hom s' = 0 := hs_spec false
  have hs_idem : s' * s' = s' := hs_uniq (s' * s') fun b ↦ by
    cases b
    · change (Z.presheaf.map (homOfLE le_top : V' ⟶ ⊤).op).hom (s' * s') = 0
      rw [map_mul, hs_false, mul_zero]
    · change (Z.presheaf.map (homOfLE le_top : U' ⟶ ⊤).op).hom (s' * s') = 1
      rw [map_mul, hs_true, mul_one]
  have hs_ne0 : s' ≠ 0 := by
    intro h0
    obtain ⟨u, hu⟩ := hUne
    have h1 : (1 : Γ(Z, U')) = 0 := by
      rw [← hs_true, h0, map_zero]
    have hg := congrArg (fun a ↦ (Z.presheaf.germ U' u hu).hom a) h1
    rw [map_one, map_zero] at hg
    exact one_ne_zero hg
  have hs_ne1 : s' ≠ 1 := by
    intro h1
    obtain ⟨v, hv⟩ := hVne
    have h0 : (0 : Γ(Z, V')) = 1 := by
      rw [← hs_false, h1, map_one]
    have hg := congrArg (fun a ↦ (Z.presheaf.germ V' v hv).hom a) h0
    rw [map_zero, map_one] at hg
    exact zero_ne_one hg
  have hmul0 : e.symm s' * (e.symm s' - 1) = 0 := by
    rw [mul_sub, mul_one, ← map_mul, hs_idem, sub_self]
  rcases mul_eq_zero.mp hmul0 with h0 | h1
  · exact hs_ne0 (e.symm.injective (h0.trans (map_zero e.symm).symm))
  · exact hs_ne1 (e.symm.injective ((sub_eq_zero.mp h1).trans (map_one e.symm).symm))

/-- A proper morphism `f : Y ⟶ Spec k` over a field `k` with a section and bijective
`f.appTop` is geometrically connected. -/
private lemma geometricallyConnected_of_appTop_bijective_of_section
    {k : Type u} [Field k] {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k))
    [IsProper f] {σ : Spec (.of k) ⟶ Y} (hσ : σ ≫ f = 𝟙 (Spec (.of k)))
    (hbij : Function.Bijective f.appTop) :
    GeometricallyConnected f := by
  constructor
  intro L _ y Z fst snd H
  let σZ : Spec (.of L) ⟶ Z :=
    H.lift (y ≫ σ) (𝟙 (Spec (.of L)))
      (by rw [Category.assoc, hσ, Category.comp_id, Category.id_comp])
  have : Nonempty Z := ⟨σZ (IsLocalRing.closedPoint L)⟩
  have hflat_y : Flat y := by
    have hy_eq : y = Spec.map (Scheme.Spec.preimage y).unop := (Scheme.Spec.map_preimage y).symm
    rw [hy_eq, Flat.SpecMap_iff]
    let _ : Algebra k L := (Scheme.Spec.preimage y).unop.hom.toAlgebra
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  have : CompactSpace Y := compactSpace_of_universallyClosed f
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated f
  have hpush : IsPushout f.appTop y.appTop fst.appTop snd.appTop := by
    have h := isIso_pushoutSection_of_isQuasiSeparated_of_flat_right H
      (US := ⊤) (UT := ⊤) (UX := ⊤) (UY := ⊤)
      (by simp) (by simp) (by simp) (isAffineOpen_top _) (isAffineOpen_top _)
      isCompact_univ isQuasiSeparated_univ
    have happ {A B : Scheme.{u}} (i : A ⟶ B) :
        i.appLE ⊤ ⊤ (by simp) = i.appTop := i.appLE_eq_app
    simpa only [happ] using (isIso_pushoutSection_iff _ _ _ _).mp h
  have : IsIso f.appTop := (ConcreteCategory.isIso_iff_bijective f.appTop).mpr hbij
  have : IsIso snd.appTop := hpush.isIso_inr_of_isIso
  let e : L ≃+* Γ(Z, ⊤) :=
    (Scheme.ΓSpecIso (.of L)).symm.commRingCatIsoToRingEquiv.trans
      (asIso snd.appTop).commRingCatIsoToRingEquiv
  exact connectedSpace_of_ringEquiv_field e

/-- The canonical isomorphism `(Scheme.Modules.pullback f).obj (InvertibleSheaf.trivial X).obj ≅
(InvertibleSheaf.trivial Y).obj`. -/
private def pullbackTrivialIso {Y X : Scheme.{u}} (f : Y ⟶ X) :
    (Scheme.Modules.pullback f).obj (InvertibleSheaf.trivial X).obj ≅
      (InvertibleSheaf.trivial Y).obj :=
  (Scheme.Modules.pullback f).mapIso (InvertibleSheaf.trivialObjIsoUnit X) ≪≫
    Scheme.Modules.pullbackObjUnitIso f ≪≫
    (InvertibleSheaf.trivialObjIsoUnit Y).symm

/-- Linear equivalence identifying `H⁰(Y, 𝒪_Y)` with `Γ(Y, ⊤)` over a field `k`. -/
private def cohomologyZeroTrivialEquivTop (k : Type u) [Field k] (Y : Scheme.{u})
    [Y.Over (Spec (.of k))] :
    let _ : Algebra k Γ(Y, ⊤) := ((Y.baseRingToStructurePresheaf k).app (op ⊤)).hom.toAlgebra
    Cohomology (InvertibleSheaf.trivial Y).obj 0 ≃ₗ[k] Γ(Y, ⊤) :=
  (trivialCohomologyBaseLinearEquiv k Y 0).trans
    ((cohomologyZeroBaseLinearEquiv k Y (SheafOfModules.unit Y.ringCatSheaf)).trans
      (structureSheafSectionsBaseLinearEquiv k Y))

/-- If `(Y ↘ Spec k).appTop` is bijective, then `dim_k H⁰(Y, 𝒪_Y) = 1`. -/
private lemma finrank_cohomology_zero_trivial_eq_one_of_appTop_bijective
    {k : Type u} [Field k] (Y : Scheme.{u}) [Y.Over (Spec (.of k))]
    (hbij : Function.Bijective (Y ↘ Spec (.of k)).appTop) :
    Module.finrank k (Cohomology (InvertibleSheaf.trivial Y).obj 0) = 1 := by
  let eTop : k ≃+* Γ(Y, ⊤) :=
    (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv.trans
      (RingEquiv.ofBijective (Y ↘ Spec (.of k)).appTop.hom hbij)
  let _ : Algebra k Γ(Y, ⊤) := ((Y.baseRingToStructurePresheaf k).app (op ⊤)).hom.toAlgebra
  let eLin : k ≃ₗ[k] Γ(Y, ⊤) :=
    { toFun := eTop
      invFun := eTop.symm
      left_inv := eTop.left_inv
      right_inv := eTop.right_inv
      map_add' := eTop.map_add
      map_smul' := fun c a ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, map_mul, eTop, RingEquiv.trans_apply,
          RingEquiv.ofBijective_apply]
        change (Y ↘ Spec (.of k)).appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom c) * _ =
          ((Y.baseRingToStructurePresheaf k).app (op ⊤)).hom c * _
        rw [Scheme.baseRingToStructurePresheaf_app_top]
        change _ = Scheme.Modules.baseRingToGlobalSections k Y c * _
        rw [Scheme.Modules.baseRingToGlobalSections_apply] }
  let e0 := (cohomologyZeroTrivialEquivTop k Y).trans eLin.symm
  exact e0.finrank_eq.trans (Module.finrank_self k)

/-- Conversely, if `Y ↘ Spec k` has a section, `H⁰(Y, 𝒪_Y)` is finite-dimensional over `k`, and
`dim_k H⁰(Y, 𝒪_Y) < 2`, then `(Y ↘ Spec k).appTop` is bijective. -/
private lemma appTop_bijective_of_finrank_cohomology_zero_lt_two
    {k : Type u} [Field k] (Y : Scheme.{u}) [Y.Over (Spec (.of k))]
    {σ : Spec (.of k) ⟶ Y} (hσ : σ ≫ (Y ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
    (hfin : Module.Finite k (Cohomology (InvertibleSheaf.trivial Y).obj 0))
    (hlt : Module.finrank k (Cohomology (InvertibleSheaf.trivial Y).obj 0) < 2) :
    Function.Bijective (Y ↘ Spec (.of k)).appTop := by
  let _ : Algebra k Γ(Y, ⊤) := ((Y.baseRingToStructurePresheaf k).app (op ⊤)).hom.toAlgebra
  let e0 : Cohomology (InvertibleSheaf.trivial Y).obj 0 ≃ₗ[k] Γ(Y, ⊤) :=
    cohomologyZeroTrivialEquivTop k Y
  have hfinTop : Module.Finite k Γ(Y, ⊤) := Module.Finite.equiv e0
  have hdim_lt : Module.finrank k Γ(Y, ⊤) < 2 := by
    rw [← e0.finrank_eq]; exact hlt
  have hcomp_app : (Y ↘ Spec (.of k)).appTop ≫ σ.appTop = 𝟙 Γ(Spec (.of k), ⊤) := by
    rw [← Scheme.Hom.comp_appTop, hσ, Scheme.Hom.id_appTop]
  have happ_inj : Function.Injective (Y ↘ Spec (.of k)).appTop :=
    Function.LeftInverse.injective (g := σ.appTop) fun x ↦ by
      change ((Y ↘ Spec (.of k)).appTop ≫ σ.appTop) x = x
      rw [hcomp_app]; rfl
  have halg_eq : ∀ c : k,
      algebraMap k Γ(Y, ⊤) c = (Y ↘ Spec (.of k)).appTop ((Scheme.ΓSpecIso (.of k)).inv c) := by
    intro c
    change ((Y.baseRingToStructurePresheaf k).app (op ⊤)).hom c = _
    rw [Scheme.baseRingToStructurePresheaf_app_top]
    exact Scheme.Modules.baseRingToGlobalSections_apply k Y c
  have halg_inj : Function.Injective (Algebra.linearMap k Γ(Y, ⊤)) := by
    intro a b hab
    change algebraMap k Γ(Y, ⊤) a = algebraMap k Γ(Y, ⊤) b at hab
    rw [halg_eq, halg_eq] at hab
    have hinv_inj := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).1
    exact hinv_inj (happ_inj hab)
  have hle : Module.finrank k k ≤ Module.finrank k Γ(Y, ⊤) :=
    LinearMap.finrank_le_finrank_of_injective halg_inj
  rw [Module.finrank_self] at hle
  have hdim_eq : Module.finrank k Γ(Y, ⊤) = 1 := by omega
  have halg_bij : Function.Bijective (Algebra.linearMap k Γ(Y, ⊤)) :=
    ⟨halg_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_self, hdim_eq])).mp halg_inj⟩
  refine ⟨happ_inj, fun y ↦ ?_⟩
  obtain ⟨c, hc⟩ := halg_bij.2 y
  exact ⟨(Scheme.ΓSpecIso (.of k)).inv c, by rw [← halg_eq]; exact hc⟩

/-- The generic fibre of a smooth morphism with a section between integral schemes is integral. -/
private lemma isIntegral_genericFiber {𝒞 B : Scheme.{u}} [IsIntegral 𝒞] [IsIntegral B]
    (p : 𝒞 ⟶ B) [Smooth p] {σ : B ⟶ 𝒞} (hσ : σ ≫ p = 𝟙 B) :
    IsIntegral (p.fiber (genericPoint B)) := by
  let η : B := genericPoint B
  have hp_surj : Function.Surjective p := fun b ↦
    ⟨σ b, by change (σ ≫ p) b = b; rw [hσ]; rfl⟩
  have hp_gen : p (genericPoint 𝒞) = η := by
    have hgp : IsGenericPoint (p (genericPoint 𝒞)) (Set.univ : Set B) := by
      rw [IsGenericPoint, Set.eq_univ_iff_forall]
      intro b
      obtain ⟨c, rfl⟩ := hp_surj b
      have hc : c ∈ closure ({genericPoint 𝒞} : Set 𝒞) := by
        rw [genericPoint_spec 𝒞]; trivial
      exact image_closure_subset_closure_image p.continuous ⟨c, hc, rfl⟩ |> fun h ↦ by
        simpa only [Set.image_singleton] using h
    exact hgp.eq (genericPoint_spec B)
  have hξ_mem : genericPoint 𝒞 ∈ Set.range (p.fiberι η) := by
    rw [p.range_fiberι η]
    exact hp_gen
  obtain ⟨ξ, hξ⟩ := hξ_mem
  have hξ_gen : ∀ U : Set (p.fiber η), IsOpen U → U.Nonempty → ξ ∈ U := by
    intro U hU hUne
    obtain ⟨O, hO, rfl⟩ := (p.fiberι η).isEmbedding.isOpen_iff.mp hU
    obtain ⟨u, hu⟩ := hUne
    have hO_ne : O.Nonempty := ⟨p.fiberι η u, hu⟩
    have hgen_O : genericPoint 𝒞 ∈ O := by
      have : (O ∩ {genericPoint 𝒞}).Nonempty := by
        obtain ⟨x, hxO⟩ := hO_ne
        have hx_cl : x ∈ closure ({genericPoint 𝒞} : Set 𝒞) := by
          rw [genericPoint_spec 𝒞]; trivial
        exact mem_closure_iff.mp hx_cl O hO hxO
      obtain ⟨y, hyO, hy_eq⟩ := this
      rwa [Set.mem_singleton_iff.mp hy_eq] at hyO
    change p.fiberι η ξ ∈ O
    rwa [hξ]
  have : IrreducibleSpace (p.fiber η) :=
    { toPreirreducibleSpace := ⟨fun U V hU hV hUne hVne ↦ by
        rw [Set.univ_inter] at hUne hVne
        exact ⟨ξ, trivial, hξ_gen U hU hUne, hξ_gen V hV hVne⟩⟩
      toNonempty := ⟨ξ⟩ }
  have : ConnectedSpace (p.fiber η) := inferInstance
  have hsm_fib : Smooth (p.fiberToSpecResidueField η) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback p (B.fromSpecResidueField η))
      inferInstance
  have : IsLocallyNoetherian (p.fiber η) :=
    LocallyOfFiniteType.isLocallyNoetherian (p.fiberToSpecResidueField η)
  have : ∀ z : p.fiber η, IsRegularLocalRing ((p.fiber η).presheaf.stalk z) :=
    isRegularLocalRing_stalk_of_smooth (p.fiberToSpecResidueField η)
  exact isIntegral_of_connected_of_isRegularLocalRing_stalk (p.fiber η)

/-- Local two-affine Grauert data for the trivial sheaf `𝒪_𝒞` along a flat morphism `p : 𝒞 ⟶ B`
factoring finitely through `ℙ¹_K ×_K B`. -/
private lemma hasLocalTwoAffineGrauertData_trivial_of_finite_to_prod
    {K : Type u} [Field K] {𝒞 B : Scheme.{u}} [B.Over (Spec (.of K))]
    [IsLocallyNoetherian B] (p : 𝒞 ⟶ B) [Flat p]
    (π : 𝒞 ⟶ pullback (projectiveLine K ↘ Spec (.of K)) (B ↘ Spec (.of K)))
    (hπp : π ≫ pullback.snd (projectiveLine K ↘ Spec (.of K)) (B ↘ Spec (.of K)) = p)
    [IsFinite π] :
    HasLocalTwoAffineGrauertData p (InvertibleSheaf.trivial 𝒞).obj := by
  intro V
  have : IsNoetherianRing Γ(B, V.1) := IsLocallyNoetherian.component_noetherian V
  obtain ⟨πV, hπV_over, hπV_fin⟩ :=
    exists_affine_finite_to_projectiveLine_of_finite_to_prod p π hπp V
  have : πV.IsOver (Spec (.of Γ(B, V.1))) := (Scheme.Hom.isOver_iff _).mpr hπV_over
  have : Flat ((p ⁻¹ᵁ V.1 : Scheme.{u}) ↘ Spec (.of Γ(B, V.1))) := by
    change Flat ((p ∣_ V.1) ≫ V.2.isoSpec.hom)
    infer_instance
  exact exists_two_affine_grauert_data_of_isFinite_to_projectiveLine πV
    ((Scheme.Modules.pullback (p ⁻¹ᵁ V.1).ι).obj (InvertibleSheaf.trivial 𝒞).obj)

/-- Finite-dimensionality of `H⁰(𝒞_b, 𝒪)` over `κ(b)` for every fibre of `p : 𝒞 ⟶ B` admitting a
finite morphism `π : 𝒞 ⟶ ℙ¹_K ×_K B`. -/
private lemma moduleFinite_fiber_cohomology_zero_trivial
    {K : Type u} [Field K] {𝒞 B : Scheme.{u}} [B.Over (Spec (.of K))]
    (p : 𝒞 ⟶ B) [Flat p]
    (π : 𝒞 ⟶ pullback (projectiveLine K ↘ Spec (.of K)) (B ↘ Spec (.of K)))
    (hπp : π ≫ pullback.snd (projectiveLine K ↘ Spec (.of K)) (B ↘ Spec (.of K)) = p)
    [IsFinite π] (b : B) :
    Module.Finite (B.residueField b) (Cohomology (InvertibleSheaf.trivial (p.fiber b)).obj 0) := by
  let fκ : Spec (B.residueField b) ⟶ Spec (.of K) := B.fromSpecResidueField b ≫ (B ↘ Spec (.of K))
  let φκ : CommRingCat.of K ⟶ B.residueField b := (Scheme.Spec.preimage fκ).unop
  let _ : Algebra K (B.residueField b) := φκ.hom.toAlgebra
  have hκ_spec : fκ = Spec.map (CommRingCat.ofHom (algebraMap K (B.residueField b))) :=
    (Scheme.Spec.map_preimage fκ).symm
  have hP := projectiveLine.isPullback_baseChangeProjection K (B.residueField b)
  let q₁ : p.fiber b ⟶ projectiveLine K :=
    p.fiberι b ≫ π ≫ pullback.fst (projectiveLine K ↘ Spec (.of K)) (B ↘ Spec (.of K))
  have hfib_cond : p.fiberι b ≫ p = p.fiberToSpecResidueField b ≫ B.fromSpecResidueField b :=
    pullback.condition
  have hw : q₁ ≫ (projectiveLine K ↘ Spec (.of K)) =
      p.fiberToSpecResidueField b ≫
        Spec.map (CommRingCat.ofHom (algebraMap K (B.residueField b))) := by
    dsimp only [q₁]
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc π, hπp,
      ← Category.assoc, hfib_cond, Category.assoc]
    exact congrArg (p.fiberToSpecResidueField b ≫ ·) hκ_spec
  let πb : p.fiber b ⟶ projectiveLine (B.residueField b) :=
    hP.lift q₁ (p.fiberToSpecResidueField b) hw
  have hπb_fst : πb ≫ projectiveLine.baseChangeProjection K (B.residueField b) = q₁ :=
    hP.lift_fst _ _ hw
  have hπb_snd :
      πb ≫ (projectiveLine (B.residueField b) ↘ Spec (.of (B.residueField b))) =
        p.fiberToSpecResidueField b :=
    hP.lift_snd _ _ hw
  have : πb.IsOver (Spec (.of (B.residueField b))) := (Scheme.Hom.isOver_iff _).mpr hπb_snd
  have hπb_fin : IsFinite πb := by
    let jP : projectiveLine (B.residueField b) ⟶
        pullback (projectiveLine K ↘ Spec (.of K)) (B ↘ Spec (.of K)) :=
      pullback.lift (projectiveLine.baseChangeProjection K (B.residueField b))
        ((projectiveLine (B.residueField b) ↘ Spec (.of (B.residueField b))) ≫
          B.fromSpecResidueField b)
        (by rw [hP.w, Category.assoc]; exact congrArg (_ ≫ ·) hκ_spec.symm)
    have hpb_jP : IsPullback jP
        (projectiveLine (B.residueField b) ↘ Spec (.of (B.residueField b)))
        (pullback.snd (projectiveLine K ↘ Spec (.of K)) (B ↘ Spec (.of K)))
        (B.fromSpecResidueField b) := by
      refine IsPullback.of_right (h₁₂ := pullback.fst (projectiveLine K ↘ Spec (.of K))
        (B ↘ Spec (.of K))) ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
      have hw' : B.fromSpecResidueField b ≫ (B ↘ Spec (.of K)) =
          Spec.map (CommRingCat.ofHom (algebraMap K (B.residueField b))) := hκ_spec
      simpa only [jP, pullback.lift_fst, hw'] using hP
    have hπb_jP : πb ≫ jP = p.fiberι b ≫ π := by
      apply pullback.hom_ext
      · simpa only [Category.assoc, jP, pullback.lift_fst] using hπb_fst
      · calc (πb ≫ jP) ≫ pullback.snd _ _
            = (πb ≫ (projectiveLine (B.residueField b) ↘ Spec (.of (B.residueField b)))) ≫
                B.fromSpecResidueField b := by
                rw [Category.assoc, pullback.lift_snd, ← Category.assoc]
          _ = p.fiberToSpecResidueField b ≫ B.fromSpecResidueField b := by rw [hπb_snd]
          _ = p.fiberι b ≫ p := hfib_cond.symm
          _ = (p.fiberι b ≫ π) ≫ pullback.snd _ _ := by rw [Category.assoc, hπp]
    have houter : IsPullback (p.fiberι b)
        (πb ≫ (projectiveLine (B.residueField b) ↘ Spec (.of (B.residueField b))))
        (π ≫ pullback.snd (projectiveLine K ↘ Spec (.of K)) (B ↘ Spec (.of K)))
        (B.fromSpecResidueField b) := by
      rw [hπb_snd, hπp]
      exact IsPullback.of_hasPullback p (B.fromSpecResidueField b)
    have hpb_πb : IsPullback (p.fiberι b) πb π jP :=
      houter.of_bot hπb_jP.symm hpb_jP
    exact MorphismProperty.of_isPullback hpb_πb ‹IsFinite π›
  have : Flat (p.fiberToSpecResidueField b) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback p (B.fromSpecResidueField b))
      inferInstance
  obtain ⟨_, _, _, _, _, _, _, _, _, hfin0, _⟩ :=
    exists_two_affine_grauert_data_of_isFinite_to_projectiveLine πb
      (InvertibleSheaf.trivial (p.fiber b)).obj
  exact hfin0

end CurvePencilHelpers

section CurvePencilMain

/-- **Smooth geometrically integral curve pencil**: given a normal integral projective variety
`X ↪ ℙᴺ` of dimension `g ≥ 2` over an algebraically closed field `K` with a smooth `K`-rational
point `x₀` mapped to `coordPointZero K N`, there exists a smooth, proper, geometrically integral
morphism `p : 𝒞 ⟶ B` between integral Noetherian `K`-schemes with `B` nonempty and smooth over `K`,
a section `σ : B ⟶ 𝒞` over `x₀`, a `K`-morphism `f : 𝒞 ⟶ X` admitting a section `s_X` on a nonempty
open `U_X ⊆ X`, a finite `B`-morphism `π : 𝒞 ⟶ ℙ¹_K ×_K B`, and every `K`-rational fibre `C_b` of
`p` is a smooth proper geometrically integral curve over `K` with a `K`-rational point `c₀` lying
over `b ≫ σ`. -/
theorem exists_smooth_curve_pencil {K : Type u} [Field K] [IsAlgClosed K]
    {N g : ℕ} (hg : 2 ≤ g) {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsIntegral X] [IsNormalScheme X]
    [AlgebraicGeometry.IsNoetherian X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    (i_X : X ⟶ projSpace K N) [IsClosedImmersion i_X] [i_X.IsOver (Spec (.of K))]
    (x₀ : Spec (.of K) ⟶ X)
    (hx₀_over : x₀ ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K)))
    (hx₀_emb : x₀ ≫ i_X = coordPointZero K N)
    (hx₀_reg : x₀ (IsLocalRing.closedPoint K) ∈ X.regularLocus)
    (hdim : topologicalKrullDim X = g) :
    ∃ (B : Scheme.{u}) (_ : B.Over (Spec (.of K)))
      (_ : IsIntegral B) (_ : AlgebraicGeometry.IsNoetherian B)
      (_ : Smooth (B ↘ Spec (.of K))) (_ : Nonempty B)
      (𝒞 : Scheme.{u}) (_ : 𝒞.Over (Spec (.of K)))
      (_ : IsIntegral 𝒞) (_ : AlgebraicGeometry.IsNoetherian 𝒞)
      (p : 𝒞 ⟶ B) (_ : p.IsOver (Spec (.of K))) (_ : IsProper p) (_ : Smooth p)
      (_ : GeometricallyIntegral p)
      (σ : B ⟶ 𝒞) (f : 𝒞 ⟶ X) (_ : f.IsOver (Spec (.of K)))
      (π : 𝒞 ⟶ pullback (projectiveLine K ↘ Spec (.of K)) (B ↘ Spec (.of K)))
      (_ : IsFinite π)
      (U_X : X.Opens) (_ : Nonempty U_X)
      (s_X : (U_X : Scheme.{u}) ⟶ 𝒞),
      σ ≫ p = 𝟙 B ∧
      σ ≫ f = (B ↘ Spec (.of K)) ≫ x₀ ∧
      π ≫ pullback.snd (projectiveLine K ↘ Spec (.of K)) (B ↘ Spec (.of K)) = p ∧
      s_X ≫ f = U_X.ι ∧
      ∀ (b : Spec (.of K) ⟶ B), b ≫ (B ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) →
        ∃ (C : Scheme.{u}) (_ : C.Over (Spec (.of K))) (ι_b : C ⟶ 𝒞) (c₀ : Spec (.of K) ⟶ C),
          IsPullback ι_b (C ↘ Spec (.of K)) p b ∧
          c₀ ≫ (C ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) ∧
          c₀ ≫ ι_b = b ≫ σ ∧
          C.IsCurveOver K ∧
          (∀ z : C, IsRegularLocalRing (C.presheaf.stalk z)) ∧
          GeometricallyIntegral (C ↘ Spec (.of K)) := by
  -- Step 1: Obtain the smooth integral pencil family `p : 𝒞 ⟶ B`.
  obtain ⟨B, hB_over, hB_int, hB_noeth, hB_sm, hB_ne,
    𝒞, h𝒞_over, h𝒞_int, h𝒞_noeth, p, hp_over, hp_prop, hp_sm,
    σ, f, hf_over, π, hπ_fin, U_𝒞, V_𝒞,
    hσ_p, hσ_f, hπ_snd, hU_dense, hU_openImm, hσ_V, hV_etale⟩ :=
    exists_smooth_integral_pencil_family hg i_X x₀ hx₀_over hx₀_emb hx₀_reg hdim
  -- Step 2: Open locus `B_open ⊆ B` where `h⁰(𝒞_b, 𝒪) < 2`, containing `genericPoint B`.
  have hG : HasLocalTwoAffineGrauertData p (InvertibleSheaf.trivial 𝒞).obj :=
    hasLocalTwoAffineGrauertData_trivial_of_finite_to_prod p π hπ_snd
  have hB_open_isOpen : IsOpen {b : B | fiberHDim p (InvertibleSheaf.trivial 𝒞).obj 0 b < 2} :=
    isOpen_h0_lt_of_twoAffineGrauert p (InvertibleSheaf.trivial 𝒞).obj hG 2
  let B_open : B.Opens := ⟨{b : B | fiberHDim p (InvertibleSheaf.trivial 𝒞).obj 0 b < 2},
    hB_open_isOpen⟩
  have hfib_dim_eq (b : B) :
      fiberHDim p (InvertibleSheaf.trivial 𝒞).obj 0 b =
        Module.finrank (B.residueField b)
          (Cohomology (InvertibleSheaf.trivial (p.fiber b)).obj 0) := by
    rw [fiberHDim_eq]
    exact Scheme.Modules.finrank_cohomology_congr (B.residueField b)
      (pullbackTrivialIso (p.fiberι b)) 0
  have hfib_sec (b : B) :
      ∃ σ_b : Spec (B.residueField b) ⟶ p.fiber b,
        σ_b ≫ p.fiberToSpecResidueField b = 𝟙 (Spec (B.residueField b)) := by
    refine ⟨pullback.lift (B.fromSpecResidueField b ≫ σ) (𝟙 _) ?_, pullback.lift_snd _ _ _⟩
    rw [Category.assoc, hσ_p, Category.comp_id, Category.id_comp]
  have hfib_prop (b : B) : IsProper (p.fiberToSpecResidueField b) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback p (B.fromSpecResidueField b)) hp_prop
  have hη_mem : genericPoint B ∈ B_open := by
    change fiberHDim p (InvertibleSheaf.trivial 𝒞).obj 0 (genericPoint B) < 2
    rw [hfib_dim_eq]
    obtain ⟨σ_η, hσ_η⟩ := hfib_sec (genericPoint B)
    have hbij : Function.Bijective (p.fiberToSpecResidueField (genericPoint B)).appTop :=
      @TauCeti.AlgebraicGeometry.appTop_bijective_of_section
        (B.residueField (genericPoint B)) _ _ _ _
        (isIntegral_genericFiber p hσ_p)
        (hfib_prop (genericPoint B)).toUniversallyClosed hσ_η
    rw [finrank_cohomology_zero_trivial_eq_one_of_appTop_bijective
      (k := B.residueField (genericPoint B)) (p.fiber (genericPoint B)) hbij]
    exact Nat.one_lt_two
  -- Step 3: Restrict the family to `B' := B_open`.
  let B' : Scheme.{u} := (B_open : Scheme.{u})
  let _ : B'.Over (Spec (.of K)) := ⟨B_open.ι ≫ (B ↘ Spec (.of K))⟩
  have hB'_ne : Nonempty B' := ⟨⟨genericPoint B, hη_mem⟩⟩
  have hB'_int : IsIntegral B' := isIntegral_of_isOpenImmersion B_open.ι
  have hB'_noeth : AlgebraicGeometry.IsNoetherian B' := by
    have : NoetherianSpace B' := B_open.ι.isOpenEmbedding.isInducing.noetherianSpace
    exact ⟨⟩
  have hB'_sm : Smooth (B' ↘ Spec (.of K)) := by
    change Smooth (B_open.ι ≫ (B ↘ Spec (.of K))); infer_instance
  let 𝒞' : Scheme.{u} := (p ⁻¹ᵁ B_open : Scheme.{u})
  let p' : 𝒞' ⟶ B' := p ∣_ B_open
  let _ : 𝒞'.Over (Spec (.of K)) := ⟨p' ≫ (B' ↘ Spec (.of K))⟩
  have hp'_over : p'.IsOver (Spec (.of K)) := ⟨rfl⟩
  have hp'_prop : IsProper p' :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict p B_open).flip hp_prop
  have hp'_sm : Smooth p' :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict p B_open).flip hp_sm
  have hσ'_range : Set.range (B_open.ι ≫ σ) ⊆ Set.range (p ⁻¹ᵁ B_open).ι := by
    rintro _ ⟨b, rfl⟩
    rw [Scheme.Opens.range_ι]
    change p (σ (B_open.ι b)) ∈ B_open
    have : p (σ (B_open.ι b)) = (σ ≫ p) (B_open.ι b) := rfl
    rw [this, hσ_p]; exact b.2
  let σ' : B' ⟶ 𝒞' := IsOpenImmersion.lift (p ⁻¹ᵁ B_open).ι (B_open.ι ≫ σ) hσ'_range
  have hσ'_ι : σ' ≫ (p ⁻¹ᵁ B_open).ι = B_open.ι ≫ σ :=
    IsOpenImmersion.lift_fac (p ⁻¹ᵁ B_open).ι (B_open.ι ≫ σ) hσ'_range
  have hσ'_p' : σ' ≫ p' = 𝟙 B' := by
    rw [← cancel_mono B_open.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hσ'_ι,
      Category.assoc, hσ_p, Category.comp_id, Category.id_comp]
  have h𝒞'_ne : Nonempty 𝒞' := ⟨σ' ⟨genericPoint B, hη_mem⟩⟩
  have h𝒞'_int : IsIntegral 𝒞' := isIntegral_of_isOpenImmersion (p ⁻¹ᵁ B_open).ι
  have h𝒞'_noeth : AlgebraicGeometry.IsNoetherian 𝒞' := by
    have : NoetherianSpace 𝒞' := (p ⁻¹ᵁ B_open).ι.isOpenEmbedding.isInducing.noetherianSpace
    exact ⟨⟩
  let f' : 𝒞' ⟶ X := (p ⁻¹ᵁ B_open).ι ≫ f
  have hσ'_f' : σ' ≫ f' = (B' ↘ Spec (.of K)) ≫ x₀ := by
    dsimp only [f']
    rw [← Category.assoc, hσ'_ι, Category.assoc, hσ_f, ← Category.assoc]
    rfl
  have hf'_over : f'.IsOver (Spec (.of K)) := ⟨by
    change ((p ⁻¹ᵁ B_open).ι ≫ f) ≫ (X ↘ Spec (.of K)) = p' ≫ B_open.ι ≫ (B ↘ Spec (.of K))
    rw [Category.assoc, hf_over.comp_over, ← hp_over.comp_over, ← Category.assoc,
      ← morphismRestrict_ι p B_open, Category.assoc]⟩
  -- Step 4: Geometric integrality of `p'`.
  have hp'_gc : GeometricallyConnected p' := by
    rw [GeometricallyConnected.iff_geometricallyConnected_fiber]
    intro b'
    let b : B := B_open.ι b'
    have : IsIso (B_open.ι.stalkMap b') :=
      ((IsOpenImmersion.iff_isIso_stalkMap (f := B_open.ι)).mp inferInstance).2 b'
    have hres_iso : IsIso (B_open.ι.residueFieldMap b') := inferInstance
    have hpb_b' : IsPullback (p'.fiberι b' ≫ (p ⁻¹ᵁ B_open).ι)
        (p'.fiberToSpecResidueField b' ≫ Spec.map (B_open.ι.residueFieldMap b'))
        p (B.fromSpecResidueField b) := by
      have h1 : IsPullback (p'.fiberι b' ≫ (p ⁻¹ᵁ B_open).ι) (p'.fiberToSpecResidueField b')
          p (B'.fromSpecResidueField b' ≫ B_open.ι) :=
        (IsPullback.of_hasPullback p' (B'.fromSpecResidueField b')).paste_horiz
          (isPullback_morphismRestrict p B_open).flip
      have hspec : Spec.map (B_open.ι.residueFieldMap b') ≫ B.fromSpecResidueField b =
          B'.fromSpecResidueField b' ≫ B_open.ι :=
        Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField B_open.ι b'
      exact h1.of_iso (Iso.refl _) (Iso.refl _)
        (asIso (Spec.map (B_open.ι.residueFieldMap b'))) (Iso.refl _)
        (by simp) (by simp) (by simp) (by simp [hspec])
    have hb_lt : Module.finrank (B.residueField b)
        (Cohomology (InvertibleSheaf.trivial (p.fiber b)).obj 0) < 2 := by
      rw [← hfib_dim_eq]; exact b'.2
    have hb_fin : Module.Finite (B.residueField b)
        (Cohomology (InvertibleSheaf.trivial (p.fiber b)).obj 0) :=
      moduleFinite_fiber_cohomology_zero_trivial p π hπ_snd b
    obtain ⟨σ_b, hσ_b⟩ := hfib_sec b
    have hbij_b : Function.Bijective (p.fiberToSpecResidueField b).appTop :=
      appTop_bijective_of_finrank_cohomology_zero_lt_two
        (k := B.residueField b) (p.fiber b) hσ_b hb_fin hb_lt
    have hgc_b : GeometricallyConnected (p.fiberToSpecResidueField b) :=
      @geometricallyConnected_of_appTop_bijective_of_section (B.residueField b) _ _
        (p.fiberToSpecResidueField b) (hfib_prop b) _ hσ_b hbij_b
    let e_fib : p'.fiber b' ≅ p.fiber b := hpb_b'.isoPullback
    have he_snd : e_fib.hom ≫ p.fiberToSpecResidueField b =
        p'.fiberToSpecResidueField b' ≫ Spec.map (B_open.ι.residueFieldMap b') :=
      hpb_b'.isoPullback_hom_snd
    have hpb_iso : IsPullback e_fib.hom (p'.fiberToSpecResidueField b')
        (p.fiberToSpecResidueField b) (Spec.map (B_open.ι.residueFieldMap b')) :=
      IsPullback.of_horiz_isIso ⟨he_snd⟩
    exact MorphismProperty.of_isPullback hpb_iso hgc_b
  have hp'_gi : GeometricallyIntegral p' := Smooth.geometricallyIntegral p'
  -- Step 5: Restrict `π` and `V_𝒞` to `𝒞'`.
  let P1B := pullback (projectiveLine K ↘ Spec (.of K)) (B ↘ Spec (.of K))
  let P1B' := pullback (projectiveLine K ↘ Spec (.of K)) (B' ↘ Spec (.of K))
  let jP : P1B' ⟶ P1B :=
    pullback.map (projectiveLine K ↘ Spec (.of K)) (B' ↘ Spec (.of K))
      (projectiveLine K ↘ Spec (.of K)) (B ↘ Spec (.of K))
      (𝟙 (projectiveLine K)) B_open.ι (𝟙 (Spec (.of K))) (by simp) (by simp; rfl)
  have hpb_jP : IsPullback jP (pullback.snd (projectiveLine K ↘ Spec (.of K)) (B' ↘ Spec (.of K)))
      (pullback.snd (projectiveLine K ↘ Spec (.of K)) (B ↘ Spec (.of K))) B_open.ι := by
    refine IsPullback.of_right
      (h₁₂ := pullback.fst (projectiveLine K ↘ Spec (.of K)) (B ↘ Spec (.of K)))
      ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
    have hfst : jP ≫ pullback.fst (projectiveLine K ↘ Spec (.of K)) (B ↘ Spec (.of K)) =
        pullback.fst (projectiveLine K ↘ Spec (.of K)) (B' ↘ Spec (.of K)) := by
      dsimp only [jP]; rw [pullback.lift_fst, Category.comp_id]
    rw [hfst]
    exact IsPullback.of_hasPullback (projectiveLine K ↘ Spec (.of K)) (B' ↘ Spec (.of K))
  let π' : 𝒞' ⟶ P1B' :=
    hpb_jP.lift ((p ⁻¹ᵁ B_open).ι ≫ π) p' (by
      rw [Category.assoc, hπ_snd, morphismRestrict_ι])
  have hπ'_jP : π' ≫ jP = (p ⁻¹ᵁ B_open).ι ≫ π := hpb_jP.lift_fst _ _ _
  have hπ'_snd :
      π' ≫ pullback.snd (projectiveLine K ↘ Spec (.of K)) (B' ↘ Spec (.of K)) = p' :=
    hpb_jP.lift_snd _ _ _
  have hpb_π' : IsPullback (p ⁻¹ᵁ B_open).ι π' π jP := by
    have houter : IsPullback (p ⁻¹ᵁ B_open).ι
        (π' ≫ pullback.snd (projectiveLine K ↘ Spec (.of K)) (B' ↘ Spec (.of K)))
        (π ≫ pullback.snd (projectiveLine K ↘ Spec (.of K)) (B ↘ Spec (.of K))) B_open.ι := by
      rw [hπ'_snd, hπ_snd]
      exact (isPullback_morphismRestrict p B_open).flip
    exact houter.of_bot hπ'_jP.symm hpb_jP
  have hπ'_fin : IsFinite π' := MorphismProperty.of_isPullback hpb_π' hπ_fin
  let V' : 𝒞'.Opens := (p ⁻¹ᵁ B_open).ι ⁻¹ᵁ V_𝒞
  have hσ'_V' : Set.range σ' ⊆ (V' : Set 𝒞') := by
    rintro _ ⟨b', rfl⟩
    change (p ⁻¹ᵁ B_open).ι (σ' b') ∈ V_𝒞
    rw [← Scheme.Hom.comp_apply, hσ'_ι, Scheme.Hom.comp_apply]
    exact hσ_V ⟨B_open.ι b', rfl⟩
  have hV'_etale : Etale (V'.ι ≫ π') := by
    have hpb_V' : IsPullback ((p ⁻¹ᵁ B_open).ι ∣_ V_𝒞) (V'.ι ≫ π') (V_𝒞.ι ≫ π) jP :=
      (isPullback_morphismRestrict (p ⁻¹ᵁ B_open).ι V_𝒞).paste_vert hpb_π'
    exact MorphismProperty.of_isPullback hpb_V' hV_etale
  -- Step 6: Nonempty open `U_X ⊆ X` and section `s_X : U_X ⟶ 𝒞'` of `f'`.
  let U' : 𝒞'.Opens := (p ⁻¹ᵁ B_open).ι ⁻¹ᵁ U_𝒞
  have hU'_ne : Nonempty U' := by
    have hopen : IsOpen (p ⁻¹ᵁ B_open : Set 𝒞) := (p ⁻¹ᵁ B_open).isOpen
    let c₀ : 𝒞' := Classical.choice h𝒞'_ne
    have hne : (p ⁻¹ᵁ B_open : Set 𝒞).Nonempty := ⟨c₀.1, c₀.2⟩
    obtain ⟨c, hc_B, hc_U⟩ := hU_dense.inter_open_nonempty _ hopen hne
    exact ⟨⟨⟨c, hc_B⟩, hc_U⟩⟩
  have hU'_openImm : IsOpenImmersion (U'.ι ≫ f') := by
    have hfac : U'.ι ≫ f' = ((p ⁻¹ᵁ B_open).ι ∣_ U_𝒞) ≫ (U_𝒞.ι ≫ f) := by
      dsimp only [f']; rw [← Category.assoc, ← Category.assoc, morphismRestrict_ι]
    rw [hfac]; infer_instance
  let U_X : X.Opens := (U'.ι ≫ f').opensRange
  have hUX_ne : Nonempty U_X := ⟨⟨(U'.ι ≫ f') (Classical.choice hU'_ne),
    ⟨Classical.choice hU'_ne, rfl⟩⟩⟩
  let e_U : (U' : Scheme.{u}) ≅ (U_X : Scheme.{u}) :=
    IsOpenImmersion.isoOfRangeEq (U'.ι ≫ f') U_X.ι (by simp [U_X])
  let s_X : (U_X : Scheme.{u}) ⟶ 𝒞' := e_U.inv ≫ U'.ι
  have hsX_f' : s_X ≫ f' = U_X.ι :=
    (Category.assoc _ _ _).trans
      (IsOpenImmersion.isoOfRangeEq_inv_fac (U'.ι ≫ f') U_X.ι (by simp [U_X]))
  -- Step 7: Package the result and verify the `K`-rational fibre curve properties.
  refine ⟨B', inferInstance, hB'_int, hB'_noeth, hB'_sm, hB'_ne,
    𝒞', inferInstance, h𝒞'_int, h𝒞'_noeth, p', hp'_over, hp'_prop, hp'_sm, hp'_gi,
    σ', f', hf'_over, π', hπ'_fin, U_X, hUX_ne, s_X,
    hσ'_p', hσ'_f', hπ'_snd, hsX_f', fun b hb ↦ ?_⟩
  let C : Scheme.{u} := pullback p' b
  let _ : C.Over (Spec (.of K)) := ⟨pullback.snd p' b⟩
  let ι_b : C ⟶ 𝒞' := pullback.fst p' b
  have hpb_b : IsPullback ι_b (C ↘ Spec (.of K)) p' b := IsPullback.of_hasPullback p' b
  let c₀ : Spec (.of K) ⟶ C :=
    pullback.lift (b ≫ σ') (𝟙 (Spec (.of K))) (by rw [Category.assoc, hσ'_p', Category.comp_id,
      Category.id_comp])
  have hc₀_over : c₀ ≫ (C ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) := pullback.lift_snd _ _ _
  have hc₀_ι : c₀ ≫ ι_b = b ≫ σ' := pullback.lift_fst _ _ _
  have hC_gi : GeometricallyIntegral (C ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback hpb_b hp'_gi
  have hC_int : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton (C ↘ Spec (.of K))
  have hC_prop : IsProper (C ↘ Spec (.of K)) := MorphismProperty.of_isPullback hpb_b hp'_prop
  have hC_sm : Smooth (C ↘ Spec (.of K)) := MorphismProperty.of_isPullback hpb_b hp'_sm
  have hC_reg : ∀ z : C, IsRegularLocalRing (C.presheaf.stalk z) :=
    isRegularLocalRing_stalk_of_smooth (C ↘ Spec (.of K))
  -- Compute `topologicalKrullDim C = 1` via the nonempty open `V_C := ι_b ⁻¹ᵁ V'` étale over `ℙ¹`.
  let V_C : C.Opens := ι_b ⁻¹ᵁ V'
  have hVC_ne : Nonempty V_C := by
    refine ⟨⟨c₀ (IsLocalRing.closedPoint K), ?_⟩⟩
    change ι_b (c₀ (IsLocalRing.closedPoint K)) ∈ V'
    have h1 : ι_b (c₀ (IsLocalRing.closedPoint K)) = (c₀ ≫ ι_b) (IsLocalRing.closedPoint K) := rfl
    rw [h1, hc₀_ι]
    exact hσ'_V' ⟨b (IsLocalRing.closedPoint K), rfl⟩
  let b_P1 : projectiveLine K ⟶ P1B' :=
    pullback.lift (𝟙 (projectiveLine K)) ((projectiveLine K ↘ Spec (.of K)) ≫ b)
      (by rw [Category.id_comp, Category.assoc, hb, Category.comp_id])
  have hpb_bP1 : IsPullback b_P1 (projectiveLine K ↘ Spec (.of K))
      (pullback.snd (projectiveLine K ↘ Spec (.of K)) (B' ↘ Spec (.of K))) b := by
    refine IsPullback.of_right
      (h₁₂ := pullback.fst (projectiveLine K ↘ Spec (.of K)) (B' ↘ Spec (.of K)))
      ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
    have hcomp : b_P1 ≫ pullback.fst (projectiveLine K ↘ Spec (.of K)) (B' ↘ Spec (.of K)) =
        𝟙 (projectiveLine K) := pullback.lift_fst _ _ _
    rw [hcomp]
    have h1 : IsPullback (𝟙 (projectiveLine K)) (projectiveLine K ↘ Spec (.of K))
        (projectiveLine K ↘ Spec (.of K)) (𝟙 (Spec (.of K))) :=
      IsPullback.of_horiz_isIso ⟨by simp⟩
    rwa [← hb] at h1
  let π_C : C ⟶ projectiveLine K :=
    ι_b ≫ π' ≫ pullback.fst (projectiveLine K ↘ Spec (.of K)) (B' ↘ Spec (.of K))
  have hπC_over : π_C ≫ (projectiveLine K ↘ Spec (.of K)) = C ↘ Spec (.of K) := by
    dsimp only [π_C]
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc π', hπ'_snd,
      ← Category.assoc, hpb_b.w, Category.assoc, hb, Category.comp_id]
  have hπC_bP1 : π_C ≫ b_P1 = ι_b ≫ π' := by
    apply pullback.hom_ext
    · dsimp only [π_C, b_P1]
      rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.assoc]
    · dsimp only [b_P1]
      rw [Category.assoc, pullback.lift_snd, ← Category.assoc, hπC_over,
        Category.assoc, hπ'_snd, hpb_b.w]
  have hpb_πC : IsPullback ι_b π_C π' b_P1 := by
    have houter : IsPullback ι_b (π_C ≫ (projectiveLine K ↘ Spec (.of K)))
        (π' ≫ pullback.snd (projectiveLine K ↘ Spec (.of K)) (B' ↘ Spec (.of K))) b := by
      rw [hπC_over, hπ'_snd]; exact hpb_b
    exact houter.of_bot hπC_bP1.symm hpb_bP1
  have hpb_VC : IsPullback (ι_b ∣_ V') (V_C.ι ≫ π_C) (V'.ι ≫ π') b_P1 :=
    (isPullback_morphismRestrict ι_b V').paste_vert hpb_πC
  have hVC_etale : Etale (V_C.ι ≫ π_C) := MorphismProperty.of_isPullback hpb_VC hV'_etale
  have hVC_sm0 : SmoothOfRelativeDimension 0 (V_C.ι ≫ π_C) := inferInstance
  have hVC_sm1 : SmoothOfRelativeDimension 1 (V_C.ι ≫ (C ↘ Spec (.of K))) := by
    rw [← hπC_over, ← Category.assoc]
    have h1 : SmoothOfRelativeDimension (0 + 1)
        ((V_C.ι ≫ π_C) ≫ (projectiveLine K ↘ Spec (.of K))) := inferInstance
    simpa only [zero_add] using h1
  have hdim_VC : topologicalKrullDim V_C = 1 := by
    exact_mod_cast topologicalKrullDim_eq_of_smoothOfRelativeDimension (V_C.ι ≫ (C ↘ Spec (.of K)))
  have hdim_C : topologicalKrullDim C = 1 :=
    (topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType (C ↘ Spec (.of K))
      V_C.ι.isOpenEmbedding).symm.trans hdim_VC
  have hC_curve : C.IsCurveOver K := (Scheme.isCurveOver_iff (k := K)).mpr ⟨hC_int, hC_prop, hdim_C⟩
  exact ⟨C, inferInstance, ι_b, c₀, hpb_b, hc₀_over, hc₀_ι, hC_curve, hC_reg, hC_gi⟩

end CurvePencilMain

end

end TauCeti.AlgebraicGeometry.AbelianVariety
