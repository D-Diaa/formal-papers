module

public import PaperLib.Topology.Sheaves.FlasqueDimension
public import PaperLib.Topology.Sheaves.OpenClosedExcision
public import TauCeti.Topology.Sheaves.Cohomology.Godement

import PaperLib.Topology.Sheaves.FiniteSpaceWitnesses
import PaperLib.Topology.Dimension.CoveringDimension
import TauCeti.CategoryTheory.Sites.SheafCohomology.Equivalence
import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence
import TauCeti.Topology.KrullDimension.Irreducible
import TauCeti.Topology.Sheaves.Cohomology.Basic
import TauCeti.Topology.Sheaves.Cohomology.Forget
import TauCeti.Topology.Sheaves.Cohomology.Restriction

/-!
# Grothendieck's Cohomological Vanishing Theorem on Noetherian Spaces

This module proves Grothendieck's 1957 Tôhoku vanishing theorem and its consequences for flasque
dimension, cohomology with supports, module sheaves, top-degree right exactness, and Hausdorff
Noetherian spaces at full universe generality (`X : TopCat.{u}`):

1. **Representable extension by zero**: sections of `closedQuotient V.compl F` vanish over $W \le V$
   (`PaperLib.TopCat.Sheaf.isZero_closedQuotient_obj_of_le`), making
   `(openZeroExtι V F).hom.app (op W)` an isomorphism
   (`PaperLib.TopCat.Sheaf.isIso_openZeroExtι_app_of_le`) and identifying $\mathbb{Z}_U$ with
   `openZeroExt U (locallyConstantAddSheaf X (ULift ℤ))`
   (`PaperLib.TopCat.freeYonedaSheafIsoOpenZeroExt`).
2. **Grothendieck's vanishing theorem**: on Noetherian $X$ with
   $\dim_{\mathrm{Krull}}(X) \le d$, both $H^n(X, F)$ and $H^n(U, F)$ vanish for $n > d$;
   unconditionally `sheafCohomologicalDim X ≤ localSheafCohomologicalDim X ≤ topologicalKrullDim X`
   in `WithBot ℕ∞`; and when $\dim_{\mathrm{Krull}}(X) \le d$, every abelian sheaf has flasque
   dimension $\le d + 1$ with vanishing $H_S^n(W, F)$ and $\mathcal{H}_S^n(F)$ for $n > d + 1$.
3. **Module sheaves and top-degree right exactness**: $((R^n \Gamma)(M))$ vanishes for $n > d$, and
   short exact sequences of abelian sheaves induce surjections in top degree $d$ globally and over
   every open subset $U \subseteq X$.
4. **Hausdorff Noetherian regime and sharpness**: every Hausdorff Noetherian space has
   cohomological dimension $\le 0$ ($= 0$ when nonempty), while McCord's nontrivial four-point
   pseudocircle witnesses sharpness at $d = 1$.

## Main definitions

- `PaperLib.TopCat.freeYonedaSheafToOpenZeroExt`, `PaperLib.TopCat.freeYonedaSheafIsoOpenZeroExt`
- `PaperLib.CategoryTheory.Sheaf.instAdditiveΓModuleCat`

## Main results

- `PaperLib.TopCat.Sheaf.isZero_closedQuotient_obj_of_le`,
  `PaperLib.TopCat.Sheaf.isIso_openZeroExtι_app_of_le`,
  `PaperLib.TopCat.isIso_freeYonedaSheafToOpenZeroExt`
- `PaperLib.CategoryTheory.Sheaf.subsingleton_H_of_topologicalKrullDim_le`,
  `PaperLib.CategoryTheory.Sheaf.subsingleton_H'_of_topologicalKrullDim_le`
- `PaperLib.TopCat.hasSheafCohomologicalDimLE_of_topologicalKrullDim_le`,
  `PaperLib.TopCat.hasLocalSheafCohomologicalDimLE_of_topologicalKrullDim_le`,
  `PaperLib.TopCat.localSheafCohomologicalDim_le_topologicalKrullDim`,
  `PaperLib.TopCat.sheafCohomologicalDim_le_topologicalKrullDim`,
  `PaperLib.TopCat.iSup_flasqueDim_le_topologicalKrullDim_add_one`
- `PaperLib.CategoryTheory.Sheaf.hasFlasqueDimLE_succ_of_topologicalKrullDim_le`,
  `PaperLib.CategoryTheory.Sheaf.flasqueDim_le_succ_of_topologicalKrullDim_le`,
  `PaperLib.CategoryTheory.Sheaf.subsingleton_supportedH_of_topologicalKrullDim_le`,
  `PaperLib.CategoryTheory.Sheaf.isZero_supportedHSheaf_of_topologicalKrullDim_le`
- `PaperLib.CategoryTheory.Sheaf.isZero_rightDerived_Γ_moduleCat_of_topologicalKrullDim_le`,
  `PaperLib.CategoryTheory.Sheaf.surjective_H_map_top_of_topologicalKrullDim_le`,
  `PaperLib.CategoryTheory.Sheaf.epi_functorH_map_top_of_topologicalKrullDim_le`,
  `PaperLib.CategoryTheory.Sheaf.surjective_postcomp_g_top_of_topologicalKrullDim_le`,
  `PaperLib.CategoryTheory.Sheaf.surjective_cohomologyPresheaf_map_top_of_topologicalKrullDim_le`,
  `PaperLib.CategoryTheory.Sheaf.epi_cohomologyPresheaf_map_top_of_topologicalKrullDim_le`
- `PaperLib.TopCat.localSheafCohomologicalDim_eq_zero_of_noetherianSpace_t2Space`,
  `PaperLib.TopCat.sheafCohomologicalDim_eq_zero_of_noetherianSpace_t2Space`,
  `PaperLib.TopCat.exists_nontrivial_noetherian_sharp_grothendieck_vanishing_one`

## References

- A. Grothendieck, *Sur quelques points d'algèbre homologique, I*, Tôhoku Math. J. (2) 9 (1957),
  119–221.
- R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer-Verlag,
  New York–Heidelberg, 1977 (Chapter III, Theorem 2.7).
- G. E. Bredon, *Sheaf Theory*, 2nd ed., Graduate Texts in Mathematics 170, Springer-Verlag,
  New York, 1997.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace Abelian Order
open TauCeti.CategoryTheory (freeYonedaSheafFunctor freeYonedaSheafSectionsEquiv
  freeYonedaSheafSectionsEquiv_naturality_left freeYonedaSheafSectionsEquiv_naturality_right)

universe u

namespace PaperLib.TopCat

namespace Sheaf
variable {X : TopCat.{u}}

/-- For open subsets $W \subseteq V \subseteq X$, sections over $W$ of `closedQuotient V.compl F`
vanish because the preimage of $W$ in $X \setminus V$ is empty. -/
theorem isZero_closedQuotient_obj_of_le {V W : Opens X} (hWV : W ≤ V)
    (F : X.Sheaf AddCommGrpCat.{u}) : IsZero ((closedQuotient V.compl F).obj.obj (op W)) := by
  rw [closedQuotient_def]
  have hbot : (Opens.map V.compl.closedInclusion).obj W = ⊥ := by
    ext ⟨x, hx⟩
    simp only [SetLike.mem_coe, Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
    exact fun hxW ↦ hx (hWV hxW)
  exact (_root_.TopCat.Sheaf.isTerminalOfEqEmpty
    ((_root_.TopCat.Sheaf.pullback AddCommGrpCat.{u} V.compl.closedInclusion).obj F) hbot).isZero

/-- For open subsets $W \subseteq V \subseteq X$, the canonical monomorphism
`openZeroExtι V F : openZeroExt V F ⟶ F` is an isomorphism on sections over $W$. -/
theorem isIso_openZeroExtι_app_of_le {V W : Opens X} (hWV : W ≤ V)
    (F : X.Sheaf AddCommGrpCat.{u}) : IsIso ((openZeroExtι V F).hom.app (op W)) := by
  have hz := isZero_closedQuotient_obj_of_le hWV F
  let secW := sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙
    (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op W)
  have hS := openZeroExtSequence_shortExact V F
  have : Mono (openZeroExtSequence V F).f := hS.mono_f
  have hex : ((openZeroExtSequence V F).map secW).Exact :=
    hS.exact.map_of_mono_of_preservesKernel secW inferInstance inferInstance
  have : Mono (((openZeroExtSequence V F).map secW).f) := secW.map_mono _
  have : Epi (((openZeroExtSequence V F).map secW).f) := hex.epi_f (hz.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi (((openZeroExtSequence V F).map secW).f)

end Sheaf

section FreeYonedaOpenZeroExt
variable {X : TopCat.{u}}

private lemma isZero_stalk_freeYonedaSheaf_of_notMem (U : Opens X) {x : X} (hx : x ∉ U) :
    IsZero (_root_.TopCat.Presheaf.stalk
      ((freeYonedaSheafFunctor (Opens.grothendieckTopology X)).obj U).obj x) := by
  let P : X.Presheaf AddCommGrpCat.{u} := yoneda.obj U ⋙ AddCommGrpCat.free
  refine (_root_.TopCat.Presheaf.isZero_stalk_sheafify_iff x P).2
    ((_root_.TopCat.Presheaf.isZero_stalk_iff P x).2 fun W _ hxW ↦ ?_)
  have : IsEmpty (W ⟶ U) := ⟨fun i ↦ hx (i.le hxW)⟩
  have hsub : Subsingleton (P.obj (op W)) := by
    change Subsingleton (AddCommGrpCat.of (FreeAbelianGroup (W ⟶ U))); infer_instance
  exact ⟨W, le_rfl, hxW, hsub.elim _ _⟩

private lemma isIso_stalk_freeYonedaSheaf_map_top_of_mem (U : Opens X) {x : X} (hx : x ∈ U) :
    IsIso ((_root_.TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((freeYonedaSheafFunctor (Opens.grothendieckTopology X)).map
        (homOfLE (le_top : U ≤ ⊤))).hom) := by
  let P₁ : X.Presheaf AddCommGrpCat.{u} := yoneda.obj U ⋙ AddCommGrpCat.free
  let P₂ : X.Presheaf AddCommGrpCat.{u} := yoneda.obj (⊤ : Opens X) ⋙ AddCommGrpCat.free
  let fP : P₁ ⟶ P₂ :=
    Functor.whiskerRight (yoneda.map (homOfLE (le_top : U ≤ ⊤))) AddCommGrpCat.free
  have hsh₁ := _root_.TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u} P₁
  have hsh₂ := _root_.TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u} P₂
  have hfP_bij_on : ∀ {W : Opens X}, W ≤ U → Function.Bijective (fP.app (op W)) := fun {W} hWU ↦
    (FreeAbelianGroup.equivOfEquiv (Equiv.ofBijective (fun (g : W ⟶ U) ↦ g ≫ homOfLE le_top)
      ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨homOfLE hWU, Subsingleton.elim _ _⟩⟩)).bijective
  have hfP_stalk : IsIso ((_root_.TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map fP) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨(injective_iff_map_eq_zero _).2 fun z hz ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨V, hxV, s, rfl⟩ := P₁.exists_germ_eq z
      rw [_root_.TopCat.Presheaf.stalkFunctor_map_germ_apply V x hxV fP s] at hz
      obtain ⟨V', hxV', i₁, _, heq⟩ := P₂.germ_eq x hxV (Opens.mem_top x) (fP.app (op V) s) 0
        (hz.trans (map_zero _).symm)
      rw [map_zero] at heq
      have hWV : V' ⊓ U ≤ V := inf_le_left.trans i₁.le
      have hres : fP.app (op (V' ⊓ U)) (P₁.map (homOfLE hWV).op s) = 0 := by
        have hnat := NatTrans.naturality_apply fP (homOfLE hWV).op s
        have hsplit : (homOfLE hWV : V' ⊓ U ⟶ V) = homOfLE inf_le_left ≫ i₁ := Subsingleton.elim _ _
        rw [hnat, hsplit, op_comp, P₂.map_comp, ConcreteCategory.comp_apply, heq, map_zero]
      have hsW := (hfP_bij_on inf_le_right).1 (hres.trans (map_zero _).symm)
      exact (P₁.germ_res_apply (homOfLE hWV) x ⟨hxV', hx⟩ s).symm.trans
        (by rw [hsW]; exact map_zero _)
    · obtain ⟨V, hxV, t, rfl⟩ := P₂.exists_germ_eq y
      obtain ⟨s, hs⟩ := (hfP_bij_on (inf_le_right : V ⊓ U ≤ U)).2
        (P₂.map (homOfLE inf_le_left).op t)
      exact ⟨P₁.germ (V ⊓ U) x ⟨hxV, hx⟩ s, by
        rw [_root_.TopCat.Presheaf.stalkFunctor_map_germ_apply (V ⊓ U) x ⟨hxV, hx⟩ fP s, hs,
          P₂.germ_res_apply (homOfLE inf_le_left) x ⟨hxV, hx⟩ t]⟩
  have hcomm := (_root_.CategoryTheory.toSheafify_naturality (Opens.grothendieckTopology X) fP).symm
  have hcomp_iso : IsIso ((_root_.TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      (_root_.CategoryTheory.toSheafify (Opens.grothendieckTopology X) P₁) ≫
      (_root_.TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        (_root_.CategoryTheory.sheafifyMap (Opens.grothendieckTopology X) fP)) := by
    rw [← (_root_.TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map_comp, hcomm,
      (_root_.TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map_comp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hfP_stalk hsh₂
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ hsh₁ hcomp_iso

/-- Comparison map from $\mathbb{Z}_U$ to `openZeroExt U (locallyConstantAddSheaf X (ULift ℤ))`. -/
@[expose] noncomputable def freeYonedaSheafToOpenZeroExt (U : Opens X) :
    (freeYonedaSheafFunctor (Opens.grothendieckTopology X)).obj U ⟶
      Sheaf.openZeroExt U (locallyConstantAddSheaf X (ULift.{u} ℤ)) :=
  (Sheaf.openZeroExtSequence_shortExact U
    (locallyConstantAddSheaf X (ULift.{u} ℤ))).fIsKernel.lift (KernelFork.ofι
      ((freeYonedaSheafFunctor (Opens.grothendieckTopology X)).map (homOfLE (le_top : U ≤ ⊤)) ≫
        freeYonedaTopToLocallyConstant X)
      (by
        apply (freeYonedaSheafSectionsEquiv (Opens.grothendieckTopology X) U _).injective
        exact (AddCommGrpCat.subsingleton_of_isZero (Sheaf.isZero_closedQuotient_obj_of_le le_rfl
          (locallyConstantAddSheaf X (ULift.{u} ℤ)))).elim _ _))

theorem freeYonedaSheafToOpenZeroExt_def (U : Opens X) :
    freeYonedaSheafToOpenZeroExt U =
      (Sheaf.openZeroExtSequence_shortExact U
        (locallyConstantAddSheaf X (ULift.{u} ℤ))).fIsKernel.lift (KernelFork.ofι
          ((freeYonedaSheafFunctor (Opens.grothendieckTopology X)).map
            (homOfLE (le_top : U ≤ ⊤)) ≫ freeYonedaTopToLocallyConstant X)
          (by
            apply (freeYonedaSheafSectionsEquiv (Opens.grothendieckTopology X) U _).injective
            exact (AddCommGrpCat.subsingleton_of_isZero (Sheaf.isZero_closedQuotient_obj_of_le
              le_rfl (locallyConstantAddSheaf X (ULift.{u} ℤ)))).elim _ _)) := rfl

@[reassoc (attr := simp)]
theorem freeYonedaSheafToOpenZeroExt_comp_openZeroExtι (U : Opens X) :
    freeYonedaSheafToOpenZeroExt U ≫
      Sheaf.openZeroExtι U (locallyConstantAddSheaf X (ULift.{u} ℤ)) =
      (freeYonedaSheafFunctor (Opens.grothendieckTopology X)).map (homOfLE (le_top : U ≤ ⊤)) ≫
        freeYonedaTopToLocallyConstant X :=
  IsLimit.fac _ _ WalkingParallelPair.zero

/-- `freeYonedaSheafToOpenZeroExt U` is an isomorphism on every topological space $X$. -/
instance isIso_freeYonedaSheafToOpenZeroExt (U : Opens X) :
    IsIso (freeYonedaSheafToOpenZeroExt U) := by
  let C := locallyConstantAddSheaf X (ULift.{u} ℤ)
  rw [_root_.TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso]; intro x
  by_cases hx : x ∈ U
  · let sf := _root_.TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
    have hι := Sheaf.isIso_stalk_openZeroExtι_of_mem U C hx
    have hmap := isIso_stalk_freeYonedaSheaf_map_top_of_mem U hx
    have htop : IsIso (sf.map (freeYonedaTopToLocallyConstant X).hom) :=
      (_root_.TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙ sf).map_isIso
        (freeYonedaTopToLocallyConstant X)
    have hcomp : IsIso (sf.map (freeYonedaSheafToOpenZeroExt U).hom ≫
        sf.map (Sheaf.openZeroExtι U C).hom) := by
      rw [← sf.map_comp]
      have hfac := congrArg (sf.map ·.hom) (freeYonedaSheafToOpenZeroExt_comp_openZeroExtι U)
      change IsIso (sf.map (freeYonedaSheafToOpenZeroExt U ≫ Sheaf.openZeroExtι U C).hom)
      rw [hfac]
      change IsIso (sf.map (((freeYonedaSheafFunctor (Opens.grothendieckTopology X)).map
        (homOfLE (le_top : U ≤ ⊤))).hom ≫ (freeYonedaTopToLocallyConstant X).hom))
      rw [sf.map_comp]; exact @IsIso.comp_isIso _ _ _ _ _ _ _ hmap htop
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hι hcomp
  · exact isIso_of_source_target_iso_zero _
      (isZero_stalk_freeYonedaSheaf_of_notMem U hx).isoZero
      (Sheaf.isZero_stalk_openZeroExt_of_notMem U C hx).isoZero

/-- Isomorphism $\mathbb{Z}_U \cong$ `openZeroExt U (locallyConstantAddSheaf X (ULift ℤ))`. -/
@[expose] noncomputable def freeYonedaSheafIsoOpenZeroExt (U : Opens X) :
    (freeYonedaSheafFunctor (Opens.grothendieckTopology X)).obj U ≅
      Sheaf.openZeroExt U (locallyConstantAddSheaf X (ULift.{u} ℤ)) :=
  asIso (freeYonedaSheafToOpenZeroExt U)

theorem freeYonedaSheafIsoOpenZeroExt_def (U : Opens X) :
    freeYonedaSheafIsoOpenZeroExt U = asIso (freeYonedaSheafToOpenZeroExt U) := rfl

@[simp]
theorem freeYonedaSheafIsoOpenZeroExt_hom (U : Opens X) :
    (freeYonedaSheafIsoOpenZeroExt U).hom = freeYonedaSheafToOpenZeroExt U := rfl

end FreeYonedaOpenZeroExt
end PaperLib.TopCat

namespace PaperLib.CategoryTheory.Sheaf

section GrothendieckVanishing

private lemma subsingleton_H_closedQuotient_of_pullback {X : TopCat.{u}} (Z : Closeds X)
    (F : X.Sheaf AddCommGrpCat.{u}) (k : ℕ)
    (hZ : Subsingleton (_root_.CategoryTheory.Sheaf.H.{u}
      ((_root_.TopCat.Sheaf.pullback AddCommGrpCat.{u} Z.closedInclusion).obj F) k)) :
    Subsingleton (_root_.CategoryTheory.Sheaf.H.{u}
      (PaperLib.TopCat.Sheaf.closedQuotient Z F) k) := by
  let FZ := (_root_.TopCat.Sheaf.pullback AddCommGrpCat.{u} Z.closedInclusion).obj F
  let PF := (_root_.TopCat.Sheaf.pushforward AddCommGrpCat.{u} Z.closedInclusion).obj FZ
  have hFZ_top : Subsingleton
      (FZ.H' k ((Opens.map Z.closedInclusion).obj (⊤ : Opens X))) :=
    Function.Injective.subsingleton
      (f := ConcreteCategory.hom (FZ.cohomologyPresheafObjIsoH k isTerminalTop).hom)
      (ConcreteCategory.bijective_of_isIso _).injective
  have hPF_top : Subsingleton (PF.H' k (⊤ : Opens X)) :=
    Function.Injective.subsingleton (f := ConcreteCategory.hom
      (TauCeti.Topology.cohomologyPushforwardIso Z.closedInclusion
        Z.isClosedEmbedding_closedInclusion FZ k ⊤).hom)
      (ConcreteCategory.bijective_of_isIso _).injective
  have hPF : Subsingleton (_root_.CategoryTheory.Sheaf.H.{u} PF k) :=
    Function.Injective.subsingleton
      (f := ConcreteCategory.hom (PF.cohomologyPresheafObjIsoH k isTerminalTop).inv)
      (ConcreteCategory.bijective_of_isIso _).injective
  rwa [PaperLib.TopCat.Sheaf.closedQuotient_def Z F]

private lemma subsingleton_H_of_iso {X : TopCat.{u}} {F G : X.Sheaf AddCommGrpCat.{u}}
    (e : F ≅ G) (k : ℕ) (hG : Subsingleton (_root_.CategoryTheory.Sheaf.H.{u} G k)) :
    Subsingleton (_root_.CategoryTheory.Sheaf.H.{u} F k) := by
  have : Subsingleton
      ↑((_root_.CategoryTheory.Sheaf.functorH (Opens.grothendieckTopology X) k).obj G) := hG
  exact Function.Injective.subsingleton
    (f := ConcreteCategory.hom
      ((_root_.CategoryTheory.Sheaf.functorH (Opens.grothendieckTopology X) k).mapIso e).hom)
    (ConcreteCategory.bijective_of_isIso _).injective

private lemma subsingleton_H_biprod {X : TopCat.{u}} {A B : X.Sheaf AddCommGrpCat.{u}} (k : ℕ)
    (hA : Subsingleton (_root_.CategoryTheory.Sheaf.H.{u} A k))
    (hB : Subsingleton (_root_.CategoryTheory.Sheaf.H.{u} B k)) :
    Subsingleton (_root_.CategoryTheory.Sheaf.H.{u} (A ⊞ B) k) := by
  let FH := _root_.CategoryTheory.Sheaf.functorH (Opens.grothendieckTopology X) k
  have htot : FH.map (biprod.fst : A ⊞ B ⟶ A) ≫ FH.map biprod.inl +
      FH.map (biprod.snd : A ⊞ B ⟶ B) ≫ FH.map biprod.inr = 𝟙 (FH.obj (A ⊞ B)) := by
    rw [← FH.map_comp, ← FH.map_comp, ← FH.map_add, biprod.total, FH.map_id]
  have hf1 : FH.map (biprod.fst : A ⊞ B ⟶ A) = 0 :=
    ((AddCommGrpCat.isZero_iff_subsingleton).2 hA).eq_of_tgt _ _
  have hf2 : FH.map (biprod.snd : A ⊞ B ⟶ B) = 0 :=
    ((AddCommGrpCat.isZero_iff_subsingleton).2 hB).eq_of_tgt _ _
  rw [hf1, hf2, zero_comp, zero_comp, add_zero] at htot
  exact AddCommGrpCat.subsingleton_of_isZero ((IsZero.iff_id_eq_zero _).2 htot.symm)

private def GlobalVanishingBelow (d : ℕ) : Prop :=
  ∀ (Y : TopCat.{u}) [NoetherianSpace Y] (e : ℕ), e < d → topologicalKrullDim Y ≤ e →
    ∀ (n : ℕ), e < n → ∀ (G : Y.Sheaf AddCommGrpCat.{u}),
      Subsingleton (_root_.CategoryTheory.Sheaf.H.{u} G n)

private lemma isEmpty_of_topologicalKrullDim_eq_bot {Y : Type*} [TopologicalSpace Y]
    (hY : topologicalKrullDim Y = ⊥) : IsEmpty Y :=
  ⟨fun y ↦ by
    have : Nonempty (IrreducibleCloseds Y) :=
      ⟨⟨closure {y}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
    have h0 : (0 : WithBot ℕ∞) ≤ topologicalKrullDim Y := krullDim_nonneg
    rw [hY] at h0; exact absurd h0 (by decide)⟩

private lemma subsingleton_H_of_isZero_stalk_compl_of_add_one_le
    {X : TopCat.{u}} [NoetherianSpace X] {d : ℕ} (ih : GlobalVanishingBelow.{u} d)
    (Z : Closeds X) (hZdim : topologicalKrullDim ↥Z + 1 ≤ (d : WithBot ℕ∞))
    (G : X.Sheaf AddCommGrpCat.{u})
    (hG : ∀ y ∉ (Z : Set X), IsZero (_root_.TopCat.Presheaf.stalk G.obj y))
    {k : ℕ} (hk : d ≤ k) : Subsingleton (_root_.CategoryTheory.Sheaf.H.{u} G k) := by
  have := PaperLib.TopCat.Sheaf.isIso_toClosedQuotient_of_isZero_stalk_compl Z G hG
  refine subsingleton_H_of_iso (asIso (PaperLib.TopCat.Sheaf.toClosedQuotient Z G)) k
    (subsingleton_H_closedQuotient_of_pullback Z G k ?_)
  rcases d with _ | e
  · rw [Nat.cast_zero, ENat.WithBot.add_one_le_zero_iff] at hZdim
    exact (PaperLib.TopCat.hasSheafCohomologicalDimLT_zero_iff_isEmpty
      (_root_.TopCat.of ↥Z)).2
      (isEmpty_of_topologicalKrullDim_eq_bot hZdim) k (Nat.zero_le k) _
  · rw [Nat.cast_add_one, ENat.WithBot.add_le_add_one_right_iff] at hZdim
    have : NoetherianSpace (_root_.TopCat.of ↥Z) :=
      TopologicalSpace.NoetherianSpace.set (Z : Set X)
    exact ih (_root_.TopCat.of ↥Z) e (Nat.lt_succ_self e) hZdim k (by omega) _

private lemma subsingleton_H_freeYoneda_of_irreducible
    {X : TopCat.{u}} [NoetherianSpace X] [IrreducibleSpace X] {d : ℕ}
    (ih : GlobalVanishingBelow.{u} d) (hd : topologicalKrullDim X ≤ d)
    (U : Opens X) {r : ℕ} (hr : d < r) :
    Subsingleton
      (_root_.CategoryTheory.Sheaf.H.{u}
        ((freeYonedaSheafFunctor (Opens.grothendieckTopology X)).obj U) r) := by
  by_cases hU : U = ⊥
  · subst hU; exact TauCeti.subsingleton_ext_of_isZero_right _ isZero_freeYonedaSheaf_bot r
  · obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    let C := PaperLib.TopCat.locallyConstantAddSheaf X (ULift.{u} ℤ)
    refine subsingleton_H_of_iso (PaperLib.TopCat.freeYonedaSheafIsoOpenZeroExt U) (k + 1) ?_
    have hZ_ne : (U.compl : Set X) ≠ Set.univ := fun huniv ↦ by
      obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 (fun he ↦ hU (Opens.ext he))
      exact (huniv ▸ Set.mem_univ x : x ∈ (U.compl : Set X)) hx
    have hZ_dim : topologicalKrullDim ↥U.compl + 1 ≤ (d : WithBot ℕ∞) :=
      (U.compl.isClosed.topologicalKrullDim_add_one_le hZ_ne).trans hd
    have hZ_van : Subsingleton
        (_root_.CategoryTheory.Sheaf.H.{u} (PaperLib.TopCat.Sheaf.closedQuotient U.compl C) k) :=
      subsingleton_H_of_isZero_stalk_compl_of_add_one_le ih U.compl hZ_dim _
        (fun _ hy ↦ PaperLib.TopCat.Sheaf.isZero_stalk_closedQuotient_of_notMem U.compl C hy)
        (by omega)
    have hC_van : Subsingleton (_root_.CategoryTheory.Sheaf.H.{u} C (k + 1)) :=
      ((hasFlasqueDimLE_zero_iff_isFlasque C).2 inferInstance).subsingleton_H
        (Nat.succ_le_succ (Nat.zero_le k))
    exact _root_.CategoryTheory.Sheaf.H.subsingleton_X₁
      (PaperLib.TopCat.Sheaf.openZeroExtSequence_shortExact U C) k (k + 1) rfl hZ_van hC_van

private lemma zsmul_stalk_locallyConstant_injective {X : TopCat.{u}} [PreirreducibleSpace X]
    (x : X) {m : ℤ} (hm : m ≠ 0) :
    Function.Injective (fun (g : (_root_.TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj
      (PaperLib.TopCat.locallyConstantAddSheaf X (ULift.{u} ℤ)).obj) ↦ m • g) := by
  let CP : X.Presheaf AddCommGrpCat.{u} :=
    (PaperLib.TopCat.locallyConstantAddSheaf X (ULift.{u} ℤ)).obj
  intro g₁ g₂ hg; let g : CP.stalk x := g₁ - g₂
  have hg0 : m • g = 0 := by change m • (g₁ - g₂) = 0; rw [smul_sub, sub_eq_zero]; exact hg
  suffices h0 : g = 0 from sub_eq_zero.1 h0
  obtain ⟨U₀, hxU₀, f, hf_g⟩ := CP.exists_germ_eq g
  rw [← hf_g] at hg0 ⊢; rw [← map_zsmul] at hg0
  obtain ⟨U₁, hxU₁, i₁, _, heq⟩ := CP.germ_eq x hxU₀ (Opens.mem_top x) (m • f) 0
    (hg0.trans (map_zero _).symm)
  rw [map_zero, map_zsmul] at heq
  have : Nonempty ↥U₀ := ⟨⟨x, hxU₀⟩⟩
  let f' : LocallyConstant ↥U₀ (ULift.{u} ℤ) := f
  let k : ℤ := PaperLib.TopCat.locallyConstantOpenIntAddEquiv U₀ f'
  have hf_eq : f' = LocallyConstant.const U₀ (ULift.up k) :=
    ((PaperLib.TopCat.locallyConstantOpenIntAddEquiv U₀).symm_apply_apply f').symm
  have hmk : m * k = 0 := by
    have hev := congrArg (fun (h : LocallyConstant ↥U₁ (ULift.{u} ℤ)) ↦ (h ⟨x, hxU₁⟩).down) heq
    change m * (f' ⟨x, i₁.le hxU₁⟩).down = 0 at hev; rwa [hf_eq] at hev
  have hk0 : k = 0 := (mul_eq_zero.1 hmk).resolve_left hm
  have hf0 : f = 0 := by change f' = 0; rw [hf_eq, hk0]; rfl
  rw [hf0]; exact map_zero _

private lemma exists_minimal_section_of_nonZero_subsheaf
    {X : TopCat.{u}} [PreirreducibleSpace X] {V : Opens X}
    {K : X.Sheaf AddCommGrpCat.{u}} (hK : ¬ IsZero K)
    (ιK : K ⟶ PaperLib.TopCat.Sheaf.openZeroExt V
      (PaperLib.TopCat.locallyConstantAddSheaf X (ULift.{u} ℤ)))
    [Mono ιK] :
    ∃ (m : ℕ) (_ : 0 < m) (W : Opens X) (_ : Nonempty ↥W) (s_m : K.obj.obj (op W)),
      @PaperLib.TopCat.locallyConstantOpenIntAddEquiv X _ W ‹_›
        ((PaperLib.TopCat.Sheaf.openZeroExtι V
          (PaperLib.TopCat.locallyConstantAddSheaf X (ULift.{u} ℤ))).hom.app (op W)
          (ιK.hom.app (op W) s_m)) = (m : ℤ) ∧
      ∀ {W' : Opens X} [Nonempty ↥W'] (hW'W : W' ≤ W) (t : K.obj.obj (op W')),
        ∃ q : ℤ, t = q • K.obj.map (homOfLE hW'W).op s_m := by
  classical
  let C := PaperLib.TopCat.locallyConstantAddSheaf X (ULift.{u} ℤ)
  let φ : ∀ (W : Opens X) [Nonempty ↥W], K.obj.obj (op W) →+ ℤ := fun W _ ↦
    (PaperLib.TopCat.locallyConstantOpenIntAddEquiv W).toAddMonoidHom.comp
      (((PaperLib.TopCat.Sheaf.openZeroExtι V C).hom.app (op W)).hom.comp
        (ιK.hom.app (op W)).hom)
  have hφ_inj : ∀ {W : Opens X} [Nonempty ↥W], W ≤ V → Function.Injective (φ W) := by
    intro W _ hWV
    let secW := sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙
      (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op W)
    have hmono_ιK : Mono (ιK.hom.app (op W)) := secW.map_mono ιK
    have := PaperLib.TopCat.Sheaf.isIso_openZeroExtι_app_of_le hWV C
    exact (PaperLib.TopCat.locallyConstantOpenIntAddEquiv W).injective.comp
      ((ConcreteCategory.bijective_of_isIso
        ((PaperLib.TopCat.Sheaf.openZeroExtι V C).hom.app (op W))).1.comp
        ((AddCommGrpCat.mono_iff_injective _).1 hmono_ιK))
  have hφ_res : ∀ {W' W : Opens X} [Nonempty ↥W'] [Nonempty ↥W] (hW'W : W' ≤ W)
      (s : K.obj.obj (op W)), φ W' (K.obj.map (homOfLE hW'W).op s) = φ W s := by
    intro W' W _ _ hW'W s
    let f : LocallyConstant ↥W (ULift.{u} ℤ) :=
      (PaperLib.TopCat.Sheaf.openZeroExtι V C).hom.app (op W) (ιK.hom.app (op W) s)
    have hnat₁ := NatTrans.naturality_apply ιK.hom (homOfLE hW'W).op s
    have hnat₂ := NatTrans.naturality_apply
      (PaperLib.TopCat.Sheaf.openZeroExtι V C).hom (homOfLE hW'W).op (ιK.hom.app (op W) s)
    have hf_eq := ((PaperLib.TopCat.locallyConstantOpenIntAddEquiv W).symm_apply_apply f).symm
    change PaperLib.TopCat.locallyConstantOpenIntAddEquiv W'
      ((PaperLib.TopCat.Sheaf.openZeroExtι V C).hom.app (op W')
        (ιK.hom.app (op W') (K.obj.map (homOfLE hW'W).op s))) =
      PaperLib.TopCat.locallyConstantOpenIntAddEquiv W f
    rw [hnat₁, hnat₂]
    have hmap_const : C.obj.map (homOfLE hW'W).op f = LocallyConstant.const W'
        (ULift.up (PaperLib.TopCat.locallyConstantOpenIntAddEquiv W f)) := by
      nth_rw 1 [hf_eq]; rfl
    rw [hmap_const, PaperLib.TopCat.locallyConstantOpenIntAddEquiv_const]
  have hex : ∃ m : ℕ, 0 < m ∧ ∃ (W : Opens X) (_ : W ≤ V) (_ : Nonempty ↥W)
      (s : K.obj.obj (op W)), @φ W ‹_› s = (m : ℤ) := by
    by_contra! hno; apply hK
    rw [_root_.TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero]; intro x
    by_cases hx : x ∈ V
    · refine (_root_.TopCat.Presheaf.isZero_stalk_iff K.obj x).2 fun U₀ s₀ hxU₀ ↦ ?_
      let W : Opens X := U₀ ⊓ V; have : Nonempty ↥W := ⟨⟨x, hxU₀, hx⟩⟩
      let s : K.obj.obj (op W) := K.obj.map (homOfLE inf_le_left).op s₀
      have hs0 : φ W s = 0 := by
        rcases lt_trichotomy (φ W s) 0 with hlt | heq | hgt
        · exact False.elim (hno (-φ W s).natAbs (Int.natAbs_pos.2 (neg_ne_zero.2 hlt.ne))
            W inf_le_right inferInstance (-s)
            (by rw [map_neg, Int.natAbs_of_nonneg (neg_nonneg.2 hlt.le)]))
        · exact heq
        · exact False.elim (hno (φ W s).natAbs (Int.natAbs_pos.2 hgt.ne')
            W inf_le_right inferInstance s (Int.natAbs_of_nonneg hgt.le).symm)
      exact ⟨W, inf_le_left, ⟨hxU₀, hx⟩, hφ_inj inf_le_right (hs0.trans (map_zero _).symm)⟩
    · let st := _root_.TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
        _root_.TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
      have : st.PreservesMonomorphisms := _root_.TopCat.Presheaf.stalkFunctor_preserves_mono x
      have : Mono (st.map ιK) := st.map_mono ιK
      exact (PaperLib.TopCat.Sheaf.isZero_stalk_openZeroExt_of_notMem V C hx).of_mono
        (st.map ιK)
  let m : ℕ := Nat.find hex
  obtain ⟨hm_pos, W, hWV, hW_ne, s_m, hs_m⟩ := Nat.find_spec hex
  refine ⟨m, hm_pos, W, hW_ne, s_m, hs_m, fun {W'} hW'_ne hW'W t ↦ ?_⟩
  let k : ℤ := φ W' t; let q : ℤ := k / (m : ℤ); let r : ℤ := k % (m : ℤ)
  let t' : K.obj.obj (op W') := t - q • K.obj.map (homOfLE hW'W).op s_m
  have hmZ_pos : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.2 hm_pos
  have hφ_t' : φ W' t' = r := by
    have hres_m := (@hφ_res W' W hW'_ne hW_ne hW'W s_m).trans hs_m
    change φ W' (t - q • K.obj.map (homOfLE hW'W).op s_m) = k % (m : ℤ)
    rw [map_sub, map_zsmul, hres_m, zsmul_eq_mul]
    change k - q * (m : ℤ) = k % (m : ℤ); rw [Int.emod_def, mul_comm]
  have hr0 : r = 0 := by
    by_contra hr_ne
    have hr_cast : (r.natAbs : ℤ) = r := Int.natAbs_of_nonneg (Int.emod_nonneg k hmZ_pos.ne')
    have hr_lt_m : r.natAbs < m := by exact_mod_cast hr_cast.trans_lt (Int.emod_lt_of_pos k hmZ_pos)
    exact Nat.find_min hex hr_lt_m ⟨Int.natAbs_pos.2 hr_ne, W', hW'W.trans hWV, hW'_ne, t',
      hφ_t'.trans hr_cast.symm⟩
  exact ⟨q, sub_eq_zero.1 (hφ_inj (hW'W.trans hWV) ((hφ_t'.trans hr0).trans (map_zero _).symm))⟩

private lemma exists_mono_freeYoneda_of_nonZero_subsheaf
    {X : TopCat.{u}} [PreirreducibleSpace X] {V : Opens X}
    {K : X.Sheaf AddCommGrpCat.{u}} (hK : ¬ IsZero K)
    (ιK : K ⟶ PaperLib.TopCat.Sheaf.openZeroExt V
      (PaperLib.TopCat.locallyConstantAddSheaf X (ULift.{u} ℤ)))
    [Mono ιK] :
    ∃ (W : Opens X) (_ : Nonempty ↥W)
      (ψ : (freeYonedaSheafFunctor (Opens.grothendieckTopology X)).obj W ⟶ K),
      Mono ψ ∧
        ∀ x ∈ W, IsIso ((_root_.TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map ψ.hom) := by
  let C := PaperLib.TopCat.locallyConstantAddSheaf X (ULift.{u} ℤ)
  obtain ⟨m, hm_pos, W, hW_ne, s_m, hs_m, hdiv⟩ :=
    exists_minimal_section_of_nonZero_subsheaf hK ιK
  let ZW : X.Sheaf AddCommGrpCat.{u} :=
    (freeYonedaSheafFunctor (Opens.grothendieckTopology X)).obj W
  let ψ : ZW ⟶ K := (freeYonedaSheafSectionsEquiv (Opens.grothendieckTopology X) W K).symm s_m
  let αW : ZW ⟶ C :=
    (freeYonedaSheafFunctor (Opens.grothendieckTopology X)).map (homOfLE (le_top : W ≤ ⊤)) ≫
      PaperLib.TopCat.freeYonedaTopToLocallyConstant X
  have hψ_comp : ψ ≫ ιK ≫ PaperLib.TopCat.Sheaf.openZeroExtι V C = (m : ℤ) • αW := by
    apply (freeYonedaSheafSectionsEquiv (Opens.grothendieckTopology X) W C).injective
    rw [map_zsmul, freeYonedaSheafSectionsEquiv_naturality_right,
      AddEquiv.apply_symm_apply, freeYonedaSheafSectionsEquiv_naturality_left]
    erw [PaperLib.TopCat.freeYonedaSheafSectionsEquiv_freeYonedaTopToLocallyConstant X]
    have : Nonempty ↥W := hW_ne
    have lhs_eq := (PaperLib.TopCat.locallyConstantOpenIntAddEquiv W).symm_apply_apply
      ((PaperLib.TopCat.Sheaf.openZeroExtι V C).hom.app (op W) (ιK.hom.app (op W) s_m))
    rw [hs_m, PaperLib.TopCat.locallyConstantOpenIntAddEquiv_symm_apply] at lhs_eq
    change (PaperLib.TopCat.Sheaf.openZeroExtι V C).hom.app (op W) (ιK.hom.app (op W) s_m) = _
    rw [← lhs_eq]
    exact LocallyConstant.ext fun _ ↦ ULift.ext (by change (m : ℤ) = (m : ℤ) * 1; simp)
  have hψ_iso_on : ∀ x ∈ W,
      IsIso ((_root_.TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map ψ.hom) := by
    intro x hxW; let sf := _root_.TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨fun a b hab ↦ ?_, fun g ↦ ?_⟩
    · have hcomp_eq : sf.map (ψ ≫ ιK ≫ PaperLib.TopCat.Sheaf.openZeroExtι V C).hom a =
          sf.map (ψ ≫ ιK ≫ PaperLib.TopCat.Sheaf.openZeroExtι V C).hom b := by
        have hm : (ψ ≫ ιK ≫ PaperLib.TopCat.Sheaf.openZeroExtι V C).hom =
            ψ.hom ≫ (ιK ≫ PaperLib.TopCat.Sheaf.openZeroExtι V C).hom := rfl
        rw [hm, sf.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hab]
      have hzsmul : (ψ ≫ ιK ≫ PaperLib.TopCat.Sheaf.openZeroExtι V C).hom = (m : ℤ) • αW.hom :=
        congrArg InducedCategory.Hom.hom hψ_comp
      rw [hzsmul, sf.map_zsmul] at hcomp_eq
      have hα_iso : IsIso (sf.map αW.hom) := by
        change IsIso (sf.map (((freeYonedaSheafFunctor (Opens.grothendieckTopology X)).map
          (homOfLE (le_top : W ≤ ⊤))).hom ≫
            (PaperLib.TopCat.freeYonedaTopToLocallyConstant X).hom))
        rw [sf.map_comp]
        have h1 := PaperLib.TopCat.isIso_stalk_freeYonedaSheaf_map_top_of_mem W hxW
        have h2 : IsIso (sf.map (PaperLib.TopCat.freeYonedaTopToLocallyConstant X).hom) :=
          (_root_.TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙ sf).map_isIso
            (PaperLib.TopCat.freeYonedaTopToLocallyConstant X)
        exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2
      exact (ConcreteCategory.bijective_of_isIso (sf.map αW.hom)).1
        (zsmul_stalk_locallyConstant_injective x (Nat.cast_ne_zero.2 hm_pos.ne') hcomp_eq)
    · obtain ⟨U₀, hxU₀, t₀, rfl⟩ := K.presheaf.exists_germ_eq g
      let W' : Opens X := U₀ ⊓ W; have : Nonempty ↥W' := ⟨⟨x, hxU₀, hxW⟩⟩
      obtain ⟨q, hq⟩ := hdiv inf_le_right (K.obj.map (homOfLE inf_le_left).op t₀)
      let cW := freeYonedaSheafSectionsEquiv (Opens.grothendieckTopology X) W ZW (𝟙 ZW)
      have hψ_cW : ψ.hom.app (op W) cW = s_m := by
        have hnat := (freeYonedaSheafSectionsEquiv_naturality_right
          (Opens.grothendieckTopology X) (𝟙 ZW) ψ).symm
        rwa [Category.id_comp, AddEquiv.apply_symm_apply] at hnat
      have hg_eq : K.presheaf.germ U₀ x hxU₀ t₀ = q • K.presheaf.germ W x hxW s_m := by
        rw [← K.presheaf.germ_res_apply (homOfLE (inf_le_left : W' ≤ U₀)) x ⟨hxU₀, hxW⟩ t₀, hq,
          map_zsmul, K.presheaf.germ_res_apply (homOfLE (inf_le_right : W' ≤ W)) x ⟨hxU₀, hxW⟩ s_m]
      let g₀ : sf.obj ZW.obj := ZW.presheaf.germ W x hxW cW
      refine ⟨q • g₀, ?_⟩; rw [map_zsmul]
      have hgerm := (_root_.TopCat.Presheaf.stalkFunctor_map_germ_apply W x hxW ψ.hom cW).trans
        (congrArg _ hψ_cW)
      exact (congrArg (q • ·) hgerm).trans hg_eq.symm
  have hψ_mono : Mono ψ := by
    have : ∀ x : X, Mono ((_root_.TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map ψ.hom) := by
      intro x; by_cases hxW : x ∈ W
      · have := hψ_iso_on x hxW; infer_instance
      · exact (AddCommGrpCat.mono_iff_injective _).2 fun a b _ ↦
          (AddCommGrpCat.subsingleton_of_isZero
            (PaperLib.TopCat.isZero_stalk_freeYonedaSheaf_of_notMem W hxW)).elim a b
    exact _root_.TopCat.Presheaf.mono_of_stalk_mono ψ
  exact ⟨W, hW_ne, ψ, hψ_mono, hψ_iso_on⟩

private lemma subsingleton_H_of_irreducible
    {X : TopCat.{u}} [NoetherianSpace X] [IrreducibleSpace X] {d : ℕ}
    (ih : GlobalVanishingBelow.{u} d) (hd : topologicalKrullDim X ≤ d)
    {n : ℕ} (hn : d < n) (F : X.Sheaf AddCommGrpCat.{u}) :
    Subsingleton (_root_.CategoryTheory.Sheaf.H.{u} F n) := by
  refine subsingleton_H_of_quotient_freeYoneda n (fun V Q π _ ↦ ?_) F
  let C := PaperLib.TopCat.locallyConstantAddSheaf X (ULift.{u} ℤ)
  let π' : PaperLib.TopCat.Sheaf.openZeroExt V C ⟶ Q :=
    (PaperLib.TopCat.freeYonedaSheafIsoOpenZeroExt V).inv ≫ π
  have : Epi π' := epi_comp _ _
  let K : X.Sheaf AddCommGrpCat.{u} := kernel π'
  let ιK : K ⟶ PaperLib.TopCat.Sheaf.openZeroExt V C := kernel.ι π'
  have hSQ : (ShortComplex.mk ιK π' (kernel.condition π')).ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel π')
      mono_f := inferInstance, epi_g := inferInstance }
  have hV_van : Subsingleton
      (_root_.CategoryTheory.Sheaf.H.{u} (PaperLib.TopCat.Sheaf.openZeroExt V C) n) :=
    subsingleton_H_of_iso (PaperLib.TopCat.freeYonedaSheafIsoOpenZeroExt V).symm n
      (subsingleton_H_freeYoneda_of_irreducible ih hd V hn)
  refine _root_.CategoryTheory.Sheaf.H.subsingleton_X₃ hSQ n (n + 1) rfl hV_van ?_
  by_cases hK : IsZero K
  · exact TauCeti.subsingleton_ext_of_isZero_right _ hK (n + 1)
  · obtain ⟨W, hW_ne, ψ, hψ_mono, hψ_iso_on⟩ := exists_mono_freeYoneda_of_nonZero_subsheaf hK ιK
    have hcok_zero : ∀ y ∉ (W.compl : Set X),
        IsZero (_root_.TopCat.Presheaf.stalk (cokernel ψ).obj y) := by
      intro y hy; have hyW : y ∈ W := by by_contra h; exact hy h
      let st := _root_.TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
        _root_.TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y
      have : IsIso (st.map ψ) := hψ_iso_on y hyW
      have hπ0 : st.map (cokernel.π ψ) = 0 := by
        rw [← cancel_epi (st.map ψ), ← st.map_comp, cokernel.condition, st.map_zero, comp_zero]
      have : Epi (st.map (cokernel.π ψ)) := st.map_epi (cokernel.π ψ)
      change IsZero (st.obj (cokernel ψ))
      rw [IsZero.iff_id_eq_zero, ← cancel_epi (st.map (cokernel.π ψ)),
        Category.comp_id, comp_zero, hπ0]
    have hW_compl_ne : (W.compl : Set X) ≠ Set.univ := fun huniv ↦ by
      obtain ⟨⟨x, hxW⟩⟩ := hW_ne; exact (huniv ▸ Set.mem_univ x : x ∈ (W.compl : Set X)) hxW
    have hW_compl_dim : topologicalKrullDim ↥W.compl + 1 ≤ (d : WithBot ℕ∞) :=
      (W.compl.isClosed.topologicalKrullDim_add_one_le hW_compl_ne).trans hd
    have hcok_van := subsingleton_H_of_isZero_stalk_compl_of_add_one_le ih W.compl hW_compl_dim
      (cokernel ψ) hcok_zero (k := n + 1) (by omega)
    have hZW_van := subsingleton_H_freeYoneda_of_irreducible ih hd W (r := n + 1) (by omega)
    have hSK : (ShortComplex.mk ψ (cokernel.π ψ) (cokernel.condition ψ)).ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel ψ)
        mono_f := hψ_mono, epi_g := inferInstance }
    exact _root_.CategoryTheory.Sheaf.H.subsingleton_X₂ hSK (n + 1) hZW_van hcok_van

private lemma subsingleton_H_of_finset_irreducible_cover {d : ℕ}
    (ih : GlobalVanishingBelow.{u} d) :
    ∀ (m : ℕ) (Y : TopCat.{u}) [NoetherianSpace Y], topologicalKrullDim Y ≤ d →
      ∀ (S : Finset (Closeds Y)), S.card ≤ m →
        (∀ Z ∈ S, IsIrreducible (Z : Set Y)) → S.sup id = ⊤ →
        ∀ {n : ℕ}, d < n → ∀ (F : Y.Sheaf AddCommGrpCat.{u}),
          Subsingleton (_root_.CategoryTheory.Sheaf.H.{u} F n)
  | 0, Y, _, _, S, hcard, _, htop, n, _, F => by
    rw [Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard), Finset.sup_empty] at htop
    have hEmpty : IsEmpty Y := ⟨fun y ↦ by
      have hy : y ∈ ((⊤ : Closeds Y) : Set Y) := trivial; rwa [← htop] at hy⟩
    exact (PaperLib.TopCat.hasSheafCohomologicalDimLT_zero_iff_isEmpty Y).2 hEmpty n
      (Nat.zero_le n) F
  | m + 1, Y, _, hd, S, hcard, hIrr, htop, n, hn, F => by
    classical
    by_cases hS : S = ∅
    · rw [hS, Finset.sup_empty] at htop
      have hEmpty : IsEmpty Y := ⟨fun y ↦ by
        have hy : y ∈ ((⊤ : Closeds Y) : Set Y) := trivial; rwa [← htop] at hy⟩
      exact (PaperLib.TopCat.hasSheafCohomologicalDimLT_zero_iff_isEmpty Y).2 hEmpty n
        (Nat.zero_le n) F
    · obtain ⟨Z₁, hZ₁_mem⟩ := Finset.nonempty_iff_ne_empty.2 hS
      let S' : Finset (Closeds Y) := S.erase Z₁
      have hcard' : S'.card ≤ m :=
        Nat.le_of_lt_succ ((Finset.card_erase_lt_of_mem hZ₁_mem).trans_le hcard)
      let Z₂ : Closeds Y := S'.sup id
      have hsup : Z₁ ⊔ Z₂ = ⊤ := by
        have hins : insert Z₁ S' = S := Finset.insert_erase hZ₁_mem
        have h1 : (insert Z₁ S').sup id = ⊤ := (congrArg (Finset.sup · id) hins).trans htop
        rwa [Finset.sup_insert, id_eq] at h1
      have hIrr' : ∀ C ∈ S', IsIrreducible (C : Set Y) :=
        fun C hC ↦ hIrr C (Finset.mem_of_mem_erase hC)
      by_cases hle : Z₁ ≤ Z₂
      · exact subsingleton_H_of_finset_irreducible_cover ih m Y hd S' hcard' hIrr'
          ((sup_of_le_right hle).symm.trans hsup) hn F
      · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        have : IrreducibleSpace (_root_.TopCat.of ↥Z₁) :=
          Subtype.irreducibleSpace (hIrr Z₁ hZ₁_mem)
        have : NoetherianSpace (_root_.TopCat.of ↥Z₁) :=
          TopologicalSpace.NoetherianSpace.set (Z₁ : Set Y)
        have hZ₁_dim : topologicalKrullDim (_root_.TopCat.of ↥Z₁) ≤ d :=
          Topology.IsInducing.subtypeVal.topologicalKrullDim_le.trans hd
        have hQ₁_van := subsingleton_H_closedQuotient_of_pullback Z₁ F (k + 1)
          (subsingleton_H_of_irreducible ih hZ₁_dim hn _)
        have : NoetherianSpace (_root_.TopCat.of ↥Z₂) :=
          TopologicalSpace.NoetherianSpace.set (Z₂ : Set Y)
        have hZ₂_dim : topologicalKrullDim (_root_.TopCat.of ↥Z₂) ≤ d :=
          Topology.IsInducing.subtypeVal.topologicalKrullDim_le.trans hd
        let resClosed : ↥S' → Closeds (_root_.TopCat.of ↥Z₂) := fun C ↦
          ⟨Subtype.val ⁻¹' (C.1 : Set Y), C.1.isClosed.preimage continuous_subtype_val⟩
        let SZ₂ : Finset (Closeds (_root_.TopCat.of ↥Z₂)) := Finset.univ.image resClosed
        have hSZ₂_card : SZ₂.card ≤ m := Finset.card_image_le.trans (by simpa using hcard')
        have hSZ₂_irr : ∀ W ∈ SZ₂, IsIrreducible (W : Set (_root_.TopCat.of ↥Z₂)) := by
          intro W hW; obtain ⟨C, -, rfl⟩ := Finset.mem_image.1 hW
          have hCZ₂ : (C.1 : Set Y) ⊆ (Z₂ : Set Y) := Finset.le_sup (f := id) C.2
          have : IrreducibleSpace ↥C.1 := Subtype.irreducibleSpace (hIrr' C.1 C.2)
          have hrange : Set.range (Set.inclusion hCZ₂) = (resClosed C : Set ↥Z₂) := by
            ext ⟨y, _⟩
            exact ⟨fun ⟨⟨_, hz⟩, heq⟩ ↦ by cases heq; exact hz, fun hyC ↦ ⟨⟨y, hyC⟩, rfl⟩⟩
          rw [← hrange, ← Set.image_univ]
          exact (IrreducibleSpace.isIrreducible_univ (X := ↥C.1)).image _
            (continuous_inclusion hCZ₂).continuousOn
        have hSZ₂_top : SZ₂.sup id = ⊤ := by
          ext ⟨y, hy⟩
          simp only [Closeds.coe_finset_sup, Closeds.coe_top, Set.mem_univ, iff_true]
          have hy' : y ∈ ((S'.sup id : Closeds Y) : Set Y) := hy
          rw [Closeds.coe_finset_sup, Finset.sup_set_eq_biUnion] at hy'
          obtain ⟨C, hCS', hyC⟩ := Set.mem_iUnion₂.1 hy'
          rw [Finset.sup_set_eq_biUnion]
          exact Set.mem_iUnion₂.2 ⟨resClosed ⟨C, hCS'⟩,
            Finset.mem_image_of_mem _ (Finset.mem_univ _), hyC⟩
        have hQ₂_van := subsingleton_H_closedQuotient_of_pullback Z₂ F (k + 1)
          (subsingleton_H_of_finset_irreducible_cover ih m (_root_.TopCat.of ↥Z₂) hZ₂_dim
            SZ₂ hSZ₂_card hSZ₂_irr hSZ₂_top hn _)
        let δ := biprod.lift (PaperLib.TopCat.Sheaf.toClosedQuotient Z₁ F)
          (PaperLib.TopCat.Sheaf.toClosedQuotient Z₂ F)
        have : Mono δ := PaperLib.TopCat.Sheaf.mono_biprodLift_toClosedQuotient_of_sup_eq_top hsup F
        have hMV : (ShortComplex.mk δ (cokernel.π δ) (cokernel.condition δ)).ShortExact :=
          { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel δ)
            mono_f := inferInstance, epi_g := inferInstance }
        have hssub : ((Z₁ ⊓ Z₂ : Closeds Y) : Set Y) ⊂ (Z₁ : Set Y) :=
          ⟨Set.inter_subset_left, fun h ↦ hle (fun x hx ↦ (h hx).2)⟩
        have hinf_dim : topologicalKrullDim ↥(Z₁ ⊓ Z₂ : Closeds Y) + 1 ≤ (d : WithBot ℕ∞) :=
          ((hIrr Z₁ hZ₁_mem).topologicalKrullDim_add_one_le
            (Z₁ ⊓ Z₂).isClosed hssub).trans hZ₁_dim
        have hcok_van := subsingleton_H_of_isZero_stalk_compl_of_add_one_le ih (Z₁ ⊓ Z₂) hinf_dim
          (cokernel δ) (fun _ hx ↦
            PaperLib.TopCat.Sheaf.isZero_stalk_cokernel_biprodLift_toClosedQuotient_of_notMem_inf
              hsup F hx) (k := k) (by omega)
        exact _root_.CategoryTheory.Sheaf.H.subsingleton_X₁ hMV k (k + 1) rfl hcok_van
          (subsingleton_H_biprod (k + 1) hQ₁_van hQ₂_van)

/-- **Grothendieck's Vanishing Theorem (global form).** On any Noetherian topological space $X$
with $\dim_{\mathrm{Krull}}(X) \le d$ ($d \in \mathbb{N}$), the global sheaf cohomology group
$H^n(X, F)$ vanishes for every sheaf of abelian groups $F$ on $X$ and every degree $n > d$. -/
theorem subsingleton_H_of_topologicalKrullDim_le
    {X : TopCat.{u}} [NoetherianSpace X] {d : ℕ} (hd : topologicalKrullDim X ≤ d)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) {n : ℕ} (hn : d < n) :
    Subsingleton (_root_.CategoryTheory.Sheaf.H.{u} F n) := by
  revert X F n
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro X _ hd F n hn
    obtain ⟨S, hS_irr, hS_top⟩ :=
      TopologicalSpace.NoetherianSpace.exists_finset_irreducible (⊤ : Closeds X)
    exact subsingleton_H_of_finset_irreducible_cover
      (fun Y _ e hed hY n' hen' G ↦ ih e hed hY G hen') S.card X hd S le_rfl
      (fun Z hZ ↦ hS_irr ⟨Z, hZ⟩) hS_top.symm hn F

/-- **Grothendieck's Vanishing Theorem (local form).** On any Noetherian topological space $X$
with $\dim_{\mathrm{Krull}}(X) \le d$ ($d \in \mathbb{N}$), the sheaf cohomology group $H^n(U, F)$
over every open subset $U \subseteq X$ vanishes for every sheaf of abelian groups $F$ on $X$ and
every degree $n > d$. -/
theorem subsingleton_H'_of_topologicalKrullDim_le
    {X : TopCat.{u}} [NoetherianSpace X] {d : ℕ} (hd : topologicalKrullDim X ≤ d)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (U : Opens X)
    {n : ℕ} (hn : d < n) : Subsingleton (F.H' n U) := by
  let J := Opens.grothendieckTopology X
  let K := Opens.grothendieckTopology (_root_.TopCat.of ↥U)
  have : PreservesFiniteColimits (U.sheafRestrict (C := AddCommGrpCat.{u})) := by
    have hp :
        PreservesFiniteColimits (_root_.TopCat.Sheaf.pullback AddCommGrpCat.{u} U.inclusion') := by
      have := (_root_.TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u}
        U.inclusion').leftAdjoint_preservesColimits.{0, 0}
      infer_instance
    exact @preservesFiniteColimits_of_natIso _ _ _ _ _ _
      (U.isOpenEmbedding.sheafPullbackIso (A := AddCommGrpCat.{u})) hp
  have : PreservesFiniteColimits (J.overPullback AddCommGrpCat.{u} U) :=
    preservesFiniteColimits_of_natIso (U.sheafRestrictSheafEquivOver (A := AddCommGrpCat.{u}))
  have : HasExt.{u} (Sheaf (J.over U) AddCommGrpCat.{u}) := IsGrothendieckAbelian.hasExt _
  let e₁ := F.cohomologyPresheafObjIsoOverH n U
  let hterm : IsTerminal (U.overEquivalence.inverse.obj (⊤ : Opens (_root_.TopCat.of ↥U))) :=
    IsTerminal.ofUniqueHom
      (fun V ↦ Over.homMk (homOfLE (fun x hx ↦ ⟨⟨x, V.hom.le hx⟩, trivial, rfl⟩))
        (Subsingleton.elim _ _))
      (fun _ _ ↦ Over.OverMorphism.ext (Subsingleton.elim _ _))
  let e₂ := ((F.over U).cohomologyPresheafObjIsoH n hterm).symm
  let G : Sheaf K AddCommGrpCat.{u} :=
    (U.overEquivalence.sheafCongr (J.over U) K AddCommGrpCat.{u}).functor.obj (F.over U)
  let e₃ := (TauCeti.CategoryTheory.cohomologyPresheafObjIsoSheafCongr (J.over U) K
    U.overEquivalence (F.over U) n ⊤).symm
  let e₄ := G.cohomologyPresheafObjIsoH n isTerminalTop
  have : NoetherianSpace (_root_.TopCat.of ↥U) := TopologicalSpace.NoetherianSpace.set (U : Set X)
  have hU_dim : topologicalKrullDim (_root_.TopCat.of ↥U) ≤ d :=
    Topology.IsInducing.subtypeVal.topologicalKrullDim_le.trans hd
  have := subsingleton_H_of_topologicalKrullDim_le hU_dim G hn
  exact Function.Injective.subsingleton
    (f := ConcreteCategory.hom (e₁ ≪≫ e₂ ≪≫ e₃ ≪≫ e₄).hom)
    (ConcreteCategory.bijective_of_isIso _).injective

end GrothendieckVanishing
end PaperLib.CategoryTheory.Sheaf

namespace PaperLib.TopCat

section DimensionInequalities

/-- On a Noetherian topological space $X$ with $\dim_{\mathrm{Krull}}(X) \le d$, the global sheaf
cohomological dimension of $X$ is at most $d$. -/
theorem hasSheafCohomologicalDimLE_of_topologicalKrullDim_le
    {X : TopCat.{u}} [NoetherianSpace X] {d : ℕ} (hd : topologicalKrullDim X ≤ d) :
    HasSheafCohomologicalDimLE X d :=
  fun _ hk F ↦ PaperLib.CategoryTheory.Sheaf.subsingleton_H_of_topologicalKrullDim_le hd F hk

/-- On a Noetherian topological space $X$ with $\dim_{\mathrm{Krull}}(X) \le d$, the local sheaf
cohomological dimension of $X$ is at most $d$. -/
theorem hasLocalSheafCohomologicalDimLE_of_topologicalKrullDim_le
    {X : TopCat.{u}} [NoetherianSpace X] {d : ℕ} (hd : topologicalKrullDim X ≤ d) :
    HasLocalSheafCohomologicalDimLE X d :=
  fun _ hk U F ↦ PaperLib.CategoryTheory.Sheaf.subsingleton_H'_of_topologicalKrullDim_le hd F U hk

/-- On any Noetherian topological space $X$, the local sheaf cohomological dimension is bounded
above by the topological Krull dimension in `WithBot ℕ∞`. -/
theorem localSheafCohomologicalDim_le_topologicalKrullDim (X : TopCat.{u}) [NoetherianSpace X] :
    localSheafCohomologicalDim X ≤ topologicalKrullDim X := by
  cases hd : topologicalKrullDim X with
  | bot =>
    have : IsEmpty X := PaperLib.CategoryTheory.Sheaf.isEmpty_of_topologicalKrullDim_eq_bot hd
    exact le_of_eq ((localSheafCohomologicalDim_eq_bot_iff_isEmpty X).2 this)
  | coe a =>
    cases a with
    | top => exact le_top
    | coe d =>
      rw [WithBot.coe_natCast, localSheafCohomologicalDim_le_natCast_iff X]
      exact hasLocalSheafCohomologicalDimLE_of_topologicalKrullDim_le
        (by rw [hd, WithBot.coe_natCast])

/-- On any Noetherian topological space $X$, the global sheaf cohomological dimension is bounded
above by the topological Krull dimension in `WithBot ℕ∞`. -/
theorem sheafCohomologicalDim_le_topologicalKrullDim (X : TopCat.{u}) [NoetherianSpace X] :
    sheafCohomologicalDim X ≤ topologicalKrullDim X :=
  (sheafCohomologicalDim_le_localSheafCohomologicalDim X).trans
    (localSheafCohomologicalDim_le_topologicalKrullDim X)

/-- On any Noetherian topological space $X$, the supremum of flasque dimensions over all sheaves
of abelian groups is bounded above by `topologicalKrullDim X + 1` in `WithBot ℕ∞`. -/
theorem iSup_flasqueDim_le_topologicalKrullDim_add_one (X : TopCat.{u}) [NoetherianSpace X] :
    (⨆ F : _root_.CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u},
      PaperLib.CategoryTheory.Sheaf.flasqueDim F) ≤ topologicalKrullDim X + 1 :=
  (iSup_flasqueDim_le_localSheafCohomologicalDim_add_one X).trans
    (add_le_add_left (localSheafCohomologicalDim_le_topologicalKrullDim X) 1)

end DimensionInequalities
end PaperLib.TopCat

namespace PaperLib.CategoryTheory.Sheaf

section FlasqueAndLocalCohomologyConsequences
variable {X : TopCat.{u}} [NoetherianSpace X] {d : ℕ}

/-- On a Noetherian topological space $X$ with $\dim_{\mathrm{Krull}}(X) \le d$, every sheaf of
abelian groups $F$ on $X$ has flasque dimension at most $d + 1$. -/
theorem hasFlasqueDimLE_succ_of_topologicalKrullDim_le (hd : topologicalKrullDim X ≤ d)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) : HasFlasqueDimLE F (d + 1) :=
  PaperLib.TopCat.HasLocalSheafCohomologicalDimLE.hasFlasqueDimLE_succ
    (PaperLib.TopCat.hasLocalSheafCohomologicalDimLE_of_topologicalKrullDim_le hd) F

/-- On a Noetherian topological space $X$ with $\dim_{\mathrm{Krull}}(X) \le d$, every sheaf of
abelian groups $F$ on $X$ satisfies `flasqueDim F ≤ (d + 1 : ℕ)` in `WithBot ℕ∞`. -/
theorem flasqueDim_le_succ_of_topologicalKrullDim_le (hd : topologicalKrullDim X ≤ d)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    flasqueDim F ≤ ((d + 1 : ℕ) : WithBot ℕ∞) :=
  (flasqueDim_le_natCast_iff F (d + 1)).2 (hasFlasqueDimLE_succ_of_topologicalKrullDim_le hd F)

/-- On a Noetherian topological space $X$ with $\dim_{\mathrm{Krull}}(X) \le d$, cohomology
$H_S^n(W, F)$ with supports in any closed subset $S \subseteq X$ over any open $W \subseteq X$
vanishes for every abelian sheaf $F$ and every degree $n > d + 1$. -/
theorem subsingleton_supportedH_of_topologicalKrullDim_le (hd : topologicalKrullDim X ≤ d)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (S : Closeds X) (W : Opens X) {n : ℕ} (hn : d + 1 < n) : Subsingleton (F.supportedH S W n) :=
  (hasFlasqueDimLE_succ_of_topologicalKrullDim_le hd F).subsingleton_supportedH S W hn

/-- On a Noetherian topological space $X$ with $\dim_{\mathrm{Krull}}(X) \le d$, the local
cohomology sheaf $\mathcal{H}_S^n(F)$ with supports in any closed subset $S \subseteq X$ is zero
for every abelian sheaf $F$ and every degree $n > d + 1$. -/
theorem isZero_supportedHSheaf_of_topologicalKrullDim_le (hd : topologicalKrullDim X ≤ d)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (S : Closeds X) {n : ℕ} (hn : d + 1 < n) : IsZero (F.supportedHSheaf S n) :=
  (hasFlasqueDimLE_succ_of_topologicalKrullDim_le hd F).isZero_supportedHSheaf S hn

end FlasqueAndLocalCohomologyConsequences

section ModuleSheavesAndTopDegree

/-- Global sections of sheaves of $R$-modules on $X$ form an additive functor. -/
scoped instance instAdditiveΓModuleCat {X : TopCat.{u}} {R : Type u} [Ring R] :
    (_root_.CategoryTheory.Sheaf.Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- **Grothendieck's Vanishing Theorem for Sheaves of Modules.** On a Noetherian topological space
$X$ with $\dim_{\mathrm{Krull}}(X) \le d$ ($d \in \mathbb{N}$), for every commutative ring $R$,
every sheaf of $R$-modules $M$ on $X$, and every degree $n > d$, the right derived global section
module $((R^n \Gamma)(M))$ is zero. -/
theorem isZero_rightDerived_Γ_moduleCat_of_topologicalKrullDim_le
    {X : TopCat.{u}} [NoetherianSpace X] {R : Type u} [CommRing R] {d : ℕ}
    (hd : topologicalKrullDim X ≤ d)
    (M : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)) {n : ℕ} (hn : d < n) :
    IsZero (((_root_.CategoryTheory.Sheaf.Γ
      (Opens.grothendieckTopology X) (ModuleCat.{u} R)).rightDerived n).obj M) := by
  have : (_root_.CategoryTheory.Sheaf.Γ
      (Opens.grothendieckTopology X) (ModuleCat.{u} R)).Additive :=
    Functor.additive_of_preserves_binary_products _
  let F := forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}
  let e := (TauCeti.Topology.moduleCohomologyForgetComparison X R n).app M
  have hsub := subsingleton_H_of_topologicalKrullDim_le hd
    ((sheafCompose (Opens.grothendieckTopology X) F).obj M) hn
  have hzForget : IsZero (F.obj (((_root_.CategoryTheory.Sheaf.Γ
      (Opens.grothendieckTopology X) (ModuleCat.{u} R)).rightDerived n).obj M)) :=
    ((AddCommGrpCat.isZero_iff_subsingleton).2 hsub).of_iso e
  exact (IsZero.iff_id_eq_zero _).2 (F.map_injective (by simpa using hzForget.eq_of_src _ 0))

/-- On a Noetherian topological space $X$ with $\dim_{\mathrm{Krull}}(X) \le d$, for every short
exact sequence $0 \longrightarrow F_1 \longrightarrow F_2 \longrightarrow F_3 \longrightarrow 0$
of sheaves of abelian groups on $X$, the induced map $H^d(X, F_2) \longrightarrow H^d(X, F_3)$ in
top degree $d$ is surjective. -/
theorem surjective_H_map_top_of_topologicalKrullDim_le
    {X : TopCat.{u}} [NoetherianSpace X] {d : ℕ} (hd : topologicalKrullDim X ≤ d)
    {S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
    (hS : S.ShortExact) : Function.Surjective (_root_.CategoryTheory.Sheaf.H.map S.g d) :=
  _root_.CategoryTheory.Sheaf.H.map_g_surjective hS d (d + 1) rfl
    (subsingleton_H_of_topologicalKrullDim_le hd S.X₁ (Nat.lt_succ_self d))

/-- Categorical form of top-degree right exactness: on a Noetherian space $X$ with
`topologicalKrullDim X ≤ d`, `functorH _ d` maps the epimorphism `S.g` of any short exact
sequence of abelian sheaves to an epimorphism in `AddCommGrpCat`. -/
theorem epi_functorH_map_top_of_topologicalKrullDim_le
    {X : TopCat.{u}} [NoetherianSpace X] {d : ℕ} (hd : topologicalKrullDim X ≤ d)
    {S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
    (hS : S.ShortExact) :
    Epi ((_root_.CategoryTheory.Sheaf.functorH (Opens.grothendieckTopology X) d).map S.g) := by
  rw [AddCommGrpCat.epi_iff_surjective]; intro y
  obtain ⟨x, hx⟩ := surjective_H_map_top_of_topologicalKrullDim_le hd hS y; exact ⟨x, hx⟩

/-- Local open version of top-degree surjectivity on `Ext` from the free representable sheaf on
$U \subseteq X$ when $\dim_{\mathrm{Krull}}(X) \le d$. -/
theorem surjective_postcomp_g_top_of_topologicalKrullDim_le
    {X : TopCat.{u}} [NoetherianSpace X] {d : ℕ} (hd : topologicalKrullDim X ≤ d)
    {S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
    (hS : S.ShortExact) (U : Opens X) :
    Function.Surjective ((Abelian.Ext.mk₀ S.g).postcomp
      ((freeYonedaSheafFunctor (Opens.grothendieckTopology X)).obj U) (add_zero d)) :=
  _root_.CategoryTheory.Sheaf.H'.postcomp_g_surjective hS U d
    (subsingleton_H'_of_topologicalKrullDim_le hd S.X₁ U (Nat.lt_succ_self d))

/-- Local open version of top-degree surjectivity: on a Noetherian space $X$ with
$\dim_{\mathrm{Krull}}(X) \le d$, every short exact sequence of abelian sheaves induces a
surjection $H^d(U, F_2) \longrightarrow H^d(U, F_3)$ over every open subset $U \subseteq X$. -/
theorem surjective_cohomologyPresheaf_map_top_of_topologicalKrullDim_le
    {X : TopCat.{u}} [NoetherianSpace X] {d : ℕ} (hd : topologicalKrullDim X ≤ d)
    {S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
    (hS : S.ShortExact) (U : Opens X) :
    Function.Surjective
      (((_root_.CategoryTheory.Sheaf.cohomologyPresheafFunctor
        (Opens.grothendieckTopology X) d).map S.g).app (op U)) := by
  intro y
  obtain ⟨x, hx⟩ := surjective_postcomp_g_top_of_topologicalKrullDim_le hd hS U
    (S.X₃.H'AddEquivExt d U y)
  refine ⟨(S.X₂.H'AddEquivExt d U).symm x, (S.X₃.H'AddEquivExt d U).injective ?_⟩
  rw [_root_.CategoryTheory.Sheaf.cohomologyPresheafFunctor_map_app_apply,
    AddEquiv.apply_symm_apply]
  exact hx

/-- Categorical local open version of top-degree right exactness: on a Noetherian space $X$ with
`topologicalKrullDim X ≤ d`, `((cohomologyPresheafFunctor _ d).map S.g).app (op U)` is an
epimorphism for every short exact sequence `S` and open subset `U ⊆ X`. -/
theorem epi_cohomologyPresheaf_map_top_of_topologicalKrullDim_le
    {X : TopCat.{u}} [NoetherianSpace X] {d : ℕ} (hd : topologicalKrullDim X ≤ d)
    {S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
    (hS : S.ShortExact) (U : Opens X) :
    Epi (((_root_.CategoryTheory.Sheaf.cohomologyPresheafFunctor
      (Opens.grothendieckTopology X) d).map S.g).app (op U)) :=
  (AddCommGrpCat.epi_iff_surjective _).2
    (surjective_cohomologyPresheaf_map_top_of_topologicalKrullDim_le hd hS U)

end ModuleSheavesAndTopDegree
end PaperLib.CategoryTheory.Sheaf

namespace PaperLib.TopCat

section HausdorffNoetherianAndWitnesses

/-- Every Hausdorff ($T_2$) Noetherian space satisfies `HasLocalSheafCohomologicalDimLE X 0`. -/
theorem hasLocalSheafCohomologicalDimLE_zero_of_noetherianSpace_t2Space (X : TopCat.{u})
    [NoetherianSpace X] [T2Space X] : HasLocalSheafCohomologicalDimLE X 0 :=
  hasLocalSheafCohomologicalDimLE_of_topologicalKrullDim_le
    (topologicalKrullDim_le_zero_of_t2Space X)

/-- Every Hausdorff ($T_2$) Noetherian space satisfies `HasSheafCohomologicalDimLE X 0`. -/
theorem hasSheafCohomologicalDimLE_zero_of_noetherianSpace_t2Space
    (X : TopCat.{u}) [NoetherianSpace X] [T2Space X] : HasSheafCohomologicalDimLE X 0 :=
  hasSheafCohomologicalDimLE_of_topologicalKrullDim_le (topologicalKrullDim_le_zero_of_t2Space X)

/-- Every Hausdorff ($T_2$) Noetherian space has local sheaf cohomological dimension $\le 0$. -/
theorem localSheafCohomologicalDim_le_zero_of_noetherianSpace_t2Space (X : TopCat.{u})
    [NoetherianSpace X] [T2Space X] : localSheafCohomologicalDim X ≤ 0 :=
  (localSheafCohomologicalDim_le_topologicalKrullDim X).trans
    (topologicalKrullDim_le_zero_of_t2Space X)

/-- Every Hausdorff ($T_2$) Noetherian space has global sheaf cohomological dimension $\le 0$. -/
theorem sheafCohomologicalDim_le_zero_of_noetherianSpace_t2Space (X : TopCat.{u})
    [NoetherianSpace X] [T2Space X] : sheafCohomologicalDim X ≤ 0 :=
  (sheafCohomologicalDim_le_topologicalKrullDim X).trans (topologicalKrullDim_le_zero_of_t2Space X)

/-- Every nonempty Hausdorff ($T_2$) Noetherian space has `localSheafCohomologicalDim X = 0`. -/
theorem localSheafCohomologicalDim_eq_zero_of_noetherianSpace_t2Space
    (X : TopCat.{u}) [NoetherianSpace X] [T2Space X] [Nonempty X] :
    localSheafCohomologicalDim X = 0 := by
  refine le_antisymm (localSheafCohomologicalDim_le_zero_of_noetherianSpace_t2Space X) ?_
  rw [← not_lt, WithBot.lt_zero_iff_eq_bot, localSheafCohomologicalDim_eq_bot_iff_isEmpty X]
  exact not_isEmpty_of_nonempty X

/-- Every nonempty Hausdorff ($T_2$) Noetherian space has `sheafCohomologicalDim X = 0`. -/
theorem sheafCohomologicalDim_eq_zero_of_noetherianSpace_t2Space
    (X : TopCat.{u}) [NoetherianSpace X] [T2Space X] [Nonempty X] :
    sheafCohomologicalDim X = 0 := by
  refine le_antisymm (sheafCohomologicalDim_le_zero_of_noetherianSpace_t2Space X) ?_
  rw [← not_lt, WithBot.lt_zero_iff_eq_bot, sheafCohomologicalDim_eq_bot_iff_isEmpty X]
  exact not_isEmpty_of_nonempty X

/-- `[Nontrivial]` non-vacuity and sharpness witness at $d = 1$: McCord's four-point pseudocircle
is a nontrivial Noetherian $T_0$ space of Krull dimension $1$ carrying an abelian sheaf $F$ with
`Nontrivial (H F 1)` at top degree $1$ and `Subsingleton (H F n)` for all $n > 1$. -/
theorem exists_nontrivial_noetherian_sharp_grothendieck_vanishing_one :
    ∃ (X : TopCat.{0}), Nontrivial X ∧ NoetherianSpace X ∧
      topologicalKrullDim X = 1 ∧ sheafCohomologicalDim X = 1 ∧
      localSheafCohomologicalDim X = 1 ∧
      ∃ F : _root_.CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0},
        Nontrivial (_root_.CategoryTheory.Sheaf.H.{0} F 1) ∧
          ∀ n : ℕ, 1 < n → Subsingleton (_root_.CategoryTheory.Sheaf.H.{0} F n) :=
  ⟨PaperLib.TopologicalSpace.PseudocircleFour.topObj, inferInstance, inferInstance,
    PaperLib.TopologicalSpace.PseudocircleFour.topologicalKrullDim_eq_one,
    PaperLib.TopologicalSpace.PseudocircleFour.sheafCohomologicalDim_eq_one,
    PaperLib.TopologicalSpace.PseudocircleFour.localSheafCohomologicalDim_eq_one,
    PaperLib.TopologicalSpace.PseudocircleFour.constZSheaf,
    PaperLib.TopologicalSpace.PseudocircleFour.nontrivial_h1_constZSheaf,
    fun _ hn ↦ PaperLib.CategoryTheory.Sheaf.subsingleton_H_of_topologicalKrullDim_le
      (d := 1)
      (by rw [PaperLib.TopologicalSpace.PseudocircleFour.topologicalKrullDim_eq_one]; rfl)
      PaperLib.TopologicalSpace.PseudocircleFour.constZSheaf hn⟩

end HausdorffNoetherianAndWitnesses
end PaperLib.TopCat
