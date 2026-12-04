module

public import PaperLib.AlgebraicGeometry.Picard.Cocycle
public import PaperLib.AlgebraicGeometry.RelativeProj.Twist.Sections
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.Pushforward

import PaperLib.AlgebraicGeometry.RelativeProj.Twist.Iso
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback

/-!
# Čech Cocycle and Local Twisting-Sheaf Chart Comparisons for Relative `Proj` Twists

This module provides the Čech `1`-cocycle infrastructure and local twisting-sheaf comparison lemmas
needed to compute the Picard shift of
$\mathcal{O}_{\mathrm{Proj}_X(\mathcal{A}_{(\mathcal{L})})}(1)$ under the canonical twist
isomorphism $\tau_{\mathcal{A}, \mathcal{L}} :
\mathrm{Proj}_X(\mathcal{A}_{(\mathcal{L})}) \cong \mathrm{Proj}_X(\mathcal{A})$:

* Given a cover $W : \iota \to Y.\mathrm{Opens}$ trivializing an invertible sheaf $\mathcal{M}$ by
  nowhere-vanishing sections $s_i$, we extract a multiplicative Čech $1$-cocycle $g$
  (`exists_unitOneCocycle_of_localBasis`) and identify $[\mathcal{M}] = [\mathcal{L}_g]$ in
  $\mathrm{Pic}(Y)$ (`lineBundleClass_eq_gluedInvertibleSheaf`).
* For a graded quasi-coherent algebra $B$ generated in degree one and a degree-$1$ section
  $a \in \Gamma(B_1, U)$, the induced section of $\mathcal{O}_{\mathrm{Proj}_X(B)}(1)$ over
  $D_+(a)$ has nonvanishing locus $D_+(a)$ (`nonvanishingLocus_res_relativeProjToTwistingSheaf`),
  giving cancellation for scalar multiplication (`eq_of_smul_res_relativeProjToTwistingSheaf`).
* We compare pulled-back cocycle transition units with `f.appLE`
  (`cocycle_pullbackSectionsLE_eq_appLE`), compute degree-$1$ twist section transitions under unit
  rescaling (`twist_sections_degOne_eq`), and transfer scalar-multiplication identities for
  $\mathcal{O}(1)$ across chartwise graded homomorphisms (`section_smul_eq_of_chart_gradedHom`).

## Main declarations

In `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra`:

* `lineBundleClass_eq_gluedInvertibleSheaf`: identifies the Picard class of an invertible sheaf
  with local basis sections and transition cocycle `g` with `gluedInvertibleSheaf W hW g`.
* `exists_unitOneCocycle_of_localBasis`: extracts a multiplicative Čech `1`-cocycle from local
  nowhere-vanishing basis sections of an invertible sheaf.
* `nonvanishingLocus_res_relativeProjToTwistingSheaf`: computes the nonvanishing locus of the
  tautological degree-$1$ section of `B.relativeProjTwistingSheaf 1` over `D_+(a)`.
* `eq_of_smul_res_relativeProjToTwistingSheaf`: cancellation for scalar multiplication on the
  restricted tautological degree-$1$ section of `B.relativeProjTwistingSheaf 1`.
* `cocycle_pullbackSectionsLE_eq_appLE`: identifies a cocycle unit for pulled-back local basis
  sections with the ring-map image `f.appLE U O' hO'U v` of the downstairs transition scalar.
* `twist_sections_degOne_eq`: relates restricted degree-$1$ twisted sections on an overlap to the
  chartwise graded homomorphism `twistSectionsGradedHom` and the rescaling unit `v`.
* `section_smul_eq_of_chart_gradedHom`: transports a twisting-sheaf scalar-multiplication relation
  across a scheme morphism induced chartwise by a graded ring homomorphism `θ`.
-/

public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite
open _root_.DirectSum TopologicalSpace

namespace TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra

variable {X : Scheme.{u}}

/-! ### Čech cocycle extraction and local twisting-sheaf chart comparisons -/

private lemma presheaf_map_comp_apply {Y : Scheme.{u}} (M : Y.Modules)
    {U V W : Y.Opens} (f : W ⟶ V) (g : V ⟶ U) (h : W ⟶ U) (x : Γ(M, U)) :
    M.presheaf.map f.op (M.presheaf.map g.op x) = M.presheaf.map h.op x := by
  rw [← ConcreteCategory.comp_apply, ← M.presheaf.map_comp]; rfl

/-- If an invertible sheaf `M` on `Y` has local basis sections `s i` on an open cover `W` whose
overlap transitions are given by a `UnitOneCocycle` `g`, then `M` and `gluedInvertibleSheaf W hW g`
define the same class in `Pic(Y)`. -/
lemma lineBundleClass_eq_gluedInvertibleSheaf {Y : Scheme.{u}} {ι : Type u}
    (W : ι → Y.Opens) (hW : IsOpenCover W) (M : InvertibleSheaf Y)
    (s : ∀ i, Γ(M.obj, W i)) (hs : ∀ i, M.obj.nonvanishingLocus (s i) = W i)
    (g : UnitOneCocycle W)
    (hg : ∀ i j, M.obj.presheaf.map (homOfLE inf_le_right).op (s j) =
      (g.1 i j : Γ(Y, W i ⊓ W j)) • M.obj.presheaf.map (homOfLE inf_le_left).op (s i)) :
    LineBundleClass.mk M = LineBundleClass.mk (gluedInvertibleSheaf W hW g) := by
  have hbij (i : ι) (V : Y.Opens) (f : V ⟶ W i) :
      Function.Bijective fun r : Γ(Y, V) ↦ r • M.obj.presheaf.map f.op (s i) := by
    simpa only [Category.comp_id] using
      (Scheme.Modules.le_nonvanishingLocus_iff (s i) (𝟙 (W i))).mp (hs i).ge V f
  let F (V : Y.Opens) (t : Γ(M.obj, V)) (i : ι) : Γ(Y, V ⊓ W i) :=
    ((hbij i (V ⊓ W i) (homOfLE inf_le_right)).2
      (M.obj.presheaf.map (homOfLE inf_le_left).op t)).choose
  have hF (V : Y.Opens) (t : Γ(M.obj, V)) (i : ι) :
      F V t i • M.obj.presheaf.map (homOfLE inf_le_right).op (s i) =
        M.obj.presheaf.map (homOfLE inf_le_left).op t :=
    ((hbij i (V ⊓ W i) (homOfLE inf_le_right)).2
      (M.obj.presheaf.map (homOfLE inf_le_left).op t)).choose_spec
  let φ : M.obj ⟶ gluedModuleOfCocycle W g := liftToGluedModule W g F
    (fun V t₁ t₂ i ↦ (hbij i (V ⊓ W i) (homOfLE inf_le_right)).1 <| by
      beta_reduce; rw [add_smul, hF, hF, hF, map_add])
    (fun V r t i ↦ (hbij i (V ⊓ W i) (homOfLE inf_le_right)).1 <| by
      beta_reduce; rw [mul_smul, hF, hF, Scheme.Modules.map_smul])
    (fun {V V'} f t i ↦ (hbij i (V' ⊓ W i) (homOfLE inf_le_right)).1 <| by
      beta_reduce
      have h1 := congrArg (M.obj.presheaf.map (homOfLE (inf_le_inf_right (W i) f.le)).op) (hF V t i)
      rw [Scheme.Modules.map_smul, presheaf_map_comp_apply M.obj _ _ (homOfLE inf_le_right),
        presheaf_map_comp_apply M.obj _ _ (homOfLE (inf_le_left.trans f.le))] at h1
      rw [hF, presheaf_map_comp_apply M.obj _ _ (homOfLE (inf_le_left.trans f.le))]
      exact h1.symm)
    (fun V t ↦ (isCocycleSectionTuple_iff W g).mpr fun i j ↦
      (hbij i ((V ⊓ W i) ⊓ W j) (homOfLE (inf_le_left.trans inf_le_right))).1 <| by
      beta_reduce
      let leI : (V ⊓ W i) ⊓ W j ≤ V ⊓ W i := inf_le_left
      let leJ : (V ⊓ W i) ⊓ W j ≤ V ⊓ W j := inf_le_inf inf_le_left le_rfl
      let leIJ : (V ⊓ W i) ⊓ W j ≤ W i ⊓ W j := inf_le_inf inf_le_right le_rfl
      have hi := congrArg (M.obj.presheaf.map (homOfLE leI).op) (hF V t i)
      have hj := congrArg (M.obj.presheaf.map (homOfLE leJ).op) (hF V t j)
      have htr := congrArg (M.obj.presheaf.map (homOfLE leIJ).op) (hg i j)
      rw [Scheme.Modules.map_smul,
        presheaf_map_comp_apply M.obj _ _ (homOfLE (leI.trans inf_le_right)),
        presheaf_map_comp_apply M.obj _ _ (homOfLE (leI.trans inf_le_left))] at hi
      rw [Scheme.Modules.map_smul,
        presheaf_map_comp_apply M.obj _ _ (homOfLE (leJ.trans inf_le_right)),
        presheaf_map_comp_apply M.obj _ _ (homOfLE (leI.trans inf_le_left))] at hj
      rw [Scheme.Modules.map_smul,
        presheaf_map_comp_apply M.obj _ _ (homOfLE (leJ.trans inf_le_right)),
        presheaf_map_comp_apply M.obj _ _ (homOfLE (leI.trans inf_le_right))] at htr
      rw [htr, smul_smul, mul_comm] at hj
      exact (hi.trans hj.symm))
  have hIso : IsIso φ := @Scheme.Modules.isIso_of_forall_exists_bijective_smul Y _ _ M.property φ
    fun y ↦ by
      obtain ⟨k, hyk⟩ := hW.exists_mem y
      refine ⟨W k, hyk, s k, fun V f ↦ ?_⟩
      have hφk : φ.app (W k) (s k) = gluedBasisSection W g k := by
        refine gluedSection_ext W fun i ↦
          (gluedSectionVal_liftToGluedModule_app W g F _ _ _ _ (W k) (s k) i).trans ?_
        refine (hbij i (W k ⊓ W i) (homOfLE inf_le_right)).1 ?_
        beta_reduce
        rw [hF, gluedSectionVal_gluedBasisSection, Scheme.resUnits_coe]
        have htr := congrArg (M.obj.presheaf.map (homOfLE (le_of_eq (inf_comm (W k) (W i)))).op)
          (hg i k)
        rw [Scheme.Modules.map_smul, presheaf_map_comp_apply M.obj _ _ (homOfLE inf_le_left),
          presheaf_map_comp_apply M.obj _ _ (homOfLE inf_le_right)] at htr
        exact htr
      rw [hφk]
      exact bijective_smul_gluedBasisSection W g k V f
  exact LineBundleClass.mk_eq_mk_iff.mpr ⟨@asIso _ _ _ _ φ hIso⟩

/-- Any family of nowhere-vanishing local sections `s i ∈ Γ(M.obj, W i)` of an invertible sheaf `M`
determines a multiplicative Čech `1`-cocycle `g : UnitOneCocycle W` giving the overlap transition
relations `s j |_{W i ⊓ W j} = g i j • s i |_{W i ⊓ W j}`. -/
lemma exists_unitOneCocycle_of_localBasis {Y : Scheme.{u}} {ι : Type u}
    (W : ι → Y.Opens) (M : InvertibleSheaf Y)
    (s : ∀ i, Γ(M.obj, W i)) (hs : ∀ i, M.obj.nonvanishingLocus (s i) = W i) :
    ∃ g : UnitOneCocycle W, ∀ i j,
      M.obj.presheaf.map (homOfLE inf_le_right).op (s j) =
        (g.1 i j : Γ(Y, W i ⊓ W j)) • M.obj.presheaf.map (homOfLE inf_le_left).op (s i) := by
  have hres (i j : ι) :
      M.obj.nonvanishingLocus
          (M.obj.presheaf.map (homOfLE (inf_le_left : W i ⊓ W j ≤ W i)).op (s i)) = W i ⊓ W j ∧
      M.obj.nonvanishingLocus
          (M.obj.presheaf.map (homOfLE (inf_le_right : W i ⊓ W j ≤ W j)).op (s j)) = W i ⊓ W j := by
    rw [Scheme.Modules.nonvanishingLocus_map, Scheme.Modules.nonvanishingLocus_map, hs i, hs j]
    exact ⟨inf_eq_left.mpr inf_le_left, inf_eq_left.mpr inf_le_right⟩
  choose g hg using fun i j ↦
    (existsUnique_units_smul_eq_of_nonvanishingLocus_eq M (hres i j).1 (hres i j).2).exists
  refine ⟨⟨g, (mem_unitOneCocycleSubgroup_iff W).mpr fun i j k ↦ Units.ext ?_⟩,
    fun i j ↦ (hg i j).symm⟩
  let leI : (W i ⊓ W j) ⊓ W k ≤ W i := inf_le_left.trans inf_le_left
  let leJ : (W i ⊓ W j) ⊓ W k ≤ W j := inf_le_left.trans inf_le_right
  have hinj : Function.Injective fun r : Γ(Y, (W i ⊓ W j) ⊓ W k) ↦
      r • M.obj.presheaf.map (homOfLE leI).op (s i) := by
    simpa only [Category.comp_id] using
      ((Scheme.Modules.le_nonvanishingLocus_iff (s i) (𝟙 (W i))).mp (hs i).ge _ (homOfLE leI)).1
  apply hinj; beta_reduce
  have h1 := congrArg (M.obj.presheaf.map (homOfLE
    (inf_le_inf_right (W k) inf_le_left : (W i ⊓ W j) ⊓ W k ≤ W i ⊓ W k)).op) (hg i k)
  have h2 := congrArg (M.obj.presheaf.map (homOfLE
    (inf_le_left : (W i ⊓ W j) ⊓ W k ≤ W i ⊓ W j)).op) (hg i j)
  have h3 := congrArg (M.obj.presheaf.map (homOfLE
    (inf_le_inf_right (W k) inf_le_right : (W i ⊓ W j) ⊓ W k ≤ W j ⊓ W k)).op) (hg j k)
  rw [Scheme.Modules.map_smul, presheaf_map_comp_apply M.obj _ _ (homOfLE leI),
    presheaf_map_comp_apply M.obj _ _ (homOfLE inf_le_right)] at h1
  rw [Scheme.Modules.map_smul, presheaf_map_comp_apply M.obj _ _ (homOfLE leI),
    presheaf_map_comp_apply M.obj _ _ (homOfLE leJ)] at h2
  rw [Scheme.Modules.map_smul, presheaf_map_comp_apply M.obj _ _ (homOfLE leJ),
    presheaf_map_comp_apply M.obj _ _ (homOfLE inf_le_right)] at h3
  simp only [Units.val_mul, Scheme.resUnits_coe]
  rw [mul_comm, mul_smul, h2, h3, h1]

private lemma hom_app_map_eq_appLE {Y Z : Scheme.{u}} (f : Y ⟶ Z) {U V : Z.Opens}
    (h : V ≤ U) (x : Γ(Z, U)) :
    f.app V (Z.presheaf.map (homOfLE h).op x) =
      f.appLE U (f ⁻¹ᵁ V) (Set.preimage_mono h) x := by
  rw [← CommRingCat.comp_apply, Scheme.Hom.app_eq_appLE, Scheme.Hom.map_appLE]

private lemma hom_app_appLE_eq_comp {W Y Z : Scheme.{u}} (f : W ⟶ Y) (g : Y ⟶ Z)
    {U : Z.Opens} {V : Y.Opens} (hV : V ≤ g ⁻¹ᵁ U) (x : Γ(Z, U)) :
    f.app V (g.appLE U V hV x) = (f ≫ g).appLE U (f ⁻¹ᵁ V) (Set.preimage_mono hV) x := by
  rw [Scheme.Hom.app_eq_appLE, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]

private lemma appLE_comp_eq_of_comm {W Y₁ Y₂ Z : Scheme.{u}}
    {f₁ : W ⟶ Y₁} {g₁ : Y₁ ⟶ Z} {f₂ : W ⟶ Y₂} {g₂ : Y₂ ⟶ Z}
    (hcomm : f₁ ≫ g₁ = f₂ ≫ g₂) {U : Z.Opens} {V₁ : Y₁.Opens} {V₂ : Y₂.Opens} {O : W.Opens}
    (h₁ : V₁ ≤ g₁ ⁻¹ᵁ U) (hO₁ : O ≤ f₁ ⁻¹ᵁ V₁) (h₂ : V₂ ≤ g₂ ⁻¹ᵁ U) (hO₂ : O ≤ f₂ ⁻¹ᵁ V₂)
    (x : Γ(Z, U)) :
    f₁.appLE V₁ O hO₁ (g₁.appLE U V₁ h₁ x) = f₂.appLE V₂ O hO₂ (g₂.appLE U V₂ h₂ x) := by
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE,
    ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
  exact ConcreteCategory.congr_hom (by
    have hcongr := Scheme.Hom.congr_app hcomm U
    simp only [Scheme.Hom.appLE]
    rw [hcongr, Category.assoc, ← Functor.map_comp]; rfl) x

private lemma bijective_π_app_of_le_preimage (B : CommMon (GradedObject ℕ X.Modules))
    [∀ n, (B.X n).IsQuasicoherent] (U : X.AffineZariskiSite) (O' : B.relativeProj.Opens)
    (hO' : O' ≤ B.relativeProjToBase ⁻¹ᵁ U.toOpens) :
    Function.Bijective (((B.relativeProjTwistingSheafGlueData 1).π U).app O') :=
  (B.relativeProjTwistingSheafGlueData 1).bijective_π_app
    (B.bijective_relativeProjTwistingSheafGlueData_map_app 1)
    (hO'.trans (B.relativeProjToBase_preimage U).le)

private lemma π_app_smul (B : CommMon (GradedObject ℕ X.Modules)) [∀ n, (B.X n).IsQuasicoherent]
    (U : X.AffineZariskiSite) (W : B.relativeProj.Opens)
    (r : Γ(B.relativeProj, W)) (s : Γ(B.relativeProjTwistingSheaf 1, W)) :
    let ιU : Proj (B.gradedSectionsGrading U.toOpens) ⟶ B.relativeProj :=
      colimit.ι B.relativeProjGluingData.functor U
    (show Γ(Proj.twistingSheaf (B.gradedSectionsGrading U.toOpens) 1, ιU ⁻¹ᵁ W) from
      ((B.relativeProjTwistingSheafGlueData 1).π U).app W (r • s)) =
    ιU.app W r •
      (show Γ(Proj.twistingSheaf (B.gradedSectionsGrading U.toOpens) 1, ιU ⁻¹ᵁ W) from
        ((B.relativeProjTwistingSheafGlueData 1).π U).app W s) :=
  Scheme.Modules.Hom.app_smul ((B.relativeProjTwistingSheafGlueData 1).π U) r s

private lemma toTwistingSheaf_one_eq_chartGenerator {R σ : Type u} [CommRing R] [SetLike σ R]
    [AddSubgroupClass σ R] (𝒜 : ℕ → σ) [GradedRing 𝒜] (f : R) (hf : f ∈ 𝒜 1)
    (U : (Proj 𝒜).Opens) (hU : U ≤ Proj.basicOpen 𝒜 f) :
    Proj.toTwistingSheaf 𝒜 (j := 1) (n := 1) rfl U ⟨f, hf⟩ =
      Proj.twistingSheaf.chartGenerator 1 f hf U hU := by
  refine Proj.twistingSheaf.ext fun x ↦ ?_
  have hL : (Proj.toTwistingSheaf 𝒜 (j := 1) (n := 1) rfl U ⟨f, hf⟩).1 x = Localization.mk f 1 :=
    Proj.toTwistingSheaf_apply_apply (𝒜 := 𝒜) (j := 1) (n := 1) rfl U ⟨f, hf⟩ x
  have hR : (Proj.twistingSheaf.chartGenerator 1 f hf U hU).1 x =
      Localization.mk (f ^ (1 : ℤ).toNat)
        ⟨f ^ (-1 : ℤ).toNat, fun h ↦ hU x.2 (x.1.isPrime.mem_of_pow_mem _ h)⟩ :=
    Proj.twistingSheaf.chartGenerator_apply 1 f hf U hU x
  rw [hL, hR]
  exact Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq <| by
    change f ^ (0 : ℕ) * f = (1 : R) * f ^ (1 : ℕ); simp only [pow_zero, pow_one, one_mul])

private lemma π_app_res_relativeProjToTwistingSheaf
    (B : CommMon (GradedObject ℕ X.Modules)) [∀ n, (B.X n).IsQuasicoherent]
    (U U₀ : X.AffineZariskiSite) (hU : U.toOpens ≤ U₀.toOpens) (a : Γ(B.X 1, U₀.toOpens))
    (W : B.relativeProj.Opens) (hW : W ≤ B.relativeProjToBase ⁻¹ᵁ U.toOpens) :
    let ιU : Proj (B.gradedSectionsGrading U.toOpens) ⟶ B.relativeProj :=
      colimit.ι B.relativeProjGluingData.functor U
    (show Γ(Proj.twistingSheaf (B.gradedSectionsGrading U.toOpens) 1, ιU ⁻¹ᵁ W) from
      ((B.relativeProjTwistingSheafGlueData 1).π U).app W
        ((B.relativeProjTwistingSheaf 1).presheaf.map
          (homOfLE (hW.trans (Set.preimage_mono hU))).op
          ((B.relativeProjToTwistingSheaf (j := 1) (n := 1) rfl).app U₀.toOpens a))) =
      Proj.toTwistingSheaf (B.gradedSectionsGrading U.toOpens) (j := 1) (n := 1) rfl
        (ιU ⁻¹ᵁ W)
        ⟨DirectSum.of _ 1 ((B.X 1).presheaf.map (homOfLE hU).op a),
          B.of_mem_gradedSectionsGrading 1 _⟩ := by
  intro ιU
  let G := B.relativeProjTwistingSheafGlueData 1
  let s₀ := (B.relativeProjToTwistingSheaf (j := 1) (n := 1) rfl).app U₀.toOpens a
  have hnat_to :
      (B.relativeProjTwistingSheaf 1).presheaf.map
          ((Opens.map B.relativeProjToBase.base).map (homOfLE hU)).op s₀ =
        (B.relativeProjToTwistingSheaf (j := 1) (n := 1) rfl).app U.toOpens
          ((B.X 1).presheaf.map (homOfLE hU).op a) :=
    ((B.relativeProjToTwistingSheaf (j := 1) (n := 1) rfl).mapPresheaf.naturality_apply
      (homOfLE hU).op a).symm
  have hsec :
      (B.relativeProjTwistingSheaf 1).presheaf.map
          (homOfLE (hW.trans (Set.preimage_mono hU))).op s₀ =
        (B.relativeProjTwistingSheaf 1).presheaf.map (homOfLE hW).op
          ((B.relativeProjToTwistingSheaf (j := 1) (n := 1) rfl).app U.toOpens
            ((B.X 1).presheaf.map (homOfLE hU).op a)) :=
    (presheaf_map_comp_apply (B.relativeProjTwistingSheaf 1) (homOfLE hW)
      ((Opens.map B.relativeProjToBase.base).map (homOfLE hU)) _ s₀).symm.trans
      (congrArg ((B.relativeProjTwistingSheaf 1).presheaf.map (homOfLE hW).op) hnat_to)
  have hnatπ :
      (G.π U).app W (G.glued.presheaf.map (homOfLE hW).op
          ((B.relativeProjToTwistingSheaf (j := 1) (n := 1) rfl).app U.toOpens
            ((B.X 1).presheaf.map (homOfLE hU).op a))) =
        (Proj.twistingSheaf (B.gradedSectionsGrading U.toOpens) 1).presheaf.map
          ((Opens.map ιU.base).map (homOfLE hW)).op
          ((G.π U).app (B.relativeProjToBase ⁻¹ᵁ U.toOpens)
            ((B.relativeProjToTwistingSheaf (j := 1) (n := 1) rfl).app U.toOpens
              ((B.X 1).presheaf.map (homOfLE hU).op a))) :=
    (G.π U).mapPresheaf.naturality_apply (homOfLE hW).op _
  exact (congrArg ((G.π U).app W) hsec).trans <| hnatπ.trans <|
    (congrArg _ (B.π_app_relativeProjToTwistingSheaf_app (j := 1) (n := 1) rfl U _)).trans
      (Proj.res_toTwistingSheaf rfl _ _)

/-- For a graded quasi-coherent algebra `B` generated in degree one and a section
`a ∈ Γ(B.X 1, U)`, the restriction of the tautological section of `B.relativeProjTwistingSheaf 1`
to `V = B.relativeProjCover.f U ''ᵁ D_+(a)` has nonvanishing locus equal to `V`. -/
lemma nonvanishingLocus_res_relativeProjToTwistingSheaf
    (B : CommMon (GradedObject ℕ X.Modules)) [∀ n, (B.X n).IsQuasicoherent]
    (hB : B.IsGeneratedInDegreeOne) (U : X.AffineZariskiSite) (a : Γ(B.X 1, U.toOpens)) :
    let V : B.relativeProj.Opens :=
      B.relativeProjCover.f U ''ᵁ
        Proj.basicOpen (B.gradedSectionsGrading U.toOpens) (DirectSum.of _ 1 a)
    have hV : V ≤ B.relativeProjToBase ⁻¹ᵁ U.toOpens := by
      rw [B.relativeProjToBase_preimage U]
      exact Scheme.Hom.image_le_opensRange _ _
    let _ : SheafOfModules.isInvertible B.relativeProj (B.relativeProjTwistingSheaf 1) :=
      B.isInvertible_relativeProjTwistingSheaf hB 1
    (B.relativeProjTwistingSheaf 1).nonvanishingLocus
      ((B.relativeProjTwistingSheaf 1).presheaf.map (homOfLE hV).op
        ((B.relativeProjToTwistingSheaf (j := 1) (n := 1) rfl).app U.toOpens a)) = V := by
  intro V hV
  have : SheafOfModules.isInvertible B.relativeProj (B.relativeProjTwistingSheaf 1) :=
    B.isInvertible_relativeProjTwistingSheaf hB 1
  let G := B.relativeProjTwistingSheafGlueData 1
  let s₀ : Γ(B.relativeProjTwistingSheaf 1, B.relativeProjToBase ⁻¹ᵁ U.toOpens) :=
    (B.relativeProjToTwistingSheaf (j := 1) (n := 1) rfl).app U.toOpens a
  refine le_antisymm (Scheme.Modules.nonvanishingLocus_le _) ?_
  refine (Scheme.Modules.le_nonvanishingLocus_iff _ (𝟙 V)).mpr fun W j ↦ ?_
  have hW_pU : W ≤ B.relativeProjToBase ⁻¹ᵁ U.toOpens := j.le.trans hV
  have hW_range : W ≤ (colimit.ι B.relativeProjGluingData.functor U).opensRange :=
    j.le.trans (Scheme.Hom.image_le_opensRange _ _)
  have hπ_bij : Function.Bijective ((G.π U).app W) :=
    G.bijective_π_app (B.bijective_relativeProjTwistingSheafGlueData_map_app 1) hW_range
  let ιU : Proj (B.gradedSectionsGrading U.toOpens) ⟶ B.relativeProj :=
    colimit.ι B.relativeProjGluingData.functor U
  have hres_bij : Function.Bijective (ιU.app W) := by
    have : IsOpenImmersion ιU := B.isOpenImmersion_relativeProjCover_f U
    have := ιU.isIso_app W hW_range
    exact ConcreteCategory.bijective_of_isIso _
  let W' : (Proj (B.gradedSectionsGrading U.toOpens)).Opens := ιU ⁻¹ᵁ W
  have hW'_le : W' ≤ Proj.basicOpen (B.gradedSectionsGrading U.toOpens) (DirectSum.of _ 1 a) :=
    (Opens.map ιU.base |>.monotone j.le).trans
      (@Scheme.Hom.preimage_image_eq _ _ ιU (B.isOpenImmersion_relativeProjCover_f U) _).le
  have hπ_sec :
      (show Γ(Proj.twistingSheaf (B.gradedSectionsGrading U.toOpens) 1, W') from
        (G.π U).app W ((B.relativeProjTwistingSheaf 1).presheaf.map (j ≫ 𝟙 V).op
          ((B.relativeProjTwistingSheaf 1).presheaf.map (homOfLE hV).op s₀))) =
        Proj.twistingSheaf.chartGenerator 1 (DirectSum.of _ 1 a)
          (B.of_mem_gradedSectionsGrading 1 a) W' hW'_le := by
    have hres : (B.relativeProjTwistingSheaf 1).presheaf.map (j ≫ 𝟙 V).op
        ((B.relativeProjTwistingSheaf 1).presheaf.map (homOfLE hV).op s₀) =
        (B.relativeProjTwistingSheaf 1).presheaf.map
          (homOfLE (hW_pU.trans (Set.preimage_mono (le_rfl : U.toOpens ≤ U.toOpens)))).op s₀ :=
      presheaf_map_comp_apply (B.relativeProjTwistingSheaf 1) (j ≫ 𝟙 V) (homOfLE hV) _ s₀
    have ha_id : (B.X 1).presheaf.map (homOfLE (le_rfl : U.toOpens ≤ U.toOpens)).op a = a := by
      rw [show homOfLE (le_rfl : U.toOpens ≤ U.toOpens) = 𝟙 U.toOpens from rfl, op_id,
        (B.X 1).presheaf.map_id, ConcreteCategory.id_apply]
    exact (congrArg ((G.π U).app W) hres).trans <|
      (π_app_res_relativeProjToTwistingSheaf B U U le_rfl a W hW_pU).trans <|
      (congrArg (Proj.toTwistingSheaf (B.gradedSectionsGrading U.toOpens) rfl W')
        (Subtype.ext (congrArg (DirectSum.of _ 1) ha_id))).trans
      (toTwistingSheaf_one_eq_chartGenerator (B.gradedSectionsGrading U.toOpens)
        (DirectSum.of _ 1 a) (B.of_mem_gradedSectionsGrading 1 a) W' hW'_le)
  let cEquiv := Proj.twistingSheaf.chartSectionsLinearEquiv 1 (DirectSum.of _ 1 a)
    (B.of_mem_gradedSectionsGrading 1 a) W' hW'_le
  have hcomp :
      ((G.π U).app W ∘ fun r : Γ(B.relativeProj, W) ↦
          r • (B.relativeProjTwistingSheaf 1).presheaf.map (j ≫ 𝟙 V).op
            ((B.relativeProjTwistingSheaf 1).presheaf.map (homOfLE hV).op s₀)) =
        cEquiv ∘ (ιU.app W) := by
    funext r
    exact (π_app_smul B U W r _).trans <|
      (congrArg ((ιU.app W r) • ·) hπ_sec).trans
        (Proj.twistingSheaf.chartSectionsLinearEquiv_apply 1 (DirectSum.of _ 1 a)
          (B.of_mem_gradedSectionsGrading 1 a) W' hW'_le _).symm
  exact (Function.Bijective.of_comp_iff' hπ_bij _).mp <| hcomp ▸ cEquiv.bijective.comp hres_bij

/-- Scalar-multiplication cancellation on any open subset `O'` of `D_+(b₁)` for the tautological
degree-$1$ section of `B.relativeProjTwistingSheaf 1`. -/
lemma eq_of_smul_res_relativeProjToTwistingSheaf
    (B : CommMon (GradedObject ℕ X.Modules)) [∀ n, (B.X n).IsQuasicoherent]
    (hB : B.IsGeneratedInDegreeOne) (U₁ : X.AffineZariskiSite) (b₁ : Γ(B.X 1, U₁.toOpens))
    (O' : B.relativeProj.Opens) (hO'U₁ : O' ≤ B.relativeProjToBase ⁻¹ᵁ U₁.toOpens)
    (hO'W₁ : O' ≤ B.relativeProjCover.f U₁ ''ᵁ
      Proj.basicOpen (B.gradedSectionsGrading U₁.toOpens) (DirectSum.of _ 1 b₁))
    {r₁ r₂ : Γ(B.relativeProj, O')}
    (h : r₁ • (B.relativeProjTwistingSheaf 1).presheaf.map (homOfLE hO'U₁).op
          ((B.relativeProjToTwistingSheaf (j := 1) (n := 1) rfl).app U₁.toOpens b₁) =
        r₂ • (B.relativeProjTwistingSheaf 1).presheaf.map (homOfLE hO'U₁).op
          ((B.relativeProjToTwistingSheaf (j := 1) (n := 1) rfl).app U₁.toOpens b₁)) :
    r₁ = r₂ := by
  have : SheafOfModules.isInvertible B.relativeProj (B.relativeProjTwistingSheaf 1) :=
    B.isInvertible_relativeProjTwistingSheaf hB 1
  let W₁ : B.relativeProj.Opens := B.relativeProjCover.f U₁ ''ᵁ
    Proj.basicOpen (B.gradedSectionsGrading U₁.toOpens) (DirectSum.of _ 1 b₁)
  have hW₁ : W₁ ≤ B.relativeProjToBase ⁻¹ᵁ U₁.toOpens := by
    rw [B.relativeProjToBase_preimage U₁]; exact Scheme.Hom.image_le_opensRange _ _
  have hnv := nonvanishingLocus_res_relativeProjToTwistingSheaf B hB U₁ b₁
  have hbij := (Scheme.Modules.le_nonvanishingLocus_iff _ (𝟙 W₁)).mp hnv.ge O' (homOfLE hO'W₁)
  have hres := presheaf_map_comp_apply (B.relativeProjTwistingSheaf 1)
    ((homOfLE hO'W₁) ≫ 𝟙 W₁) (homOfLE hW₁) (homOfLE hO'U₁)
    ((B.relativeProjToTwistingSheaf (j := 1) (n := 1) rfl).app U₁.toOpens b₁)
  exact hbij.1 <| by beta_reduce; rw [hres]; exact h

private lemma map_pullbackSectionsLE_eq {Y Z : Scheme.{u}} (f : Y ⟶ Z) (M : Z.Modules)
    {U U' : Z.Opens} {V V' : Y.Opens} (hV : V ≤ f ⁻¹ᵁ U) (hV' : V' ≤ f ⁻¹ᵁ U')
    (hVV' : V' ≤ V) (hUU' : U' ≤ U) (s : Γ(M, U)) :
    ((Scheme.Modules.pullback f).obj M).presheaf.map (homOfLE hVV').op
        (f.pullbackSectionsLE M U V hV s) =
      f.pullbackSectionsLE M U' V' hV' (M.presheaf.map (homOfLE hUU').op s) := by
  rw [Scheme.Hom.pullbackSectionsLE_map f M U V' (hVV'.trans hV) (homOfLE hUU') hV' s,
    Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSectionsLE_apply]
  exact presheaf_map_comp_apply ((Scheme.Modules.pullback f).obj M) _ _ _ _

/-- On any open `O' ≤ V₁ ⊓ V₂` mapping into `U ≤ U₁ ⊓ U₂`, the transition scalar `u` for pulled-back
local basis sections of an invertible sheaf `M` restricts to `f.appLE U O' hO'U v`, where `v` is the
transition scalar between `s₁` and `s₂` on `U`. -/
lemma cocycle_pullbackSectionsLE_eq_appLE {Y Z : Scheme.{u}} (f : Y ⟶ Z)
    (M : InvertibleSheaf Z) {U₁ U₂ U : Z.Opens} {V₁ V₂ O' : Y.Opens}
    (hV₁ : V₁ ≤ f ⁻¹ᵁ U₁) (hV₂ : V₂ ≤ f ⁻¹ᵁ U₂) (hO' : O' ≤ V₁ ⊓ V₂) (hO'U : O' ≤ f ⁻¹ᵁ U)
    (hU₁ : U ≤ U₁) (hU₂ : U ≤ U₂) (s₁ : Γ(M.obj, U₁)) (s₂ : Γ(M.obj, U₂))
    (hs₁ : M.obj.nonvanishingLocus s₁ = U₁)
    (u : Γ(Y, V₁ ⊓ V₂))
    (hu : ((Scheme.Modules.pullback f).obj M.obj).presheaf.map (homOfLE inf_le_right).op
        (f.pullbackSectionsLE M.obj U₂ V₂ hV₂ s₂) =
      u • ((Scheme.Modules.pullback f).obj M.obj).presheaf.map (homOfLE inf_le_left).op
        (f.pullbackSectionsLE M.obj U₁ V₁ hV₁ s₁))
    (v : Γ(Z, U))
    (hv : v • M.obj.presheaf.map (homOfLE hU₁).op s₁ = M.obj.presheaf.map (homOfLE hU₂).op s₂) :
    Y.presheaf.map (homOfLE hO').op u = f.appLE U O' hO'U v := by
  let N := (Scheme.Modules.pullback f).obj M.obj
  have : SheafOfModules.isInvertible Y N := ((InvertibleSheaf.pullback f).obj M).property
  have hnv : N.nonvanishingLocus (f.pullbackSectionsLE M.obj U₁ V₁ hV₁ s₁) = V₁ := by
    rw [Scheme.Modules.nonvanishingLocus_pullbackSectionsLE, hs₁]
    exact inf_eq_left.mpr hV₁
  have hinj : Function.Injective fun r : Γ(Y, O') ↦
      r • N.presheaf.map (homOfLE (hO'.trans inf_le_left)).op
        (f.pullbackSectionsLE M.obj U₁ V₁ hV₁ s₁) := by
    have hbij := (Scheme.Modules.le_nonvanishingLocus_iff _ (𝟙 V₁)).mp hnv.ge
      O' (homOfLE (hO'.trans inf_le_left))
    simpa only [Category.comp_id] using hbij.1
  apply hinj
  beta_reduce
  have hL := congrArg (N.presheaf.map (homOfLE hO').op) hu
  rw [Scheme.Modules.map_smul, presheaf_map_comp_apply N _ _ (homOfLE (hO'.trans inf_le_right)),
    presheaf_map_comp_apply N _ _ (homOfLE (hO'.trans inf_le_left))] at hL
  have h1 := map_pullbackSectionsLE_eq f M.obj hV₁ hO'U (hO'.trans inf_le_left) hU₁ s₁
  have h2 := map_pullbackSectionsLE_eq f M.obj hV₂ hO'U (hO'.trans inf_le_right) hU₂ s₂
  have hR : f.appLE U O' hO'U v •
      f.pullbackSectionsLE M.obj U O' hO'U (M.obj.presheaf.map (homOfLE hU₁).op s₁) =
      f.pullbackSectionsLE M.obj U O' hO'U (M.obj.presheaf.map (homOfLE hU₂).op s₂) := by
    rw [← hv, LinearMap.map_smulₛₗ]
  exact hL.symm.trans (h2.trans (hR.symm.trans (congrArg _ h1.symm)))

/-- On a common affine refinement `U ≤ U₁ ⊓ U₂` where `e₂|_U = v • e₁|_U`, compares the restricted
degree-$1$ twisted sections `a₁ ⊗ e₁` and `a₂ ⊗ e₂` via `twistSectionsGradedHom A L U (e₁|_U)`. -/
lemma twist_sections_degOne_eq (A : GradedQuasicoherentAlgebra X)
    (L : InvertibleSheaf X) (U₁ U₂ U : X.AffineZariskiSite)
    (hU₁ : U.toOpens ≤ U₁.toOpens) (hU₂ : U.toOpens ≤ U₂.toOpens)
    (e₁ : Γ(L.obj, U₁.toOpens)) (e₂ : Γ(L.obj, U₂.toOpens))
    (a₁ : Γ(A.obj.X 1, U₁.toOpens)) (a₂ : Γ(A.obj.X 1, U₂.toOpens))
    (v : Γ(X, U.toOpens)ˣ)
    (hv : (v : Γ(X, U.toOpens)) • L.obj.presheaf.map (homOfLE hU₁).op e₁ =
      L.obj.presheaf.map (homOfLE hU₂).op e₂) :
    let e₁' := L.obj.presheaf.map (homOfLE hU₁).op e₁
    let θ := twistSectionsGradedHom A L U.toOpens e₁'
    θ (DirectSum.of _ 1 ((A.obj.X 1).presheaf.map (homOfLE hU₁).op a₁)) =
      DirectSum.of _ 1 (((A.twist L).obj.X 1).presheaf.map (homOfLE hU₁).op
        (twistSectionsComponentLinearMap A L U₁.toOpens e₁ 1 a₁)) ∧
    DirectSum.of (fun n ↦ Γ((A.twist L).obj.X n, U.toOpens)) 1
      (((A.twist L).obj.X 1).presheaf.map (homOfLE hU₂).op
        (twistSectionsComponentLinearMap A L U₂.toOpens e₂ 1 a₂)) =
      algebraMap Γ(X, U.toOpens) (⨁ n, Γ((A.twist L).obj.X n, U.toOpens))
        (v : Γ(X, U.toOpens)) *
      θ (DirectSum.of _ 1 ((A.obj.X 1).presheaf.map (homOfLE hU₂).op a₂)) := by
  intro e₁' θ
  have hnat (U₀ : X.AffineZariskiSite) (hU : U.toOpens ≤ U₀.toOpens) (e₀ : Γ(L.obj, U₀.toOpens))
      (a₀ : Γ(A.obj.X 1, U₀.toOpens)) :
      DirectSum.of (fun n ↦ Γ((A.twist L).obj.X n, U.toOpens)) 1
          (((A.twist L).obj.X 1).presheaf.map (homOfLE hU).op
            (twistSectionsComponentLinearMap A L U₀.toOpens e₀ 1 a₀)) =
        twistSectionsGradedHom A L U.toOpens (L.obj.presheaf.map (homOfLE hU).op e₀)
          (DirectSum.of _ 1 ((A.obj.X 1).presheaf.map (homOfLE hU).op a₀)) := by
    have h := DFunLike.congr_fun
      (restrictGradedSections_comp_twistSectionsGradedHom A L (homOfLE hU) e₀) (DirectSum.of _ 1 a₀)
    simp only [GradedRingHom.coe_comp, Function.comp_apply,
      CommMon.restrictGradedSectionsGradedHom_apply, CommMon.restrictGradedSections_of] at h
    rwa [twistSectionsGradedHom_apply, twistSectionsAlgHom_of,
      CommMon.restrictGradedSections_of] at h
  refine ⟨(hnat U₁ hU₁ e₁ a₁).symm, (hnat U₂ hU₂ e₂ a₂).trans ?_⟩
  have hsc := DFunLike.congr_fun (twistSectionsGradedHom_units_smul A L U.toOpens v e₁')
    (DirectSum.of _ 1 ((A.obj.X 1).presheaf.map (homOfLE hU₂).op a₂))
  simp only [GradedRingHom.coe_comp, Function.comp_apply,
    GradedAlgebra.unitScaleGradedHom_apply_of_mem _ v
      (A.obj.of_mem_gradedSectionsGrading 1 _), pow_one] at hsc
  rw [hv] at hsc
  refine hsc.trans ?_
  rw [twistSectionsGradedHom_apply, map_smul, Algebra.smul_def, ← twistSectionsGradedHom_apply]

private lemma π_app_twisting_smul_eq (B : CommMon (GradedObject ℕ X.Modules))
    [∀ n, (B.X n).IsQuasicoherent] (U₁ U₂ U : X.AffineZariskiSite)
    (hU₁ : U.toOpens ≤ U₁.toOpens) (hU₂ : U.toOpens ≤ U₂.toOpens)
    (a₁ : Γ(B.X 1, U₁.toOpens)) (a₂ : Γ(B.X 1, U₂.toOpens))
    (V₁₂ : B.relativeProj.Opens)
    (hV₁₂_1 : V₁₂ ≤ B.relativeProjToBase ⁻¹ᵁ U₁.toOpens)
    (hV₁₂_2 : V₁₂ ≤ B.relativeProjToBase ⁻¹ᵁ U₂.toOpens)
    (w₁ : Γ(B.relativeProj, V₁₂))
    (hw₁ : w₁ • (B.relativeProjTwistingSheaf 1).presheaf.map (homOfLE hV₁₂_1).op
        ((B.relativeProjToTwistingSheaf (j := 1) (n := 1) rfl).app U₁.toOpens a₁) =
      (B.relativeProjTwistingSheaf 1).presheaf.map (homOfLE hV₁₂_2).op
        ((B.relativeProjToTwistingSheaf (j := 1) (n := 1) rfl).app U₂.toOpens a₂)) :
    let QO : B.relativeProj.Opens := V₁₂ ⊓ B.relativeProjToBase ⁻¹ᵁ U.toOpens
    let ιU : Proj (B.gradedSectionsGrading U.toOpens) ⟶ B.relativeProj :=
      colimit.ι B.relativeProjGluingData.functor U
    (ιU.appLE V₁₂ (ιU ⁻¹ᵁ QO) (Set.preimage_mono inf_le_left) w₁) •
      Proj.toTwistingSheaf (B.gradedSectionsGrading U.toOpens) rfl (ιU ⁻¹ᵁ QO)
        ⟨DirectSum.of _ 1 ((B.X 1).presheaf.map (homOfLE hU₁).op a₁),
          B.of_mem_gradedSectionsGrading 1 _⟩ =
    Proj.toTwistingSheaf (B.gradedSectionsGrading U.toOpens) rfl (ιU ⁻¹ᵁ QO)
      ⟨DirectSum.of _ 1 ((B.X 1).presheaf.map (homOfLE hU₂).op a₂),
        B.of_mem_gradedSectionsGrading 1 _⟩ := by
  intro QO ιU
  have hw₁_res0 := congrArg
    ((B.relativeProjTwistingSheaf 1).presheaf.map (homOfLE (inf_le_left : QO ≤ V₁₂)).op) hw₁
  rw [Scheme.Modules.map_smul] at hw₁_res0
  have hL_res := presheaf_map_comp_apply (B.relativeProjTwistingSheaf 1)
    (homOfLE (inf_le_left : QO ≤ V₁₂)) (homOfLE hV₁₂_1)
    (homOfLE ((inf_le_right : QO ≤ B.relativeProjToBase ⁻¹ᵁ U.toOpens).trans
      (Set.preimage_mono hU₁)))
    ((B.relativeProjToTwistingSheaf (j := 1) (n := 1) rfl).app U₁.toOpens a₁)
  have hR_res := presheaf_map_comp_apply (B.relativeProjTwistingSheaf 1)
    (homOfLE (inf_le_left : QO ≤ V₁₂)) (homOfLE hV₁₂_2)
    (homOfLE ((inf_le_right : QO ≤ B.relativeProjToBase ⁻¹ᵁ U.toOpens).trans
      (Set.preimage_mono hU₂)))
    ((B.relativeProjToTwistingSheaf (j := 1) (n := 1) rfl).app U₂.toOpens a₂)
  have hw₁_res := (congrArg
    (B.relativeProj.presheaf.map (homOfLE (inf_le_left : QO ≤ V₁₂)).op w₁ • ·)
    hL_res.symm).trans (hw₁_res0.trans hR_res)
  have hπ_w0 :
      (show Γ(Proj.twistingSheaf (B.gradedSectionsGrading U.toOpens) 1, ιU ⁻¹ᵁ QO) from
        ((B.relativeProjTwistingSheafGlueData 1).π U).app QO _) =
      ((B.relativeProjTwistingSheafGlueData 1).π U).app QO _ :=
    congrArg (((B.relativeProjTwistingSheafGlueData 1).π U).app QO) hw₁_res
  have hπ₁ := π_app_res_relativeProjToTwistingSheaf B U U₁ hU₁ a₁ QO inf_le_right
  have hπ₂ := π_app_res_relativeProjToTwistingSheaf B U U₂ hU₂ a₂ QO inf_le_right
  have hπ_w := ((congrArg
    (ιU.app QO (B.relativeProj.presheaf.map (homOfLE (inf_le_left : QO ≤ V₁₂)).op w₁) • ·)
    hπ₁.symm).trans ((π_app_smul B U QO _ _).symm.trans hπ_w0)).trans hπ₂
  exact (congrArg (· • _) (hom_app_map_eq_appLE ιU (inf_le_left : QO ≤ V₁₂) w₁).symm).trans hπ_w

private lemma proj_smul_toTwistingSheaf_of_mul {U : X.Opens} (hU : IsAffineOpen U) {B : Type u}
    [CommRing B] [Algebra Γ(X, U) B] (ℬ : ℕ → Submodule Γ(X, U) B) [GradedAlgebra ℬ]
    (g : Proj ℬ ⟶ X) (hg : g = Proj.toSpecCoeff ℬ ≫ hU.fromSpec) {V : (Proj ℬ).Opens}
    (hV : V ≤ g ⁻¹ᵁ U) (r : Γ(X, U)) (x y : ℬ 1) (hxy : (y : B) = algebraMap Γ(X, U) B r * x) :
    g.appLE U V hV r • Proj.toTwistingSheaf ℬ (j := 1) (n := 1) rfl V x =
      Proj.toTwistingSheaf ℬ (j := 1) (n := 1) rfl V y := by
  refine Proj.twistingSheaf.ext fun pt ↦ ?_
  have hv := Proj.val_appLE_apply hU ℬ g hg hV r pt
  have hsm := Proj.twistingSheaf.smul_apply (𝒜 := ℬ) (g.appLE U V hV r)
    (Proj.toTwistingSheaf ℬ (j := 1) (n := 1) rfl V x) pt
  have hL := Proj.toTwistingSheaf_apply_apply (𝒜 := ℬ) (j := 1) (n := 1) rfl V x pt
  have hR := Proj.toTwistingSheaf_apply_apply (𝒜 := ℬ) (j := 1) (n := 1) rfl V y pt
  exact hsm.trans <| (congrArg₂ (· * ·) hv hL).trans <| (Localization.mk_mul ..).trans <|
    (congrArg₂ Localization.mk hxy.symm (one_mul 1)).trans hR.symm

private lemma proj_comap_smul_toTwistingSheaf {A' B' : Type u} {σA σB : Type u}
    [CommRing A'] [CommRing B'] [SetLike σA A'] [SetLike σB B']
    [AddSubgroupClass σA A'] [AddSubgroupClass σB B']
    (𝒜 : ℕ → σA) (ℬ : ℕ → σB) [GradedRing 𝒜] [GradedRing ℬ]
    (θ : GradedRingHom 𝒜 ℬ)
    (hθ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map θ)
    {V : (Proj 𝒜).Opens} {W : (Proj ℬ).Opens}
    (hVW : W.1 ⊆ ProjectiveSpectrum.comap θ hθ ⁻¹' V.1)
    (s : Γ(Proj 𝒜, V)) (x₁ x₂ : 𝒜 1)
    (h : s • Proj.toTwistingSheaf 𝒜 (j := 1) (n := 1) rfl V x₁ =
      Proj.toTwistingSheaf 𝒜 (j := 1) (n := 1) rfl V x₂) :
    (Proj.map θ hθ).appLE V W hVW s •
      Proj.toTwistingSheaf ℬ (j := 1) (n := 1) rfl W ⟨θ x₁, Graded.map_mem θ x₁.2⟩ =
      Proj.toTwistingSheaf ℬ (j := 1) (n := 1) rfl W ⟨θ x₂, Graded.map_mem θ x₂.2⟩ := by
  have hcomap := congrArg (Proj.twistingSheaf.comap θ hθ hVW) h
  rw [Proj.twistingSheaf.comap_smul, Proj.comap_toTwistingSheaf, Proj.comap_toTwistingSheaf]
    at hcomap
  exact hcomap

/-- Given an $X$-morphism `τ : B₂.relativeProj ⟶ B₁.relativeProj` represented over an affine open
`U` by `Proj.map θ hθ`, transports a degree-$1$ twisting-sheaf transition relation on `B₁` to `B₂`
with an extra base-scalar factor `r` coming from `hb₂`. -/
lemma section_smul_eq_of_chart_gradedHom
    (B₁ B₂ : CommMon (GradedObject ℕ X.Modules))
    [∀ n, (B₁.X n).IsQuasicoherent] [∀ n, (B₂.X n).IsQuasicoherent]
    (τ : B₂.relativeProj ⟶ B₁.relativeProj)
    (hτ : τ ≫ B₁.relativeProjToBase = B₂.relativeProjToBase)
    (U₁ U₂ U : X.AffineZariskiSite) (hU₁ : U.toOpens ≤ U₁.toOpens) (hU₂ : U.toOpens ≤ U₂.toOpens)
    (a₁ : Γ(B₁.X 1, U₁.toOpens)) (a₂ : Γ(B₁.X 1, U₂.toOpens))
    (b₁ : Γ(B₂.X 1, U₁.toOpens)) (b₂ : Γ(B₂.X 1, U₂.toOpens))
    (θ : GradedRingHom (B₁.gradedSectionsGrading U.toOpens) (B₂.gradedSectionsGrading U.toOpens))
    (hθ : HomogeneousIdeal.irrelevant (B₂.gradedSectionsGrading U.toOpens) ≤
      (HomogeneousIdeal.irrelevant (B₁.gradedSectionsGrading U.toOpens)).map θ)
    (hcomm : (Proj.map θ hθ :
        Proj (B₂.gradedSectionsGrading U.toOpens) ⟶ Proj (B₁.gradedSectionsGrading U.toOpens)) ≫
      colimit.ι B₁.relativeProjGluingData.functor U =
      colimit.ι B₂.relativeProjGluingData.functor U ≫ τ)
    (O' : B₂.relativeProj.Opens) (hO'pU : O' ≤ B₂.relativeProjToBase ⁻¹ᵁ U.toOpens)
    (V₁₂ : B₁.relativeProj.Opens)
    (hV₁₂_1 : V₁₂ ≤ B₁.relativeProjToBase ⁻¹ᵁ U₁.toOpens)
    (hV₁₂_2 : V₁₂ ≤ B₁.relativeProjToBase ⁻¹ᵁ U₂.toOpens)
    (hO'τV : O' ≤ τ ⁻¹ᵁ V₁₂)
    (w₁ : Γ(B₁.relativeProj, V₁₂))
    (hw₁ : w₁ • (B₁.relativeProjTwistingSheaf 1).presheaf.map (homOfLE hV₁₂_1).op
        ((B₁.relativeProjToTwistingSheaf (j := 1) (n := 1) rfl).app U₁.toOpens a₁) =
      (B₁.relativeProjTwistingSheaf 1).presheaf.map (homOfLE hV₁₂_2).op
        ((B₁.relativeProjToTwistingSheaf (j := 1) (n := 1) rfl).app U₂.toOpens a₂))
    (r : Γ(X, U.toOpens))
    (hb₁ : θ (DirectSum.of _ 1 ((B₁.X 1).presheaf.map (homOfLE hU₁).op a₁)) =
      DirectSum.of _ 1 ((B₂.X 1).presheaf.map (homOfLE hU₁).op b₁))
    (hb₂ : DirectSum.of (fun n ↦ Γ(B₂.X n, U.toOpens)) 1
        ((B₂.X 1).presheaf.map (homOfLE hU₂).op b₂) =
      algebraMap Γ(X, U.toOpens) (⨁ n, Γ(B₂.X n, U.toOpens)) r *
        θ (DirectSum.of _ 1 ((B₁.X 1).presheaf.map (homOfLE hU₂).op a₂))) :
    (τ.appLE V₁₂ O' hO'τV w₁ * B₂.relativeProjToBase.appLE U.toOpens O' hO'pU r) •
      (B₂.relativeProjTwistingSheaf 1).presheaf.map
        (homOfLE (hO'pU.trans (Set.preimage_mono hU₁))).op
        ((B₂.relativeProjToTwistingSheaf (j := 1) (n := 1) rfl).app U₁.toOpens b₁) =
      (B₂.relativeProjTwistingSheaf 1).presheaf.map
        (homOfLE (hO'pU.trans (Set.preimage_mono hU₂))).op
        ((B₂.relativeProjToTwistingSheaf (j := 1) (n := 1) rfl).app U₂.toOpens b₂) := by
  let QO : B₁.relativeProj.Opens := V₁₂ ⊓ B₁.relativeProjToBase ⁻¹ᵁ U.toOpens
  let ιU : Proj (B₁.gradedSectionsGrading U.toOpens) ⟶ B₁.relativeProj :=
    colimit.ι B₁.relativeProjGluingData.functor U
  let ι'U : Proj (B₂.gradedSectionsGrading U.toOpens) ⟶ B₂.relativeProj :=
    colimit.ι B₂.relativeProjGluingData.functor U
  have hO'_le_τQO : O' ≤ τ ⁻¹ᵁ QO := fun x hx ↦
    ⟨hO'τV hx, by
      change B₁.relativeProjToBase.base (τ.base x) ∈ U.toOpens
      have hpx : B₁.relativeProjToBase.base (τ.base x) = B₂.relativeProjToBase.base x :=
        congrArg (fun f : B₂.relativeProj ⟶ X ↦ f.base x) hτ
      rw [hpx]; exact hO'pU hx⟩
  have hmap_pre : (ι'U ⁻¹ᵁ O').1 ⊆ ProjectiveSpectrum.comap θ hθ ⁻¹' (ιU ⁻¹ᵁ QO).1 := fun y hy ↦ by
    have hpt : (ι'U ≫ τ).base y = (Proj.map θ hθ ≫ ιU).base y :=
      congrArg (fun f : Proj (B₂.gradedSectionsGrading U.toOpens) ⟶ B₁.relativeProj ↦ f.base y)
        hcomm.symm
    have hmem : (ι'U ≫ τ).base y ∈ QO := hO'_le_τQO hy
    rw [hpt] at hmem; exact hmem
  have hcomap0 := proj_comap_smul_toTwistingSheaf (B₁.gradedSectionsGrading U.toOpens)
    (B₂.gradedSectionsGrading U.toOpens) θ hθ hmap_pre _ _ _
    (π_app_twisting_smul_eq B₁ U₁ U₂ U hU₁ hU₂ a₁ a₂ V₁₂ hV₁₂_1 hV₁₂_2 w₁ hw₁)
  have hscal1 :
      (Proj.map θ hθ).appLE (ιU ⁻¹ᵁ QO) (ι'U ⁻¹ᵁ O') hmap_pre
        (ιU.appLE V₁₂ (ιU ⁻¹ᵁ QO) (Set.preimage_mono inf_le_left) w₁) =
      ι'U.app O' (τ.appLE V₁₂ O' hO'τV w₁) :=
    (appLE_comp_eq_of_comm hcomm (Set.preimage_mono inf_le_left) hmap_pre hO'τV le_rfl w₁).trans
      (ConcreteCategory.congr_hom (Scheme.Hom.app_eq_appLE (f := ι'U) (U := O')).symm _)
  have hcomap := (congrArg (· • _) hscal1.symm).trans hcomap0
  have hmul_rhs := proj_smul_toTwistingSheaf_of_mul U.2 (B₂.gradedSectionsGrading U.toOpens)
    (ι'U ≫ B₂.relativeProjToBase) (B₂.relativeProjCover_f_relativeProjToBase U)
    (V := ι'U ⁻¹ᵁ O') (Set.preimage_mono hO'pU) r
    ⟨θ (DirectSum.of _ 1 ((B₁.X 1).presheaf.map (homOfLE hU₂).op a₂)),
      Graded.map_mem θ (B₁.of_mem_gradedSectionsGrading 1 _)⟩
    ⟨DirectSum.of _ 1 ((B₂.X 1).presheaf.map (homOfLE hU₂).op b₂),
      B₂.of_mem_gradedSectionsGrading 1 _⟩ hb₂
  have hπB₁ := π_app_res_relativeProjToTwistingSheaf B₂ U U₁ hU₁ b₁ O' hO'pU
  have hπB₂ := π_app_res_relativeProjToTwistingSheaf B₂ U U₂ hU₂ b₂ O' hO'pU
  refine (bijective_π_app_of_le_preimage B₂ U O' hO'pU).1 ?_
  refine (π_app_smul B₂ U O' _ _).trans <| (congrArg _ hπB₁).trans (Eq.trans ?_ hπB₂.symm)
  have hmap_mul :
      ι'U.app O' (τ.appLE V₁₂ O' hO'τV w₁ * B₂.relativeProjToBase.appLE U.toOpens O' hO'pU r) =
        ι'U.app O' (B₂.relativeProjToBase.appLE U.toOpens O' hO'pU r) *
          ι'U.app O' (τ.appLE V₁₂ O' hO'τV w₁) :=
    (map_mul (ι'U.app O').hom _ _).trans (mul_comm _ _)
  have hb₁_sub :
      (⟨DirectSum.of _ 1 ((B₂.X 1).presheaf.map (homOfLE hU₁).op b₁),
        B₂.of_mem_gradedSectionsGrading 1 _⟩ : (B₂.gradedSectionsGrading U.toOpens) 1) =
      ⟨θ (DirectSum.of _ 1 ((B₁.X 1).presheaf.map (homOfLE hU₁).op a₁)),
        Graded.map_mem θ (B₁.of_mem_gradedSectionsGrading 1 _)⟩ :=
    Subtype.ext hb₁.symm
  let t₁ := Proj.toTwistingSheaf (B₂.gradedSectionsGrading U.toOpens) (j := 1) (n := 1) rfl
    (ι'U ⁻¹ᵁ O') ⟨DirectSum.of _ 1 ((B₂.X 1).presheaf.map (homOfLE hU₁).op b₁),
      B₂.of_mem_gradedSectionsGrading 1 _⟩
  let t₂ := Proj.toTwistingSheaf (B₂.gradedSectionsGrading U.toOpens) (j := 1) (n := 1) rfl
    (ι'U ⁻¹ᵁ O') ⟨θ (DirectSum.of _ 1 ((B₁.X 1).presheaf.map (homOfLE hU₂).op a₂)),
      Graded.map_mem θ (B₁.of_mem_gradedSectionsGrading 1 _)⟩
  exact (congrArg (· • t₁) hmap_mul).trans <|
    (mul_smul _ _ t₁).trans <|
    (congrArg (ι'U.app O' (B₂.relativeProjToBase.appLE U.toOpens O' hO'pU r) • ·)
      ((congrArg (fun z ↦ ι'U.app O' (τ.appLE V₁₂ O' hO'τV w₁) •
        Proj.toTwistingSheaf (B₂.gradedSectionsGrading U.toOpens) (j := 1) (n := 1) rfl
          (ι'U ⁻¹ᵁ O') z) hb₁_sub).trans hcomap)).trans <|
    (congrArg (· • t₂) (hom_app_appLE_eq_comp ι'U B₂.relativeProjToBase hO'pU r)).trans hmul_rhs

end TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra
