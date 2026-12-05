module

public import PaperLib.AlgebraicGeometry.Picard.Cech

import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

/-!
# Scheme-Morphic Pullback of Multiplicative Čech `1`-Cocycles and Glued Line Bundles

For a scheme morphism `f : Y ⟶ X` and an indexed open family `U : ι → X.Opens`, we construct
contravariant pullback homomorphisms on multiplicative Čech `1`-cocycles
(`UnitOneCocycle.preimageHom f U`) and Čech cohomology classes (`CoverUnitCechH1.preimageHom f U`).
When `U` is an open cover of `X` indexed by `ι : Type u`, we identify the pullback of a glued
invertible sheaf with the glued invertible sheaf of the pulled-back cocycle
(`gluedInvertibleSheafPreimageIso`), and prove that `LineBundleClass.pullback f` is compatible with
`coverUnitCechH1ToPic` and `CoverUnitCechH1.preimageHom f U` (`pullback_coverUnitCechH1ToPic`).

## Main declarations

* `TopologicalSpace.IsOpenCover.preimage`: pullback of an open cover along a scheme morphism.
* `AlgebraicGeometry.UnitOneCocycle.preimageHom`,
  `AlgebraicGeometry.range_unitCoboundaryHom_le_comap_preimageHom`: pullback of `1`-cocycles and
  preservation of coboundaries.
* `AlgebraicGeometry.CoverUnitCechH1.preimageHom`: induced pullback on Čech `H¹`.
* `AlgebraicGeometry.gluedInvertibleSheafPreimageIso`: canonical isomorphism between `f^* 𝓛_g` and
  `𝓛_{f^* g}`.
* `AlgebraicGeometry.pullback_coverUnitCechH1ToPic`: compatibility of `coverUnitCechH1ToPic` with
  `LineBundleClass.pullback`.
-/

public section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry

namespace TopologicalSpace.IsOpenCover
universe u v
/-- Pulling back an open cover `U : ι → X.Opens` along `f : Y ⟶ X` yields an open cover of `Y`. -/
theorem preimage {X Y : Scheme.{u}} {ι : Type v} {U : ι → X.Opens} (hU : IsOpenCover U)
    (f : Y ⟶ X) : IsOpenCover (fun i ↦ f ⁻¹ᵁ U i) := by
  rw [IsOpenCover, ← Scheme.Hom.preimage_iSup, hU.iSup_eq_top, Scheme.Hom.preimage_top]
end TopologicalSpace.IsOpenCover

namespace AlgebraicGeometry
universe u v

section PreimageCocycles
variable {X Y : Scheme.{u}} (f : Y ⟶ X) {ι : Type v} (U : ι → X.Opens)

private lemma preimage_inf_le (A B : X.Opens) : f ⁻¹ᵁ A ⊓ f ⁻¹ᵁ B ≤ f ⁻¹ᵁ (A ⊓ B) :=
  le_inf (f.preimage_mono inf_le_left) (f.preimage_mono inf_le_right)

private noncomputable def appLEUnits {V : X.Opens} {W : Y.Opens} (hW : W ≤ f ⁻¹ᵁ V) :
    Γ(X, V)ˣ →* Γ(Y, W)ˣ := Units.map (f.appLE V W hW).hom.toMonoidHom

private lemma appLEUnits_eq_app {V : X.Opens} (u : Γ(X, V)ˣ) :
    appLEUnits f (le_rfl : f ⁻¹ᵁ V ≤ f ⁻¹ᵁ V) u = Units.map (f.app V).hom.toMonoidHom u :=
  Units.ext (ConcreteCategory.congr_hom (f.appLE_eq_app (U := V)) u.val)

private lemma resUnits_appLEUnits {V₁ V₂ : X.Opens} (hV : V₁ ≤ V₂) {W₁ W₂ : Y.Opens}
    (hW : W₁ ≤ W₂) (h₁ : W₁ ≤ f ⁻¹ᵁ V₁) (h₂ : W₂ ≤ f ⁻¹ᵁ V₂) (u : Γ(X, V₂)ˣ) :
    Scheme.resUnits hW (appLEUnits f h₂ u) = appLEUnits f h₁ (Scheme.resUnits hV u) := by
  apply Units.ext; rw [Scheme.resUnits_coe]
  change Y.presheaf.map (homOfLE hW).op (f.appLE V₂ W₂ h₂ u) =
    f.appLE V₁ W₁ h₁ (Scheme.resUnits hV u : Γ(X, V₁))
  rw [Scheme.resUnits_coe, ← ConcreteCategory.comp_apply, f.appLE_map,
    ← ConcreteCategory.comp_apply, f.map_appLE]

/-- Contravariant pullback homomorphism of multiplicative Čech `1`-cocycles along `f : Y ⟶ X`,
sending `(g_{ij})` on `U` to `(f^* g_{ij})` on `fun i ↦ f ⁻¹ᵁ U i`. -/
noncomputable def UnitOneCocycle.preimageHom :
    UnitOneCocycle U →* UnitOneCocycle (fun i ↦ f ⁻¹ᵁ U i) where
  toFun g := ⟨fun i j ↦ appLEUnits f (preimage_inf_le f (U i) (U j)) (g.1 i j),
    (mem_unitOneCocycleSubgroup_iff _).mpr fun i j k ↦ by
      have h123 : (f ⁻¹ᵁ U i ⊓ f ⁻¹ᵁ U j) ⊓ f ⁻¹ᵁ U k ≤ f ⁻¹ᵁ ((U i ⊓ U j) ⊓ U k) :=
        (inf_le_inf_right _ (preimage_inf_le f (U i) (U j))).trans (preimage_inf_le f _ (U k))
      have r1 := resUnits_appLEUnits f (inf_le_inf_right (U k) inf_le_left)
        (inf_le_inf_right (f ⁻¹ᵁ U k) inf_le_left) h123 (preimage_inf_le f (U i) (U k)) (g.1 i k)
      have r2 := resUnits_appLEUnits f (inf_le_left : (U i ⊓ U j) ⊓ U k ≤ U i ⊓ U j)
        inf_le_left h123 (preimage_inf_le f (U i) (U j)) (g.1 i j)
      have r3 := resUnits_appLEUnits f (inf_le_inf_right (U k) inf_le_right)
        (inf_le_inf_right (f ⁻¹ᵁ U k) inf_le_right) h123 (preimage_inf_le f (U j) (U k)) (g.1 j k)
      exact r1.trans ((congrArg _ ((mem_unitOneCocycleSubgroup_iff U).mp g.2 i j k)).trans
        ((map_mul _ _ _).trans (congrArg₂ (· * ·) r2.symm r3.symm)))⟩
  map_one' := Subtype.ext <| funext₂ fun _ _ ↦ map_one _
  map_mul' _ _ := Subtype.ext <| funext₂ fun _ _ ↦ map_mul _ _ _

/-- Explicit formula for `UnitOneCocycle.preimageHom`. -/
theorem UnitOneCocycle.preimageHom_def (g : UnitOneCocycle U) :
    (UnitOneCocycle.preimageHom f U g).1 =
      fun i j ↦ Units.map (f.app (U i ⊓ U j)).hom.toMonoidHom (g.1 i j) :=
  funext₂ fun i j ↦ appLEUnits_eq_app f (g.1 i j)

@[simp, grind =] theorem UnitOneCocycle.preimageHom_apply (g : UnitOneCocycle U) (i j : ι) :
    (UnitOneCocycle.preimageHom f U g).1 i j =
      Units.map (f.app (U i ⊓ U j)).hom.toMonoidHom (g.1 i j) := appLEUnits_eq_app f (g.1 i j)

/-- Pullback of multiplicative `1`-cocycles along `f` preserves Čech coboundaries. -/
theorem range_unitCoboundaryHom_le_comap_preimageHom : (unitCoboundaryHom U).range ≤
    (unitCoboundaryHom (fun i ↦ f ⁻¹ᵁ U i)).range.comap (UnitOneCocycle.preimageHom f U) := by
  intro g hg; obtain ⟨u, rfl⟩ := MonoidHom.mem_range.mp hg
  refine Subgroup.mem_comap.mpr (MonoidHom.mem_range.mpr
    ⟨fun i ↦ appLEUnits f le_rfl (u i), Subtype.ext <| funext₂ fun i j ↦ ?_⟩)
  rw [unitCoboundaryHom_apply_coe, resUnits_appLEUnits f (inf_le_left : U i ⊓ U j ≤ U i)
      (inf_le_left : f ⁻¹ᵁ U i ⊓ f ⁻¹ᵁ U j ≤ f ⁻¹ᵁ U i) (preimage_inf_le f (U i) (U j)) le_rfl,
    resUnits_appLEUnits f (inf_le_right : U i ⊓ U j ≤ U j)
      (inf_le_right : f ⁻¹ᵁ U i ⊓ f ⁻¹ᵁ U j ≤ f ⁻¹ᵁ U j) (preimage_inf_le f (U i) (U j)) le_rfl,
    ← map_inv, ← map_mul, ← unitCoboundaryHom_apply_coe]; rfl

/-- Contravariant pullback homomorphism on `CoverUnitCechH1` along `f : Y ⟶ X`. -/
noncomputable def CoverUnitCechH1.preimageHom :
    CoverUnitCechH1 U →* CoverUnitCechH1 (fun i ↦ f ⁻¹ᵁ U i) :=
  QuotientGroup.map (unitCoboundaryHom U).range (unitCoboundaryHom (fun i ↦ f ⁻¹ᵁ U i)).range
    (UnitOneCocycle.preimageHom f U) (range_unitCoboundaryHom_le_comap_preimageHom f U)

/-- Explicit definition of `CoverUnitCechH1.preimageHom`. -/
theorem CoverUnitCechH1.preimageHom_def : CoverUnitCechH1.preimageHom f U =
    QuotientGroup.map (unitCoboundaryHom U).range (unitCoboundaryHom (fun i ↦ f ⁻¹ᵁ U i)).range
      (UnitOneCocycle.preimageHom f U) (range_unitCoboundaryHom_le_comap_preimageHom f U) := by rfl

@[simp, grind =] theorem CoverUnitCechH1.preimageHom_apply (g : UnitOneCocycle U) :
    CoverUnitCechH1.preimageHom f U (QuotientGroup.mk g) =
      QuotientGroup.mk (UnitOneCocycle.preimageHom f U g) := by rfl

end PreimageCocycles

section GluedPullback
variable {X Y : Scheme.{u}} (f : Y ⟶ X) {ι : Type u} (U : ι → X.Opens)

private lemma appLE_map_eq {V₁ V₂ : X.Opens} (hV : V₁ ≤ V₂) {W₁ W₂ : Y.Opens} (hW : W₁ ≤ W₂)
    (h₁ : W₁ ≤ f ⁻¹ᵁ V₁) (h₂ : W₂ ≤ f ⁻¹ᵁ V₂) (s : Γ(X, V₂)) :
    Y.presheaf.map (homOfLE hW).op (f.appLE V₂ W₂ h₂ s) =
      f.appLE V₁ W₁ h₁ (X.presheaf.map (homOfLE hV).op s) := by
  rw [← ConcreteCategory.comp_apply, f.appLE_map, ← ConcreteCategory.comp_apply, f.map_appLE]

private lemma opens_map_map_eq {Z : Scheme.{u}} {A₁ A₂ A₃ : Z.Opens} (h₁ : A₁ ≤ A₂) (h₂ : A₂ ≤ A₃)
    (s : Γ(Z, A₃)) : Z.presheaf.map (homOfLE h₁).op (Z.presheaf.map (homOfLE h₂).op s) =
      Z.presheaf.map (homOfLE (h₁.trans h₂)).op s := by
  rw [← ConcreteCategory.comp_apply, ← Z.presheaf.map_comp, ← op_comp, homOfLE_comp]

private lemma existsUnique_mkGluedSection {V : ι → Y.Opens} (hV : IsOpenCover V)
    (g' : UnitOneCocycle V) (W₀ : Y.Opens) (s : ∀ i : ι, Γ(Y, W₀ ⊓ V i))
    (hs : IsCocycleSectionTuple V g' s) :
    ∃! t : Γ(gluedModuleOfCocycle V g', W₀), ∀ i : ι, gluedSectionVal V t i = s i := by
  let N := gluedModuleOfCocycle V g'
  let Nsh : TopCat.Sheaf Ab Y.toTopCat := ⟨N.presheaf, N.isSheaf⟩
  have hcov : ∀ y ∈ W₀, y ∈ ⨆ i : ι, W₀ ⊓ V i := fun y hy ↦
    let ⟨i, hyi⟩ := hV.exists_mem y; Opens.mem_iSup.mpr ⟨i, hy, hyi⟩
  let loc (i : ι) : Γ(N, W₀ ⊓ V i) :=
    s i • N.presheaf.map (homOfLE inf_le_right).op (gluedBasisSection V g' i)
  have hcompat : TopCat.Presheaf.IsCompatible N.presheaf (fun i : ι ↦ W₀ ⊓ V i) loc := by
    intro i j; refine gluedSection_ext V fun l ↦ ?_; dsimp only [loc]
    let T : Y.Opens := (W₀ ⊓ V i) ⊓ (W₀ ⊓ V j)
    have hs_ij := congrArg (Y.presheaf.map (homOfLE (inf_le_left.trans
      (le_inf inf_le_left (inf_le_right.trans inf_le_right)) : T ⊓ V l ≤ (W₀ ⊓ V i) ⊓ V j)).op)
      ((isCocycleSectionTuple_iff V g').mp hs i j)
    rw [map_mul, opens_map_map_eq, opens_map_map_eq, opens_map_map_eq] at hs_ij
    have hcoc_lij := congrArg Units.val <| congrArg (Scheme.resUnits (le_inf (le_inf inf_le_right
      (inf_le_left.trans (inf_le_left.trans inf_le_right)))
      (inf_le_left.trans (inf_le_right.trans inf_le_right)) : T ⊓ V l ≤ (V l ⊓ V i) ⊓ V j))
      ((mem_unitOneCocycleSubgroup_iff V).mp g'.2 l i j)
    simp only [map_mul, Units.val_mul, Scheme.resUnits_resUnits, Scheme.resUnits_coe] at hcoc_lij
    change gluedSectionVal V (N.presheaf.map (homOfLE inf_le_left).op _) l =
      gluedSectionVal V (N.presheaf.map (homOfLE inf_le_right).op _) l
    rw [N.map_smul, N.map_smul, gluedSectionVal_smul, gluedSectionVal_smul, gluedSectionVal_map,
      gluedSectionVal_map, gluedSectionVal_map, gluedSectionVal_map,
      gluedSectionVal_gluedBasisSection, gluedSectionVal_gluedBasisSection, Scheme.resUnits_coe,
      Scheme.resUnits_coe, opens_map_map_eq, opens_map_map_eq, opens_map_map_eq, opens_map_map_eq,
      opens_map_map_eq, opens_map_map_eq, hs_ij, hcoc_lij]; ring
  obtain ⟨t, ht, _⟩ := Nsh.existsUnique_gluing' (fun i : ι ↦ W₀ ⊓ V i) W₀
    (fun _ ↦ homOfLE inf_le_left) hcov loc hcompat
  have ht_val : ∀ i : ι, gluedSectionVal V t i = s i := fun i ↦ by
    have hval := congrArg (fun q : Γ(N, W₀ ⊓ V i) ↦
      Y.presheaf.map (homOfLE (le_inf le_rfl inf_le_right : W₀ ⊓ V i ≤ (W₀ ⊓ V i) ⊓ V i)).op
        (gluedSectionVal V q i)) (ht i)
    rw [gluedSectionVal_map, opens_map_map_eq, show homOfLE (le_rfl : W₀ ⊓ V i ≤ W₀ ⊓ V i) = 𝟙 _
      from rfl, op_id, Y.presheaf.map_id, CommRingCat.id_apply] at hval
    dsimp only [loc] at hval
    rw [hval, gluedSectionVal_smul, gluedSectionVal_map, gluedSectionVal_gluedBasisSection,
      UnitOneCocycle.apply_self, map_one, Units.val_one, map_one, mul_one, opens_map_map_eq,
      show homOfLE (le_rfl : W₀ ⊓ V i ≤ W₀ ⊓ V i) = 𝟙 _ from rfl, op_id, Y.presheaf.map_id,
      CommRingCat.id_apply]
  exact ⟨t, ht_val, fun t' ht' ↦ gluedSection_ext V fun i ↦ (ht' i).trans (ht_val i).symm⟩

private lemma exists_gluedModuleToPushforward (hV : IsOpenCover (fun i ↦ f ⁻¹ᵁ U i))
    (g : UnitOneCocycle U) : ∃ α : gluedModuleOfCocycle U g ⟶ (Scheme.Modules.pushforward f).obj
      (gluedModuleOfCocycle (fun i ↦ f ⁻¹ᵁ U i) (UnitOneCocycle.preimageHom f U g)),
    ∀ (W : X.Opens) (s : Γ(gluedModuleOfCocycle U g, W)) (i : ι),
      gluedSectionVal (fun i ↦ f ⁻¹ᵁ U i) (α.app W s) i =
        f.appLE (W ⊓ U i) (f ⁻¹ᵁ W ⊓ f ⁻¹ᵁ U i) (preimage_inf_le f W (U i))
          (gluedSectionVal U s i) := by
  let V : ι → Y.Opens := fun i ↦ f ⁻¹ᵁ U i
  let g' : UnitOneCocycle V := UnitOneCocycle.preimageHom f U g
  let M := gluedModuleOfCocycle U g; let N := gluedModuleOfCocycle V g'
  have hWV (W : X.Opens) (i : ι) : f ⁻¹ᵁ W ⊓ V i ≤ f ⁻¹ᵁ (W ⊓ U i) := preimage_inf_le f W (U i)
  have hWVi (W : X.Opens) (i j : ι) : (f ⁻¹ᵁ W ⊓ V i) ⊓ V j ≤ f ⁻¹ᵁ ((W ⊓ U i) ⊓ U j) :=
    (inf_le_inf_right (V j) (hWV W i)).trans (preimage_inf_le f (W ⊓ U i) (U j))
  have hmem (W : X.Opens) (s : Γ(M, W)) : IsCocycleSectionTuple V g'
      (fun i ↦ f.appLE (W ⊓ U i) (f ⁻¹ᵁ W ⊓ V i) (hWV W i) (gluedSectionVal U s i)) :=
    (isCocycleSectionTuple_iff V g').mpr fun i j ↦ by
      have hov := congrArg (f.appLE ((W ⊓ U i) ⊓ U j) ((f ⁻¹ᵁ W ⊓ V i) ⊓ V j) (hWVi W i j))
        (gluedSectionVal_overlap U s i j)
      have e1 := appLE_map_eq f (inf_le_left : (W ⊓ U i) ⊓ U j ≤ W ⊓ U i)
        (inf_le_left : (f ⁻¹ᵁ W ⊓ V i) ⊓ V j ≤ f ⁻¹ᵁ W ⊓ V i) (hWVi W i j) (hWV W i)
        (gluedSectionVal U s i)
      have hg' : ((g'.1 i j : Γ(Y, V i ⊓ V j)ˣ) : Γ(Y, V i ⊓ V j)) =
          f.appLE (U i ⊓ U j) (V i ⊓ V j) (preimage_inf_le f (U i) (U j)) (g.1 i j) := rfl
      have e2 := appLE_map_eq f (inf_le_inf inf_le_right le_rfl : (W ⊓ U i) ⊓ U j ≤ U i ⊓ U j)
        (inf_le_inf inf_le_right le_rfl : (f ⁻¹ᵁ W ⊓ V i) ⊓ V j ≤ V i ⊓ V j)
        (hWVi W i j) (preimage_inf_le f (U i) (U j)) (g.1 i j : Γ(X, U i ⊓ U j))
      have e3 := appLE_map_eq f (inf_le_inf_right (U j) inf_le_left : (W ⊓ U i) ⊓ U j ≤ W ⊓ U j)
        (inf_le_inf_right (V j) inf_le_left : (f ⁻¹ᵁ W ⊓ V i) ⊓ V j ≤ f ⁻¹ᵁ W ⊓ V j)
        (hWVi W i j) (hWV W j) (gluedSectionVal U s j)
      rw [hg']
      exact e1.trans (hov.trans ((map_mul _ _ _).trans (congrArg₂ (· * ·) e2.symm e3.symm)))
  let F (W : X.Opens) (s : Γ(M, W)) : Γ(N, f ⁻¹ᵁ W) :=
    (existsUnique_mkGluedSection hV g' (f ⁻¹ᵁ W) _ (hmem W s)).choose
  have hF_val (W : X.Opens) (s : Γ(M, W)) (i : ι) : gluedSectionVal V (F W s) i =
      f.appLE (W ⊓ U i) (f ⁻¹ᵁ W ⊓ V i) (hWV W i) (gluedSectionVal U s i) :=
    (existsUnique_mkGluedSection hV g' (f ⁻¹ᵁ W) _ (hmem W s)).choose_spec.1 i
  refine ⟨⟨PresheafOfModules.homMk
    { app W := AddCommGrpCat.ofHom
        { toFun s := F W.unop s
          map_zero' := by
            let z : Γ(M, W.unop) := 0; let zN : Γ(N, f ⁻¹ᵁ W.unop) := 0; change F W.unop z = zN
            refine gluedSection_ext V fun i ↦ ?_
            rw [hF_val, gluedSectionVal_zero, map_zero, gluedSectionVal_zero]
          map_add' s t := by
            let s' : Γ(M, W.unop) := s; let t' : Γ(M, W.unop) := t
            change F W.unop (s' + t') = F W.unop s' + F W.unop t'
            refine gluedSection_ext V fun i ↦ ?_
            rw [hF_val, gluedSectionVal_add, map_add, gluedSectionVal_add, hF_val, hF_val] }
      naturality {W₁ W₂} φ := by
        ext s; let s' : Γ(M, W₁.unop) := s
        change F W₂.unop (M.presheaf.map φ.unop.op s') =
          N.presheaf.map (homOfLE (f.preimage_mono φ.unop.le)).op (F W₁.unop s')
        refine gluedSection_ext V fun i ↦ ?_
        rw [hF_val, gluedSectionVal_map, gluedSectionVal_map, hF_val]
        exact (appLE_map_eq f (inf_le_inf_right (U i) φ.unop.le)
          (inf_le_inf_right (V i) (f.preimage_mono φ.unop.le))
          (hWV W₂.unop i) (hWV W₁.unop i) (gluedSectionVal U s' i)).symm }
    fun W r s ↦ by
      let r' : Γ(X, W.unop) := r; let s' : Γ(M, W.unop) := s
      change F W.unop (r' • s') = f.app W.unop r' • F W.unop s'
      refine gluedSection_ext V fun i ↦ ?_
      rw [hF_val, gluedSectionVal_smul, gluedSectionVal_smul, hF_val, map_mul, f.app_eq_appLE]
      exact congrArg (· * _) (appLE_map_eq f (inf_le_left : W.unop ⊓ U i ≤ W.unop)
        (inf_le_left : f ⁻¹ᵁ W.unop ⊓ V i ≤ f ⁻¹ᵁ W.unop) (hWV W.unop i) le_rfl r').symm⟩, hF_val⟩

/-- Canonical isomorphism identifying `f^* 𝓛_g` with `𝓛_{f^* g}` glued on `fun i ↦ f ⁻¹ᵁ U i`. -/
noncomputable def gluedInvertibleSheafPreimageIso (hU : IsOpenCover U)
    (hV : IsOpenCover (fun i ↦ f ⁻¹ᵁ U i) := hU.preimage f) (g : UnitOneCocycle U) :
    ((InvertibleSheaf.pullback f).obj (gluedInvertibleSheaf U hU g)).obj ≅
      (gluedInvertibleSheaf (fun i ↦ f ⁻¹ᵁ U i) hV (UnitOneCocycle.preimageHom f U g)).obj := by
  let V : ι → Y.Opens := fun i ↦ f ⁻¹ᵁ U i
  let g' : UnitOneCocycle V := UnitOneCocycle.preimageHom f U g
  let M := gluedModuleOfCocycle U g; let N := gluedModuleOfCocycle V g'
  let α : M ⟶ (Scheme.Modules.pushforward f).obj N :=
    (exists_gluedModuleToPushforward f U hV g).choose
  have hα := (exists_gluedModuleToPushforward f U hV g).choose_spec
  let ψ : (Scheme.Modules.pullback f).obj M ⟶ N :=
    ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M N).symm α
  have hL : SheafOfModules.isInvertible Y ((Scheme.Modules.pullback f).obj M) :=
    have := isInvertible_gluedModuleOfCocycle U hU g; inferInstance
  have hIso : IsIso ψ := @Scheme.Modules.isIso_of_forall_exists_bijective_smul Y _ _ hL ψ fun y ↦ by
    obtain ⟨k, hyk⟩ := hV.exists_mem y
    let s_k := f.pullbackSections M (U k) (gluedBasisSection U g k)
    refine ⟨V k, hyk, s_k, fun W j ↦ ?_⟩
    have hk : ψ.app (V k) s_k = gluedBasisSection V g' k := by
      have h1 := ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M N).apply_symm_apply α
      rw [Adjunction.homEquiv_unit] at h1
      have h2 := congr(Scheme.Modules.Hom.app $h1 (U k) (gluedBasisSection U g k))
      rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app] at h2
      have hadj : ψ.app (V k) s_k = α.app (U k) (gluedBasisSection U g k) :=
        ((congrArg (ψ.app (V k)) (f.pullbackSections_apply M (U k) _)).trans
          (ConcreteCategory.comp_apply _ _ _).symm).trans h2
      rw [hadj]; refine gluedSection_ext V fun i ↦ ?_
      rw [hα (U k) (gluedBasisSection U g k) i, gluedSectionVal_gluedBasisSection,
        gluedSectionVal_gluedBasisSection, Scheme.resUnits_coe, Scheme.resUnits_coe]
      exact (appLE_map_eq f (le_of_eq (inf_comm (U k) (U i))) (le_of_eq (inf_comm (V k) (V i)))
        (preimage_inf_le f (U k) (U i)) (preimage_inf_le f (U i) (U k)) (g.1 i k)).symm
    rw [hk]; exact bijective_smul_gluedBasisSection V g' k W j
  exact eqToIso (InvertibleSheaf.pullback_obj_obj f (gluedInvertibleSheaf U hU g)) ≪≫
    @asIso _ _ _ _ ψ hIso

/-- Compatibility of Čech cocycle gluing with scheme pullback along `f : Y ⟶ X`. -/
@[simp, grind =] theorem pullback_coverUnitCechH1ToPic (hU : IsOpenCover U)
    (hV : IsOpenCover (fun i ↦ f ⁻¹ᵁ U i)) (c : CoverUnitCechH1 U) :
    LineBundleClass.pullback f (coverUnitCechH1ToPic U hU c) =
      coverUnitCechH1ToPic (fun i ↦ f ⁻¹ᵁ U i) hV (CoverUnitCechH1.preimageHom f U c) :=
  QuotientGroup.induction_on c fun g ↦ by
    rw [CoverUnitCechH1.preimageHom_apply, coverUnitCechH1ToPic_mk, coverUnitCechH1ToPic_mk,
      LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
    exact ⟨gluedInvertibleSheafPreimageIso f U hU hV g⟩

end GluedPullback
end AlgebraicGeometry

end
