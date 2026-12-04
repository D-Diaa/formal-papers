module

public import PaperLib.AlgebraicGeometry.Picard.Ample
public import PaperLib.RingTheory.Kaehler.DeRham
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Restriction
public import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.Basic

/-!
# Affine Exterior Differentials, Local Trivializations, and Exactness Transfer

This module collects geometric sheaf-theoretic ingredients used by the Deligne–Illusie Frobenius
descent bridge: affine exterior-differential section identifications and restriction naturality,
local trivializations of tensor products with invertible sheaves, cohomology vanishing transfer
along degreewise additive equivalences, and vanishing and quasi-coherence of relative exterior
differential sheaves.

## Main declarations

* `extDiff`: sheaf of relative exterior `b`-forms `Ω^b_{X/R} := ⋀^b Ω^1_{X/R}` on a scheme `X`
  over `Spec R`.
* `resAlgHom`: the `R`-algebra restriction homomorphism `Γ(X, U) →ₐ[R] Γ(X, V)` for `V ≤ U`.
* `exteriorDifferentialsSectionsEquiv`, `exteriorDifferentialsSectionsEquiv_naturality`:
  `Γ(X, U)`-linear identification `⋀[Γ(X, U)]^b Ω[Γ(X, U)⁄R] ≃ₗ[Γ(X, U)] Γ(Ω^b_{X/R}, U)` on
  affine opens and its naturality with respect to affine open inclusions `V ≤ U`.
* `bijective_sectionsFunctor_μ_of_nonvanishingLocus_eq`, `tensorSectionsEquivOfNonvanishing`,
  `tensorSectionsEquivOfNonvanishing_apply`, `npowSection_smul`: local trivialization of sections
  of `M ⊗ N` via a nowhere-vanishing section of an invertible sheaf `N` and scaling of
  tensor-power sections.
* `subsingleton_homology_iff_of_addEquiv`: degreewise additive equivalences commuting with
  differentials preserve cohomology vanishing in every degree.
* `isZero_of_forall_rank_eq_zero`, `isZero_extDiff_of_lt`, `isQuasicoherent_extDiff`,
  `isZero_tensor_of_isZero_left`, `subsingleton_cohomology_of_isZero`: vanishing above the
  relative dimension and quasi-coherence of `Ω^b_{X/R}` for smooth morphisms.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open AlgebraicGeometry TauCeti.AlgebraicGeometry KaehlerDifferential

universe u

namespace AlgebraicGeometry.Cohomology.AffineDifferentials

/-! ### 1. Affine Sections of Exterior Differential Forms and Restriction Naturality -/

section AffineExteriorDifferentials

/-- The sheaf of relative exterior `b`-forms `Ω^b_{X/R} := ⋀^b Ω^1_{X/R}` on a scheme `X` over
`Spec R`. -/
noncomputable abbrev extDiff (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] (b : ℕ) : X.Modules :=
  (SheafOfModules.exteriorPower X.sheaf b).obj (X.relativeDifferentials R)

/-- The `R`-algebra restriction homomorphism `Γ(X, U) →ₐ[R] Γ(X, V)` for an inclusion `V ≤ U`
of opens on a scheme `X` over `Spec R`. -/
@[expose] noncomputable def resAlgHom (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] (U V : X.Opens) (hVU : V ≤ U) :
    let _ : Algebra R Γ(X, U) :=
      ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
    let _ : Algebra R Γ(X, V) :=
      ((X.baseRingToStructurePresheaf R).app (op V)).hom.toAlgebra
    Γ(X, U) →ₐ[R] Γ(X, V) :=
  let _ : Algebra R Γ(X, U) :=
    ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
  let _ : Algebra R Γ(X, V) :=
    ((X.baseRingToStructurePresheaf R).app (op V)).hom.toAlgebra
  { toRingHom := (X.presheaf.map (homOfLE hVU).op).hom
    commutes' := fun r ↦ by
      have hn := congrArg (fun f ↦ f.hom r)
        ((X.baseRingToStructurePresheaf R).naturality (homOfLE hVU).op)
      simpa only [RingHom.toFun_eq_coe, RingHom.algebraMap_toAlgebra, Functor.const_obj_obj,
        Functor.const_obj_map, Category.id_comp, CommRingCat.hom_comp, RingHom.comp_apply] using
        hn.symm }

/-- The sheafified wedge section `m₀ ∧ ⋯ ∧ m_{b-1} ∈ Γ(⋀^b M, W)` of a tuple of sections
`m : Fin b → Γ(M, W)`. -/
private noncomputable def sheafWedge {Y : Scheme.{u}} (M : Y.Modules) (b : ℕ) (W : Y.Opens)
    (m : Fin b → Γ(M, W)) :
    Γ(((SheafOfModules.exteriorPower Y.sheaf b).obj M : Y.Modules), W) :=
  (SheafOfModules.exteriorPowerIso b M).inv.val.app (.op W)
    (((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app
      ((PresheafOfModulesOfCommRing.exteriorPower (R := Y.presheaf) b).obj M.val)).app (.op W)
        (ModuleCat.exteriorPower.mk
          (M := PresheafOfModulesOfCommRing.obj (R := Y.presheaf) M.val (.op W)) m))

private lemma sheafWedge_map {Y : Scheme.{u}} (M : Y.Modules) (b : ℕ) {U V : Y.Opens}
    (j : V ⟶ U) (m : Fin b → Γ(M, U)) :
    (Scheme.Modules.presheaf ((SheafOfModules.exteriorPower Y.sheaf b).obj M)).map j.op
        (sheafWedge M b U m) =
      sheafWedge M b V (fun i ↦ M.presheaf.map j.op (m i)) := by
  let ε :=
    (PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app
        ((PresheafOfModulesOfCommRing.exteriorPower (R := Y.presheaf) b).obj M.val) ≫
      (SheafOfModules.forget _).map (SheafOfModules.exteriorPowerIso b M).inv
  have hnat := PresheafOfModules.naturality_apply ε j.op
    (ModuleCat.exteriorPower.mk
      (M := PresheafOfModulesOfCommRing.obj (R := Y.presheaf) M.val (.op U)) m)
  refine hnat.symm.trans ?_
  exact congrArg (fun y ↦ ε.app (.op V) y)
    (PresheafOfModulesOfCommRing.exteriorPower_obj_map_mk b M.val j.op m)

/-- Over an affine open `U`, the `Γ(X, U)`-linear isomorphism identifying the `b`-th exterior
power of the Kähler differentials `⋀^b Ω[Γ(X, U)⁄R]` with `Γ(Ω^b_{X/R}, U)`. -/
noncomputable def exteriorDifferentialsSectionsEquiv (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] (b : ℕ) (U : X.affineOpens) :
    let _ : Algebra R Γ(X, U.1) :=
      ((X.baseRingToStructurePresheaf R).app (op U.1)).hom.toAlgebra
    ↥(⋀[Γ(X, U.1)]^b Ω[Γ(X, U.1)⁄R]) ≃ₗ[Γ(X, U.1)] Γ(extDiff R X b, U.1) :=
  let _ : Algebra R Γ(X, U.1) :=
    ((X.baseRingToStructurePresheaf R).app (op U.1)).hom.toAlgebra
  let _ : U.property.fromSpec.IsOver (Spec (.of R)) := isOver_fromSpec R X U
  let _ : IsOpenImmersion U.property.fromSpec :=
    IsAffineOpen.isOpenImmersion_fromSpec U.property
  let M : ModuleCat.{u} Γ(X, U.1) := ModuleCat.of Γ(X, U.1) Ω[Γ(X, U.1)⁄R]
  let e1 : M.exteriorPower b ≅ moduleSpecΓFunctor.obj (tilde (M.exteriorPower b)) :=
    tilde.isoTop (M.exteriorPower b)
  let e2 : tilde (M.exteriorPower b) ≅
      (SheafOfModules.exteriorPower (Spec Γ(X, U.1)).sheaf b).obj (tilde M) :=
    tildeExteriorPowerIso b M
  let e3 : (SheafOfModules.exteriorPower (Spec Γ(X, U.1)).sheaf b).obj (tilde M) ≅
      (SheafOfModules.exteriorPower (Spec Γ(X, U.1)).sheaf b).obj
        ((X.relativeDifferentials R).restrict U.property.fromSpec) :=
    (SheafOfModules.exteriorPower (Spec Γ(X, U.1)).sheaf b).mapIso
      ((relativeDifferentialsSpecIso R Γ(X, U.1)).symm ≪≫
        (relativeDifferentialsRestrictIso R U.property.fromSpec).symm)
  let e4 : (SheafOfModules.exteriorPower (Spec Γ(X, U.1)).sheaf b).obj
        ((X.relativeDifferentials R).restrict U.property.fromSpec) ≅
      (extDiff R X b).restrict U.property.fromSpec :=
    (restrictExteriorPowerIso U.property.fromSpec b).app (X.relativeDifferentials R)
  (e1 ≪≫ moduleSpecΓFunctor.mapIso (e2 ≪≫ e3 ≪≫ e4)).toLinearEquiv.trans
    ((extDiff R X b).fromSpecSectionsEquiv U.property).symm

private lemma restrictExteriorPowerIso_hom_app_sheafWedge {Y X : Scheme.{u}} (f : Y ⟶ X)
    [IsOpenImmersion f] (M : X.Modules) (b : ℕ) (W : Y.Opens)
    (m : Fin b → Γ(M.restrict f, W)) :
    ((restrictExteriorPowerIso f b).hom.app M).val.app (.op W)
        (sheafWedge (M.restrict f) b W m) =
      sheafWedge M b (f ''ᵁ W) m := by
  rw [restrictExteriorPowerIso_hom_app]
  exact SheafOfModules.pushforwardExteriorPowerComparison_app_val_app_mk
    (S := Y.sheaf) (R := X.sheaf) (Scheme.Modules.restrictRingCatSheafHom f) b M (.op W) m

private lemma exteriorDifferentialsSectionsEquiv_ιMulti_D (R : Type u) [CommRing R]
    (X : Scheme.{u}) [X.Over (Spec (.of R))] (b : ℕ) (U : X.affineOpens)
    (a : Fin b → Γ(X, U.1)) :
    let _ : Algebra R Γ(X, U.1) :=
      ((X.baseRingToStructurePresheaf R).app (op U.1)).hom.toAlgebra
    exteriorDifferentialsSectionsEquiv R X b U
        (exteriorPower.ιMulti Γ(X, U.1) b (fun i ↦ KaehlerDifferential.D R Γ(X, U.1) (a i))) =
      sheafWedge (X.relativeDifferentials R) b U.1
        (fun i ↦ (X.universalDerivation R).d (X := op U.1) (a i)) := by
  let _ : Algebra R Γ(X, U.1) :=
    ((X.baseRingToStructurePresheaf R).app (op U.1)).hom.toAlgebra
  let _ : U.property.fromSpec.IsOver (Spec (.of R)) := isOver_fromSpec R X U
  have _ : IsOpenImmersion U.property.fromSpec :=
    IsAffineOpen.isOpenImmersion_fromSpec U.property
  let M : ModuleCat.{u} Γ(X, U.1) := ModuleCat.of Γ(X, U.1) Ω[Γ(X, U.1)⁄R]
  let φ : tilde M ⟶ (X.relativeDifferentials R).restrict U.property.fromSpec :=
    (relativeDifferentialsSpecIso R Γ(X, U.1)).inv ≫
      (relativeDifferentialsRestrictIso R U.property.fromSpec).inv
  have hImg : U.property.fromSpec ''ᵁ ⊤ = U.1 := by
    rw [Scheme.Hom.image_top_eq_opensRange, U.property.opensRange_fromSpec]
  have ha (i : Fin b) :
      (U.property.fromSpec.appIso ⊤).inv (algebraMap Γ(X, U.1) Γ(Spec Γ(X, U.1), ⊤) (a i)) =
        X.presheaf.map (homOfLE hImg.le).op (a i) := by
    have h0 := ConcreteCategory.congr_hom (U.property.presheaf_map_fromSpec_appIso_hom ⊤) (a i)
    simp only [ConcreteCategory.comp_apply] at h0
    exact (congrArg (U.property.fromSpec.appIso ⊤).inv h0.symm).trans
      (Iso.hom_inv_id_apply _ _)
  have hφ (i : Fin b) :
      φ.val.app (.op ⊤) (tilde.toOpen M ⊤ (KaehlerDifferential.D R Γ(X, U.1) (a i))) =
        (X.relativeDifferentials R).presheaf.map (homOfLE hImg.le).op
          ((X.universalDerivation R).d (X := op U.1) (a i)) := by
    change (relativeDifferentialsRestrictIso R U.property.fromSpec).inv.app ⊤
        ((relativeDifferentialsSpecIso R Γ(X, U.1)).inv.val.app (.op ⊤)
          (tilde.toOpen M ⊤ (KaehlerDifferential.D R Γ(X, U.1) (a i)))) = _
    rw [relativeDifferentialsSpecIso_inv_app_toOpen, relativeDifferentialsRestrictIso_inv_app_d, ha]
    exact (X.universalDerivation R).d_map (homOfLE hImg.le).op (a i)
  dsimp only [exteriorDifferentialsSectionsEquiv]
  refine (LinearEquiv.trans_apply ..).trans ((LinearEquiv.symm_apply_eq _).mpr ?_)
  refine Eq.trans ?_ (Scheme.Modules.fromSpecSectionsEquiv_apply _ _ _).symm
  let f2 := (tildeExteriorPowerIso b M).hom.val.app (.op ⊤)
  let f3 := ((SheafOfModules.exteriorPower (Spec Γ(X, U.1)).sheaf b).map φ).val.app (.op ⊤)
  let f4 := ((restrictExteriorPowerIso U.property.fromSpec b).hom.app
    (X.relativeDifferentials R)).val.app (.op ⊤)
  have hstep1 :
      f2 (tilde.toOpen (M.exteriorPower b) ⊤
            (ModuleCat.exteriorPower.mk (fun i ↦ KaehlerDifferential.D R Γ(X, U.1) (a i)))) =
        sheafWedge (tilde M) b ⊤
          (fun i ↦ tilde.toOpen M ⊤ (KaehlerDifferential.D R Γ(X, U.1) (a i))) :=
    tildeExteriorPowerIso_hom_toOpen_mk b M ⊤ (fun i ↦ KaehlerDifferential.D R Γ(X, U.1) (a i))
  have hstep2 :
      f3 (sheafWedge (tilde M) b ⊤
            (fun i ↦ tilde.toOpen M ⊤ (KaehlerDifferential.D R Γ(X, U.1) (a i)))) =
        sheafWedge ((X.relativeDifferentials R).restrict U.property.fromSpec) b ⊤
          (fun i ↦ φ.val.app (.op ⊤)
            (tilde.toOpen M ⊤ (KaehlerDifferential.D R Γ(X, U.1) (a i)))) :=
    SheafOfModules.exteriorPower_map_val_app_mk b φ (.op ⊤) _
  have hstep3 :
      f4 (sheafWedge ((X.relativeDifferentials R).restrict U.property.fromSpec) b ⊤
            (fun i ↦ φ.val.app (.op ⊤)
              (tilde.toOpen M ⊤ (KaehlerDifferential.D R Γ(X, U.1) (a i))))) =
        sheafWedge (X.relativeDifferentials R) b (U.property.fromSpec ''ᵁ ⊤)
          (fun i ↦ φ.val.app (.op ⊤)
            (tilde.toOpen M ⊤ (KaehlerDifferential.D R Γ(X, U.1) (a i)))) :=
    restrictExteriorPowerIso_hom_app_sheafWedge U.property.fromSpec (X.relativeDifferentials R) b ⊤
      (fun i ↦ φ.val.app (.op ⊤) (tilde.toOpen M ⊤ (KaehlerDifferential.D R Γ(X, U.1) (a i))))
  have hstep4 :
      sheafWedge (X.relativeDifferentials R) b (U.property.fromSpec ''ᵁ ⊤)
          (fun i ↦ φ.val.app (.op ⊤)
            (tilde.toOpen M ⊤ (KaehlerDifferential.D R Γ(X, U.1) (a i)))) =
        sheafWedge (X.relativeDifferentials R) b (U.property.fromSpec ''ᵁ ⊤)
          (fun i ↦ (X.relativeDifferentials R).presheaf.map (homOfLE hImg.le).op
            ((X.universalDerivation R).d (X := op U.1) (a i))) :=
    congrArg (sheafWedge (X.relativeDifferentials R) b (U.property.fromSpec ''ᵁ ⊤)) (funext hφ)
  have hrhs := sheafWedge_map (X.relativeDifferentials R) b (homOfLE hImg.le)
    (fun i ↦ (X.universalDerivation R).d (X := op U.1) (a i))
  have hchain :
      f4 (f3 (f2 (tilde.toOpen (M.exteriorPower b) ⊤
        (ModuleCat.exteriorPower.mk (fun i ↦ KaehlerDifferential.D R Γ(X, U.1) (a i)))))) =
      (extDiff R X b).presheaf.map (homOfLE hImg.le).op
        (sheafWedge (X.relativeDifferentials R) b U.1
          (fun i ↦ (X.universalDerivation R).d (X := op U.1) (a i))) :=
    (((congrArg f4 ((congrArg f3 hstep1).trans hstep2)).trans hstep3).trans hstep4).trans hrhs.symm
  exact hchain

private lemma span_ιMulti_D_eq_top {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (b : ℕ) :
    Submodule.span S
        {x : ↥(⋀[S]^b Ω[S⁄R]) |
          ∃ a : Fin b → S, x = exteriorPower.ιMulti S b (fun i ↦ KaehlerDifferential.D R S (a i))} =
      ⊤ := by
  let T : Submodule S ↥(⋀[S]^b Ω[S⁄R]) := Submodule.span S
    {x : ↥(⋀[S]^b Ω[S⁄R]) |
      ∃ a : Fin b → S, x = exteriorPower.ιMulti S b (fun i ↦ KaehlerDifferential.D R S (a i))}
  rw [eq_top_iff, ← exteriorPower.ιMulti_span (R := S) (M := Ω[S⁄R]) (n := b), Submodule.span_le]
  rintro _ ⟨v, rfl⟩
  have haux : ∀ (k : ℕ) (hk : k ≤ b) (w : Fin b → Ω[S⁄R]),
      (∀ i : Fin b, k ≤ i.1 → ∃ a : S, w i = KaehlerDifferential.D R S a) →
      exteriorPower.ιMulti S b w ∈ T := by
    intro k
    induction k with
    | zero =>
      intro _ w hw
      choose a ha using fun i : Fin b ↦ hw i (Nat.zero_le _)
      refine Submodule.subset_span ⟨a, ?_⟩
      congr 1; funext i; exact ha i
    | succ k ih =>
      intro hk w hw
      let idx : Fin b := ⟨k, Nat.lt_of_succ_le hk⟩
      have hwk : w idx ∈ Submodule.span S (Set.range (KaehlerDifferential.D R S)) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      have hrec : ∀ z ∈ Submodule.span S (Set.range (KaehlerDifferential.D R S)),
          exteriorPower.ιMulti S b (Function.update w idx z) ∈ T := by
        intro z hz
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
        · rintro _ ⟨a, rfl⟩
          refine ih (Nat.le_of_succ_le hk) (Function.update w idx (KaehlerDifferential.D R S a))
            fun i hi ↦ ?_
          by_cases heq : i = idx
          · subst heq; exact ⟨a, by simp⟩
          · rw [Function.update_of_ne heq]
            have hlt : k + 1 ≤ i.1 := by
              have hne : i.1 ≠ k := fun h ↦ heq (Fin.ext h)
              omega
            exact hw i hlt
        · rw [AlternatingMap.map_update_zero]; exact T.zero_mem
        · intro x y _ _ hx hy
          rw [AlternatingMap.map_update_add]; exact T.add_mem hx hy
        · intro r x _ hx
          rw [AlternatingMap.map_update_smul]; exact T.smul_mem r hx
      simpa only [Function.update_eq_self] using hrec (w idx) hwk
  exact haux b le_rfl v (fun i hi ↦ absurd hi (not_le_of_gt i.2))

private lemma mapExteriorGraded_ιMulti_D {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (f : S →ₐ[R] T) (b : ℕ) (a : Fin b → S) :
    mapExteriorGraded f b
        (exteriorPower.ιMulti S b (fun i ↦ KaehlerDifferential.D R S (a i))) =
      exteriorPower.ιMulti T b (fun i ↦ KaehlerDifferential.D R T (f (a i))) := by
  apply Subtype.ext
  simp only [coe_mapExteriorGraded_apply, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_apply]
  rw [map_list_prod, List.map_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun n hn _ ↦ ?_
  simp only [List.getElem_ofFn, Function.comp_def, mapExterior_ι, mapSemilinear_D]

private lemma eq_on_exteriorPower_of_ιMulti_D {R S T : Type u} [CommRing R] [CommRing S]
    [CommRing T] [Algebra R S] [Algebra R T] {N : Type u} [AddCommMonoid N] [Module T N]
    (f : S →ₐ[R] T) (b : ℕ)
    (Φ Ψ : ↥(⋀[S]^b Ω[S⁄R]) → N)
    (hΦ0 : Φ 0 = 0) (hΨ0 : Ψ 0 = 0)
    (hΦadd : ∀ x y, Φ (x + y) = Φ x + Φ y) (hΨadd : ∀ x y, Ψ (x + y) = Ψ x + Ψ y)
    (hΦsmul : ∀ (r : S) x, Φ (r • x) = f r • Φ x)
    (hΨsmul : ∀ (r : S) x, Ψ (r • x) = f r • Ψ x)
    (hD : ∀ a : Fin b → S,
      Φ (exteriorPower.ιMulti S b (fun i ↦ KaehlerDifferential.D R S (a i))) =
        Ψ (exteriorPower.ιMulti S b (fun i ↦ KaehlerDifferential.D R S (a i))))
    (ω : ↥(⋀[S]^b Ω[S⁄R])) : Φ ω = Ψ ω := by
  have hmem : ω ∈ Submodule.span S
      {x : ↥(⋀[S]^b Ω[S⁄R]) |
        ∃ a : Fin b → S,
          x = exteriorPower.ιMulti S b (fun i ↦ KaehlerDifferential.D R S (a i))} := by
    rw [span_ιMulti_D_eq_top]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨a, rfl⟩; exact hD a
  · exact hΦ0.trans hΨ0.symm
  · intro x y _ _ hx hy
    exact (hΦadd x y).trans ((congrArg₂ (· + ·) hx hy).trans (hΨadd x y).symm)
  · intro r x _ hx
    exact (hΦsmul r x).trans ((congrArg (f r • ·) hx).trans (hΨsmul r x).symm)

/-- Restriction naturality for `exteriorDifferentialsSectionsEquiv` along any inclusion `V ≤ U` of
affine opens. -/
theorem exteriorDifferentialsSectionsEquiv_naturality (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] (b : ℕ) (U V : X.affineOpens) (hVU : V.1 ≤ U.1)
    (ω : let _ : Algebra R Γ(X, U.1) :=
        ((X.baseRingToStructurePresheaf R).app (op U.1)).hom.toAlgebra
      ↥(⋀[Γ(X, U.1)]^b Ω[Γ(X, U.1)⁄R])) :
    let _ : Algebra R Γ(X, U.1) :=
      ((X.baseRingToStructurePresheaf R).app (op U.1)).hom.toAlgebra
    let _ : Algebra R Γ(X, V.1) :=
      ((X.baseRingToStructurePresheaf R).app (op V.1)).hom.toAlgebra
    (extDiff R X b).presheaf.map (homOfLE hVU).op
        (exteriorDifferentialsSectionsEquiv R X b U ω) =
      exteriorDifferentialsSectionsEquiv R X b V
        (mapExteriorGraded (resAlgHom R X U.1 V.1 hVU) b ω) := by
  let _ : Algebra R Γ(X, U.1) :=
    ((X.baseRingToStructurePresheaf R).app (op U.1)).hom.toAlgebra
  let _ : Algebra R Γ(X, V.1) :=
    ((X.baseRingToStructurePresheaf R).app (op V.1)).hom.toAlgebra
  let res : Γ(X, U.1) →ₐ[R] Γ(X, V.1) := resAlgHom R X U.1 V.1 hVU
  let eU : ↥(⋀[Γ(X, U.1)]^b Ω[Γ(X, U.1)⁄R]) ≃ₗ[Γ(X, U.1)] Γ(extDiff R X b, U.1) :=
    exteriorDifferentialsSectionsEquiv R X b U
  let eV : ↥(⋀[Γ(X, V.1)]^b Ω[Γ(X, V.1)⁄R]) ≃ₗ[Γ(X, V.1)] Γ(extDiff R X b, V.1) :=
    exteriorDifferentialsSectionsEquiv R X b V
  let ρ : Γ(extDiff R X b, U.1) →+ Γ(extDiff R X b, V.1) :=
    ((extDiff R X b).presheaf.map (homOfLE hVU).op).hom
  refine eq_on_exteriorPower_of_ιMulti_D res b
    (fun x ↦ ρ (eU x)) (fun x ↦ eV (mapExteriorGraded res b x))
    (by rw [eU.map_zero, ρ.map_zero])
    (by rw [map_zero, eV.map_zero])
    (fun x y ↦ by rw [eU.map_add, ρ.map_add])
    (fun x y ↦ by rw [map_add, eV.map_add])
    (fun r x ↦ by
      rw [eU.map_smul]
      exact (extDiff R X b).map_smul (homOfLE hVU) r (eU x))
    (fun r x ↦ by
      have hres : mapExteriorGraded res b (r • x) = res r • mapExteriorGraded res b x :=
        Subtype.ext (mapExterior_smul res r x.1)
      rw [hres, eV.map_smul])
    (fun a ↦ ?_) ω
  have h1 := exteriorDifferentialsSectionsEquiv_ιMulti_D R X b U a
  have h2 := exteriorDifferentialsSectionsEquiv_ιMulti_D R X b V (fun i ↦ res (a i))
  have h3 := mapExteriorGraded_ιMulti_D res b a
  have h4 := sheafWedge_map (X.relativeDifferentials R) b (homOfLE hVU)
    (fun i ↦ (X.universalDerivation R).d (X := op U.1) (a i))
  have h5 : sheafWedge (X.relativeDifferentials R) b V.1
        (fun i ↦ (X.relativeDifferentials R).presheaf.map (homOfLE hVU).op
          ((X.universalDerivation R).d (X := op U.1) (a i))) =
      sheafWedge (X.relativeDifferentials R) b V.1
        (fun i ↦ (X.universalDerivation R).d (X := op V.1) (res (a i))) :=
    congrArg (sheafWedge (X.relativeDifferentials R) b V.1)
      (funext fun i ↦ ((X.universalDerivation R).d_map (homOfLE hVU).op (a i)).symm)
  exact ((congrArg ρ h1).trans (h4.trans h5)).trans ((congrArg eV h3).trans h2).symm

end AffineExteriorDifferentials

/-! ### 2. Tensoring with Nowhere-Vanishing Sections and Exactness Transfer -/

section LocalTrivializationAndExactness

private lemma bijective_sectionsFunctor_μ_top_of_nonvanishing {Y : Scheme.{u}}
    (P N : Y.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y N]
    (e : Γ(N, ⊤)) (he : N.nonvanishingLocus e = ⊤) :
    Function.Bijective (fun m : Γ(P, ⊤) ↦
      Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (⊤ : Y.Opens)) P N
        (TensorProduct.tmul Γ(Y, ⊤) m e)) := by
  let F := Scheme.Modules.sectionsFunctor (⊤ : Y.Opens)
  let ψ₀ := N.unitIsoEquivNonvanishingSection.symm ⟨e, he⟩
  let ψ : 𝟙_ Y.Modules ≅ N := eqToIso (TauCeti.SheafOfModules.tensorUnit_eq Y.sheaf) ≪≫ ψ₀
  have hψ1 : ψ.hom.app (⊤ : Y.Opens) (1 : Γ(Y, ⊤)) = e := by
    change ψ₀.hom.val.app (op (⊤ : Y.Opens)) (1 : Γ(Y, ⊤)) = e
    rw [Scheme.Modules.unitIsoEquivNonvanishingSection_symm_apply_hom,
      Scheme.Modules.unitHomEquivTop_symm_val_app,
      Subsingleton.elim (⊤ : Y.Opens).leTop (𝟙 ⊤), op_id, N.presheaf.map_id,
      ConcreteCategory.id_apply, one_smul]
  let α : P ≅ P ⊗ N := (ρ_ P).symm ≪≫ whiskerLeftIso P ψ
  have hmor : F.map α.hom = (ρ_ (F.obj P)).inv ≫
      (𝟙 (F.obj P) ⊗ₘ (Functor.LaxMonoidal.ε F ≫ F.map ψ.hom)) ≫
      Functor.LaxMonoidal.μ F P N := by
    have hinv : F.map (ρ_ P).inv = (ρ_ (F.obj P)).inv ≫
        (𝟙 (F.obj P) ⊗ₘ Functor.LaxMonoidal.ε F) ≫ Functor.LaxMonoidal.μ F P (𝟙_ Y.Modules) := by
      rw [MonoidalCategory.id_tensorHom, ← cancel_mono (F.map (ρ_ P).hom), ← F.map_comp,
        Iso.inv_hom_id, F.map_id, Category.assoc, Category.assoc,
        ← Functor.LaxMonoidal.right_unitality F P, Iso.inv_hom_id]
    have hcomp : α.hom = (ρ_ P).inv ≫ (𝟙 P ⊗ₘ ψ.hom) := by
      change (ρ_ P).inv ≫ (P ◁ ψ.hom) = _; rw [MonoidalCategory.id_tensorHom]
    rw [hcomp, F.map_comp, hinv, Category.assoc, Category.assoc,
      ← Functor.LaxMonoidal.μ_natural, F.map_id,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.id_comp]
  have h1 : (Functor.LaxMonoidal.ε F ≫ F.map ψ.hom)
      ((1 : Γ(Y, ⊤)) : 𝟙_ (ModuleCat.{u} Γ(Y, ⊤))) = e := by
    rw [ConcreteCategory.comp_apply]
    have hε : Functor.LaxMonoidal.ε F ((1 : Γ(Y, ⊤)) : 𝟙_ (ModuleCat.{u} Γ(Y, ⊤))) =
        ((1 : Γ(Y, ⊤)) : F.obj (𝟙_ Y.Modules)) := by
      rw [Scheme.Modules.sectionsFunctor_ε]; rfl
    exact (congrArg (F.map ψ.hom) hε).trans hψ1
  have hfun : (fun m : Γ(P, ⊤) ↦ Functor.LaxMonoidal.μ F P N
      (TensorProduct.tmul Γ(Y, ⊤) m e)) = ⇑(F.map α.hom) := by
    funext m; symm
    have hm0 : F.map α.hom (m : F.obj P) =
        Functor.LaxMonoidal.μ F P N
          ((𝟙 (F.obj P) ⊗ₘ (Functor.LaxMonoidal.ε F ≫ F.map ψ.hom))
            ((ρ_ (F.obj P)).inv (m : F.obj P))) :=
      (ConcreteCategory.congr_hom hmor (m : F.obj P)).trans
        ((ConcreteCategory.comp_apply _ _ _).trans (ConcreteCategory.comp_apply _ _ _))
    exact hm0.trans (congrArg (Functor.LaxMonoidal.μ F P N) <|
      (ModuleCat.MonoidalCategory.tensorHom_tmul (𝟙 (F.obj P))
        (Functor.LaxMonoidal.ε F ≫ F.map ψ.hom) (m : F.obj P)
        ((1 : Γ(Y, ⊤)) : 𝟙_ (ModuleCat.{u} Γ(Y, ⊤)))).trans
        (congrArg (TensorProduct.tmul Γ(Y, ⊤) (m : F.obj P)) h1))
  rw [hfun]; exact (ConcreteCategory.isIso_iff_bijective (F.map α.hom)).mp inferInstance

/-- Over an open `U` where a section `e ∈ Γ(N, U)` of an invertible sheaf `N` is nowhere
vanishing, tensoring with `e` via the lax monoidal structure map `μ` of `sectionsFunctor U` is
bijective on sections of any quasi-coherent module `M`. -/
lemma bijective_sectionsFunctor_μ_of_nonvanishingLocus_eq {X : Scheme.{u}}
    (M N : X.Modules) [M.IsQuasicoherent]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X N]
    {U : X.Opens} (e : Γ(N, U)) (he : N.nonvanishingLocus e = U) :
    Function.Bijective (fun m : Γ(M, U) ↦
      Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) M N
        (TensorProduct.tmul Γ(X, U) m e)) := by
  let PM := (Scheme.Modules.pullback U.ι).obj M
  let PN := (Scheme.Modules.pullback U.ι).obj N
  let PMN := (Scheme.Modules.pullback U.ι).obj (M ⊗ N)
  have hle : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U := by simp
  let eTop : Γ(PN, ⊤) := U.ι.pullbackSectionsLE N U ⊤ hle e
  have hbijTop := bijective_sectionsFunctor_μ_top_of_nonvanishing PM PN eTop <| by
    rw [Scheme.Modules.nonvanishingLocus_pullbackSectionsLE, he]; ext; simp
  let δMor : PMN ⟶ PM ⊗ PN := Functor.OplaxMonoidal.δ (Scheme.Modules.pullback U.ι) M N
  have hbM := Scheme.Modules.bijective_pullbackSectionsLE_ι M U ⊤ rfl
  have hbMN := Scheme.Modules.bijective_pullbackSectionsLE_ι (M ⊗ N) U ⊤ rfl
  have hδ : Function.Bijective
      ((Scheme.Modules.sectionsFunctor (⊤ : U.toScheme.Opens)).map δMor) :=
    (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  let f : Γ(M, U) → Γ(M ⊗ N, U) := fun m ↦
    Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) M N (TensorProduct.tmul Γ(X, U) m e)
  have hg : (((Scheme.Modules.sectionsFunctor (⊤ : U.toScheme.Opens)).map δMor) ∘
        U.ι.pullbackSectionsLE (M ⊗ N) U ⊤ hle) ∘ f =
      (fun m ↦ Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (⊤ : U.toScheme.Opens))
        PM PN (TensorProduct.tmul Γ(U.toScheme, ⊤) m eTop)) ∘
        U.ι.pullbackSectionsLE M U ⊤ hle := by
    funext m
    have hnat := ConcreteCategory.congr_hom (δMor.val.naturality (homOfLE hle).op)
      (U.ι.pullbackSections (M ⊗ N) U (f m))
    change δMor.val.app (op ⊤) (U.ι.pullbackSectionsLE (M ⊗ N) U ⊤ hle (f m)) = _
    rw [Scheme.Hom.pullbackSectionsLE_apply]; refine hnat.trans ?_
    change ((PM ⊗ PN).presheaf.map (homOfLE hle).op)
      (δMor.app (U.ι ⁻¹ᵁ U) (U.ι.pullbackSections (M ⊗ N) U (f m))) = _
    rw [U.ι.δ_app_pullbackSections_μ M U N m e,
      Scheme.Modules.presheaf_map_sectionsFunctor_μ_tmul PM PN (homOfLE hle),
      ← Scheme.Hom.pullbackSectionsLE_apply U.ι M U ⊤ hle m,
      ← Scheme.Hom.pullbackSectionsLE_apply U.ι N U ⊤ hle e]; rfl
  exact (Function.Bijective.of_comp_iff' (hδ.comp hbMN) f).mp (hg.symm ▸ hbijTop.comp hbM)

/-- Tensoring sections over `U` with a nowhere-vanishing section `e ∈ Γ(N, U)` gives a
`Γ(X, U)`-linear isomorphism `Γ(M, U) ≃ₗ[Γ(X, U)] Γ(M ⊗ N, U)`. -/
noncomputable def tensorSectionsEquivOfNonvanishing {X : Scheme.{u}}
    (M N : X.Modules) [M.IsQuasicoherent]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X N]
    {U : X.Opens} (e : Γ(N, U)) (he : N.nonvanishingLocus e = U) :
    Γ(M, U) ≃ₗ[Γ(X, U)] Γ(M ⊗ N, U) :=
  let F := Scheme.Modules.sectionsFunctor U
  let e' : F.obj N := e
  let lin : Γ(M, U) →ₗ[Γ(X, U)] Γ(M ⊗ N, U) :=
    (LinearMap.compr₂ (TensorProduct.mk Γ(X, U) (F.obj M) (F.obj N))
      (Functor.LaxMonoidal.μ F M N).hom).flip e'
  LinearEquiv.ofBijective lin
    (bijective_sectionsFunctor_μ_of_nonvanishingLocus_eq M N e he)

/-- Evaluation formula for `tensorSectionsEquivOfNonvanishing`. -/
@[simp]
theorem tensorSectionsEquivOfNonvanishing_apply {X : Scheme.{u}}
    (M N : X.Modules) [M.IsQuasicoherent]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X N]
    {U : X.Opens} (e : Γ(N, U)) (he : N.nonvanishingLocus e = U) (m : Γ(M, U)) :
    tensorSectionsEquivOfNonvanishing M N e he m =
      Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) M N
        (TensorProduct.tmul Γ(X, U) m e) := by
  dsimp only [tensorSectionsEquivOfNonvanishing]
  rfl

/-- Scaling a section `s` of an invertible sheaf `L` by `r ∈ Γ(X, U)` scales its `k`-th
tensor-power section `L.npowSection k U s` by `r ^ k`. -/
theorem npowSection_smul {X : Scheme.{u}} (L : InvertibleSheaf X) (k : ℕ) (U : X.Opens)
    (r : Γ(X, U)) (s : Γ(L.obj, U)) :
    L.npowSection k U (r • s) = r ^ k • L.npowSection k U s := by
  induction k with
  | zero =>
    rw [pow_zero, one_smul, InvertibleSheaf.npowSection_zero, InvertibleSheaf.npowSection_zero]
  | succ k ih =>
    rw [InvertibleSheaf.npowSection_succ (s := r • s), InvertibleSheaf.npowSection_succ (s := s),
      ih, InvertibleSheaf.tmulSection_smul_left, InvertibleSheaf.tmulSection_smul_right,
      smul_smul, pow_succ]
    rfl

private lemma subsingleton_homology_iff_exact {R : Type u} [CommRing R]
    (C : CochainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) :
    Subsingleton (C.homology n) ↔
      (match n with
      | 0 => ∀ x : C.X 0, (C.d 0 1).hom x = 0 → x = 0
      | m + 1 => ∀ x : C.X (m + 1), (C.d (m + 1) (m + 2)).hom x = 0 →
          ∃ y : C.X m, (C.d m (m + 1)).hom y = x) := by
  let S := C.sc n
  have hiso : Subsingleton (C.homology n) ↔ Subsingleton S.moduleCatLeftHomologyData.H :=
    S.moduleCatHomologyIso.toLinearEquiv.toEquiv.subsingleton_congr
  rw [hiso]
  have hnext : (ComplexShape.up ℕ).next n = n + 1 := (ComplexShape.up ℕ).next_eq' rfl
  let e3 : S.X₃ ≅ C.X (n + 1) := C.XIsoOfEq hnext
  have hg : S.g ≫ e3.hom = C.d n (n + 1) := C.d_comp_XIsoOfEq_hom hnext n
  have hg_iff (x : C.X n) : S.g.hom x = 0 ↔ (C.d n (n + 1)).hom x = 0 := by
    have h1 : e3.hom.hom (S.g.hom x) = (C.d n (n + 1)).hom x :=
      congrArg (fun f ↦ f.hom x) hg
    constructor
    · intro hx; rw [← h1, hx, map_zero]
    · intro hx
      apply (ModuleCat.mono_iff_injective e3.hom).mp inferInstance
      rw [h1, hx, map_zero]
  cases n with
  | zero =>
    have hf0 : S.f = 0 := C.shape _ 0 (by simp [ComplexShape.up])
    constructor
    · intro hsub x hx
      let z : LinearMap.ker S.g.hom := ⟨x, (hg_iff x).mpr hx⟩
      have hz0 : Submodule.Quotient.mk (p := LinearMap.range S.moduleCatToCycles) z = 0 :=
        hsub.elim _ _
      rw [Submodule.Quotient.mk_eq_zero] at hz0
      obtain ⟨y, hy⟩ := hz0
      have hval := congrArg Subtype.val hy
      change (S.f.hom y) = x at hval
      rw [hf0] at hval
      exact hval.symm
    · intro hinj
      refine ⟨fun a b ↦ ?_⟩
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      congr 1
      apply Subtype.ext
      exact (hinj x.1 ((hg_iff x.1).mp x.2)).trans (hinj y.1 ((hg_iff y.1).mp y.2)).symm
  | succ m =>
    have hprev : (ComplexShape.up ℕ).prev (m + 1) = m := (ComplexShape.up ℕ).prev_eq' rfl
    let e1 : C.X m ≅ S.X₁ := C.XIsoOfEq hprev.symm
    have hf : e1.hom ≫ S.f = C.d m (m + 1) := C.XIsoOfEq_hom_comp_d hprev.symm (m + 1)
    have hsurj1 : Function.Surjective e1.hom.hom :=
      (ModuleCat.epi_iff_surjective e1.hom).mp inferInstance
    constructor
    · intro hsub x hx
      let z : LinearMap.ker S.g.hom := ⟨x, (hg_iff x).mpr hx⟩
      have hz0 : Submodule.Quotient.mk (p := LinearMap.range S.moduleCatToCycles) z = 0 :=
        hsub.elim _ _
      rw [Submodule.Quotient.mk_eq_zero] at hz0
      obtain ⟨w, hw⟩ := hz0
      obtain ⟨y, rfl⟩ := hsurj1 w
      refine ⟨y, ?_⟩
      have hval := congrArg Subtype.val hw
      change S.f.hom (e1.hom.hom y) = x at hval
      have h2 : S.f.hom (e1.hom.hom y) = (C.d m (m + 1)).hom y :=
        congrArg (fun f ↦ f.hom y) hf
      exact h2.symm.trans hval
    · intro hex
      refine ⟨fun a b ↦ ?_⟩
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      have hmk0 (z : LinearMap.ker S.g.hom) :
          Submodule.Quotient.mk (p := LinearMap.range S.moduleCatToCycles) z = 0 := by
        rw [Submodule.Quotient.mk_eq_zero]
        obtain ⟨u, hu⟩ := hex z.1 ((hg_iff z.1).mp z.2)
        refine ⟨e1.hom.hom u, Subtype.ext ?_⟩
        change S.f.hom (e1.hom.hom u) = z.1
        have h2 : S.f.hom (e1.hom.hom u) = (C.d m (m + 1)).hom u :=
          congrArg (fun f ↦ f.hom u) hf
        exact h2.trans hu
      exact (hmk0 x).trans (hmk0 y).symm

/-- Any degreewise additive equivalence commuting with differentials transfers vanishing of
cohomology in every degree (even when the equivalence is not `R`-linear). -/
theorem subsingleton_homology_iff_of_addEquiv {R : Type u} [CommRing R]
    (C₁ C₂ : CochainComplex (ModuleCat.{u} R) ℕ)
    (e : ∀ n : ℕ, C₁.X n ≃+ C₂.X n)
    (hcomm : ∀ (n : ℕ) (x : C₁.X n),
      e (n + 1) ((C₁.d n (n + 1)).hom x) = (C₂.d n (n + 1)).hom (e n x)) (n : ℕ) :
    Subsingleton (C₁.homology n) ↔ Subsingleton (C₂.homology n) := by
  rw [subsingleton_homology_iff_exact C₁ n, subsingleton_homology_iff_exact C₂ n]
  cases n with
  | zero =>
    constructor
    · intro h₁ y hy
      have hx : (C₁.d 0 1).hom ((e 0).symm y) = 0 := by
        apply (e 1).injective
        rw [hcomm 0, AddEquiv.apply_symm_apply, map_zero, hy]
      have hx0 := h₁ ((e 0).symm y) hx
      rw [← (e 0).apply_symm_apply y, hx0, map_zero]
    · intro h₂ x hx
      have hy : (C₂.d 0 1).hom (e 0 x) = 0 := by rw [← hcomm 0, hx, map_zero]
      exact (e 0).injective ((h₂ (e 0 x) hy).trans (map_zero (e 0)).symm)
  | succ m =>
    constructor
    · intro h₁ y hy
      have hx : (C₁.d (m + 1) (m + 2)).hom ((e (m + 1)).symm y) = 0 := by
        apply (e (m + 2)).injective
        rw [hcomm (m + 1), AddEquiv.apply_symm_apply, map_zero, hy]
      obtain ⟨u, hu⟩ := h₁ ((e (m + 1)).symm y) hx
      refine ⟨e m u, ?_⟩
      rw [← hcomm m u, hu, AddEquiv.apply_symm_apply]
    · intro h₂ x hx
      have hy : (C₂.d (m + 1) (m + 2)).hom (e (m + 1) x) = 0 := by
        rw [← hcomm (m + 1), hx, map_zero]
      obtain ⟨v, hv⟩ := h₂ (e (m + 1) x) hy
      refine ⟨(e m).symm v, ?_⟩
      apply (e (m + 1)).injective
      rw [hcomm m, AddEquiv.apply_symm_apply, hv]

end LocalTrivializationAndExactness

/-! ### 3. Vanishing and Quasi-Coherence of Exterior Differentials -/

section ExteriorDifferentialsProperties

/-- A finite locally free sheaf whose rank vanishes at every point of `X` is a zero
`𝒪_X`-module. -/
theorem isZero_of_forall_rank_eq_zero {X : Scheme.{u}} (E : FiniteLocallyFreeSheaf X)
    (hE : ∀ x : X, E.rank x = 0) : IsZero E.obj := by
  rw [IsZero.iff_id_eq_zero]
  refine Scheme.Modules.hom_ext _ _ fun W ↦ ?_
  ext s
  simp only [Scheme.Modules.Hom.id_app, Scheme.Modules.Hom.zero_app, AddCommGrpCat.hom_id,
    AddCommGrpCat.hom_zero, AddMonoidHom.id_apply, AddMonoidHom.zero_apply]
  have hloc : ∀ x : W, ∃ (U : X.Opens), x.1 ∈ U ∧
      ∀ (V : X.Opens) (hV : V ≤ U), Subsingleton Γ(E.obj, V) := by
    intro x
    obtain ⟨U, hxU, σ, _, hfin⟩ := E.exists_generatingSections x.1
    have hcard : Nat.card σ.I = 0 := by
      rw [← E.rank_apply_eq_natCard hxU σ, hE x.1]
    have _ : IsEmpty σ.I :=
      (Nat.card_eq_zero.mp hcard).resolve_right (not_infinite_iff_finite.mpr hfin)
    have hfree : IsZero (SheafOfModules.free (R := X.ringCatSheaf.over U) σ.I) :=
      TauCeti.SheafOfModules.isZero_free σ.I
    have hover : IsZero (E.obj.over U) := hfree.of_iso (asIso σ.π).symm
    refine ⟨U, hxU, fun V hV ↦ ?_⟩
    have hzV : IsZero ((E.obj.over U).val.obj (op (Over.mk (homOfLE hV)))) :=
      (SheafOfModules.forget _ ⋙
        PresheafOfModules.evaluation _ (op (Over.mk (homOfLE hV)))).map_isZero hover
    exact ModuleCat.subsingleton_of_isZero hzV
  choose U hxU hsub using hloc
  refine TopCat.Sheaf.eq_of_locally_eq'
    (⟨E.obj.presheaf, E.obj.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
    (fun x : W ↦ W ⊓ U x) W (fun _ ↦ homOfLE inf_le_left) ?_ s 0 fun x ↦ ?_
  · intro y hy
    exact Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hy, hxU ⟨y, hy⟩⟩
  · exact (hsub x (W ⊓ U x) inf_le_right).elim _ _

/-- For a smooth morphism `X ⟶ Spec R` of relative dimension `d`, the sheaf of relative exterior
`b`-forms `Ω^b_{X/R}` is zero whenever `d < b`. -/
theorem isZero_extDiff_of_lt (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] {d b : ℕ} [SmoothOfRelativeDimension d (X ↘ Spec (.of R))]
    (hdb : d < b) : IsZero (extDiff R X b) := by
  have _ : Smooth (X ↘ Spec (.of R)) := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of R))
  let E : FiniteLocallyFreeSheaf X :=
    (FiniteLocallyFreeSheaf.exteriorPower X b).obj
      (FiniteLocallyFreeSheaf.relativeDifferentials R X)
  have hobj : E.obj = extDiff R X b := by
    rw [FiniteLocallyFreeSheaf.exteriorPower_obj_obj,
      FiniteLocallyFreeSheaf.relativeDifferentials_obj]
  rw [← hobj]
  refine isZero_of_forall_rank_eq_zero E fun x ↦ ?_
  rw [FiniteLocallyFreeSheaf.rank_exteriorPower_apply,
    FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply R d x, Nat.choose_eq_zero_of_lt hdb]

/-- For a smooth morphism `X ⟶ Spec R`, the sheaf of relative exterior `b`-forms `Ω^b_{X/R}` is
quasi-coherent. -/
theorem isQuasicoherent_extDiff (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] [Smooth (X ↘ Spec (.of R))] (b : ℕ) :
    (extDiff R X b).IsQuasicoherent := by
  let E : FiniteLocallyFreeSheaf X :=
    (FiniteLocallyFreeSheaf.exteriorPower X b).obj
      (FiniteLocallyFreeSheaf.relativeDifferentials R X)
  have hobj : E.obj = extDiff R X b := by
    rw [FiniteLocallyFreeSheaf.exteriorPower_obj_obj,
      FiniteLocallyFreeSheaf.relativeDifferentials_obj]
  rw [← hobj]
  infer_instance

/-- Tensoring a zero `𝒪_X`-module on the left with any `𝒪_X`-module yields a zero
`𝒪_X`-module. -/
theorem isZero_tensor_of_isZero_left {X : Scheme.{u}} {M N : X.Modules} (hM : IsZero M) :
    IsZero (M ⊗ N) := by
  let _ : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.id_whiskerRight, hM.eq_of_src (𝟙 M) 0,
    MonoidalPreadditive.zero_whiskerRight]

/-- Every cohomology group of a zero `𝒪_X`-module is subsingleton. -/
theorem subsingleton_cohomology_of_isZero {X : Scheme.{u}} {M : X.Modules} (hM : IsZero M)
    (q : ℕ) : Subsingleton (Scheme.Modules.Cohomology M q) :=
  AddCommGrpCat.subsingleton_of_isZero ((Scheme.Modules.cohomologyFunctor X q).map_isZero hM)

end ExteriorDifferentialsProperties

end AlgebraicGeometry.Cohomology.AffineDifferentials

end
