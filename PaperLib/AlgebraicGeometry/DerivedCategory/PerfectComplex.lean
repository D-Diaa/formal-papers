module

public import PaperLib.AlgebraicGeometry.DerivedCategory.CoherentSubcategory
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat

import TauCeti.Algebra.Category.ModuleCat.Presheaf.Stalk
import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.AlgebraicGeometry.Modules.Restriction.FinitePresentation
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover

/-!
# Strictly Perfect and Locally Perfect Complexes on Schemes

Strictly perfect complexes (`IsStrictlyPerfect`) and locally perfect objects `Perf(X)`
(`derivedPerfect`) in `DerivedCategory X.Modules` for an arbitrary scheme `X : Scheme.{u}`, building
on `PaperLib.AlgebraicGeometry.DerivedCategory.CoherentSubcategory` with retract stability and
flatness of finite locally free sheaves, exactness of ambient flat pullback, `K`-flatness, Zariski
locality, pullback stability, and non-trivial `Spec ℤ` witnesses.

## Main declarations

* `instIsStableUnderRetractsIsFiniteLocallyFree`,
  `preservesFiniteLimits_tensorLeft_of_isFiniteLocallyFree`,
  `instPreservesFiniteLimitsPullbackOfFlat`.
* `IsStrictlyPerfect`, `IsStrictlyPerfect.isKFlat`, `IsStrictlyPerfect.isKFlat_pullback`,
  `derivedPerfect`, `derivedPerfect_Q_obj`,
  `derivedQuasicoherentBounded_Q_obj_of_isStrictlyPerfect`,
  `derivedPerfect_le_derivedQuasicoherent`,
  `cohomologicalBounded_isFinitePresentation_Q_obj_of_isStrictlyPerfect`,
  `derivedPerfect_restrictFunctor`, `derivedPerfect_iff_of_iSup_eq_top`, `derivedPerfect_biprod`,
  `derivedPerfect_of_distTriang_of_iSup_eq_top`, `derivedPerfect_of_retract_of_iSup_eq_top`,
  `derivedPerfect_pullback_of_flat`, `derivedPerfect_specInt_nontrivial_witness`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.Pretriangulated Opposite TopologicalSpace ZeroObject
open AlgebraicGeometry
open scoped AlgebraicGeometry TensorProduct

universe w w' w₁ w₂ u

namespace AlgebraicGeometry.Scheme.Modules

/-! ### Retract stability and flatness of finite locally free sheaves -/

section VectorBundles
variable {X : Scheme.{u}}
/-- **Retract closure of finite locally free sheaves** on any scheme `X`. -/
instance instIsStableUnderRetractsIsFiniteLocallyFree (X : Scheme.{u}) :
    (isFiniteLocallyFree X).IsStableUnderRetracts where
  of_retract {M N} r hN := by
    refine (isFiniteLocallyFree_iff_forall_pullback X.affineCover M).2 fun i ↦ ?_
    let U := X.affineCover.X i; let f := X.affineCover.f i
    have := Scheme.isAffine_affineCover X i
    let R := Γ(U, ⊤); let g : Spec R ⟶ X := U.isoSpec.inv ≫ f
    have h1 := (isFiniteLocallyFree_iff_forall_pullback X.affineCover N).1 hN i
    have := h1.1; have := h1.2
    have hNf : isFiniteLocallyFree (Spec R) ((pullback g).obj N) :=
      (isFiniteLocallyFree (Spec R)).prop_of_iso ((pullbackComp U.isoSpec.inv f).app N)
        ⟨isLocallyFree_pullback U.isoSpec.inv _, isFinitePresentation_pullback U.isoSpec.inv _⟩
    let rf := r.map (pullback g); have := hNf.2
    have := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation ((pullback g).obj N)
    let q : (pullback g).obj N ⟶ (pullback g).obj N := 𝟙 _ - rf.r ≫ rf.i
    have hq_comp : rf.i ≫ q = 0 := by simp [q, Preadditive.comp_sub, rf.retract_assoc]
    have hMker := KernelFork.IsLimit.ofι rf.i hq_comp (fun s _ ↦ s ≫ rf.r)
      (fun s hs ↦ (sub_eq_zero.1
        (by simpa [q, Preadditive.comp_sub, Category.assoc] using hs)).symm)
      (fun _ _ _ hm ↦ by rw [← hm, Category.assoc, rf.retract, Category.comp_id])
    have : ((pullback g).obj M).IsQuasicoherent :=
      (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso
        (limit.isoLimitCone ⟨_, hMker⟩) (isQuasicoherent_kernel q)
    obtain ⟨_, _⟩ :=
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ ⟨_, hNf⟩
    let rΓ := rf.map moduleSpecΓFunctor
    have hfinM : Module.Finite R (moduleSpecΓFunctor.obj ((pullback g).obj M)) :=
      Module.Finite.of_surjective rΓ.r.hom fun m ↦
        ⟨rΓ.i.hom m, by change (rΓ.i ≫ rΓ.r) m = m; simp [rΓ.retract]⟩
    have hprojM := Module.Projective.of_split rΓ.i.hom rΓ.r.hom
      (by ext x; change (rΓ.i ≫ rΓ.r) x = x; simp)
    have hiso : IsIso ((pullback g).obj M).fromTildeΓ := isIso_fromTildeΓ_of_isQuasicoherent _
    have hMg : isFiniteLocallyFree (Spec R) ((pullback g).obj M) :=
      (isFiniteLocallyFree (Spec R)).prop_of_iso
        (@asIso _ _ _ _ ((pullback g).obj M).fromTildeΓ hiso)
        ((TauCeti.AlgebraicGeometry.isFiniteLocallyFree_tilde_iff
          (moduleSpecΓFunctor.obj ((pullback g).obj M))).2 ⟨hfinM, hprojM⟩)
    have := hMg.1; have := hMg.2
    have eBack : (pullback U.isoSpec.hom).obj ((pullback g).obj M) ≅ (pullback f).obj M :=
      (pullbackComp U.isoSpec.hom g).app M ≪≫ (pullbackCongr (by simp [g])).app M
    exact (isFiniteLocallyFree U).prop_of_iso eBack
      ⟨isLocallyFree_pullback U.isoSpec.hom _, isFinitePresentation_pullback U.isoSpec.hom _⟩

/-- Tensoring on the left with a finite locally free `𝒪_X`-module preserves finite limits. -/
theorem preservesFiniteLimits_tensorLeft_of_isFiniteLocallyFree {M : X.Modules}
    (hM : isFiniteLocallyFree X M) : PreservesFiniteLimits (tensorLeft M) := by
  have := hM.1; have := hM.2; have := SheafOfModules.instIsFiniteTypeOfIsFinitePresentation M
  let _ := TauCeti.exactPairingOfIsIsoDualTensorIhom (Y := M)
  let _ := BraidedCategory.exactPairing_swap ((ihom M).obj (𝟙_ X.Modules)) M
  have := (tensorLeftAdjunction M ((ihom M).obj (𝟙_ X.Modules))).rightAdjoint_preservesLimits
  infer_instance
end VectorBundles
/-! ### Exactness of flat pullback on ambient `𝒪_X`-modules -/

section FlatPullbackExactness
@[ext]
private structure StalkPi {X : Scheme.{u}} (x : X) (T : ModuleCat.{u} (X.presheaf.stalk x))
    (U : X.Opens) where val : x ∈ U → T

private instance {X : Scheme.{u}} {x : X} {T : ModuleCat.{u} (X.presheaf.stalk x)} {U : X.Opens} :
    AddCommGroup (StalkPi x T U) where
  add a b := ⟨fun hx ↦ a.val hx + b.val hx⟩; zero := ⟨fun _ ↦ 0⟩; neg a := ⟨fun hx ↦ -a.val hx⟩
  nsmul n a := ⟨fun hx ↦ n • a.val hx⟩; zsmul n a := ⟨fun hx ↦ n • a.val hx⟩
  nsmul_zero _ := by ext hx; exact zero_nsmul _
  nsmul_succ _ _ := by ext hx; exact succ_nsmul _ _
  zsmul_zero' _ := by ext hx; exact zero_zsmul _
  zsmul_succ' n a := by ext hx; exact SubNegMonoid.zsmul_succ' n (a.val hx)
  zsmul_neg' n a := by ext hx; exact SubNegMonoid.zsmul_neg' n (a.val hx)
  add_assoc _ _ _ := by ext hx; exact add_assoc _ _ _
  zero_add _ := by ext hx; exact zero_add _
  add_zero _ := by ext hx; exact add_zero _
  neg_add_cancel _ := by ext hx; exact neg_add_cancel _
  add_comm _ _ := by ext hx; exact add_comm _ _

private noncomputable instance {X : Scheme.{u}} {x : X} {T : ModuleCat.{u} (X.presheaf.stalk x)}
    {U : (X.Opens)ᵒᵖ} : Module (X.ringCatSheaf.obj.obj U) (StalkPi x T U.unop) where
  smul r a := ⟨fun hx ↦ (X.presheaf.germ U.unop x hx).hom r • a.val hx⟩
  one_smul _ := by ext hx; exact (congrArg (· • _) (map_one _)).trans (one_smul _ _)
  mul_smul _ _ _ := by ext hx; exact (congrArg (· • _) (map_mul _ _ _)).trans (mul_smul _ _ _)
  smul_zero _ := by ext hx; exact smul_zero _
  smul_add _ _ _ := by ext hx; exact smul_add _ _ _
  add_smul _ _ _ := by ext hx; exact (congrArg (· • _) (map_add _ _ _)).trans (add_smul _ _ _)
  zero_smul _ := by ext hx; exact (congrArg (· • _) (map_zero _)).trans (zero_smul _ _)

private noncomputable def stalkPiPresheaf {X : Scheme.{u}} (x : X)
    (T : ModuleCat.{u} (X.presheaf.stalk x)) :
    _root_.PresheafOfModules.{u} X.ringCatSheaf.obj where
  obj U := ModuleCat.of (X.ringCatSheaf.obj.obj U) (StalkPi x T U.unop)
  map {U V} i := ModuleCat.ofHom
    (X := ModuleCat.of (X.ringCatSheaf.obj.obj U) (StalkPi x T U.unop))
    (Y := (ModuleCat.restrictScalars (X.ringCatSheaf.obj.map i).hom).obj
      (ModuleCat.of (X.ringCatSheaf.obj.obj V) (StalkPi x T V.unop)))
    { toFun := fun (a : StalkPi x T U.unop) ↦
        (⟨fun hx ↦ a.val (i.unop.le hx)⟩ : StalkPi x T V.unop)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r (a : StalkPi x T U.unop) ↦ StalkPi.ext <| funext fun hx ↦
        congrArg (· • a.val (i.unop.le hx)) (X.presheaf.germ_res_apply i.unop x hx r).symm }
  map_id _ := rfl; map_comp _ _ := rfl

private lemma isSheaf_stalkPiPresheaf {X : Scheme.{u}} (x : X)
    (T : ModuleCat.{u} (X.presheaf.stalk x)) :
    Presheaf.IsSheaf (Opens.grothendieckTopology X) (stalkPiPresheaf x T).presheaf := by
  change TopCat.Presheaf.IsSheaf (stalkPiPresheaf x T).presheaf
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]; intro ι U sf hcompat
  refine ⟨⟨fun hx ↦ let h := Opens.mem_iSup.1 hx; (sf h.choose : StalkPi x T _).val h.choose_spec⟩,
    fun j ↦ StalkPi.ext <| funext fun hxj ↦ ?_, fun s hs ↦ StalkPi.ext <| funext fun hx ↦ ?_⟩
  · have h := Opens.mem_iSup.1 ((Opens.leSupr U j).le hxj)
    exact congrFun (congrArg StalkPi.val (hcompat h.choose j)) ⟨h.choose_spec, hxj⟩
  · have h := Opens.mem_iSup.1 hx; exact congrFun (congrArg StalkPi.val (hs h.choose)) h.choose_spec

private noncomputable def stalkPiObj {X : Scheme.{u}} (x : X)
    (T : ModuleCat.{u} (X.presheaf.stalk x)) : X.Modules :=
  ⟨stalkPiPresheaf x T, isSheaf_stalkPiPresheaf x T⟩

private noncomputable def stalkPiFunctor {X : Scheme.{u}} (x : X) :
    ModuleCat.{u} (X.presheaf.stalk x) ⥤ X.Modules where
  obj := stalkPiObj x
  map {T₁ T₂} g := ⟨{
    app U := ModuleCat.ofHom (X := (stalkPiPresheaf x T₁).obj U) (Y := (stalkPiPresheaf x T₂).obj U)
      { toFun := fun (a : StalkPi x T₁ U.unop) ↦ (⟨fun hx ↦ g.hom (a.val hx)⟩ : StalkPi x T₂ U.unop)
        map_add' := fun _ _ ↦ StalkPi.ext <| funext fun _ ↦ map_add g.hom _ _
        map_smul' := fun r (a : StalkPi x T₁ U.unop) ↦
          StalkPi.ext <| funext fun hx ↦ g.hom.map_smul _ (a.val hx) }
    naturality _ := rfl }⟩
  map_id _ := by ext U a; rfl
  map_comp _ _ := by ext U a; rfl

private def stalkPiEval {X : Scheme.{u}} {x : X} {T : ModuleCat.{u} (X.presheaf.stalk x)}
    {U : X.Opens} (a : Γ(stalkPiObj x T, U)) (hx : x ∈ U) : T := (a : StalkPi x T U).val hx

private noncomputable def modStalkFunctor (X : Scheme.{u}) (x : X) :
    X.Modules ⥤ ModuleCat.{u} (X.presheaf.stalk x) where
  obj M := ModuleCat.of _ (M.presheaf.stalk x)
  map φ := ModuleCat.ofHom (_root_.PresheafOfModules.stalkMapCommRing (S := X.presheaf) x φ.val)
  map_id M := by
    ext s; obtain ⟨U, hx, m, rfl⟩ := M.presheaf.exists_germ_eq s
    exact _root_.PresheafOfModules.stalkMapCommRing_germ (S := X.presheaf) x
      (𝟙 M : M ⟶ M).val U hx m
  map_comp φ ψ := by
    ext s; obtain ⟨U, hx, m, rfl⟩ := (_ : X.Modules).presheaf.exists_germ_eq s
    exact (_root_.PresheafOfModules.stalkMapCommRing_germ (S := X.presheaf) x
      (φ.val ≫ ψ.val) U hx m).trans
      ((_root_.PresheafOfModules.stalkMapCommRing_germ (S := X.presheaf) x ψ.val U hx _).symm.trans
        (congrArg _ (_root_.PresheafOfModules.stalkMapCommRing_germ (S := X.presheaf) x
          φ.val U hx m).symm))

private lemma modStalkFunctor_map_germ {X : Scheme.{u}} {M N : X.Modules} (x : X)
    (φ : M ⟶ N) (U : X.Opens) (hx : x ∈ U) (m : Γ(M, U)) :
    (modStalkFunctor X x).map φ (M.presheaf.germ U x hx m) = N.presheaf.germ U x hx (φ.app U m) :=
  _root_.PresheafOfModules.stalkMapCommRing_germ (S := X.presheaf) x φ.val U hx m

private noncomputable def modStalkToPi {X : Scheme.{u}} (x : X) {M : X.Modules}
    {T : ModuleCat.{u} (X.presheaf.stalk x)} (g : (modStalkFunctor X x).obj M ⟶ T) :
    M ⟶ stalkPiObj x T :=
  ⟨{ app U := ModuleCat.ofHom (X := M.val.obj U) (Y := (stalkPiPresheaf x T).obj U)
      { toFun := fun m ↦ (⟨fun hx ↦ g.hom (M.presheaf.germ U.unop x hx m)⟩ : StalkPi x T U.unop)
        map_add' := fun m₁ m₂ ↦ StalkPi.ext <| funext fun hx ↦
          (congrArg (fun s : M.presheaf.stalk x ↦ g.hom s)
            (map_add (M.presheaf.germ U.unop x hx).hom m₁ m₂)).trans (map_add g.hom _ _)
        map_smul' := fun r m ↦ StalkPi.ext <| funext fun hx ↦
          (congrArg (fun s : M.presheaf.stalk x ↦ g.hom s)
            (M.val.germ_smul (R := X.presheaf) x U.unop hx r m)).trans (g.hom.map_smul _ _) }
     naturality i := by
      ext m; exact StalkPi.ext <| funext fun hx ↦
        congrArg (fun s : M.presheaf.stalk x ↦ g.hom s) (M.presheaf.germ_res_apply i.unop x hx m) }⟩

private noncomputable def modStalkFromPiSec {X : Scheme.{u}} (x : X) {M : X.Modules}
    {T : ModuleCat.{u} (X.presheaf.stalk x)} (φ : M ⟶ stalkPiObj x T)
    (U : X.Opens) (hx : x ∈ U) : M.val.obj (op U) →+ T where
  toFun m := stalkPiEval (φ.app U m) hx
  map_zero' := congrArg (fun a : Γ(stalkPiObj x T, U) ↦ stalkPiEval a hx) (map_zero (φ.app U).hom)
  map_add' m₁ m₂ :=
    congrArg (fun a : Γ(stalkPiObj x T, U) ↦ stalkPiEval a hx) (map_add (φ.app U).hom m₁ m₂)

private noncomputable def modStalkFromPi {X : Scheme.{u}} (x : X) {M : X.Modules}
    {T : ModuleCat.{u} (X.presheaf.stalk x)} (φ : M ⟶ stalkPiObj x T) :
    (modStalkFunctor X x).obj M ⟶ T :=
  ModuleCat.ofHom <| M.val.stalkLiftCommRing (S := X.presheaf) x (modStalkFromPiSec x φ)
    (fun i hx m ↦ congrArg (fun a : Γ(stalkPiObj x T, _) ↦ stalkPiEval a hx)
      (_root_.PresheafOfModules.naturality_apply φ.val i.op m))
    (fun U hx r m ↦ congrArg (fun a : Γ(stalkPiObj x T, U) ↦ stalkPiEval a hx)
      ((φ.val.app (op U)).hom.map_smul r m))

private lemma modStalkFromPi_germ {X : Scheme.{u}} (x : X) {M : X.Modules}
    {T : ModuleCat.{u} (X.presheaf.stalk x)} (φ : M ⟶ stalkPiObj x T)
    (U : X.Opens) (hx : x ∈ U) (m : Γ(M, U)) :
    (modStalkFromPi x φ).hom (M.presheaf.germ U x hx m) = stalkPiEval (φ.app U m) hx :=
  M.val.stalkLiftCommRing_germ (S := X.presheaf) x (modStalkFromPiSec x φ)
    (fun i hx m ↦ congrArg (fun a : Γ(stalkPiObj x T, _) ↦ stalkPiEval a hx)
      (_root_.PresheafOfModules.naturality_apply φ.val i.op m))
    (fun U hx r m ↦ congrArg (fun a : Γ(stalkPiObj x T, U) ↦ stalkPiEval a hx)
      ((φ.val.app (op U)).hom.map_smul r m)) U hx m

private noncomputable def modStalkAdjunction (X : Scheme.{u}) (x : X) :
    modStalkFunctor X x ⊣ stalkPiFunctor x :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M T ↦
        { toFun := modStalkToPi x, invFun := modStalkFromPi x
          left_inv := fun g ↦ by
            ext s; obtain ⟨U, hx, m, rfl⟩ := M.presheaf.exists_germ_eq s
            exact modStalkFromPi_germ x (modStalkToPi x g) U hx m
          right_inv := fun φ ↦ by
            ext U m; exact StalkPi.ext <| funext fun hx ↦ modStalkFromPi_germ x φ U hx m }
      homEquiv_naturality_left_symm := fun {M₁ M₂ T} f φ ↦ by
        let φ' : M₂ ⟶ stalkPiObj x T := φ
        ext s; obtain ⟨U, hx, m, rfl⟩ := M₁.presheaf.exists_germ_eq s
        exact (modStalkFromPi_germ x (f ≫ φ') U hx m).trans
          ((modStalkFromPi_germ x φ' U hx (f.app U m)).symm.trans
            (congrArg (modStalkFromPi x φ').hom (modStalkFunctor_map_germ x f U hx m).symm))
      homEquiv_naturality_right := fun _ _ ↦ by ext U m; rfl }

private noncomputable def stalkPiPushforwardIso {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    stalkPiFunctor x ⋙ pushforward f ≅
      ModuleCat.restrictScalars (f.stalkMap x).hom ⋙ stalkPiFunctor (f x) :=
  NatIso.ofComponents (fun T ↦
    let T' := (ModuleCat.restrictScalars (f.stalkMap x).hom).obj T
    { hom := ⟨{ app U := ModuleCat.ofHom
                  (X := ((pushforward f).obj (stalkPiObj x T)).val.obj U)
                  (Y := (stalkPiPresheaf (f x) T').obj U)
                  { toFun := fun (a : StalkPi x T (f ⁻¹ᵁ U.unop)) ↦
                      (⟨fun hx ↦ a.val hx⟩ : StalkPi (f x) T' U.unop)
                    map_add' := fun _ _ ↦ rfl
                    map_smul' := fun r (a : StalkPi x T (f ⁻¹ᵁ U.unop)) ↦
                      StalkPi.ext <| funext fun hx ↦ congrArg (· • a.val hx)
                        (ConcreteCategory.congr_hom (f.germ_stalkMap U.unop x hx) r).symm }
                naturality _ := rfl }⟩
      inv := ⟨{ app U := ModuleCat.ofHom (X := (stalkPiPresheaf (f x) T').obj U)
                  (Y := ((pushforward f).obj (stalkPiObj x T)).val.obj U)
                  { toFun := fun (a : StalkPi (f x) T' U.unop) ↦
                      (⟨fun hx ↦ a.val hx⟩ : StalkPi x T (f ⁻¹ᵁ U.unop))
                    map_add' := fun _ _ ↦ rfl
                    map_smul' := fun r (a : StalkPi (f x) T' U.unop) ↦
                      StalkPi.ext <| funext fun hx ↦ congrArg (· • a.val hx)
                        (ConcreteCategory.congr_hom (f.germ_stalkMap U.unop x hx) r) }
                naturality _ := rfl }⟩
      hom_inv_id := by ext U a; rfl
      inv_hom_id := by ext U a; rfl }) (fun _ ↦ by ext U a; rfl)

private noncomputable def pullbackModStalkIso {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    pullback f ⋙ modStalkFunctor X x ≅
      modStalkFunctor Y (f x) ⋙ ModuleCat.extendScalars (f.stalkMap x).hom :=
  ((pullbackPushforwardAdjunction f).comp (modStalkAdjunction X x)).leftAdjointUniq
    (((modStalkAdjunction Y (f x)).comp
      (ModuleCat.extendRestrictScalarsAdj (f.stalkMap x).hom)).ofNatIsoRight
        (stalkPiPushforwardIso f x).symm)

private lemma toSheaf_stalk_germ {X : Scheme.{u}} {M N : X.Modules} (x : X)
    (φ : M ⟶ N) (U : X.Opens) (hx : x ∈ U) (m : Γ(M, U)) :
    ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
      ((TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X).map φ).hom)
        (M.presheaf.germ U x hx m) = N.presheaf.germ U x hx (φ.app U m) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx
    ((TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X).map φ).hom m

private lemma mono_of_stalk_mono {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N)
    (h : ∀ x : X, Mono ((modStalkFunctor X x).map φ)) : Mono φ := by
  refine (TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X).mono_of_mono_map ?_
  rw [TopCat.Presheaf.mono_iff_stalk_mono]; intro x
  refine (AddCommGrpCat.mono_iff_injective _).2 fun s₁ s₂ hs ↦
    (ModuleCat.mono_iff_injective _).1 (h x) ?_
  obtain ⟨U, hxU, m₁, rfl⟩ := M.presheaf.exists_germ_eq s₁
  obtain ⟨V, hxV, m₂, rfl⟩ := M.presheaf.exists_germ_eq s₂
  rw [modStalkFunctor_map_germ, modStalkFunctor_map_germ]
  rwa [toSheaf_stalk_germ, toSheaf_stalk_germ] at hs

/-- **Exactness of flat pullback on ambient `𝒪_X`-modules**: for any flat morphism `f : Y ⟶ X`,
`Scheme.Modules.pullback f : X.Modules ⥤ Y.Modules` preserves finite limits. -/
noncomputable instance instPreservesFiniteLimitsPullbackOfFlat {Y X : Scheme.{u}} (f : Y ⟶ X)
    [Flat f] : PreservesFiniteLimits (pullback f) := by
  rw [Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono]; intro S hS
  have hright := (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi
    (pullback f)).1 inferInstance S hS
  refine ⟨hright.1, mono_of_stalk_mono ((pullback f).map S.f) fun y ↦ ?_⟩
  have := hS.mono_f
  have hm_sh := (TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X).map_mono S.f
  have hstalk_mono : Mono ((modStalkFunctor X (f y)).map S.f) := by
    have hinj := (AddCommGrpCat.mono_iff_injective _).1
      ((TopCat.Presheaf.mono_iff_stalk_mono _).1 hm_sh (f y))
    refine (ModuleCat.mono_iff_injective _).2 fun s₁ s₂ hs ↦ hinj ?_
    obtain ⟨U, hxU, m₁, rfl⟩ := S.X₁.presheaf.exists_germ_eq s₁
    obtain ⟨V, hxV, m₂, rfl⟩ := S.X₁.presheaf.exists_germ_eq s₂
    rw [modStalkFunctor_map_germ, modStalkFunctor_map_germ] at hs
    rwa [toSheaf_stalk_germ, toSheaf_stalk_germ]
  have := Flat.stalkMap f y
  have hflat : Mono ((ModuleCat.extendScalars (f.stalkMap y).hom).map
      ((modStalkFunctor X (f y)).map S.f)) := by
    algebraize [(f.stalkMap y).hom]
    exact (ModuleCat.mono_iff_injective _).2
      (Module.Flat.lTensor_preserves_injective_linearMap _
        ((ModuleCat.mono_iff_injective _).1 hstalk_mono))
  change Mono ((pullback f ⋙ modStalkFunctor Y y).map S.f)
  rw [(NatIso.naturality_2 (pullbackModStalkIso f y) S.f).symm]
  exact mono_comp' (IsIso.mono_of_iso _) (mono_comp' hflat (IsIso.mono_of_iso _))
end FlatPullbackExactness
/-! ### Strictly perfect cochain complexes -/

section StrictlyPerfect
variable {X Y : Scheme.{u}}
/-- A cochain complex `P : CochainComplex X.Modules ℤ` is *strictly perfect* if it is strictly
bounded in both directions and every term `P.X n` is a finite locally free `𝒪_X`-module. -/
def IsStrictlyPerfect (X : Scheme.{u}) (P : CochainComplex X.Modules ℤ) : Prop :=
  ∃ a b : ℤ, P.IsStrictlyGE a ∧ P.IsStrictlyLE b ∧ ∀ n : ℤ, isFiniteLocallyFree X (P.X n)

/-- Definitional unfolding of `Scheme.Modules.IsStrictlyPerfect`. -/
theorem isStrictlyPerfect_def (X : Scheme.{u}) (P : CochainComplex X.Modules ℤ) :
    IsStrictlyPerfect X P =
      (∃ a b : ℤ, P.IsStrictlyGE a ∧ P.IsStrictlyLE b ∧
        ∀ n : ℤ, isFiniteLocallyFree X (P.X n)) := rfl

/-- Characterization of `IsStrictlyPerfect X P`. -/
@[grind =]
theorem isStrictlyPerfect_iff (X : Scheme.{u}) (P : CochainComplex X.Modules ℤ) :
    IsStrictlyPerfect X P ↔
      ∃ a b : ℤ, P.IsStrictlyGE a ∧ P.IsStrictlyLE b ∧
        ∀ n : ℤ, isFiniteLocallyFree X (P.X n) := Iff.rfl

/-- The zero cochain complex is strictly perfect. -/
theorem isStrictlyPerfect_zero (X : Scheme.{u}) :
    IsStrictlyPerfect X (0 : CochainComplex X.Modules ℤ) :=
  ⟨0, 0,
    (CochainComplex.isStrictlyGE_iff _ 0).2 fun i _ ↦
      (HomologicalComplex.eval _ _ i).map_isZero (isZero_zero _),
    (CochainComplex.isStrictlyLE_iff _ 0).2 fun i _ ↦
      (HomologicalComplex.eval _ _ i).map_isZero (isZero_zero _),
    fun i ↦ (isFiniteLocallyFree X).prop_of_isZero
      ((HomologicalComplex.eval _ _ i).map_isZero (isZero_zero _))⟩

/-- Strictly perfect complexes are closed under isomorphism. -/
theorem IsStrictlyPerfect.of_iso {P Q : CochainComplex X.Modules ℤ}
    (hP : IsStrictlyPerfect X P) (e : P ≅ Q) : IsStrictlyPerfect X Q := by
  obtain ⟨a, b, _, _, hfree⟩ := hP
  exact ⟨a, b,
    (CochainComplex.isStrictlyGE_iff Q a).2 fun i hi ↦
      (P.isZero_of_isStrictlyGE a i hi).of_iso ((HomologicalComplex.eval _ _ i).mapIso e).symm,
    (CochainComplex.isStrictlyLE_iff Q b).2 fun i hi ↦
      (P.isZero_of_isStrictlyLE b i hi).of_iso ((HomologicalComplex.eval _ _ i).mapIso e).symm,
    fun n ↦ (isFiniteLocallyFree X).prop_of_iso
      ((HomologicalComplex.eval _ _ n).mapIso e) (hfree n)⟩

/-- A single-degree complex of a finite locally free `𝒪_X`-module is strictly perfect. -/
theorem isStrictlyPerfect_single (n : ℤ) {E : X.Modules} (hE : isFiniteLocallyFree X E) :
    IsStrictlyPerfect X ((CochainComplex.singleFunctor X.Modules n).obj E) := by
  refine ⟨n, n,
    (CochainComplex.isStrictlyGE_iff _ n).2 fun i hi ↦
      HomologicalComplex.isZero_single_obj_X _ _ _ _ (ne_of_lt hi),
    (CochainComplex.isStrictlyLE_iff _ n).2 fun i hi ↦
      HomologicalComplex.isZero_single_obj_X _ _ _ _ (ne_of_gt hi), fun i ↦ ?_⟩
  by_cases hi : i = n
  · subst hi; exact (isFiniteLocallyFree X).prop_of_iso
      (HomologicalComplex.singleObjXSelf (.up ℤ) i E).symm hE
  · exact (isFiniteLocallyFree X).prop_of_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi)

/-- Shifts of strictly perfect complexes are strictly perfect. -/
theorem IsStrictlyPerfect.shift {P : CochainComplex X.Modules ℤ}
    (hP : IsStrictlyPerfect X P) (k : ℤ) : IsStrictlyPerfect X (P⟦k⟧) := by
  obtain ⟨a, b, _, _, hfree⟩ := hP
  exact ⟨a - k, b - k, P.isStrictlyGE_shift a k (a - k) (by lia),
    P.isStrictlyLE_shift b k (b - k) (by lia), fun n ↦ hfree (n + k)⟩

private lemma isFiniteLocallyFree_biprod {M N : X.Modules}
    (hM : isFiniteLocallyFree X M) (hN : isFiniteLocallyFree X N) :
    isFiniteLocallyFree X (M ⊞ N) :=
  (isFiniteLocallyFree X).prop_of_isLimit_binaryFan (BinaryBiproduct.isLimit M N) hM hN

/-- Finite binary biproducts of strictly perfect complexes are strictly perfect. -/
theorem IsStrictlyPerfect.biprod {P Q : CochainComplex X.Modules ℤ}
    (hP : IsStrictlyPerfect X P) (hQ : IsStrictlyPerfect X Q) : IsStrictlyPerfect X (P ⊞ Q) := by
  obtain ⟨a₁, b₁, _, _, hPfree⟩ := hP; obtain ⟨a₂, b₂, _, _, hQfree⟩ := hQ
  exact ⟨min a₁ a₂, max b₁ b₂,
    (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi ↦
      IsZero.of_iso ((biprod_isZero_iff _ _).2 ⟨P.isZero_of_isStrictlyGE a₁ i (by lia),
        Q.isZero_of_isStrictlyGE a₂ i (by lia)⟩) (HomologicalComplex.biprodXIso P Q i),
    (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi ↦
      IsZero.of_iso ((biprod_isZero_iff _ _).2 ⟨P.isZero_of_isStrictlyLE b₁ i (by lia),
        Q.isZero_of_isStrictlyLE b₂ i (by lia)⟩) (HomologicalComplex.biprodXIso P Q i),
    fun n ↦ (isFiniteLocallyFree X).prop_of_iso (HomologicalComplex.biprodXIso P Q n).symm
      (isFiniteLocallyFree_biprod (hPfree n) (hQfree n))⟩

/-- The mapping cone of a morphism between strictly perfect complexes is strictly perfect. -/
theorem IsStrictlyPerfect.mappingCone {P Q : CochainComplex X.Modules ℤ} (φ : P ⟶ Q)
    (hP : IsStrictlyPerfect X P) (hQ : IsStrictlyPerfect X Q) :
    IsStrictlyPerfect X (CochainComplex.mappingCone φ) := by
  obtain ⟨a₁, b₁, _, _, hPfree⟩ := hP; obtain ⟨a₂, b₂, _, _, hQfree⟩ := hQ
  exact ⟨min (a₁ - 1) a₂, max (b₁ - 1) b₂, CochainComplex.isStrictlyGE_mappingCone φ a₁ a₂ _,
    CochainComplex.isStrictlyLE_mappingCone φ b₁ b₂ _,
    fun n ↦ (isFiniteLocallyFree X).prop_of_iso
      (HomologicalComplex.homotopyCofiber.XIsoBiprod φ n (n + 1) rfl).symm
      (isFiniteLocallyFree_biprod (hPfree (n + 1)) (hQfree n))⟩

/-- Direct summands (retracts) of strictly perfect complexes are strictly perfect. -/
theorem IsStrictlyPerfect.of_retract {P Q : CochainComplex X.Modules ℤ}
    (r : Retract P Q) (hQ : IsStrictlyPerfect X Q) : IsStrictlyPerfect X P := by
  obtain ⟨a, b, _, _, hQfree⟩ := hQ
  have hz : ∀ {A B : X.Modules}, Retract A B → IsZero B → IsZero A :=
    fun rA hB ↦ (IsZero.iff_id_eq_zero _).2 (by rw [← rA.retract, hB.eq_of_src rA.r 0, comp_zero])
  exact ⟨a, b,
    (CochainComplex.isStrictlyGE_iff P a).2 fun i hi ↦
      hz (r.map (HomologicalComplex.eval _ _ i)) (Q.isZero_of_isStrictlyGE a i hi),
    (CochainComplex.isStrictlyLE_iff P b).2 fun i hi ↦
      hz (r.map (HomologicalComplex.eval _ _ i)) (Q.isZero_of_isStrictlyLE b i hi),
    fun n ↦ (isFiniteLocallyFree X).prop_of_retract
      (r.map (HomologicalComplex.eval _ _ n)) (hQfree n)⟩

/-- Pullback of a strictly perfect complex along ANY scheme morphism `f : Y ⟶ X` is strictly
perfect. -/
theorem IsStrictlyPerfect.pullback (f : Y ⟶ X) {P : CochainComplex X.Modules ℤ}
    (hP : IsStrictlyPerfect X P) :
    IsStrictlyPerfect Y (((Scheme.Modules.pullback f).mapHomologicalComplex (.up ℤ)).obj P) := by
  obtain ⟨a, b, _, _, hfree⟩ := hP
  refine ⟨a, b,
    (CochainComplex.isStrictlyGE_iff _ a).2 fun i hi ↦
      (Scheme.Modules.pullback f).map_isZero (P.isZero_of_isStrictlyGE a i hi),
    (CochainComplex.isStrictlyLE_iff _ b).2 fun i hi ↦
      (Scheme.Modules.pullback f).map_isZero (P.isZero_of_isStrictlyLE b i hi), fun n ↦ ?_⟩
  have := (hfree n).1; have := (hfree n).2
  exact ⟨isLocallyFree_pullback f (P.X n), isFinitePresentation_pullback f (P.X n)⟩

/-- Restriction of a strictly perfect complex along an open immersion is strictly perfect. -/
theorem IsStrictlyPerfect.restrictFunctor {V : Scheme.{u}} (j : V ⟶ X) [IsOpenImmersion j]
    {P : CochainComplex X.Modules ℤ} (hP : IsStrictlyPerfect X P) :
    IsStrictlyPerfect V
      (((Scheme.Modules.restrictFunctor j).mapHomologicalComplex (.up ℤ)).obj P) :=
  (hP.pullback j).of_iso
    ((NatIso.mapHomologicalComplex (restrictFunctorIsoPullback j) (.up ℤ)).symm.app P)

/-- Every term of a strictly perfect complex is finitely presented. -/
theorem IsStrictlyPerfect.isFinitePresentation_X {P : CochainComplex X.Modules ℤ}
    (hP : IsStrictlyPerfect X P) (n : ℤ) : (P.X n).IsFinitePresentation :=
  let ⟨_, _, _, _, hfree⟩ := hP; (hfree n).2

/-- Every term of a strictly perfect complex is quasi-coherent. -/
theorem IsStrictlyPerfect.isQuasicoherent_X {P : CochainComplex X.Modules ℤ}
    (hP : IsStrictlyPerfect X P) (n : ℤ) : (P.X n).IsQuasicoherent :=
  have := hP.isFinitePresentation_X n
  SheafOfModules.instIsQuasicoherentOfIsFinitePresentation (P.X n)

/-- Every strictly perfect complex on `X` is `K`-flat in `CochainComplex X.Modules ℤ`. -/
theorem IsStrictlyPerfect.isKFlat {P : CochainComplex X.Modules ℤ} (hP : IsStrictlyPerfect X P) :
    let _ : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
    CochainComplex.IsKFlat P := by
  let _ : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  obtain ⟨a, b, _, _, hfree⟩ := hP
  have (i : ℤ) := preservesFiniteLimits_tensorLeft_of_isFiniteLocallyFree (hfree i)
  exact CochainComplex.isKFlat_of_bounded_flat P a b

/-- Pullback of a strictly perfect complex along ANY scheme morphism `f : Y ⟶ X` is `K`-flat on
`Y` (hence computes `Lf^*` without replacement). -/
theorem IsStrictlyPerfect.isKFlat_pullback (f : Y ⟶ X) {P : CochainComplex X.Modules ℤ}
    (hP : IsStrictlyPerfect X P) :
    let _ : MonoidalPreadditive Y.Modules := TauCeti.SheafOfModules.monoidalPreadditive Y.sheaf
    CochainComplex.IsKFlat (((Scheme.Modules.pullback f).mapHomologicalComplex (.up ℤ)).obj P) :=
  (hP.pullback f).isKFlat
end StrictlyPerfect
/-! ### Locally perfect complexes `Perf(X)` and their properties -/

section DerivedPerfectDef
variable (X : Scheme.{u}) [HasDerivedCategory.{w} X.Modules]
/-- The object property `Perf(X)` of locally perfect complexes in `DerivedCategory X.Modules`:
every point `x : X` admits an open neighborhood `U` on which `E|_U` is isomorphic in
`DerivedCategory U.toScheme.Modules` to the image of a strictly perfect complex on `U`. -/
def derivedPerfect : ObjectProperty (DerivedCategory X.Modules) :=
  fun E ↦ ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (P : CochainComplex U.toScheme.Modules ℤ),
    let _ : HasDerivedCategory U.toScheme.Modules := HasDerivedCategory.standard U.toScheme.Modules
    IsStrictlyPerfect U.toScheme P ∧
      Nonempty (((restrictFunctor U.ι).mapDerivedCategory.obj E) ≅ DerivedCategory.Q.obj P)

/-- Definitional unfolding of `Scheme.Modules.derivedPerfect`. -/
theorem derivedPerfect_def :
    derivedPerfect X =
      fun E ↦ ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (P : CochainComplex U.toScheme.Modules ℤ),
        let _ : HasDerivedCategory U.toScheme.Modules :=
          HasDerivedCategory.standard U.toScheme.Modules
        IsStrictlyPerfect U.toScheme P ∧
          Nonempty (((restrictFunctor U.ι).mapDerivedCategory.obj E) ≅ DerivedCategory.Q.obj P) :=
  rfl

/-- Characterization of `derivedPerfect X E`. -/
@[grind =]
theorem derivedPerfect_iff (E : DerivedCategory X.Modules) :
    derivedPerfect X E ↔
      ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (P : CochainComplex U.toScheme.Modules ℤ),
        let _ : HasDerivedCategory U.toScheme.Modules :=
          HasDerivedCategory.standard U.toScheme.Modules
        IsStrictlyPerfect U.toScheme P ∧
          Nonempty (((restrictFunctor U.ι).mapDerivedCategory.obj E) ≅ DerivedCategory.Q.obj P) :=
  Iff.rfl

private lemma transport_local_iso_Q {U : X.Opens}
    (i₁ : HasDerivedCategory.{w₁} U.toScheme.Modules)
    (i₂ : HasDerivedCategory.{w₂} U.toScheme.Modules)
    (E : DerivedCategory X.Modules) (P : CochainComplex U.toScheme.Modules ℤ)
    (he : Nonempty ((@Functor.mapDerivedCategory _ _ _ _ _ _ _ i₁
        (restrictFunctor U.ι) _ _ _).obj E ≅ (@DerivedCategory.Q _ _ _ i₁).obj P)) :
    Nonempty ((@Functor.mapDerivedCategory _ _ _ _ _ _ _ i₂
        (restrictFunctor U.ι) _ _ _).obj E ≅ (@DerivedCategory.Q _ _ _ i₂).obj P) := by
  obtain ⟨e⟩ := he
  let F := @Functor.mapDerivedCategory _ _ _ i₁ _ _ _ i₂ (𝟭 U.toScheme.Modules) _ _ _
  exact ⟨((@Functor.mapDerivedCategoryCompIso _ _ _ _ _ _ _ i₁ _ _ _ i₂ (restrictFunctor U.ι)
      _ _ _ (𝟭 U.toScheme.Modules) _ _ _ ≪≫
    @NatIso.mapDerivedCategory _ _ _ _ _ _ _ i₂ _ _ _ _ _ _ _ _
      (Functor.rightUnitor (restrictFunctor U.ι))).symm).app E ≪≫ F.mapIso e ≪≫
    (@Functor.mapDerivedCategoryFactors _ _ _ i₁ _ _ _ i₂ (𝟭 _) _ _ _).app P ≪≫
    (@DerivedCategory.Q _ _ _ i₂).mapIso ((Functor.mapHomologicalComplexIdIso _ _).app P)⟩

/-- Universe-polymorphic characterization of `derivedPerfect X E`. -/
theorem derivedPerfect_iff' [inst : ∀ U : X.Opens, HasDerivedCategory.{w'} U.toScheme.Modules]
    (E : DerivedCategory X.Modules) :
    derivedPerfect X E ↔
      ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (P : CochainComplex U.toScheme.Modules ℤ),
        IsStrictlyPerfect U.toScheme P ∧
          Nonempty (((restrictFunctor U.ι).mapDerivedCategory.obj E) ≅ DerivedCategory.Q.obj P) :=
  ⟨fun h x ↦ let ⟨U, hxU, P, hP, he⟩ := h x
     ⟨U, hxU, P, hP, transport_local_iso_Q X (HasDerivedCategory.standard _) (inst U) E P he⟩,
   fun h x ↦ let ⟨U, hxU, P, hP, he⟩ := h x
     ⟨U, hxU, P, hP, transport_local_iso_Q X (inst U) (HasDerivedCategory.standard _) E P he⟩⟩
end DerivedPerfectDef
section DerivedPerfectProperties
variable {X Y : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]
/-- Every strictly perfect complex `P` on `X` defines an object in `derivedPerfect X`. -/
theorem derivedPerfect_Q_obj {P : CochainComplex X.Modules ℤ} (hP : IsStrictlyPerfect X P) :
    derivedPerfect X (DerivedCategory.Q.obj P) := fun _ ↦
  let _ : HasDerivedCategory (⊤ : X.Opens).toScheme.Modules := HasDerivedCategory.standard _
  ⟨⊤, trivial, ((restrictFunctor (⊤ : X.Opens).ι).mapHomologicalComplex (.up ℤ)).obj P,
    hP.restrictFunctor _, ⟨(restrictFunctor (⊤ : X.Opens).ι).mapDerivedCategoryFactors.app P⟩⟩

/-- For any weak Serre class `W` on `X.Modules` containing all terms of a strictly perfect complex
`P`, `DerivedCategory.Q.obj P` lies in `DerivedCategory.cohomologicalBounded W`. -/
theorem cohomologicalBounded_Q_obj_of_isStrictlyPerfect
    (W : ObjectProperty X.Modules) [W.IsWeakSerreClass]
    {P : CochainComplex X.Modules ℤ} (hP : IsStrictlyPerfect X P) (hW : ∀ n : ℤ, W (P.X n)) :
    DerivedCategory.cohomologicalBounded W (DerivedCategory.Q.obj P) := by
  obtain ⟨a, b, _, _, _⟩ := hP
  refine ⟨(DerivedCategory.cohomological_Q_obj_iff W P).2 fun n ↦ ?_,
    ⟨a, (DerivedCategory.isGE_Q_obj_iff P a).2 inferInstance⟩,
    ⟨b, (DerivedCategory.isLE_Q_obj_iff P b).2 inferInstance⟩⟩
  let sc := P.sc n
  exact W.prop_of_iso (colimit.isoColimitCocone ⟨_, sc.homologyIsCokernel⟩)
    (W.prop_cokernel sc.toCycles (hW _) (W.prop_of_iso (limit.isoLimitCone ⟨_, sc.cyclesIsKernel⟩)
      (W.prop_kernel sc.g (hW _) (hW _))))

/-- Every strictly perfect complex `P` on `X` lies in `derivedQuasicoherentBounded X`. -/
theorem derivedQuasicoherentBounded_Q_obj_of_isStrictlyPerfect
    {P : CochainComplex X.Modules ℤ} (hP : IsStrictlyPerfect X P) :
    derivedQuasicoherentBounded X (DerivedCategory.Q.obj P) :=
  cohomologicalBounded_Q_obj_of_isStrictlyPerfect
    (SheafOfModules.isQuasicoherent X.ringCatSheaf) hP hP.isQuasicoherent_X

/-- Every locally perfect object `E ∈ Perf(X)` lies in `D_qc(X)` (`Perf(X) ≤ D_qc(X)`). -/
theorem derivedPerfect_le_derivedQuasicoherent : derivedPerfect X ≤ derivedQuasicoherent X := by
  intro E hE n; choose U hxU P hP he using hE
  have hcov : ⨆ x : X, U x = ⊤ := eq_top_iff.2 fun x _ ↦ Opens.mem_iSup.2 ⟨x, hxU x⟩
  refine (((DerivedCategory.homologyFunctor X.Modules n).obj E).isQuasicoherent_iff_of_iSup_eq_top
    U hcov).2 fun x ↦ ?_
  let _ : HasDerivedCategory (U x).toScheme.Modules := HasDerivedCategory.standard _
  let K := DerivedCategory.Q.objPreimage E; have eK := DerivedCategory.Q.objObjPreimageIso E
  obtain ⟨eP⟩ := he x; let F := restrictFunctor (U x).ι
  have eH : F.obj ((DerivedCategory.homologyFunctor X.Modules n).obj E) ≅
      (DerivedCategory.homologyFunctor (U x).toScheme.Modules n).obj
        (DerivedCategory.Q.obj (P x)) :=
    F.mapIso ((DerivedCategory.homologyFunctor X.Modules n).mapIso eK.symm ≪≫
        (DerivedCategory.homologyFunctorFactors X.Modules n).app K) ≪≫
      ((K.sc n).mapHomologyIso F).symm ≪≫
      ((DerivedCategory.homologyFunctorFactors (U x).toScheme.Modules n).app
        ((F.mapHomologicalComplex (.up ℤ)).obj K)).symm ≪≫
      (DerivedCategory.homologyFunctor _ n).mapIso
        ((F.mapDerivedCategoryFactors.app K).symm ≪≫ F.mapDerivedCategory.mapIso eK ≪≫ eP)
  exact (SheafOfModules.isQuasicoherent (U x).toScheme.ringCatSheaf).prop_of_iso eH.symm
    ((derivedQuasicoherentBounded_Q_obj_of_isStrictlyPerfect (hP x)).1 n)

/-- Every strictly perfect complex `P` on `X` lies in
`DerivedCategory.cohomologicalBounded (SheafOfModules.isFinitePresentation X.ringCatSheaf)`
whenever `isFinitePresentation` is a weak Serre class (automatic on locally Noetherian schemes). -/
theorem cohomologicalBounded_isFinitePresentation_Q_obj_of_isStrictlyPerfect
    [ObjectProperty.IsWeakSerreClass (C := X.Modules)
      (SheafOfModules.isFinitePresentation X.ringCatSheaf)]
    {P : CochainComplex X.Modules ℤ} (hP : IsStrictlyPerfect X P) :
    DerivedCategory.cohomologicalBounded (C := X.Modules)
      (SheafOfModules.isFinitePresentation X.ringCatSheaf) (DerivedCategory.Q.obj P) :=
  cohomologicalBounded_Q_obj_of_isStrictlyPerfect
    (SheafOfModules.isFinitePresentation X.ringCatSheaf) hP hP.isFinitePresentation_X

private theorem exists_strictlyPerfect_of_le {E : DerivedCategory X.Modules}
    {U V : X.Opens} (hVU : V ≤ U)
    [HasDerivedCategory U.toScheme.Modules] [HasDerivedCategory V.toScheme.Modules]
    {P : CochainComplex U.toScheme.Modules ℤ} (hP : IsStrictlyPerfect U.toScheme P)
    (e : ((restrictFunctor U.ι).mapDerivedCategory.obj E) ≅ DerivedCategory.Q.obj P) :
    ∃ Q : CochainComplex V.toScheme.Modules ℤ, IsStrictlyPerfect V.toScheme Q ∧
      Nonempty (((restrictFunctor V.ι).mapDerivedCategory.obj E) ≅ DerivedCategory.Q.obj Q) := by
  let inc : V.toScheme ⟶ U.toScheme := X.homOfLE hVU
  have ecomp := NatIso.mapDerivedCategory
      ((restrictFunctorCongr (X.homOfLE_ι hVU).symm) ≪≫ (restrictFunctorComp inc U.ι)) ≪≫
    (Functor.mapDerivedCategoryCompIso (restrictFunctor U.ι) (restrictFunctor inc)).symm
  exact ⟨((restrictFunctor inc).mapHomologicalComplex (.up ℤ)).obj P, hP.restrictFunctor inc,
    ⟨ecomp.app E ≪≫ (restrictFunctor inc).mapDerivedCategory.mapIso e ≪≫
      (restrictFunctor inc).mapDerivedCategoryFactors.app P⟩⟩

/-- Restriction along any open immersion `j : V ⟶ X` preserves `derivedPerfect`. -/
theorem derivedPerfect_restrictFunctor {V : Scheme.{u}} [HasDerivedCategory.{w'} V.Modules]
    (j : V ⟶ X) [IsOpenImmersion j] {E : DerivedCategory X.Modules} (hE : derivedPerfect X E) :
    derivedPerfect V ((restrictFunctor j).mapDerivedCategory.obj E) := by
  intro v; obtain ⟨U, hvU, P, hP, ⟨e⟩⟩ := hE (j v)
  let _ : HasDerivedCategory U.toScheme.Modules := HasDerivedCategory.standard _
  let W : V.Opens := j ⁻¹ᵁ U
  let _ : HasDerivedCategory W.toScheme.Modules := HasDerivedCategory.standard _
  let g : W.toScheme ⟶ U.toScheme := j.resLE U W le_rfl
  have : IsOpenImmersion g := by dsimp [g, Scheme.Hom.resLE]; infer_instance
  have ed := Functor.mapDerivedCategoryCompIso (restrictFunctor j) (restrictFunctor W.ι) ≪≫
    NatIso.mapDerivedCategory ((restrictFunctorComp W.ι j).symm ≪≫
      restrictFunctorCongr (j.resLE_comp_ι le_rfl).symm ≪≫ restrictFunctorComp g U.ι) ≪≫
    (Functor.mapDerivedCategoryCompIso _ _).symm
  exact ⟨W, hvU, ((restrictFunctor g).mapHomologicalComplex (.up ℤ)).obj P, hP.restrictFunctor g,
    ⟨ed.app E ≪≫ (restrictFunctor g).mapDerivedCategory.mapIso e ≪≫
      (restrictFunctor g).mapDerivedCategoryFactors.app P⟩⟩

/-- **Zariski open-cover locality of `Perf(X)`**: for `⨆ i, U i = ⊤`, `E ∈ Perf(X)` iff
`E|_{U_i} ∈ Perf(U_i)` for all `i`. -/
theorem derivedPerfect_iff_of_iSup_eq_top {ι : Sort*} (U : ι → X.Opens)
    [∀ i, HasDerivedCategory.{w'} (U i).toScheme.Modules] (hU : ⨆ i, U i = ⊤)
    (E : DerivedCategory X.Modules) :
    derivedPerfect X E ↔
      ∀ i, derivedPerfect (U i).toScheme
        ((restrictFunctor (U i).ι).mapDerivedCategory.obj E) := by
  refine ⟨fun hE i ↦ derivedPerfect_restrictFunctor (U i).ι hE, fun h x ↦ ?_⟩
  obtain ⟨i, hxi⟩ := Opens.mem_iSup.1 (hU.symm ▸ trivial : x ∈ ⨆ i, U i)
  obtain ⟨V, hxV, P, hP, ⟨e⟩⟩ := h i ⟨x, hxi⟩
  let _ : HasDerivedCategory V.toScheme.Modules := HasDerivedCategory.standard _
  let W : X.Opens := (U i).ι ''ᵁ V
  let _ : HasDerivedCategory W.toScheme.Modules := HasDerivedCategory.standard _
  let kinv : W.toScheme ⟶ V.toScheme := ((U i).ι.isoImage V).inv
  have hk_ι : kinv ≫ V.ι ≫ (U i).ι = W.ι := by rw [← Category.assoc]; exact (U i).ι.isoImage_inv_ι V
  have ed := NatIso.mapDerivedCategory (restrictFunctorCongr hk_ι.symm ≪≫
      restrictFunctorComp (kinv ≫ V.ι) (U i).ι ≪≫
      Functor.isoWhiskerLeft (restrictFunctor (U i).ι) (restrictFunctorComp kinv V.ι)) ≪≫
    (Functor.mapDerivedCategoryCompIso _ _).symm ≪≫
    Functor.isoWhiskerLeft _ (Functor.mapDerivedCategoryCompIso _ _).symm
  exact ⟨W, ⟨⟨x, hxi⟩, hxV, rfl⟩, ((restrictFunctor kinv).mapHomologicalComplex (.up ℤ)).obj P,
    hP.restrictFunctor kinv, ⟨ed.app E ≪≫ (restrictFunctor kinv).mapDerivedCategory.mapIso e ≪≫
      (restrictFunctor kinv).mapDerivedCategoryFactors.app P⟩⟩

/-- `derivedPerfect X` contains the zero object of `DerivedCategory X.Modules`. -/
instance instContainsZeroDerivedPerfect (X : Scheme.{u}) [HasDerivedCategory.{w} X.Modules] :
    (derivedPerfect X).ContainsZero where
  exists_zero := ⟨DerivedCategory.Q.obj 0, DerivedCategory.Q.map_isZero (isZero_zero _),
    derivedPerfect_Q_obj (isStrictlyPerfect_zero X)⟩

/-- Every shifted single complex of a finite locally free `𝒪_X`-module lies in `Perf(X)`. -/
theorem derivedPerfect_singleFunctor_obj (n : ℤ) {E : X.Modules} (hE : isFiniteLocallyFree X E) :
    derivedPerfect X ((DerivedCategory.singleFunctor X.Modules n).obj E) :=
  derivedPerfect_Q_obj (isStrictlyPerfect_single n hE)

/-- `derivedPerfect X` is closed under isomorphisms in `DerivedCategory X.Modules`. -/
instance instIsClosedUnderIsomorphismsDerivedPerfect (X : Scheme.{u})
    [HasDerivedCategory.{w} X.Modules] : (derivedPerfect X).IsClosedUnderIsomorphisms where
  of_iso e hE x := by
    obtain ⟨U, hxU, P, hP, ⟨eU⟩⟩ := hE x
    let _ : HasDerivedCategory U.toScheme.Modules := HasDerivedCategory.standard _
    exact ⟨U, hxU, P, hP, ⟨(restrictFunctor U.ι).mapDerivedCategory.mapIso e.symm ≪≫ eU⟩⟩

/-- `derivedPerfect X` is stable under all integer shifts `⟦k⟧` (`k : ℤ`). -/
instance instIsStableUnderShiftDerivedPerfect (X : Scheme.{u}) [HasDerivedCategory.{w} X.Modules] :
    (derivedPerfect X).IsStableUnderShift ℤ where
  isStableUnderShiftBy k :=
    { le_shift := fun E hE x ↦ by
        obtain ⟨U, hxU, P, hP, ⟨eU⟩⟩ := hE x
        let _ : HasDerivedCategory U.toScheme.Modules := HasDerivedCategory.standard _
        exact ⟨U, hxU, P⟦k⟧, hP.shift k,
          ⟨((restrictFunctor U.ι).mapDerivedCategory.commShiftIso k).app E ≪≫
            (shiftFunctor _ k).mapIso eU ≪≫ (DerivedCategory.Q.commShiftIso k).symm.app P⟩⟩ }

/-- Shift invariance of `derivedPerfect X`: `E⟦k⟧ ∈ Perf(X) ↔ E ∈ Perf(X)`. -/
@[grind =]
theorem derivedPerfect_shift_iff (E : DerivedCategory X.Modules) (k : ℤ) :
    derivedPerfect X (E⟦k⟧) ↔ derivedPerfect X E :=
  (derivedPerfect X).prop_shift_iff_of_isStableUnderShift E k

private noncomputable def additiveMapBiprod {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive]
    (A B : C) [HasBinaryBiproduct A B] [HasBinaryBiproduct (F.obj A) (F.obj B)] :
    F.obj (A ⊞ B) ≅ F.obj A ⊞ F.obj B where
  hom := biprod.lift (F.map biprod.fst) (F.map biprod.snd)
  inv := biprod.desc (F.map biprod.inl) (F.map biprod.inr)
  hom_inv_id := by
    rw [biprod.lift_desc, ← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]
  inv_hom_id := by
    apply biprod.hom_ext <;> apply biprod.hom_ext' <;> simp [← F.map_comp, F.map_zero]

/-- `derivedPerfect X` is closed under finite binary biproducts. -/
theorem derivedPerfect_biprod {E F : DerivedCategory X.Modules}
    (hE : derivedPerfect X E) (hF : derivedPerfect X F) : derivedPerfect X (E ⊞ F) := by
  intro x; obtain ⟨U₁, hx₁, P₁, hP₁, ⟨e₁⟩⟩ := hE x; obtain ⟨U₂, hx₂, P₂, hP₂, ⟨e₂⟩⟩ := hF x
  let _ : HasDerivedCategory U₁.toScheme.Modules := HasDerivedCategory.standard _
  let _ : HasDerivedCategory U₂.toScheme.Modules := HasDerivedCategory.standard _
  let W : X.Opens := U₁ ⊓ U₂
  let _ : HasDerivedCategory W.toScheme.Modules := HasDerivedCategory.standard _
  obtain ⟨Q₁, hQ₁, ⟨eW₁⟩⟩ := exists_strictlyPerfect_of_le (V := W) inf_le_left hP₁ e₁
  obtain ⟨Q₂, hQ₂, ⟨eW₂⟩⟩ := exists_strictlyPerfect_of_le (V := W) inf_le_right hP₂ e₂
  exact ⟨W, ⟨hx₁, hx₂⟩, Q₁ ⊞ Q₂, hQ₁.biprod hQ₂,
    ⟨additiveMapBiprod (restrictFunctor W.ι).mapDerivedCategory E F ≪≫
      biprod.mapIso eW₁ eW₂ ≪≫ (additiveMapBiprod DerivedCategory.Q Q₁ Q₂).symm⟩⟩

/-- Closure of `derivedPerfect X` under the third vertex of a distinguished triangle whenever the
connecting morphism lifts locally to a morphism of strictly perfect complexes on an open cover. -/
theorem derivedPerfect_of_distTriang_of_iSup_eq_top {ι : Sort*} (U : ι → X.Opens)
    (hU : ⨆ i, U i = ⊤) {T : Triangle (DerivedCategory X.Modules)}
    (hT : T ∈ distTriang (DerivedCategory X.Modules))
    (hloc : ∀ i, ∃ (P Q : CochainComplex (U i).toScheme.Modules ℤ) (φ : P ⟶ Q),
      let _ : HasDerivedCategory (U i).toScheme.Modules :=
        HasDerivedCategory.standard (U i).toScheme.Modules
      IsStrictlyPerfect (U i).toScheme P ∧ IsStrictlyPerfect (U i).toScheme Q ∧
      ∃ (e₁ : ((restrictFunctor (U i).ι).mapDerivedCategory.obj T.obj₁) ≅ DerivedCategory.Q.obj P)
        (e₂ : ((restrictFunctor (U i).ι).mapDerivedCategory.obj T.obj₂) ≅ DerivedCategory.Q.obj Q),
        ((restrictFunctor (U i).ι).mapDerivedCategory.map T.mor₁) ≫ e₂.hom =
          e₁.hom ≫ DerivedCategory.Q.map φ) :
    derivedPerfect X T.obj₃ := by
  let _ (i : ι) : HasDerivedCategory (U i).toScheme.Modules := HasDerivedCategory.standard _
  refine (derivedPerfect_iff_of_iSup_eq_top U hU T.obj₃).2 fun i ↦ ?_
  obtain ⟨P, Q, φ, hP, hQ, e₁, e₂, hcomm⟩ := hloc i
  let eT := isoTriangleOfIso₁₂ _ _
    ((restrictFunctor (U i).ι).mapDerivedCategory.map_distinguished T hT)
    (DerivedCategory.mappingCone_triangle_distinguished φ) e₁ e₂ hcomm
  exact (derivedPerfect (U i).toScheme).prop_of_iso (Triangle.π₃.mapIso eT).symm
    (derivedPerfect_Q_obj (hP.mappingCone φ hQ))

/-- Closure of `derivedPerfect X` under retracts whenever `E|_{U_i} ≅ Q(P)` with `P` a retract of
a strictly perfect complex `Q` on each chart `U_i` of an open cover. -/
theorem derivedPerfect_of_retract_of_iSup_eq_top {ι : Sort*} (U : ι → X.Opens)
    (hU : ⨆ i, U i = ⊤) {E : DerivedCategory X.Modules}
    (hloc : ∀ i, ∃ (P Q : CochainComplex (U i).toScheme.Modules ℤ),
      let _ : HasDerivedCategory (U i).toScheme.Modules :=
        HasDerivedCategory.standard (U i).toScheme.Modules
      IsStrictlyPerfect (U i).toScheme Q ∧ Nonempty (Retract P Q) ∧
        Nonempty (((restrictFunctor (U i).ι).mapDerivedCategory.obj E) ≅ DerivedCategory.Q.obj P)) :
    derivedPerfect X E := by
  let _ (i : ι) : HasDerivedCategory (U i).toScheme.Modules := HasDerivedCategory.standard _
  refine (derivedPerfect_iff_of_iSup_eq_top U hU E).2 fun i ↦ ?_
  obtain ⟨P, Q, hQ, ⟨r⟩, ⟨eE⟩⟩ := hloc i
  exact (derivedPerfect (U i).toScheme).prop_of_iso eE.symm (derivedPerfect_Q_obj (hQ.of_retract r))

/-- **Flat pullback stability of `Perf`**: for any flat morphism `f : Y ⟶ X`, exact derived
pullback `(Scheme.Modules.pullback f).mapDerivedCategory` maps `derivedPerfect X` into
`derivedPerfect Y`. -/
theorem derivedPerfect_pullback_of_flat [HasDerivedCategory.{w'} Y.Modules]
    (f : Y ⟶ X) [Flat f] {E : DerivedCategory X.Modules} (hE : derivedPerfect X E) :
    derivedPerfect Y ((Scheme.Modules.pullback f).mapDerivedCategory.obj E) := by
  intro y; obtain ⟨U, hyU, P, hP, ⟨e⟩⟩ := hE (f y)
  let _ : HasDerivedCategory U.toScheme.Modules := HasDerivedCategory.standard _
  let W : Y.Opens := f ⁻¹ᵁ U
  let _ : HasDerivedCategory W.toScheme.Modules := HasDerivedCategory.standard _
  let g : W.toScheme ⟶ U.toScheme := f.resLE U W le_rfl
  have ed := Functor.mapDerivedCategoryCompIso (Scheme.Modules.pullback f) (restrictFunctor W.ι) ≪≫
    NatIso.mapDerivedCategory (restrictPullbackIso f U W le_rfl) ≪≫
    (Functor.mapDerivedCategoryCompIso _ _).symm
  exact ⟨W, hyU, ((Scheme.Modules.pullback g).mapHomologicalComplex (.up ℤ)).obj P, hP.pullback g,
    ⟨ed.app E ≪≫ (Scheme.Modules.pullback g).mapDerivedCategory.mapIso e ≪≫
      (Scheme.Modules.pullback g).mapDerivedCategoryFactors.app P⟩⟩
end DerivedPerfectProperties
/-! ### Non-trivial positive and negative witnesses on `Spec ℤ` -/

section SpecIntWitnesses
/-- The structure sheaf `𝒪_{Spec ℤ}` placed in degree `0` belongs to `derivedPerfect (Spec ℤ)`. -/
theorem derivedPerfect_specInt_unit_single [HasDerivedCategory.{w} (Spec (.of ℤ)).Modules] :
    derivedPerfect (Spec (.of ℤ))
      ((DerivedCategory.singleFunctor (Spec (.of ℤ)).Modules 0).obj
        (SheafOfModules.unit (Spec (.of ℤ)).ringCatSheaf)) :=
  derivedPerfect_singleFunctor_obj 0 (isFiniteLocallyFree (Spec (.of ℤ))).prop_unit

/-- The structure sheaf `𝒪_{Spec ℤ}` placed in degree `0` is nonzero in
`DerivedCategory (Spec ℤ).Modules`. -/
theorem not_isZero_specInt_unit_single [HasDerivedCategory.{w} (Spec (.of ℤ)).Modules] :
    ¬ IsZero ((DerivedCategory.singleFunctor (Spec (.of ℤ)).Modules 0).obj
        (SheafOfModules.unit (Spec (.of ℤ)).ringCatSheaf)) := by
  intro hz
  have hH0 : IsZero (SheafOfModules.unit (Spec (.of ℤ)).ringCatSheaf) :=
    ((DerivedCategory.homologyFunctor (Spec (.of ℤ)).Modules 0).map_isZero hz).of_iso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _).symm
  let ΓF := moduleSpecΓFunctor (R := CommRingCat.of ℤ)
  have := (tilde.adjunction (R := CommRingCat.of ℤ)).isRightAdjoint
  have := ΓF.additive_of_preserves_binary_products
  have hsub := (ModuleCat.isZero_iff_subsingleton).1 (ΓF.map_isZero hH0)
  have h01 := congrArg (Scheme.ΓSpecIso (.of ℤ)).hom.hom
    (hsub.elim (1 : Γ(Spec (.of ℤ), ⊤)) (0 : Γ(Spec (.of ℤ), ⊤)))
  exact one_ne_zero (by simpa only [map_one, map_zero] using h01)

private theorem not_isFinitePresentation_restrict_tilde_rat (U : (Spec (.of ℤ)).Opens)
    (hp₂ : (⟨Ideal.span {(2 : ℤ)}, instIsPrimeSpanTwoInt⟩ : Spec (.of ℤ)) ∈ U) :
    ¬ ((tilde (ModuleCat.of ℤ ℚ)).restrict U.ι).IsFinitePresentation := by
  intro hfpU; let X := Spec (.of ℤ); let p₂ : X := ⟨Ideal.span {(2 : ℤ)}, instIsPrimeSpanTwoInt⟩
  obtain ⟨V, hV, hp₂V, hVU⟩ := exists_isAffineOpen_mem_and_subset hp₂
  have : IsAffine V.toScheme := hV
  let QMod : ModuleCat (CommRingCat.of ℤ) := ModuleCat.of (CommRingCat.of ℤ) ℚ
  let M : X.Modules := tilde QMod
  have : IsOpenImmersion (X.homOfLE hVU) :=
    have : IsOpenImmersion (X.homOfLE hVU ≫ U.ι) := by rw [X.homOfLE_ι hVU]; infer_instance
    IsOpenImmersion.of_comp _ U.ι
  have hfpV : (M.restrict V.ι).IsFinitePresentation := by
    have := hfpU
    have hUV : ((M.restrict U.ι).restrict (X.homOfLE hVU)).IsFinitePresentation := inferInstance
    exact (SheafOfModules.isFinitePresentation V.toScheme.ringCatSheaf).prop_of_iso
      (((restrictFunctorComp (X.homOfLE hVU) U.ι).app M).symm ≪≫
        (restrictFunctorCongr (X.homOfLE_ι hVU)).app M) hUV
  have : Module.Finite Γ(V.toScheme, ⊤) Γ(M.restrict V.ι, ⊤) := by
    have := Scheme.Modules.finitePresentation_globalSections_of_isAffine (M.restrict V.ι)
    infer_instance
  let xV : (⊤ : V.toScheme.Opens) := ⟨⟨p₂, hp₂V⟩, trivial⟩
  let _ := V.toScheme.presheaf.algebra_section_stalk xV
  let _ := Scheme.Modules.moduleSectionStalk (M.restrict V.ι) xV
  let _ := Scheme.Modules.isScalarTower_sectionStalk (M.restrict V.ι) xV
  have := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation (M.restrict V.ι)
  have : Module.Finite (V.toScheme.presheaf.stalk xV.1) ((M.restrict V.ι).presheaf.stalk xV.1) :=
    Module.Finite.equiv ((M.restrict V.ι).isBaseChange_germₗ xV (isAffineOpen_top _)).equiv
  have h2_mem : (2 : V.toScheme.presheaf.stalk xV.1) ∈
      IsLocalRing.maximalIdeal (V.toScheme.presheaf.stalk xV.1) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]; intro hu
    have hmap : (V.ι.stalkMap xV.1).hom (2 : X.presheaf.stalk (V.ι xV.1)) = 2 := map_ofNat _ 2
    have huX : IsUnit (2 : X.presheaf.stalk p₂) :=
      (isUnit_map_iff (V.ι.stalkMap xV.1).hom 2).1 (hmap.symm ▸ hu)
    let p₂' : PrimeSpectrum ℤ := ⟨Ideal.span {(2 : ℤ)}, instIsPrimeSpanTwoInt⟩
    let eS := StructureSheaf.stalkIso ℤ p₂'
    have h1 : IsUnit (eS.symm (2 : _)) := huX.map eS.symm.toRingHom
    have h2 : eS.symm (2 : _) = algebraMap ℤ (Localization.AtPrime p₂'.asIdeal) 2 := by
      simp only [map_ofNat]
    exact (IsLocalRing.mem_maximalIdeal _).1
      ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ p₂'.asIdeal 2).2 (Ideal.subset_span rfl))
      (h2 ▸ h1)
  let xX : (⊤ : X.Opens) := ⟨V.ι xV.1, trivial⟩
  let _ := X.presheaf.algebra_section_stalk xX
  let _ := Scheme.Modules.moduleSectionStalk M xX
  let _ := Scheme.Modules.isScalarTower_sectionStalk M xX
  let S := ((isAffineOpen_top X).primeIdealOf xX).asIdeal.primeCompl
  have : IsLocalizedModule S (M.germₗ xX) := M.isLocalizedModule_germₗ xX (isAffineOpen_top X)
  let eΓ := (tilde.toTildeΓNatIso (R := CommRingCat.of ℤ)).app QMod
  let eRst := (restrictStalkNatIso V.ι xV.1).app M
  have hmul2_surj : Function.Surjective
      (fun s : (M.restrict V.ι).presheaf.stalk xV.1 ↦
        (2 : V.toScheme.presheaf.stalk xV.1) • s) := fun s ↦ by
    obtain ⟨⟨m, a⟩, hma⟩ :=
      IsLocalizedModule.mk'_surjective S (M.germₗ xX) (eRst.hom s : M.presheaf.stalk xX.1)
    let q : ℚ := eΓ.inv.hom m; let m' : Γ(M, ⊤) := eΓ.hom ((2⁻¹ : ℚ) * q)
    have hm : m' + m' = m := by
      have hq : (2⁻¹ : ℚ) * q + (2⁻¹ : ℚ) * q = q := by ring
      exact ((map_add eΓ.hom.hom _ _).symm.trans (congrArg eΓ.hom hq)).trans
        (ConcreteCategory.congr_hom eΓ.inv_hom_id m)
    let uX : M.presheaf.stalk xX.1 := IsLocalizedModule.mk' (M.germₗ xX) m' a
    have hma' : IsLocalizedModule.mk' (M.germₗ xX) m a = (eRst.hom s : M.presheaf.stalk xX.1) := hma
    have haddX : uX + uX = (eRst.hom s : M.presheaf.stalk xX.1) := by
      rw [← IsLocalizedModule.mk'_add, hm, hma']
    let tV : (M.restrict V.ι).presheaf.stalk xV.1 := eRst.inv uX
    refine ⟨tV, ?_⟩; dsimp only
    rw [show (2 : V.toScheme.presheaf.stalk xV.1) = 1 + 1 from one_add_one_eq_two.symm,
      add_smul, one_smul]
    exact ((map_add eRst.inv.hom uX uX).symm.trans (congrArg eRst.inv haddX)).trans
      (ConcreteCategory.congr_hom eRst.hom_inv_id s)
  have hle : (⊤ : Submodule (V.toScheme.presheaf.stalk xV.1)
      ((M.restrict V.ι).presheaf.stalk xV.1)) ≤
      IsLocalRing.maximalIdeal (V.toScheme.presheaf.stalk xV.1) • ⊤ := fun s _ ↦
    let ⟨_, ht⟩ := hmul2_surj s; ht ▸ Submodule.smul_mem_smul h2_mem Submodule.mem_top
  obtain ⟨r, hr, hrm⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (IsLocalRing.maximalIdeal _) (⊤ : Submodule _ ((M.restrict V.ι).presheaf.stalk xV.1))
    (Module.Finite.fg_top (R := V.toScheme.presheaf.stalk xV.1)) hle
  obtain ⟨u, rfl⟩ : IsUnit r := by
    have h1r : 1 - r ∈ nonunits (V.toScheme.presheaf.stalk xV.1) :=
      (IsLocalRing.mem_maximalIdeal _).1 (by simpa only [neg_sub] using Submodule.neg_mem _ hr)
    simpa only [sub_sub_cancel] using IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (1 - r) h1r
  have hstalk0 : ∀ s : (M.restrict V.ι).presheaf.stalk xV.1, s = 0 := fun s ↦ by
    simpa only [Units.smul_def, smul_smul, Units.inv_mul, one_smul, smul_zero] using
      congrArg (fun a ↦ (u⁻¹ : (V.toScheme.presheaf.stalk xV.1)ˣ) • a) (hrm s trivial)
  have hMstalk0 : ∀ s : M.presheaf.stalk xX.1, s = 0 := fun s ↦
    (ConcreteCategory.congr_hom eRst.inv_hom_id s).symm.trans
      ((congrArg eRst.hom (hstalk0 (eRst.inv s))).trans (map_zero eRst.hom.hom))
  let q1 : Γ(M, ⊤) := eΓ.hom (1 : ℚ)
  obtain ⟨⟨c, hc⟩, hc0⟩ :=
    (IsLocalizedModule.eq_zero_iff S (M.germₗ xX)).1 (hMstalk0 (M.germₗ xX q1))
  have hc_ne : (c : Γ(X, ⊤)) ≠ 0 := fun hc0' ↦ hc (by rw [hc0']; exact Ideal.zero_mem _)
  let eR := Scheme.ΓSpecIso (.of ℤ); let n : ℤ := eR.hom.hom c
  have hc_eq : eR.inv.hom n = c := ConcreteCategory.congr_hom eR.hom_inv_id c
  have hn_ne : n ≠ 0 := fun h0 ↦ hc_ne (by rw [← hc_eq, h0, map_zero])
  have h1 : n • q1 = 0 := by
    have hcast : (n : Γ(X, ⊤)) = c := by simpa [map_intCast] using hc_eq
    rw [← one_smul Γ(X, ⊤) q1, ← smul_assoc, zsmul_one, hcast]; exact hc0
  let fZ : Γ(M, ⊤) →+ ℚ := eΓ.inv.hom.toAddMonoidHom
  have h2 : n • (1 : ℚ) = 0 := by
    have h := congrArg fZ h1; rw [map_zsmul, map_zero] at h
    have hid : fZ q1 = (1 : ℚ) := ConcreteCategory.congr_hom eΓ.hom_inv_id (1 : ℚ)
    rwa [hid] at h
  exact hn_ne (Int.cast_eq_zero.1 (by simp only [zsmul_eq_mul, mul_one] at h2; exact h2))

/-- `ℚ~[0]` is NOT locally perfect on `Spec ℤ`. -/
theorem not_derivedPerfect_specInt_rat_single [HasDerivedCategory.{w} (Spec (.of ℤ)).Modules] :
    ¬ derivedPerfect (Spec (.of ℤ))
      ((DerivedCategory.singleFunctor (Spec (.of ℤ)).Modules 0).obj
        (tilde (ModuleCat.of ℤ ℚ))) := by
  intro hperf; obtain ⟨U, hp₂, P, hP, ⟨e⟩⟩ :=
    hperf (⟨Ideal.span {(2 : ℤ)}, instIsPrimeSpanTwoInt⟩ : Spec (.of ℤ))
  let _ : HasDerivedCategory U.toScheme.Modules := HasDerivedCategory.standard _
  have : IsLocallyNoetherian U.toScheme := isLocallyNoetherian_of_isOpenImmersion U.ι
  let FP : ObjectProperty U.toScheme.Modules :=
    SheafOfModules.isFinitePresentation U.toScheme.ringCatSheaf
  have hfpRestr := (DerivedCategory.cohomological (C := U.toScheme.Modules) FP).prop_of_iso
    (e.symm ≪≫ ((restrictFunctor U.ι).mapDerivedCategorySingleFunctor 0).app _)
    (cohomologicalBounded_isFinitePresentation_Q_obj_of_isStrictlyPerfect hP).1
  exact not_isFinitePresentation_restrict_tilde_rat U hp₂
    ((DerivedCategory.cohomological_singleFunctor_obj_iff (C := U.toScheme.Modules) FP 0 _).1
      hfpRestr)

/-- `ℚ~[0]` is nonzero in `DerivedCategory (Spec ℤ).Modules`. -/
theorem not_isZero_specInt_rat_single [HasDerivedCategory.{w} (Spec (.of ℤ)).Modules] :
    ¬ IsZero ((DerivedCategory.singleFunctor (Spec (.of ℤ)).Modules 0).obj
        (tilde (ModuleCat.of ℤ ℚ))) := by
  intro hz
  let QMod : ModuleCat (CommRingCat.of ℤ) := ModuleCat.of (CommRingCat.of ℤ) ℚ
  have hH0 : IsZero (tilde QMod) :=
    ((DerivedCategory.homologyFunctor (Spec (.of ℤ)).Modules 0).map_isZero hz).of_iso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _).symm
  have := (tilde.adjunction (R := CommRingCat.of ℤ)).isRightAdjoint
  have := (moduleSpecΓFunctor (R := CommRingCat.of ℤ)).additive_of_preserves_binary_products
  have hQ0 : IsZero QMod :=
    ((moduleSpecΓFunctor (R := CommRingCat.of ℤ)).map_isZero hH0).of_iso
      ((tilde.toTildeΓNatIso (R := CommRingCat.of ℤ)).app QMod)
  exact one_ne_zero (((ModuleCat.isZero_iff_subsingleton).1 hQ0).elim (1 : ℚ) 0)

/-- **Non-triviality and separation witness for `Perf(Spec ℤ)`**: `DerivedCategory (Spec ℤ).Modules`
contains both a nonzero locally perfect object (`𝒪_{Spec ℤ}[0]`) and a nonzero non-perfect object
(`ℚ~[0]`). -/
theorem derivedPerfect_specInt_nontrivial_witness [HasDerivedCategory.{w} (Spec (.of ℤ)).Modules] :
    (∃ E : DerivedCategory (Spec (.of ℤ)).Modules, ¬ IsZero E ∧ derivedPerfect (Spec (.of ℤ)) E) ∧
    (∃ F : DerivedCategory (Spec (.of ℤ)).Modules,
      ¬ IsZero F ∧ ¬ derivedPerfect (Spec (.of ℤ)) F) :=
  ⟨⟨_, not_isZero_specInt_unit_single, derivedPerfect_specInt_unit_single⟩,
   ⟨_, not_isZero_specInt_rat_single, not_derivedPerfect_specInt_rat_single⟩⟩
end SpecIntWitnesses
end AlgebraicGeometry.Scheme.Modules
