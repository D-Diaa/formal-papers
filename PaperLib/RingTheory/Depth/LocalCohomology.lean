module

public import PaperLib.RingTheory.Depth.Grade
public import TauCeti.Algebra.Homology.Ext.ProjectiveResolution
public import TauCeti.Algebra.Homology.LinearYoneda
public import TauCeti.RingTheory.Depth.LocalCohomology

import PaperLib.RingTheory.Depth.Exact
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
import TauCeti.Algebra.Homology.Ext.LeftDerived
import TauCeti.Algebra.Module.Torsion.QuotientLinearMap
import TauCeti.RingTheory.Depth.WeaklyRegular

/-!
# Ideal-Power Torsion, Covariant Long Exact Sequence, and Grothendieck's Theorem
Develops ideal-power torsion (`Ideal.powerTorsion`), zeroth cohomology and the covariant long exact
sequence of `localCohomology` over arbitrary commutative rings, and Grothendieck's vanishing and
nonvanishing characterization of `Ideal.depth` and `IsLocalRing.depth` over Noetherian rings.

## Main declarations
- `Ideal.powerTorsion`, `Ideal.powerTorsionFunctor`, `localCohomology.zeroObjLinearEquiv`
- `localCohomology.exists_pow_smul_eq_zero`, `localCohomology.powerTorsion_obj_eq_top`
- `localCohomology.objIsoColimit`, `localCohomology.ιLocalCohomology`,
  `localCohomology.ιLocalCohomology_objIsoColimit_hom`, `localCohomology.evalMapNatTrans`,
  `localCohomology.ιLocalCohomology_naturality`, `localCohomology.homComplexFunctor`,
  `localCohomology.instAdditiveHomComplexFunctor`, `localCohomology.homComplexFunctorMap`,
  `localCohomology.isoExt_hom_naturality_left`, `localCohomology.isoExt_hom_naturality_right`
- `localCohomology.δ`, `localCohomology.δ_naturality`, `localCohomology.mono_map_f_zero`,
  `localCohomology.exact_map_f_map_g`, `localCohomology.exact_map_g_δ`,
  `localCohomology.exact_δ_map_f`
- `localCohomology.nontrivial_obj_of_depth_eq`, `Ideal.depth_eq_natCast_iff_localCohomology`,
  `Ideal.depth_eq_top_localCohomology_tfae`, `Ideal.depth_eq_sSup_localCohomology`
-/

public section
universe u
open CategoryTheory Limits Opposite IsLocalRing
namespace Ideal
section PowerTorsion
variable {R : Type*} [CommSemiring R]
/-- The `I`-power torsion submodule `Γ_I(M) = ⋃ n : ℕ, (0 :_M I ^ n)` over `[CommSemiring R]`. -/
@[expose]
def powerTorsion (I : Ideal R) (M : Type*) [AddCommMonoid M] [Module R M] : Submodule R M :=
  ⨆ n : ℕ, Submodule.torsionBySet R M ↑(I ^ n)

/-- Equational unfolding of `Ideal.powerTorsion`. -/
theorem powerTorsion_def (I : Ideal R) (M : Type*) [AddCommMonoid M] [Module R M] :
    I.powerTorsion M = ⨆ n : ℕ, Submodule.torsionBySet R M ↑(I ^ n) := rfl

/-- For every `n : ℕ`, `Submodule.torsionBySet R M ↑(I ^ n) ≤ I.powerTorsion M`. -/
theorem torsionBySet_pow_le_powerTorsion (I : Ideal R) (M : Type*) [AddCommMonoid M] [Module R M]
    (n : ℕ) : Submodule.torsionBySet R M ↑(I ^ n) ≤ I.powerTorsion M :=
  le_iSup (fun k : ℕ ↦ Submodule.torsionBySet R M ↑(I ^ k)) n

/-- The `I`-torsion submodule `Submodule.torsionBySet R M I` is contained in `I.powerTorsion M`. -/
theorem torsionBySet_le_powerTorsion (I : Ideal R) (M : Type*) [AddCommMonoid M] [Module R M] :
    Submodule.torsionBySet R M I ≤ I.powerTorsion M := by
  simpa only [pow_one] using I.torsionBySet_pow_le_powerTorsion M 1

/-- Membership in `I.powerTorsion M` holds iff membership in `Submodule.torsionBySet R M ↑(I ^ n)`
for some `n : ℕ`. -/
theorem mem_powerTorsion_iff_mem_torsionBySet {I : Ideal R} {M : Type*} [AddCommMonoid M]
    [Module R M] {m : M} :
    m ∈ I.powerTorsion M ↔ ∃ n : ℕ, m ∈ Submodule.torsionBySet R M ↑(I ^ n) := by
  have hmono : Monotone fun n : ℕ ↦ Submodule.torsionBySet R M ↑(I ^ n) :=
    fun _ _ hij ↦ Submodule.torsionBySet_le_torsionBySet_of_subset (Ideal.pow_le_pow_right hij)
  exact Submodule.mem_iSup_of_directed _ hmono.directed_le

/-- An element `m : M` lies in `I.powerTorsion M` iff `I ^ n` annihilates `m` for some `n : ℕ`. -/
@[grind =]
theorem mem_powerTorsion_iff {I : Ideal R} {M : Type*} [AddCommMonoid M] [Module R M] {m : M} :
    m ∈ I.powerTorsion M ↔ ∃ n : ℕ, ∀ a ∈ I ^ n, a • m = 0 := by
  rw [mem_powerTorsion_iff_mem_torsionBySet]; exact exists_congr fun _ ↦ by
    simp only [Submodule.mem_torsionBySet_iff, Subtype.forall, SetLike.mem_coe]

/-- With respect to the unit ideal `⊤`, `powerTorsion` is `⊥`. -/
@[simp]
theorem powerTorsion_top (M : Type*) [AddCommMonoid M] [Module R M] :
    (⊤ : Ideal R).powerTorsion M = ⊥ := by
  rw [eq_bot_iff]; intro m hm; obtain ⟨n, hn⟩ := mem_powerTorsion_iff.mp hm
  rw [Submodule.mem_bot, ← one_smul R m]
  exact hn 1 (by simpa only [one_pow] using Ideal.pow_mem_pow (Submodule.mem_top : (1 : R) ∈ ⊤) n)

/-- With respect to the zero ideal `⊥`, `powerTorsion` is `⊤`. -/
@[simp]
theorem powerTorsion_bot (M : Type*) [AddCommMonoid M] [Module R M] :
    (⊥ : Ideal R).powerTorsion M = ⊤ := by
  rw [eq_top_iff]; intro m _; refine mem_powerTorsion_iff.mpr ⟨1, fun a ha ↦ ?_⟩
  rw [pow_one, Ideal.mem_bot] at ha; rw [ha, zero_smul]

/-- For any nonzero exponent `k ≠ 0`, `(I ^ k).powerTorsion M = I.powerTorsion M`. -/
@[simp]
theorem powerTorsion_pow (I : Ideal R) (M : Type*) [AddCommMonoid M] [Module R M] {k : ℕ}
    (hk : k ≠ 0) : (I ^ k).powerTorsion M = I.powerTorsion M := by
  ext m; simp only [mem_powerTorsion_iff]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨k * n, fun a ha ↦ hn a (by rwa [pow_mul] at ha)⟩,
    fun ⟨n, hn⟩ ↦ ⟨n, fun a ha ↦ hn a ?_⟩⟩
  rw [← pow_mul] at ha
  exact Ideal.pow_le_pow_right (Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hk)) ha

/-- Ideal-power torsion is antitone in the ideal: `I ≤ J → J.powerTorsion M ≤ I.powerTorsion M`. -/
theorem powerTorsion_le_powerTorsion_of_le {I J : Ideal R} (h : I ≤ J) (M : Type*)
    [AddCommMonoid M] [Module R M] : J.powerTorsion M ≤ I.powerTorsion M := by
  intro m hm; obtain ⟨n, hn⟩ := mem_powerTorsion_iff.mp hm
  exact mem_powerTorsion_iff.mpr ⟨n, fun a ha ↦ hn a (Ideal.pow_right_mono h n ha)⟩

/-- `I ↦ I.powerTorsion M` is `Antitone` on `Ideal R`. -/
theorem powerTorsion_anti (M : Type*) [AddCommMonoid M] [Module R M] :
    Antitone fun I : Ideal R ↦ I.powerTorsion M :=
  fun _ _ h ↦ powerTorsion_le_powerTorsion_of_le h M

/-- Any `R`-linear map `f : M →ₗ[R] N` sends `I.powerTorsion M` into `I.powerTorsion N`. -/
theorem map_powerTorsion_le (I : Ideal R) {M N : Type*} [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (f : M →ₗ[R] N) :
    (I.powerTorsion M).map f ≤ I.powerTorsion N := by
  rintro _ ⟨m, hm, rfl⟩; obtain ⟨n, hn⟩ := mem_powerTorsion_iff.mp hm
  exact mem_powerTorsion_iff.mpr ⟨n, fun a ha ↦ by rw [← map_smul, hn a ha, map_zero]⟩
end PowerTorsion
section Functor
variable {R : Type u} [CommRing R] (I : Ideal R)
/-- The covariant endofunctor `M ↦ Γ_I(M)` on `ModuleCat.{u} R`. -/
@[expose]
def powerTorsionFunctor : ModuleCat.{u} R ⥤ ModuleCat.{u} R where
  obj M := ModuleCat.of R (I.powerTorsion M)
  map f := ModuleCat.ofHom <| f.hom.restrict fun _ hx ↦
    I.map_powerTorsion_le f.hom (Submodule.mem_map_of_mem hx)
  map_id _ := by ext ⟨x, hx⟩; rfl
  map_comp _ _ := by ext ⟨x, hx⟩; rfl

/-- Equational unfolding of `Ideal.powerTorsionFunctor`. -/
theorem powerTorsionFunctor_def : I.powerTorsionFunctor =
    { obj := fun M ↦ ModuleCat.of R (I.powerTorsion M)
      map := fun f ↦ ModuleCat.ofHom <| f.hom.restrict fun _ hx ↦
        I.map_powerTorsion_le f.hom (Submodule.mem_map_of_mem hx)
      map_id := fun _ ↦ by ext ⟨x, hx⟩; rfl
      map_comp := fun _ _ ↦ by ext ⟨x, hx⟩; rfl } := rfl

/-- Object evaluation of `Ideal.powerTorsionFunctor`. -/
theorem powerTorsionFunctor_obj (M : ModuleCat.{u} R) :
    I.powerTorsionFunctor.obj M = ModuleCat.of R (I.powerTorsion M) := rfl

/-- Action of `I.powerTorsionFunctor.map f` on an element `x : I.powerTorsion M`. -/
@[simp]
theorem powerTorsionFunctor_map_apply {M N : ModuleCat.{u} R} (f : M ⟶ N) (x : I.powerTorsion M) :
    ((I.powerTorsionFunctor.map f) x).1 = f x := rfl
end Functor
end Ideal
namespace localCohomology
section Helpers
variable {R : Type u} [CommRing R]
variable (R) in
private noncomputable abbrev extFun := Ext R (ModuleCat.{u} R)

private noncomputable abbrev powDiag (I : Ideal R) := diagram (idealPowersDiagram I)

private abbrev quotObj (I : Ideal R) (n : ℕ) : ModuleCat.{u} R := ModuleCat.of R (R ⧸ I ^ n)

private lemma shortComplex_colim_exact {D₁ D₂ D₃ : (ℕᵒᵖ)ᵒᵖ ⥤ ModuleCat.{u} R}
    (α : D₁ ⟶ D₂) (β : D₂ ⟶ D₃) (hzero : ∀ j, α.app j ≫ β.app j = 0)
    (hexact : ∀ j, (ShortComplex.mk (α.app j) (β.app j) (hzero j)).Exact) :
    (ShortComplex.mk (colim.map α) (colim.map β) (by
      rw [← colim.map_comp, show α ≫ β = 0 from NatTrans.ext (funext hzero),
        Limits.colim.map_zero])).Exact := by
  have := preservesSmallestFilteredColimits_of_preservesFilteredColimits (forget (ModuleCat.{u} R))
  rw [ShortComplex.moduleCat_exact_iff]; intro x hx; dsimp only at hx ⊢
  obtain ⟨j, xj, rfl⟩ := Concrete.colimit_exists_rep D₂ x
  have hβ : colimit.ι D₃ j (β.app j xj) = colimit.ι D₃ j 0 := by
    rw [map_zero, ← ConcreteCategory.comp_apply, ← colimit.ι_map, ConcreteCategory.comp_apply, hx]
  obtain ⟨k, u, hu⟩ := ((colimit.isColimit D₃).eq_iff' (β.app j xj) 0).mp hβ; rw [map_zero] at hu
  have hnat : β.app k (D₂.map u xj) = 0 := by
    rw [← ConcreteCategory.comp_apply, β.naturality u, ConcreteCategory.comp_apply, hu]
  obtain ⟨yk, hyk⟩ := (ShortComplex.moduleCat_exact_iff _).mp (hexact k) (D₂.map u xj) hnat
  refine ⟨colimit.ι D₁ k yk, ?_⟩
  rw [← ConcreteCategory.comp_apply, colimit.ι_map, ConcreteCategory.comp_apply]
  dsimp only at hyk; rw [hyk, ← ConcreteCategory.comp_apply, colimit.w D₂ u]

private lemma exact_of_colim_exact {D₁ D₂ D₃ : (ℕᵒᵖ)ᵒᵖ ⥤ ModuleCat.{u} R}
    {X₁ X₂ X₃ : ModuleCat.{u} R} (e₁ : X₁ ≅ colimit D₁) (e₂ : X₂ ≅ colimit D₂)
    (e₃ : X₃ ≅ colimit D₃) (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃) (hfg : f ≫ g = 0)
    (α : D₁ ⟶ D₂) (β : D₂ ⟶ D₃) (hzero : ∀ j, α.app j ≫ β.app j = 0)
    (hexact : ∀ j, (ShortComplex.mk (α.app j) (β.app j) (hzero j)).Exact)
    (comm₁ : e₁.hom ≫ colim.map α = f ≫ e₂.hom) (comm₂ : e₂.hom ≫ colim.map β = g ≫ e₃.hom) :
    (ShortComplex.mk f g hfg).Exact :=
  ShortComplex.exact_of_iso (ShortComplex.isoMk e₁ e₂ e₃ comm₁ comm₂).symm
    (shortComplex_colim_exact α β hzero hexact)

/-- Pointwise diagram `(ℕᵒᵖ)ᵒᵖ ⥤ ModuleCat.{u} R` evaluating `diagram (idealPowersDiagram I) i`. -/
noncomputable abbrev evalDiagram (I : Ideal R) (i : ℕ) (M : ModuleCat.{u} R) :
    (ℕᵒᵖ)ᵒᵖ ⥤ ModuleCat.{u} R := diagram (idealPowersDiagram I) i ⋙ (evaluation _ _).obj M

/-- Evaluation isomorphism `(localCohomology I i).obj M ≅ colimit (evalDiagram I i M)`. -/
@[expose]
noncomputable def objIsoColimit (I : Ideal R) (i : ℕ) (M : ModuleCat.{u} R) :
    (localCohomology I i).obj M ≅ colimit (evalDiagram I i M) :=
  colimitObjIsoColimitCompEvaluation (diagram (idealPowersDiagram I) i) M

/-- Equational unfolding of `localCohomology.objIsoColimit`. -/
theorem objIsoColimit_def (I : Ideal R) (i : ℕ) (M : ModuleCat.{u} R) :
    objIsoColimit I i M =
      colimitObjIsoColimitCompEvaluation (diagram (idealPowersDiagram I) i) M := rfl

private lemma objIsoColimit_inv_ι (I : Ideal R) (i : ℕ) (M : ModuleCat.{u} R) (t : (ℕᵒᵖ)ᵒᵖ) :
    colimit.ι (evalDiagram I i M) t ≫ (objIsoColimit I i M).inv =
      (colimit.ι (powDiag I i) t).app M :=
  colimitObjIsoColimitCompEvaluation_ι_inv (powDiag I i) t M

/-- Canonical colimit inclusion `(evalDiagram I i M).obj t ⟶ (localCohomology I i).obj M`. -/
@[expose]
noncomputable def ιLocalCohomology (I : Ideal R) (i : ℕ) (t : (ℕᵒᵖ)ᵒᵖ)
    (M : ModuleCat.{u} R) : (evalDiagram I i M).obj t ⟶ (localCohomology I i).obj M :=
  colimit.ι (evalDiagram I i M) t ≫ (objIsoColimit I i M).inv

/-- Equational unfolding of `localCohomology.ιLocalCohomology`. -/
theorem ιLocalCohomology_def (I : Ideal R) (i : ℕ) (t : (ℕᵒᵖ)ᵒᵖ) (M : ModuleCat.{u} R) :
    ιLocalCohomology I i t M = colimit.ι (evalDiagram I i M) t ≫ (objIsoColimit I i M).inv := rfl

private lemma hom_ext_ιLocalCohomology {I : Ideal R} {i : ℕ} {M Y : ModuleCat.{u} R}
    {f g : (localCohomology I i).obj M ⟶ Y}
    (h : ∀ t, ιLocalCohomology I i t M ≫ f = ιLocalCohomology I i t M ≫ g) : f = g := by
  rw [← cancel_epi (objIsoColimit I i M).inv]; exact colimit.hom_ext h

/-- Composing `ιLocalCohomology` with `(objIsoColimit I i M).hom` recovers `colimit.ι`. -/
@[reassoc]
theorem ιLocalCohomology_objIsoColimit_hom (I : Ideal R) (i : ℕ) (t : (ℕᵒᵖ)ᵒᵖ)
    (M : ModuleCat.{u} R) :
    ιLocalCohomology I i t M ≫ (objIsoColimit I i M).hom = colimit.ι (evalDiagram I i M) t := by
  dsimp only [ιLocalCohomology]; rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Natural transformation `evalDiagram I i M ⟶ evalDiagram I i N` induced by `g : M ⟶ N`. -/
noncomputable abbrev evalMapNatTrans (I : Ideal R) (i : ℕ) {M N : ModuleCat.{u} R}
    (g : M ⟶ N) : evalDiagram I i M ⟶ evalDiagram I i N :=
  Functor.whiskerLeft (diagram (idealPowersDiagram I) i) ((evaluation _ _).map g)

/-- Naturality of `ιLocalCohomology` with respect to a morphism `g : M ⟶ N`. -/
@[reassoc]
theorem ιLocalCohomology_naturality (I : Ideal R) (i : ℕ) (t : (ℕᵒᵖ)ᵒᵖ)
    {M N : ModuleCat.{u} R} (g : M ⟶ N) : ιLocalCohomology I i t M ≫ (localCohomology I i).map g =
      (evalMapNatTrans I i g).app t ≫ ιLocalCohomology I i t N :=
  (congrArg (· ≫ (localCohomology I i).map g) (objIsoColimit_inv_ι I i M t)).trans <|
    ((colimit.ι (powDiag I i) t).naturality g).symm.trans <|
    congrArg (((evalMapNatTrans I i g).app t) ≫ ·) (objIsoColimit_inv_ι I i N t).symm

private lemma map_objIsoColimit_hom (I : Ideal R) (i : ℕ) {M N : ModuleCat.{u} R} (g : M ⟶ N) :
    (localCohomology I i).map g ≫ (objIsoColimit I i N).hom =
      (objIsoColimit I i M).hom ≫ colim.map (evalMapNatTrans I i g) :=
  hom_ext_ιLocalCohomology fun t ↦ by
    rw [← Category.assoc, ιLocalCohomology_naturality, Category.assoc,
      ιLocalCohomology_objIsoColimit_hom, ← Category.assoc, ιLocalCohomology_objIsoColimit_hom,
      colimit.ι_map]

/-- Covariant functor sending `M` to the linear Yoneda Hom-cochain complex `Hom_R(K, M)`. -/
noncomputable abbrev homComplexFunctor (K : ChainComplex (ModuleCat.{u} R) ℕ) :
    ModuleCat.{u} R ⥤ CochainComplex (ModuleCat.{u} R) ℕ where
  obj M := K.linearYonedaObj R M
  map g := (HomologicalComplex.unopFunctor _ _).map
    ((NatTrans.mapHomologicalComplex (((linearYoneda R (ModuleCat.{u} R)).map g).rightOp)
      (ComplexShape.down ℕ)).app K).op
  map_id M := by ext k (a : K.X k ⟶ M); exact Category.comp_id a
  map_comp g h := by ext k (a : K.X k ⟶ _); exact (Category.assoc a g h).symm

/-- For any chain complex `K` of `R`-modules, `homComplexFunctor K` is additive. -/
instance instAdditiveHomComplexFunctor (K : ChainComplex (ModuleCat.{u} R) ℕ) :
    (homComplexFunctor K).Additive where
  map_add := by intros; ext k (a : K.X k ⟶ _); exact Preadditive.comp_add _ _ _ a _ _

/-- Natural transformation `homComplexFunctor L ⟶ homComplexFunctor K` induced by `φ : K ⟶ L`. -/
noncomputable abbrev homComplexFunctorMap {K L : ChainComplex (ModuleCat.{u} R) ℕ}
    (φ : K ⟶ L) : homComplexFunctor L ⟶ homComplexFunctor K where
  app M := (HomologicalComplex.unopFunctor _ _).map
    ((((linearYoneda R (ModuleCat.{u} R)).obj M).rightOp.mapHomologicalComplex _).map φ).op
  naturality _ _ _ := by ext k (a : L.X k ⟶ _); exact (Category.assoc (φ.f k) a _).symm

private lemma shortExact_map_homComplexFunctor (K : ChainComplex (ModuleCat.{u} R) ℕ)
    [∀ k, Projective (K.X k)] {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) :
    (S.map (homComplexFunctor K)).ShortExact := by
  have := hS.mono_f; have := hS.epi_g
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun k ↦
    { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.moduleCat_exact_iff]; intro (a : K.X k ⟶ S.X₂) (ha : a ≫ S.g = 0)
    exact ⟨hS.exact.lift a ha, hS.exact.lift_f a ha⟩
  · rw [ModuleCat.mono_iff_injective]; exact fun (a b : K.X k ⟶ S.X₁) hab ↦ (cancel_mono S.f).mp hab
  · rw [ModuleCat.epi_iff_surjective]
    exact fun (a : K.X k ⟶ S.X₃) ↦ ⟨Projective.factorThru a S.g, Projective.factorThru_comp a S.g⟩

/-- Naturality of `ProjectiveResolution.isoExt` in the contravariant first variable. -/
theorem isoExt_hom_naturality_left {X X' : ModuleCat.{u} R} (u : X ⟶ X')
    (P : ProjectiveResolution X) (Q : ProjectiveResolution X')
    (φ : P.complex ⟶ Q.complex) (comm : φ.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ u)
    (i : ℕ) (M : ModuleCat.{u} R) :
    ((Ext R (ModuleCat.{u} R) i).map u.op).app M ≫ (P.isoExt i M).hom =
      (Q.isoExt i M).hom ≫ HomologicalComplex.homologyMap ((homComplexFunctorMap φ).app M) i := by
  let F := ((linearYoneda R (ModuleCat.{u} R)).obj M).rightOp
  have h1 : ((extFun R i).map u.op).app M ≫ (P.isoLeftDerivedObj F i).inv.unop =
      (Q.isoLeftDerivedObj F i).inv.unop ≫
        (HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map φ) i).unop :=
    congrArg Quiver.Hom.unop (P.isoLeftDerivedObj_inv_naturality u Q φ comm F i)
  have h2 := TauCeti.HomologicalComplex.homologyUnop_inv_naturality
    ((F.mapHomologicalComplex _).map φ) i
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h2).trans (Category.assoc _ _ _).symm)))

/-- Naturality of `ProjectiveResolution.isoExt` in the covariant second variable. -/
theorem isoExt_hom_naturality_right {X : ModuleCat.{u} R} (P : ProjectiveResolution X)
    (i : ℕ) {M M' : ModuleCat.{u} R} (g : M ⟶ M') :
    ((Ext R (ModuleCat.{u} R) i).obj (op X)).map g ≫ (P.isoExt i M').hom = (P.isoExt i M).hom ≫
        HomologicalComplex.homologyMap ((homComplexFunctor P.complex).map g) i := by
  let F := ((linearYoneda R (ModuleCat.{u} R)).obj M).rightOp
  let G := ((linearYoneda R (ModuleCat.{u} R)).obj M').rightOp
  let α : G ⟶ F := ((linearYoneda R (ModuleCat.{u} R)).map g).rightOp
  have h0 : (P.isoLeftDerivedObj G i).inv ≫ (NatTrans.leftDerived α i).app X =
      (HomologicalComplex.homologyFunctor _ (ComplexShape.down ℕ) i).map
        ((NatTrans.mapHomologicalComplex α _).app P.complex) ≫ (P.isoLeftDerivedObj F i).inv := by
    rw [P.leftDerived_app_eq α i, Iso.inv_hom_id_assoc]
  have h1 : ((extFun R i).obj (op X)).map g ≫ (P.isoLeftDerivedObj G i).inv.unop =
      (P.isoLeftDerivedObj F i).inv.unop ≫ (HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex α (ComplexShape.down ℕ)).app P.complex) i).unop :=
    congrArg Quiver.Hom.unop h0
  have h2 := TauCeti.HomologicalComplex.homologyUnop_inv_naturality
    ((NatTrans.mapHomologicalComplex α (ComplexShape.down ℕ)).app P.complex) i
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h2).trans (Category.assoc _ _ _).symm)))

private instance preservesLimits_linearYoneda_obj (M : ModuleCat.{u} R) :
    PreservesLimits ((linearYoneda R (ModuleCat.{u} R)).obj M) :=
  have : PreservesLimits ((linearYoneda R (ModuleCat.{u} R)).obj M ⋙ forget _) :=
    (inferInstance : PreservesLimits (yoneda.obj M))
  preservesLimits_of_reflects_of_preserves _ (forget _)

private instance preservesColimits_linearYoneda_rightOp (M : ModuleCat.{u} R) :
    PreservesColimits (((linearYoneda R (ModuleCat.{u} R)).obj M).rightOp) where
  preservesColimitsOfShape := preservesColimitsOfShape_rightOp _ _

private noncomputable def homIsoExtZero (X M : ModuleCat.{u} R) :
    ModuleCat.of R (X ⟶ M) ≅ ((extFun R 0).obj (op X)).obj M :=
  ((((linearYoneda R (ModuleCat.{u} R)).obj M).rightOp).leftDerivedZeroIsoSelf.app X).unop

private lemma homIsoExtZero_hom_naturality_left {X X' : ModuleCat.{u} R} (u : X ⟶ X')
    (M : ModuleCat.{u} R) (g : X' ⟶ M) :
    (((extFun R 0).map u.op).app M) ((homIsoExtZero X' M).hom g) =
      (homIsoExtZero X M).hom (u ≫ g) :=
  (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (congrArg Quiver.Hom.unop
    ((((linearYoneda R (ModuleCat.{u} R)).obj M).rightOp).fromLeftDerivedZero.naturality u).symm))
    g).symm

private lemma homIsoExtZero_hom_naturality_right (X : ModuleCat.{u} R) {M N : ModuleCat.{u} R}
    (f : M ⟶ N) (g : X ⟶ M) : (((extFun R 0).obj (op X)).map f) ((homIsoExtZero X M).hom g) =
      (homIsoExtZero X N).hom (g ≫ f) := by
  let F := ((linearYoneda R (ModuleCat.{u} R)).obj M).rightOp
  let G := ((linearYoneda R (ModuleCat.{u} R)).obj N).rightOp
  let α : G ⟶ F := ((linearYoneda R (ModuleCat.{u} R)).map f).rightOp
  have h : (NatTrans.leftDerived α 0).app X ≫ F.fromLeftDerivedZero.app X =
      G.fromLeftDerivedZero.app X ≫ α.app X := by
    let P := projectiveResolution X
    let KG := (G.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
    let KF := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
    let ψ : KG ⟶ KF := (NatTrans.mapHomologicalComplex α (ComplexShape.down ℕ)).app P.complex
    have hop : HomologicalComplex.opcyclesMap ψ 0 ≫ P.fromLeftDerivedZero' F =
        P.fromLeftDerivedZero' G ≫ α.app X := by
      rw [← cancel_epi (HomologicalComplex.pOpcycles _ 0),
        HomologicalComplex.p_opcyclesMap_assoc, P.pOpcycles_comp_fromLeftDerivedZero',
        P.pOpcycles_comp_fromLeftDerivedZero'_assoc]
      exact (α.naturality (P.π.f 0)).symm
    have hhom : HomologicalComplex.homologyMap ψ 0 ≫
        ((ChainComplex.isoHomologyι₀ KF).hom ≫ P.fromLeftDerivedZero' F) =
        (ChainComplex.isoHomologyι₀ KG).hom ≫ P.fromLeftDerivedZero' G ≫ α.app X := by
      rw [← cancel_epi (ChainComplex.isoHomologyι₀ KG).inv,
        ChainComplex.isoHomologyι₀_inv_naturality_assoc,
        Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc, hop]
    have hL := congrArg (· ≫ F.fromLeftDerivedZero.app X) (P.leftDerived_app_eq α 0)
    have hF := P.fromLeftDerivedZero_eq F
    have hG := congrArg (· ≫ α.app X) (P.fromLeftDerivedZero_eq G)
    exact hL.trans <| (congrArg (_ ≫ ·) hF).trans <| (Category.assoc _ _ _).trans <|
      (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans <|
      (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _))).trans <|
      (congrArg (_ ≫ ·) hhom).trans <|
      (congrArg ((P.isoLeftDerivedObj G 0).hom ≫ ·) (Category.assoc _ _ _).symm).trans <|
      (Category.assoc _ _ _).symm.trans hG.symm
  exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (congrArg Quiver.Hom.unop h)) g

/-- Canonical morphism `Hom(R ⧸ I ^ n, M) ⟶ H^0_I(M)` into the `n`-th stage of the colimit. -/
noncomputable def homToZeroObj (I : Ideal R) (M : ModuleCat.{u} R) (n : ℕ) :
    ModuleCat.of R (ModuleCat.of R (R ⧸ I ^ n) ⟶ M) ⟶ (localCohomology I 0).obj M :=
  (homIsoExtZero (quotObj I n) M).hom ≫ ιLocalCohomology I 0 (op (op n)) M

private noncomputable def stageEvalToPowerTorsion (I : Ideal R) (M : ModuleCat.{u} R)
    (t : (ℕᵒᵖ)ᵒᵖ) : (evalDiagram I 0 M).obj t ⟶ ModuleCat.of R (I.powerTorsion M) :=
  (homIsoExtZero (quotObj I t.unop.unop) M).inv ≫ ModuleCat.ofHom
      (((Submodule.inclusion (I.torsionBySet_pow_le_powerTorsion M t.unop.unop)).comp
        ((I ^ t.unop.unop).quotientLinearMapEquivTorsionBySet M).toLinearMap).comp
        (ModuleCat.homLinearEquiv (S := R)).toLinearMap)

private lemma coe_stageEvalToPowerTorsion_hom (I : Ideal R) (M : ModuleCat.{u} R)
    (n : ℕ) (g : quotObj I n ⟶ M) :
    (stageEvalToPowerTorsion I M (op (op n)) ((homIsoExtZero (quotObj I n) M).hom g) : M) =
      g.hom 1 := by
  have heq : (homIsoExtZero (quotObj I n) M).inv ((homIsoExtZero (quotObj I n) M).hom g) = g :=
    LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (homIsoExtZero (quotObj I n) M).hom_inv_id) g
  have hdef : (stageEvalToPowerTorsion I M (op (op n))
      ((homIsoExtZero (quotObj I n) M).hom g) : M) =
      ((homIsoExtZero (quotObj I n) M).inv ((homIsoExtZero (quotObj I n) M).hom g)).hom 1 :=
    (I ^ n).coe_quotientLinearMapEquivTorsionBySet_apply M
      (((homIsoExtZero (quotObj I n) M).inv ((homIsoExtZero (quotObj I n) M).hom g)).hom)
  exact hdef.trans (congrArg (fun h : quotObj I n ⟶ M ↦ h.hom 1) heq)

private noncomputable abbrev powerTorsionCocone (I : Ideal R) (M : ModuleCat.{u} R) :
    Cocone (evalDiagram I 0 M) where
  pt := ModuleCat.of R (I.powerTorsion M)
  ι :=
    { app := stageEvalToPowerTorsion I M
      naturality := fun t₁ t₂ w ↦ by
        refine Eq.trans ?_ (Category.comp_id (stageEvalToPowerTorsion I M t₁)).symm
        let n₁ : ℕ := t₁.unop.unop; let n₂ : ℕ := t₂.unop.unop
        let q : quotObj I n₂ ⟶ quotObj I n₁ := (ringModIdeals (idealPowersDiagram I)).map w.unop
        apply (cancel_epi (homIsoExtZero (quotObj I n₁) M).hom).mp
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro g; apply Subtype.ext
        have hnat : ((evalDiagram I 0 M).map w) ((homIsoExtZero (quotObj I n₁) M).hom g) =
            (homIsoExtZero (quotObj I n₂) M).hom (q ≫ g) :=
          homIsoExtZero_hom_naturality_left q M g
        have hq1 : (q ≫ g).hom 1 = g.hom 1 :=
          congrArg g.hom (Submodule.mapQ_apply (I ^ n₂) (I ^ n₁) LinearMap.id
            (h := Ideal.pow_le_pow_right w.unop.unop.down.down) (1 : R))
        exact (congrArg (fun y ↦ (stageEvalToPowerTorsion I M (op (op n₂)) y : M)) hnat).trans <|
          (coe_stageEvalToPowerTorsion_hom I M n₂ (q ≫ g)).trans <|
          hq1.trans (coe_stageEvalToPowerTorsion_hom I M n₁ g).symm }

/-- Canonical morphism `(localCohomology I 0).obj M ⟶ ModuleCat.of R (I.powerTorsion M)`. -/
noncomputable def zeroObjToPowerTorsion (I : Ideal R) (M : ModuleCat.{u} R) :
    (localCohomology I 0).obj M ⟶ ModuleCat.of R (I.powerTorsion M) :=
  (objIsoColimit I 0 M).hom ≫ colimit.desc (evalDiagram I 0 M) (powerTorsionCocone I M)

/-- Evaluating `zeroObjToPowerTorsion I M` on `homToZeroObj I M n g` returns `g.hom 1`. -/
@[simp]
theorem coe_zeroObjToPowerTorsion_homToZeroObj (I : Ideal R) (M : ModuleCat.{u} R) (n : ℕ)
    (g : ModuleCat.of R (R ⧸ I ^ n) ⟶ M) :
    (zeroObjToPowerTorsion I M (homToZeroObj I M n g) : M) = g.hom 1 := by
  have hι : ιLocalCohomology I 0 (op (op n)) M ≫ zeroObjToPowerTorsion I M =
      stageEvalToPowerTorsion I M (op (op n)) := by
    dsimp only [zeroObjToPowerTorsion]
    rw [ιLocalCohomology_objIsoColimit_hom_assoc, colimit.ι_desc]
  have hval := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hι)
    ((homIsoExtZero (quotObj I n) M).hom g)
  exact (congrArg Subtype.val hval).trans (coe_stageEvalToPowerTorsion_hom I M n g)

private lemma exists_homToZeroObj_eq (I : Ideal R) (M : ModuleCat.{u} R)
    (z : (localCohomology I 0).obj M) :
    ∃ (n : ℕ) (g : quotObj I n ⟶ M), homToZeroObj I M n g = z := by
  have := preservesSmallestFilteredColimits_of_preservesFilteredColimits (forget (ModuleCat.{u} R))
  obtain ⟨t, x, hx⟩ := Concrete.colimit_exists_rep (evalDiagram I 0 M) ((objIsoColimit I 0 M).hom z)
  let n : ℕ := t.unop.unop
  obtain ⟨g, hg⟩ := ((ConcreteCategory.isIso_iff_bijective (homIsoExtZero (quotObj I n) M).hom).mp
    inferInstance).surjective x
  refine ⟨n, g, ((ConcreteCategory.isIso_iff_bijective (objIsoColimit I 0 M).hom).mp
    inferInstance).injective ?_⟩
  rw [← hx, ← hg]; exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp
    (ιLocalCohomology_objIsoColimit_hom I 0 (op (op n)) M)) _

private lemma bijective_zeroObjToPowerTorsion (I : Ideal R) (M : ModuleCat.{u} R) :
    Function.Bijective (zeroObjToPowerTorsion I M).hom := by
  refine ⟨?_, fun ⟨m, hm⟩ ↦ ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro z hz; rw [LinearMap.mem_ker] at hz
    obtain ⟨n, g, rfl⟩ := exists_homToZeroObj_eq I M z; have hg1 : g.hom 1 = 0 :=
      (coe_zeroObjToPowerTorsion_homToZeroObj I M n g).symm.trans (congrArg Subtype.val hz)
    have hg0 : g = 0 := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro q
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [g.hom.apply_quotient_mk_eq_smul_apply_one, hg1, smul_zero, ModuleCat.hom_zero,
        LinearMap.zero_apply]
    rw [hg0, map_zero]
  · obtain ⟨n, hmn⟩ := Ideal.mem_powerTorsion_iff_mem_torsionBySet.mp hm
    let f : (R ⧸ I ^ n) →ₗ[R] M := ((I ^ n).quotientLinearMapEquivTorsionBySet M).symm ⟨m, hmn⟩
    refine ⟨homToZeroObj I M n (ModuleCat.ofHom f), Subtype.ext ?_⟩
    have hf1 : f (Ideal.Quotient.mk (I ^ n) 1) = (1 : R) • m :=
      (I ^ n).quotientLinearMapEquivTorsionBySet_symm_apply_mk M ⟨m, hmn⟩ 1
    rw [map_one, one_smul] at hf1
    exact (coe_zeroObjToPowerTorsion_homToZeroObj I M n (ModuleCat.ofHom f)).trans hf1

/-- **Zeroth local cohomology is `I`-power torsion.** Over any commutative ring `R`,
`(localCohomology I 0).obj M` is `R`-linearly isomorphic to `I.powerTorsion M`. -/
noncomputable def zeroObjLinearEquiv (I : Ideal R) (M : ModuleCat.{u} R) :
    ((localCohomology I 0).obj M) ≃ₗ[R] I.powerTorsion M :=
  LinearEquiv.ofBijective (zeroObjToPowerTorsion I M).hom (bijective_zeroObjToPowerTorsion I M)

/-- Equational characterization of `localCohomology.zeroObjLinearEquiv`. -/
theorem zeroObjLinearEquiv_def (I : Ideal R) (M : ModuleCat.{u} R) :
    (zeroObjLinearEquiv I M).toLinearMap = (zeroObjToPowerTorsion I M).hom := by ext; rfl

/-- Evaluating `zeroObjLinearEquiv I M` on `homToZeroObj I M n g` returns `g.hom 1`. -/
@[simp]
theorem coe_zeroObjLinearEquiv_homToZeroObj (I : Ideal R) (M : ModuleCat.{u} R) (n : ℕ)
    (g : ModuleCat.of R (R ⧸ I ^ n) ⟶ M) :
    (zeroObjLinearEquiv I M (homToZeroObj I M n g) : M) = g.hom 1 := by
  rw [← LinearEquiv.coe_toLinearMap, zeroObjLinearEquiv_def]
  exact coe_zeroObjToPowerTorsion_homToZeroObj I M n g

/-- Naturality of `localCohomology.zeroObjLinearEquiv` with respect to `f : M ⟶ N` in
`ModuleCat.{u} R`. -/
@[simp]
theorem coe_zeroObjLinearEquiv_map (I : Ideal R) {M N : ModuleCat.{u} R} (f : M ⟶ N)
    (z : (localCohomology I 0).obj M) :
    (zeroObjLinearEquiv I N (((localCohomology I 0).map f) z) : N) =
      f (zeroObjLinearEquiv I M z) := by
  obtain ⟨n, g, rfl⟩ := exists_homToZeroObj_eq I M z
  have hmap : ((localCohomology I 0).map f) (homToZeroObj I M n g) =
      homToZeroObj I N n (g ≫ f) := by
    have h1 := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp
      (ιLocalCohomology_naturality I 0 (op (op n)) f)) ((homIsoExtZero (quotObj I n) M).hom g)
    exact h1.trans (congrArg (ιLocalCohomology I 0 (op (op n)) N)
      (homIsoExtZero_hom_naturality_right (quotObj I n) f g))
  rw [hmap, coe_zeroObjLinearEquiv_homToZeroObj, coe_zeroObjLinearEquiv_homToZeroObj,
    ModuleCat.hom_comp, LinearMap.comp_apply]

/-- Natural isomorphism `localCohomology I 0 ≅ I.powerTorsionFunctor` on `ModuleCat.{u} R`. -/
@[expose]
noncomputable def zeroIsoPowerTorsionFunctor (I : Ideal R) :
    localCohomology I 0 ≅ I.powerTorsionFunctor :=
  NatIso.ofComponents (fun M ↦ (zeroObjLinearEquiv I M).toModuleIso) fun f ↦ by
    ext z; exact Subtype.ext (coe_zeroObjLinearEquiv_map I f z)

/-- Equational unfolding of `localCohomology.zeroIsoPowerTorsionFunctor`. -/
theorem zeroIsoPowerTorsionFunctor_def (I : Ideal R) : zeroIsoPowerTorsionFunctor I =
      NatIso.ofComponents (fun M ↦ (zeroObjLinearEquiv I M).toModuleIso) fun f ↦ by
        ext z; exact Subtype.ext (coe_zeroObjLinearEquiv_map I f z) := rfl

/-- Underlying value of `(zeroIsoPowerTorsionFunctor I).hom.app M z` agrees with
`zeroObjLinearEquiv I M z`. -/
@[simp]
theorem coe_zeroIsoPowerTorsionFunctor_hom_app (I : Ideal R) (M : ModuleCat.{u} R)
    (z : (localCohomology I 0).obj M) :
    (((zeroIsoPowerTorsionFunctor I).hom.app M) z).1 = (zeroObjLinearEquiv I M z : M) := rfl

private lemma homologyMap_smul_id (K : CochainComplex (ModuleCat.{u} R) ℕ) (a : R) (i : ℕ) :
    HomologicalComplex.homologyMap (a • 𝟙 K) i = a • 𝟙 (K.homology i) := by
  rw [← cancel_epi (K.homologyπ i), HomologicalComplex.homologyπ_naturality,
    Linear.comp_smul, Category.comp_id]
  have hcyc : HomologicalComplex.cyclesMap (a • 𝟙 K) i = a • 𝟙 (K.cycles i) := by
    rw [← cancel_mono (K.iCycles i), HomologicalComplex.cyclesMap_i,
      HomologicalComplex.smul_f_apply, HomologicalComplex.id_f, Linear.comp_smul,
      Category.comp_id, Linear.smul_comp, Category.id_comp]
  rw [hcyc, Linear.smul_comp, Category.id_comp]

private lemma ext_smul_eq_zero_of_mem_pow (I : Ideal R) (i n : ℕ) (M : ModuleCat.{u} R)
    {a : R} (ha : a ∈ I ^ n) (x : ((extFun R i).obj (op (quotObj I n))).obj M) : a • x = 0 := by
  let X := quotObj I n; let P := projectiveResolution X; have haX : a • (𝟙 X : X ⟶ X) = 0 := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro q
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply,
      ModuleCat.hom_zero, LinearMap.zero_apply, ← Ideal.Quotient.mk_eq_mk,
      ← Submodule.Quotient.mk_smul, smul_eq_mul, Ideal.Quotient.mk_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right r _ ha
  have comm : (a • 𝟙 P.complex).f 0 ≫ P.π.f 0 = P.π.f 0 ≫ (a • 𝟙 X) :=
    (Linear.smul_comp _ _ _ a (𝟙 _) (P.π.f 0)).trans <|
      (congrArg (a • ·) (Category.id_comp _)).trans <|
      (congrArg (a • ·) (Category.comp_id (P.π.f 0)).symm).trans
      (Linear.comp_smul _ _ _ (P.π.f 0) a (𝟙 X)).symm
  have hleft := isoExt_hom_naturality_left (a • 𝟙 X) P P (a • 𝟙 P.complex) comm i M
  have hmap_smul : (homComplexFunctorMap (a • 𝟙 P.complex)).app M =
      a • 𝟙 (P.complex.linearYonedaObj R M) :=
    ChainComplex.linearYonedaFunctor_map_smul_id M P.complex a
  rw [hmap_smul, homologyMap_smul_id, Linear.comp_smul, Category.comp_id] at hleft
  have comm0 : (0 : P.complex ⟶ P.complex).f 0 ≫ P.π.f 0 = P.π.f 0 ≫ (0 : X ⟶ X) := by
    rw [HomologicalComplex.zero_f_apply]; exact Limits.zero_comp.trans Limits.comp_zero.symm
  have hzero := isoExt_hom_naturality_left (0 : X ⟶ X) P P 0 comm0 i M
  have hmap_zero : (homComplexFunctorMap (0 : P.complex ⟶ P.complex)).app M = 0 := by
    dsimp only [homComplexFunctorMap]; rw [Functor.map_zero, op_zero, Functor.map_zero]; rfl
  rw [hmap_zero, HomologicalComplex.homologyMap_zero, comp_zero] at hzero; rw [haX, hzero] at hleft
  apply ((ConcreteCategory.isIso_iff_bijective (P.isoExt i M).hom).mp inferInstance).injective
  have hx := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hleft.symm) x
  rw [ModuleCat.hom_smul, LinearMap.smul_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at hx
  rw [map_smul, map_zero]; exact hx

/-- **Local cohomology modules are `I`-power torsion** over any commutative ring `R`. -/
theorem exists_pow_smul_eq_zero (I : Ideal R) (i : ℕ) (M : ModuleCat.{u} R)
    (z : (localCohomology I i).obj M) : ∃ n : ℕ, ∀ a ∈ I ^ n, a • z = 0 := by
  have := preservesSmallestFilteredColimits_of_preservesFilteredColimits (forget (ModuleCat.{u} R))
  obtain ⟨t, x, hx⟩ := Concrete.colimit_exists_rep (evalDiagram I i M) ((objIsoColimit I i M).hom z)
  refine ⟨t.unop.unop, fun a ha ↦ ?_⟩
  apply ((ConcreteCategory.isIso_iff_bijective (objIsoColimit I i M).hom).mp
    inferInstance).injective
  have hax : a • x = 0 := ext_smul_eq_zero_of_mem_pow I i t.unop.unop M ha x
  rw [map_zero, map_smul, ← hx, ← map_smul, hax, map_zero]

/-- For every `I`, `i : ℕ`, and `M : ModuleCat.{u} R`, `I.powerTorsion (H^i_I(M)) = ⊤`. -/
@[simp]
theorem powerTorsion_obj_eq_top (I : Ideal R) (i : ℕ) (M : ModuleCat.{u} R) :
    I.powerTorsion ((localCohomology I i).obj M) = ⊤ :=
  eq_top_iff.mpr fun z _ ↦ Ideal.mem_powerTorsion_iff.mpr (exists_pow_smul_eq_zero I i M z)
end Helpers
section LongExactSequence
variable {R : Type u} [CommRing R]
private noncomputable abbrev δExt (X : ModuleCat.{u} R) {S : ShortComplex (ModuleCat.{u} R)}
    (hS : S.ShortExact) (i : ℕ) :
    ((extFun R i).obj (op X)).obj S.X₃ ⟶ ((extFun R (i + 1)).obj (op X)).obj S.X₁ :=
  ((projectiveResolution X).isoExt i S.X₃).hom ≫
    (shortExact_map_homComplexFunctor (projectiveResolution X).complex hS).δ i (i + 1) (by simp) ≫
    ((projectiveResolution X).isoExt (i + 1) S.X₁).inv

private lemma δExt_naturality_left {X X' : ModuleCat.{u} R} (u : X ⟶ X')
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) (i : ℕ) :
    ((extFun R i).map u.op).app S.X₃ ≫ δExt X hS i =
      δExt X' hS i ≫ ((extFun R (i + 1)).map u.op).app S.X₁ := by
  let φ := ProjectiveResolution.lift u (projectiveResolution X) (projectiveResolution X')
  have comm := ProjectiveResolution.lift_commutes_zero u (projectiveResolution X)
    (projectiveResolution X')
  have hδ := HomologicalComplex.HomologySequence.δ_naturality
    (S.mapNatTrans (homComplexFunctorMap φ))
    (shortExact_map_homComplexFunctor (projectiveResolution X').complex hS)
    (shortExact_map_homComplexFunctor (projectiveResolution X).complex hS) i (i + 1) (by simp)
  have h1 := isoExt_hom_naturality_left u _ _ φ comm (i + 1) S.X₁
  have h3 := isoExt_hom_naturality_left u _ _ φ comm i S.X₃
  rw [← cancel_mono ((projectiveResolution X).isoExt (i + 1) S.X₁).hom, δExt, δExt, Category.assoc,
    Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    ← Category.assoc (((extFun R i).map u.op).app S.X₃), h3,
    Category.assoc, Category.assoc, Category.assoc, h1, Category.assoc, Iso.inv_hom_id_assoc]
  exact congrArg (_ ≫ ·) hδ.symm

private lemma δExt_naturality_shortComplex (X : ModuleCat.{u} R)
    {S₁ S₂ : ShortComplex (ModuleCat.{u} R)} (ψ : S₁ ⟶ S₂)
    (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact) (i : ℕ) :
    δExt X hS₁ i ≫ ((extFun R (i + 1)).obj (op X)).map ψ.τ₁ =
      ((extFun R i).obj (op X)).map ψ.τ₃ ≫ δExt X hS₂ i := by
  have hδ := HomologicalComplex.HomologySequence.δ_naturality
    ((homComplexFunctor (projectiveResolution X).complex).mapShortComplex.map ψ)
    (shortExact_map_homComplexFunctor (projectiveResolution X).complex hS₁)
    (shortExact_map_homComplexFunctor (projectiveResolution X).complex hS₂) i (i + 1) (by simp)
  have h1 := isoExt_hom_naturality_right (projectiveResolution X) (i + 1) ψ.τ₁
  have h3 := isoExt_hom_naturality_right (projectiveResolution X) i ψ.τ₃
  rw [← cancel_mono ((projectiveResolution X).isoExt (i + 1) S₂.X₁).hom, δExt, δExt, Category.assoc,
    Category.assoc, Category.assoc, h1, Iso.inv_hom_id_assoc,
    ← Category.assoc (((extFun R i).obj (op X)).map ψ.τ₃), h3,
    Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact congrArg (_ ≫ ·) hδ

private lemma map_g_comp_δExt (X : ModuleCat.{u} R) {S : ShortComplex (ModuleCat.{u} R)}
    (hS : S.ShortExact) (i : ℕ) : ((extFun R i).obj (op X)).map S.g ≫ δExt X hS i = 0 := by
  let hSP := shortExact_map_homComplexFunctor (projectiveResolution X).complex hS
  have hg : (homComplexFunctor (projectiveResolution X).complex).map S.g =
      (S.map (homComplexFunctor (projectiveResolution X).complex)).g := rfl
  rw [δExt, ← Category.assoc, isoExt_hom_naturality_right _ i S.g, Category.assoc,
    ← Category.assoc (HomologicalComplex.homologyMap _ i), hg, hSP.comp_δ, zero_comp, comp_zero]

private lemma δExt_comp_map_f (X : ModuleCat.{u} R) {S : ShortComplex (ModuleCat.{u} R)}
    (hS : S.ShortExact) (i : ℕ) : δExt X hS i ≫ ((extFun R (i + 1)).obj (op X)).map S.f = 0 := by
  let hSP := shortExact_map_homComplexFunctor (projectiveResolution X).complex hS
  have hf : (homComplexFunctor (projectiveResolution X).complex).map S.f =
      (S.map (homComplexFunctor (projectiveResolution X).complex)).f := rfl
  rw [← cancel_mono ((projectiveResolution X).isoExt (i + 1) S.X₂).hom, zero_comp, δExt,
    Category.assoc, Category.assoc, Category.assoc, isoExt_hom_naturality_right _ (i + 1) S.f,
    Iso.inv_hom_id_assoc, hf, hSP.δ_comp, comp_zero]

private lemma ext_map_f_comp_map_g (X : ModuleCat.{u} R) (S : ShortComplex (ModuleCat.{u} R))
    (i : ℕ) : ((extFun R i).obj (op X)).map S.f ≫ ((extFun R i).obj (op X)).map S.g = 0 := by
  rw [← cancel_mono ((projectiveResolution X).isoExt i S.X₃).hom, zero_comp, Category.assoc,
    isoExt_hom_naturality_right _ i S.g, ← Category.assoc,
    isoExt_hom_naturality_right _ i S.f, Category.assoc,
    ← HomologicalComplex.homologyMap_comp, ← Functor.map_comp, S.zero,
    Functor.map_zero, HomologicalComplex.homologyMap_zero, comp_zero]

private lemma stage_exact_map_f_map_g (X : ModuleCat.{u} R) {S : ShortComplex (ModuleCat.{u} R)}
    (hS : S.ShortExact) (i : ℕ) :
    (ShortComplex.mk (((extFun R i).obj (op X)).map S.f) (((extFun R i).obj (op X)).map S.g)
      (ext_map_f_comp_map_g X S i)).Exact := by
  let P := projectiveResolution X; let hSP := shortExact_map_homComplexFunctor P.complex hS
  exact ShortComplex.exact_of_iso (ShortComplex.isoMk (P.isoExt i S.X₁) (P.isoExt i S.X₂)
    (P.isoExt i S.X₃) (isoExt_hom_naturality_right P i S.f).symm
    (isoExt_hom_naturality_right P i S.g).symm).symm (hSP.homology_exact₂ i)

private lemma stage_exact_map_g_δExt (X : ModuleCat.{u} R) {S : ShortComplex (ModuleCat.{u} R)}
    (hS : S.ShortExact) (i : ℕ) :
    (ShortComplex.mk (((extFun R i).obj (op X)).map S.g) (δExt X hS i)
      (map_g_comp_δExt X hS i)).Exact := by
  let hij : (ComplexShape.up ℕ).Rel i (i + 1) := by simp
  exact ShortComplex.exact_of_iso (ShortComplex.isoMk ((projectiveResolution X).isoExt i S.X₂)
    ((projectiveResolution X).isoExt i S.X₃) ((projectiveResolution X).isoExt (i + 1) S.X₁)
    (isoExt_hom_naturality_right _ i S.g).symm (by
      dsimp only [δExt]
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id])).symm
    ((shortExact_map_homComplexFunctor (projectiveResolution X).complex hS).homology_exact₃
      i (i + 1) hij)

private lemma stage_exact_δExt_map_f (X : ModuleCat.{u} R) {S : ShortComplex (ModuleCat.{u} R)}
    (hS : S.ShortExact) (i : ℕ) :
    (ShortComplex.mk (δExt X hS i) (((extFun R (i + 1)).obj (op X)).map S.f)
      (δExt_comp_map_f X hS i)).Exact := by
  let hij : (ComplexShape.up ℕ).Rel i (i + 1) := by simp
  exact ShortComplex.exact_of_iso (ShortComplex.isoMk ((projectiveResolution X).isoExt i S.X₃)
    ((projectiveResolution X).isoExt (i + 1) S.X₁) ((projectiveResolution X).isoExt (i + 1) S.X₂)
    (by dsimp only [δExt]; rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id])
    (isoExt_hom_naturality_right _ (i + 1) S.f).symm).symm
    ((shortExact_map_homComplexFunctor (projectiveResolution X).complex hS).homology_exact₁
      i (i + 1) hij)
variable (I : Ideal R)
/-- Natural transformation of ideal-power `Ext` diagrams inducing `localCohomology.δ`. -/
noncomputable def δDiagramNatTrans {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact)
    (i : ℕ) : evalDiagram I i S.X₃ ⟶ evalDiagram I (i + 1) S.X₁ where
  app t := δExt ((ringModIdeals (idealPowersDiagram I)).obj t.unop) hS i
  naturality _ _ w := by
    dsimp only [evalDiagram, Functor.comp_map, evaluation_obj_map, diagram, Functor.op_map]
    exact δExt_naturality_left ((ringModIdeals (idealPowersDiagram I)).map w.unop) hS i

/-- **Covariant connecting homomorphism in local cohomology** over any commutative ring `R`. -/
noncomputable def δ {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) (i : ℕ) :
    (localCohomology I i).obj S.X₃ ⟶ (localCohomology I (i + 1)).obj S.X₁ :=
  (objIsoColimit I i S.X₃).hom ≫ colim.map (δDiagramNatTrans I hS i) ≫
    (objIsoColimit I (i + 1) S.X₁).inv

@[reassoc]
private lemma ιLocalCohomology_δ {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact)
    (i : ℕ) (t : (ℕᵒᵖ)ᵒᵖ) : ιLocalCohomology I i t S.X₃ ≫ δ I hS i =
      (δDiagramNatTrans I hS i).app t ≫ ιLocalCohomology I (i + 1) t S.X₁ := by
  dsimp only [δ, ιLocalCohomology]; rw [Category.assoc, Iso.inv_hom_id_assoc, colimit.ι_map_assoc]

/-- Explicit characterization of `localCohomology.δ` via `colimitObjIsoColimitCompEvaluation`. -/
theorem δ_def {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) (i : ℕ) :
    (colimitObjIsoColimitCompEvaluation (diagram (idealPowersDiagram I) i) S.X₃).inv ≫ δ I hS i ≫
      (colimitObjIsoColimitCompEvaluation (diagram (idealPowersDiagram I) (i + 1)) S.X₁).hom =
      colim.map (δDiagramNatTrans I hS i) := by
  change (objIsoColimit I i S.X₃).inv ≫ δ I hS i ≫ (objIsoColimit I (i + 1) S.X₁).hom = _
  dsimp only [δ]
  rw [← Category.assoc _ _ (objIsoColimit I (i + 1) S.X₁).hom, Iso.inv_hom_id_assoc,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Composition of induced local cohomology maps along a short complex vanishes. -/
@[reassoc (attr := simp)]
theorem map_f_comp_map_g (S : ShortComplex (ModuleCat.{u} R)) (i : ℕ) :
    (localCohomology I i).map S.f ≫ (localCohomology I i).map S.g = 0 :=
  hom_ext_ιLocalCohomology fun _ ↦ by
    rw [comp_zero, ιLocalCohomology_naturality_assoc, ιLocalCohomology_naturality, ← Category.assoc]
    exact (congrArg (· ≫ _) (ext_map_f_comp_map_g _ S i)).trans zero_comp

/-- Composing `(localCohomology I i).map S.g` with the connecting map `δ I hS i` vanishes. -/
@[reassoc (attr := simp)]
theorem map_g_comp_δ {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) (i : ℕ) :
    (localCohomology I i).map S.g ≫ δ I hS i = 0 := hom_ext_ιLocalCohomology fun _ ↦ by
    rw [comp_zero, ιLocalCohomology_naturality_assoc, ιLocalCohomology_δ, ← Category.assoc]
    exact (congrArg (· ≫ _) (map_g_comp_δExt _ hS i)).trans zero_comp

/-- Composing the connecting map `δ I hS i` with `(localCohomology I (i + 1)).map S.f`
vanishes. -/
@[reassoc (attr := simp)]
theorem δ_comp_map_f {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) (i : ℕ) :
    δ I hS i ≫ (localCohomology I (i + 1)).map S.f = 0 := hom_ext_ιLocalCohomology fun _ ↦ by
    rw [comp_zero, ιLocalCohomology_δ_assoc, ιLocalCohomology_naturality, ← Category.assoc]
    exact (congrArg (· ≫ _) (δExt_comp_map_f _ hS i)).trans zero_comp

/-- **Naturality of `localCohomology.δ`** along morphisms `ψ : S₁ ⟶ S₂` of short exact sequences. -/
@[reassoc]
theorem δ_naturality {S₁ S₂ : ShortComplex (ModuleCat.{u} R)} (ψ : S₁ ⟶ S₂)
    (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact) (i : ℕ) :
    δ I hS₁ i ≫ (localCohomology I (i + 1)).map ψ.τ₁ =
      (localCohomology I i).map ψ.τ₃ ≫ δ I hS₂ i := hom_ext_ιLocalCohomology fun _ ↦ by
    rw [ιLocalCohomology_δ_assoc, ιLocalCohomology_naturality,
      ιLocalCohomology_naturality_assoc, ιLocalCohomology_δ, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) (δExt_naturality_shortComplex _ ψ hS₁ hS₂ i)

/-- Left exactness in degree `0`: `(localCohomology I 0).map S.f` is injective. -/
theorem injective_map_f_zero {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) :
    Function.Injective ((localCohomology I 0).map S.f) := by
  intro z₁ z₂ hz; apply (zeroObjLinearEquiv I S.X₁).injective; apply Subtype.ext
  apply (ModuleCat.mono_iff_injective S.f).mp hS.mono_f
  rw [← coe_zeroObjLinearEquiv_map, ← coe_zeroObjLinearEquiv_map, hz]

/-- Left exactness in degree `0`: `(localCohomology I 0).map S.f` is a monomorphism. -/
theorem mono_map_f_zero {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) :
    Mono ((localCohomology I 0).map S.f) :=
  (ModuleCat.mono_iff_injective _).mpr (injective_map_f_zero I hS)

/-- **Exactness of `localCohomology` at `H^i_I(S.X₂)`**. -/
theorem exact_map_f_map_g {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) (i : ℕ) :
    (ShortComplex.mk ((localCohomology I i).map S.f) ((localCohomology I i).map S.g)
      (map_f_comp_map_g I S i)).Exact :=
  exact_of_colim_exact (objIsoColimit I i S.X₁) (objIsoColimit I i S.X₂) (objIsoColimit I i S.X₃)
    _ _ (map_f_comp_map_g I S i) (evalMapNatTrans I i S.f) (evalMapNatTrans I i S.g)
    (fun _ ↦ ext_map_f_comp_map_g _ S i) (fun _ ↦ stage_exact_map_f_map_g _ hS i)
    (map_objIsoColimit_hom I i S.f).symm (map_objIsoColimit_hom I i S.g).symm

/-- Function-level exactness at `H^i_I(S.X₂)`. -/
theorem function_exact_map_f_map_g {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact)
    (i : ℕ) : Function.Exact ((localCohomology I i).map S.f) ((localCohomology I i).map S.g) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (exact_map_f_map_g I hS i)

/-- **Exactness of `localCohomology` at `H^i_I(S.X₃)`**. -/
theorem exact_map_g_δ {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) (i : ℕ) :
    (ShortComplex.mk ((localCohomology I i).map S.g) (δ I hS i) (map_g_comp_δ I hS i)).Exact :=
  exact_of_colim_exact (objIsoColimit I i S.X₂) (objIsoColimit I i S.X₃)
    (objIsoColimit I (i + 1) S.X₁) _ _ (map_g_comp_δ I hS i) (evalMapNatTrans I i S.g)
    (δDiagramNatTrans I hS i) (fun _ ↦ map_g_comp_δExt _ hS i)
    (fun _ ↦ stage_exact_map_g_δExt _ hS i) (map_objIsoColimit_hom I i S.g).symm
    (by dsimp only [δ]; rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- Function-level exactness at `H^i_I(S.X₃)`. -/
theorem function_exact_map_g_δ {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact)
    (i : ℕ) : Function.Exact ((localCohomology I i).map S.g) (δ I hS i) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (exact_map_g_δ I hS i)

/-- **Exactness of `localCohomology` at `H^{i+1}_I(S.X₁)`**. -/
theorem exact_δ_map_f {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) (i : ℕ) :
    (ShortComplex.mk (δ I hS i) ((localCohomology I (i + 1)).map S.f)
      (δ_comp_map_f I hS i)).Exact :=
  exact_of_colim_exact (objIsoColimit I i S.X₃) (objIsoColimit I (i + 1) S.X₁)
    (objIsoColimit I (i + 1) S.X₂) _ _ (δ_comp_map_f I hS i) (δDiagramNatTrans I hS i)
    (evalMapNatTrans I (i + 1) S.f) (fun _ ↦ δExt_comp_map_f _ hS i)
    (fun _ ↦ stage_exact_δExt_map_f _ hS i)
    (by dsimp only [δ]; rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id])
    (map_objIsoColimit_hom I (i + 1) S.f).symm

/-- Function-level exactness at `H^{i+1}_I(S.X₁)`. -/
theorem function_exact_δ_map_f {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact)
    (i : ℕ) : Function.Exact (δ I hS i) ((localCohomology I (i + 1)).map S.f) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (exact_δ_map_f I hS i)
end LongExactSequence
section Grothendieck
variable {R : Type u} [CommRing R] [IsNoetherianRing R] (I : Ideal R)
/-- **Vanishing below grade (`Subsingleton` form).** -/
theorem subsingleton_obj_of_lt_depth (M : ModuleCat.{u} R) [Module.Finite R M] {i : ℕ}
    (hi : (i : ℕ∞) < I.depth M) : Subsingleton ((localCohomology I i).obj M) :=
  ModuleCat.isZero_iff_subsingleton.mp (isZero_obj_of_lt_depth I M hi)

/-- **Grothendieck's nonvanishing at finite grade** over a Noetherian ring `R`. -/
theorem nontrivial_obj_of_depth_eq (M : ModuleCat.{u} R) [Module.Finite R M] {d : ℕ}
    (hd : I.depth M = d) : Nontrivial ((localCohomology I d).obj M) := by
  induction d generalizing M with
  | zero =>
    rw [Nat.cast_zero, Ideal.depth_eq_zero_iff_torsionBySet_ne_bot] at hd
    have hpt_ne : I.powerTorsion M ≠ ⊥ := fun hbot ↦
      hd (le_bot_iff.mp ((I.torsionBySet_le_powerTorsion M).trans hbot.le))
    exact (zeroObjLinearEquiv I M).toEquiv.nontrivial_congr.mpr
      (Submodule.nontrivial_iff_ne_bot.mpr hpt_ne)
  | succ d ih =>
    have h1 : 1 ≤ I.depth M := by rw [hd, Nat.cast_succ]; exact le_add_self
    obtain ⟨r, hrI, reg⟩ := (I.one_le_depth_iff_exists_isSMulRegular M).mp h1
    let Q := ModuleCat.of R (QuotSMulTop r M); have hdQ_succ : I.depth Q + 1 = (d : ℕ∞) + 1 := by
      rw [I.depth_quotSMulTop_succ_eq_depth M hrI reg, hd, Nat.cast_succ]
    have hdQ : I.depth Q = d := le_antisymm
      ((ENat.add_le_add_iff_right ENat.one_ne_top).mp hdQ_succ.le)
      ((ENat.add_le_add_iff_right ENat.one_ne_top).mp hdQ_succ.ge)
    have hntQ : Nontrivial ((localCohomology I d).obj Q) := ih Q hdQ
    have hsubM : Subsingleton ((localCohomology I d).obj M) :=
      subsingleton_obj_of_lt_depth I M (hd ▸ mod_cast Nat.lt_succ_self d)
    have hexact := function_exact_map_g_δ I reg.smulShortComplex_shortExact d
    have hX₁ : (M.smulShortComplex r).X₁ = M := rfl
    have hX₂ : (M.smulShortComplex r).X₂ = M := rfl
    have hX₃ : (M.smulShortComplex r).X₃ = Q := rfl
    have : Nontrivial ((localCohomology I d).obj (M.smulShortComplex r).X₃) := hX₃ ▸ hntQ
    have : Subsingleton ((localCohomology I d).obj (M.smulShortComplex r).X₂) := hX₂ ▸ hsubM
    have hinj : Function.Injective (δ I reg.smulShortComplex_shortExact d) := by
      intro x y hxy; obtain ⟨w, hw⟩ := (hexact (x - y)).mp (by rw [map_sub, hxy, sub_self])
      rw [Subsingleton.elim w 0, map_zero] at hw; exact sub_eq_zero.mp hw.symm
    exact hX₁ ▸ hinj.nontrivial

/-- Over a Noetherian ring `R`, `I.depth M = d` (`d : ℕ`) implies `¬ IsZero (H^d_I(M))`. -/
theorem not_isZero_obj_of_depth_eq (M : ModuleCat.{u} R) [Module.Finite R M] {d : ℕ}
    (hd : I.depth M = d) : ¬ IsZero ((localCohomology I d).obj M) := by
  rw [ModuleCat.isZero_iff_subsingleton, not_subsingleton_iff_nontrivial]
  exact nontrivial_obj_of_depth_eq I M hd
end Grothendieck
end localCohomology
namespace Ideal
section Grothendieck
variable {R : Type u} [CommRing R] [IsNoetherianRing R] (I : Ideal R) (M : ModuleCat.{u} R)
  [Module.Finite R M]
/-- **Grothendieck's local cohomology characterization of finite grade.** -/
theorem depth_eq_natCast_iff_localCohomology (d : ℕ) : I.depth M = d ↔
      Nontrivial ((localCohomology I d).obj M) ∧
        ∀ i < d, Subsingleton ((localCohomology I i).obj M) := by
  refine ⟨fun hd ↦ ⟨localCohomology.nontrivial_obj_of_depth_eq I M hd, fun i hi ↦
    localCohomology.subsingleton_obj_of_lt_depth I M (hd ▸ Nat.cast_lt.mpr hi)⟩,
    fun ⟨hnt, hvan⟩ ↦ ?_⟩
  have hle : I.depth M ≤ d := by
    by_contra! hlt; exact not_subsingleton_iff_nontrivial.mpr hnt
      (localCohomology.subsingleton_obj_of_lt_depth I M hlt)
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (hle.trans_lt (ENat.natCast_lt_top d)).ne
  rw [← hk] at hle ⊢
  rcases (Nat.cast_le.mp hle).eq_or_lt with rfl | hlt
  · rfl
  · exact False.elim <| not_subsingleton_iff_nontrivial.mpr
      (localCohomology.nontrivial_obj_of_depth_eq I M hk.symm) (hvan k hlt)

/-- **Grothendieck's local cohomology characterization of finite grade (`IsZero` form).** -/
theorem depth_eq_natCast_iff_isZero_localCohomology (d : ℕ) : I.depth M = d ↔
      ¬ IsZero ((localCohomology I d).obj M) ∧ ∀ i < d, IsZero ((localCohomology I i).obj M) := by
  rw [depth_eq_natCast_iff_localCohomology]
  refine and_congr ?_ (forall₂_congr fun _ _ ↦ ModuleCat.isZero_iff_subsingleton.symm)
  rw [ModuleCat.isZero_iff_subsingleton, not_subsingleton_iff_nontrivial]

/-- **Grothendieck's characterization of infinite grade.** -/
theorem depth_eq_top_localCohomology_tfae : [I.depth M = ⊤, I • (⊤ : Submodule R M) = ⊤,
     ∀ i : ℕ, Subsingleton ((localCohomology I i).obj M),
     ∀ i : ℕ, IsZero ((localCohomology I i).obj M)].TFAE := by
  tfae_have 1 ↔ 2 := I.depth_eq_top_iff M
  tfae_have 3 ↔ 4 := forall_congr' fun _ ↦ ModuleCat.isZero_iff_subsingleton.symm
  tfae_have 1 → 3 := fun htop i ↦
    localCohomology.subsingleton_obj_of_lt_depth I M (htop ▸ ENat.natCast_lt_top i)
  tfae_have 3 → 1 := by
    intro hvan; by_contra hne
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hne; exact not_subsingleton_iff_nontrivial.mpr
      (localCohomology.nontrivial_obj_of_depth_eq I M hd.symm) (hvan d)
  tfae_finish

/-- **Grothendieck's supremum formula for grade (`Subsingleton` form).** -/
theorem depth_eq_sSup_localCohomology : I.depth M =
      sSup {n : ℕ∞ | ∀ i : ℕ, (i : ℕ∞) < n → Subsingleton ((localCohomology I i).obj M)} := by
  refine le_antisymm (le_sSup fun i hi ↦ localCohomology.subsingleton_obj_of_lt_depth I M hi)
    (sSup_le fun n hn ↦ ?_)
  by_contra! hlt; obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (hlt.trans_le le_top).ne
  rw [← hd] at hlt; exact not_subsingleton_iff_nontrivial.mpr
    (localCohomology.nontrivial_obj_of_depth_eq I M hd.symm) (hn d hlt)

/-- **Grothendieck's supremum formula for grade (`IsZero` form).** -/
theorem depth_eq_sSup_isZero_localCohomology :
    I.depth M = sSup {n : ℕ∞ | ∀ i : ℕ, (i : ℕ∞) < n → IsZero ((localCohomology I i).obj M)} := by
  rw [depth_eq_sSup_localCohomology]; congr 1; ext n
  exact forall₂_congr fun _ _ ↦ ModuleCat.isZero_iff_subsingleton.symm
end Grothendieck
end Ideal
namespace IsLocalRing
section Grothendieck
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (M : ModuleCat.{u} R)
  [Module.Finite R M]
/-- **Grothendieck's local cohomology characterization of finite local depth.** -/
theorem depth_eq_natCast_iff_localCohomology (d : ℕ) : IsLocalRing.depth M = d ↔
      Nontrivial ((localCohomology (maximalIdeal R) d).obj M) ∧
        ∀ i < d, Subsingleton ((localCohomology (maximalIdeal R) i).obj M) :=
  (maximalIdeal R).depth_eq_natCast_iff_localCohomology M d

/-- **Grothendieck's supremum formula for local depth (`Subsingleton` form).** -/
theorem depth_eq_sSup_localCohomology : IsLocalRing.depth M =
      sSup {n : ℕ∞ | ∀ i : ℕ, (i : ℕ∞) < n →
        Subsingleton ((localCohomology (maximalIdeal R) i).obj M)} :=
  (maximalIdeal R).depth_eq_sSup_localCohomology M
end Grothendieck
end IsLocalRing
namespace Ideal
/-- The `(2)`-power torsion submodule of `ℤ ⧸ (4)` is `⊤`. -/
@[simp]
theorem powerTorsion_span_two_quotient_four_int :
    (Ideal.span {(2 : ℤ)}).powerTorsion (ℤ ⧸ Ideal.span {(4 : ℤ)}) = ⊤ := by
  rw [eq_top_iff]; intro x _; refine mem_powerTorsion_iff.mpr ⟨2, fun a ha ↦ ?_⟩
  rw [Ideal.span_singleton_pow] at ha; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul, smul_eq_mul,
    Ideal.Quotient.mk_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right r _ (by simpa using ha)
end Ideal
namespace localCohomology
/-- Over `ℤ` at `I = (2)`, `H^0_{(2)}(ℤ)` vanishes (`Subsingleton`). -/
theorem subsingleton_zero_span_two_int :
    Subsingleton ((localCohomology (Ideal.span {(2 : ℤ)}) 0).obj (ModuleCat.of ℤ ℤ)) :=
  ((Ideal.span {(2 : ℤ)}).depth_eq_natCast_iff_localCohomology (ModuleCat.of ℤ ℤ) 1).mp
    Int.depth_span_two_self |>.2 0 Nat.zero_lt_one

/-- Over `ℤ` at `I = (2)`, `H^1_{(2)}(ℤ)` is nontrivial. -/
theorem nontrivial_one_span_two_int :
    Nontrivial ((localCohomology (Ideal.span {(2 : ℤ)}) 1).obj (ModuleCat.of ℤ ℤ)) :=
  nontrivial_obj_of_depth_eq (Ideal.span {(2 : ℤ)}) (ModuleCat.of ℤ ℤ) Int.depth_span_two_self

/-- Explicit `ℤ`-linear equivalence `H^0_{(2)}(ℤ ⧸ (4)) ≃ₗ[ℤ] ℤ ⧸ (4)`. -/
@[expose]
noncomputable def zeroObjSpanTwoQuotientFourLinearEquiv :
    ((localCohomology (Ideal.span {(2 : ℤ)}) 0).obj
      (ModuleCat.of ℤ (ℤ ⧸ Ideal.span {(4 : ℤ)}))) ≃ₗ[ℤ] (ℤ ⧸ Ideal.span {(4 : ℤ)}) :=
  (zeroObjLinearEquiv (Ideal.span {(2 : ℤ)}) (ModuleCat.of ℤ (ℤ ⧸ Ideal.span {(4 : ℤ)}))).trans <|
    (LinearEquiv.ofEq _ _ Ideal.powerTorsion_span_two_quotient_four_int).trans Submodule.topEquiv

/-- Equational unfolding of `localCohomology.zeroObjSpanTwoQuotientFourLinearEquiv`. -/
theorem zeroObjSpanTwoQuotientFourLinearEquiv_def : zeroObjSpanTwoQuotientFourLinearEquiv =
      ((zeroObjLinearEquiv (Ideal.span {(2 : ℤ)})
        (ModuleCat.of ℤ (ℤ ⧸ Ideal.span {(4 : ℤ)}))).trans <|
        (LinearEquiv.ofEq _ _ Ideal.powerTorsion_span_two_quotient_four_int).trans
          Submodule.topEquiv) := rfl

/-- Pointwise evaluation of `zeroObjSpanTwoQuotientFourLinearEquiv` via `zeroObjLinearEquiv`. -/
@[simp]
theorem zeroObjSpanTwoQuotientFourLinearEquiv_apply
    (z : (localCohomology (Ideal.span {(2 : ℤ)}) 0).obj
      (ModuleCat.of ℤ (ℤ ⧸ Ideal.span {(4 : ℤ)}))) : zeroObjSpanTwoQuotientFourLinearEquiv z =
      (zeroObjLinearEquiv (Ideal.span {(2 : ℤ)})
        (ModuleCat.of ℤ (ℤ ⧸ Ideal.span {(4 : ℤ)})) z : ℤ ⧸ Ideal.span {(4 : ℤ)}) := rfl

/-- Over `ℤ` at `I = (2)`, `H^0_{(2)}(ℤ ⧸ (4))` is nontrivial. -/
theorem nontrivial_zero_span_two_quotient_four_int :
    Nontrivial ((localCohomology (Ideal.span {(2 : ℤ)}) 0).obj
      (ModuleCat.of ℤ (ℤ ⧸ Ideal.span {(4 : ℤ)}))) := by
  have hnt : Nontrivial (ℤ ⧸ Ideal.span {(4 : ℤ)}) := by
    refine Submodule.Quotient.nontrivial_iff.mpr fun htop ↦ ?_
    have h1 : (1 : ℤ) ∈ Ideal.span {(4 : ℤ)} := htop.symm ▸ Submodule.mem_top
    rw [Ideal.mem_span_singleton] at h1; omega
  exact zeroObjSpanTwoQuotientFourLinearEquiv.toEquiv.nontrivial_congr.mpr hnt
end localCohomology
