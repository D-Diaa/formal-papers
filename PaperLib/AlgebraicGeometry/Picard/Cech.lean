module

public import PaperLib.AlgebraicGeometry.Picard.Cocycle
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine
public import TauCeti.Topology.Sheaves.Cech.Cofinal

/-!
# The Cohomological Isomorphism $\mathrm{Pic}(X) \cong \check{H}^1(X, \mathcal{O}_X^\times)$

For an arbitrary scheme `X`, this module descends the cocycle-gluing construction of
`PaperLib.AlgebraicGeometry.Picard.Cocycle` to an injective homomorphism
`CoverUnitCechH1 U →* LineBundleClass X` whose image consists of the Picard classes trivialized on
every member of an open cover `U`, identifies `CoverUnitCechH1 U` with degree-`1` homology of the
Čech cochain complex (with alternating-sign differential) `Č•(U, 𝒪_X^×)` naturally under cover
refinements, and passes to the colimit over point-neighborhood open covers to establish the
canonical isomorphism `Ȟ¹(X, 𝒪_X^×) ≃+ Additive (LineBundleClass X)` with no extra hypotheses on
`X`.

## Main declarations

* `AlgebraicGeometry.Scheme.additiveUnitSheaf`: the sheaf `𝒪_X^×` of regular units written
  additively on an arbitrary scheme `X`.
* `AlgebraicGeometry.coverUnitCechH1ToPic`, `AlgebraicGeometry.mk_gluedInvertibleSheaf_pullbackHom`,
  `AlgebraicGeometry.coverUnitCechH1ToPic_pullbackHom`: injective group homomorphism
  `CoverUnitCechH1 U →* LineBundleClass X` with range
  `⨅ i, (LineBundleClass.pullbackHom (U i).ι).ker`, together with its compatibility under cover
  refinement.
* `AlgebraicGeometry.homologyOneCechUnitsAddEquiv`: isomorphism between degree-`1` homology of the
  Čech cochain complex (with alternating-sign differential) `Č•(U, 𝒪_X^×)` and
  `Additive (CoverUnitCechH1 U)`.
* `AlgebraicGeometry.exists_pointOpenCover_mem_range`, `AlgebraicGeometry.small_lineBundleClass`:
  every Picard class lies in the image of `coverUnitCechH1ToPic` for some point-neighborhood open
  cover, so `LineBundleClass X` is `u`-small.
* `AlgebraicGeometry.cechCohomologyOneUnitsAddEquivPic`: canonical isomorphism
  `Ȟ¹(X, 𝒪_X^×) ≃+ Additive (LineBundleClass X)`.
* `AlgebraicGeometry.exists_nontrivial_openCover_unitOneCocycle_witnesses`,
  `AlgebraicGeometry.nontrivial_cechCohomologyOne_units_projectiveLine_rat`,
  `AlgebraicGeometry.notMem_range_coverUnitCechH1ToPic_top_projectiveLine_rat`: non-vacuity and
  sharpness witnesses on `ℙ¹_ℚ`.
-/

public section

open CategoryTheory Limits TopologicalSpace Opposite
open TauCeti.AlgebraicGeometry TauCeti.CategoryTheory

universe u

namespace AlgebraicGeometry

namespace Scheme

/-- The sheaf `𝒪_X^×` of multiplicative units of `𝒪_X` on an arbitrary scheme `X`, written
additively in `TopCat.Sheaf AddCommGrpCat.{u} X`. -/
noncomputable abbrev additiveUnitSheaf (X : Scheme.{u}) : TopCat.Sheaf AddCommGrpCat.{u} X :=
  (CategoryTheory.Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology X)).obj X.sheaf

end Scheme

/-! ### Cover-level comparison `Ȟ¹_mult(U, 𝒪_X^×) ↪ Pic(X)` -/

section CoverPic

variable {X : Scheme.{u}} {ι : Type u} (U : ι → X.Opens)

private theorem module_map_map_eq (M : X.Modules) {V₁ V₂ V₃ : X.Opens} (f : V₁ ⟶ V₂)
    (g : V₂ ⟶ V₃) (h : V₁ ⟶ V₃) (s : Γ(M, V₃)) :
    M.presheaf.map f.op (M.presheaf.map g.op s) = M.presheaf.map h.op s := by
  rw [← ConcreteCategory.comp_apply, ← M.presheaf.map_comp, ← op_comp,
    show f ≫ g = h from Subsingleton.elim _ _]

/-- Cover-level Čech-to-Picard group homomorphism `Ȟ¹_mult(U, 𝒪_X^×) →* Pic(X)` descending
`g ↦ [𝓛_g]`. -/
noncomputable def coverUnitCechH1ToPic (hU : IsOpenCover U) :
    CoverUnitCechH1 U →* LineBundleClass X :=
  QuotientGroup.lift (unitCoboundaryHom U).range
    { toFun g := LineBundleClass.mk (gluedInvertibleSheaf U hU g)
      map_one' := LineBundleClass.mk_eq_one_iff.mpr ⟨gluedInvertibleSheafOneIso U hU⟩
      map_mul' g h :=
        (LineBundleClass.mk_eq_mk_iff.mpr ⟨(gluedInvertibleSheafTensorIso U hU g h).symm⟩).trans
          (LineBundleClass.mk_tensorProduct _ _) }
    fun g hg ↦ by
      obtain ⟨e⟩ := (nonempty_iso_gluedInvertibleSheaf_iff U hU g 1).mpr
        ((isUnitCohomologous_one_iff U).mpr hg)
      exact LineBundleClass.mk_eq_one_iff.mpr ⟨e ≪≫ gluedInvertibleSheafOneIso U hU⟩

/-- Evaluating `coverUnitCechH1ToPic U hU` on the quotient class of a `1`-cocycle `g` yields the
Picard class of its glued invertible sheaf `gluedInvertibleSheaf U hU g`. -/
@[simp, grind =]
theorem coverUnitCechH1ToPic_mk (hU : IsOpenCover U) (g : UnitOneCocycle U) :
    coverUnitCechH1ToPic U hU (QuotientGroup.mk g) =
      LineBundleClass.mk (gluedInvertibleSheaf U hU g) := by rfl

/-- The cover-level comparison homomorphism `coverUnitCechH1ToPic U hU` is injective. -/
theorem coverUnitCechH1ToPic_injective (hU : IsOpenCover U) :
    Function.Injective (coverUnitCechH1ToPic U hU) := by
  intro c₁ c₂ hc
  induction c₁ using QuotientGroup.induction_on with
  | H g =>
    induction c₂ using QuotientGroup.induction_on with
    | H h =>
      rw [coverUnitCechH1ToPic_mk, coverUnitCechH1ToPic_mk, LineBundleClass.mk_eq_mk_iff,
        nonempty_iso_gluedInvertibleSheaf_iff U hU g h] at hc
      exact CoverUnitCechH1.mk_eq_mk_iff.mpr hc

/-- A Picard class `a : LineBundleClass X` lies in `(coverUnitCechH1ToPic U hU).range` if and only
if its pullback to every `U i` is trivial. -/
theorem mem_range_coverUnitCechH1ToPic_iff (hU : IsOpenCover U) {a : LineBundleClass X} :
    a ∈ (coverUnitCechH1ToPic U hU).range ↔
      ∀ i : ι, LineBundleClass.pullback (U i).ι a = 1 := by
  constructor
  · rintro ⟨c, rfl⟩ i
    refine QuotientGroup.induction_on c fun g ↦ ?_
    rw [coverUnitCechH1ToPic_mk, LineBundleClass.pullback_mk, LineBundleClass.mk_eq_one_iff]
    let eOver := TauCeti.SheafOfModules.freePUnitIsoUnit (X.ringCatSheaf.over (U i)) ≪≫
      gluedOverTrivialization U g i
    exact ⟨((Scheme.Modules.restrictFunctorIsoPullback (U i).ι).app
      (gluedModuleOfCocycle U g)).symm ≪≫
        (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict eOver).symm⟩
  · intro htriv
    obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
    have hex (i : ι) : Nonempty (_root_.SheafOfModules.free (R := X.ringCatSheaf.over (U i))
        PUnit ≅ L.obj.over (U i)) := by
      obtain ⟨ei⟩ := LineBundleClass.mk_eq_one_iff.mp (LineBundleClass.pullback_mk _ _ ▸ htriv i)
      let erest := (Scheme.Modules.restrictFunctorIsoPullback (U i).ι).app L.obj ≪≫ ei ≪≫
        (TauCeti.SheafOfModules.freePUnitIsoUnit (U i : Scheme).ringCatSheaf).symm
      exact ⟨(Scheme.Modules.overIsoFreeOfRestrictIsoFree L.obj (U i) erest).symm⟩
    let t (i : ι) := (hex i).some
    have htrans (i j : ι) :=
      Scheme.Modules.existsUnique_map_trivializationGenerator_eq_smul L.obj (t j) (t i)
        (homOfLE inf_le_right : U i ⊓ U j ⟶ U j) (homOfLE inf_le_left : U i ⊓ U j ⟶ U i)
    let g_raw : ∀ i j : ι, Γ(X, U i ⊓ U j)ˣ := fun i j ↦ (htrans i j).choose
    have hg_spec (i j : ι) := (htrans i j).choose_spec.1
    have hg_cocycle : g_raw ∈ unitOneCocycleSubgroup U := (mem_unitOneCocycleSubgroup_iff U).mpr
      fun i j k ↦ by
      let T : X.Opens := (U i ⊓ U j) ⊓ U k
      refine (Scheme.Modules.existsUnique_map_trivializationGenerator_eq_smul L.obj (t k) (t i)
        (homOfLE inf_le_right : T ⟶ U k)
        (homOfLE (inf_le_left.trans inf_le_left) : T ⟶ U i)).unique ?_ ?_
      · have hik := congrArg
          (L.obj.presheaf.map (homOfLE (inf_le_inf_right (U k) inf_le_left) : T ⟶ U i ⊓ U k).op)
          (hg_spec i k)
        rw [Scheme.Modules.map_smul, module_map_map_eq L.obj _ _ (homOfLE inf_le_right),
          module_map_map_eq L.obj _ _ (homOfLE (inf_le_left.trans inf_le_left))] at hik
        rw [Scheme.resUnits_coe]; exact hik
      · have hjk := congrArg
          (L.obj.presheaf.map (homOfLE (inf_le_inf_right (U k) inf_le_right) : T ⟶ U j ⊓ U k).op)
          (hg_spec j k)
        have hij := congrArg
          (L.obj.presheaf.map (homOfLE inf_le_left : T ⟶ U i ⊓ U j).op) (hg_spec i j)
        rw [Scheme.Modules.map_smul, module_map_map_eq L.obj _ _ (homOfLE inf_le_right),
          module_map_map_eq L.obj _ _ (homOfLE (inf_le_left.trans inf_le_right))] at hjk
        rw [Scheme.Modules.map_smul,
          module_map_map_eq L.obj _ _ (homOfLE (inf_le_left.trans inf_le_right)),
          module_map_map_eq L.obj _ _ (homOfLE (inf_le_left.trans inf_le_left))] at hij
        rw [hjk, hij, smul_smul, Units.val_mul, Scheme.resUnits_coe, Scheme.resUnits_coe, mul_comm]
    let g : UnitOneCocycle U := ⟨g_raw, hg_cocycle⟩
    let φ : L.obj ⟶ (gluedInvertibleSheaf U hU g).obj :=
      liftToGluedModule U g
        (fun V s i ↦ Scheme.Modules.trivializationCoordinate L.obj (t i) (homOfLE inf_le_right)
          (L.obj.presheaf.map (homOfLE inf_le_left).op s))
        (fun _ _ _ _ ↦ by rw [map_add, map_add])
        (fun _ _ _ _ ↦ by rw [Scheme.Modules.map_smul, LinearEquiv.map_smul, smul_eq_mul])
        (fun {V W} f s i ↦ by
          rw [← Scheme.Modules.trivializationCoordinate_map L.obj (t i)
            (homOfLE inf_le_right : V ⊓ U i ⟶ U i)
            (homOfLE (inf_le_inf_right (U i) f.le) : W ⊓ U i ⟶ V ⊓ U i)
            (L.obj.presheaf.map (homOfLE inf_le_left : V ⊓ U i ⟶ V).op s),
            show (homOfLE (inf_le_inf_right (U i) f.le) : W ⊓ U i ⟶ V ⊓ U i) ≫
              (homOfLE inf_le_right : V ⊓ U i ⟶ U i) =
              (homOfLE inf_le_right : W ⊓ U i ⟶ U i) from Subsingleton.elim _ _,
            module_map_map_eq L.obj _ _ (homOfLE (inf_le_left.trans f.le)),
            module_map_map_eq L.obj _ _ (homOfLE (inf_le_left.trans f.le))])
        (fun V s ↦ (isCocycleSectionTuple_iff U g).mpr fun i j ↦ by
          let T : X.Opens := (V ⊓ U i) ⊓ U j
          rw [← Scheme.Modules.trivializationCoordinate_map L.obj (t i) (homOfLE inf_le_right)
              (homOfLE inf_le_left : T ⟶ V ⊓ U i),
            ← Scheme.Modules.trivializationCoordinate_map L.obj (t j) (homOfLE inf_le_right)
              (homOfLE (inf_le_inf_right (U j) inf_le_left) : T ⟶ V ⊓ U j),
            module_map_map_eq L.obj _ _ (homOfLE (inf_le_left.trans inf_le_left)),
            module_map_map_eq L.obj _ _ (homOfLE (inf_le_left.trans inf_le_left))]
          set sT := L.obj.presheaf.map (homOfLE (inf_le_left.trans inf_le_left) : T ⟶ V).op s
          have hrep := Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator
            L.obj (t j) (homOfLE (inf_le_inf_right (U j) inf_le_left) ≫ homOfLE inf_le_right) sT
          have hgT := congrArg
            (L.obj.presheaf.map (homOfLE (inf_le_inf inf_le_right le_rfl) : T ⟶ U i ⊓ U j).op)
            (hg_spec i j)
          rw [Scheme.Modules.map_smul,
            module_map_map_eq L.obj _ _
              (homOfLE (inf_le_inf_right (U j) inf_le_left) ≫ homOfLE inf_le_right),
            module_map_map_eq L.obj _ _ (homOfLE inf_le_left ≫ homOfLE inf_le_right)] at hgT
          conv_lhs => rw [hrep, hgT, smul_smul, LinearEquiv.map_smul,
            Scheme.Modules.trivializationCoordinate_map_trivializationGenerator, smul_eq_mul,
            mul_one, mul_comm])
    have hIso : IsIso φ := Scheme.Modules.isIso_of_forall_exists_bijective_smul φ fun x ↦ by
      obtain ⟨k, hxk⟩ := hU.exists_mem x
      refine ⟨U k, hxk, Scheme.Modules.trivializationGenerator L.obj (t k), fun W f ↦ ?_⟩
      have hk : φ.app (U k) (Scheme.Modules.trivializationGenerator L.obj (t k)) =
          gluedBasisSection U g k := by
        refine gluedSection_ext U fun i ↦
          (gluedSectionVal_liftToGluedModule_app U g _ _ _ _ _ (U k) _ i).trans ?_
        rw [gluedSectionVal_gluedBasisSection]
        have hik := congrArg
          (L.obj.presheaf.map (homOfLE (le_of_eq (inf_comm (U k) (U i)))).op) (hg_spec i k)
        rw [Scheme.Modules.map_smul, module_map_map_eq L.obj _ _ (homOfLE inf_le_left),
          module_map_map_eq L.obj _ _ (homOfLE inf_le_right)] at hik
        rw [hik, LinearEquiv.map_smul,
          Scheme.Modules.trivializationCoordinate_map_trivializationGenerator, smul_eq_mul,
          mul_one, Scheme.resUnits_coe]
      rw [hk]; exact bijective_smul_gluedBasisSection U g k W f
    exact ⟨QuotientGroup.mk g, (coverUnitCechH1ToPic_mk U hU g).trans
      (LineBundleClass.mk_eq_mk_iff.mpr ⟨(@asIso _ _ _ _ φ hIso).symm⟩)⟩

/-- The range of `coverUnitCechH1ToPic U hU` in `LineBundleClass X` is
`⨅ i, (LineBundleClass.pullbackHom (U i).ι).ker`. -/
theorem range_coverUnitCechH1ToPic (hU : IsOpenCover U) :
    (coverUnitCechH1ToPic U hU).range = ⨅ i : ι, (LineBundleClass.pullbackHom (U i).ι).ker := by
  ext a
  simp only [mem_range_coverUnitCechH1ToPic_iff, Subgroup.mem_iInf, MonoidHom.mem_ker,
    LineBundleClass.pullbackHom_apply]

/-- Gluing along a pulled-back `1`-cocycle gives the same Picard class as gluing along the original
`1`-cocycle. -/
@[simp, grind =]
theorem mk_gluedInvertibleSheaf_pullbackHom {κ : Type u} {V : κ → X.Opens}
    (hU : IsOpenCover U) (hV : IsOpenCover V)
    (φ : FormalCoproduct.mk κ V ⟶ FormalCoproduct.mk ι U) (g : UnitOneCocycle U) :
    LineBundleClass.mk (gluedInvertibleSheaf V hV (UnitOneCocycle.pullbackHom φ g)) =
      LineBundleClass.mk (gluedInvertibleSheaf U hU g) :=
  LineBundleClass.mk_eq_mk_iff.mpr ⟨(gluedInvertibleSheafPullbackIso U hU hV φ g).symm⟩

/-- `coverUnitCechH1ToPic` commutes with refinement of open covers. -/
@[simp, grind =]
theorem coverUnitCechH1ToPic_pullbackHom {κ : Type u} {V : κ → X.Opens}
    (hU : IsOpenCover U) (hV : IsOpenCover V)
    (φ : FormalCoproduct.mk κ V ⟶ FormalCoproduct.mk ι U) (c : CoverUnitCechH1 U) :
    coverUnitCechH1ToPic V hV (CoverUnitCechH1.pullbackHom φ c) =
      coverUnitCechH1ToPic U hU c :=
  QuotientGroup.induction_on c fun g ↦ by
    rw [CoverUnitCechH1.pullbackHom_mk, coverUnitCechH1ToPic_mk, coverUnitCechH1ToPic_mk,
      mk_gluedInvertibleSheaf_pullbackHom U hU hV φ g]

end CoverPic

/-!
### Čech cochain complex (with alternating-sign differential) comparison

Comparison between degree-`1` homology of `Č•(U, 𝒪_X^×)` and `CoverUnitCechH1 U`, followed by the
colimit isomorphism `Ȟ¹(X, 𝒪_X^×) ≃+ Additive (LineBundleClass X)`.
-/

section Cohomology

private lemma addCommGrp_comp_congr {A B C : AddCommGrpCat.{u}} {f : A ⟶ B} {g : B ⟶ C}
    {k : A ⟶ C} (h : f ≫ g = k) (x : A) : g.hom (f.hom x) = k.hom x :=
  DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom h) x

private lemma addCommGrp_comp_eq_comp {A B₁ B₂ C : AddCommGrpCat.{u}}
    {f₁ : A ⟶ B₁} {g₁ : B₁ ⟶ C} {f₂ : A ⟶ B₂} {g₂ : B₂ ⟶ C}
    (h : f₁ ≫ g₁ = f₂ ≫ g₂) (x : A) : g₁.hom (f₁.hom x) = g₂.hom (f₂.hom x) :=
  DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom h) x

private def addCommGrpIsoToAddEquiv {A B : AddCommGrpCat.{u}} (e : A ≅ B) :
    (A : Type u) ≃+ (B : Type u) where
  toFun := e.hom.hom
  invFun := e.inv.hom
  left_inv x := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom e.hom_inv_id) x
  right_inv y := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom e.inv_hom_id) y
  map_add' := map_add e.hom.hom

private lemma addCommGrpPi_ext {α : Type u} {F : α → AddCommGrpCat.{u}}
    {x y : (∏ᶜ F : AddCommGrpCat.{u})}
    (h : ∀ a : α, (Pi.π F a).hom x = (Pi.π F a).hom y) : x = y := by
  let zHom (z : (∏ᶜ F : AddCommGrpCat.{u})) : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ ∏ᶜ F :=
    AddCommGrpCat.ofHom
      { toFun n := n.down • z
        map_zero' := zero_smul ℤ z
        map_add' m n := add_smul m.down n.down z }
  have hz : zHom x = zHom y := Pi.hom_ext _ _ fun a ↦ by
    ext ⟨n⟩; change (Pi.π F a).hom (n • x) = (Pi.π F a).hom (n • y)
    rw [map_zsmul, map_zsmul, h a]
  simpa [zHom] using DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom hz) ⟨1⟩

private def evAddCommGrpHom {A B : AddCommGrpCat.{u}} (x : A) : (A ⟶ B) →+ B :=
  ⟨⟨fun f ↦ f.hom x, rfl⟩, fun _ _ ↦ rfl⟩

private lemma evAddCommGrpHom_neg {A B : AddCommGrpCat.{u}} (x : A) (f : A ⟶ B) :
    evAddCommGrpHom x (-f) = -evAddCommGrpHom x f :=
  map_neg (evAddCommGrpHom x) f

private noncomputable def unitObjIso {X : Scheme.{u}} (V : X.Opens) :
    X.additiveUnitSheaf.obj.obj (op V) ≅ AddCommGrpCat.of (Additive (Γ(X, V)ˣ)) :=
  Iso.refl _

private noncomputable def unitObjAddEquiv {X : Scheme.{u}} (V : X.Opens) :
    (X.additiveUnitSheaf.obj.obj (op V) : Type u) ≃+ Additive (Γ(X, V)ˣ) :=
  addCommGrpIsoToAddEquiv (unitObjIso V)

private lemma unitObjAddEquiv_map {X : Scheme.{u}} {W V : X.Opens} (h : W ≤ V)
    (x : (X.additiveUnitSheaf.obj.obj (op V) : Type u)) :
    unitObjAddEquiv W ((X.additiveUnitSheaf.obj.map (homOfLE h).op).hom x) =
      Additive.ofMul (Scheme.resUnits h (Additive.toMul (unitObjAddEquiv V x))) := by
  rw [Scheme.resUnits_def]; rfl

private def quotientAddEquivAdditiveQuotient {K G : Type u} [AddCommGroup K] [CommGroup G]
    (N : AddSubgroup K) (M : Subgroup G) (e : K ≃+ Additive G)
    (hNM : ∀ z : K, z ∈ N ↔ Additive.toMul (e z) ∈ M) :
    (K ⧸ N) ≃+ Additive (G ⧸ M) where
  toFun q := Quotient.liftOn' q (fun z ↦ Additive.ofMul (QuotientGroup.mk (Additive.toMul (e z))))
    fun a b hab ↦ by
      rw [QuotientAddGroup.leftRel_apply] at hab
      rw [Additive.ofMul.injective.eq_iff, QuotientGroup.eq, ← toMul_neg, ← toMul_add,
        ← map_neg, ← map_add]
      exact (hNM (-a + b)).mp hab
  invFun x := Quotient.liftOn' (Additive.toMul x)
    (fun g ↦ QuotientAddGroup.mk (e.symm (Additive.ofMul g))) fun g h hgh ↦ by
      rw [QuotientGroup.leftRel_apply] at hgh
      rw [QuotientAddGroup.eq, ← map_neg, ← map_add, ← ofMul_inv, ← ofMul_mul]
      exact (hNM _).mpr (by simpa only [AddEquiv.apply_symm_apply, toMul_ofMul] using hgh)
  left_inv q := QuotientAddGroup.induction_on q fun z ↦
    congrArg QuotientAddGroup.mk (e.symm_apply_apply z)
  right_inv x := by
    have hx : x = Additive.ofMul (Additive.toMul x) := rfl; rw [hx]
    exact QuotientGroup.induction_on (Additive.toMul x) fun g ↦
      congrArg (fun y ↦ Additive.ofMul (QuotientGroup.mk (Additive.toMul y)))
        (e.apply_symm_apply (Additive.ofMul g))
  map_add' q₁ q₂ := QuotientAddGroup.induction_on q₁ fun a ↦
    QuotientAddGroup.induction_on q₂ fun b ↦ by
      change Additive.ofMul (QuotientGroup.mk (Additive.toMul (e (a + b)))) =
        Additive.ofMul (QuotientGroup.mk (Additive.toMul (e a))) +
          Additive.ofMul (QuotientGroup.mk (Additive.toMul (e b)))
      rw [map_add, toMul_add, QuotientGroup.mk_mul, ofMul_mul]

private def shortComplexCyclesHom {S₁ S₂ : ShortComplex AddCommGrpCat.{u}} (ψ : S₁ ⟶ S₂) :
    AddMonoidHom.ker S₁.g.hom →+ AddMonoidHom.ker S₂.g.hom :=
  AddMonoidHom.mk' (fun z ↦ ⟨ψ.τ₂.hom z.1,
      (addCommGrp_comp_eq_comp ψ.comm₂₃ z.1).trans
        ((congrArg ψ.τ₃.hom (show S₁.g.hom z.1 = 0 from z.2)).trans (map_zero _))⟩)
    fun a b ↦ Subtype.ext (map_add _ a.1 b.1)

private lemma shortComplexCyclesHom_mem_range {S₁ S₂ : ShortComplex AddCommGrpCat.{u}}
    (ψ : S₁ ⟶ S₂) : ∀ z ∈ AddMonoidHom.range S₁.abToCycles,
      shortComplexCyclesHom ψ z ∈ AddMonoidHom.range S₂.abToCycles := by
  rintro _ ⟨w, rfl⟩
  exact ⟨ψ.τ₁.hom w, Subtype.ext (addCommGrp_comp_eq_comp ψ.comm₁₂ w)⟩

private lemma abHomologyIso_naturality_apply {S₁ S₂ : ShortComplex AddCommGrpCat.{u}}
    (ψ : S₁ ⟶ S₂) (x : (S₁.homology : Type u)) :
    S₂.abHomologyIso.hom.hom ((ShortComplex.homologyMap ψ).hom x) =
      QuotientAddGroup.map S₁.abToCycles.range S₂.abToCycles.range
        (shortComplexCyclesHom ψ) (shortComplexCyclesHom_mem_range ψ)
        (S₁.abHomologyIso.hom.hom x) := by
  let γ : ShortComplex.LeftHomologyMapData ψ S₁.abLeftHomologyData S₂.abLeftHomologyData :=
    { φK := AddCommGrpCat.ofHom (shortComplexCyclesHom ψ)
      φH := AddCommGrpCat.ofHom (QuotientAddGroup.map S₁.abToCycles.range S₂.abToCycles.range
        (shortComplexCyclesHom ψ) (shortComplexCyclesHom_mem_range ψ))
      commi := rfl
      commf' := by ext w; exact Subtype.ext (addCommGrp_comp_eq_comp ψ.comm₁₂ w).symm
      commπ := rfl }
  have hleft : ShortComplex.leftHomologyMap' ψ S₁.abLeftHomologyData S₂.abLeftHomologyData =
      γ.φH := ShortComplex.LeftHomologyMapData.congr_φH (Subsingleton.elim _ γ)
  have hnat := S₁.abLeftHomologyData.leftHomologyIso_hom_naturality ψ S₂.abLeftHomologyData
  rw [hleft] at hnat
  exact (addCommGrp_comp_congr hnat x).symm

section CoverCech

variable {X : Scheme.{u}} {ι : Type u} (U : ι → X.Opens)

private noncomputable abbrev cechTerm (n : ℕ) (k : Fin (n + 1) → ι) : AddCommGrpCat.{u} :=
  X.additiveUnitSheaf.obj.obj (op (∏ᶜ fun m : Fin (n + 1) ↦ U (k m)))

private noncomputable def cechXIso (n : ℕ) :
    ((cechComplexFunctor U).obj X.additiveUnitSheaf.obj).X n ≅ ∏ᶜ (cechTerm U n) := Iso.refl _

private noncomputable def cechπ (n : ℕ) (k : Fin (n + 1) → ι) :
    ((cechComplexFunctor U).obj X.additiveUnitSheaf.obj).X n ⟶ cechTerm U n k :=
  (cechXIso U n).hom ≫ Pi.π (cechTerm U n) k

private lemma cechX_ext {n : ℕ}
    {x y : (((cechComplexFunctor U).obj X.additiveUnitSheaf.obj).X n : Type u)}
    (h : ∀ k : Fin (n + 1) → ι, (cechπ U n k).hom x = (cechπ U n k).hom y) : x = y :=
  (addCommGrpIsoToAddEquiv (cechXIso U n)).injective (addCommGrpPi_ext h)

private noncomputable def cechLift {n : ℕ} {A : AddCommGrpCat.{u}}
    (fn : ∀ k : Fin (n + 1) → ι, A ⟶ cechTerm U n k) :
    A ⟶ ((cechComplexFunctor U).obj X.additiveUnitSheaf.obj).X n :=
  Pi.lift fn ≫ (cechXIso U n).inv

private lemma cechLift_comp_π {n : ℕ} {A : AddCommGrpCat.{u}}
    (fn : ∀ k : Fin (n + 1) → ι, A ⟶ cechTerm U n k) (k : Fin (n + 1) → ι) (x : A) :
    (cechπ U n k).hom ((cechLift U fn).hom x) = (fn k).hom x :=
  addCommGrp_comp_congr ((Category.assoc _ _ _).trans <|
    (_ ≫= Iso.inv_hom_id_assoc (cechXIso U n) _).trans (Pi.lift_comp_π fn k)) x

private lemma cechD_comp_π (n : ℕ) (k : Fin (n + 2) → ι) :
    ((cechComplexFunctor U).obj X.additiveUnitSheaf.obj).d n (n + 1) ≫ cechπ U (n + 1) k =
      ∑ m : Fin (n + 2), (-1 : ℤ) ^ (m : ℕ) •
        (cechπ U n (k ∘ m.succAbove) ≫ X.additiveUnitSheaf.obj.map
          (Pi.lift fun x ↦ Pi.π (fun j ↦ U (k j)) (m.succAbove x)).op) :=
  (_ ≫= Category.id_comp _).trans <|
    (cechComplexFunctor_obj_d_comp_π U X.additiveUnitSheaf.obj n k).trans <|
      Finset.sum_congr rfl fun _ _ ↦
        congrArg _ (Category.id_comp (obj := AddCommGrpCat.{u}) _).symm

private lemma pi_fin_one_le (a : Fin 1 → ι) : (∏ᶜ fun j : Fin 1 ↦ U (a j)) ≤ U (a 0) :=
  leOfHom (Pi.π (fun j : Fin 1 ↦ U (a j)) 0)

private lemma le_pi_single (i : ι) : U i ≤ ∏ᶜ fun _ : Fin 1 ↦ U i :=
  leOfHom (Pi.lift fun _ : Fin 1 ↦ 𝟙 (U i))

private lemma pi_fin_two_le (k : Fin 2 → ι) : (∏ᶜ fun j : Fin 2 ↦ U (k j)) ≤ U (k 0) ⊓ U (k 1) :=
  le_inf (leOfHom (Pi.π (fun j : Fin 2 ↦ U (k j)) 0)) (leOfHom (Pi.π (fun j : Fin 2 ↦ U (k j)) 1))

private lemma le_pi_fin_two (k : Fin 2 → ι) : U (k 0) ⊓ U (k 1) ≤ ∏ᶜ fun j : Fin 2 ↦ U (k j) :=
  leOfHom (Pi.lift (Fin.cases (homOfLE inf_le_left)
    (Fin.cases (homOfLE inf_le_right) fun i ↦ Fin.elim0 i)))

private lemma le_pi_pair (i j : ι) : U i ⊓ U j ≤ ∏ᶜ fun m : Fin 2 ↦ U (![i, j] m) :=
  le_pi_fin_two U ![i, j]

private lemma pi_triple_le (i j k : ι) :
    (∏ᶜ fun m : Fin 3 ↦ U (![i, j, k] m)) ≤ (U i ⊓ U j) ⊓ U k :=
  le_inf (le_inf (leOfHom (Pi.π (fun m : Fin 3 ↦ U (![i, j, k] m)) 0))
      (leOfHom (Pi.π (fun m : Fin 3 ↦ U (![i, j, k] m)) 1)))
    (leOfHom (Pi.π (fun m : Fin 3 ↦ U (![i, j, k] m)) 2))

private lemma le_pi_triple (i j k : ι) :
    (U i ⊓ U j) ⊓ U k ≤ ∏ᶜ fun m : Fin 3 ↦ U (![i, j, k] m) :=
  leOfHom (Pi.lift (Fin.cases (homOfLE (inf_le_left.trans inf_le_left))
    (Fin.cases (homOfLE (inf_le_left.trans inf_le_right))
      (Fin.cases (homOfLE inf_le_right) fun m ↦ Fin.elim0 m))))

private lemma unitMap_map_eq {V₁ V₂ V₃ : X.Opens} (f : V₁ ⟶ V₂) (g : V₂ ⟶ V₃) (h : V₁ ⟶ V₃)
    (x : X.additiveUnitSheaf.obj.obj (op V₃)) :
    (X.additiveUnitSheaf.obj.map f.op).hom ((X.additiveUnitSheaf.obj.map g.op).hom x) =
      (X.additiveUnitSheaf.obj.map h.op).hom x :=
  (addCommGrp_comp_congr (X.additiveUnitSheaf.obj.map_comp g.op f.op).symm x).trans
    (by rw [← op_comp, show f ≫ g = h from Subsingleton.elim _ _])

private lemma unitMap_self_eq {V₁ V₂ : X.Opens} (f : V₁ ⟶ V₂) (g : V₂ ⟶ V₁)
    (x : X.additiveUnitSheaf.obj.obj (op V₁)) :
    (X.additiveUnitSheaf.obj.map f.op).hom ((X.additiveUnitSheaf.obj.map g.op).hom x) = x := by
  rw [unitMap_map_eq f g (𝟙 V₁), op_id, X.additiveUnitSheaf.obj.map_id]; rfl

private lemma unitMap_cechπ_succAbove {n : ℕ} (k : Fin (n + 2) → ι) (m : Fin (n + 2))
    {a : Fin (n + 1) → ι} (ha : k ∘ m.succAbove = a) {W : X.Opens}
    (hW : W ≤ ∏ᶜ fun j ↦ U (k j)) (hWa : W ≤ ∏ᶜ fun j ↦ U (a j))
    (c : (((cechComplexFunctor U).obj X.additiveUnitSheaf.obj).X n : Type u)) :
    (X.additiveUnitSheaf.obj.map (homOfLE hW).op).hom
        (evAddCommGrpHom c (cechπ U n (k ∘ m.succAbove) ≫
          X.additiveUnitSheaf.obj.map
            (Pi.lift fun x ↦ Pi.π (fun j ↦ U (k j)) (m.succAbove x)).op)) =
      (X.additiveUnitSheaf.obj.map (homOfLE hWa).op).hom ((cechπ U n a).hom c) := by
  subst ha
  exact unitMap_map_eq (homOfLE hW) _ (homOfLE hWa) ((cechπ U n (k ∘ m.succAbove)).hom c)

private noncomputable def piToCochainZeroHom :
    AddCommGrpCat.of (∀ i : ι, Additive (Γ(X, U i)ˣ)) ⟶
      ((cechComplexFunctor U).obj X.additiveUnitSheaf.obj).X 0 :=
  cechLift U fun a ↦
    AddCommGrpCat.ofHom
      { toFun w := w (a 0), map_zero' := rfl, map_add' _ _ := rfl } ≫
      (unitObjIso (U (a 0))).inv ≫ X.additiveUnitSheaf.obj.map (homOfLE (pi_fin_one_le U a)).op

private noncomputable def piToCochainOneHom :
    AddCommGrpCat.of (∀ i j : ι, Additive (Γ(X, U i ⊓ U j)ˣ)) ⟶
      ((cechComplexFunctor U).obj X.additiveUnitSheaf.obj).X 1 :=
  cechLift U fun k ↦
    AddCommGrpCat.ofHom
      { toFun g := g (k 0) (k 1), map_zero' := rfl, map_add' _ _ := rfl } ≫
      (unitObjIso (U (k 0) ⊓ U (k 1))).inv ≫
        X.additiveUnitSheaf.obj.map (homOfLE (pi_fin_two_le U k)).op

private noncomputable def cochainOneAddEquiv :
    (((cechComplexFunctor U).obj X.additiveUnitSheaf.obj).X 1 : Type u) ≃+
      (∀ i j : ι, Additive (Γ(X, U i ⊓ U j)ˣ)) where
  toFun c i j := unitObjAddEquiv (U i ⊓ U j)
    ((X.additiveUnitSheaf.obj.map (homOfLE (le_pi_pair U i j)).op).hom
      ((cechπ U 1 ![i, j]).hom c))
  invFun f := (piToCochainOneHom U).hom f
  left_inv c := cechX_ext U fun k ↦ by
    have hk : ![k 0, k 1] = k := funext fun m ↦ by fin_cases m <;> rfl
    rw [← hk, piToCochainOneHom, cechLift_comp_π]
    exact unitMap_self_eq (homOfLE (pi_fin_two_le U ![k 0, k 1]))
      (homOfLE (le_pi_pair U (k 0) (k 1))) ((cechπ U 1 ![k 0, k 1]).hom c)
  right_inv f := funext₂ fun i j ↦ by
    have hπ := cechLift_comp_π U
      (fun k ↦ AddCommGrpCat.ofHom
        { toFun g := g (k 0) (k 1), map_zero' := rfl, map_add' _ _ := rfl } ≫
        (unitObjIso (U (k 0) ⊓ U (k 1))).inv ≫
          X.additiveUnitSheaf.obj.map (homOfLE (pi_fin_two_le U k)).op) ![i, j] f
    exact (congrArg (fun y ↦ unitObjAddEquiv (U i ⊓ U j)
      ((X.additiveUnitSheaf.obj.map (homOfLE (le_pi_pair U i j)).op).hom y)) hπ).trans
      ((congrArg (unitObjAddEquiv (U i ⊓ U j))
        (unitMap_self_eq (homOfLE (le_pi_pair U i j)) (homOfLE (pi_fin_two_le U ![i, j])) _)).trans
        ((unitObjAddEquiv (U i ⊓ U j)).apply_symm_apply (f i j)))
  map_add' _ _ := funext₂ fun _ _ ↦ by simp only [map_add]; rfl

private lemma mem_ker_cechD_one_two_iff
    (c : (((cechComplexFunctor U).obj X.additiveUnitSheaf.obj).X 1 : Type u)) :
    c ∈ AddMonoidHom.ker
        (((cechComplexFunctor U).obj X.additiveUnitSheaf.obj).sc' 0 1 2).g.hom ↔
      (fun i j ↦ Additive.toMul (cochainOneAddEquiv U c i j)) ∈ unitOneCocycleSubgroup U := by
  let C := (cechComplexFunctor U).obj X.additiveUnitSheaf.obj
  rw [AddMonoidHom.mem_ker, mem_unitOneCocycleSubgroup_iff]
  change (C.d 1 2).hom c = 0 ↔ _
  have hpi : (C.d 1 2).hom c = 0 ↔
      ∀ i j k : ι, (cechπ U 2 ![i, j, k]).hom ((C.d 1 2).hom c) = 0 :=
    ⟨fun h i j k ↦ by rw [h, map_zero], fun h ↦ cechX_ext U fun t ↦ by
      have ht : ![t 0, t 1, t 2] = t := funext fun m ↦ by fin_cases m <;> rfl
      rw [← ht, h (t 0) (t 1) (t 2), map_zero]⟩
  rw [hpi]; refine forall₃_congr fun i j k ↦ ?_
  have hd := congrArg (evAddCommGrpHom c) (cechD_comp_π U 1 ![i, j, k])
  change (cechπ U 2 ![i, j, k]).hom ((C.d 1 2).hom c) = _ at hd
  rw [hd, map_sum, Fin.sum_univ_three]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
    Fin.val_two, even_two, Even.neg_pow, one_pow]
  have hm0 : (![i, j, k] ∘ (0 : Fin 3).succAbove) = ![j, k] :=
    funext fun x ↦ by fin_cases x <;> rfl
  have hm1 : (![i, j, k] ∘ (1 : Fin 3).succAbove) = ![i, k] :=
    funext fun x ↦ by fin_cases x <;> rfl
  have hm2 : (![i, j, k] ∘ (2 : Fin 3).succAbove) = ![i, j] :=
    funext fun x ↦ by fin_cases x <;> rfl
  let r₃ := (X.additiveUnitSheaf.obj.map (homOfLE (le_pi_triple U i j k)).op).hom
  have hinj : Function.Injective r₃ := fun x y hxy ↦ by
    have hinv := congrArg (X.additiveUnitSheaf.obj.map (homOfLE (pi_triple_le U i j k)).op).hom hxy
    rwa [unitMap_self_eq, unitMap_self_eq] at hinv
  rw [evAddCommGrpHom_neg, ← map_eq_zero_iff r₃ hinj, map_add, map_add, map_neg,
    ← map_eq_zero_iff (unitObjAddEquiv ((U i ⊓ U j) ⊓ U k)) (AddEquiv.injective _),
    map_add, map_add, map_neg]
  dsimp only [r₃]
  rw [unitMap_cechπ_succAbove U ![i, j, k] 0 hm0 (le_pi_triple U i j k)
      ((inf_le_inf_right (U k) inf_le_right).trans (le_pi_pair U j k)) c,
    unitMap_cechπ_succAbove U ![i, j, k] 1 hm1 (le_pi_triple U i j k)
      ((inf_le_inf_right (U k) inf_le_left).trans (le_pi_pair U i k)) c,
    unitMap_cechπ_succAbove U ![i, j, k] 2 hm2 (le_pi_triple U i j k)
      (inf_le_left.trans (le_pi_pair U i j)) c,
    ← unitMap_map_eq (homOfLE (inf_le_inf_right (U k) inf_le_right)) (homOfLE (le_pi_pair U j k)),
    ← unitMap_map_eq (homOfLE (inf_le_inf_right (U k) inf_le_left)) (homOfLE (le_pi_pair U i k)),
    ← unitMap_map_eq (homOfLE inf_le_left) (homOfLE (le_pi_pair U i j)),
    unitObjAddEquiv_map (inf_le_inf_right (U k) inf_le_right),
    unitObjAddEquiv_map (inf_le_inf_right (U k) inf_le_left),
    unitObjAddEquiv_map (inf_le_left : (U i ⊓ U j) ⊓ U k ≤ U i ⊓ U j)]
  set ajk := Additive.ofMul (Scheme.resUnits (inf_le_inf_right (U k) inf_le_right)
    (Additive.toMul (cochainOneAddEquiv U c j k)))
  set aik := Additive.ofMul (Scheme.resUnits (inf_le_inf_right (U k) inf_le_left)
    (Additive.toMul (cochainOneAddEquiv U c i k)))
  set aij := Additive.ofMul (Scheme.resUnits inf_le_left
    (Additive.toMul (cochainOneAddEquiv U c i j)))
  have hadd : ajk + -aik + aij = 0 ↔ aik = aij + ajk :=
    ⟨fun h ↦ by calc aik = aik + (ajk + -aik + aij) := by rw [h, add_zero]
      _ = aij + ajk := by abel, fun h ↦ by rw [h]; abel⟩
  change ajk + -aik + aij = 0 ↔ _
  rw [hadd, ← ofMul_mul, Additive.ofMul.injective.eq_iff]

private noncomputable def cyclesAddEquiv :
    AddMonoidHom.ker
        (((cechComplexFunctor U).obj X.additiveUnitSheaf.obj).sc' 0 1 2).g.hom ≃+
      Additive (UnitOneCocycle U) where
  toFun z := Additive.ofMul ⟨fun i j ↦ Additive.toMul (cochainOneAddEquiv U z.1 i j),
    (mem_ker_cechD_one_two_iff U z.1).mp z.2⟩
  invFun g := ⟨(cochainOneAddEquiv U).symm (fun i j ↦ Additive.ofMul ((Additive.toMul g).1 i j)),
    (mem_ker_cechD_one_two_iff U _).mpr <| by
      simpa only [AddEquiv.apply_symm_apply, toMul_ofMul] using (Additive.toMul g).2⟩
  left_inv z := Subtype.ext <| by
    simp only [toMul_ofMul, ofMul_toMul]; exact (cochainOneAddEquiv U).symm_apply_apply z.1
  right_inv g := Additive.toMul.injective <| Subtype.ext <| funext₂ fun i j ↦ by
    simp only [toMul_ofMul, AddEquiv.apply_symm_apply]
  map_add' _ _ := Additive.toMul.injective <| Subtype.ext <| funext₂ fun _ _ ↦ by
    simp only [toMul_ofMul, toMul_add, Subgroup.coe_mul, Pi.mul_apply, map_add, AddSubgroup.coe_add,
      Pi.add_apply]

private lemma cochainOneAddEquiv_d_zero_one
    (x : (((cechComplexFunctor U).obj X.additiveUnitSheaf.obj).X 0 : Type u)) (i j : ι) :
    cochainOneAddEquiv U
        (((cechComplexFunctor U).obj X.additiveUnitSheaf.obj).d 0 1 |>.hom x) i j =
      Additive.ofMul
        (Scheme.resUnits inf_le_right
          (Additive.toMul (unitObjAddEquiv (U j)
            ((X.additiveUnitSheaf.obj.map (homOfLE (le_pi_single U j)).op).hom
              ((cechπ U 0 (fun _ ↦ j)).hom x)))) *
        (Scheme.resUnits inf_le_left
          (Additive.toMul (unitObjAddEquiv (U i)
            ((X.additiveUnitSheaf.obj.map (homOfLE (le_pi_single U i)).op).hom
              ((cechπ U 0 (fun _ ↦ i)).hom x)))))⁻¹) := by
  let C := (cechComplexFunctor U).obj X.additiveUnitSheaf.obj
  have hd := congrArg (evAddCommGrpHom x) (cechD_comp_π U 0 ![i, j])
  change (cechπ U 1 ![i, j]).hom ((C.d 0 1).hom x) = _ at hd
  have hm0 : (![i, j] ∘ (0 : Fin 2).succAbove) = fun _ ↦ j :=
    funext fun m ↦ by rw [Fin.eq_zero m]; rfl
  have hm1 : (![i, j] ∘ (1 : Fin 2).succAbove) = fun _ ↦ i :=
    funext fun m ↦ by rw [Fin.eq_zero m]; rfl
  change unitObjAddEquiv (U i ⊓ U j)
    ((X.additiveUnitSheaf.obj.map (homOfLE (le_pi_pair U i j)).op).hom
      ((cechπ U 1 ![i, j]).hom ((C.d 0 1).hom x))) = _
  rw [hd, map_sum, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul]
  rw [evAddCommGrpHom_neg, map_add, map_neg, map_add, map_neg,
    unitMap_cechπ_succAbove U ![i, j] 0 hm0 (le_pi_pair U i j)
      (inf_le_right.trans (le_pi_single U j)) x,
    unitMap_cechπ_succAbove U ![i, j] 1 hm1 (le_pi_pair U i j)
      (inf_le_left.trans (le_pi_single U i)) x,
    ← unitMap_map_eq (homOfLE inf_le_right) (homOfLE (le_pi_single U j)),
    ← unitMap_map_eq (homOfLE inf_le_left) (homOfLE (le_pi_single U i)),
    unitObjAddEquiv_map (inf_le_right : U i ⊓ U j ≤ U j),
    unitObjAddEquiv_map (inf_le_left : U i ⊓ U j ≤ U i), ← ofMul_inv, ← ofMul_mul]

private lemma cyclesAddEquiv_mem_coboundary_iff
    (z : AddMonoidHom.ker
      (((cechComplexFunctor U).obj X.additiveUnitSheaf.obj).sc' 0 1 2).g.hom) :
    z ∈ AddMonoidHom.range
        (((cechComplexFunctor U).obj X.additiveUnitSheaf.obj).sc' 0 1 2).abToCycles ↔
      Additive.toMul (cyclesAddEquiv U z) ∈ (unitCoboundaryHom U).range := by
  let C := (cechComplexFunctor U).obj X.additiveUnitSheaf.obj
  rw [AddMonoidHom.mem_range, MonoidHom.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    let v : ∀ i : ι, Γ(X, U i)ˣ := fun i ↦ Additive.toMul (unitObjAddEquiv (U i)
      ((X.additiveUnitSheaf.obj.map (homOfLE (le_pi_single U i)).op).hom
        ((cechπ U 0 (fun _ ↦ i)).hom x)))
    refine ⟨fun i ↦ (v i)⁻¹, Subtype.ext <| funext₂ fun i j ↦ ?_⟩
    change (unitCoboundaryHom U (fun k ↦ (v k)⁻¹)).1 i j =
      Additive.toMul (cochainOneAddEquiv U ((C.d 0 1).hom x) i j)
    rw [cochainOneAddEquiv_d_zero_one, toMul_ofMul, unitCoboundaryHom_apply_coe,
      map_inv, map_inv, inv_inv, mul_comm]
  · rintro ⟨u, hu⟩
    let w : ∀ i : ι, Additive (Γ(X, U i)ˣ) := fun i ↦ Additive.ofMul ((u i)⁻¹)
    let x : (C.X 0 : Type u) := (piToCochainZeroHom U).hom w
    refine ⟨x, Subtype.ext <| (cochainOneAddEquiv U).injective <| funext₂ fun i j ↦ ?_⟩
    have hx (k : ι) : unitObjAddEquiv (U k)
        ((X.additiveUnitSheaf.obj.map (homOfLE (le_pi_single U k)).op).hom
          ((cechπ U 0 (fun _ ↦ k)).hom x)) = w k := by
      dsimp only [x, piToCochainZeroHom]; rw [cechLift_comp_π]
      change unitObjAddEquiv (U k)
        ((X.additiveUnitSheaf.obj.map (homOfLE (le_pi_single U k)).op).hom
          ((X.additiveUnitSheaf.obj.map (homOfLE (pi_fin_one_le U (fun _ ↦ k))).op).hom
            ((unitObjAddEquiv (U k)).symm (w k)))) = w k
      rw [unitMap_self_eq (homOfLE (le_pi_single U k)) (homOfLE (pi_fin_one_le U (fun _ ↦ k))),
        AddEquiv.apply_symm_apply]
    change cochainOneAddEquiv U ((C.d 0 1).hom x) i j = cochainOneAddEquiv U z.1 i j
    rw [cochainOneAddEquiv_d_zero_one, hx j, hx i]
    apply Additive.toMul.injective
    have hij : (unitCoboundaryHom U u).1 i j = Additive.toMul (cochainOneAddEquiv U z.1 i j) :=
      congrArg (fun c : UnitOneCocycle U ↦ c.1 i j) hu
    rw [← hij, unitCoboundaryHom_apply_coe, toMul_ofMul]; dsimp only [w]
    rw [toMul_ofMul, toMul_ofMul, map_inv, map_inv, inv_inv, mul_comm]

private noncomputable def abHomologyOneAddEquiv :
    ((AddMonoidHom.ker
      (((cechComplexFunctor U).obj X.additiveUnitSheaf.obj).sc' 0 1 2).g.hom) ⧸
      AddMonoidHom.range
        (((cechComplexFunctor U).obj X.additiveUnitSheaf.obj).sc' 0 1 2).abToCycles) ≃+
      Additive (CoverUnitCechH1 U) :=
  quotientAddEquivAdditiveQuotient _ _ (cyclesAddEquiv U) (cyclesAddEquiv_mem_coboundary_iff U)

/-- Comparison isomorphism between degree-`1` homology of the Čech cochain complex (with
alternating-sign differential) `Č•(U, 𝒪_X^×)` and `Additive (CoverUnitCechH1 U)`. -/
noncomputable def homologyOneCechUnitsAddEquiv :
    (((cechComplexFunctor U).obj X.additiveUnitSheaf.obj).homology 1 : Type u) ≃+
      Additive (CoverUnitCechH1 U) :=
  (addCommGrpIsoToAddEquiv
    (ShortComplex.homologyMapIso
      (((cechComplexFunctor U).obj X.additiveUnitSheaf.obj).isoSc' 0 1 2 (by simp) (by simp)) ≪≫
        (((cechComplexFunctor U).obj X.additiveUnitSheaf.obj).sc' 0 1 2).abHomologyIso)).trans
    (abHomologyOneAddEquiv U)

/-- Naturality of `homologyOneCechUnitsAddEquiv` with respect to refinement morphisms. -/
theorem homologyOneCechUnitsAddEquiv_cechComplexMap {κ : Type u} {V : κ → X.Opens}
    (φ : FormalCoproduct.mk κ V ⟶ FormalCoproduct.mk ι U)
    (x : (((cechComplexFunctor U).obj X.additiveUnitSheaf.obj).homology 1 : Type u)) :
    homologyOneCechUnitsAddEquiv V
        ((HomologicalComplex.homologyMap (cechComplexMap X.additiveUnitSheaf.obj φ) 1).hom x) =
      Additive.ofMul
        (CoverUnitCechH1.pullbackHom φ (Additive.toMul (homologyOneCechUnitsAddEquiv U x))) := by
  let C_U := (cechComplexFunctor U).obj X.additiveUnitSheaf.obj
  let C_V := (cechComplexFunctor V).obj X.additiveUnitSheaf.obj
  let f := cechComplexMap X.additiveUnitSheaf.obj φ
  let ψ := (HomologicalComplex.shortComplexFunctor' _ _ 0 1 2).map f
  have hsc : (HomologicalComplex.shortComplexFunctor _ _ 1).map f ≫
      (C_V.isoSc' 0 1 2 (by simp) (by simp)).hom =
      (C_U.isoSc' 0 1 2 (by simp) (by simp)).hom ≫ ψ :=
    (HomologicalComplex.natIsoSc' _ _ 0 1 2 (by simp) (by simp)).hom.naturality f
  have hmap1 : HomologicalComplex.homologyMap f 1 ≫
      (ShortComplex.homologyMapIso (C_V.isoSc' 0 1 2 (by simp) (by simp))).hom =
      (ShortComplex.homologyMapIso (C_U.isoSc' 0 1 2 (by simp) (by simp))).hom ≫
        ShortComplex.homologyMap ψ := by
    change ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor _ _ 1).map f) ≫
        ShortComplex.homologyMap (C_V.isoSc' 0 1 2 (by simp) (by simp)).hom =
      ShortComplex.homologyMap (C_U.isoSc' 0 1 2 (by simp) (by simp)).hom ≫
        ShortComplex.homologyMap ψ
    rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp, hsc]
  have hstep1 := (addCommGrp_comp_congr hmap1 x).trans
    (addCommGrp_comp_congr rfl x).symm
  have htot := (congrArg (C_V.sc' 0 1 2).abHomologyIso.hom.hom hstep1).trans
    (abHomologyIso_naturality_apply ψ
      ((ShortComplex.homologyMapIso (C_U.isoSc' 0 1 2 (by simp) (by simp))).hom.hom x))
  refine (congrArg (abHomologyOneAddEquiv V) htot).trans ?_
  let q := (C_U.sc' 0 1 2).abHomologyIso.hom.hom
    ((ShortComplex.homologyMapIso (C_U.isoSc' 0 1 2 (by simp) (by simp))).hom.hom x)
  change abHomologyOneAddEquiv V
      (QuotientAddGroup.map _ _ (shortComplexCyclesHom ψ) (shortComplexCyclesHom_mem_range ψ) q) =
    Additive.ofMul (CoverUnitCechH1.pullbackHom φ (Additive.toMul (abHomologyOneAddEquiv U q)))
  refine QuotientAddGroup.induction_on q fun z ↦ ?_
  change Additive.ofMul
      (QuotientGroup.mk (Additive.toMul (cyclesAddEquiv V (shortComplexCyclesHom ψ z)))) =
    Additive.ofMul (CoverUnitCechH1.pullbackHom φ
      (Additive.toMul (Additive.ofMul (QuotientGroup.mk (Additive.toMul (cyclesAddEquiv U z))))))
  rw [toMul_ofMul, CoverUnitCechH1.pullbackHom_mk]
  congr 2; refine Subtype.ext <| funext₂ fun k l ↦ ?_
  rw [UnitOneCocycle.pullbackHom_apply_coe]
  have hπ : (cechπ V 1 ![k, l]).hom ((f.f 1).hom z.1) =
      (X.additiveUnitSheaf.obj.map (Limits.Pi.map fun j ↦ φ.φ (![k, l] j)).op).hom
        ((cechπ U 1 (φ.f ∘ ![k, l])).hom z.1) :=
    addCommGrp_comp_congr (cechComplexMap_f_π X.additiveUnitSheaf.obj φ 1 ![k, l]).symm z.1 |>.symm
  have hkl : (φ.f ∘ ![k, l]) = ![φ.f k, φ.f l] := funext fun m ↦ by fin_cases m <;> rfl
  have hmap_kl : ∀ {a : Fin 2 → ι}, φ.f ∘ ![k, l] = a →
      ∀ hW : V k ⊓ V l ≤ ∏ᶜ fun j ↦ U (a j),
      (X.additiveUnitSheaf.obj.map (homOfLE (le_pi_pair V k l)).op).hom
        ((X.additiveUnitSheaf.obj.map (Limits.Pi.map fun j ↦ φ.φ (![k, l] j)).op).hom
          ((cechπ U 1 (φ.f ∘ ![k, l])).hom z.1)) =
      (X.additiveUnitSheaf.obj.map (homOfLE hW).op).hom ((cechπ U 1 a).hom z.1) := by
    rintro a rfl hW; exact unitMap_map_eq _ _ (homOfLE hW) _
  change Additive.toMul (unitObjAddEquiv (V k ⊓ V l)
    ((X.additiveUnitSheaf.obj.map (homOfLE (le_pi_pair V k l)).op).hom
      ((cechπ V 1 ![k, l]).hom ((f.f 1).hom z.1)))) = _
  rw [hπ, hmap_kl hkl
      ((inf_le_inf (φ.φ k).le (φ.φ l).le).trans (le_pi_pair U (φ.f k) (φ.f l))),
    ← unitMap_map_eq (homOfLE (inf_le_inf (φ.φ k).le (φ.φ l).le))
      (homOfLE (le_pi_pair U (φ.f k) (φ.f l))),
    unitObjAddEquiv_map (inf_le_inf (φ.φ k).le (φ.φ l).le), toMul_ofMul]
  rfl

end CoverCech

section Colimit

variable (X : Scheme.{u})

/-- Every Picard class `a : LineBundleClass X` lies in the image of `coverUnitCechH1ToPic` for some
point-neighborhood open cover `V : TauCeti.Topology.PointOpenCover X`. -/
theorem exists_pointOpenCover_mem_range (a : LineBundleClass X) :
    ∃ (V : TauCeti.Topology.PointOpenCover X) (c : CoverUnitCechH1 V.opens),
      coverUnitCechH1ToPic V.opens V.isOpenCover c = a := by
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  choose W t hxW using fun x : X ↦ @Scheme.Modules.exists_mem_trivialization X L.obj L.property x
  let V : TauCeti.Topology.PointOpenCover X := ⟨W, hxW⟩
  have htriv (x : X) :
      LineBundleClass.pullback (Scheme.Opens.ι (V.opens x)) (LineBundleClass.mk L) = 1 := by
    rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_one_iff]
    exact ⟨((Scheme.Modules.restrictFunctorIsoPullback (Scheme.Opens.ι (V.opens x))).app
      L.obj).symm ≪≫ (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict (t x)).symm⟩
  obtain ⟨c, hc⟩ := (mem_range_coverUnitCechH1ToPic_iff V.opens V.isOpenCover).mpr htriv
  exact ⟨V, c, hc⟩

/-- For any scheme `X : Scheme.{u}`, the Picard group `LineBundleClass X` is `u`-small (witnessed by
the surjection from cover-level `Ȟ¹_mult` over point-neighborhood open covers). -/
theorem small_lineBundleClass : Small.{u} (LineBundleClass X) := by
  refine small_of_surjective
    (f := fun p : Σ V : TauCeti.Topology.PointOpenCover X, CoverUnitCechH1 V.opens ↦
      coverUnitCechH1ToPic p.1.opens p.1.isOpenCover p.2) fun a ↦ ?_
  obtain ⟨V, c, hc⟩ := exists_pointOpenCover_mem_range X a
  exact ⟨⟨V, c⟩, hc⟩

private instance instSmallAdditiveLineBundleClass : Small.{u} (Additive (LineBundleClass X)) :=
  (small_congr Additive.toMul).mpr (small_lineBundleClass X)

private noncomputable def shrunkPicAddCommGrp : AddCommGrpCat.{u} :=
  let _ : AddCommGroup (Shrink.{u} (Additive (LineBundleClass X))) :=
    (equivShrink (Additive (LineBundleClass X))).symm.addCommGroup
  AddCommGrpCat.of (Shrink.{u} (Additive (LineBundleClass X)))

private noncomputable def shrunkPicAddEquiv :
    (shrunkPicAddCommGrp X : Type u) ≃+ Additive (LineBundleClass X) :=
  let _ : AddCommGroup (Shrink.{u} (Additive (LineBundleClass X))) :=
    (equivShrink (Additive (LineBundleClass X))).symm.addCommGroup
  (equivShrink (Additive (LineBundleClass X))).symm.addEquiv

private noncomputable def coverCechHomologyOneToShrunkPicHom {ι : Type u} (U : ι → X.Opens)
    (hU : IsOpenCover U) :
    ((cechComplexFunctor U).obj X.additiveUnitSheaf.obj).homology 1 ⟶ shrunkPicAddCommGrp X :=
  AddCommGrpCat.ofHom ((shrunkPicAddEquiv X).symm.toAddMonoidHom.comp
    ((coverUnitCechH1ToPic U hU).toAdditive.comp (homologyOneCechUnitsAddEquiv U).toAddMonoidHom))

private lemma shrunkPicAddEquiv_coverHom_apply {ι : Type u} (U : ι → X.Opens) (hU : IsOpenCover U)
    (x : (((cechComplexFunctor U).obj X.additiveUnitSheaf.obj).homology 1 : Type u)) :
    shrunkPicAddEquiv X ((coverCechHomologyOneToShrunkPicHom X U hU).hom x) =
      Additive.ofMul
        (coverUnitCechH1ToPic U hU (Additive.toMul (homologyOneCechUnitsAddEquiv U x))) :=
  (shrunkPicAddEquiv X).apply_symm_apply _

private lemma homologyMap_comp_coverCechHomologyOneToShrunkPicHom {ι κ : Type u} {U : ι → X.Opens}
    {V : κ → X.Opens} (hU : IsOpenCover U) (hV : IsOpenCover V)
    (φ : FormalCoproduct.mk κ V ⟶ FormalCoproduct.mk ι U) :
    HomologicalComplex.homologyMap (cechComplexMap X.additiveUnitSheaf.obj φ) 1 ≫
        coverCechHomologyOneToShrunkPicHom X V hV =
      coverCechHomologyOneToShrunkPicHom X U hU := by
  ext x; apply (shrunkPicAddEquiv X).injective
  change shrunkPicAddEquiv X ((coverCechHomologyOneToShrunkPicHom X V hV).hom
      ((HomologicalComplex.homologyMap (cechComplexMap X.additiveUnitSheaf.obj φ) 1).hom x)) =
    shrunkPicAddEquiv X ((coverCechHomologyOneToShrunkPicHom X U hU).hom x)
  rw [shrunkPicAddEquiv_coverHom_apply, shrunkPicAddEquiv_coverHom_apply,
    homologyOneCechUnitsAddEquiv_cechComplexMap, toMul_ofMul,
    coverUnitCechH1ToPic_pullbackHom U hU hV φ]

private noncomputable def cechCohomologyOneUnitsToShrunkPicHom :
    (TauCeti.Topology.cechCohomology X.toTopCat AddCommGrpCat.{u} 1).obj X.additiveUnitSheaf.obj ⟶
      shrunkPicAddCommGrp X :=
  cechCohomologyDesc (TauCeti.Topology.PointOpenCover.toFormalCoproduct (X := X.toTopCat))
    (fun _ _ h ↦ h) 1 (fun V ↦ coverCechHomologyOneToShrunkPicHom X V.opens V.isOpenCover)
    fun U V _ φ ↦
      homologyMap_comp_coverCechHomologyOneToShrunkPicHom X U.isOpenCover V.isOpenCover φ

private lemma cechCohomologyι_comp_toShrunkPicHom (V : TauCeti.Topology.PointOpenCover X.toTopCat) :
    (cechCohomologyι (TauCeti.Topology.PointOpenCover.toFormalCoproduct (X := X.toTopCat))
        (fun _ _ h ↦ h) 1 V).app X.additiveUnitSheaf.obj ≫
      cechCohomologyOneUnitsToShrunkPicHom X =
      coverCechHomologyOneToShrunkPicHom X V.opens V.isOpenCover :=
  cechCohomologyι_app_cechCohomologyDesc
    (TauCeti.Topology.PointOpenCover.toFormalCoproduct (X := X.toTopCat)) (fun _ _ h ↦ h) 1
    (fun V ↦ coverCechHomologyOneToShrunkPicHom X V.opens V.isOpenCover)
    (fun U V _ φ ↦
      homologyMap_comp_coverCechHomologyOneToShrunkPicHom X U.isOpenCover V.isOpenCover φ) V

private theorem bijective_cechCohomologyOneUnitsToShrunkPicHom :
    Function.Bijective (cechCohomologyOneUnitsToShrunkPicHom X).hom := by
  let D := (cechCohomologyDiagram AddCommGrpCat.{u}
    (TauCeti.Topology.PointOpenCover.toFormalCoproduct (X := X.toTopCat))
    (fun _ _ h ↦ h) 1).flip.obj X.additiveUnitSheaf.obj
  have hfac (V : TauCeti.Topology.PointOpenCover X.toTopCat)
      (c : (((cechComplexFunctor V.opens).obj X.additiveUnitSheaf.obj).homology 1 : Type u)) :
      (cechCohomologyOneUnitsToShrunkPicHom X).hom ((colimit.ι D V).hom c) =
        (coverCechHomologyOneToShrunkPicHom X V.opens V.isOpenCover).hom c := by
    have h := cechCohomologyι_comp_toShrunkPicHom X V; rw [cechCohomologyι_app] at h
    exact addCommGrp_comp_congr h c
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_
    obtain ⟨V, c, hc⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves (CategoryTheory.forget AddCommGrpCat.{u}) (colimit.isColimit D)) z
    let c' : (((cechComplexFunctor V.opens).obj X.additiveUnitSheaf.obj).homology 1 : Type u) := c
    have hz' : (cechCohomologyOneUnitsToShrunkPicHom X).hom ((colimit.ι D V).hom c') = 0 :=
      (congrArg (cechCohomologyOneUnitsToShrunkPicHom X).hom hc).trans hz
    have h0 := (congrArg (shrunkPicAddEquiv X) ((hfac V c').symm.trans hz')).trans
      (map_zero (shrunkPicAddEquiv X))
    rw [shrunkPicAddEquiv_coverHom_apply X V.opens V.isOpenCover c', ← ofMul_one] at h0
    have hc1 := Additive.ofMul.injective h0
    rw [← map_one (coverUnitCechH1ToPic V.opens V.isOpenCover)] at hc1
    have hc0 : homologyOneCechUnitsAddEquiv V.opens c' = 0 :=
      Additive.toMul.injective (coverUnitCechH1ToPic_injective V.opens V.isOpenCover hc1)
    have hc_zero : c' = 0 := (homologyOneCechUnitsAddEquiv V.opens).injective
      (hc0.trans (map_zero (homologyOneCechUnitsAddEquiv V.opens)).symm)
    exact hc.symm.trans ((congrArg (colimit.ι D V).hom hc_zero).trans (map_zero _))
  · intro y
    obtain ⟨V, c₀, hc₀⟩ :=
      exists_pointOpenCover_mem_range X (Additive.toMul (shrunkPicAddEquiv X y))
    let c : (((cechComplexFunctor V.opens).obj X.additiveUnitSheaf.obj).homology 1 : Type u) :=
      (homologyOneCechUnitsAddEquiv V.opens).symm (Additive.ofMul c₀)
    refine ⟨(colimit.ι D V).hom c, (shrunkPicAddEquiv X).injective ?_⟩
    rw [hfac V c, shrunkPicAddEquiv_coverHom_apply X V.opens V.isOpenCover c]
    change Additive.ofMul (coverUnitCechH1ToPic V.opens V.isOpenCover
        (Additive.toMul (homologyOneCechUnitsAddEquiv V.opens
          ((homologyOneCechUnitsAddEquiv V.opens).symm (Additive.ofMul c₀))))) =
      shrunkPicAddEquiv X y
    rw [AddEquiv.apply_symm_apply, toMul_ofMul, hc₀, ofMul_toMul]

/-- Canonical isomorphism `Ȟ¹(X, 𝒪_X^×) ≃+ Additive (LineBundleClass X)` on an arbitrary scheme
`X`. -/
noncomputable def cechCohomologyOneUnitsAddEquivPic :
    ((TauCeti.Topology.cechCohomology X.toTopCat AddCommGrpCat.{u} 1).obj
      X.additiveUnitSheaf.obj : Type u) ≃+ Additive (LineBundleClass X) :=
  have : IsIso (cechCohomologyOneUnitsToShrunkPicHom X) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (bijective_cechCohomologyOneUnitsToShrunkPicHom X)
  (addCommGrpIsoToAddEquiv (asIso (cechCohomologyOneUnitsToShrunkPicHom X))).trans
    (shrunkPicAddEquiv X)

/-- On any `u`-small open cover `U` of `X`, `cechCohomologyOneUnitsAddEquivPic X` agrees along
`TauCeti.Topology.toCechCohomology` with `homologyOneCechUnitsAddEquiv U` followed by
`coverUnitCechH1ToPic U hU`. -/
theorem cechCohomologyOneUnitsAddEquivPic_toCechCohomology {ι : Type u} (U : ι → X.Opens)
    (hU : IsOpenCover U)
    (x : (((cechComplexFunctor U).obj X.additiveUnitSheaf.obj).homology 1 : Type u)) :
    cechCohomologyOneUnitsAddEquivPic X
        (((TauCeti.Topology.toCechCohomology (X := X.toTopCat) AddCommGrpCat.{u} 1 U hU).app
          X.additiveUnitSheaf.obj).hom x) =
      Additive.ofMul
        (coverUnitCechH1ToPic U hU (Additive.toMul (homologyOneCechUnitsAddEquiv U x))) := by
  obtain ⟨V, ⟨φ⟩⟩ := TauCeti.Topology.PointOpenCover.exists_refinement (X := X.toTopCat) U hU
  have hto : ((TauCeti.Topology.toCechCohomology (X := X.toTopCat) AddCommGrpCat.{u} 1 U hU).app
      X.additiveUnitSheaf.obj) =
      HomologicalComplex.homologyMap (cechComplexMap X.additiveUnitSheaf.obj φ) 1 ≫
        (cechCohomologyι (TauCeti.Topology.PointOpenCover.toFormalCoproduct (X := X.toTopCat))
          (fun _ _ h ↦ h) 1 V).app X.additiveUnitSheaf.obj :=
    (NatTrans.congr_app
      (TauCeti.Topology.toCechCohomology_eq (X := X.toTopCat) AddCommGrpCat.{u} 1 U hU V φ)
      X.additiveUnitSheaf.obj).trans
      (cechComplexHomologyMap_app AddCommGrpCat.{u} 1 φ X.additiveUnitSheaf.obj =≫ _)
  have hcomp : ((TauCeti.Topology.toCechCohomology (X := X.toTopCat) AddCommGrpCat.{u} 1 U hU).app
      X.additiveUnitSheaf.obj) ≫ cechCohomologyOneUnitsToShrunkPicHom X =
      coverCechHomologyOneToShrunkPicHom X U hU :=
    (hto =≫ _).trans <| (Category.assoc _ _ _).trans <|
      (_ ≫= cechCohomologyι_comp_toShrunkPicHom X V).trans
        (homologyMap_comp_coverCechHomologyOneToShrunkPicHom X hU V.isOpenCover φ)
  exact (congrArg (shrunkPicAddEquiv X) (addCommGrp_comp_congr hcomp x)).trans
    (shrunkPicAddEquiv_coverHom_apply X U hU x)

end Colimit

end Cohomology

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- There exists a nontrivial scheme `X` (witnessed by `ℙ¹_ℚ`) and an open cover `U` of `X` such
that `CoverUnitCechH1 U` is nontrivial, admitting both distinct cohomologous `1`-cocycles and
non-cohomologous `1`-cocycles. -/
theorem exists_nontrivial_openCover_unitOneCocycle_witnesses :
    ∃ (X : Scheme.{0}), Nontrivial X ∧ ∃ (ι : Type) (U : ι → X.Opens),
      IsOpenCover U ∧ Nontrivial (CoverUnitCechH1 U) ∧
        (∃ g h : UnitOneCocycle U, g ≠ h ∧ IsUnitCohomologous U g h) ∧
        (∃ g h : UnitOneCocycle U, ¬ IsUnitCohomologous U g h) := by
  let X : Scheme.{0} := projectiveLine ℚ
  let a₁ : LineBundleClass X := Additive.toMul ((projectiveLine.picardDegreeEquiv ℚ).symm 1)
  have ha₁ : a₁ ≠ 1 := fun h ↦ by
    have hdeg := congrArg (projectiveLine.picardDegreeEquiv ℚ ∘ Additive.ofMul) h
    simp [a₁] at hdeg
  obtain ⟨V, c₀, hc₀⟩ := exists_pointOpenCover_mem_range X a₁
  have hX : Nontrivial X := by
    by_contra hnot
    have : Subsingleton X := not_nontrivial_iff_subsingleton.mp hnot
    have hc₀1 : c₀ = 1 := QuotientGroup.induction_on c₀ fun g ↦ by
      have hg1 : g = 1 := Subtype.ext <| funext₂ fun i j ↦ by
        rcases Subsingleton.elim i j with rfl; exact UnitOneCocycle.apply_self g i
      rw [hg1, QuotientGroup.mk_one]
    exact ha₁ (hc₀.symm.trans ((congrArg _ hc₀1).trans (map_one _)))
  obtain ⟨x₀, -⟩ := exists_pair_ne X
  let U : (Bool × X) → X.Opens := fun p ↦ V.opens p.2
  have hU : IsOpenCover U :=
    IsOpenCover.mk (top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨(true, x), V.mem_opens x⟩)
  let φ : FormalCoproduct.mk (Bool × X) U ⟶ FormalCoproduct.mk X V.opens := ⟨Prod.snd, fun _ ↦ 𝟙 _⟩
  let c₁ : CoverUnitCechH1 U := CoverUnitCechH1.pullbackHom φ c₀
  have hc₁ : coverUnitCechH1ToPic U hU c₁ = a₁ :=
    (coverUnitCechH1ToPic_pullbackHom V.opens V.isOpenCover hU φ c₀).trans hc₀
  have hc₁_ne : c₁ ≠ 1 := fun h ↦ ha₁ (hc₁.symm.trans ((congrArg _ h).trans (map_one _)))
  let g₂ : UnitOneCocycle U := Quotient.out c₁
  have hg₂_not : ¬ IsUnitCohomologous U g₂ 1 := by
    rw [← CoverUnitCechH1.mk_eq_mk_iff, QuotientGroup.out_eq', QuotientGroup.mk_one]; exact hc₁_ne
  let u : ∀ p : Bool × X, Γ(X, U p)ˣ := fun p ↦ if p.1 then -1 else 1
  let g₁ : UnitOneCocycle U := unitCoboundaryHom U u
  have hg₁_coh : IsUnitCohomologous U g₁ 1 := (isUnitCohomologous_one_iff U).mpr ⟨u, rfl⟩
  have hg₁_ne : g₁ ≠ 1 := fun h ↦ by
    have hval := congrArg (fun g : UnitOneCocycle U ↦
      (g.1 (true, x₀) (false, x₀) : Γ(X, U (true, x₀) ⊓ U (false, x₀)))) h
    simp only [g₁, unitCoboundaryHom_apply_coe, u, ite_true, Bool.false_eq_true, ite_false,
      map_one, inv_one, mul_one, Units.val_one, Subgroup.coe_one, Pi.one_apply,
      Scheme.resUnits_coe] at hval
    rw [Units.val_neg, Units.val_one, map_neg, map_one] at hval
    have hstalk := congrArg (X.presheaf.germ (U (true, x₀) ⊓ U (false, x₀)) x₀
      ⟨V.mem_opens x₀, V.mem_opens x₀⟩).hom hval
    rw [map_neg, map_one] at hstalk
    let φQ : ℚ →+* X.presheaf.stalk x₀ :=
      ((Scheme.ΓSpecIso (.of ℚ)).inv ≫ (X ↘ Spec (.of ℚ)).appTop ≫
        X.presheaf.germ ⊤ x₀ trivial).hom
    have hQ : φQ (-1) = φQ 1 := by simpa only [map_neg, map_one] using hstalk
    exact absurd (φQ.injective hQ) (by norm_num)
  exact ⟨X, hX, Bool × X, U, hU, ⟨⟨c₁, 1, hc₁_ne⟩⟩, ⟨g₁, 1, hg₁_ne, hg₁_coh⟩, ⟨g₂, 1, hg₂_not⟩⟩

/-- Concrete nontriviality witness: `Ȟ¹(ℙ¹_ℚ, 𝒪^×)` is nontrivial, transported from
`Pic(ℙ¹_ℚ) ≃+ ℤ`. -/
theorem nontrivial_cechCohomologyOne_units_projectiveLine_rat :
    Nontrivial
      ((TauCeti.Topology.cechCohomology (projectiveLine ℚ).toTopCat AddCommGrpCat.{0} 1).obj
        (projectiveLine ℚ).additiveUnitSheaf.obj) :=
  ((cechCohomologyOneUnitsAddEquivPic (projectiveLine ℚ)).trans
    (projectiveLine.picardDegreeEquiv ℚ)).symm.injective.nontrivial

/-- On `ℙ¹_ℚ` with the single-member cover `U = fun _ : PUnit.{1} ↦ ⊤`, the degree-`1` line-bundle
class `𝒪(1)` does not lie in `(coverUnitCechH1ToPic U hU).range`, while the trivial class `1` does,
witnessing both directions of `mem_range_coverUnitCechH1ToPic_iff`. -/
theorem notMem_range_coverUnitCechH1ToPic_top_projectiveLine_rat :
    Additive.toMul ((projectiveLine.picardDegreeEquiv ℚ).symm 1) ∉
        (coverUnitCechH1ToPic (fun _ : PUnit.{1} ↦ (⊤ : (projectiveLine ℚ).Opens))
          (IsOpenCover.mk iSup_const)).range ∧
      (1 : LineBundleClass (projectiveLine ℚ)) ∈
        (coverUnitCechH1ToPic (fun _ : PUnit.{1} ↦ (⊤ : (projectiveLine ℚ).Opens))
          (IsOpenCover.mk iSup_const)).range := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, one_mem _⟩
  have hc1 : c = 1 :=
    @Subsingleton.elim _ (subsingleton_coverUnitCechH1_top (projectiveLine ℚ)) c 1
  have h1 : Additive.toMul ((projectiveLine.picardDegreeEquiv ℚ).symm 1) = 1 :=
    hc.symm.trans ((congrArg _ hc1).trans (map_one _))
  have hdeg := congrArg (projectiveLine.picardDegreeEquiv ℚ ∘ Additive.ofMul) h1
  exact one_ne_zero (by simpa only [Function.comp_apply, ofMul_toMul, AddEquiv.apply_symm_apply,
    ofMul_one, map_zero] using hdeg)

end Witnesses

end AlgebraicGeometry
