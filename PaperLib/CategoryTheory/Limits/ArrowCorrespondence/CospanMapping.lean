module

public import PaperLib.CategoryTheory.Limits.ArrowCorrespondence.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.KernelPair

/-!
# Restricted Arrow Cospans, Contravariant Mapping Pullbacks, and Čech Squares

This module develops arrow cospans in `CategoryTheory.Arrow`, their pushout-left
(`CategoryTheory.Arrow.Cospan.IsPushoutLeft`) and restricted
(`CategoryTheory.Arrow.Cospan.IsRestricted`) predicates, the categorical equivalence
`(Arrow C)ᵒᵖ ≌ Arrow Cᵒᵖ` (`CategoryTheory.Arrow.opEquivalence`), contravariant functoriality
turning restricted arrow cospans into restricted arrow correspondence spans, relative mapping
cones and pullbacks $M(A_1, Y) \to M(A_0, Y) \times_{M(A_0, Z)} M(A_1, Z)$
(`CategoryTheory.Arrow.RelativeMappingCone` and
`CategoryTheory.Arrow.RelativeMappingCone.IsPullbackCone`) carrying pushouts to pullbacks and
co-Čech pushouts in `Arrow C` to Čech kernel pairs in `D`, and concrete separation witnesses.

## Main declarations

- `CategoryTheory.Arrow.Cospan`, `CategoryTheory.Arrow.Cospan.IsPushoutLeft`,
  `CategoryTheory.Arrow.Cospan.IsRestricted`: arrow cospans and their pushout-left and restricted
  predicates.
- `CategoryTheory.Arrow.opFunctor`, `CategoryTheory.Arrow.unopFunctor`,
  `CategoryTheory.Arrow.opEquivalence`, `CategoryTheory.Arrow.Cospan.toOpCorrSpan`,
  `CategoryTheory.Arrow.Cospan.mapContravariant`: opposite arrow equivalence and contravariant
  transport of restricted arrow cospans to restricted arrow correspondence spans.
- `CategoryTheory.Arrow.RelativeMappingCone`,
  `CategoryTheory.Arrow.RelativeMappingCone.IsPullbackCone`,
  `CategoryTheory.Arrow.RelativeMappingCone.toPullbackCone`,
  `CategoryTheory.Arrow.RelativeMappingCone.ofPullbackCone`,
  `CategoryTheory.Arrow.RelativeMappingCone.ofHasPullback`,
  `CategoryTheory.Arrow.RelativeMappingCone.comparisonArrow`,
  `CategoryTheory.Arrow.RelativeMappingCone.pullbackMap`,
  `CategoryTheory.Arrow.RelativeMappingCone.mapArrowHom`,
  `CategoryTheory.Arrow.RelativeMappingCone.corrSpanOfCospan`: relative mapping cones, limit
  pullback mixin, bridges to `CategoryTheory.Limits.PullbackCone` and `HasPullback`, and functorial
  contravariant induced morphisms.
- `CategoryTheory.Arrow.RelativeMappingCone.isPullback_mapArrowHom_of_isPushout`,
  `CategoryTheory.Arrow.RelativeMappingCone.isRestricted_corrSpan_of_cospan`,
  `CategoryTheory.Arrow.isPushout_cocech_of_target_id`,
  `CategoryTheory.Arrow.RelativeMappingCone.isKernelPair_cech_of_cocech`: pushout-to-pullback
  base change, restricted cospan-to-span duality, and co-Čech-to-Čech kernel-pair duality.
- `CategoryTheory.Arrow.Cospan.isRestricted_mapContravariant_yoneda_of_right_eq_id`,
  `CategoryTheory.Arrow.Cospan.isRestricted_mapContravariant_yoneda_bool_of_right_eq_id`:
  contravariant exponentiation carries any pushout arrow cospan whose right leg has target identity
  to a restricted arrow correspondence span.
-/

@[expose] public section

section ArrowCospanOpposite

namespace CategoryTheory.Arrow

open Category Limits Opposite

variable {C : Type*} [Category* C] {D : Type*} [Category* D] {E : Type*} [Category* E]

/-- Raw data of an arrow cospan from `f` to `g` in `Arrow C`, consisting of an apex arrow
`apex : Arrow C` together with morphisms `leftLeg : f ⟶ apex` and `rightLeg : g ⟶ apex` in
`Arrow C`. Pushout and target-isomorphism conditions on the legs are imposed separately via
`CategoryTheory.Arrow.Cospan.IsPushoutLeft` and `CategoryTheory.Arrow.Cospan.IsRestricted`. -/
@[ext]
structure Cospan (f g : Arrow C) where
  /-- The apex arrow $h : Z_0 \to Z_1$ of the cospan. -/
  apex : Arrow C
  /-- The left leg $\ell : f \to h$ in `Arrow C`. -/
  leftLeg : f ⟶ apex
  /-- The right leg $r : g \to h$ in `Arrow C`. -/
  rightLeg : g ⟶ apex

/-- The apex of `Cospan.mk h α β` is `h`. -/
@[simp]
lemma Cospan.mk_apex {f g : Arrow C} (h : Arrow C) (α : f ⟶ h) (β : g ⟶ h) :
    (Cospan.mk h α β).apex = h := rfl

/-- The left leg of `Cospan.mk h α β` is `α`. -/
@[simp]
lemma Cospan.mk_leftLeg {f g : Arrow C} (h : Arrow C) (α : f ⟶ h) (β : g ⟶ h) :
    (Cospan.mk h α β).leftLeg = α := rfl

/-- The right leg of `Cospan.mk h α β` is `β`. -/
@[simp]
lemma Cospan.mk_rightLeg {f g : Arrow C} (h : Arrow C) (α : f ⟶ h) (β : g ⟶ h) :
    (Cospan.mk h α β).rightLeg = β := rfl

/-- An arrow cospan `K : Cospan f g` is a pushout arrow cospan if its left square is cocartesian
in `C`, exhibiting `K.apex.right` as a pushout of `f.hom` and `K.leftLeg.left`. -/
def Cospan.IsPushoutLeft {f g : Arrow C} (K : Cospan f g) : Prop :=
  IsPushout f.hom K.leftLeg.left K.leftLeg.right K.apex.hom

/-- Untagged definitional unfolding of `CategoryTheory.Arrow.Cospan.IsPushoutLeft`. -/
lemma Cospan.isPushoutLeft_def {f g : Arrow C} (K : Cospan f g) :
    K.IsPushoutLeft = IsPushout f.hom K.leftLeg.left K.leftLeg.right K.apex.hom := rfl

/-- Characterization of `CategoryTheory.Arrow.Cospan.IsPushoutLeft` as a pushout square in `C`. -/
@[simp, grind =]
lemma Cospan.isPushoutLeft_iff {f g : Arrow C} (K : Cospan f g) :
    K.IsPushoutLeft ↔ IsPushout f.hom K.leftLeg.left K.leftLeg.right K.apex.hom := Iff.rfl

/-- An arrow cospan `K : Cospan f g` is a restricted arrow cospan if its left square is
cocartesian in `C` (`K.IsPushoutLeft`) and its lower-right target morphism `K.rightLeg.right` is
an isomorphism in `C`. -/
def Cospan.IsRestricted {f g : Arrow C} (K : Cospan f g) : Prop :=
  K.IsPushoutLeft ∧ IsIso K.rightLeg.right

/-- Untagged definitional unfolding of `CategoryTheory.Arrow.Cospan.IsRestricted`. -/
lemma Cospan.isRestricted_def {f g : Arrow C} (K : Cospan f g) :
    K.IsRestricted = (K.IsPushoutLeft ∧ IsIso K.rightLeg.right) := rfl

/-- Characterization of `CategoryTheory.Arrow.Cospan.IsRestricted` as a pushout left square
together with an isomorphism on `K.rightLeg.right`. -/
@[simp, grind =]
lemma Cospan.isRestricted_iff {f g : Arrow C} (K : Cospan f g) :
    K.IsRestricted ↔ K.IsPushoutLeft ∧ IsIso K.rightLeg.right := Iff.rfl

/-- Every restricted arrow cospan is a pushout arrow cospan. -/
lemma Cospan.IsRestricted.isPushoutLeft {f g : Arrow C} {K : Cospan f g}
    (hK : K.IsRestricted) : K.IsPushoutLeft := hK.1

/-- Every restricted arrow cospan has an isomorphism as its lower-right target morphism. -/
lemma Cospan.IsRestricted.isIso_rightLeg_right {f g : Arrow C} {K : Cospan f g}
    (hK : K.IsRestricted) : IsIso K.rightLeg.right := hK.2

/-- The identity arrow cospan $(f, \mathrm{id}_f, \mathrm{id}_f)$ on `f : Arrow C`. -/
@[simps]
def Cospan.id (f : Arrow C) : Cospan f f where
  apex := f
  leftLeg := 𝟙 f
  rightLeg := 𝟙 f

/-- Untagged definitional unfolding of `CategoryTheory.Arrow.Cospan.id`. -/
lemma Cospan.id_def (f : Arrow C) : Cospan.id f = ⟨f, 𝟙 f, 𝟙 f⟩ := rfl

/-- The identity arrow cospan on any `f : Arrow C` is restricted. -/
theorem Cospan.isRestricted_id (f : Arrow C) : (Cospan.id f).IsRestricted :=
  ⟨IsPushout.id_vert f.hom, inferInstanceAs (IsIso (𝟙 f.right))⟩

/-- The canonical functor `(Arrow C)ᵒᵖ ⥤ Arrow Cᵒᵖ` sending an arrow $f : X_0 \to X_1$ to
$f^{\mathrm{op}} : X_1^{\mathrm{op}} \to X_0^{\mathrm{op}}$ and a commutative square
$(\alpha_0, \alpha_1) : f \to g$ to
$(\alpha_1^{\mathrm{op}}, \alpha_0^{\mathrm{op}}) : g^{\mathrm{op}} \to f^{\mathrm{op}}$. -/
@[simps]
def opFunctor : (Arrow C)ᵒᵖ ⥤ Arrow Cᵒᵖ where
  obj f := Arrow.mk f.unop.hom.op
  map φ := Arrow.homMk φ.unop.right.op φ.unop.left.op (by simp [← op_comp])

/-- Untagged definitional unfolding of `CategoryTheory.Arrow.opFunctor`. -/
lemma opFunctor_def :
    (opFunctor : (Arrow C)ᵒᵖ ⥤ Arrow Cᵒᵖ) =
      { obj := fun f ↦ Arrow.mk f.unop.hom.op
        map := fun φ ↦ Arrow.homMk φ.unop.right.op φ.unop.left.op (by simp [← op_comp]) } := rfl

/-- The canonical inverse functor `Arrow Cᵒᵖ ⥤ (Arrow C)ᵒᵖ` sending $g : Y_0 \to Y_1$ in `Cᵒᵖ` to
$(g^{\mathrm{unop}})^{\mathrm{op}}$. -/
@[simps]
def unopFunctor : Arrow Cᵒᵖ ⥤ (Arrow C)ᵒᵖ where
  obj g := Opposite.op (Arrow.mk g.hom.unop)
  map ψ := Opposite.op (Arrow.homMk ψ.right.unop ψ.left.unop
    (by simp [← unop_comp, congrArg Quiver.Hom.unop ψ.w.symm]))

/-- Untagged definitional unfolding of `CategoryTheory.Arrow.unopFunctor`. -/
lemma unopFunctor_def :
    (unopFunctor : Arrow Cᵒᵖ ⥤ (Arrow C)ᵒᵖ) =
      { obj := fun g ↦ Opposite.op (Arrow.mk g.hom.unop)
        map := fun ψ ↦ Opposite.op (Arrow.homMk ψ.right.unop ψ.left.unop
          (by simp [← unop_comp, congrArg Quiver.Hom.unop ψ.w.symm])) } := rfl

/-- The canonical isomorphism `Arrow.mk f.hom ≅ f` in `Arrow C`. -/
@[simps!]
def mkSelfIso (f : Arrow C) : Arrow.mk f.hom ≅ f where
  hom := Arrow.homMk (𝟙 f.left) (𝟙 f.right) (by simp)
  inv := Arrow.homMk (𝟙 f.left) (𝟙 f.right) (by simp)

/-- Untagged definitional unfolding of `CategoryTheory.Arrow.mkSelfIso`. -/
lemma mkSelfIso_def (f : Arrow C) :
    mkSelfIso f =
      { hom := Arrow.homMk (𝟙 f.left) (𝟙 f.right) (by simp)
        inv := Arrow.homMk (𝟙 f.left) (𝟙 f.right) (by simp) } := rfl

/-- The canonical equivalence of categories `(Arrow C)ᵒᵖ ≌ Arrow Cᵒᵖ` sending an arrow
$f : X_0 \to X_1$ to $f^{\mathrm{op}} : X_1^{\mathrm{op}} \to X_0^{\mathrm{op}}$ and a commutative
square $(\alpha_0, \alpha_1) : f \to g$ to
$(\alpha_1^{\mathrm{op}}, \alpha_0^{\mathrm{op}}) : g^{\mathrm{op}} \to f^{\mathrm{op}}$. -/
@[simps! unitIso_hom_app unitIso_inv_app counitIso_hom_app counitIso_inv_app]
def opEquivalence : (Arrow C)ᵒᵖ ≌ Arrow Cᵒᵖ where
  functor := opFunctor
  inverse := unopFunctor
  unitIso := NatIso.ofComponents (fun f ↦ Iso.op (mkSelfIso f.unop))
    (fun _ ↦ Quiver.Hom.unop_inj (by ext <;> simp [opFunctor, unopFunctor, mkSelfIso]))
  counitIso := NatIso.ofComponents (fun g ↦ mkSelfIso g)
    (fun _ ↦ by ext <;> simp [opFunctor, unopFunctor, mkSelfIso])
  functor_unitIso_comp _ := by ext <;> simp [opFunctor, unopFunctor, mkSelfIso]

/-- Untagged definitional unfolding of `CategoryTheory.Arrow.opEquivalence`. -/
lemma opEquivalence_def :
    (opEquivalence : (Arrow C)ᵒᵖ ≌ Arrow Cᵒᵖ) =
      { functor := opFunctor
        inverse := unopFunctor
        unitIso := NatIso.ofComponents (fun f ↦ Iso.op (mkSelfIso f.unop))
          (fun _ ↦ Quiver.Hom.unop_inj (by ext <;> simp [opFunctor, unopFunctor, mkSelfIso]))
        counitIso := NatIso.ofComponents (fun g ↦ mkSelfIso g)
          (fun _ ↦ by ext <;> simp [opFunctor, unopFunctor, mkSelfIso])
        functor_unitIso_comp := fun _ ↦ by ext <;> simp [opFunctor, unopFunctor, mkSelfIso] } :=
  rfl

/-- The forward functor of `CategoryTheory.Arrow.opEquivalence` is `opFunctor`. -/
@[simp, grind =]
lemma opEquivalence_functor : (opEquivalence (C := C)).functor = opFunctor := rfl

/-- The inverse functor of `CategoryTheory.Arrow.opEquivalence` is `unopFunctor`. -/
@[simp, grind =]
lemma opEquivalence_inverse : (opEquivalence (C := C)).inverse = unopFunctor := rfl

/-- The opposite arrow correspondence span in `Arrow Cᵒᵖ` associated to an arrow cospan `K` in
`Arrow C`. -/
@[simps]
def Cospan.toOpCorrSpan {f g : Arrow C} (K : Cospan f g) :
    CorrSpan (opFunctor.obj (Opposite.op f)) (opFunctor.obj (Opposite.op g)) where
  apex := opFunctor.obj (Opposite.op K.apex)
  leftLeg := opFunctor.map K.leftLeg.op
  rightLeg := opFunctor.map K.rightLeg.op

/-- Untagged definitional unfolding of `CategoryTheory.Arrow.Cospan.toOpCorrSpan`. -/
lemma Cospan.toOpCorrSpan_def {f g : Arrow C} (K : Cospan f g) :
    K.toOpCorrSpan =
      ⟨opFunctor.obj (Opposite.op K.apex), opFunctor.map K.leftLeg.op,
        opFunctor.map K.rightLeg.op⟩ := rfl

/-- Passing the identity arrow cospan to the opposite arrow correspondence span yields the identity
arrow correspondence span on `opFunctor.obj (Opposite.op f)`. -/
@[simp, grind =]
lemma Cospan.toOpCorrSpan_id (f : Arrow C) :
    (Cospan.id f).toOpCorrSpan = CorrSpan.id (opFunctor.obj (Opposite.op f)) := by
  rw [Cospan.id_def, Cospan.toOpCorrSpan_def, CorrSpan.id_def]
  simp only [Cospan.mk_apex, op_id, _root_.CategoryTheory.Functor.map_id]

/-- Contravariant functorial action of `F : Cᵒᵖ ⥤ D` turning an arrow cospan `K : Cospan f g` in
`C` into an arrow correspondence span in `D`. -/
@[simps!]
def Cospan.mapContravariant (F : Cᵒᵖ ⥤ D) {f g : Arrow C} (K : Cospan f g) :
    CorrSpan (F.mapArrow.obj (opFunctor.obj (Opposite.op f)))
      (F.mapArrow.obj (opFunctor.obj (Opposite.op g))) :=
  K.toOpCorrSpan.map F

/-- Untagged definitional unfolding of `CategoryTheory.Arrow.Cospan.mapContravariant`. -/
lemma Cospan.mapContravariant_def (F : Cᵒᵖ ⥤ D) {f g : Arrow C} (K : Cospan f g) :
    K.mapContravariant F = K.toOpCorrSpan.map F := rfl

/-- Mapping an arrow cospan contravariantly along `𝟭 Cᵒᵖ` recovers `K.toOpCorrSpan`. -/
@[simp, grind =]
lemma Cospan.mapContravariant_id_functor {f g : Arrow C} (K : Cospan f g) :
    K.mapContravariant (𝟭 Cᵒᵖ) = K.toOpCorrSpan :=
  K.toOpCorrSpan.map_id

/-- Contravariant mapping of an arrow cospan along `F ⋙ G` agrees with mapping along `F` and then
covariantly along `G`. -/
@[simp, grind =]
lemma Cospan.mapContravariant_comp (F : Cᵒᵖ ⥤ D) (G : D ⥤ E) {f g : Arrow C} (K : Cospan f g) :
    K.mapContravariant (F ⋙ G) = (K.mapContravariant F).map G :=
  K.toOpCorrSpan.map_comp F G

/-- An arrow cospan `K` in `C` is a pushout arrow cospan if and only if its opposite arrow
correspondence span `K.toOpCorrSpan` in `Cᵒᵖ` is a pullback arrow span. -/
theorem Cospan.isPushoutLeft_iff_toOpCorrSpan {f g : Arrow C} (K : Cospan f g) :
    K.IsPushoutLeft ↔ K.toOpCorrSpan.IsPullbackLeft := by
  simp only [Cospan.isPushoutLeft_iff, CorrSpan.isPullbackLeft_iff, toOpCorrSpan_leftLeg,
    opFunctor_map, homMk_left, homMk_right]
  exact IsPullback.op_iff.symm

/-- An arrow cospan `K` in `C` is a restricted arrow cospan if and only if its opposite arrow
correspondence span `K.toOpCorrSpan` in `Cᵒᵖ` is a restricted arrow correspondence span. -/
theorem Cospan.isRestricted_iff_toOpCorrSpan {f g : Arrow C} (K : Cospan f g) :
    K.IsRestricted ↔ K.toOpCorrSpan.IsRestricted := by
  rw [Cospan.isRestricted_iff, CorrSpan.isRestricted_iff, K.isPushoutLeft_iff_toOpCorrSpan]
  refine and_congr_right fun _ ↦ ?_
  simp only [Cospan.toOpCorrSpan_rightLeg, opFunctor_map, Quiver.Hom.unop_op, homMk_left]
  refine ⟨fun h ↦ ?_, fun h ↦ @isIso_of_op _ _ _ _ K.rightLeg.right h⟩
  have : IsIso K.rightLeg.right := h
  exact inferInstanceAs (IsIso K.rightLeg.right.op)

/-- Any functor `F : C ⥤ D` preserving the pullback of `S.leftLeg.right` and `f.hom` preserves
restricted arrow correspondence spans. -/
theorem CorrSpan.isRestricted_map (F : C ⥤ D) {f g : Arrow C} {S : CorrSpan f g}
    [PreservesLimit (cospan S.leftLeg.right f.hom) F] (hS : S.IsRestricted) :
    (S.map F).IsRestricted := by
  rw [CorrSpan.isRestricted_iff, CorrSpan.isPullbackLeft_iff]
  refine ⟨((CorrSpan.isPullbackLeft_iff S).mp hS.isPullbackLeft).map F, ?_⟩
  have : IsIso S.rightLeg.left := hS.isIso_rightLeg_left
  simp only [CorrSpan.map_rightLeg, _root_.CategoryTheory.Functor.mapArrow_map, homMk_left]
  exact inferInstanceAs (IsIso (F.map S.rightLeg.left))

/-- Any contravariant functor `F : Cᵒᵖ ⥤ D` preserving pullbacks carries every restricted arrow
cospan `K : Cospan f g` in `C` to a restricted arrow correspondence span `K.mapContravariant F`
in `D`. -/
theorem Cospan.isRestricted_mapContravariant (F : Cᵒᵖ ⥤ D)
    [PreservesLimitsOfShape WalkingCospan F] {f g : Arrow C} {K : Cospan f g}
    (hK : K.IsRestricted) :
    (K.mapContravariant F).IsRestricted :=
  CorrSpan.isRestricted_map F (K.isRestricted_iff_toOpCorrSpan.mp hK)


/-- A commutative cone over the relative mapping cospan
$M(A_0, Y) \xrightarrow{M(\mathrm{id}_{A_0}, \pi)} M(A_0, Z)
\xleftarrow{M(f^{\mathrm{op}}, \mathrm{id}_Z)} M(A_1, Z)$
associated to a bifunctor `M : Cᵒᵖ ⥤ D ⥤ D`, a morphism `π : Y ⟶ Z` in `D`, and an arrow
`f : Arrow C`. Universal pullback properties of the cone are expressed via the mixin class
`CategoryTheory.Arrow.RelativeMappingCone.IsPullbackCone`. -/
@[ext]
structure RelativeMappingCone (M : Cᵒᵖ ⥤ D ⥤ D) {Y Z : D} (π : Y ⟶ Z) (f : Arrow C) where
  /-- The apex object $P_\pi(f)$ in `D`. -/
  pt : D
  /-- First projection $p_Y : P_\pi(f) \to M(f.\mathrm{left}, Y)$. -/
  projY : pt ⟶ (M.obj (Opposite.op f.left)).obj Y
  /-- Second projection $p_Z : P_\pi(f) \to M(f.\mathrm{right}, Z)$. -/
  projZ : pt ⟶ (M.obj (Opposite.op f.right)).obj Z
  /-- Commutativity of the cone over $M(f.\mathrm{left}, \pi)$ and
  $M(f.\mathrm{hom}^{\mathrm{op}}, Z)$. -/
  w : projY ≫ (M.obj (Opposite.op f.left)).map π = projZ ≫ (M.map f.hom.op).app Z

/-- The apex object of `RelativeMappingCone.mk pt projY projZ w` is `pt`. -/
@[simp]
lemma RelativeMappingCone.mk_pt {M : Cᵒᵖ ⥤ D ⥤ D} {Y Z : D} (π : Y ⟶ Z) {f : Arrow C}
    (pt : D) (projY : pt ⟶ (M.obj (Opposite.op f.left)).obj Y)
    (projZ : pt ⟶ (M.obj (Opposite.op f.right)).obj Z)
    (w : projY ≫ (M.obj (Opposite.op f.left)).map π = projZ ≫ (M.map f.hom.op).app Z) :
    (RelativeMappingCone.mk (M := M) (π := π) (f := f) pt projY projZ w).pt = pt := rfl

/-- The first projection of `RelativeMappingCone.mk pt projY projZ w` is `projY`. -/
@[simp]
lemma RelativeMappingCone.mk_projY {M : Cᵒᵖ ⥤ D ⥤ D} {Y Z : D} (π : Y ⟶ Z) {f : Arrow C}
    (pt : D) (projY : pt ⟶ (M.obj (Opposite.op f.left)).obj Y)
    (projZ : pt ⟶ (M.obj (Opposite.op f.right)).obj Z)
    (w : projY ≫ (M.obj (Opposite.op f.left)).map π = projZ ≫ (M.map f.hom.op).app Z) :
    (RelativeMappingCone.mk (M := M) (π := π) (f := f) pt projY projZ w).projY = projY := rfl

/-- The second projection of `RelativeMappingCone.mk pt projY projZ w` is `projZ`. -/
@[simp]
lemma RelativeMappingCone.mk_projZ {M : Cᵒᵖ ⥤ D ⥤ D} {Y Z : D} (π : Y ⟶ Z) {f : Arrow C}
    (pt : D) (projY : pt ⟶ (M.obj (Opposite.op f.left)).obj Y)
    (projZ : pt ⟶ (M.obj (Opposite.op f.right)).obj Z)
    (w : projY ≫ (M.obj (Opposite.op f.left)).map π = projZ ≫ (M.map f.hom.op).app Z) :
    (RelativeMappingCone.mk (M := M) (π := π) (f := f) pt projY projZ w).projZ = projZ := rfl

/-- The `CategoryTheory.Limits.PullbackCone` in `D` underlying `P : RelativeMappingCone M π f`. -/
def RelativeMappingCone.toPullbackCone {M : Cᵒᵖ ⥤ D ⥤ D} {Y Z : D} {π : Y ⟶ Z} {f : Arrow C}
    (P : RelativeMappingCone M π f) :
    PullbackCone ((M.obj (Opposite.op f.left)).map π) ((M.map f.hom.op).app Z) :=
  PullbackCone.mk P.projY P.projZ P.w

/-- Untagged definitional unfolding of `CategoryTheory.Arrow.RelativeMappingCone.toPullbackCone`. -/
lemma RelativeMappingCone.toPullbackCone_def {M : Cᵒᵖ ⥤ D ⥤ D} {Y Z : D} {π : Y ⟶ Z}
    {f : Arrow C} (P : RelativeMappingCone M π f) :
    P.toPullbackCone = PullbackCone.mk P.projY P.projZ P.w := rfl

/-- The apex of `P.toPullbackCone` is `P.pt`. -/
@[simp, grind =]
lemma RelativeMappingCone.toPullbackCone_pt {M : Cᵒᵖ ⥤ D ⥤ D} {Y Z : D} {π : Y ⟶ Z}
    {f : Arrow C} (P : RelativeMappingCone M π f) : P.toPullbackCone.pt = P.pt := rfl

/-- The first projection of `P.toPullbackCone` is `P.projY`. -/
@[simp, grind =]
lemma RelativeMappingCone.toPullbackCone_fst {M : Cᵒᵖ ⥤ D ⥤ D} {Y Z : D} {π : Y ⟶ Z}
    {f : Arrow C} (P : RelativeMappingCone M π f) : P.toPullbackCone.fst = P.projY := rfl

/-- The second projection of `P.toPullbackCone` is `P.projZ`. -/
@[simp, grind =]
lemma RelativeMappingCone.toPullbackCone_snd {M : Cᵒᵖ ⥤ D ⥤ D} {Y Z : D} {π : Y ⟶ Z}
    {f : Arrow C} (P : RelativeMappingCone M π f) : P.toPullbackCone.snd = P.projZ := rfl

/-- The `CategoryTheory.Arrow.RelativeMappingCone` associated to a
`CategoryTheory.Limits.PullbackCone` over `M(f.left, π)` and `M(f.hom.op, Z)`. -/
@[simps]
def RelativeMappingCone.ofPullbackCone {M : Cᵒᵖ ⥤ D ⥤ D} {Y Z : D} {π : Y ⟶ Z} {f : Arrow C}
    (c : PullbackCone ((M.obj (Opposite.op f.left)).map π) ((M.map f.hom.op).app Z)) :
    RelativeMappingCone M π f where
  pt := c.pt
  projY := c.fst
  projZ := c.snd
  w := c.condition

/-- Untagged definitional unfolding of `CategoryTheory.Arrow.RelativeMappingCone.ofPullbackCone`. -/
lemma RelativeMappingCone.ofPullbackCone_def {M : Cᵒᵖ ⥤ D ⥤ D} {Y Z : D} {π : Y ⟶ Z}
    {f : Arrow C}
    (c : PullbackCone ((M.obj (Opposite.op f.left)).map π) ((M.map f.hom.op).app Z)) :
    ofPullbackCone c = ⟨c.pt, c.fst, c.snd, c.condition⟩ := rfl

/-- Round-trip identity `ofPullbackCone P.toPullbackCone = P`. -/
@[simp, grind =]
lemma RelativeMappingCone.ofPullbackCone_toPullbackCone {M : Cᵒᵖ ⥤ D ⥤ D} {Y Z : D}
    {π : Y ⟶ Z} {f : Arrow C} (P : RelativeMappingCone M π f) :
    ofPullbackCone P.toPullbackCone = P := by
  cases P
  rfl

/-- Canonical `CategoryTheory.Arrow.RelativeMappingCone` constructed from Mathlib's chosen
`Limits.pullback` whenever `HasPullback ((M.obj (op f.left)).map π) ((M.map f.hom.op).app Z)`
holds in `D`. -/
@[simps!]
noncomputable def RelativeMappingCone.ofHasPullback (M : Cᵒᵖ ⥤ D ⥤ D) {Y Z : D} (π : Y ⟶ Z)
    (f : Arrow C) [HasPullback ((M.obj (Opposite.op f.left)).map π) ((M.map f.hom.op).app Z)] :
    RelativeMappingCone M π f :=
  ofPullbackCone (pullback.cone ((M.obj (Opposite.op f.left)).map π) ((M.map f.hom.op).app Z))

/-- Untagged definitional unfolding of `CategoryTheory.Arrow.RelativeMappingCone.ofHasPullback`. -/
lemma RelativeMappingCone.ofHasPullback_def (M : Cᵒᵖ ⥤ D ⥤ D) {Y Z : D} (π : Y ⟶ Z)
    (f : Arrow C) [HasPullback ((M.obj (Opposite.op f.left)).map π) ((M.map f.hom.op).app Z)] :
    ofHasPullback M π f =
      ofPullbackCone
        (pullback.cone ((M.obj (Opposite.op f.left)).map π) ((M.map f.hom.op).app Z)) := rfl

/-- Propositional mixin asserting that `P : RelativeMappingCone M π f` exhibits `P.pt` as a
pullback of `M(f.left, π)` and `M(f.hom.op, Z)` in `D`. -/
class RelativeMappingCone.IsPullbackCone {M : Cᵒᵖ ⥤ D ⥤ D} {Y Z : D} {π : Y ⟶ Z} {f : Arrow C}
    (P : RelativeMappingCone M π f) : Prop where
  /-- The underlying square is cartesian in `D`. -/
  isPullback : IsPullback P.projY P.projZ
    ((M.obj (Opposite.op f.left)).map π) ((M.map f.hom.op).app Z)

/-- Characterization of `CategoryTheory.Arrow.RelativeMappingCone.IsPullbackCone` as an
`IsPullback` square in `D`. -/
@[simp, grind =]
lemma RelativeMappingCone.isPullbackCone_iff {M : Cᵒᵖ ⥤ D ⥤ D} {Y Z : D} {π : Y ⟶ Z}
    {f : Arrow C} (P : RelativeMappingCone M π f) :
    P.IsPullbackCone ↔
      IsPullback P.projY P.projZ
        ((M.obj (Opposite.op f.left)).map π) ((M.map f.hom.op).app Z) :=
  ⟨fun h ↦ h.isPullback, fun h ↦ ⟨h⟩⟩

/-- A relative mapping cone `P` satisfies `CategoryTheory.Arrow.RelativeMappingCone.IsPullbackCone`
if and only if its underlying `CategoryTheory.Limits.PullbackCone` is a limit cone in `D`. -/
theorem RelativeMappingCone.isPullbackCone_iff_nonempty_isLimit
    {M : Cᵒᵖ ⥤ D ⥤ D} {Y Z : D} {π : Y ⟶ Z} {f : Arrow C} (P : RelativeMappingCone M π f) :
    P.IsPullbackCone ↔ Nonempty (IsLimit P.toPullbackCone) := by
  rw [P.isPullbackCone_iff]
  exact ⟨fun h ↦ ⟨h.isLimit⟩, fun ⟨h⟩ ↦ IsPullback.of_isLimit h⟩

namespace RelativeMappingCone

/-- Whenever `HasPullback ((M.obj (op f.left)).map π) ((M.map f.hom.op).app Z)` holds in `D`,
`RelativeMappingCone.ofHasPullback M π f` is a pullback cone. -/
instance instIsPullbackConeOfHasPullback (M : Cᵒᵖ ⥤ D ⥤ D) {Y Z : D}
    (π : Y ⟶ Z) (f : Arrow C)
    [HasPullback ((M.obj (Opposite.op f.left)).map π) ((M.map f.hom.op).app Z)] :
    (ofHasPullback M π f).IsPullbackCone :=
  ⟨IsPullback.of_hasPullback _ _⟩

end RelativeMappingCone

/-- Given a relative mapping pullback cone `P : RelativeMappingCone M π f` (`[P.IsPullbackCone]`)
for `f : Arrow C`, the canonical comparison morphism
$\mu_\pi(f) : M(f.\mathrm{right}, Y) \to P_\pi(f)$ in `D`. -/
noncomputable def RelativeMappingCone.comparisonHom {M : Cᵒᵖ ⥤ D ⥤ D} {Y Z : D} {π : Y ⟶ Z}
    {f : Arrow C} (P : RelativeMappingCone M π f) [P.IsPullbackCone] :
    (M.obj (Opposite.op f.right)).obj Y ⟶ P.pt :=
  (IsPullbackCone.isPullback (P := P)).lift ((M.map f.hom.op).app Y)
    ((M.obj (Opposite.op f.right)).map π) ((M.map f.hom.op).naturality π).symm

/-- Untagged definitional unfolding of `CategoryTheory.Arrow.RelativeMappingCone.comparisonHom`. -/
lemma RelativeMappingCone.comparisonHom_def {M : Cᵒᵖ ⥤ D ⥤ D} {Y Z : D} {π : Y ⟶ Z}
    {f : Arrow C} (P : RelativeMappingCone M π f) [P.IsPullbackCone] :
    P.comparisonHom =
      (IsPullbackCone.isPullback (P := P)).lift ((M.map f.hom.op).app Y)
        ((M.obj (Opposite.op f.right)).map π) ((M.map f.hom.op).naturality π).symm := rfl

/-- Composing `P.comparisonHom` with `P.projY` yields `(M.map f.hom.op).app Y`. -/
@[reassoc (attr := simp), grind =]
lemma RelativeMappingCone.comparisonHom_projY {M : Cᵒᵖ ⥤ D ⥤ D} {Y Z : D} {π : Y ⟶ Z}
    {f : Arrow C} (P : RelativeMappingCone M π f) [P.IsPullbackCone] :
    P.comparisonHom ≫ P.projY = (M.map f.hom.op).app Y :=
  (IsPullbackCone.isPullback (P := P)).lift_fst _ _ _

/-- Composing `P.comparisonHom` with `P.projZ` yields `(M.obj (Opposite.op f.right)).map π`. -/
@[reassoc (attr := simp), grind =]
lemma RelativeMappingCone.comparisonHom_projZ {M : Cᵒᵖ ⥤ D ⥤ D} {Y Z : D} {π : Y ⟶ Z}
    {f : Arrow C} (P : RelativeMappingCone M π f) [P.IsPullbackCone] :
    P.comparisonHom ≫ P.projZ = (M.obj (Opposite.op f.right)).map π :=
  (IsPullbackCone.isPullback (P := P)).lift_snd _ _ _

/-- The relative mapping comparison arrow $\mu_\pi(f)$ in `Arrow D`. -/
noncomputable abbrev RelativeMappingCone.comparisonArrow {M : Cᵒᵖ ⥤ D ⥤ D} {Y Z : D}
    {π : Y ⟶ Z} {f : Arrow C} (P : RelativeMappingCone M π f) [P.IsPullbackCone] : Arrow D :=
  Arrow.mk P.comparisonHom

/-- Untagged definitional unfolding of
`CategoryTheory.Arrow.RelativeMappingCone.comparisonArrow`. -/
lemma RelativeMappingCone.comparisonArrow_def {M : Cᵒᵖ ⥤ D ⥤ D} {Y Z : D} {π : Y ⟶ Z}
    {f : Arrow C} (P : RelativeMappingCone M π f) [P.IsPullbackCone] :
    P.comparisonArrow = Arrow.mk P.comparisonHom := rfl

/-- Given a morphism `α : f ⟶ g` in `Arrow C` and relative mapping cones `Pf`
(`[Pf.IsPullbackCone]`) and `Pg`, the induced contravariant morphism `Pg.pt ⟶ Pf.pt` on relative
mapping pullbacks in `D`. -/
noncomputable def RelativeMappingCone.pullbackMap {M : Cᵒᵖ ⥤ D ⥤ D} {Y Z : D} {π : Y ⟶ Z}
    {f g : Arrow C} (Pf : RelativeMappingCone M π f) [Pf.IsPullbackCone]
    (Pg : RelativeMappingCone M π g) (α : f ⟶ g) : Pg.pt ⟶ Pf.pt :=
  (IsPullbackCone.isPullback (P := Pf)).lift
    (Pg.projY ≫ (M.map α.left.op).app Y) (Pg.projZ ≫ (M.map α.right.op).app Z) (by
      rw [assoc, ← (M.map α.left.op).naturality π, ← assoc, Pg.w, assoc, ← NatTrans.comp_app,
        ← M.map_comp, ← op_comp, Arrow.w α, op_comp, M.map_comp, NatTrans.comp_app, assoc])

/-- Untagged definitional unfolding of `CategoryTheory.Arrow.RelativeMappingCone.pullbackMap`. -/
lemma RelativeMappingCone.pullbackMap_def {M : Cᵒᵖ ⥤ D ⥤ D} {Y Z : D} {π : Y ⟶ Z}
    {f g : Arrow C} (Pf : RelativeMappingCone M π f) [Pf.IsPullbackCone]
    (Pg : RelativeMappingCone M π g) (α : f ⟶ g) :
    Pf.pullbackMap Pg α =
      (IsPullbackCone.isPullback (P := Pf)).lift
        (Pg.projY ≫ (M.map α.left.op).app Y) (Pg.projZ ≫ (M.map α.right.op).app Z) (by
          rw [assoc, ← (M.map α.left.op).naturality π, ← assoc, Pg.w, assoc, ← NatTrans.comp_app,
            ← M.map_comp, ← op_comp, Arrow.w α, op_comp, M.map_comp, NatTrans.comp_app, assoc]) :=
  rfl

/-- Composing `Pf.pullbackMap Pg α` with `Pf.projY` yields `Pg.projY ≫ (M.map α.left.op).app Y`. -/
@[reassoc (attr := simp), grind =]
lemma RelativeMappingCone.pullbackMap_projY {M : Cᵒᵖ ⥤ D ⥤ D} {Y Z : D} {π : Y ⟶ Z}
    {f g : Arrow C} (Pf : RelativeMappingCone M π f) [Pf.IsPullbackCone]
    (Pg : RelativeMappingCone M π g) (α : f ⟶ g) :
    Pf.pullbackMap Pg α ≫ Pf.projY = Pg.projY ≫ (M.map α.left.op).app Y :=
  (IsPullbackCone.isPullback (P := Pf)).lift_fst _ _ _

/-- Composing `Pf.pullbackMap Pg α` with `Pf.projZ` yields
`Pg.projZ ≫ (M.map α.right.op).app Z`. -/
@[reassoc (attr := simp), grind =]
lemma RelativeMappingCone.pullbackMap_projZ {M : Cᵒᵖ ⥤ D ⥤ D} {Y Z : D} {π : Y ⟶ Z}
    {f g : Arrow C} (Pf : RelativeMappingCone M π f) [Pf.IsPullbackCone]
    (Pg : RelativeMappingCone M π g) (α : f ⟶ g) :
    Pf.pullbackMap Pg α ≫ Pf.projZ = Pg.projZ ≫ (M.map α.right.op).app Z :=
  (IsPullbackCone.isPullback (P := Pf)).lift_snd _ _ _

/-- Functorial identity law for `CategoryTheory.Arrow.RelativeMappingCone.pullbackMap`. -/
@[simp, grind =]
lemma RelativeMappingCone.pullbackMap_id {M : Cᵒᵖ ⥤ D ⥤ D} {Y Z : D} {π : Y ⟶ Z}
    {f : Arrow C} (Pf : RelativeMappingCone M π f) [Pf.IsPullbackCone] :
    Pf.pullbackMap Pf (𝟙 f) = 𝟙 Pf.pt := by
  refine (IsPullbackCone.isPullback (P := Pf)).hom_ext ?_ ?_ <;> simp

/-- Contravariant composition law for `CategoryTheory.Arrow.RelativeMappingCone.pullbackMap`. -/
@[reassoc (attr := simp), grind =]
lemma RelativeMappingCone.pullbackMap_comp {M : Cᵒᵖ ⥤ D ⥤ D} {Y Z : D} {π : Y ⟶ Z}
    {f g h : Arrow C} (Pf : RelativeMappingCone M π f) [Pf.IsPullbackCone]
    (Pg : RelativeMappingCone M π g) [Pg.IsPullbackCone]
    (Ph : RelativeMappingCone M π h) (α : f ⟶ g) (β : g ⟶ h) :
    Pg.pullbackMap Ph β ≫ Pf.pullbackMap Pg α = Pf.pullbackMap Ph (α ≫ β) := by
  refine (IsPullbackCone.isPullback (P := Pf)).hom_ext ?_ ?_ <;> simp [op_comp]

/-- The contravariant morphism $\mu_\pi(\alpha) : \mu_\pi(g) \to \mu_\pi(f)$ in `Arrow D`
induced by `α : f ⟶ g` in `Arrow C`. -/
@[simps!]
noncomputable def RelativeMappingCone.mapArrowHom {M : Cᵒᵖ ⥤ D ⥤ D} {Y Z : D} {π : Y ⟶ Z}
    {f g : Arrow C} (Pf : RelativeMappingCone M π f) [Pf.IsPullbackCone]
    (Pg : RelativeMappingCone M π g) [Pg.IsPullbackCone] (α : f ⟶ g) :
    Pg.comparisonArrow ⟶ Pf.comparisonArrow :=
  Arrow.homMk ((M.map α.right.op).app Y) (Pf.pullbackMap Pg α) (by
    dsimp only [comparisonArrow, mk_hom]
    refine (IsPullbackCone.isPullback (P := Pf)).hom_ext ?_ ?_
    · simp only [assoc, pullbackMap_projY, comparisonHom_projY_assoc, comparisonHom_projY,
        ← NatTrans.comp_app, ← M.map_comp, ← op_comp, Arrow.w α]
    · simp only [assoc, pullbackMap_projZ, comparisonHom_projZ_assoc, comparisonHom_projZ,
        NatTrans.naturality])

/-- Untagged definitional unfolding of `CategoryTheory.Arrow.RelativeMappingCone.mapArrowHom`. -/
lemma RelativeMappingCone.mapArrowHom_def {M : Cᵒᵖ ⥤ D ⥤ D} {Y Z : D} {π : Y ⟶ Z}
    {f g : Arrow C} (Pf : RelativeMappingCone M π f) [Pf.IsPullbackCone]
    (Pg : RelativeMappingCone M π g) [Pg.IsPullbackCone] (α : f ⟶ g) :
    Pf.mapArrowHom Pg α =
      Arrow.homMk ((M.map α.right.op).app Y) (Pf.pullbackMap Pg α)
        (Arrow.w (Pf.mapArrowHom Pg α)) := rfl

/-- Functorial identity law for `CategoryTheory.Arrow.RelativeMappingCone.mapArrowHom`. -/
@[simp, grind =]
lemma RelativeMappingCone.mapArrowHom_id {M : Cᵒᵖ ⥤ D ⥤ D} {Y Z : D} {π : Y ⟶ Z}
    {f : Arrow C} (Pf : RelativeMappingCone M π f) [Pf.IsPullbackCone] :
    Pf.mapArrowHom Pf (𝟙 f) = 𝟙 Pf.comparisonArrow := by
  ext <;> simp

/-- Contravariant composition law for `CategoryTheory.Arrow.RelativeMappingCone.mapArrowHom`. -/
@[reassoc (attr := simp), grind =]
lemma RelativeMappingCone.mapArrowHom_comp {M : Cᵒᵖ ⥤ D ⥤ D} {Y Z : D} {π : Y ⟶ Z}
    {f g h : Arrow C} (Pf : RelativeMappingCone M π f) [Pf.IsPullbackCone]
    (Pg : RelativeMappingCone M π g) [Pg.IsPullbackCone]
    (Ph : RelativeMappingCone M π h) [Ph.IsPullbackCone] (α : f ⟶ g) (β : g ⟶ h) :
    Pg.mapArrowHom Ph β ≫ Pf.mapArrowHom Pg α = Pf.mapArrowHom Ph (α ≫ β) := by
  ext <;> simp [op_comp]

/-- The arrow correspondence span from $\mu_\pi(f)$ to $\mu_\pi(g)$ in `Arrow D` induced by an
arrow cospan `K : Cospan f g` in `Arrow C`. -/
@[simps]
noncomputable def RelativeMappingCone.corrSpanOfCospan {M : Cᵒᵖ ⥤ D ⥤ D} {Y Z : D}
    {π : Y ⟶ Z} {f g : Arrow C} (K : Cospan f g)
    (Pf : RelativeMappingCone M π f) [Pf.IsPullbackCone]
    (Pg : RelativeMappingCone M π g) [Pg.IsPullbackCone]
    (Ph : RelativeMappingCone M π K.apex) [Ph.IsPullbackCone] :
    CorrSpan Pf.comparisonArrow Pg.comparisonArrow where
  apex := Ph.comparisonArrow
  leftLeg := Pf.mapArrowHom Ph K.leftLeg
  rightLeg := Pg.mapArrowHom Ph K.rightLeg

/-- Untagged definitional unfolding of
`CategoryTheory.Arrow.RelativeMappingCone.corrSpanOfCospan`. -/
lemma RelativeMappingCone.corrSpanOfCospan_def {M : Cᵒᵖ ⥤ D ⥤ D} {Y Z : D}
    {π : Y ⟶ Z} {f g : Arrow C} (K : Cospan f g)
    (Pf : RelativeMappingCone M π f) [Pf.IsPullbackCone]
    (Pg : RelativeMappingCone M π g) [Pg.IsPullbackCone]
    (Ph : RelativeMappingCone M π K.apex) [Ph.IsPullbackCone] :
    RelativeMappingCone.corrSpanOfCospan K Pf Pg Ph =
      ⟨Ph.comparisonArrow, Pf.mapArrowHom Ph K.leftLeg, Pg.mapArrowHom Ph K.rightLeg⟩ := rfl


/-- If `M(-, Y)` and `M(-, Z)` carry pushouts in `C` to pullbacks in `D`, then for every pushout
square `α : f ⟶ h` in `Arrow C`, the induced relative mapping square `Pf.mapArrowHom Ph α` is a
pullback square in `D`. -/
theorem RelativeMappingCone.isPullback_mapArrowHom_of_isPushout
    {M : Cᵒᵖ ⥤ D ⥤ D} {Y Z : D} {π : Y ⟶ Z}
    [PreservesLimitsOfShape WalkingCospan (M.flip.obj Y)]
    [PreservesLimitsOfShape WalkingCospan (M.flip.obj Z)]
    {f h : Arrow C} (Pf : RelativeMappingCone M π f) [Pf.IsPullbackCone]
    (Ph : RelativeMappingCone M π h) [Ph.IsPullbackCone]
    {α : f ⟶ h} (hα : IsPushout f.hom α.left α.right h.hom) :
    IsPullback Ph.comparisonArrow.hom (Pf.mapArrowHom Ph α).left
      (Pf.mapArrowHom Ph α).right Pf.comparisonArrow.hom := by
  have hY : IsPullback ((M.map h.hom.op).app Y) ((M.map α.right.op).app Y)
      ((M.map α.left.op).app Y) ((M.map f.hom.op).app Y) := hα.op.map (M.flip.obj Y)
  have hZ : IsPullback ((M.map h.hom.op).app Z) ((M.map α.right.op).app Z)
      ((M.map α.left.op).app Z) ((M.map f.hom.op).app Z) := hα.op.map (M.flip.obj Z)
  refine IsPullback.mk' (Arrow.w (Pf.mapArrowHom Ph α)).symm
    (fun T φ φ' h₁ h₂ ↦ ?_) (fun T x y hxy ↦ ?_)
  · refine hY.hom_ext ?_ h₂
    simpa only [comparisonArrow, mk_hom, assoc, comparisonHom_projY] using h₁ =≫ Ph.projY
  · have hxyY : (x ≫ Ph.projY) ≫ (M.map α.left.op).app Y = y ≫ (M.map f.hom.op).app Y := by
      simpa only [comparisonArrow, mk_hom, mapArrowHom_right, assoc, pullbackMap_projY,
        comparisonHom_projY] using hxy =≫ Pf.projY
    let z : T ⟶ (M.obj (Opposite.op h.right)).obj Y := hY.lift (x ≫ Ph.projY) y hxyY
    refine ⟨z, ?_, hY.lift_snd (x ≫ Ph.projY) y hxyY⟩
    refine (IsPullbackCone.isPullback (P := Ph)).hom_ext ?_ ?_
    · simp only [comparisonArrow, mk_hom, assoc, comparisonHom_projY]
      exact hY.lift_fst (x ≫ Ph.projY) y hxyY
    · simp only [comparisonArrow, mk_hom, assoc, comparisonHom_projZ]
      refine hZ.hom_ext ?_ ?_
      · rw [assoc, (M.map h.hom.op).naturality π, ← assoc,
          hY.lift_fst (x ≫ Ph.projY) y hxyY, assoc, Ph.w, assoc]
      · rw [assoc, (M.map α.right.op).naturality π, ← assoc,
          hY.lift_snd (x ≫ Ph.projY) y hxyY, ← Pf.comparisonHom_projZ, ← assoc]
        simpa only [comparisonArrow, mk_hom, mapArrowHom_right, assoc, pullbackMap_projZ] using
          (hxy =≫ Pf.projZ).symm

/-- If the target morphism `β.right` of `β : g ⟶ h` in `Arrow C` is an isomorphism in `C`, then the
source component of `Pg.mapArrowHom Ph β` is an isomorphism in `D`. -/
theorem RelativeMappingCone.isIso_mapArrowHom_left_of_isIso
    {M : Cᵒᵖ ⥤ D ⥤ D} {Y Z : D} {π : Y ⟶ Z}
    {g h : Arrow C} (Pg : RelativeMappingCone M π g) [Pg.IsPullbackCone]
    (Ph : RelativeMappingCone M π h) [Ph.IsPullbackCone]
    (β : g ⟶ h) [IsIso β.right] :
    IsIso (Pg.mapArrowHom Ph β).left := by
  simp only [mapArrowHom_left]
  infer_instance

/-- Every restricted arrow cospan `K : Cospan f g` in `C` with relative mapping pullback cones `Pf`,
`Pg`, and `Ph` induces a restricted arrow correspondence span in `D` whenever `M(-, Y)` and
`M(-, Z)` carry pushouts in `C` to pullbacks in `D`. -/
theorem RelativeMappingCone.isRestricted_corrSpan_of_cospan
    {M : Cᵒᵖ ⥤ D ⥤ D} {Y Z : D} {π : Y ⟶ Z}
    [PreservesLimitsOfShape WalkingCospan (M.flip.obj Y)]
    [PreservesLimitsOfShape WalkingCospan (M.flip.obj Z)]
    {f g : Arrow C} {K : Cospan f g} (hK : K.IsRestricted)
    (Pf : RelativeMappingCone M π f) [Pf.IsPullbackCone]
    (Pg : RelativeMappingCone M π g) [Pg.IsPullbackCone]
    (Ph : RelativeMappingCone M π K.apex) [Ph.IsPullbackCone] :
    (RelativeMappingCone.corrSpanOfCospan K Pf Pg Ph).IsRestricted := by
  rw [CorrSpan.isRestricted_iff, CorrSpan.isPullbackLeft_iff]
  refine ⟨RelativeMappingCone.isPullback_mapArrowHom_of_isPushout Pf Ph hK.isPushoutLeft, ?_⟩
  have : IsIso K.rightLeg.right := hK.isIso_rightLeg_right
  exact RelativeMappingCone.isIso_mapArrowHom_left_of_isIso Pg Ph K.rightLeg


/-- If both the source square and the target square of a commutative square in `Arrow C` are
pushout squares in `C`, then the square in `Arrow C` is a pushout square. -/
theorem isPushout_of_levelwise {Z X Y P : Arrow C}
    {f : Z ⟶ X} {g : Z ⟶ Y} {inl : X ⟶ P} {inr : Y ⟶ P}
    (hL : IsPushout f.left g.left inl.left inr.left)
    (hR : IsPushout f.right g.right inl.right inr.right) :
    IsPushout f g inl inr := by
  refine IsPushout.mk' (by ext <;> [exact hL.w; exact hR.w])
    (fun T φ φ' h₁ h₂ ↦ ?_) (fun T a b hab ↦ ?_)
  · ext
    · exact hL.hom_ext (congrArg Hom.left h₁) (congrArg Hom.left h₂)
    · exact hR.hom_ext (congrArg Hom.right h₁) (congrArg Hom.right h₂)
  · have habL : f.left ≫ a.left = g.left ≫ b.left := congrArg Hom.left hab
    have habR : f.right ≫ a.right = g.right ≫ b.right := congrArg Hom.right hab
    have hw : hL.desc a.left b.left habL ≫ T.hom = P.hom ≫ hR.desc a.right b.right habR := by
      refine hL.hom_ext ?_ ?_
      · rw [← assoc, hL.inl_desc, Arrow.w a, ← assoc, Arrow.w inl, assoc, hR.inl_desc]
      · rw [← assoc, hL.inr_desc, Arrow.w b, ← assoc, Arrow.w inr, assoc, hR.inr_desc]
    exact ⟨Arrow.homMk _ _ hw, by ext <;> simp, by ext <;> simp⟩

/-- Given a relative morphism $(\eta_0, \mathrm{id}_S) : (B \xrightarrow{u} S) \to
(B' \xrightarrow{u'} S)$ in `Arrow C` and a pushout $(Q, i_1, i_2)$ of
$B' \xleftarrow{\eta_0} B \xrightarrow{\eta_0} B'$ in `C` with induced map $u'' : Q \to S$
satisfying $i_1 \gg u'' = u'$ and $i_2 \gg u'' = u'$, the co-Čech square in `Arrow C` is a
pushout square. -/
theorem isPushout_cocech_of_target_id {B B' Q S : C}
    {u : B ⟶ S} {u' : B' ⟶ S} {u'' : Q ⟶ S}
    {η₀ : B ⟶ B'} {i₁ i₂ : B' ⟶ Q}
    (hη : η₀ ≫ u' = u) (hi₁ : i₁ ≫ u'' = u') (hi₂ : i₂ ≫ u'' = u')
    (hpo : IsPushout η₀ η₀ i₁ i₂) :
    IsPushout
      (Arrow.homMk' η₀ (𝟙 S) (by simp [hη]) : Arrow.mk u ⟶ Arrow.mk u')
      (Arrow.homMk' η₀ (𝟙 S) (by simp [hη]) : Arrow.mk u ⟶ Arrow.mk u')
      (Arrow.homMk' i₁ (𝟙 S) (by simp [hi₁]) : Arrow.mk u' ⟶ Arrow.mk u'')
      (Arrow.homMk' i₂ (𝟙 S) (by simp [hi₂]) : Arrow.mk u' ⟶ Arrow.mk u'') :=
  isPushout_of_levelwise hpo (IsPushout.id_vert (𝟙 S))

/-- Under a bifunctor `M : Cᵒᵖ ⥤ D ⥤ D` whose first-variable fibers `M(-, Y)` and `M(-, Z)` carry
pushouts in `C` to pullbacks in `D`, the co-Čech pushout square of a target-identity morphism
$(\eta_0, \mathrm{id}_S) : u \to u'$ maps under
`CategoryTheory.Arrow.RelativeMappingCone.pullbackMap` to a Čech kernel-pair pullback square in
`D`. -/
theorem RelativeMappingCone.isKernelPair_cech_of_cocech
    {M : Cᵒᵖ ⥤ D ⥤ D} {Y Z : D} {π : Y ⟶ Z}
    [PreservesLimitsOfShape WalkingCospan (M.flip.obj Y)]
    [PreservesLimitsOfShape WalkingCospan (M.flip.obj Z)]
    {B B' Q S : C} {u : B ⟶ S} {u' : B' ⟶ S} {u'' : Q ⟶ S}
    {η₀ : B ⟶ B'} {i₁ i₂ : B' ⟶ Q}
    (hη : η₀ ≫ u' = u) (hi₁ : i₁ ≫ u'' = u') (hi₂ : i₂ ≫ u'' = u')
    (hpo : IsPushout η₀ η₀ i₁ i₂)
    (Pu : RelativeMappingCone M π (Arrow.mk u)) [Pu.IsPullbackCone]
    (Pu' : RelativeMappingCone M π (Arrow.mk u')) [Pu'.IsPullbackCone]
    (Pu'' : RelativeMappingCone M π (Arrow.mk u'')) [Pu''.IsPullbackCone] :
    IsKernelPair
      (Pu.pullbackMap Pu' (Arrow.homMk' η₀ (𝟙 S) (by simp [hη])))
      (Pu'.pullbackMap Pu'' (Arrow.homMk' i₁ (𝟙 S) (by simp [hi₁])))
      (Pu'.pullbackMap Pu'' (Arrow.homMk' i₂ (𝟙 S) (by simp [hi₂]))) := by
  have hY : IsPullback ((M.map i₂.op).app Y) ((M.map i₁.op).app Y)
      ((M.map η₀.op).app Y) ((M.map η₀.op).app Y) := hpo.op.map (M.flip.obj Y)
  have hZ : IsPullback ((M.map i₂.op).app Z) ((M.map i₁.op).app Z)
      ((M.map η₀.op).app Z) ((M.map η₀.op).app Z) := hpo.op.map (M.flip.obj Z)
  have hPuPB : IsPullback Pu.projY Pu.projZ ((M.obj (op B)).map π) ((M.map u.op).app Z) :=
    IsPullbackCone.isPullback (P := Pu)
  have hPu'PB : IsPullback Pu'.projY Pu'.projZ ((M.obj (op B')).map π) ((M.map u'.op).app Z) :=
    IsPullbackCone.isPullback (P := Pu')
  have hPu''PB : IsPullback Pu''.projY Pu''.projZ ((M.obj (op Q)).map π) ((M.map u''.op).app Z) :=
    IsPullbackCone.isPullback (P := Pu'')
  have hidS : (M.map (𝟙 S).op).app Z = 𝟙 ((M.obj (op S)).obj Z) := by
    simp only [op_id, M.map_id, NatTrans.id_app]
  have hpYα : Pu.pullbackMap Pu' (Arrow.homMk' η₀ (𝟙 S) (by simp [hη])) ≫ Pu.projY =
      Pu'.projY ≫ (M.map η₀.op).app Y := by simp only [pullbackMap_projY, homMk'_left]
  have hpZα : Pu.pullbackMap Pu' (Arrow.homMk' η₀ (𝟙 S) (by simp [hη])) ≫ Pu.projZ = Pu'.projZ := by
    rw [Pu.pullbackMap_projZ Pu']; simp only [mk_right, homMk'_right, hidS, comp_id]
  have hpY₁ : Pu'.pullbackMap Pu'' (Arrow.homMk' i₁ (𝟙 S) (by simp [hi₁])) ≫ Pu'.projY =
      Pu''.projY ≫ (M.map i₁.op).app Y := by simp only [pullbackMap_projY, homMk'_left]
  have hpZ₁ : Pu'.pullbackMap Pu'' (Arrow.homMk' i₁ (𝟙 S) (by simp [hi₁])) ≫ Pu'.projZ =
      Pu''.projZ := by
    rw [Pu'.pullbackMap_projZ Pu'']; simp only [mk_right, homMk'_right, hidS, comp_id]
  have hpY₂ : Pu'.pullbackMap Pu'' (Arrow.homMk' i₂ (𝟙 S) (by simp [hi₂])) ≫ Pu'.projY =
      Pu''.projY ≫ (M.map i₂.op).app Y := by simp only [pullbackMap_projY, homMk'_left]
  have hpZ₂ : Pu'.pullbackMap Pu'' (Arrow.homMk' i₂ (𝟙 S) (by simp [hi₂])) ≫ Pu'.projZ =
      Pu''.projZ := by
    rw [Pu'.pullbackMap_projZ Pu'']; simp only [mk_right, homMk'_right, hidS, comp_id]
  have hw : Pu'.pullbackMap Pu'' (Arrow.homMk' i₁ (𝟙 S) (by simp [hi₁])) ≫
        Pu.pullbackMap Pu' (Arrow.homMk' η₀ (𝟙 S) (by simp [hη])) =
      Pu'.pullbackMap Pu'' (Arrow.homMk' i₂ (𝟙 S) (by simp [hi₂])) ≫
        Pu.pullbackMap Pu' (Arrow.homMk' η₀ (𝟙 S) (by simp [hη])) := by
    refine hPuPB.hom_ext ?_ ?_
    · rw [assoc, hpYα, ← assoc, hpY₁, assoc, ← NatTrans.comp_app, ← M.map_comp, ← op_comp, hpo.w,
        op_comp, M.map_comp, NatTrans.comp_app, ← assoc, ← hpY₂, assoc, ← hpYα, assoc]
    · rw [assoc, hpZα, hpZ₁, assoc, hpZα, hpZ₂]
  refine IsPullback.mk' hw (fun T φ φ' h₁ h₂ ↦ ?_) (fun T a b hab ↦ ?_)
  · refine hPu''PB.hom_ext (hY.hom_ext ?_ ?_) ?_
    · simpa only [assoc, hpY₂] using h₂ =≫ Pu'.projY
    · simpa only [assoc, hpY₁] using h₁ =≫ Pu'.projY
    · simpa only [assoc, hpZ₁] using h₁ =≫ Pu'.projZ
  · have habY :
        (b ≫ Pu'.projY) ≫ (M.map η₀.op).app Y = (a ≫ Pu'.projY) ≫ (M.map η₀.op).app Y := by
      simpa only [assoc, hpYα] using hab.symm =≫ Pu.projY
    have habZ : a ≫ Pu'.projZ = b ≫ Pu'.projZ := by
      simpa only [assoc, hpZα] using hab =≫ Pu.projZ
    let yQ : T ⟶ (M.obj (op Q)).obj Y := hY.lift (b ≫ Pu'.projY) (a ≫ Pu'.projY) habY
    have hyZ : yQ ≫ (M.obj (op Q)).map π = (a ≫ Pu'.projZ) ≫ (M.map u''.op).app Z := by
      refine hZ.hom_ext ?_ ?_
      · rw [assoc, (M.map i₂.op).naturality π, ← assoc,
          hY.lift_fst (b ≫ Pu'.projY) (a ≫ Pu'.projY) habY, assoc, hPu'PB.w, ← reassoc_of% habZ,
          assoc, assoc, ← NatTrans.comp_app, ← M.map_comp, ← op_comp, hi₂]
      · rw [assoc, (M.map i₁.op).naturality π, ← assoc,
          hY.lift_snd (b ≫ Pu'.projY) (a ≫ Pu'.projY) habY, assoc, hPu'PB.w, assoc, assoc,
          ← NatTrans.comp_app, ← M.map_comp, ← op_comp, hi₁]
    refine ⟨hPu''PB.lift yQ (a ≫ Pu'.projZ) hyZ, ?_, ?_⟩
    · refine hPu'PB.hom_ext ?_ ?_
      · rw [assoc, hpY₁, ← assoc, hPu''PB.lift_fst yQ (a ≫ Pu'.projZ) hyZ]
        exact hY.lift_snd (b ≫ Pu'.projY) (a ≫ Pu'.projY) habY
      · rw [assoc, hpZ₁]; exact hPu''PB.lift_snd yQ (a ≫ Pu'.projZ) hyZ
    · refine hPu'PB.hom_ext ?_ ?_
      · rw [assoc, hpY₂, ← assoc, hPu''PB.lift_fst yQ (a ≫ Pu'.projZ) hyZ]
        exact hY.lift_fst (b ≫ Pu'.projY) (a ≫ Pu'.projY) habY
      · rw [assoc, hpZ₂, ← habZ]; exact hPu''PB.lift_snd yQ (a ≫ Pu'.projZ) hyZ
open ConcreteCategory

/-- In any category `C`, every pushout arrow cospan `K : Cospan f g` (`hpo : K.IsPushoutLeft`)
whose right-leg target component `K.rightLeg.right` is an isomorphism maps under the contravariant
hom-functor `yoneda.obj W` to a restricted arrow correspondence span in `Type*`. -/
theorem Cospan.isRestricted_mapContravariant_yoneda_of_isIso
    {C : Type*} [Category* C] (W : C) {f g : Arrow C} {K : Cospan f g}
    (hpo : K.IsPushoutLeft) [IsIso K.rightLeg.right] :
    (K.mapContravariant (yoneda.obj W)).IsRestricted :=
  K.isRestricted_mapContravariant (yoneda.obj W) ⟨hpo, inferInstance⟩

/-- In any category `C`, any pushout arrow cospan `K : Cospan f g` (`hpo : K.IsPushoutLeft`) whose
right leg has target identity (`htgt : K.apex.right = g.right` and
`K.rightLeg.right ≫ eqToHom htgt = 𝟙 g.right`) maps under the contravariant hom-functor
`yoneda.obj W` to a restricted arrow correspondence span in `Type*`. -/
theorem Cospan.isRestricted_mapContravariant_yoneda_of_right_eq_id
    {C : Type*} [Category* C] (W : C) {f g : Arrow C} {K : Cospan f g}
    (htgt : K.apex.right = g.right)
    (hpo : K.IsPushoutLeft)
    (hid : K.rightLeg.right ≫ eqToHom htgt = 𝟙 g.right) :
    (K.mapContravariant (yoneda.obj W)).IsRestricted := by
  have : IsIso K.rightLeg.right := by
    have hcomp : IsIso (K.rightLeg.right ≫ eqToHom htgt) := by
      rw [hid]; infer_instance
    exact IsIso.of_isIso_comp_right K.rightLeg.right (eqToHom htgt)
  exact K.isRestricted_mapContravariant_yoneda_of_isIso W hpo

/-- In `Type 0`, any pushout arrow cospan `K` whose right leg has target identity
(`K.apex.right = g.right` and `K.rightLeg.right ≫ eqToHom htgt = 𝟙 g.right`) maps under
contravariant exponentiation `yoneda.obj Bool` ($\mathrm{Map}(-, \mathbf{2})$) to a restricted
arrow correspondence span. -/
theorem Cospan.isRestricted_mapContravariant_yoneda_bool_of_right_eq_id
    {f g : Arrow (Type 0)} {K : Cospan f g}
    (htgt : K.apex.right = g.right)
    (hpo : K.IsPushoutLeft)
    (hid : K.rightLeg.right ≫ eqToHom htgt = 𝟙 g.right) :
    (K.mapContravariant (yoneda.obj Bool)).IsRestricted :=
  K.isRestricted_mapContravariant_yoneda_of_right_eq_id Bool htgt hpo hid

/-- In `Type 0`, the arrow cospan `(Arrow.mk (𝟙 Bool), 𝟙 _, (ι, ι))` from `Arrow.mk (𝟙 Bool)` to
`Arrow.mk (𝟙 Unit)` along the inclusion `ι : Unit ⟶ Bool` is a pushout arrow cospan. -/
theorem Cospan.isPushoutLeft_id_bool_unit :
    (Cospan.mk (Arrow.mk (𝟙 Bool)) (𝟙 (Arrow.mk (𝟙 Bool)))
      (Arrow.homMk' (↾Function.const Unit false) (↾Function.const Unit false) rfl :
        Arrow.mk (𝟙 Unit) ⟶ Arrow.mk (𝟙 Bool))).IsPushoutLeft :=
  IsPushout.id_vert (𝟙 Bool)

/-- In `Type 0`, the arrow cospan `(Arrow.mk (𝟙 Bool), 𝟙 _, (ι, ι))` from `Arrow.mk (𝟙 Bool)` to
`Arrow.mk (𝟙 Unit)` along the inclusion `ι : Unit ⟶ Bool` is not a restricted arrow cospan. -/
theorem Cospan.not_isRestricted_id_bool_unit :
    ¬ (Cospan.mk (Arrow.mk (𝟙 Bool)) (𝟙 (Arrow.mk (𝟙 Bool)))
      (Arrow.homMk' (↾Function.const Unit false) (↾Function.const Unit false) rfl :
        Arrow.mk (𝟙 Unit) ⟶ Arrow.mk (𝟙 Bool))).IsRestricted := by
  simp only [Cospan.isRestricted_iff, homMk'_right]
  intro h
  obtain ⟨_, hu⟩ := ((isIso_iff_bijective _).mp h.2).2 true
  exact Bool.false_ne_true hu

/-- In `Type 0`, the arrow cospan `(Arrow.mk (𝟙 Bool), (ι, 𝟙 Bool), 𝟙 _)` from `Arrow.mk ι` to
`Arrow.mk (𝟙 Bool)` has an isomorphism as its lower-right target morphism. -/
theorem Cospan.isIso_rightLeg_right_incl_unit_bool :
    IsIso (Cospan.mk (Arrow.mk (𝟙 Bool))
      (Arrow.homMk' (↾Function.const Unit false) (𝟙 Bool) rfl :
        Arrow.mk (↾Function.const Unit false) ⟶ Arrow.mk (𝟙 Bool))
      (𝟙 (Arrow.mk (𝟙 Bool)))).rightLeg.right :=
  inferInstanceAs (IsIso (𝟙 Bool))

/-- In `Type 0`, the arrow cospan `(Arrow.mk (𝟙 Bool), (ι, 𝟙 Bool), 𝟙 _)` from `Arrow.mk ι` to
`Arrow.mk (𝟙 Bool)` is not a pushout arrow cospan. -/
theorem Cospan.not_isPushoutLeft_incl_unit_bool :
    ¬ (Cospan.mk (Arrow.mk (𝟙 Bool))
      (Arrow.homMk' (↾Function.const Unit false) (𝟙 Bool) rfl :
        Arrow.mk (↾Function.const Unit false) ⟶ Arrow.mk (𝟙 Bool))
      (𝟙 (Arrow.mk (𝟙 Bool)))).IsPushoutLeft := by
  simp only [Cospan.isPushoutLeft_iff, Cospan.mk_apex, mk_hom, homMk'_left, homMk'_right]
  intro hpo
  let a : Bool ⟶ Bool := ↾fun x ↦ x
  let b : Bool ⟶ Bool := ↾fun _ ↦ false
  have heq : a = b := (hpo.inl_desc a b rfl).symm.trans (hpo.inr_desc a b rfl)
  exact Bool.false_ne_true (congrArg (fun φ : Bool ⟶ Bool ↦ φ true) heq).symm

/-- Non-vacuity witness for `CategoryTheory.Arrow.Cospan.IsPushoutLeft` on `[Nontrivial]` arrows in
`Type 0`. -/
theorem Cospan.exists_isPushoutLeft :
    ∃ f g : Arrow (Type 0),
      Nontrivial f.left ∧ Nontrivial f.right ∧ Nontrivial g.left ∧ Nontrivial g.right ∧
        ∃ K : Cospan f g, K.IsPushoutLeft :=
  ⟨Arrow.mk (𝟙 Bool), Arrow.mk (𝟙 Bool), inferInstanceAs (Nontrivial Bool),
    inferInstanceAs (Nontrivial Bool), inferInstanceAs (Nontrivial Bool),
    inferInstanceAs (Nontrivial Bool), Cospan.id (Arrow.mk (𝟙 Bool)),
    (Cospan.isRestricted_id (Arrow.mk (𝟙 Bool))).isPushoutLeft⟩

/-- Non-tautology witness for `CategoryTheory.Arrow.Cospan.IsPushoutLeft` on `[Nontrivial]` arrows
in `Type 0` (witnessed by a cospan whose lower-right target morphism is an isomorphism). -/
theorem Cospan.exists_not_isPushoutLeft :
    ∃ f g : Arrow (Type 0),
      Nontrivial f.left ∧ Nontrivial f.right ∧ Nontrivial g.left ∧ Nontrivial g.right ∧
        ∃ K : Cospan f g, IsIso K.rightLeg.right ∧ ¬ K.IsPushoutLeft := by
  let f0 : Bool ⟶ Bool × Bool := ↾fun b ↦ (b, false)
  refine ⟨Arrow.mk f0, Arrow.mk (𝟙 (Bool × Bool)),
    inferInstanceAs (Nontrivial Bool), inferInstanceAs (Nontrivial (Bool × Bool)),
    inferInstanceAs (Nontrivial (Bool × Bool)), inferInstanceAs (Nontrivial (Bool × Bool)),
    Cospan.mk (Arrow.mk (𝟙 (Bool × Bool)))
      (Arrow.homMk' f0 (𝟙 (Bool × Bool)) rfl) (𝟙 (Arrow.mk (𝟙 (Bool × Bool)))),
    inferInstanceAs (IsIso (𝟙 (Bool × Bool))), ?_⟩
  simp only [Cospan.isPushoutLeft_iff, Cospan.mk_apex, mk_hom, homMk'_left, homMk'_right]
  intro hpo
  let a : Bool × Bool ⟶ Bool := ↾_root_.Prod.snd
  let b : Bool × Bool ⟶ Bool := ↾fun _ ↦ false
  have heq : a = b := (hpo.inl_desc a b rfl).symm.trans (hpo.inr_desc a b rfl)
  exact Bool.false_ne_true (congrArg (fun φ : Bool × Bool ⟶ Bool ↦ φ (false, true)) heq).symm

/-- Non-vacuity witness for `CategoryTheory.Arrow.Cospan.IsRestricted` on `[Nontrivial]` arrows in
`Type 0`. -/
theorem Cospan.exists_isRestricted :
    ∃ f g : Arrow (Type 0),
      Nontrivial f.left ∧ Nontrivial f.right ∧ Nontrivial g.left ∧ Nontrivial g.right ∧
        ∃ K : Cospan f g, K.IsRestricted :=
  ⟨Arrow.mk (𝟙 Bool), Arrow.mk (𝟙 Bool), inferInstanceAs (Nontrivial Bool),
    inferInstanceAs (Nontrivial Bool), inferInstanceAs (Nontrivial Bool),
    inferInstanceAs (Nontrivial Bool), Cospan.id (Arrow.mk (𝟙 Bool)),
    Cospan.isRestricted_id (Arrow.mk (𝟙 Bool))⟩

/-- Non-tautology witness for `CategoryTheory.Arrow.Cospan.IsRestricted` on `[Nontrivial]` arrows
in `Type 0` (witnessed by a pushout arrow cospan that is not restricted). -/
theorem Cospan.exists_not_isRestricted :
    ∃ f g : Arrow (Type 0),
      Nontrivial f.left ∧ Nontrivial f.right ∧ Nontrivial g.left ∧ Nontrivial g.right ∧
        ∃ K : Cospan f g, K.IsPushoutLeft ∧ ¬ K.IsRestricted := by
  let f0 : Bool ⟶ Bool × Bool := ↾fun b ↦ (b, false)
  refine ⟨Arrow.mk (𝟙 (Bool × Bool)), Arrow.mk (𝟙 Bool),
    inferInstanceAs (Nontrivial (Bool × Bool)), inferInstanceAs (Nontrivial (Bool × Bool)),
    inferInstanceAs (Nontrivial Bool), inferInstanceAs (Nontrivial Bool),
    Cospan.mk (Arrow.mk (𝟙 (Bool × Bool))) (𝟙 (Arrow.mk (𝟙 (Bool × Bool))))
      (Arrow.homMk' f0 f0 rfl),
    IsPushout.id_vert (𝟙 (Bool × Bool)), ?_⟩
  simp only [Cospan.isRestricted_iff, homMk'_right]
  intro h
  obtain ⟨_, hb⟩ := ((isIso_iff_bijective _).mp h.2).2 (false, true)
  exact Bool.false_ne_true (congrArg _root_.Prod.snd hb : false = true)

/-- Non-vacuity witness for `CategoryTheory.Arrow.RelativeMappingCone.IsPullbackCone` on
`[Nontrivial]` objects and internal-hom bifunctor `coyoneda` in `Type 0`. -/
theorem RelativeMappingCone.exists_isPullbackCone :
    ∃ (M : (Type 0)ᵒᵖ ⥤ Type 0 ⥤ Type 0) (Y Z : Type 0),
      Nontrivial Y ∧ Nontrivial Z ∧
        ∃ (π : Y ⟶ Z) (f : Arrow (Type 0)),
          Nontrivial f.left ∧ Nontrivial f.right ∧
            ∃ P : RelativeMappingCone M π f, Nontrivial P.pt ∧ P.IsPullbackCone := by
  let M : (Type 0)ᵒᵖ ⥤ Type 0 ⥤ Type 0 := coyoneda
  let π : Bool × Bool ⟶ Bool := ↾_root_.Prod.fst
  let f0 : Bool ⟶ Bool × Bool := ↾fun b ↦ (b, false)
  let f : Arrow (Type 0) := Arrow.mk f0
  let P : RelativeMappingCone M π f := RelativeMappingCone.ofHasPullback M π f
  have hnt : Nontrivial P.pt := by
    let c1 := (M.obj (op f.left)).map π
    let c2 := (M.map f.hom.op).app Bool
    let p : Bool ⟶ pullback c1 c2 :=
      pullback.lift (↾fun b ↦ (↾Function.const Bool (false, b)))
        (↾Function.const Bool (↾Function.const (Bool × Bool) false)) rfl
    refine ⟨⟨p false, p true, fun heq ↦ ?_⟩⟩
    have hcomp := pullback.lift_fst (f := c1) (g := c2)
      (↾fun b : Bool ↦ (↾Function.const Bool (false, b)))
      (↾Function.const Bool (↾Function.const (Bool × Bool) false)) rfl
    have hf0 := ConcreteCategory.congr_hom hcomp false
    have hf1 := ConcreteCategory.congr_hom hcomp true
    simp only [ConcreteCategory.comp_apply] at hf0 hf1
    have heq' : (pullback.fst c1 c2) (p false) = (pullback.fst c1 c2) (p true) :=
      congrArg (ConcreteCategory.hom (pullback.fst c1 c2)) heq
    have hfn := hf0.symm.trans (heq'.trans hf1)
    exact Bool.false_ne_true (congrArg _root_.Prod.snd (ConcreteCategory.congr_hom hfn true))
  exact ⟨M, Bool × Bool, Bool, inferInstance, inferInstance,
    π, f, inferInstanceAs (Nontrivial Bool), inferInstanceAs (Nontrivial (Bool × Bool)),
    P, hnt, inferInstance⟩

/-- Non-tautology witness for `CategoryTheory.Arrow.RelativeMappingCone.IsPullbackCone` on
`[Nontrivial]` objects and internal-hom bifunctor `coyoneda` in `Type 0`. -/
theorem RelativeMappingCone.exists_not_isPullbackCone :
    ∃ (M : (Type 0)ᵒᵖ ⥤ Type 0 ⥤ Type 0) (Y Z : Type 0),
      Nontrivial Y ∧ Nontrivial Z ∧
        ∃ (π : Y ⟶ Z) (f : Arrow (Type 0)),
          Nontrivial f.left ∧ Nontrivial f.right ∧
            ∃ P : RelativeMappingCone M π f, Nontrivial P.pt ∧ ¬ P.IsPullbackCone := by
  let M : (Type 0)ᵒᵖ ⥤ Type 0 ⥤ Type 0 := coyoneda
  let constFalseHom : Bool ⟶ (Bool ⟶ Bool) := ↾Function.const Bool (↾Function.const Bool false)
  refine ⟨M, Bool, Bool, inferInstance, inferInstance, 𝟙 Bool, Arrow.mk (𝟙 Bool),
    inferInstanceAs (Nontrivial Bool), inferInstanceAs (Nontrivial Bool),
    ⟨Bool, constFalseHom, constFalseHom, rfl⟩, inferInstance, ?_⟩
  rw [RelativeMappingCone.isPullbackCone_iff]
  intro hpb
  let c : Bool ⟶ (Bool ⟶ Bool) := ↾Function.const Bool (𝟙 Bool)
  have hlift := hpb.lift_fst c c rfl
  have h1 := ConcreteCategory.congr_hom hlift true
  have h2 := ConcreteCategory.congr_hom h1 true
  exact Bool.false_ne_true h2

end CategoryTheory.Arrow

end ArrowCospanOpposite
