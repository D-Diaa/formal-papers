module

public import PaperLib.AlgebraicGeometry.PerverseSheaves.AbelianHeart.Cohomology
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Triangulated.Opposite.OpOp
public import Mathlib.CategoryTheory.Triangulated.TStructure.TExact
public import TauCeti.CategoryTheory.Shift.CommShift

/-!
# Heart Functoriality, Contravariant Self-Duality, and Derived-Category Witnesses

This module develops functoriality of the abelian heart under `t`-exact triangulated functors
(`Functor.mapHeart`, `Functor.mapHeartEquivalence`), contravariant heart self-duality
(`Functor.dualHeart`, `Functor.dualHeartEquivalenceOfQuasiInverse`,
`Functor.dualHeartEquivalenceOfInvolutive`), and concrete derived-category heart witnesses over
fields and `ℚ` establishing non-degeneracy and shift non-exactness.

## Main declarations

- `CategoryTheory.Functor.mapHeart`, `mapHeartCompιIso`, `mapHeartIsoCompHeartCohomology₀`,
  `mapHeart_shortExact`, `instPreservesHomologyMapHeart`, `instPreservesFiniteLimitsMapHeart`,
  `instPreservesFiniteColimitsMapHeart`, `tExact_op`, `tExact_comp`, `mapHeartEquivalence`.
- `CategoryTheory.Functor.instTExactOpOp`, `dualHeart`, `instPreservesFiniteLimitsDualHeart`,
  `instPreservesFiniteColimitsDualHeart`, `dualHeart_op_shortExact`,
  `dualHeartEquivalenceOfQuasiInverse`, `dualHeartEquivalenceOfInvolutive`.
- `CategoryTheory.Triangulated.TStructure.shiftFunctor_isTriangulated`,
  `exists_not_isNonDegenerate`, `derivedCategory_isNonDegenerate`,
  `derivedCategory_singleFunctor_zero_self_mem_heart`,
  `derivedCategory_singleFunctor_zero_self_not_isZero`,
  `derivedCategory_singleFunctor_zero_self_shift_one_not_mem_heart`,
  `derivedCategory_shiftFunctor_one_not_tExact`, `derivedCategory_field_heart_witness`,
  `derivedCategory_rat_heart_witness`.
-/

@[expose] public section

universe w v u v₁ u₁ v₂ u₂

open CategoryTheory Category Limits Pretriangulated Triangulated ZeroObject Preadditive
open scoped CategoryTheory.Pretriangulated.Opposite

/-! ### Exact heart functors of `t`-exact functors and contravariant heart self-duality -/

namespace CategoryTheory.Functor

section MapHeart

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Preadditive C] [Preadditive D] [HasZeroObject C] [HasZeroObject D]
  [HasShift C ℤ] [HasShift D ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

section SingleMapHeart

variable (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
  (t₁ : TStructure C) (t₂ : TStructure D) [F.TExact t₁ t₂]

/-- A `t`-exact triangulated functor `F : C ⥤ D` restricts directly to an additive functor
`F.mapHeart t₁ t₂ : t₁.heart.FullSubcategory ⥤ t₂.heart.FullSubcategory` between hearts. -/
noncomputable def mapHeart : t₁.heart.FullSubcategory ⥤ t₂.heart.FullSubcategory :=
  t₂.heart.lift (t₁.heart.ι ⋙ F) fun X ↦ by
    obtain ⟨_, _⟩ := (t₁.mem_heart_iff X.obj).1 X.2
    exact (t₂.mem_heart_iff (F.obj X.obj)).2
      ⟨RightTExact.isLE_obj F t₁ t₂ X.obj 0, LeftTExact.isGE_obj F t₁ t₂ X.obj 0⟩
  deriving Functor.Additive

/-- Definitional unfolding of `F.mapHeart t₁ t₂`. -/
lemma mapHeart_def :
    F.mapHeart t₁ t₂ = t₂.heart.lift (t₁.heart.ι ⋙ F) fun X ↦ by
      obtain ⟨_, _⟩ := (t₁.mem_heart_iff X.obj).1 X.2
      exact (t₂.mem_heart_iff (F.obj X.obj)).2
        ⟨RightTExact.isLE_obj F t₁ t₂ X.obj 0, LeftTExact.isGE_obj F t₁ t₂ X.obj 0⟩ := rfl

/-- The underlying object in `D` of `(F.mapHeart t₁ t₂).obj X` is `F.obj X.obj`. -/
@[simp, grind =]
lemma mapHeart_obj_obj (X : t₁.heart.FullSubcategory) :
    ((F.mapHeart t₁ t₂).obj X).obj = F.obj X.obj := rfl

/-- The underlying morphism in `D` of `(F.mapHeart t₁ t₂).map f` is `F.map f.hom`. -/
@[simp, grind =]
lemma mapHeart_map_hom {X Y : t₁.heart.FullSubcategory} (f : X ⟶ Y) :
    ((F.mapHeart t₁ t₂).map f).hom = F.map f.hom := rfl

/-- Canonical natural isomorphism `F.mapHeart t₁ t₂ ⋙ t₂.heart.ι ≅ t₁.heart.ι ⋙ F`. -/
noncomputable def mapHeartCompιIso : F.mapHeart t₁ t₂ ⋙ t₂.heart.ι ≅ t₁.heart.ι ⋙ F :=
  t₂.heart.liftCompιIso _ _

/-- When `D` is triangulated, `F.mapHeart t₁ t₂` is naturally isomorphic to the composite
`t₁.heart.ι ⋙ F ⋙ t₂.heartCohomology₀` (`H^0_{t_2} ∘ F ∘ ι_1`). -/
noncomputable def mapHeartIsoCompHeartCohomology₀ [CategoryTheory.IsTriangulated D] :
    F.mapHeart t₁ t₂ ≅ t₁.heart.ι ⋙ F ⋙ t₂.heartCohomology₀ :=
  (Functor.rightUnitor _).symm ≪≫
    isoWhiskerLeft (F.mapHeart t₁ t₂) t₂.ιCompHeartCohomology₀Iso.symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (F.mapHeartCompιIso t₁ t₂) t₂.heartCohomology₀ ≪≫ Functor.associator _ _ _

/-- When both `C` and `D` are triangulated, `F.mapHeart t₁ t₂` preserves short exact sequences
between the abelian hearts. -/
theorem mapHeart_shortExact [CategoryTheory.IsTriangulated C] [CategoryTheory.IsTriangulated D]
    {S : ShortComplex t₁.heart.FullSubcategory} (hS : S.ShortExact) :
    (S.map (F.mapHeart t₁ t₂)).ShortExact := by
  obtain ⟨δ, hT⟩ := (t₁.heart_shortExact_iff_exists_distTriang S).1 hS
  exact (t₂.heart_shortExact_iff_exists_distTriang _).2
    ⟨F.map δ ≫ (F.commShiftIso (1 : ℤ)).hom.app S.X₁.obj, F.map_distinguished _ hT⟩

/-- When `C` and `D` are triangulated, the heart functor `F.mapHeart t₁ t₂` of a `t`-exact
triangulated functor preserves homology. -/
noncomputable instance instPreservesHomologyMapHeart
    [CategoryTheory.IsTriangulated C] [CategoryTheory.IsTriangulated D] :
    (F.mapHeart t₁ t₂).PreservesHomology :=
  ((F.mapHeart t₁ t₂).exact_tfae.out 1 3).1 fun _ hS ↦ F.mapHeart_shortExact t₁ t₂ hS

/-- When `C` and `D` are triangulated, the heart functor `F.mapHeart t₁ t₂` of a `t`-exact
triangulated functor preserves finite limits. -/
noncomputable instance instPreservesFiniteLimitsMapHeart
    [CategoryTheory.IsTriangulated C] [CategoryTheory.IsTriangulated D] :
    PreservesFiniteLimits (F.mapHeart t₁ t₂) :=
  (F.mapHeart t₁ t₂).preservesFiniteLimits_of_preservesHomology

/-- When `C` and `D` are triangulated, the heart functor `F.mapHeart t₁ t₂` of a `t`-exact
triangulated functor preserves finite colimits. -/
noncomputable instance instPreservesFiniteColimitsMapHeart
    [CategoryTheory.IsTriangulated C] [CategoryTheory.IsTriangulated D] :
    PreservesFiniteColimits (F.mapHeart t₁ t₂) :=
  (F.mapHeart t₁ t₂).preservesFiniteColimits_of_preservesHomology

/-- If `F : C ⥤ D` is `t`-exact from `t₁` to `t₂`, then `F.op : Cᵒᵖ ⥤ Dᵒᵖ` is `t`-exact from
`t₁.op` to `t₂.op`. -/
lemma tExact_op : F.op.TExact t₁.op t₂.op :=
  { rightTExact := RightTExact.mk F.op t₁.op t₂.op fun X hX ↦ by
      rw [TStructure.op_isLE_iff, neg_zero] at hX ⊢; exact LeftTExact.isGE_obj F t₁ t₂ X.unop 0
    leftTExact := LeftTExact.mk F.op t₁.op t₂.op fun X hX ↦ by
      rw [TStructure.op_isGE_iff, neg_zero] at hX ⊢; exact RightTExact.isLE_obj F t₁ t₂ X.unop 0 }

end SingleMapHeart

/-- Composition of `t`-exact triangulated functors is `t`-exact. -/
lemma tExact_comp {E : Type*} [Category* E] [Preadditive E] [HasZeroObject E] [HasShift E ℤ]
    [∀ (n : ℤ), (shiftFunctor E n).Additive] [Pretriangulated E]
    (F : C ⥤ D) (G : D ⥤ E) [CommShift F ℤ] [IsTriangulated F]
    [CommShift G ℤ] [IsTriangulated G]
    (t₁ : TStructure C) (t₂ : TStructure D) (t₃ : TStructure E)
    [F.TExact t₁ t₂] [G.TExact t₂ t₃] :
    (F ⋙ G).TExact t₁ t₃ :=
  { rightTExact := RightTExact.mk _ _ _ fun X _ ↦ by
      have := RightTExact.isLE_obj F t₁ t₂ X 0
      exact RightTExact.isLE_obj G t₂ t₃ (F.obj X) 0
    leftTExact := LeftTExact.mk _ _ _ fun X _ ↦ by
      have := LeftTExact.isGE_obj F t₁ t₂ X 0
      exact LeftTExact.isGE_obj G t₂ t₃ (F.obj X) 0 }

section MapHeartEquiv

variable (F : C ⥤ D) (G : D ⥤ C) [CommShift F ℤ] [IsTriangulated F]
  [CommShift G ℤ] [IsTriangulated G] (t₁ : TStructure C) (t₂ : TStructure D)
  [F.TExact t₁ t₂] [G.TExact t₂ t₁] (η : 𝟭 C ≅ F ⋙ G) (ε : G ⋙ F ≅ 𝟭 D)

/-- Given functors `F : C ⥤ D` and `G : D ⥤ C` that are both `t`-exact and form mutually
quasi-inverse functors (`η : 𝟭 C ≅ F ⋙ G` and `ε : G ⋙ F ≅ 𝟭 D`), their induced heart functors
upgrade to an equivalence of categories `t₁.heart.FullSubcategory ≌ t₂.heart.FullSubcategory`. -/
noncomputable def mapHeartEquivalence : t₁.heart.FullSubcategory ≌ t₂.heart.FullSubcategory :=
  Equivalence.mk (F.mapHeart t₁ t₂) (G.mapHeart t₂ t₁)
    ((t₁.heart.fullyFaithfulι.whiskeringRight _).preimageIso (t₁.heart.ι.isoWhiskerLeft η))
    ((t₂.heart.fullyFaithfulι.whiskeringRight _).preimageIso (t₂.heart.ι.isoWhiskerLeft ε))

/-- The forward functor of `mapHeartEquivalence F G t₁ t₂ η ε` is `F.mapHeart t₁ t₂`. -/
@[simp, grind =]
lemma mapHeartEquivalence_functor :
    (mapHeartEquivalence F G t₁ t₂ η ε).functor = F.mapHeart t₁ t₂ := rfl

/-- The inverse functor of `mapHeartEquivalence F G t₁ t₂ η ε` is `G.mapHeart t₂ t₁`. -/
@[simp, grind =]
lemma mapHeartEquivalence_inverse :
    (mapHeartEquivalence F G t₁ t₂ η ε).inverse = G.mapHeart t₂ t₁ := rfl

end MapHeartEquiv

end MapHeart

section DualHeart

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The canonical double-opposite functor `opOp C : C ⥤ Cᵒᵖᵒᵖ` is `t`-exact from `t` to
`t.op.op`. -/
instance instTExactOpOp (t : TStructure C) : (opOp C).TExact t t.op.op :=
  { rightTExact := RightTExact.mk _ _ _ fun X hX ↦ by
      rwa [TStructure.op_isLE_iff, TStructure.op_isGE_iff, neg_zero, neg_zero]
    leftTExact := LeftTExact.mk _ _ _ fun X hX ↦ by
      rwa [TStructure.op_isGE_iff, TStructure.op_isLE_iff, neg_zero, neg_zero] }

section SingleDualHeart

variable (D : Cᵒᵖ ⥤ C) [D.CommShift ℤ] [D.IsTriangulated] (t : TStructure C) [D.TExact t.op t]

/-- Contravariant heart functor `D^♡ : (t.heart.FullSubcategory)ᵒᵖ ⥤ t.heart.FullSubcategory`
induced by a contravariant triangulated functor `D : Cᵒᵖ ⥤ C` that is `t`-exact from `t.op` to `t`
(i.e. exchanging `C^{≤ 0}` and `C^{≥ 0}`). -/
noncomputable def dualHeart : (t.heart.FullSubcategory)ᵒᵖ ⥤ t.heart.FullSubcategory :=
  t.heartOpEquivalence.functor ⋙ D.mapHeart t.op t
  deriving Functor.Additive

/-- Definitional unfolding of `D.dualHeart t`. -/
lemma dualHeart_def : D.dualHeart t = t.heartOpEquivalence.functor ⋙ D.mapHeart t.op t := rfl

/-- The underlying object in `C` of `(D.dualHeart t).obj X` is `D.obj (Opposite.op X.unop.obj)`. -/
@[simp, grind =]
lemma dualHeart_obj_obj (X : (t.heart.FullSubcategory)ᵒᵖ) :
    ((D.dualHeart t).obj X).obj = D.obj (Opposite.op X.unop.obj) := rfl

/-- The underlying morphism in `C` of `(D.dualHeart t).map f` is `D.map f.unop.hom.op`. -/
@[simp, grind =]
lemma dualHeart_map_hom {X Y : (t.heart.FullSubcategory)ᵒᵖ} (f : X ⟶ Y) :
    ((D.dualHeart t).map f).hom = D.map f.unop.hom.op := rfl

/-- When `C` is triangulated, `D.dualHeart t` preserves finite limits. -/
noncomputable instance instPreservesFiniteLimitsDualHeart [CategoryTheory.IsTriangulated C] :
    PreservesFiniteLimits (D.dualHeart t) :=
  comp_preservesFiniteLimits t.heartOpEquivalence.functor (D.mapHeart t.op t)

/-- When `C` is triangulated, `D.dualHeart t` preserves finite colimits. -/
noncomputable instance instPreservesFiniteColimitsDualHeart [CategoryTheory.IsTriangulated C] :
    PreservesFiniteColimits (D.dualHeart t) :=
  comp_preservesFiniteColimits t.heartOpEquivalence.functor (D.mapHeart t.op t)

/-- When `C` is triangulated, `D.dualHeart t` sends the opposite `S.op` of any short exact sequence
`S` in `t.heart.FullSubcategory` to a short exact sequence in `t.heart.FullSubcategory`. -/
theorem dualHeart_op_shortExact [CategoryTheory.IsTriangulated C]
    {S : ShortComplex t.heart.FullSubcategory} (hS : S.ShortExact) :
    (S.op.map (D.dualHeart t)).ShortExact :=
  hS.op.map_of_exact (D.dualHeart t)

end SingleDualHeart

/-- When `D : Cᵒᵖ ⥤ C` admits a `t`-exact triangulated quasi-inverse `G : C ⥤ Cᵒᵖ` (`η : 𝟭 Cᵒᵖ ≅
D ⋙ G`, `ε : G ⋙ D ≅ 𝟭 C`), `D.dualHeart t` upgrades to an equivalence of categories
`(t.heart.FullSubcategory)ᵒᵖ ≌ t.heart.FullSubcategory`. -/
noncomputable def dualHeartEquivalenceOfQuasiInverse (D : Cᵒᵖ ⥤ C) (G : C ⥤ Cᵒᵖ)
    [CommShift D ℤ] [IsTriangulated D] [CommShift G ℤ] [IsTriangulated G]
    (t : TStructure C) [D.TExact t.op t] [G.TExact t t.op]
    (η : 𝟭 Cᵒᵖ ≅ D ⋙ G) (ε : G ⋙ D ≅ 𝟭 C) :
    (t.heart.FullSubcategory)ᵒᵖ ≌ t.heart.FullSubcategory :=
  t.heartOpEquivalence.trans (mapHeartEquivalence D G t.op t η ε)

/-- The forward functor of `dualHeartEquivalenceOfQuasiInverse D G t η ε` is `D.dualHeart t`. -/
@[simp, grind =]
lemma dualHeartEquivalenceOfQuasiInverse_functor (D : Cᵒᵖ ⥤ C) (G : C ⥤ Cᵒᵖ)
    [CommShift D ℤ] [IsTriangulated D] [CommShift G ℤ] [IsTriangulated G]
    (t : TStructure C) [D.TExact t.op t] [G.TExact t t.op]
    (η : 𝟭 Cᵒᵖ ≅ D ⋙ G) (ε : G ⋙ D ≅ 𝟭 C) :
    (dualHeartEquivalenceOfQuasiInverse D G t η ε).functor = D.dualHeart t := rfl

/-- When a `t`-exact contravariant triangulated functor `D : Cᵒᵖ ⥤ C` is involutive
(`eInv : opOp C ⋙ D.op ⋙ D ≅ 𝟭 C`), `D.dualHeart t` upgrades canonically to an anti-equivalence of
the heart `(t.heart.FullSubcategory)ᵒᵖ ≌ t.heart.FullSubcategory`. -/
noncomputable def dualHeartEquivalenceOfInvolutive (D : Cᵒᵖ ⥤ C)
    [D.CommShift ℤ] [D.IsTriangulated] (t : TStructure C) [D.TExact t.op t]
    (eInv : opOp C ⋙ D.op ⋙ D ≅ 𝟭 C) :
    (t.heart.FullSubcategory)ᵒᵖ ≌ t.heart.FullSubcategory :=
  let _ : D.op.TExact t.op.op t.op := tExact_op D t.op t
  let _ : (opOp C ⋙ D.op).TExact t t.op := tExact_comp (opOp C) D.op t t.op.op t.op
  dualHeartEquivalenceOfQuasiInverse D (opOp C ⋙ D.op) t
    (NatIso.ofComponents (fun X ↦ (eInv.app X.unop).op)
      fun f ↦ Quiver.Hom.unop_inj <| by simpa using (eInv.hom.naturality f.unop).symm)
    (Functor.associator (opOp C) D.op D ≪≫ eInv)

/-- The forward functor of `D.dualHeartEquivalenceOfInvolutive t eInv` is `D.dualHeart t`. -/
@[simp, grind =]
lemma dualHeartEquivalenceOfInvolutive_functor (D : Cᵒᵖ ⥤ C)
    [D.CommShift ℤ] [D.IsTriangulated] (t : TStructure C) [D.TExact t.op t]
    (eInv : opOp C ⋙ D.op ⋙ D ≅ 𝟭 C) :
    (D.dualHeartEquivalenceOfInvolutive t eInv).functor = D.dualHeart t := rfl

end DualHeart

end CategoryTheory.Functor

/-! ### Derived-category heart witnesses and non-degeneracy / shift non-exactness -/

namespace CategoryTheory.Triangulated.TStructure

section DerivedWitnesses

/-- Equipped with `TauCeti.shiftFunctorCommShift`, every integer shift endofunctor
`shiftFunctor C n` on a pretriangulated category is a triangulated functor. -/
theorem shiftFunctor_isTriangulated {C : Type u} [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ (k : ℤ), (shiftFunctor C k).Additive] [Pretriangulated C]
    (n : ℤ) :
    let _ := TauCeti.shiftFunctorCommShift C n
    (shiftFunctor C n).IsTriangulated := by
  let _ := TauCeti.shiftFunctorCommShift C n
  exact ⟨fun T hT ↦ isomorphic_distinguished _ (Triangle.shift_distinguished T hT n) _
    (TauCeti.shiftFunctorMapTriangleIso C n T)⟩

/-- On any pretriangulated category admitting a non-zero object, there exists a degenerate
`t`-structure `(⊤, IsZero)` failing `IsNonDegenerate`. -/
theorem exists_not_isNonDegenerate {C : Type u} [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
    (hC : ∃ X : C, ¬ IsZero X) :
    ∃ t : TStructure C, ¬ t.IsNonDegenerate := by
  let t : TStructure C :=
    { le := fun _ ↦ ⊤
      ge := fun _ ↦ IsZero
      ge_isClosedUnderIsomorphisms := fun _ ↦ ⟨fun e hX ↦ hX.of_iso e.symm⟩
      le_shift := fun _ _ _ _ _ _ ↦ trivial
      ge_shift := fun _ a _ _ _ hX ↦ (shiftFunctor C a).map_isZero hX
      zero' := fun _ _ f _ hY ↦ hY.eq_of_tgt f 0
      le_zero_le := le_rfl
      ge_one_le := le_rfl
      exists_triangle_zero_one := fun A ↦
        ⟨A, 0, trivial, isZero_zero C, 𝟙 A, 0, 0, contractible_distinguished A⟩ }
  obtain ⟨X, hX⟩ := hC
  exact ⟨t, fun h ↦ hX (h.1 X fun _ ↦ ⟨trivial⟩)⟩

/-- The canonical `t`-structure `DerivedCategory.TStructure.t` on the derived category of any
abelian category `A` is non-degenerate. -/
theorem derivedCategory_isNonDegenerate {A : Type u} [Category.{v} A] [Abelian A]
    [HasDerivedCategory.{w} A] :
    (DerivedCategory.TStructure.t : TStructure (DerivedCategory A)).IsNonDegenerate := by
  have zeroOfHomology (X : DerivedCategory A)
      (hH : ∀ n : ℤ, IsZero ((DerivedCategory.homologyFunctor A n).obj X)) : IsZero X := by
    rw [IsZero.iff_id_eq_zero]
    have : IsIso (0 : X ⟶ 0) := (DerivedCategory.isIso_iff (C := A) (0 : X ⟶ 0)).2 fun n ↦
      ⟨0, (hH n).eq_of_src _ _,
        ((DerivedCategory.homologyFunctor A n).map_isZero (isZero_zero _)).eq_of_src _ _⟩
    rw [← cancel_mono (0 : X ⟶ 0), id_comp, zero_comp]
  exact ⟨fun X hLE ↦ zeroOfHomology X fun n ↦
      (DerivedCategory.isLE_iff X (n - 1)).1 (hLE (n - 1)) n (by lia),
    fun X hGE ↦ zeroOfHomology X fun n ↦
      (DerivedCategory.isGE_iff X (n + 1)).1 (hGE (n + 1)) n (by lia)⟩

/-- Over any field `K`, the degree-`0` single complex `K[0]` lies in the heart of the canonical
`t`-structure on `DerivedCategory (ModuleCat.{u} K)`. -/
theorem derivedCategory_singleFunctor_zero_self_mem_heart (K : Type u) [Field K]
    [HasDerivedCategory.{w} (ModuleCat.{u} K)] :
    DerivedCategory.TStructure.t.heart
      ((DerivedCategory.singleFunctor (ModuleCat.{u} K) 0).obj (ModuleCat.of K K)) :=
  (DerivedCategory.TStructure.t.mem_heart_iff _).2 ⟨inferInstance, inferInstance⟩

/-- Over any field `K`, the degree-`0` single complex `K[0]` in `DerivedCategory (ModuleCat.{u} K)`
is non-zero. -/
theorem derivedCategory_singleFunctor_zero_self_not_isZero (K : Type u) [Field K]
    [HasDerivedCategory.{w} (ModuleCat.{u} K)] :
    ¬ IsZero ((DerivedCategory.singleFunctor (ModuleCat.{u} K) 0).obj (ModuleCat.of K K)) := by
  intro hZ
  have hK := IsZero.of_full_of_faithful_of_isZero
    (DerivedCategory.singleFunctor (ModuleCat.{u} K) 0) (ModuleCat.of K K) hZ
  exact not_subsingleton (ModuleCat.of K K) (ModuleCat.isZero_iff_subsingleton.1 hK)

/-- Over any field `K`, the `[1]`-shift `K[0]⟦1⟧` does not belong to the heart of the canonical
`t`-structure on `DerivedCategory (ModuleCat.{u} K)`. -/
theorem derivedCategory_singleFunctor_zero_self_shift_one_not_mem_heart (K : Type u) [Field K]
    [HasDerivedCategory.{w} (ModuleCat.{u} K)] :
    ¬ DerivedCategory.TStructure.t.heart
      (((DerivedCategory.singleFunctor (ModuleCat.{u} K) 0).obj (ModuleCat.of K K))⟦(1 : ℤ)⟧) := by
  intro h1
  let t : TStructure (DerivedCategory (ModuleCat.{u} K)) := DerivedCategory.TStructure.t
  let K₀ := (DerivedCategory.singleFunctor (ModuleCat.{u} K) 0).obj (ModuleCat.of K K)
  have : t.IsGE (K₀⟦(1 : ℤ)⟧) 0 := ((t.mem_heart_iff _).1 h1).2
  have : t.IsGE K₀ 1 := t.isGE_of_shift K₀ 1 1 0 (by lia)
  exact derivedCategory_singleFunctor_zero_self_not_isZero K (t.isZero K₀ 0 1 (by lia))

/-- Over any field `K`, the `[1]`-shift endofunctor `shiftFunctor _ (1 : ℤ)` on
`DerivedCategory (ModuleCat.{u} K)` is not `t`-exact with respect to the canonical `t`-structure
(for any `CommShift ℤ` and `IsTriangulated` structure on `shiftFunctor _ 1`). -/
theorem derivedCategory_shiftFunctor_one_not_tExact (K : Type u) [Field K]
    [HasDerivedCategory.{w} (ModuleCat.{u} K)]
    [(shiftFunctor (DerivedCategory (ModuleCat.{u} K)) (1 : ℤ)).CommShift ℤ]
    [(shiftFunctor (DerivedCategory (ModuleCat.{u} K)) (1 : ℤ)).IsTriangulated] :
    ¬ (shiftFunctor (DerivedCategory (ModuleCat.{u} K)) (1 : ℤ)).TExact
        DerivedCategory.TStructure.t DerivedCategory.TStructure.t := by
  intro hEx
  let t : TStructure (DerivedCategory (ModuleCat.{u} K)) := DerivedCategory.TStructure.t
  let K₀ := (DerivedCategory.singleFunctor (ModuleCat.{u} K) 0).obj (ModuleCat.of K K)
  have hGE : t.IsGE (K₀⟦(1 : ℤ)⟧) 0 :=
    Functor.LeftTExact.isGE_obj (shiftFunctor (DerivedCategory (ModuleCat.{u} K)) (1 : ℤ)) t t K₀ 0
  have : t.IsLE (K₀⟦(1 : ℤ)⟧) (-1) := t.isLE_shift K₀ 0 1 (-1) (by lia)
  exact derivedCategory_singleFunctor_zero_self_shift_one_not_mem_heart K
    ((t.mem_heart_iff _).2 ⟨t.isLE_of_le _ (-1) 0 (by lia), hGE⟩)

/-- **Derived-category heart realizations and non-exactness of shifts over a field**: on
`DerivedCategory (ModuleCat.{u} K)` equipped with `DerivedCategory.TStructure.t`, `t` is
non-degenerate, a degenerate `t`-structure also exists, `K[0]` lies in `t.heart` and is non-zero,
`K[0]⟦1⟧` does not lie in `t.heart`, and `shiftFunctor _ (1 : ℤ)` (equipped with
`TauCeti.shiftFunctorCommShift`) is a triangulated functor that is not `t`-exact. -/
theorem derivedCategory_field_heart_witness (K : Type u) [Field K]
    [HasDerivedCategory.{w} (ModuleCat.{u} K)] :
    let _ := TauCeti.shiftFunctorCommShift (DerivedCategory (ModuleCat.{u} K)) (1 : ℤ)
    let _ := shiftFunctor_isTriangulated (C := DerivedCategory (ModuleCat.{u} K)) (1 : ℤ)
    let t : TStructure (DerivedCategory (ModuleCat.{u} K)) := DerivedCategory.TStructure.t
    let K₀ : DerivedCategory (ModuleCat.{u} K) :=
      (DerivedCategory.singleFunctor (ModuleCat.{u} K) 0).obj (ModuleCat.of K K)
    t.IsNonDegenerate ∧
      (∃ t' : TStructure (DerivedCategory (ModuleCat.{u} K)), ¬ t'.IsNonDegenerate) ∧
      t.heart K₀ ∧
      ¬ IsZero K₀ ∧
      ¬ t.heart (K₀⟦(1 : ℤ)⟧) ∧
      ¬ (shiftFunctor (DerivedCategory (ModuleCat.{u} K)) (1 : ℤ)).TExact t t := by
  let _ := TauCeti.shiftFunctorCommShift (DerivedCategory (ModuleCat.{u} K)) (1 : ℤ)
  let _ := shiftFunctor_isTriangulated (C := DerivedCategory (ModuleCat.{u} K)) (1 : ℤ)
  exact ⟨derivedCategory_isNonDegenerate,
    exists_not_isNonDegenerate ⟨_, derivedCategory_singleFunctor_zero_self_not_isZero K⟩,
    derivedCategory_singleFunctor_zero_self_mem_heart K,
    derivedCategory_singleFunctor_zero_self_not_isZero K,
    derivedCategory_singleFunctor_zero_self_shift_one_not_mem_heart K,
    derivedCategory_shiftFunctor_one_not_tExact K⟩

/-- **Concrete `ℚ` specialization** on `DerivedCategory (ModuleCat.{0} ℚ)`: using
`HasDerivedCategory.standard (ModuleCat.{0} ℚ)`, the canonical `t`-structure is non-degenerate, a
degenerate `t`-structure exists, `ℚ[0]` lies in the heart and is non-zero, `ℚ[0]⟦1⟧` lies outside
the heart, and `[1]` is not `t`-exact. -/
theorem derivedCategory_rat_heart_witness :
    let _ : HasDerivedCategory.{1} (ModuleCat.{0} ℚ) :=
      HasDerivedCategory.standard (ModuleCat.{0} ℚ)
    let _ := TauCeti.shiftFunctorCommShift (DerivedCategory (ModuleCat.{0} ℚ)) (1 : ℤ)
    let _ := shiftFunctor_isTriangulated (C := DerivedCategory (ModuleCat.{0} ℚ)) (1 : ℤ)
    let t : TStructure (DerivedCategory (ModuleCat.{0} ℚ)) := DerivedCategory.TStructure.t
    let Q₀ : DerivedCategory (ModuleCat.{0} ℚ) :=
      (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
    t.IsNonDegenerate ∧
      (∃ t' : TStructure (DerivedCategory (ModuleCat.{0} ℚ)), ¬ t'.IsNonDegenerate) ∧
      t.heart Q₀ ∧
      ¬ IsZero Q₀ ∧
      ¬ t.heart (Q₀⟦(1 : ℤ)⟧) ∧
      ¬ (shiftFunctor (DerivedCategory (ModuleCat.{0} ℚ)) (1 : ℤ)).TExact t t := by
  let _ : HasDerivedCategory.{1} (ModuleCat.{0} ℚ) :=
    HasDerivedCategory.standard (ModuleCat.{0} ℚ)
  exact derivedCategory_field_heart_witness ℚ

end DerivedWitnesses

end CategoryTheory.Triangulated.TStructure
