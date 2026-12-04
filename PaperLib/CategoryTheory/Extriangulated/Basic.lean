module

public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.CategoryTheory.Preadditive.Opposite

/-!
# Nakaoka–Palu Extriangulated Categories

Foundations of extriangulated categories in the sense of Nakaoka and Palu (2019), unifying
Quillen exact categories and triangulated categories on an additive category `C`.

## Main declarations

- `CategoryTheory.Extriangulated.SeqEquiv`: equivalence of three-term sequences `A ⟶ B ⟶ D` and
  `A ⟶ B' ⟶ D` via a compatible isomorphism `B ≅ B'`, with reflexivity, symmetry, and transitivity.
- `CategoryTheory.Extriangulated.ExtriangulatedStructure`: Nakaoka–Palu extriangulated structure
  on an additive category `(C, EObj, IsETriangle)` satisfying realization, additivity (`ET1`/`ET2`),
  weak completions (`ET3`/`ET3op`), and octahedral composition axioms (`ET4`/`ET4op`).
- `CategoryTheory.Extriangulated.ExtriangulatedStructure.bifunctor`: the canonical additive
  bifunctor `Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w}` associated to `EObj`.
- `CategoryTheory.Extriangulated.ExtriangulatedStructure.IsETriangle.comp_eq_zero`,
  `IsETriangle.zero_id`, `IsETriangle.id_zero`, `IsETriangle.isETriangle_of_iso`: foundational
  zero-composition, trivial triangles, and isomorphism transport.
- `IsETriangle.exists_comp_x_eq_iff`, `IsETriangle.exists_comp_y_eq_iff`,
  `IsETriangle.exists_y_comp_eq_iff`, `IsETriangle.exists_x_comp_eq_iff`,
  `IsETriangle.pushout_x_eq_zero_iff`, `IsETriangle.pullback_y_eq_zero_iff`,
  `IsETriangle.pullback_x_eq_zero_iff`, `IsETriangle.pushout_y_eq_zero_iff`:
  six-term exact `Hom`–`E` sequences (`[NP, Prop 3.3]`).
- `IsETriangle.eq_zero_iff_isSplitMono`, `IsETriangle.eq_zero_iff_isSplitEpi`,
  `IsETriangle.iso_biprod_of_eq_zero`: splitting characterization (`[NP, Cor 3.5]`).
- `isIso_mid_of_isIso_left_right`, `isIso_right_of_isIso_left_mid`,
  `isIso_left_of_isIso_mid_right`: weak five-lemma (`[NP, Cor 3.6]`).
- `ExtriangulatedStructure.op`: the opposite extriangulated structure on `Cᵒᵖ` with `@[simp]` API.
- `pushout_etriangle`, `pushout_etriangle_of_mor`, `pullback_etriangle`,
  `pullback_etriangle_of_mor`: cobase and base change of `E`-triangles (`[LN, Prop 1.20]`).
- `pullback_square_etriangle`, `pushout_square_etriangle`: pullback and pushout squares of two
  `E`-triangles (`[NP, Prop 3.15]`).
-/

@[expose] public section

namespace CategoryTheory.Extriangulated

open CategoryTheory CategoryTheory.Limits ZeroObject

section SeqEquiv

universe v u
variable {C : Type u} [Category.{v} C]

/-- Equivalence of three-term sequences `A ⟶ B ⟶ D` and `A ⟶ B' ⟶ D` fixing the outer
terms, witnessed by a compatible isomorphism `B ≅ B'`. -/
def SeqEquiv {A B B' D : C} (x : A ⟶ B) (y : B ⟶ D) (x' : A ⟶ B') (y' : B' ⟶ D) : Prop :=
  ∃ b : B ≅ B', x ≫ b.hom = x' ∧ b.hom ≫ y' = y

lemma seqEquiv_def {A B B' D : C} (x : A ⟶ B) (y : B ⟶ D) (x' : A ⟶ B') (y' : B' ⟶ D) :
    SeqEquiv x y x' y' = ∃ b : B ≅ B', x ≫ b.hom = x' ∧ b.hom ≫ y' = y := rfl

@[grind =]
lemma seqEquiv_iff {A B B' D : C} (x : A ⟶ B) (y : B ⟶ D) (x' : A ⟶ B') (y' : B' ⟶ D) :
    SeqEquiv x y x' y' ↔ ∃ b : B ≅ B', x ≫ b.hom = x' ∧ b.hom ≫ y' = y := Iff.rfl

/-- `SeqEquiv` is reflexive. -/
theorem SeqEquiv.refl {A B D : C} (x : A ⟶ B) (y : B ⟶ D) : SeqEquiv x y x y :=
  ⟨Iso.refl B, Category.comp_id x, Category.id_comp y⟩

/-- `SeqEquiv` is symmetric. -/
theorem SeqEquiv.symm {A B B' D : C} {x : A ⟶ B} {y : B ⟶ D} {x' : A ⟶ B'} {y' : B' ⟶ D}
    (h : SeqEquiv x y x' y') : SeqEquiv x' y' x y := by
  obtain ⟨b, hx, hy⟩ := h
  refine ⟨b.symm, ?_, ?_⟩
  · rw [Iso.symm_hom, ← hx, Category.assoc, b.hom_inv_id, Category.comp_id]
  · rw [Iso.symm_hom, ← hy, b.inv_hom_id_assoc]

/-- `SeqEquiv` is transitive. -/
theorem SeqEquiv.trans {A B B' B'' D : C} {x : A ⟶ B} {y : B ⟶ D}
    {x' : A ⟶ B'} {y' : B' ⟶ D} {x'' : A ⟶ B''} {y'' : B'' ⟶ D}
    (h₁ : SeqEquiv x y x' y') (h₂ : SeqEquiv x' y' x'' y'') : SeqEquiv x y x'' y'' := by
  obtain ⟨b₁, hx₁, hy₁⟩ := h₁
  obtain ⟨b₂, hx₂, hy₂⟩ := h₂
  exact ⟨b₁ ≪≫ b₂, by rw [Iso.trans_hom, reassoc_of% hx₁, hx₂],
    by rw [Iso.trans_hom, Category.assoc, hy₂, hy₁]⟩

end SeqEquiv

/-- A Nakaoka–Palu **extriangulated structure** on an additive category `C`: an additive
bi-functor `EObj : Cᵒᵖ ⥤ C ⥤ AddCommGrpCat` (`(Z, X) ↦ E(Z, X)`), a predicate `IsETriangle`
assigning to each `δ : EObj D A` a unique `SeqEquiv`-equivalence class of sequences
`A ⟶ B ⟶ D`, additive realization (`ET1`/`ET2`), weak completions (`ET3`/`ET3op`), and
octahedral composition axioms (`ET4`/`ET4op`). -/
structure ExtriangulatedStructure.{w, v, u} (C : Type u) [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasBinaryBiproducts C] where
  /-- The group of extensions of `Z` by `X`. -/
  EObj (Z X : C) : Type w
  /-- The abelian group structure on `EObj Z X`. -/
  [instAddCommGroupEObj (Z X : C) : AddCommGroup (EObj Z X)]
  /-- Covariant action (pushout) along `a : X ⟶ X'`. -/
  pushout {Z X X' : C} (a : X ⟶ X') : EObj Z X →+ EObj Z X'
  /-- Pushout along the identity morphism is the identity. -/
  pushout_id : ∀ {Z X : C} (δ : EObj Z X), pushout (𝟙 X) δ = δ
  /-- Pushout is covariantly functorial in the morphism. -/
  pushout_comp : ∀ {Z X X' X'' : C} (a : X ⟶ X') (b : X' ⟶ X'') (δ : EObj Z X),
    pushout (a ≫ b) δ = pushout b (pushout a δ)
  /-- Pushout is additive in the morphism. -/
  pushout_add : ∀ {Z X X' : C} (a b : X ⟶ X') (δ : EObj Z X),
    pushout (a + b) δ = pushout a δ + pushout b δ
  /-- Contravariant action (pullback) along `c : Z' ⟶ Z`. -/
  pullback {Z' Z X : C} (c : Z' ⟶ Z) : EObj Z X →+ EObj Z' X
  /-- Pullback along the identity morphism is the identity. -/
  pullback_id : ∀ {Z X : C} (δ : EObj Z X), pullback (𝟙 Z) δ = δ
  /-- Pullback is contravariantly functorial in the morphism. -/
  pullback_comp : ∀ {Z'' Z' Z X : C} (c' : Z'' ⟶ Z') (c : Z' ⟶ Z) (δ : EObj Z X),
    pullback (c' ≫ c) δ = pullback c' (pullback c δ)
  /-- Pullback is additive in the morphism. -/
  pullback_add : ∀ {Z' Z X : C} (c d : Z' ⟶ Z) (δ : EObj Z X),
    pullback (c + d) δ = pullback c δ + pullback d δ
  /-- Pushout and pullback commute. -/
  pushout_pullback : ∀ {Z' Z X X' : C} (a : X ⟶ X') (c : Z' ⟶ Z) (δ : EObj Z X),
    pushout a (pullback c δ) = pullback c (pushout a δ)
  /-- Realization predicate: `A ⟶ B ⟶ D` realizes `δ : EObj D A`. -/
  IsETriangle {A B D : C} (x : A ⟶ B) (y : B ⟶ D) (δ : EObj D A) : Prop
  /-- Every `δ : EObj D A` admits a realizing sequence `A ⟶ B ⟶ D`. -/
  exists_etriangle : ∀ {A D : C} (δ : EObj D A),
    ∃ (B : C) (x : A ⟶ B) (y : B ⟶ D), IsETriangle x y δ
  /-- Two realizations of the same `δ` are `SeqEquiv`. -/
  seqEquiv_of_isETriangle :
    ∀ {A B B' D : C} {x : A ⟶ B} {y : B ⟶ D} {x' : A ⟶ B'} {y' : B' ⟶ D} {δ : EObj D A},
      IsETriangle x y δ → IsETriangle x' y' δ → SeqEquiv x y x' y'
  /-- Realization is closed under `SeqEquiv`. -/
  isETriangle_of_seqEquiv :
    ∀ {A B B' D : C} {x : A ⟶ B} {y : B ⟶ D} {x' : A ⟶ B'} {y' : B' ⟶ D} {δ : EObj D A},
      SeqEquiv x y x' y' → IsETriangle x y δ → IsETriangle x' y' δ
  /-- Realization of morphisms of extensions (`(R1)`). -/
  realization_mor :
    ∀ {A B D A' B' D' : C} {x : A ⟶ B} {y : B ⟶ D} {δ : EObj D A}
      {x' : A' ⟶ B'} {y' : B' ⟶ D'} {δ' : EObj D' A'} {a : A ⟶ A'} {c : D ⟶ D'},
      IsETriangle x y δ → IsETriangle x' y' δ' → pushout a δ = pullback c δ' →
      ∃ b : B ⟶ B', x ≫ b = a ≫ x' ∧ b ≫ y' = y ≫ c
  /-- `ET1`: the split biproduct sequence realizes `0`. -/
  isETriangle_zero (A D : C) :
    IsETriangle (biprod.inl : A ⟶ A ⊞ D) (biprod.snd : A ⊞ D ⟶ D) (0 : EObj D A)
  /-- `ET2`: direct sums of `E`-triangles realize the direct sum extension. -/
  isETriangle_biprod :
    ∀ {A B D A' B' D' : C} {x : A ⟶ B} {y : B ⟶ D} {δ : EObj D A}
      {x' : A' ⟶ B'} {y' : B' ⟶ D'} {δ' : EObj D' A'},
      IsETriangle x y δ → IsETriangle x' y' δ' →
      IsETriangle (biprod.map x x') (biprod.map y y')
        (pullback biprod.fst (pushout biprod.inl δ) +
          pullback biprod.snd (pushout biprod.inr δ'))
  /-- `ET3`: left-middle commutative square extends to a morphism of `E`-triangles. -/
  et3 :
    ∀ {A B D A' B' D' : C} {x : A ⟶ B} {y : B ⟶ D} {δ : EObj D A}
      {x' : A' ⟶ B'} {y' : B' ⟶ D'} {δ' : EObj D' A'} {a : A ⟶ A'} {b : B ⟶ B'},
      IsETriangle x y δ → IsETriangle x' y' δ' → x ≫ b = a ≫ x' →
      ∃ c : D ⟶ D', b ≫ y' = y ≫ c ∧ pushout a δ = pullback c δ'
  /-- `ET3op`: middle-right commutative square extends to a morphism of `E`-triangles. -/
  et3op :
    ∀ {A B D A' B' D' : C} {x : A ⟶ B} {y : B ⟶ D} {δ : EObj D A}
      {x' : A' ⟶ B'} {y' : B' ⟶ D'} {δ' : EObj D' A'} {b : B ⟶ B'} {c : D ⟶ D'},
      IsETriangle x y δ → IsETriangle x' y' δ' → b ≫ y' = y ≫ c →
      ∃ a : A ⟶ A', x ≫ b = a ≫ x' ∧ pushout a δ = pullback c δ'
  /-- `ET4`: octahedral composition axiom for inflations. -/
  et4 :
    ∀ {A B D C' F : C} {f : A ⟶ B} {f' : B ⟶ D} {δ : EObj D A}
      {g : B ⟶ C'} {g' : C' ⟶ F} {δ' : EObj F B},
      IsETriangle f f' δ → IsETriangle g g' δ' →
      ∃ (E : C) (h' : C' ⟶ E) (d : D ⟶ E) (e : E ⟶ F) (δ'' : EObj E A),
        IsETriangle (f ≫ g) h' δ'' ∧ IsETriangle d e (pushout f' δ') ∧
        f' ≫ d = g ≫ h' ∧ h' ≫ e = g' ∧ pullback d δ'' = δ ∧ pushout f δ'' = pullback e δ'
  /-- `ET4op`: octahedral composition axiom for deflations. -/
  et4op :
    ∀ {D B C' F A : C} {f' : D ⟶ B} {f : B ⟶ C'} {δ : EObj C' D}
      {g' : F ⟶ A} {g : A ⟶ B} {δ' : EObj B F},
      IsETriangle f' f δ → IsETriangle g' g δ' →
      ∃ (E : C) (h' : E ⟶ A) (d : E ⟶ D) (e : F ⟶ E) (δ'' : EObj C' E),
        IsETriangle h' (g ≫ f) δ'' ∧ IsETriangle e d (pullback f' δ') ∧
        d ≫ f' = h' ≫ g ∧ e ≫ h' = g' ∧ pushout d δ'' = δ ∧ pullback f δ'' = pushout e δ'

attribute [instance] ExtriangulatedStructure.instAddCommGroupEObj
attribute [simp] ExtriangulatedStructure.pushout_id ExtriangulatedStructure.pushout_comp
attribute [simp] ExtriangulatedStructure.pullback_id ExtriangulatedStructure.pullback_comp

namespace ExtriangulatedStructure

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

section BifunctorAndFunctoriality

variable (S : ExtriangulatedStructure.{w} C)

/-- Pushout along the zero morphism vanishes. -/
@[simp]
theorem pushout_zero_mor {Z X X' : C} (δ : S.EObj Z X) :
    S.pushout (0 : X ⟶ X') δ = 0 := by
  have h := S.pushout_add (0 : X ⟶ X') 0 δ
  rw [add_zero] at h
  exact left_eq_add.mp h

/-- Pullback along the zero morphism vanishes. -/
@[simp]
theorem pullback_zero_mor {Z' Z X : C} (δ : S.EObj Z X) :
    S.pullback (0 : Z' ⟶ Z) δ = 0 := by
  have h := S.pullback_add (0 : Z' ⟶ Z) 0 δ
  rw [add_zero] at h
  exact left_eq_add.mp h

/-- Pushout along `-a` is negation of pushout along `a`. -/
@[simp]
theorem pushout_neg_mor {Z X X' : C} (a : X ⟶ X') (δ : S.EObj Z X) :
    S.pushout (-a) δ = -S.pushout a δ := by
  apply eq_neg_of_add_eq_zero_left
  rw [← S.pushout_add, neg_add_cancel, S.pushout_zero_mor]

/-- Pullback along `-c` is negation of pullback along `c`. -/
@[simp]
theorem pullback_neg_mor {Z' Z X : C} (c : Z' ⟶ Z) (δ : S.EObj Z X) :
    S.pullback (-c) δ = -S.pullback c δ := by
  apply eq_neg_of_add_eq_zero_left
  rw [← S.pullback_add, neg_add_cancel, S.pullback_zero_mor]

/-- The canonical additive bifunctor `Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w}` sending `(Z, X)` to
`S.EObj Z.unop X`. -/
def bifunctor : Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{w} where
  obj Z :=
    { obj := fun X ↦ AddCommGrpCat.of (S.EObj Z.unop X)
      map := fun a ↦ AddCommGrpCat.ofHom (S.pushout a)
      map_id := fun _ ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext S.pushout_id)
      map_comp := fun a b ↦ AddCommGrpCat.hom_ext
        (AddMonoidHom.ext fun δ ↦ S.pushout_comp a b δ) }
  map c :=
    { app := fun _ ↦ AddCommGrpCat.ofHom (S.pullback c.unop)
      naturality := fun _ _ a ↦ AddCommGrpCat.hom_ext
        (AddMonoidHom.ext fun δ ↦ (S.pushout_pullback a c.unop δ).symm) }
  map_id _ := NatTrans.ext (funext fun _ ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext S.pullback_id))
  map_comp c₁ c₂ := NatTrans.ext (funext fun _ ↦
    AddCommGrpCat.hom_ext (AddMonoidHom.ext fun δ ↦ S.pullback_comp c₂.unop c₁.unop δ))

lemma bifunctor_obj_obj (Z : Cᵒᵖ) (X : C) :
    ((S.bifunctor.obj Z).obj X : Type w) = S.EObj Z.unop X := rfl

@[simp]
lemma bifunctor_obj_map (Z : Cᵒᵖ) {X X' : C} (a : X ⟶ X') (δ : S.EObj Z.unop X) :
    ((S.bifunctor.obj Z).map a) δ = S.pushout a δ := rfl

@[simp]
lemma bifunctor_map_app {Z Z' : Cᵒᵖ} (c : Z ⟶ Z') (X : C) (δ : S.EObj Z.unop X) :
    ((S.bifunctor.map c).app X) δ = S.pullback c.unop δ := rfl

/-- For each `Z : Cᵒᵖ`, `(S.bifunctor.obj Z)` is an additive functor. -/
instance instAdditiveBifunctorObj (Z : Cᵒᵖ) : (S.bifunctor.obj Z).Additive where
  map_add {_ _} a b := AddCommGrpCat.hom_ext
    (AddMonoidHom.ext fun δ ↦ S.pushout_add a b δ)

/-- For each `X : C`, `(S.bifunctor.flip.obj X)` is an additive functor. -/
instance instAdditiveBifunctorFlipObj (X : C) : (S.bifunctor.flip.obj X).Additive where
  map_add {_ _} c₁ c₂ := AddCommGrpCat.hom_ext
    (AddMonoidHom.ext fun δ ↦ S.pullback_add c₁.unop c₂.unop δ)

end BifunctorAndFunctoriality

section SectionThree

/-- The trivial `E`-triangle `0 ⟶ A = A` realizing `0`. -/
theorem IsETriangle.zero_id (S : ExtriangulatedStructure.{w} C) (A : C) :
    S.IsETriangle (0 : (0 : C) ⟶ A) (𝟙 A) (0 : S.EObj A 0) := by
  let b : (0 : C) ⊞ A ≅ A :=
    { hom := biprod.snd
      inv := biprod.inr
      hom_inv_id := by
        apply biprod.hom_ext'
        · exact (isZero_zero C).eq_of_src _ _
        · simp
      inv_hom_id := by simp }
  refine S.isETriangle_of_seqEquiv ⟨b, ?_, ?_⟩ (S.isETriangle_zero 0 A)
  · exact (isZero_zero C).eq_of_src _ _
  · simp [b]

/-- The trivial `E`-triangle `A = A ⟶ 0` realizing `0`. -/
theorem IsETriangle.id_zero (S : ExtriangulatedStructure.{w} C) (A : C) :
    S.IsETriangle (𝟙 A) (0 : A ⟶ (0 : C)) (0 : S.EObj 0 A) := by
  let b : A ⊞ (0 : C) ≅ A :=
    { hom := biprod.fst
      inv := biprod.inl
      hom_inv_id := by
        apply biprod.hom_ext'
        · simp
        · exact (isZero_zero C).eq_of_src _ _
      inv_hom_id := by simp }
  refine S.isETriangle_of_seqEquiv ⟨b, ?_, ?_⟩ (S.isETriangle_zero A 0)
  · simp [b]
  · exact (isZero_zero C).eq_of_tgt _ _

/-- Any `E`-triangle `Z ⟶ A ⟶ B` where `Z` is a zero object and `y` is an isomorphism
realizes `δ` (and `S.EObj B Z` is a subsingleton). -/
theorem IsETriangle.of_isZero_left (S : ExtriangulatedStructure.{w} C)
    {Z A B : C} (hZ : IsZero Z) (x : Z ⟶ A) (y : A ⟶ B) [IsIso y]
    (δ : S.EObj B Z) : S.IsETriangle x y δ := by
  have hδ : δ = 0 := by
    calc δ = S.pushout (𝟙 Z) δ := (S.pushout_id δ).symm
      _ = S.pushout (0 : Z ⟶ Z) δ := by rw [hZ.eq_of_src (𝟙 Z) 0]
      _ = 0 := S.pushout_zero_mor δ
  subst hδ
  let b : Z ⊞ B ≅ A :=
    { hom := biprod.snd ≫ inv y
      inv := y ≫ biprod.inr
      hom_inv_id := by
        apply biprod.hom_ext'
        · exact hZ.eq_of_src _ _
        · simp
      inv_hom_id := by simp }
  refine S.isETriangle_of_seqEquiv ⟨b, ?_, ?_⟩ (S.isETriangle_zero Z B)
  · exact hZ.eq_of_src _ _
  · simp [b]

/-- Any `E`-triangle `A ⟶ B ⟶ Z` where `Z` is a zero object and `x` is an isomorphism
realizes `δ`. -/
theorem IsETriangle.of_isZero_right (S : ExtriangulatedStructure.{w} C)
    {A B Z : C} (hZ : IsZero Z) (x : A ⟶ B) (y : B ⟶ Z) [IsIso x]
    (δ : S.EObj Z A) : S.IsETriangle x y δ := by
  have hδ : δ = 0 := by
    calc δ = S.pullback (𝟙 Z) δ := (S.pullback_id δ).symm
      _ = S.pullback (0 : Z ⟶ Z) δ := by rw [hZ.eq_of_tgt (𝟙 Z) 0]
      _ = 0 := S.pullback_zero_mor δ
  subst hδ
  let b : A ⊞ Z ≅ B :=
    { hom := biprod.fst ≫ x
      inv := inv x ≫ biprod.inl
      hom_inv_id := by
        apply biprod.hom_ext'
        · simp
        · exact hZ.eq_of_src _ _
      inv_hom_id := by simp }
  refine S.isETriangle_of_seqEquiv ⟨b, ?_, ?_⟩ (S.isETriangle_zero A Z)
  · simp [b]
  · exact hZ.eq_of_tgt _ _

/-- The composite of the two morphisms of an `E`-triangle is zero. -/
@[reassoc]
theorem IsETriangle.comp_eq_zero {S : ExtriangulatedStructure.{w} C} {A B D : C}
    {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A} (h : S.IsETriangle x y δ) : x ≫ y = 0 := by
  have h0 : S.pushout (0 : A ⟶ (0 : C)) δ = S.pullback (𝟙 D) (0 : S.EObj D 0) := by simp
  obtain ⟨b, hxb, hby⟩ := S.realization_mor h (IsETriangle.zero_id S D) h0
  simp only [Category.comp_id, comp_zero] at hxb hby
  rw [← hby, hxb]

/-- Exactness of `Hom(E, A) → Hom(E, B) → Hom(E, D)`. -/
theorem IsETriangle.exists_comp_x_eq_iff {S : ExtriangulatedStructure.{w} C} {A B D E : C}
    {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A} (h : S.IsETriangle x y δ) (g : E ⟶ B) :
    g ≫ y = 0 ↔ ∃ f : E ⟶ A, f ≫ x = g := by
  refine ⟨fun hgy ↦ ?_, fun ⟨f, hf⟩ ↦ by rw [← hf, Category.assoc, h.comp_eq_zero, comp_zero]⟩
  obtain ⟨a, hxa, -⟩ := S.et3op (IsETriangle.id_zero S E) h (b := g) (c := (0 : (0 : C) ⟶ D))
    (by simp [hgy])
  exact ⟨a, by simpa using hxa.symm⟩

/-- Exactness of `Hom(E, B) → Hom(E, D) → EObj(E, A)`. -/
theorem IsETriangle.exists_comp_y_eq_iff {S : ExtriangulatedStructure.{w} C} {A B D E : C}
    {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A} (h : S.IsETriangle x y δ) (k : E ⟶ D) :
    S.pullback k δ = 0 ↔ ∃ g : E ⟶ B, g ≫ y = k := by
  constructor
  · intro hk
    obtain ⟨b, -, hby⟩ := S.realization_mor (IsETriangle.zero_id S E) h (a := (0 : (0 : C) ⟶ A))
      (c := k) (by simpa using hk.symm)
    exact ⟨b, by simpa using hby⟩
  · rintro ⟨g, hg⟩
    obtain ⟨a, -, ha⟩ := S.et3op (IsETriangle.zero_id S E) h (b := g) (c := k) (by simpa using hg)
    rw [map_zero] at ha
    exact ha.symm

/-- Exactness of `Hom(D, E) → Hom(B, E) → Hom(A, E)`. -/
theorem IsETriangle.exists_y_comp_eq_iff {S : ExtriangulatedStructure.{w} C} {A B D E : C}
    {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A} (h : S.IsETriangle x y δ) (f : B ⟶ E) :
    x ≫ f = 0 ↔ ∃ g : D ⟶ E, y ≫ g = f := by
  refine ⟨fun hxf ↦ ?_, fun ⟨g, hg⟩ ↦ by rw [← hg, ← Category.assoc, h.comp_eq_zero, zero_comp]⟩
  obtain ⟨c, hfc, -⟩ := S.et3 h (IsETriangle.zero_id S E) (a := (0 : A ⟶ 0)) (b := f)
    (by simp [hxf])
  exact ⟨c, by simpa using hfc.symm⟩

/-- Exactness of `Hom(B, E) → Hom(A, E) → EObj(D, E)`. -/
theorem IsETriangle.exists_x_comp_eq_iff {S : ExtriangulatedStructure.{w} C} {A B D E : C}
    {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A} (h : S.IsETriangle x y δ) (f : A ⟶ E) :
    S.pushout f δ = 0 ↔ ∃ g : B ⟶ E, x ≫ g = f := by
  constructor
  · intro hf
    obtain ⟨b, hxb, -⟩ := S.realization_mor h (IsETriangle.id_zero S E) (a := f) (c := (0 : D ⟶ 0))
      (by simpa using hf)
    exact ⟨b, by simpa using hxb⟩
  · rintro ⟨g, hg⟩
    obtain ⟨c, -, hc⟩ := S.et3 h (IsETriangle.id_zero S E) (a := f) (b := g) (by simpa using hg)
    rw [map_zero] at hc
    exact hc

/-- Exactness of `Hom(W, D) → EObj(W, A) → EObj(W, B)`. -/
theorem IsETriangle.pushout_x_eq_zero_iff {S : ExtriangulatedStructure.{w} C} {A B D W : C}
    {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A} (h : S.IsETriangle x y δ) (ξ : S.EObj W A) :
    S.pushout x ξ = 0 ↔ ∃ k : W ⟶ D, S.pullback k δ = ξ := by
  constructor
  · intro hx
    obtain ⟨M, u, v, huv⟩ := S.exists_etriangle ξ
    obtain ⟨t, ht⟩ := (huv.exists_x_comp_eq_iff x).mp hx
    obtain ⟨k, -, hk⟩ := S.et3 huv h (a := 𝟙 A) (b := t) (by simpa using ht)
    rw [S.pushout_id] at hk
    exact ⟨k, hk.symm⟩
  · rintro ⟨k, rfl⟩
    rw [S.pushout_pullback, ((h.exists_x_comp_eq_iff x).mpr ⟨𝟙 B, by simp⟩), map_zero]

/-- Exactness of `Hom(A, W) → EObj(D, W) → EObj(B, W)`. -/
theorem IsETriangle.pullback_y_eq_zero_iff {S : ExtriangulatedStructure.{w} C} {A B D W : C}
    {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A} (h : S.IsETriangle x y δ) (ξ : S.EObj D W) :
    S.pullback y ξ = 0 ↔ ∃ f : A ⟶ W, S.pushout f δ = ξ := by
  constructor
  · intro hy
    obtain ⟨M, u, v, huv⟩ := S.exists_etriangle ξ
    obtain ⟨t, ht⟩ := (huv.exists_comp_y_eq_iff y).mp hy
    obtain ⟨f, -, hf⟩ := S.et3op h huv (b := t) (c := 𝟙 D) (by simpa using ht)
    rw [S.pullback_id] at hf
    exact ⟨f, hf⟩
  · rintro ⟨f, rfl⟩
    rw [← S.pushout_pullback, ((h.exists_comp_y_eq_iff y).mpr ⟨𝟙 B, by simp⟩), map_zero]

/-- An `E`-triangle splits iff its first morphism is a split monomorphism. -/
theorem IsETriangle.eq_zero_iff_isSplitMono {S : ExtriangulatedStructure.{w} C} {A B D : C}
    {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A} (h : S.IsETriangle x y δ) :
    δ = 0 ↔ IsSplitMono x := by
  rw [← S.pushout_id δ, h.exists_x_comp_eq_iff (𝟙 A)]
  exact ⟨fun ⟨r, hr⟩ ↦ IsSplitMono.mk' ⟨r, hr⟩, fun _ ↦ ⟨retraction x, IsSplitMono.id x⟩⟩

/-- An `E`-triangle splits iff its second morphism is a split epimorphism. -/
theorem IsETriangle.eq_zero_iff_isSplitEpi {S : ExtriangulatedStructure.{w} C} {A B D : C}
    {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A} (h : S.IsETriangle x y δ) :
    δ = 0 ↔ IsSplitEpi y := by
  rw [← S.pullback_id δ, h.exists_comp_y_eq_iff (𝟙 D)]
  exact ⟨fun ⟨s, hs⟩ ↦ IsSplitEpi.mk' ⟨s, hs⟩, fun _ ↦ ⟨section_ y, IsSplitEpi.id y⟩⟩

/-- Exactness of `EObj(D, W) → EObj(B, W) → EObj(A, W)`. -/
theorem IsETriangle.pullback_x_eq_zero_iff {S : ExtriangulatedStructure.{w} C} {A B D W : C}
    {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A} (h : S.IsETriangle x y δ) (ξ : S.EObj B W) :
    S.pullback x ξ = 0 ↔ ∃ η : S.EObj D W, S.pullback y η = ξ := by
  constructor
  · intro hx
    obtain ⟨M, u, v, huv⟩ := S.exists_etriangle ξ
    obtain ⟨E, h', d, e, δ'', -, hed, -, -, -, hpull⟩ := S.et4op h huv
    rw [hx] at hed
    have : IsSplitMono e := hed.eq_zero_iff_isSplitMono.mp rfl
    refine ⟨S.pushout (retraction e) δ'', ?_⟩
    rw [← S.pushout_pullback, hpull, ← S.pushout_comp, IsSplitMono.id e, S.pushout_id]
  · rintro ⟨η, rfl⟩
    rw [← S.pullback_comp, h.comp_eq_zero, S.pullback_zero_mor]

/-- A split `E`-triangle (`δ = 0`) identifies its middle object with `A ⊞ D` compatibly with
`biprod.inl` and `biprod.snd`. -/
theorem IsETriangle.iso_biprod_of_eq_zero {S : ExtriangulatedStructure.{w} C} {A B D : C}
    {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A} (h : S.IsETriangle x y δ) (hδ : δ = 0) :
    ∃ b : B ≅ A ⊞ D, x ≫ b.hom = biprod.inl ∧ b.hom ≫ biprod.snd = y :=
  S.seqEquiv_of_isETriangle (hδ ▸ h) (S.isETriangle_zero A D)

omit [HasZeroObject C] [HasBinaryBiproducts C] in
private theorem isIso_of_end_sq_zero {B : C} (e : B ⟶ B)
    (he : (e - 𝟙 B) ≫ (e - 𝟙 B) = 0) : IsIso e := by
  let u := e - 𝟙 B
  have h1 : e ≫ (𝟙 B - u) = 𝟙 B := by
    have h0 : (𝟙 B + u) ≫ (𝟙 B - u) = 𝟙 B := by
      simp only [Preadditive.add_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id]
      rw [he]
      abel
    have heq : 𝟙 B + u = e := by dsimp [u]; abel
    rwa [heq] at h0
  have h2 : (𝟙 B - u) ≫ e = 𝟙 B := by
    have h0 : (𝟙 B - u) ≫ (𝟙 B + u) = 𝟙 B := by
      simp only [Preadditive.sub_comp, Preadditive.comp_add, Category.id_comp, Category.comp_id]
      rw [he]
      abel
    have heq : 𝟙 B + u = e := by dsimp [u]; abel
    rwa [heq] at h0
  exact ⟨⟨𝟙 B - u, h1, h2⟩⟩

omit [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C] in
private theorem isIso_of_comp_isIso {X Y : C} (c : X ⟶ Y) (d : Y ⟶ X)
    [IsIso (c ≫ d)] [IsIso (d ≫ c)] : IsIso c := by
  have hcancel : (inv (d ≫ c) ≫ d) ≫ c = 𝟙 Y := by rw [Category.assoc, IsIso.inv_hom_id]
  have hr : d ≫ inv (c ≫ d) = inv (d ≫ c) ≫ d := by
    calc d ≫ inv (c ≫ d) = 𝟙 Y ≫ d ≫ inv (c ≫ d) := (Category.id_comp _).symm
      _ = ((inv (d ≫ c) ≫ d) ≫ c) ≫ d ≫ inv (c ≫ d) := by rw [hcancel]
      _ = (inv (d ≫ c) ≫ d) ≫ ((c ≫ d) ≫ inv (c ≫ d)) := by simp only [Category.assoc]
      _ = inv (d ≫ c) ≫ d := by rw [IsIso.hom_inv_id, Category.comp_id]
  exact ⟨⟨d ≫ inv (c ≫ d), by rw [← Category.assoc, IsIso.hom_inv_id], by rw [hr, hcancel]⟩⟩

/-- **Weak five lemma (middle component)**: if `(a, b, c)` is a morphism of
`E`-triangles with `a` and `c` isomorphisms, then `b` is an isomorphism. -/
theorem isIso_mid_of_isIso_left_right {S : ExtriangulatedStructure.{w} C}
    {A B D A' B' D' : C} {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A}
    {x' : A' ⟶ B'} {y' : B' ⟶ D'} {δ' : S.EObj D' A'}
    {a : A ⟶ A'} {b : B ⟶ B'} {c : D ⟶ D'}
    (h : S.IsETriangle x y δ) (h' : S.IsETriangle x' y' δ')
    (hx : x ≫ b = a ≫ x') (hy : b ≫ y' = y ≫ c) (hδ : S.pushout a δ = S.pullback c δ')
    [IsIso a] [IsIso c] : IsIso b := by
  have hδ' : S.pushout (inv a) δ' = S.pullback (inv c) δ := by
    have h1 := congrArg (S.pushout (inv a)) hδ
    rw [← S.pushout_comp, IsIso.hom_inv_id, S.pushout_id, S.pushout_pullback] at h1
    have h2 := congrArg (S.pullback (inv c)) h1
    rw [← S.pullback_comp, IsIso.inv_hom_id, S.pullback_id] at h2
    exact h2.symm
  obtain ⟨b', hxb', hb'y⟩ := S.realization_mor h' h hδ'
  have he : IsIso (b ≫ b') := by
    let u := b ≫ b' - 𝟙 B
    have hxu : x ≫ u = 0 := by
      simp only [u, Preadditive.comp_sub, Category.comp_id, reassoc_of% hx, hxb',
        IsIso.hom_inv_id_assoc, sub_self]
    have huy : u ≫ y = 0 := by
      simp only [u, Preadditive.sub_comp, Category.id_comp, Category.assoc, hb'y, reassoc_of% hy,
        IsIso.hom_inv_id, Category.comp_id, sub_self]
    obtain ⟨v, hv⟩ := (h.exists_y_comp_eq_iff u).mp hxu
    refine isIso_of_end_sq_zero (b ≫ b') ?_
    calc u ≫ u = u ≫ (y ≫ v) := by rw [hv]
      _ = (u ≫ y) ≫ v := (Category.assoc _ _ _).symm
      _ = 0 := by rw [huy, zero_comp]
  have he' : IsIso (b' ≫ b) := by
    let u' := b' ≫ b - 𝟙 B'
    have hxu' : x' ≫ u' = 0 := by
      simp only [u', Preadditive.comp_sub, Category.comp_id, reassoc_of% hxb', hx,
        IsIso.inv_hom_id_assoc, sub_self]
    have huy' : u' ≫ y' = 0 := by
      simp only [u', Preadditive.sub_comp, Category.id_comp, Category.assoc, hy, reassoc_of% hb'y,
        IsIso.inv_hom_id, Category.comp_id, sub_self]
    obtain ⟨v', hv'⟩ := (h'.exists_y_comp_eq_iff u').mp hxu'
    refine isIso_of_end_sq_zero (b' ≫ b) ?_
    calc u' ≫ u' = u' ≫ (y' ≫ v') := by rw [hv']
      _ = (u' ≫ y') ≫ v' := (Category.assoc _ _ _).symm
      _ = 0 := by rw [huy', zero_comp]
  exact isIso_of_comp_isIso b b'

/-- Transport `IsETriangle` along isomorphisms on the three terms. -/
theorem IsETriangle.isETriangle_of_iso {S : ExtriangulatedStructure.{w} C}
    {A B D A' B' D' : C} {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A}
    {x' : A' ⟶ B'} {y' : B' ⟶ D'}
    (a : A ≅ A') (b : B ≅ B') (c : D ≅ D')
    (hx : x ≫ b.hom = a.hom ≫ x') (hy : b.hom ≫ y' = y ≫ c.hom)
    (h : S.IsETriangle x y δ) :
    S.IsETriangle x' y' (S.pullback c.inv (S.pushout a.hom δ)) := by
  let δ' := S.pullback c.inv (S.pushout a.hom δ)
  obtain ⟨B'', x'', y'', h''⟩ := S.exists_etriangle δ'
  have hcomp : S.pushout a.hom δ = S.pullback c.hom δ' := by
    dsimp [δ']
    rw [← S.pullback_comp, c.hom_inv_id, S.pullback_id]
  obtain ⟨k, hxk, hky⟩ := S.realization_mor h h'' hcomp
  have : IsIso k := isIso_mid_of_isIso_left_right h h'' hxk hky hcomp
  have hx' : x'' ≫ (asIso k).symm.hom ≫ b.hom = x' := by
    rw [← cancel_epi a.hom, ← hx, ← reassoc_of% hxk]
    simp
  have hy' : ((asIso k).symm.hom ≫ b.hom) ≫ y' = y'' := by
    rw [Category.assoc, hy, ← hky]
    simp
  exact S.isETriangle_of_seqEquiv ⟨(asIso k).symm ≪≫ b, hx', hy'⟩ h''

/-- Transport `IsETriangle` as an equivalence along isomorphisms on the three terms. -/
theorem IsETriangle.isETriangle_iff_of_iso {S : ExtriangulatedStructure.{w} C}
    {A B D A' B' D' : C} {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A}
    {x' : A' ⟶ B'} {y' : B' ⟶ D'}
    (a : A ≅ A') (b : B ≅ B') (c : D ≅ D')
    (hx : x ≫ b.hom = a.hom ≫ x') (hy : b.hom ≫ y' = y ≫ c.hom) :
    S.IsETriangle x y δ ↔
      S.IsETriangle x' y' (S.pullback c.inv (S.pushout a.hom δ)) := by
  refine ⟨fun h ↦ h.isETriangle_of_iso a b c hx hy, fun h' ↦ ?_⟩
  have hx' : x' ≫ b.symm.hom = a.symm.hom ≫ x := by
    simp only [Iso.symm_hom]
    rw [← cancel_epi a.hom, ← Category.assoc, a.hom_inv_id_assoc, ← hx, Category.assoc,
      b.hom_inv_id, Category.comp_id]
  have hy' : b.symm.hom ≫ y = y' ≫ c.symm.hom := by
    simp only [Iso.symm_hom]
    rw [← cancel_mono c.hom, Category.assoc, Category.assoc, c.inv_hom_id, Category.comp_id, ← hy,
      b.inv_hom_id_assoc]
  have hres := h'.isETriangle_of_iso a.symm b.symm c.symm hx' hy'
  simpa [S.pushout_pullback, ← S.pullback_comp, ← S.pushout_comp] using hres

end SectionThree

section Opposite

open Opposite

omit [HasZeroObject C] in
private lemma op_biprod_map_comm {A₁ B₁ A₂ B₂ : Cᵒᵖ}
    (x₁ : A₁ ⟶ B₁) (x₂ : A₂ ⟶ B₂) :
    biprod.map x₁.unop x₂.unop ≫ (biprod.opIso A₁.unop A₂.unop).inv.unop =
      (biprod.opIso B₁.unop B₂.unop).inv.unop ≫ (biprod.map x₁ x₂).unop := by
  apply Quiver.Hom.op_inj
  simp only [op_comp, Quiver.Hom.op_unop]
  apply biprod.hom_ext'
  · rw [biprod.inl_opIso_inv_assoc, ← op_comp, biprod.map_fst, op_comp,
      ← biprod.inl_opIso_inv, biprod.inl_map_assoc, Quiver.Hom.op_unop]
  · rw [biprod.inr_opIso_inv_assoc, ← op_comp, biprod.map_snd, op_comp,
      ← biprod.inr_opIso_inv, biprod.inr_map_assoc, Quiver.Hom.op_unop]

/-- The **opposite extriangulated structure** on `Cᵒᵖ`: `S.op.EObj Z X := S.EObj X.unop Z.unop`,
with pushout and pullback exchanged and `S.op.IsETriangle x y δ ↔ S.IsETriangle y.unop x.unop δ`. -/
def op (S : ExtriangulatedStructure.{w} C) : ExtriangulatedStructure.{w} Cᵒᵖ where
  EObj Z X := S.EObj X.unop Z.unop
  instAddCommGroupEObj Z X := S.instAddCommGroupEObj X.unop Z.unop
  pushout a := S.pullback a.unop
  pushout_id _ := S.pullback_id _
  pushout_comp a b δ := S.pullback_comp b.unop a.unop δ
  pushout_add a b δ := S.pullback_add a.unop b.unop δ
  pullback c := S.pushout c.unop
  pullback_id _ := S.pushout_id _
  pullback_comp c' c δ := S.pushout_comp c.unop c'.unop δ
  pullback_add c d δ := S.pushout_add c.unop d.unop δ
  pushout_pullback a c δ := (S.pushout_pullback c.unop a.unop δ).symm
  IsETriangle x y δ := S.IsETriangle y.unop x.unop δ
  exists_etriangle δ := by
    obtain ⟨B, x, y, h⟩ := S.exists_etriangle δ
    exact ⟨Opposite.op B, y.op, x.op, h⟩
  seqEquiv_of_isETriangle h₁ h₂ := by
    obtain ⟨b, hy, hx⟩ := S.seqEquiv_of_isETriangle h₂ h₁
    refine ⟨b.op, ?_, ?_⟩
    · apply Quiver.Hom.unop_inj; simpa using hx
    · apply Quiver.Hom.unop_inj; simpa using hy
  isETriangle_of_seqEquiv hseq h := by
    obtain ⟨b, hx, hy⟩ := hseq
    refine S.isETriangle_of_seqEquiv ⟨b.unop.symm, ?_, ?_⟩ h
    · have hy' := congrArg Quiver.Hom.unop hy
      simp only [unop_comp] at hy'
      rw [Iso.symm_hom, Iso.unop_inv, ← hy', Category.assoc,
        ← unop_comp, b.inv_hom_id, unop_id, Category.comp_id]
    · have hx' := congrArg Quiver.Hom.unop hx
      simp only [unop_comp] at hx'
      rw [Iso.symm_hom, Iso.unop_inv, ← hx', ← Category.assoc,
        ← unop_comp, b.hom_inv_id, unop_id, Category.id_comp]
  realization_mor h₁ h₂ heq := by
    obtain ⟨b, hb₁, hb₂⟩ := S.realization_mor h₂ h₁ heq.symm
    exact ⟨b.op, Quiver.Hom.unop_inj (by simpa using hb₂),
      Quiver.Hom.unop_inj (by simpa using hb₁)⟩
  isETriangle_zero A D := by
    let ψ : D.unop ⊞ A.unop ≅ (A ⊞ D).unop :=
      biprod.braiding D.unop A.unop ≪≫ (biprod.opIso A.unop D.unop).symm.unop
    refine S.isETriangle_of_seqEquiv ⟨ψ, ?_, ?_⟩ (S.isETriangle_zero D.unop A.unop)
    · apply Quiver.Hom.op_inj
      have hinl : (biprod.inl : D.unop ⟶ D.unop ⊞ A.unop) ≫
          (biprod.braiding D.unop A.unop).hom = biprod.inr := by
        apply biprod.hom_ext <;> simp
      calc ((biprod.inl : D.unop ⟶ D.unop ⊞ A.unop) ≫ ψ.hom).op
          = (biprod.opIso A.unop D.unop).inv ≫
              ((biprod.inl : D.unop ⟶ D.unop ⊞ A.unop) ≫
                (biprod.braiding D.unop A.unop).hom).op := by
            simp only [ψ, Iso.trans_hom, Iso.unop_hom, Iso.symm_hom, Category.assoc, op_comp,
              Quiver.Hom.op_unop]
        _ = (biprod.opIso A.unop D.unop).inv ≫ biprod.inr.op := by rw [hinl]
        _ = biprod.snd := biprod.opIso_inv_inr_op _ _
    · have hfst : (biprod.opIso A.unop D.unop).symm.unop.hom ≫
          (biprod.inl : A ⟶ A ⊞ D).unop = biprod.fst := by
        apply Quiver.Hom.op_inj
        simp only [Iso.unop_hom, Iso.symm_hom, op_comp, Quiver.Hom.op_unop]
        exact biprod.inl_opIso_inv _ _
      calc ψ.hom ≫ (biprod.inl : A ⟶ A ⊞ D).unop
          = (biprod.braiding D.unop A.unop).hom ≫
              (biprod.opIso A.unop D.unop).symm.unop.hom ≫ (biprod.inl : A ⟶ A ⊞ D).unop :=
            Category.assoc _ _ _
        _ = (biprod.braiding D.unop A.unop).hom ≫ biprod.fst := by rw [hfst]
        _ = biprod.snd := by simp
  isETriangle_biprod {A B D A' B' D' x y δ x' y' δ'} h₁ h₂ := by
    have hb := S.isETriangle_biprod h₁ h₂
    let eD : D.unop ⊞ D'.unop ≅ (D ⊞ D').unop := (biprod.opIso D.unop D'.unop).symm.unop
    let eB : B.unop ⊞ B'.unop ≅ (B ⊞ B').unop := (biprod.opIso B.unop B'.unop).symm.unop
    let eA : A.unop ⊞ A'.unop ≅ (A ⊞ A').unop := (biprod.opIso A.unop A'.unop).symm.unop
    have htr := hb.isETriangle_of_iso eD eB eA
      (op_biprod_map_comm y y') (op_biprod_map_comm x x').symm
    have hδeq : S.pullback eA.inv (S.pushout eD.hom
        (S.pullback biprod.fst (S.pushout biprod.inl δ) +
          S.pullback biprod.snd (S.pushout biprod.inr δ'))) =
        S.pushout (biprod.fst : D ⊞ D' ⟶ D).unop (S.pullback (biprod.inl : A ⟶ A ⊞ A').unop δ) +
          S.pushout (biprod.snd : D ⊞ D' ⟶ D').unop
            (S.pullback (biprod.inr : A' ⟶ A ⊞ A').unop δ') := by
      simp only [map_add, ← S.pushout_pullback, ← S.pullback_comp, ← S.pushout_comp]
      have h1 : eA.inv ≫ biprod.fst = (biprod.inl : A ⟶ A ⊞ A').unop :=
        Quiver.Hom.op_inj (by simp [eA])
      have h2 : eA.inv ≫ biprod.snd = (biprod.inr : A' ⟶ A ⊞ A').unop :=
        Quiver.Hom.op_inj (by simp [eA])
      have h3 : biprod.inl ≫ eD.hom = (biprod.fst : D ⊞ D' ⟶ D).unop :=
        Quiver.Hom.op_inj (by simp [eD])
      have h4 : biprod.inr ≫ eD.hom = (biprod.snd : D ⊞ D' ⟶ D').unop :=
        Quiver.Hom.op_inj (by simp [eD])
      rw [h1, h2, h3, h4, S.pushout_pullback, S.pushout_pullback]
    rwa [hδeq] at htr
  et3 h₁ h₂ hcomm := by
    have hcomm' : _ = _ := congrArg Quiver.Hom.unop hcomm
    simp only [unop_comp] at hcomm'
    obtain ⟨a, ha₁, ha₂⟩ := S.et3op h₂ h₁ hcomm'
    exact ⟨a.op, Quiver.Hom.unop_inj (by simpa using ha₁), ha₂.symm⟩
  et3op h₁ h₂ hcomm := by
    have hcomm' : _ = _ := congrArg Quiver.Hom.unop hcomm
    simp only [unop_comp] at hcomm'
    obtain ⟨c, hc₁, hc₂⟩ := S.et3 h₂ h₁ hcomm'
    exact ⟨c.op, Quiver.Hom.unop_inj (by simpa using hc₁), hc₂.symm⟩
  et4 h₁ h₂ := by
    obtain ⟨E₀, h'₀, d₀, e₀, δ'', ht1, ht2, hc1, hc2, hd, he⟩ := S.et4op h₁ h₂
    refine ⟨Opposite.op E₀, h'₀.op, d₀.op, e₀.op, δ'', ht1, ht2, ?_, ?_, hd, he⟩
    · exact Quiver.Hom.unop_inj (by simpa using hc1)
    · exact Quiver.Hom.unop_inj (by simpa using hc2)
  et4op h₁ h₂ := by
    obtain ⟨E₀, h'₀, d₀, e₀, δ'', ht1, ht2, hc1, hc2, hd, he⟩ := S.et4 h₁ h₂
    refine ⟨Opposite.op E₀, h'₀.op, d₀.op, e₀.op, δ'', ht1, ht2, ?_, ?_, hd, he⟩
    · exact Quiver.Hom.unop_inj (by simpa using hc1)
    · exact Quiver.Hom.unop_inj (by simpa using hc2)

lemma op_EObj (S : ExtriangulatedStructure.{w} C) (Z X : Cᵒᵖ) :
    S.op.EObj Z X = S.EObj X.unop Z.unop := rfl

@[simp]
lemma op_pushout (S : ExtriangulatedStructure.{w} C) {Z X X' : Cᵒᵖ} (a : X ⟶ X')
    (δ : S.op.EObj Z X) :
    S.op.pushout a δ = S.pullback a.unop δ := rfl

@[simp]
lemma op_pullback (S : ExtriangulatedStructure.{w} C) {Z' Z X : Cᵒᵖ} (c : Z' ⟶ Z)
    (δ : S.op.EObj Z X) :
    S.op.pullback c δ = S.pushout c.unop δ := rfl

@[simp]
lemma op_isETriangle (S : ExtriangulatedStructure.{w} C) {A B D : Cᵒᵖ}
    (x : A ⟶ B) (y : B ⟶ D) (δ : S.op.EObj D A) :
    S.op.IsETriangle x y δ ↔ S.IsETriangle y.unop x.unop δ := Iff.rfl

/-- `S.op` has an `E`-triangle `y.op, x.op` iff `S` has the `E`-triangle `x, y`. -/
theorem op_isETriangle_op (S : ExtriangulatedStructure.{w} C) {A B D : C}
    (x : A ⟶ B) (y : B ⟶ D) (δ : S.EObj D A) :
    S.op.IsETriangle y.op x.op δ ↔ S.IsETriangle x y δ := Iff.rfl

/-- Exactness of `EObj(W, A) → EObj(W, B) → EObj(W, D)`. -/
theorem IsETriangle.pushout_y_eq_zero_iff {S : ExtriangulatedStructure.{w} C} {A B D W : C}
    {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A} (h : S.IsETriangle x y δ) (ξ : S.EObj W B) :
    S.pushout y ξ = 0 ↔ ∃ η : S.EObj W A, S.pushout x η = ξ :=
  IsETriangle.pullback_x_eq_zero_iff (S := S.op) ((S.op_isETriangle_op x y δ).mpr h) ξ

end Opposite

section WeakFiveLemmaRest

open Opposite

/-- **Weak five lemma (right component)**: if `(a, b, c)` is a morphism of
`E`-triangles with `a` and `b` isomorphisms, then `c` is an isomorphism. -/
theorem isIso_right_of_isIso_left_mid {S : ExtriangulatedStructure.{w} C}
    {A B D A' B' D' : C} {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A}
    {x' : A' ⟶ B'} {y' : B' ⟶ D'} {δ' : S.EObj D' A'}
    {a : A ⟶ A'} {b : B ⟶ B'} {c : D ⟶ D'}
    (h : S.IsETriangle x y δ) (h' : S.IsETriangle x' y' δ')
    (hx : x ≫ b = a ≫ x') (hy : b ≫ y' = y ≫ c) (hδ : S.pushout a δ = S.pullback c δ')
    [IsIso a] [IsIso b] : IsIso c := by
  have h1 : S.IsETriangle x' (inv b ≫ y) (S.pushout a δ) := by
    have ht := h.isETriangle_of_iso (asIso a) (asIso b) (Iso.refl D) hx
      (show b ≫ (inv b ≫ y) = y ≫ 𝟙 D by simp)
    simpa using ht
  rw [hδ] at h1
  have hy1c : (inv b ≫ y) ≫ c = y' := by simp [← hy]
  obtain ⟨d, hd, hδ'⟩ := S.et3 h' h1 (a := 𝟙 A') (b := 𝟙 B') (by simp)
  simp only [Category.id_comp, S.pushout_id] at hd hδ'
  have hu : IsIso (c ≫ d) := by
    let u := c ≫ d - 𝟙 D
    have hyu : (inv b ≫ y) ≫ u = 0 := by
      dsimp [u]
      rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hy1c, hd, sub_self]
    have hpu : S.pullback u (S.pullback c δ') = 0 := by
      dsimp [u]
      rw [sub_eq_add_neg, S.pullback_add, S.pullback_neg_mor, S.pullback_id,
        ← S.pullback_comp, Category.assoc, S.pullback_comp c (d ≫ c) δ',
        S.pullback_comp d c δ', ← hδ', add_neg_cancel]
    obtain ⟨g, hg⟩ := (h1.exists_comp_y_eq_iff u).mp hpu
    refine isIso_of_end_sq_zero (c ≫ d) ?_
    calc u ≫ u = (g ≫ (inv b ≫ y)) ≫ u := congrArg (· ≫ u) hg.symm
      _ = g ≫ ((inv b ≫ y) ≫ u) := Category.assoc _ _ _
      _ = 0 := by rw [hyu, comp_zero]
  have hv : IsIso (d ≫ c) := by
    let v := d ≫ c - 𝟙 D'
    have hyv : y' ≫ v = 0 := by
      dsimp [v]
      rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, ← hd, hy1c, sub_self]
    have hpv : S.pullback v δ' = 0 := by
      dsimp [v]
      rw [sub_eq_add_neg, S.pullback_add, S.pullback_neg_mor, S.pullback_id,
        S.pullback_comp d c δ', ← hδ', add_neg_cancel]
    obtain ⟨g', hg'⟩ := (h'.exists_comp_y_eq_iff v).mp hpv
    refine isIso_of_end_sq_zero (d ≫ c) ?_
    calc v ≫ v = (g' ≫ y') ≫ v := congrArg (· ≫ v) hg'.symm
      _ = g' ≫ (y' ≫ v) := Category.assoc _ _ _
      _ = 0 := by rw [hyv, comp_zero]
  exact isIso_of_comp_isIso c d

/-- **Weak five lemma (left component)**: if `(a, b, c)` is a morphism of
`E`-triangles with `b` and `c` isomorphisms, then `a` is an isomorphism. -/
theorem isIso_left_of_isIso_mid_right {S : ExtriangulatedStructure.{w} C}
    {A B D A' B' D' : C} {x : A ⟶ B} {y : B ⟶ D} {δ : S.EObj D A}
    {x' : A' ⟶ B'} {y' : B' ⟶ D'} {δ' : S.EObj D' A'}
    {a : A ⟶ A'} {b : B ⟶ B'} {c : D ⟶ D'}
    (h : S.IsETriangle x y δ) (h' : S.IsETriangle x' y' δ')
    (hx : x ≫ b = a ≫ x') (hy : b ≫ y' = y ≫ c) (hδ : S.pushout a δ = S.pullback c δ')
    [IsIso b] [IsIso c] : IsIso a := by
  have : IsIso b.op := inferInstance
  have : IsIso c.op := inferInstance
  have hiso : IsIso a.op := S.op.isIso_right_of_isIso_left_mid
    ((S.op_isETriangle_op x' y' δ').mpr h') ((S.op_isETriangle_op x y δ).mpr h)
    (a := c.op) (b := b.op) (c := a.op)
    (by simpa only [← op_comp] using congrArg Quiver.Hom.op hy)
    (by simpa only [← op_comp] using congrArg Quiver.Hom.op hx) hδ.symm
  exact isIso_of_op a

end WeakFiveLemmaRest

section BaseChangeAndSquares

open Opposite

private theorem isETriangle_graph (S : ExtriangulatedStructure.{w} C) {A D : C} (f : A ⟶ D) :
    S.IsETriangle (biprod.lift f (𝟙 A) : A ⟶ D ⊞ A)
      (biprod.desc (𝟙 D) (-f) : D ⊞ A ⟶ D) (0 : S.EObj D A) := by
  let b : A ⊞ D ≅ D ⊞ A :=
    { hom := biprod.desc (biprod.lift f (𝟙 A)) biprod.inl
      inv := biprod.desc biprod.inr (biprod.inl - f ≫ biprod.inr)
      hom_inv_id := by
        apply biprod.hom_ext'
        · apply biprod.hom_ext <;> simp
        · apply biprod.hom_ext <;> simp
      inv_hom_id := by
        apply biprod.hom_ext'
        · apply biprod.hom_ext <;> simp
        · apply biprod.hom_ext <;> simp }
  refine S.isETriangle_of_seqEquiv ⟨b, ?_, ?_⟩ (S.isETriangle_zero A D)
  · simp [b]
  · apply biprod.hom_ext' <;> simp [b]

/-- **Pushout of an `E`-triangle**: given an `E`-triangle `A → B → C'` realizing `δ` and any
morphism `f : A ⟶ D`, there exists an `E`-triangle `D → E → C'` realizing `pushout f δ` together
with a morphism `g : B ⟶ E` completing the pushout square and making
`A → (f, x) → D ⊞ B → (-d, g) → E` an `E`-triangle realizing `pullback e δ`. -/
theorem pushout_etriangle (S : ExtriangulatedStructure.{w} C) {A B C' D : C}
    {x : A ⟶ B} {y : B ⟶ C'} {δ : S.EObj C' A} (h : S.IsETriangle x y δ) (f : A ⟶ D) :
    ∃ (E : C) (d : D ⟶ E) (e : E ⟶ C') (g : B ⟶ E),
      S.IsETriangle d e (S.pushout f δ) ∧ x ≫ g = f ≫ d ∧ g ≫ e = y ∧
        S.IsETriangle (biprod.lift f x) (biprod.desc (-d) g) (S.pullback e δ) := by
  have h1 := isETriangle_graph S f
  have h2 : S.IsETriangle (biprod.map (𝟙 D) x) (biprod.desc (0 : D ⟶ C') y)
      (S.pushout (biprod.inr : A ⟶ D ⊞ A) δ) := by
    have hb := S.isETriangle_biprod (IsETriangle.id_zero S D) h
    let cIso : (0 : C) ⊞ C' ≅ C' :=
      { hom := biprod.snd
        inv := biprod.inr
        hom_inv_id := by
          apply biprod.hom_ext'
          · exact (isZero_zero C).eq_of_src _ _
          · simp
        inv_hom_id := by simp }
    have htr := hb.isETriangle_of_iso (x' := biprod.map (𝟙 D) x)
      (y' := biprod.desc (0 : D ⟶ C') y) (Iso.refl (D ⊞ A)) (Iso.refl (D ⊞ B)) cIso
      (by simp) (by apply biprod.hom_ext' <;> simp [cIso])
    simp only [Iso.refl_hom, S.pushout_id] at htr
    have hδ : S.pullback cIso.inv
        (S.pullback biprod.fst (S.pushout biprod.inl (0 : S.EObj 0 D)) +
          S.pullback biprod.snd (S.pushout biprod.inr δ)) =
        S.pushout (biprod.inr : A ⟶ D ⊞ A) δ := by
      simp [cIso, ← S.pullback_comp]
    rwa [hδ] at htr
  obtain ⟨E, h', d0, e, δ'', hcomp, hpush, hcomm1, hcomm2, _, hpushδ⟩ := S.et4 h1 h2
  let d := -d0
  let g := (biprod.inr : B ⟶ D ⊞ B) ≫ h'
  have hd0 : (biprod.inl : D ⟶ D ⊞ B) ≫ h' = d0 := by
    have := biprod.inl ≫= hcomm1
    simpa using this.symm
  have hxg : x ≫ g = f ≫ d := by
    have := biprod.inr ≫= hcomm1
    simp only [biprod.inr_desc_assoc, biprod.inr_map_assoc] at this
    simpa [g, d, Preadditive.comp_neg] using this.symm
  have hge : g ≫ e = y := by
    have := biprod.inr ≫= hcomm2
    simpa [g] using this
  have htri1 : S.IsETriangle d e (S.pushout f δ) := by
    let negIso : D ≅ D := ⟨-𝟙 D, -𝟙 D, by simp, by simp⟩
    have htr := hpush.isETriangle_of_iso (x' := d) (y' := e) negIso (Iso.refl E) (Iso.refl C')
      (by simp [d, negIso]) (by simp)
    have hδeq : S.pullback (Iso.refl C').inv
        (S.pushout negIso.hom (S.pushout (biprod.desc (𝟙 D) (-f))
          (S.pushout biprod.inr δ))) = S.pushout f δ := by
      simp [negIso, ← S.pushout_comp]
    rwa [hδeq] at htr
  have htri2 : S.IsETriangle (biprod.lift f x) (biprod.desc (-d) g) (S.pullback e δ) := by
    have hlift : biprod.lift f (𝟙 A) ≫ biprod.map (𝟙 D) x = biprod.lift f x := by
      apply biprod.hom_ext <;> simp
    have hdesc : h' = biprod.desc (-d) g := by
      apply biprod.hom_ext'
      · simp [d, hd0]
      · simp [g]
    have hδ'' : δ'' = S.pullback e δ := by
      have h0 := congrArg (S.pushout (biprod.snd : D ⊞ A ⟶ A)) hpushδ
      simp only [← S.pushout_comp, S.pushout_pullback] at h0
      simpa using h0
    rw [← hlift, ← hdesc, ← hδ'']
    exact hcomp
  exact ⟨E, d, e, g, htri1, hxg, hge, htri2⟩

/-- **Pushout of an `E`-triangle along a given morphism of triangles**: given a morphism
`(f, g, 𝟙 C')` from `(x, y, δ)` to `(d, e, pushout f δ)`, there exists `g' : B ⟶ E` still forming a
morphism `(f, g', 𝟙 C')` such that `A → (f, x) → D ⊞ B → (-d, g') → E` is an `E`-triangle
realizing `pullback e δ`. -/
theorem pushout_etriangle_of_mor (S : ExtriangulatedStructure.{w} C) {A B C' D E : C}
    {x : A ⟶ B} {y : B ⟶ C'} {δ : S.EObj C' A} (h : S.IsETriangle x y δ)
    (f : A ⟶ D) {d : D ⟶ E} {e : E ⟶ C'} (h' : S.IsETriangle d e (S.pushout f δ)) :
    ∃ g' : B ⟶ E, x ≫ g' = f ≫ d ∧ g' ≫ e = y ∧
      S.IsETriangle (biprod.lift f x) (biprod.desc (-d) g') (S.pullback e δ) := by
  obtain ⟨E₁, d₁, e₁, g₁, hd₁e₁, hxg₁, hg₁e₁, hbi⟩ := S.pushout_etriangle h f
  obtain ⟨φ, hφd, hφe⟩ := S.seqEquiv_of_isETriangle hd₁e₁ h'
  refine ⟨g₁ ≫ φ.hom, ?_, ?_, ?_⟩
  · rw [reassoc_of% hxg₁, hφd]
  · rw [Category.assoc, hφe, hg₁e₁]
  · have htr := hbi.isETriangle_of_iso (x' := biprod.lift f x) (y' := biprod.desc (-d) (g₁ ≫ φ.hom))
      (Iso.refl A) (Iso.refl (D ⊞ B)) φ (by simp) (by apply biprod.hom_ext' <;> simp [hφd])
    rw [Iso.refl_hom, S.pushout_id, ← hφe, S.pullback_comp, ← S.pullback_comp φ.inv φ.hom,
      φ.inv_hom_id, S.pullback_id] at htr
    exact htr

private theorem pullback_etriangle_biproduct_helper (S : ExtriangulatedStructure.{w} C)
    {A B C' D E : C} {y : B ⟶ C'} {δ : S.EObj C' A} (f : D ⟶ C') (e : A ⟶ E)
    (d : E ⟶ D) (g : E ⟶ B)
    (htri : S.op.IsETriangle (biprod.lift f.op y.op)
      (biprod.desc (-d.op) g.op) (S.op.pullback e.op δ)) :
    S.IsETriangle (biprod.lift (-d) g) (biprod.desc f y) (S.pushout e δ) := by
  have htr := htri.isETriangle_of_iso
    (x' := (biprod.desc f y).op) (y' := (biprod.lift (-d) g).op)
    (Iso.refl (Opposite.op C')) (biprod.opIso D B).symm (Iso.refl (Opposite.op E))
    (by
      rw [Iso.refl_hom, Category.id_comp, Iso.symm_hom]
      apply Quiver.Hom.unop_inj
      rw [unop_comp]
      apply biprod.hom_ext'
      · apply Quiver.Hom.op_inj
        simp only [op_comp, Quiver.Hom.op_unop, Category.assoc, biprod.opIso_inv_inl_op]
        rw [biprod.lift_fst, ← op_comp, biprod.inl_desc]
      · apply Quiver.Hom.op_inj
        simp only [op_comp, Quiver.Hom.op_unop, Category.assoc, biprod.opIso_inv_inr_op]
        rw [biprod.lift_snd, ← op_comp, biprod.inr_desc])
    (by
      rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom]
      apply biprod.hom_ext'
      · rw [biprod.inl_opIso_inv_assoc, ← op_comp, biprod.lift_fst, biprod.inl_desc]
        rfl
      · rw [biprod.inr_opIso_inv_assoc, ← op_comp, biprod.lift_snd, biprod.inr_desc])
  rw [Iso.refl_inv, Iso.refl_hom, S.op.pullback_id, S.op.pushout_id] at htr
  exact (S.op_isETriangle_op _ _ _).mp htr

/-- **Pullback of an `E`-triangle**: given an `E`-triangle `A → B → C'` realizing `δ` and any
morphism `f : D ⟶ C'`, there exists an `E`-triangle `A → E → D` realizing `pullback f δ` together
with `g : E ⟶ B` completing the pullback square and making
`E → (-d, g) → D ⊞ B → (f, y) → C'` an `E`-triangle realizing `pushout e δ`. -/
theorem pullback_etriangle (S : ExtriangulatedStructure.{w} C) {A B C' D : C}
    {x : A ⟶ B} {y : B ⟶ C'} {δ : S.EObj C' A} (h : S.IsETriangle x y δ) (f : D ⟶ C') :
    ∃ (E : C) (e : A ⟶ E) (d : E ⟶ D) (g : E ⟶ B),
      S.IsETriangle e d (S.pullback f δ) ∧ e ≫ g = x ∧ g ≫ y = d ≫ f ∧
        S.IsETriangle (biprod.lift (-d) g) (biprod.desc f y) (S.pushout e δ) := by
  obtain ⟨E₀, d₀, e₀, g₀, htri1, hyf, hge, htri2⟩ :=
    S.op.pushout_etriangle ((S.op_isETriangle_op x y δ).mpr h) f.op
  refine ⟨E₀.unop, e₀.unop, d₀.unop, g₀.unop, htri1,
    by simpa using congrArg Quiver.Hom.unop hge,
    by simpa using congrArg Quiver.Hom.unop hyf, ?_⟩
  exact pullback_etriangle_biproduct_helper S f e₀.unop d₀.unop g₀.unop htri2

/-- **Pullback of an `E`-triangle along a given morphism of triangles**: given an `E`-triangle
`A → E → D` realizing `pullback f δ`, there exists `g' : E ⟶ B` forming a morphism `(𝟙 A, g', f)`
such that `E → (-d, g') → D ⊞ B → (f, y) → C'` is an `E`-triangle realizing `pushout e δ`. -/
theorem pullback_etriangle_of_mor (S : ExtriangulatedStructure.{w} C) {A B C' D E : C}
    {x : A ⟶ B} {y : B ⟶ C'} {δ : S.EObj C' A} (h : S.IsETriangle x y δ)
    (f : D ⟶ C') {e : A ⟶ E} {d : E ⟶ D} (h' : S.IsETriangle e d (S.pullback f δ)) :
    ∃ g' : E ⟶ B, e ≫ g' = x ∧ g' ≫ y = d ≫ f ∧
      S.IsETriangle (biprod.lift (-d) g') (biprod.desc f y) (S.pushout e δ) := by
  obtain ⟨g'₀, h₁, h₂, htri⟩ := S.op.pushout_etriangle_of_mor
    ((S.op_isETriangle_op x y δ).mpr h) f.op ((S.op_isETriangle_op e d (S.pullback f δ)).mpr h')
  refine ⟨g'₀.unop, by simpa using congrArg Quiver.Hom.unop h₂,
    by simpa using congrArg Quiver.Hom.unop h₁, ?_⟩
  exact pullback_etriangle_biproduct_helper S f e d g'₀.unop htri

/-- **Pullback square of two `E`-triangles**: given two `E`-triangles `A₁ → B₁ → C'` and
`A₂ → B₂ → C'` with the same third term, there exists a commutative pullback square `(p₁, p₂)` over
`(y₁, y₂)` completing simultaneously to `E`-triangles `A₁ → M → B₂` (realizing `pullback y₂ δ₁`)
and `A₂ → M → B₁` (realizing `pullback y₁ δ₂`). -/
theorem pullback_square_etriangle (S : ExtriangulatedStructure.{w} C) {A₁ B₁ A₂ B₂ C' : C}
    {x₁ : A₁ ⟶ B₁} {y₁ : B₁ ⟶ C'} {δ₁ : S.EObj C' A₁}
    {x₂ : A₂ ⟶ B₂} {y₂ : B₂ ⟶ C'} {δ₂ : S.EObj C' A₂}
    (h₁ : S.IsETriangle x₁ y₁ δ₁) (h₂ : S.IsETriangle x₂ y₂ δ₂) :
    ∃ (M : C) (m₁ : A₁ ⟶ M) (p₂ : M ⟶ B₂) (m₂ : A₂ ⟶ M) (p₁ : M ⟶ B₁),
      S.IsETriangle m₁ p₂ (S.pullback y₂ δ₁) ∧ S.IsETriangle m₂ p₁ (S.pullback y₁ δ₂) ∧
        m₁ ≫ p₁ = x₁ ∧ m₂ ≫ p₂ = x₂ ∧ p₁ ≫ y₁ = p₂ ≫ y₂ := by
  obtain ⟨M, m₁, p₂, p₁, htri1, hm₁p₁, hp₁y₁, hbi1⟩ := S.pullback_etriangle h₁ y₂
  obtain ⟨M', m'₂, p'₁, p'₂, htri2, hm'₂p'₂, _, hbi2⟩ := S.pullback_etriangle h₂ y₁
  let negM' : M' ≅ M' := ⟨-𝟙 M', -𝟙 M', by simp, by simp⟩
  let swap : B₁ ⊞ B₂ ≅ B₂ ⊞ B₁ := biprod.braiding B₁ B₂
  have hbi2' : S.IsETriangle (biprod.lift (-p'₂) p'₁) (biprod.desc y₂ y₁)
      (S.pushout (-m'₂) δ₂) := by
    have htr := hbi2.isETriangle_of_iso (x' := biprod.lift (-p'₂) p'₁) (y' := biprod.desc y₂ y₁)
      negM' swap (Iso.refl C')
      (by apply biprod.hom_ext <;> simp [negM', swap])
      (by apply biprod.hom_ext' <;> simp [swap])
    simpa [negM', ← S.pushout_comp] using htr
  obtain ⟨a, ha1, ha2⟩ := S.et3op hbi1 hbi2' (b := 𝟙 (B₂ ⊞ B₁)) (c := 𝟙 C') (by simp)
  simp only [Category.comp_id, S.pullback_id] at ha1 ha2
  have : IsIso a := S.isIso_left_of_isIso_mid_right (b := 𝟙 (B₂ ⊞ B₁)) (c := 𝟙 C') hbi1 hbi2'
    (by simpa using ha1) (by simp) (by simpa using ha2)
  have hap₂ : a ≫ p'₂ = p₂ := by
    have h := ha1 =≫ biprod.fst
    simpa using h.symm
  have hap₁ : a ≫ p'₁ = p₁ := by
    have h := ha1 =≫ biprod.snd
    simpa using h.symm
  let m₂ := m'₂ ≫ inv a
  refine ⟨M, m₁, p₂, m₂, p₁, htri1, ?_, hm₁p₁, ?_, hp₁y₁⟩
  · have htr := htri2.isETriangle_of_iso (x' := m₂) (y' := p₁)
      (Iso.refl A₂) (asIso a).symm (Iso.refl B₁)
      (by simp [m₂]) (by simp [← hap₁])
    simpa using htr
  · simp [m₂, ← hap₂, hm'₂p'₂]

/-- **Pushout square of two `E`-triangles**: dual to `pullback_square_etriangle`. -/
theorem pushout_square_etriangle (S : ExtriangulatedStructure.{w} C) {A B₁ C₁ B₂ C₂ : C}
    {x₁ : A ⟶ B₁} {y₁ : B₁ ⟶ C₁} {δ₁ : S.EObj C₁ A}
    {x₂ : A ⟶ B₂} {y₂ : B₂ ⟶ C₂} {δ₂ : S.EObj C₂ A}
    (h₁ : S.IsETriangle x₁ y₁ δ₁) (h₂ : S.IsETriangle x₂ y₂ δ₂) :
    ∃ (M : C) (q₁ : B₁ ⟶ M) (n₂ : M ⟶ C₂) (q₂ : B₂ ⟶ M) (n₁ : M ⟶ C₁),
      S.IsETriangle q₁ n₂ (S.pushout x₁ δ₂) ∧ S.IsETriangle q₂ n₁ (S.pushout x₂ δ₁) ∧
        x₁ ≫ q₁ = x₂ ≫ q₂ ∧ q₁ ≫ n₁ = y₁ ∧ q₂ ≫ n₂ = y₂ := by
  obtain ⟨M, m₁, p₂, m₂, p₁, htri1, htri2, hmp1, hmp2, hp⟩ :=
    S.op.pullback_square_etriangle
      ((S.op_isETriangle_op x₁ y₁ δ₁).mpr h₁) ((S.op_isETriangle_op x₂ y₂ δ₂).mpr h₂)
  exact ⟨M.unop, p₁.unop, m₂.unop, p₂.unop, m₁.unop, htri2, htri1,
    Quiver.Hom.op_inj (by simpa using hp), Quiver.Hom.op_inj (by simpa using hmp1),
    Quiver.Hom.op_inj (by simpa using hmp2)⟩

end BaseChangeAndSquares

end ExtriangulatedStructure

end CategoryTheory.Extriangulated
