module

public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.WaldhausenCategory.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.GroupTheory.QuotientGroup.Defs

import Mathlib.Algebra.BigOperators.Fin

/-!
# Exact-Sequence Waldhausen Category $E(\mathcal{C})$ and Grothendieck Group $K_0(\mathcal{C})$

Building on `PaperLib.AlgebraicTopology.HigherKTheoryChromatic.WaldhausenCategory.Defs`, this
module develops:

1. **Exact-sequence Waldhausen category $E(\mathcal{C})$**: pushout-corner cofibrations
   (`IsPushoutCornerCofibration`), cofiber-sequence objects and morphisms (`ExtensionObj`,
   `ExtensionHom`), latching cofibrations (`IsLatchingCofibration`, `latchingMap`), componentwise
   pushouts (`extensionPushoutObj`), the Waldhausen category structure
   `instWaldhausenCategoryExtensionObj`, and exactness of the subobject, total-object, and quotient
   projection functors `ExtensionObj.subFunctor`, `ExtensionObj.totalFunctor`, and
   `ExtensionObj.quotFunctor`.
2. **Waldhausen Grothendieck group $K_0(\mathcal{C})$**: the universal abelian group
   `GrothendieckGroup` modulo weak equivalences and cofiber sequences, class constructor `classOf`,
   universal lift `lift`, exact-functor functoriality `map`, and finite filtration telescoping
   (`grothendieckGroup_classOf_last_eq_sum`, `grothendieckGroup_classOf_last_eq_sum_cofiberObj`).

## Main declarations

- `CategoryTheory.WaldhausenCategory.IsPushoutCornerCofibration`,
  `CategoryTheory.WaldhausenCategory.ExtensionObj`,
  `CategoryTheory.WaldhausenCategory.ExtensionHom`,
  `CategoryTheory.WaldhausenCategory.instCategoryExtensionObj`,
  `CategoryTheory.WaldhausenCategory.ExtensionObj.subFunctor`,
  `CategoryTheory.WaldhausenCategory.ExtensionObj.totalFunctor`,
  `CategoryTheory.WaldhausenCategory.ExtensionObj.quotFunctor`,
  `CategoryTheory.WaldhausenCategory.ExtensionObj.zeroObj`,
  `CategoryTheory.WaldhausenCategory.IsLatchingCofibration`,
  `CategoryTheory.WaldhausenCategory.latchingMap`,
  `CategoryTheory.WaldhausenCategory.extensionPushoutObj`,
  `CategoryTheory.WaldhausenCategory.instCategoryWithCofibrationsExtensionObj`,
  `CategoryTheory.WaldhausenCategory.instWaldhausenCategoryExtensionObj`,
  `CategoryTheory.WaldhausenCategory.ExtensionObj.instIsExactFunctorSubFunctor`,
  `CategoryTheory.WaldhausenCategory.ExtensionObj.instIsExactFunctorTotalFunctor`,
  `CategoryTheory.WaldhausenCategory.ExtensionObj.instIsExactFunctorQuotFunctor`.
- `CategoryTheory.WaldhausenCategory.grothendieckRelations`,
  `CategoryTheory.WaldhausenCategory.GrothendieckGroup`,
  `CategoryTheory.WaldhausenCategory.GrothendieckGroup.instAddCommGroup`,
  `CategoryTheory.WaldhausenCategory.GrothendieckGroup.classOf`,
  `CategoryTheory.WaldhausenCategory.GrothendieckGroup.lift`,
  `CategoryTheory.WaldhausenCategory.GrothendieckGroup.map`,
  `CategoryTheory.WaldhausenCategory.grothendieckGroup_classOf_last_eq_sum`,
  `CategoryTheory.WaldhausenCategory.grothendieckGroup_classOf_last_eq_sum_cofiberObj`.
-/

public section

namespace CategoryTheory
open Category Limits ZeroObject

universe v v' v'' u u' u''

/-! ### Exact-sequence Waldhausen category $E(\mathcal{C})$ -/

namespace WaldhausenCategory
open CategoryWithCofibrations
section ExtensionCategory
variable {C : Type u} [Category.{v} C]
/-- Pushout-corner cofibration condition on a commutative square: for every pushout $A' \cup_A B$
of $a : A \to A'$ along $i : A \to B$, the induced map $A' \cup_A B \to B'$ is a cofibration. -/
structure IsPushoutCornerCofibration [CategoryWithCofibrations C] {A B A' B' : C}
    (i : A ⟶ B) (i' : A' ⟶ B') (a : A ⟶ A') (b : B ⟶ B') : Prop where
  /-- Commutativity $i \gg b = a \gg i'$. -/
  w : i ≫ b = a ≫ i'
  /-- Induced map out of any pushout $A' \cup_A B$ to $B'$ is a cofibration. -/
  cofibration_desc {P : C} {u : A' ⟶ P} {v : B ⟶ P} (sq : IsPushout a i u v) :
    cofibrations (sq.desc i' b w.symm)

/-- To show a commutative square is a pushout-corner cofibration, it suffices that the induced map
out of a single pushout $A' \cup_A B \to B'$ is a cofibration. -/
lemma isPushoutCornerCofibration_of_desc [CategoryWithCofibrations C] {A B A' B' P : C}
    {i : A ⟶ B} {i' : A' ⟶ B'} {a : A ⟶ A'} {b : B ⟶ B'} {u : A' ⟶ P} {v : B ⟶ P}
    (h : i ≫ b = a ≫ i') (sq : IsPushout a i u v) (hd : cofibrations (sq.desc i' b h.symm)) :
    IsPushoutCornerCofibration i i' a b :=
  ⟨h, fun sq' ↦ by
    let e := sq'.isoIsPushout _ _ sq
    rw [show sq'.desc i' b h.symm = e.hom ≫ sq.desc i' b h.symm from
      sq'.hom_ext (by rw [sq'.inl_desc, sq'.inl_isoIsPushout_hom_assoc, sq.inl_desc])
        (by rw [sq'.inr_desc, sq'.inr_isoIsPushout_hom_assoc, sq.inr_desc])]
    exact cofibration_comp (cofibration_of_isIso e.hom) hd⟩

/-- Symmetry of the pushout-corner cofibration condition under transposing the square. -/
lemma IsPushoutCornerCofibration.symm [CategoryWithCofibrations C] {A B A' B' : C}
    {i : A ⟶ B} {i' : A' ⟶ B'} {a : A ⟶ A'} {b : B ⟶ B'}
    (h : IsPushoutCornerCofibration i i' a b) : IsPushoutCornerCofibration a b i i' :=
  ⟨h.w.symm, fun sq ↦ by
    rw [show sq.desc b i' h.w = sq.flip.desc i' b h.w.symm from
      sq.hom_ext (by rw [sq.inl_desc, sq.flip.inr_desc]) (by rw [sq.inr_desc, sq.flip.inl_desc])]
    exact h.cofibration_desc sq.flip⟩

/-- In a pushout-corner cofibration square whose left vertical morphism is a cofibration, the
right vertical morphism is also a cofibration. -/
lemma IsPushoutCornerCofibration.cofibration_right [CategoryWithCofibrations C]
    {A B A' B' : C} {i : A ⟶ B} {i' : A' ⟶ B'} {a : A ⟶ A'} {b : B ⟶ B'}
    (h : IsPushoutCornerCofibration i i' a b) (ha : cofibrations a) : cofibrations b := by
  have := hasPushout_of_cofibration a i ha; let sq := IsPushout.of_hasPushout a i
  rw [← sq.inr_desc i' b h.w.symm]
  exact cofibration_comp (cofibration_of_isPushout sq ha) (h.cofibration_desc sq)

/-- Any commutative square whose vertical morphisms are isomorphisms is a pushout-corner
cofibration. -/
lemma IsPushoutCornerCofibration.of_isIso [CategoryWithCofibrations C] {A B A' B' : C}
    {i : A ⟶ B} {i' : A' ⟶ B'} {a : A ⟶ A'} {b : B ⟶ B'} [IsIso a] [IsIso b] (h : i ≫ b = a ≫ i') :
    IsPushoutCornerCofibration i i' a b := by
  let sq : IsPushout a i (inv a ≫ i) (𝟙 B) := IsPushout.of_horiz_isIso ⟨by simp⟩
  exact isPushoutCornerCofibration_of_desc h sq
    (((id_comp _).symm.trans (sq.inr_desc i' b h.symm)).symm ▸ cofibration_of_isIso b)

/-- Any square whose top two objects are zero and whose bottom morphism is a cofibration is a
pushout-corner cofibration. -/
lemma IsPushoutCornerCofibration.of_isZero_top [CategoryWithCofibrations C]
    {A B A' B' : C} {i : A ⟶ B} {i' : A' ⟶ B'} {a : A ⟶ A'} {b : B ⟶ B'}
    (hA : IsZero A) (hB : IsZero B) (hi' : cofibrations i') :
    IsPushoutCornerCofibration i i' a b := by
  have : IsIso i := hA.isIso hB i
  let sq : IsPushout a i (𝟙 A') (inv i ≫ a) := IsPushout.of_vert_isIso ⟨by simp⟩
  have hw : i ≫ b = a ≫ i' := hA.eq_of_src _ _
  exact isPushoutCornerCofibration_of_desc hw sq
    (((id_comp _).symm.trans (sq.inl_desc i' b hw.symm)).symm ▸ hi')

/-- Vertical composition of two pushout-corner cofibration squares whose left vertical morphisms
are cofibrations is a pushout-corner cofibration. -/
lemma IsPushoutCornerCofibration.vcomp [CategoryWithCofibrations C]
    {A B A' B' A'' B'' : C} {i : A ⟶ B} {i' : A' ⟶ B'} {i'' : A'' ⟶ B''}
    {a : A ⟶ A'} {b : B ⟶ B'} {a' : A' ⟶ A''} {b' : B' ⟶ B''}
    (h₁ : IsPushoutCornerCofibration i i' a b) (h₂ : IsPushoutCornerCofibration i' i'' a' b')
    (ha : cofibrations a) (ha' : cofibrations a') :
    IsPushoutCornerCofibration i i'' (a ≫ a') (b ≫ b') := by
  have hw : i ≫ b ≫ b' = (a ≫ a') ≫ i'' := by rw [← assoc, h₁.w, assoc, h₂.w, assoc]
  have hp1 := hasPushout_of_cofibration a i ha; let sq₁ := IsPushout.of_hasPushout a i
  let d₁ : pushout a i ⟶ B' := sq₁.desc i' b h₁.w.symm
  have hp2 := hasPushout_of_cofibration a' (pushout.inl a i) ha'
  let sq₂ := IsPushout.of_hasPushout a' (pushout.inl a i)
  have sq₁₂ : IsPushout (a ≫ a') i (pushout.inl a' (pushout.inl a i))
      (pushout.inr a i ≫ pushout.inr a' (pushout.inl a i)) := (sq₁.flip.paste_vert sq₂.flip).flip
  have hp3 := hasPushout_of_cofibration a' i' ha'; let sq₃ := IsPushout.of_hasPushout a' i'
  let d₂ : pushout a' (pushout.inl a i) ⟶ pushout a' i' :=
    sq₂.desc (pushout.inl a' i') (d₁ ≫ pushout.inr a' i')
      (by rw [← assoc, sq₁.inl_desc, pushout.condition])
  have sq_r : IsPushout d₁ (pushout.inr a' (pushout.inl a i)) (pushout.inr a' i') d₂ :=
    (show IsPushout (pushout.inl a i ≫ d₁) a' (pushout.inr a' i')
      (pushout.inl a' (pushout.inl a i) ≫ d₂) by simpa [d₁, d₂] using sq₃.flip).of_left
        (sq₂.inr_desc _ _ _).symm sq₂.flip
  exact isPushoutCornerCofibration_of_desc hw sq₁₂
    ((sq₁₂.hom_ext (by simp [d₂]) (by simp [d₂, d₁]) :
      sq₁₂.desc i'' (b ≫ b') hw.symm = d₂ ≫ sq₃.desc i'' b' h₂.w.symm).symm ▸
      cofibration_comp (cofibration_of_isPushout sq_r (h₁.cofibration_desc sq₁))
        (h₂.cofibration_desc sq₃))

/-- Cobase change stability of pushout-corner cofibrations when the left vertical morphism is a
cofibration. -/
lemma IsPushoutCornerCofibration.cobase_change [CategoryWithCofibrations C]
    {A B A' B' D E F G : C} {i : A ⟶ B} {i' : A' ⟶ B'} {a : A ⟶ A'} {b : B ⟶ B'}
    {gA : A ⟶ D} {inlA : A' ⟶ F} {inrA : D ⟶ F} {gB : B ⟶ E} {inlB : B' ⟶ G} {inrB : E ⟶ G}
    {j : D ⟶ E} {j' : F ⟶ G} (h : IsPushoutCornerCofibration i i' a b) (ha : cofibrations a)
    (sqA : IsPushout a gA inlA inrA) (sqB : IsPushout b gB inlB inrB)
    (h₁ : i ≫ gB = gA ≫ j) (h₂ : i' ≫ inlB = inlA ≫ j') (h₃ : j ≫ inrB = inrA ≫ j') :
    IsPushoutCornerCofibration j j' inrA inrB := by
  have hp1 := hasPushout_of_cofibration a i ha; let sq₁ := IsPushout.of_hasPushout a i
  let d₁ : pushout a i ⟶ B' := sq₁.desc i' b h.w.symm
  have hp2 := hasPushout_of_cofibration inrA j (cofibration_of_isPushout sqA ha)
  let sq₂ := IsPushout.of_hasPushout inrA j
  let w : pushout a i ⟶ pushout inrA j :=
    sq₁.desc (inlA ≫ pushout.inl inrA j) (gB ≫ pushout.inr inrA j)
      (by rw [← assoc, sqA.w, assoc, pushout.condition, ← assoc, ← h₁, assoc])
  have sq_mid : IsPushout (pushout.inr a i) gB w (pushout.inr inrA j) :=
    (show IsPushout a (i ≫ gB) (pushout.inl a i ≫ w) (pushout.inr inrA j) by
      rw [h₁, sq₁.inl_desc]; exact sqA.paste_vert sq₂).of_top (sq₁.inr_desc _ _ _) sq₁
  let d₂ : pushout inrA j ⟶ G := sq₂.desc j' inrB h₃.symm
  have sq_bot : IsPushout d₁ w inlB d₂ :=
    (show IsPushout (pushout.inr a i ≫ d₁) gB inlB (pushout.inr inrA j ≫ d₂) by
      simpa [d₁, d₂] using sqB).of_left (sq₁.hom_ext
        (by rw [sq₁.inl_desc_assoc, sq₁.inl_desc_assoc, h₂, assoc, sq₂.inl_desc])
        (by rw [sq₁.inr_desc_assoc, sq₁.inr_desc_assoc, sqB.w, assoc, sq₂.inr_desc])) sq_mid
  exact isPushoutCornerCofibration_of_desc h₃ sq₂
    (cofibration_of_isPushout sq_bot (h.cofibration_desc sq₁))

variable (C) in
/-- An object of Waldhausen's exact-sequence category $E(\mathcal{C})$: a cofiber sequence
$A \xrightarrow{i} B \xrightarrow{p} Q$ in $\mathcal{C}$. -/
structure ExtensionObj [CategoryWithCofibrations C] where
  /-- Subobject $A$. -/
  sub : C
  /-- Total object $B$. -/
  total : C
  /-- Quotient object $Q$. -/
  quot : C
  /-- Cofibration $i : A \rightarrowtail B$. -/
  inl : sub ⟶ total
  /-- Quotient projection $p : B \twoheadrightarrow Q$. -/
  inr : total ⟶ quot
  /-- Witness that $A \xrightarrow{i} B \xrightarrow{p} Q$ is a cofiber sequence. -/
  isCofiberSequence : IsCofiberSequence inl inr

/-- A morphism of cofiber sequences in $E(\mathcal{C})$. -/
@[ext]
structure ExtensionHom [CategoryWithCofibrations C] (X Y : ExtensionObj C) where
  /-- Subobject component $f_A : A \to A'$. -/
  subHom : X.sub ⟶ Y.sub
  /-- Total-object component $f_B : B \to B'$. -/
  totalHom : X.total ⟶ Y.total
  /-- Quotient component $f_Q : Q \to Q'$. -/
  quotHom : X.quot ⟶ Y.quot
  /-- Left square commutativity $i \gg f_B = f_A \gg i'$. -/
  comm_inl : X.inl ≫ totalHom = subHom ≫ Y.inl := by aesop_cat
  /-- Right square commutativity $p \gg f_Q = f_B \gg p'$. -/
  comm_inr : X.inr ≫ quotHom = totalHom ≫ Y.inr := by aesop_cat

attribute [reassoc (attr := simp)] ExtensionHom.comm_inl ExtensionHom.comm_inr

/-- Category structure on $E(\mathcal{C})$. -/
instance instCategoryExtensionObj [CategoryWithCofibrations C] : Category.{v} (ExtensionObj C) where
  Hom := ExtensionHom
  id X := ⟨𝟙 X.sub, 𝟙 X.total, 𝟙 X.quot, by simp, by simp⟩
  comp f g := ⟨f.subHom ≫ g.subHom, f.totalHom ≫ g.totalHom, f.quotHom ≫ g.quotHom,
    by rw [ExtensionHom.comm_inl_assoc, ExtensionHom.comm_inl, assoc],
    by rw [ExtensionHom.comm_inr_assoc, ExtensionHom.comm_inr, assoc]⟩

section ExtensionHomSimp
variable [CategoryWithCofibrations C]
/-- The subobject component of the identity morphism in $E(\mathcal{C})$ is the identity. -/
@[simp] lemma ExtensionHom.id_subHom (X : ExtensionObj C) : (𝟙 X : X ⟶ X).subHom = 𝟙 X.sub := rfl

/-- The total-object component of the identity morphism in $E(\mathcal{C})$ is the identity. -/
@[simp] lemma ExtensionHom.id_totalHom (X : ExtensionObj C) :
    (𝟙 X : X ⟶ X).totalHom = 𝟙 X.total := rfl

/-- The quotient component of the identity morphism in $E(\mathcal{C})$ is the identity. -/
@[simp] lemma ExtensionHom.id_quotHom (X : ExtensionObj C) : (𝟙 X : X ⟶ X).quotHom = 𝟙 X.quot := rfl

/-- The subobject component of a composite in $E(\mathcal{C})$ is the composite of subobject
components. -/
@[simp] lemma ExtensionHom.comp_subHom {X Y Z : ExtensionObj C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).subHom = f.subHom ≫ g.subHom := rfl

/-- The total-object component of a composite in $E(\mathcal{C})$ is the composite of total-object
components. -/
@[simp] lemma ExtensionHom.comp_totalHom {X Y Z : ExtensionObj C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).totalHom = f.totalHom ≫ g.totalHom := rfl

/-- The quotient component of a composite in $E(\mathcal{C})$ is the composite of quotient
components. -/
@[simp] lemma ExtensionHom.comp_quotHom {X Y Z : ExtensionObj C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).quotHom = f.quotHom ≫ g.quotHom := rfl
end ExtensionHomSimp

namespace ExtensionObj
variable (C) [CategoryWithCofibrations C]
/-- Subobject projection functor $s : E(\mathcal{C}) \to \mathcal{C}$. -/
@[expose, simps] def subFunctor : ExtensionObj C ⥤ C where obj X := X.sub; map f := f.subHom

/-- Total-object projection functor $t : E(\mathcal{C}) \to \mathcal{C}$. -/
@[expose, simps] def totalFunctor : ExtensionObj C ⥤ C where obj X := X.total; map f := f.totalHom

/-- Quotient projection functor $q : E(\mathcal{C}) \to \mathcal{C}$. -/
@[expose, simps] def quotFunctor : ExtensionObj C ⥤ C where obj X := X.quot; map f := f.quotHom

/-- Distinguished zero cofiber sequence $0 \rightarrowtail 0 \twoheadrightarrow 0$. -/
@[expose] noncomputable def zeroObj : ExtensionObj C where
  sub := 0; total := 0; quot := 0; inl := 𝟙 (0 : C); inr := 𝟙 (0 : C)
  isCofiberSequence := ⟨cofibration_id 0, IsPushout.of_horiz_isIso ⟨(isZero_zero C).eq_of_src _ _⟩⟩

/-- The distinguished zero cofiber sequence `zeroObj C` is a zero object in $E(\mathcal{C})$. -/
lemma isZero_zeroObj : IsZero (zeroObj C) :=
  let h0 := isZero_zero C
  ⟨fun X ↦ ⟨⟨⟨⟨h0.to_ X.sub, h0.to_ X.total, h0.to_ X.quot, h0.eq_of_src _ _, h0.eq_of_src _ _⟩⟩,
    fun _ ↦ ExtensionHom.ext (h0.eq_of_src _ _) (h0.eq_of_src _ _) (h0.eq_of_src _ _)⟩⟩,
   fun X ↦ ⟨⟨⟨⟨h0.from_ X.sub, h0.from_ X.total, h0.from_ X.quot, h0.eq_of_tgt _ _,
      h0.eq_of_tgt _ _⟩⟩,
    fun _ ↦ ExtensionHom.ext (h0.eq_of_tgt _ _) (h0.eq_of_tgt _ _) (h0.eq_of_tgt _ _)⟩⟩⟩
end ExtensionObj

/-- Latching cofibration predicate on $E(\mathcal{C})$: $f_A$ is a cofibration and the latching
morphism $A' \cup_A B \to B'$ is a cofibration. -/
@[expose] def IsLatchingCofibration [CategoryWithCofibrations C] {X Y : ExtensionObj C}
    (f : X ⟶ Y) : Prop :=
  cofibrations f.subHom ∧ IsPushoutCornerCofibration X.inl Y.inl f.subHom f.totalHom

/-- Characterization of a latching cofibration in $E(\mathcal{C})$ via its subobject cofibration
and pushout-corner cofibration square. -/
@[grind =] lemma isLatchingCofibration_iff [CategoryWithCofibrations C]
    {X Y : ExtensionObj C} (f : X ⟶ Y) :
    IsLatchingCofibration f ↔
      cofibrations f.subHom ∧ IsPushoutCornerCofibration X.inl Y.inl f.subHom f.totalHom := Iff.rfl

/-- Canonical latching morphism $A' \cup_A B \to B'$ of $f$ when $f_A$ is a cofibration. -/
noncomputable def latchingMap [CategoryWithCofibrations C] {X Y : ExtensionObj C} (f : X ⟶ Y)
    (hf : cofibrations f.subHom) :
    have := hasPushout_of_cofibration f.subHom X.inl hf; pushout f.subHom X.inl ⟶ Y.total :=
  have := hasPushout_of_cofibration f.subHom X.inl hf; pushout.desc Y.inl f.totalHom f.comm_inl.symm

/-- When $f_A$ is a cofibration, $f$ is a latching cofibration if and only if its canonical
latching morphism `latchingMap f hf` is a cofibration. -/
lemma isLatchingCofibration_iff_latchingMap [CategoryWithCofibrations C] {X Y : ExtensionObj C}
    (f : X ⟶ Y) (hf : cofibrations f.subHom) :
    IsLatchingCofibration f ↔ cofibrations (latchingMap f hf) := by
  have := hasPushout_of_cofibration f.subHom X.inl hf
  let sq := IsPushout.of_hasPushout f.subHom X.inl
  have heq : sq.desc Y.inl f.totalHom f.comm_inl.symm = latchingMap f hf :=
    pushout.hom_ext (by simp [latchingMap]) (by simp [latchingMap])
  exact ⟨fun ⟨_, hpc⟩ ↦ heq ▸ hpc.cofibration_desc sq,
    fun hlat ↦ ⟨hf, isPushoutCornerCofibration_of_desc f.comm_inl sq (heq.symm ▸ hlat)⟩⟩

/-- The total-object component of a latching cofibration is a cofibration. -/
lemma IsLatchingCofibration.cofibration_totalHom [CategoryWithCofibrations C]
    {X Y : ExtensionObj C} {f : X ⟶ Y} (hf : IsLatchingCofibration f) :
    cofibrations f.totalHom := hf.2.cofibration_right hf.1

/-- The quotient component of a latching cofibration is a cofibration. -/
lemma IsLatchingCofibration.cofibration_quotHom [CategoryWithCofibrations C]
    {X Y : ExtensionObj C} {f : X ⟶ Y} (hf : IsLatchingCofibration f) :
    cofibrations f.quotHom :=
  (hf.2.symm.cobase_change (j := 𝟙 (0 : C)) X.isCofiberSequence.1 X.isCofiberSequence.2
    Y.isCofiberSequence.2 ((isZero_zero C).eq_of_tgt _ _) f.comm_inr.symm
    ((isZero_zero C).eq_of_src _ _)).symm.cofibration_right (cofibration_id (0 : C))

/-- Componentwise pushout object in $E(\mathcal{C})$ along a latching cofibration. -/
@[expose] noncomputable def extensionPushoutObj [CategoryWithCofibrations C]
    {X Y Z : ExtensionObj C} (f : X ⟶ Y) (g : X ⟶ Z) (hf : IsLatchingCofibration f)
    [HasPushout f.subHom g.subHom] [HasPushout f.totalHom g.totalHom]
    [HasPushout f.quotHom g.quotHom] : ExtensionObj C :=
  let pInl := pushout.map f.subHom g.subHom f.totalHom g.totalHom Y.inl Z.inl X.inl
    f.comm_inl.symm g.comm_inl.symm
  let pInr := pushout.map f.totalHom g.totalHom f.quotHom g.quotHom Y.inr Z.inr X.inr
    f.comm_inr.symm g.comm_inr.symm
  let h0 := isZero_zero C
  have hpc := hf.2.cobase_change hf.1 (IsPushout.of_hasPushout f.subHom g.subHom)
    (IsPushout.of_hasPushout f.totalHom g.totalHom) g.comm_inl (by simp [pInl]) (by simp [pInl])
  have hsq : IsPushout pInl (h0.from_ _) pInr (h0.to_ _) :=
    { w := by
        have hleg : ∀ (W : ExtensionObj C) (uS : W.sub ⟶ pushout f.subHom g.subHom)
            (uQ : W.quot ⟶ pushout f.quotHom g.quotHom), uS ≫ pInl ≫ pInr = (W.inl ≫ W.inr) ≫ uQ →
            uS ≫ pInl ≫ pInr = uS ≫ h0.from_ _ ≫ h0.to_ _ := fun W uS uQ hu ↦ by
          rw [hu, W.isCofiberSequence.2.w, assoc,
            show h0.from_ W.sub = uS ≫ h0.from_ _ from h0.eq_of_tgt _ _,
            show h0.to_ W.quot ≫ uQ = h0.to_ _ from h0.eq_of_src _ _, assoc]
        exact pushout.hom_ext
          (hleg Y (pushout.inl _ _) (pushout.inl _ _) (by simp [pInl, pInr]))
          (hleg Z (pushout.inr _ _) (pushout.inr _ _) (by simp [pInl, pInr]))
      isColimit' := ⟨PushoutCocone.IsColimit.mk _
        (fun s ↦
          let leg (W : ExtensionObj C) (uS : W.sub ⟶ pushout f.subHom g.subHom)
              (uT : W.total ⟶ pushout f.totalHom g.totalHom) (hu : uS ≫ pInl = W.inl ≫ uT) :
              W.quot ⟶ s.pt := W.isCofiberSequence.2.desc (uT ≫ s.inl) s.inr (by
            have h := uS ≫= s.condition; rw [← assoc, hu, assoc] at h
            rwa [show h0.from_ W.sub = uS ≫ h0.from_ _ from h0.eq_of_tgt _ _, assoc])
          pushout.desc (leg Y (pushout.inl _ _) (pushout.inl _ _) (by simp [pInl]))
            (leg Z (pushout.inr _ _) (pushout.inr _ _) (by simp [pInl])) (by
            have := X.isCofiberSequence.epi; rw [← cancel_epi X.inr]
            simp [leg, ExtensionHom.comm_inr_assoc, ← pushout.condition_assoc]))
        (fun _ ↦ by apply pushout.hom_ext <;> simp [pInr]) (fun _ ↦ h0.eq_of_src _ _)
        (fun _ _ hm _ ↦ by
          have hY := Y.isCofiberSequence.epi; have hZ := Z.isCofiberSequence.epi
          apply pushout.hom_ext <;> [rw [← cancel_epi Y.inr]; rw [← cancel_epi Z.inr]]
          · simpa [pInr] using pushout.inl f.totalHom g.totalHom ≫= hm
          · simpa [pInr] using pushout.inr f.totalHom g.totalHom ≫= hm)⟩ }
  ⟨pushout f.subHom g.subHom, pushout f.totalHom g.totalHom, pushout f.quotHom g.quotHom,
    pInl, pInr, ⟨hpc.symm.cofibration_right Z.isCofiberSequence.1, hsq⟩⟩

/-- The canonical componentwise inclusions exhibit `extensionPushoutObj f g hf` as the pushout of
$f$ and $g$ in $E(\mathcal{C})$. -/
lemma isPushout_extensionPushoutObj [CategoryWithCofibrations C]
    {X Y Z : ExtensionObj C} (f : X ⟶ Y) (g : X ⟶ Z) (hf : IsLatchingCofibration f)
    [HasPushout f.subHom g.subHom] [HasPushout f.totalHom g.totalHom]
    [HasPushout f.quotHom g.quotHom] :
    IsPushout f g
      (⟨pushout.inl f.subHom g.subHom, pushout.inl f.totalHom g.totalHom,
        pushout.inl f.quotHom g.quotHom, by simp [extensionPushoutObj],
        by simp [extensionPushoutObj]⟩ : Y ⟶ extensionPushoutObj f g hf)
      (⟨pushout.inr f.subHom g.subHom, pushout.inr f.totalHom g.totalHom,
        pushout.inr f.quotHom g.quotHom, by simp [extensionPushoutObj],
        by simp [extensionPushoutObj]⟩ : Z ⟶ extensionPushoutObj f g hf) :=
  { w := ExtensionHom.ext pushout.condition pushout.condition pushout.condition
    isColimit' := ⟨PushoutCocone.IsColimit.mk _
      (fun s ↦ ⟨pushout.desc s.inl.subHom s.inr.subHom (congrArg ExtensionHom.subHom s.condition),
        pushout.desc s.inl.totalHom s.inr.totalHom (congrArg ExtensionHom.totalHom s.condition),
        pushout.desc s.inl.quotHom s.inr.quotHom (congrArg ExtensionHom.quotHom s.condition),
        by apply pushout.hom_ext <;> simp [extensionPushoutObj],
        by apply pushout.hom_ext <;> simp [extensionPushoutObj]⟩)
      (fun _ ↦ by apply ExtensionHom.ext <;> exact pushout.inl_desc _ _ _)
      (fun _ ↦ by apply ExtensionHom.ext <;> exact pushout.inr_desc _ _ _)
      (fun _ _ h₁ h₂ ↦ ExtensionHom.ext
        (pushout.hom_ext ((congrArg ExtensionHom.subHom h₁).trans (pushout.inl_desc _ _ _).symm)
          ((congrArg ExtensionHom.subHom h₂).trans (pushout.inr_desc _ _ _).symm))
        (pushout.hom_ext ((congrArg ExtensionHom.totalHom h₁).trans (pushout.inl_desc _ _ _).symm)
          ((congrArg ExtensionHom.totalHom h₂).trans (pushout.inr_desc _ _ _).symm))
        (pushout.hom_ext ((congrArg ExtensionHom.quotHom h₁).trans (pushout.inl_desc _ _ _).symm)
          ((congrArg ExtensionHom.quotHom h₂).trans (pushout.inr_desc _ _ _).symm)))⟩ }

/-- Any pushout square in $E(\mathcal{C})$ along a latching cofibration is a pushout in each of
the subobject, total-object, and quotient components. -/
lemma isPushout_extension_components [CategoryWithCofibrations C]
    {X Y Z W : ExtensionObj C} {f : X ⟶ Y} {g : X ⟶ Z} {inl : Y ⟶ W} {inr : Z ⟶ W}
    (hf : IsLatchingCofibration f) (sq : IsPushout f g inl inr) :
    IsPushout f.subHom g.subHom inl.subHom inr.subHom ∧
      IsPushout f.totalHom g.totalHom inl.totalHom inr.totalHom ∧
      IsPushout f.quotHom g.quotHom inl.quotHom inr.quotHom := by
  have hp1 := hasPushout_of_cofibration f.subHom g.subHom hf.1
  have hp2 := hasPushout_of_cofibration f.totalHom g.totalHom hf.cofibration_totalHom
  have hp3 := hasPushout_of_cofibration f.quotHom g.quotHom hf.cofibration_quotHom
  let sq₀ := isPushout_extensionPushoutObj f g hf
  have hl := sq₀.inl_isoIsPushout_hom Y Z sq; have hr := sq₀.inr_isoIsPushout_hom Y Z sq
  refine ⟨(IsPushout.of_hasPushout f.subHom g.subHom).of_iso (Iso.refl _) (Iso.refl _)
      (Iso.refl _) ((ExtensionObj.subFunctor C).mapIso (sq₀.isoIsPushout Y Z sq)) (by simp)
      (by simp) (by rw [Iso.refl_hom, id_comp]; exact congrArg ExtensionHom.subHom hl)
      (by rw [Iso.refl_hom, id_comp]; exact congrArg ExtensionHom.subHom hr),
    (IsPushout.of_hasPushout f.totalHom g.totalHom).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ((ExtensionObj.totalFunctor C).mapIso (sq₀.isoIsPushout Y Z sq)) (by simp) (by simp)
      (by rw [Iso.refl_hom, id_comp]; exact congrArg ExtensionHom.totalHom hl)
      (by rw [Iso.refl_hom, id_comp]; exact congrArg ExtensionHom.totalHom hr),
    (IsPushout.of_hasPushout f.quotHom g.quotHom).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ((ExtensionObj.quotFunctor C).mapIso (sq₀.isoIsPushout Y Z sq)) (by simp) (by simp)
      (by rw [Iso.refl_hom, id_comp]; exact congrArg ExtensionHom.quotHom hl)
      (by rw [Iso.refl_hom, id_comp]; exact congrArg ExtensionHom.quotHom hr)⟩

/-- Category-with-cofibrations structure on $E(\mathcal{C})$ with latching cofibrations. -/
noncomputable instance instCategoryWithCofibrationsExtensionObj [CategoryWithCofibrations C] :
    CategoryWithCofibrations (ExtensionObj C) where
  zero := ⟨ExtensionObj.zeroObj C, ExtensionObj.isZero_zeroObj C⟩
  cofibrations _ _ f := IsLatchingCofibration f
  isMultiplicative_cofibrations :=
    { id_mem := fun X ↦ ⟨cofibration_id X.sub,
        IsPushoutCornerCofibration.of_isIso (a := 𝟙 X.sub) (b := 𝟙 X.total) (by simp)⟩
      comp_mem := fun _ _ hf hg ↦ ⟨cofibration_comp hf.1 hg.1, hf.2.vcomp hg.2 hf.1 hg.1⟩ }
  isomorphisms_le_cofibrations _ _ f (_ : IsIso f) :=
    have : IsIso f.subHom := inferInstanceAs (IsIso ((ExtensionObj.subFunctor C).map f))
    have : IsIso f.totalHom := inferInstanceAs (IsIso ((ExtensionObj.totalFunctor C).map f))
    ⟨cofibration_of_isIso f.subHom, IsPushoutCornerCofibration.of_isIso f.comm_inl⟩
  cofibration_of_isZero {Z X} hZ f :=
    let e := hZ.iso (ExtensionObj.isZero_zeroObj C)
    have hZsub : IsZero Z.sub := (isZero_zero C).of_iso ((ExtensionObj.subFunctor C).mapIso e)
    have hZtot : IsZero Z.total := (isZero_zero C).of_iso ((ExtensionObj.totalFunctor C).mapIso e)
    ⟨cofibration_of_isZero hZsub f.subHom,
      IsPushoutCornerCofibration.of_isZero_top hZsub hZtot X.isCofiberSequence.1⟩
  hasPushout_of_cofibration f g hf := by
    have hp1 := hasPushout_of_cofibration f.subHom g.subHom hf.1
    have hp2 := hasPushout_of_cofibration f.totalHom g.totalHom hf.cofibration_totalHom
    have hp3 := hasPushout_of_cofibration f.quotHom g.quotHom hf.cofibration_quotHom
    exact (isPushout_extensionPushoutObj f g hf).hasPushout
  isStableUnderCobaseChange_cofibrations := ⟨fun {X _ Z W f g inl inr} sq hf ↦ by
    rcases isPushout_extension_components hf sq.flip with ⟨sqS, sqT, _⟩
    exact ⟨cofibration_of_isPushout sqS hf.1,
      hf.2.cobase_change hf.1 sqS sqT g.comm_inl inr.comm_inl inl.comm_inl⟩⟩

/-- A morphism in $E(\mathcal{C})$ is a cofibration if and only if it is a latching cofibration. -/
@[simp] lemma cofibration_extensionObj_iff [CategoryWithCofibrations C] {X Y : ExtensionObj C}
    (f : X ⟶ Y) : cofibrations f ↔ IsLatchingCofibration f := by rfl

/-- Waldhausen category structure on $E(\mathcal{C})$ with latching cofibrations and
componentwise weak equivalences. -/
noncomputable instance instWaldhausenCategoryExtensionObj [WaldhausenCategory C] :
    WaldhausenCategory (ExtensionObj C) where
  weakEquivalences _ _ f :=
    weakEquivalences f.subHom ∧ weakEquivalences f.totalHom ∧ weakEquivalences f.quotHom
  isMultiplicative_weakEquivalences :=
    { id_mem := fun X ↦ ⟨(weakEquivalences (C := C)).id_mem X.sub,
        (weakEquivalences (C := C)).id_mem X.total, (weakEquivalences (C := C)).id_mem X.quot⟩
      comp_mem := fun _ _ hf hg ↦ ⟨(weakEquivalences (C := C)).comp_mem _ _ hf.1 hg.1,
        (weakEquivalences (C := C)).comp_mem _ _ hf.2.1 hg.2.1,
        (weakEquivalences (C := C)).comp_mem _ _ hf.2.2 hg.2.2⟩ }
  isomorphisms_le_weakEquivalences _ _ f (_ : IsIso f) :=
    have : IsIso f.subHom := inferInstanceAs (IsIso ((ExtensionObj.subFunctor C).map f))
    have : IsIso f.totalHom := inferInstanceAs (IsIso ((ExtensionObj.totalFunctor C).map f))
    have : IsIso f.quotHom := inferInstanceAs (IsIso ((ExtensionObj.quotFunctor C).map f))
    ⟨weakEquivalence_of_isIso f.subHom, weakEquivalence_of_isIso f.totalHom,
      weakEquivalence_of_isIso f.quotHom⟩
  gluing sq sq' hi hi' _ _ _ _ h₁ h₂ h₃ h₄ ha hb hc := by
    rw [cofibration_extensionObj_iff] at hi hi'
    rcases isPushout_extension_components hi sq with ⟨sqS, sqT, sqQ⟩
    rcases isPushout_extension_components hi' sq' with ⟨sqS', sqT', sqQ'⟩
    exact ⟨gluing sqS sqS' hi.1 hi'.1 _ _ _ _ (congrArg ExtensionHom.subHom h₁)
        (congrArg ExtensionHom.subHom h₂) (congrArg ExtensionHom.subHom h₃)
        (congrArg ExtensionHom.subHom h₄) ha.1 hb.1 hc.1,
      gluing sqT sqT' hi.cofibration_totalHom hi'.cofibration_totalHom _ _ _ _
        (congrArg ExtensionHom.totalHom h₁) (congrArg ExtensionHom.totalHom h₂)
        (congrArg ExtensionHom.totalHom h₃) (congrArg ExtensionHom.totalHom h₄)
        ha.2.1 hb.2.1 hc.2.1,
      gluing sqQ sqQ' hi.cofibration_quotHom hi'.cofibration_quotHom _ _ _ _
        (congrArg ExtensionHom.quotHom h₁) (congrArg ExtensionHom.quotHom h₂)
        (congrArg ExtensionHom.quotHom h₃) (congrArg ExtensionHom.quotHom h₄)
        ha.2.2 hb.2.2 hc.2.2⟩

/-- A morphism in $E(\mathcal{C})$ is a weak equivalence if and only if its subobject,
total-object, and quotient components are weak equivalences. -/
@[simp] lemma weakEquivalence_extensionObj_iff [WaldhausenCategory C] {X Y : ExtensionObj C}
    (f : X ⟶ Y) : weakEquivalences f ↔
      weakEquivalences f.subHom ∧ weakEquivalences f.totalHom ∧ weakEquivalences f.quotHom := by rfl

/-- The subobject projection $s : E(\mathcal{C}) \to \mathcal{C}$ is exact. -/
instance ExtensionObj.instIsExactFunctorSubFunctor [WaldhausenCategory C] :
    IsExactFunctor (ExtensionObj.subFunctor C) where
  map_isZero hZ := (isZero_zero C).of_iso
    ((ExtensionObj.subFunctor C).mapIso (hZ.iso (ExtensionObj.isZero_zeroObj C)))
  map_cofibration _ hf := ((cofibration_extensionObj_iff _).1 hf).1
  map_weakEquivalence _ hf := ((weakEquivalence_extensionObj_iff _).1 hf).1
  map_isPushout hi sq :=
    (isPushout_extension_components ((cofibration_extensionObj_iff _).1 hi) sq).1

/-- The total-object projection $t : E(\mathcal{C}) \to \mathcal{C}$ is exact. -/
instance ExtensionObj.instIsExactFunctorTotalFunctor [WaldhausenCategory C] :
    IsExactFunctor (ExtensionObj.totalFunctor C) where
  map_isZero hZ := (isZero_zero C).of_iso
    ((ExtensionObj.totalFunctor C).mapIso (hZ.iso (ExtensionObj.isZero_zeroObj C)))
  map_cofibration _ hf := ((cofibration_extensionObj_iff _).1 hf).cofibration_totalHom
  map_weakEquivalence _ hf := ((weakEquivalence_extensionObj_iff _).1 hf).2.1
  map_isPushout hi sq :=
    (isPushout_extension_components ((cofibration_extensionObj_iff _).1 hi) sq).2.1

/-- The quotient projection $q : E(\mathcal{C}) \to \mathcal{C}$ is exact. -/
instance ExtensionObj.instIsExactFunctorQuotFunctor [WaldhausenCategory C] :
    IsExactFunctor (ExtensionObj.quotFunctor C) where
  map_isZero hZ := (isZero_zero C).of_iso
    ((ExtensionObj.quotFunctor C).mapIso (hZ.iso (ExtensionObj.isZero_zeroObj C)))
  map_cofibration _ hf := ((cofibration_extensionObj_iff _).1 hf).cofibration_quotHom
  map_weakEquivalence _ hf := ((weakEquivalence_extensionObj_iff _).1 hf).2.2
  map_isPushout hi sq :=
    (isPushout_extension_components ((cofibration_extensionObj_iff _).1 hi) sq).2.2
end ExtensionCategory

/-! ### Waldhausen Grothendieck group $K_0(\mathcal{C})$ -/

section GrothendieckGroupSection
variable (C : Type u) [Category.{v} C] [WaldhausenCategory C]
/-- Generating relations for $K_0(\mathcal{C})$ in `FreeAbelianGroup C`. -/
def grothendieckRelations : Set (FreeAbelianGroup C) :=
  { r | (∃ (X Y : C) (w : X ⟶ Y), weakEquivalences w ∧
          r = FreeAbelianGroup.of X - FreeAbelianGroup.of Y) ∨
        (∃ (A B Q : C) (i : A ⟶ B) (p : B ⟶ Q), IsCofiberSequence i p ∧
          r = FreeAbelianGroup.of B - FreeAbelianGroup.of A - FreeAbelianGroup.of Q) }

/-- The Waldhausen Grothendieck group $K_0(\mathcal{C})$. -/
@[expose] def GrothendieckGroup : Type u :=
  FreeAbelianGroup C ⧸ AddSubgroup.closure (grothendieckRelations C)

namespace GrothendieckGroup
/-- Canonical abelian group structure on $K_0(\mathcal{C})$. -/
instance instAddCommGroup : AddCommGroup (GrothendieckGroup C) :=
  inferInstanceAs
    (AddCommGroup (FreeAbelianGroup C ⧸ AddSubgroup.closure (grothendieckRelations C)))

variable {C}
private def mkHom : FreeAbelianGroup C →+ GrothendieckGroup C :=
  QuotientAddGroup.mk' (AddSubgroup.closure (grothendieckRelations C))

/-- Virtual class $[X] \in K_0(\mathcal{C})$ of an object $X \in \mathcal{C}$. -/
def classOf (X : C) : GrothendieckGroup C := mkHom (FreeAbelianGroup.of X)

/-- Weakly equivalent objects represent the same class in $K_0(\mathcal{C})$. -/
lemma classOf_eq_of_weakEquivalence {X Y : C} {w : X ⟶ Y} (hw : weakEquivalences w) :
    classOf X = classOf Y := sub_eq_zero.1 <| by
  rw [classOf, classOf, ← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).2 <| AddSubgroup.subset_closure (Or.inl ⟨X, Y, w, hw, rfl⟩)

/-- Isomorphic objects represent the same class in $K_0(\mathcal{C})$. -/
lemma classOf_eq_of_iso {X Y : C} (e : X ≅ Y) : classOf X = classOf Y :=
  classOf_eq_of_weakEquivalence (weakEquivalence_of_isIso e.hom)

/-- Additivity of classes in $K_0(\mathcal{C})$ on cofiber sequences: $[B] = [A] + [Q]$. -/
lemma classOf_eq_of_isCofiberSequence {A B Q : C} {i : A ⟶ B} {p : B ⟶ Q}
    (h : IsCofiberSequence i p) : classOf B = classOf A + classOf Q := sub_eq_zero.1 <| by
  rw [sub_add_eq_sub_sub, classOf, classOf, classOf, ← map_sub, ← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).2 <|
    AddSubgroup.subset_closure (Or.inr ⟨A, B, Q, i, p, h, rfl⟩)

/-- Every zero object represents $0$ in $K_0(\mathcal{C})$. -/
lemma classOf_of_isZero {Z : C} (hZ : IsZero Z) : classOf Z = 0 := by
  have : IsIso ((isZero_zero C).to_ Z) := (isZero_zero C).isIso hZ _
  have hadd := classOf_eq_of_isCofiberSequence (i := 𝟙 Z) (p := 𝟙 Z)
    ⟨cofibration_id Z, IsPushout.of_horiz_isIso (f := 𝟙 Z) (g := (isZero_zero C).from_ Z)
      (inl := 𝟙 Z) (inr := (isZero_zero C).to_ Z) ⟨hZ.eq_of_src _ _⟩⟩
  exact add_left_cancel (a := classOf Z) (by simpa using hadd.symm)

/-- The chosen zero object represents $0$ in $K_0(\mathcal{C})$. -/
@[simp] lemma classOf_zero : classOf (0 : C) = 0 := classOf_of_isZero (isZero_zero C)

/-- Two additive homomorphisms out of $K_0(\mathcal{C})$ coincide if they agree on all object
classes `classOf X`. -/
@[ext]
lemma hom_ext {G : Type*} [AddCommGroup G] {φ ψ : GrothendieckGroup C →+ G}
    (h : ∀ X : C, φ (classOf X) = ψ (classOf X)) : φ = ψ :=
  QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift.symm.injective (funext h))

/-- Universal property of $K_0(\mathcal{C})$: any map $f : \mathrm{Ob}(\mathcal{C}) \to G$
invariant under weak equivalences and additive on cofiber sequences descends uniquely to
$K_0(\mathcal{C}) \to G$. -/
def lift {G : Type*} [AddCommGroup G] (f : C → G)
    (hw : ∀ {X Y : C} (w : X ⟶ Y), weakEquivalences w → f X = f Y)
    (hcof : ∀ {A B Q : C} (i : A ⟶ B) (p : B ⟶ Q), IsCofiberSequence i p → f B = f A + f Q) :
    GrothendieckGroup C →+ G :=
  QuotientAddGroup.lift (AddSubgroup.closure (grothendieckRelations C)) (FreeAbelianGroup.lift f)
    ((AddSubgroup.closure_le (FreeAbelianGroup.lift f).ker).2 fun _ hr ↦ by
      rcases hr with ⟨X, Y, w, hwe, rfl⟩ | ⟨A, B, Q, i, p, hc, rfl⟩
      · simp [AddMonoidHom.mem_ker, hw w hwe]
      · simp [AddMonoidHom.mem_ker, hcof i p hc])

/-- Evaluation of the universal homomorphism `lift f hw hcof` on a class $[X] \in K_0(\mathcal{C})$.
-/
@[simp] lemma lift_classOf {G : Type*} [AddCommGroup G] (f : C → G)
    {hw : ∀ {X Y : C} (w : X ⟶ Y), weakEquivalences w → f X = f Y}
    {hcof : ∀ {A B Q : C} (i : A ⟶ B) (p : B ⟶ Q), IsCofiberSequence i p → f B = f A + f Q}
    (X : C) : lift f hw hcof (classOf X) = f X :=
  (QuotientAddGroup.lift_mk' _ _ (FreeAbelianGroup.of X)).trans
    (FreeAbelianGroup.lift_apply_of (f := f) X)

/-- Functorial homomorphism $K_0(F) : K_0(\mathcal{C}) \to K_0(\mathcal{D})$ induced by an exact
functor $F : \mathcal{C} \to \mathcal{D}$. -/
def map {D : Type u'} [Category.{v'} D] [WaldhausenCategory D] (F : C ⥤ D) [IsExactFunctor F] :
    GrothendieckGroup C →+ GrothendieckGroup D :=
  lift (fun X ↦ classOf (F.obj X))
    (fun w hw ↦ classOf_eq_of_weakEquivalence (IsExactFunctor.map_weakEquivalence (F := F) w hw))
    (fun _ _ hc ↦ classOf_eq_of_isCofiberSequence (IsExactFunctor.map_isCofiberSequence F hc))

/-- Evaluation of $K_0(F)$ on a class $[X] \in K_0(\mathcal{C})$ gives $[F(X)]$. -/
@[simp] lemma map_classOf {D : Type u'} [Category.{v'} D] [WaldhausenCategory D]
    (F : C ⥤ D) [IsExactFunctor F] (X : C) : map F (classOf X) = classOf (F.obj X) := by
  rw [map, lift]
  exact (QuotientAddGroup.lift_mk' _ _ (FreeAbelianGroup.of X)).trans
    (FreeAbelianGroup.lift_apply_of (f := fun Y ↦ classOf (F.obj Y)) X)

/-- The identity exact functor induces the identity homomorphism on $K_0(\mathcal{C})$. -/
@[simp] lemma map_id : map (𝟭 C) = AddMonoidHom.id (GrothendieckGroup C) := hom_ext fun _ ↦ by simp

/-- $K_0$ is functorial with respect to composition of exact functors. -/
@[simp] lemma map_comp {D : Type u'} [Category.{v'} D] [WaldhausenCategory D]
    {E : Type u''} [Category.{v''} E] [WaldhausenCategory E]
    (F : C ⥤ D) (G : D ⥤ E) [IsExactFunctor F] [IsExactFunctor G] :
    map (F ⋙ G) = (map G).comp (map F) := hom_ext fun _ ↦ by simp
end GrothendieckGroup

variable {C}
/-- Finite filtration telescoping in $K_0(\mathcal{C})$: for a finite cofibration filtration
$0 \cong B_0 \rightarrowtail B_1 \rightarrowtail \dots \rightarrowtail B_r$ with successive
cofibers $Q_j$, one has $[B_r] = \sum_{j=0}^{r-1} [Q_j]$. -/
theorem grothendieckGroup_classOf_last_eq_sum :
    ∀ {r : ℕ} (B : Fin (r + 1) → C) (Q : Fin r → C)
      (i : ∀ j : Fin r, B j.castSucc ⟶ B j.succ) (p : ∀ j : Fin r, B j.succ ⟶ Q j),
      IsZero (B 0) → (∀ j : Fin r, IsCofiberSequence (i j) (p j)) →
      GrothendieckGroup.classOf (B (Fin.last r)) = ∑ j : Fin r, GrothendieckGroup.classOf (Q j)
  | 0, _, _, _, _, hB0, _ => by
      rw [Finset.univ_eq_empty, Finset.sum_empty]; exact GrothendieckGroup.classOf_of_isZero hB0
  | r + 1, B, Q, i, p, hB0, hcof => by
      rw [Fin.sum_univ_castSucc, ← grothendieckGroup_classOf_last_eq_sum (fun k ↦ B k.castSucc)
        (fun k ↦ Q k.castSucc) (fun k ↦ i k.castSucc) (fun k ↦ p k.castSucc) hB0
        (fun k ↦ hcof k.castSucc)]
      simpa [Fin.succ_last] using
        GrothendieckGroup.classOf_eq_of_isCofiberSequence (hcof (Fin.last r))

/-- Finite filtration telescoping $[B_r] = \sum_{j=0}^{r-1} [B_{j+1}/B_j]$ expressed via
`WaldhausenCategory.cofiberObj`. -/
theorem grothendieckGroup_classOf_last_eq_sum_cofiberObj {r : ℕ} (B : Fin (r + 1) → C)
    (i : ∀ j : Fin r, B j.castSucc ⟶ B j.succ) (hi : ∀ j : Fin r, cofibrations (i j))
    (hB0 : IsZero (B 0)) :
    GrothendieckGroup.classOf (B (Fin.last r)) =
      ∑ j : Fin r, GrothendieckGroup.classOf (cofiberObj (i j) (hi j)) :=
  grothendieckGroup_classOf_last_eq_sum B (fun j ↦ cofiberObj (i j) (hi j)) i
    (fun j ↦ cofiberProj (i j) (hi j)) hB0 (fun j ↦ isCofiberSequence_cofiberProj (i j) (hi j))
end GrothendieckGroupSection
end WaldhausenCategory

end CategoryTheory
