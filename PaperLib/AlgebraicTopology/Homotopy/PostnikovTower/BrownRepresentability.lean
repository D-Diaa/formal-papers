module

public import PaperLib.AlgebraicTopology.Homotopy.PostnikovTower.EilenbergMacLane
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.GradedObject

/-!
# Brown Cohomology Representability, Yoneda Universal Classes, and Universal-Coefficient Synthesis

This module develops categorical and additive Brown cohomology representability on Mathlib
categories and synthesizes it with graded Eilenberg–Mac Lane $K(G, n)$ group families:
1. Categorical Brown representability (`universalClassEval`, `IsUniversalCohomologyClass`) for a
   contravariant cohomology functor $F : C^{\mathrm{op}} \to \mathsf{Ab}$ (`AddCommGrpCat`),
   including the representation bijection `IsUniversalCohomologyClass.equiv`, bidirectional bridge
   to `CategoryTheory.Functor.RepresentableBy`, contravariant naturality, Yoneda uniqueness, the
   canonical isomorphism `IsUniversalCohomologyClass.yonedaIso` ($K \cong K'$) between representing
   pairs, and transfer along natural isomorphisms $F \cong F'$.
2. Additive cohomology representability (`IsRepresentableCohomology`), including the canonical
   bijection `IsRepresentableCohomology.equiv` and additive isomorphism
   `IsRepresentableCohomology.addEquiv`, naturality and uniqueness of classifying homomorphisms,
   domain/codomain equivalence transfers, and binary and arbitrary indexed product closure via
   `AddMonoidHom.prodMap` and `AddMonoidHom.piMap`.
3. Universal-coefficient synthesis (`gradedAddCommGrpObj`, `gradedUCCohomologyFunctor`,
   `IsEilenbergMacLaneGraded.isUniversalCohomologyClass`, `IsEilenbergMacLaneGraded.yonedaIso_eq`)
   on `CategoryTheory.GradedObject` over `AddCommGrpCat`, showing every graded $K(G, n)$ group
   family $(K, \iota, \rho)$ carries universal class $\rho : K_n \to G$ whose Yoneda isomorphism
   recovers `IsEilenbergMacLaneGraded.gradedAddEquiv`, together with concrete `Nontrivial`
   witnesses and non-tautology theorems.

## Main declarations

- `PaperLib.AlgebraicTopology.universalClassEval`,
  `PaperLib.AlgebraicTopology.IsUniversalCohomologyClass`: pullback evaluation along morphisms
  into $K$ and universal cohomology classes for $F : C^{\mathrm{op}} \to \mathsf{Ab}$.
- `PaperLib.AlgebraicTopology.IsUniversalCohomologyClass.equiv`,
  `PaperLib.AlgebraicTopology.IsUniversalCohomologyClass.representableBy`,
  `PaperLib.AlgebraicTopology.isUniversalCohomologyClass_of_representableBy`: representation
  bijection $\mathrm{Hom}_C(X, K) \simeq F(X)$ and bridge to
  `CategoryTheory.Functor.RepresentableBy`.
- `PaperLib.AlgebraicTopology.IsUniversalCohomologyClass.yonedaHom`,
  `PaperLib.AlgebraicTopology.IsUniversalCohomologyClass.yonedaIso`,
  `PaperLib.AlgebraicTopology.IsUniversalCohomologyClass.yonedaHomEquiv`,
  `PaperLib.AlgebraicTopology.IsUniversalCohomologyClass.ofNatIso`: Yoneda comparison isomorphism
  $K \cong K'$ between representing pairs and transfer along $F \cong F'$.
- `PaperLib.AlgebraicTopology.IsRepresentableCohomology.equiv`,
  `PaperLib.AlgebraicTopology.IsRepresentableCohomology.addEquiv`,
  `PaperLib.AlgebraicTopology.IsRepresentableCohomology.transAddEquiv`,
  `PaperLib.AlgebraicTopology.IsRepresentableCohomology.precompAddEquiv`,
  `PaperLib.AlgebraicTopology.IsRepresentableCohomology.prod`,
  `PaperLib.AlgebraicTopology.IsRepresentableCohomology.pi`: additive isomorphism
  $\mathrm{Ho} \simeq H$, equivalence transfers, and binary/indexed product closure.
- `PaperLib.AlgebraicTopology.gradedAddCommGrpObj`,
  `PaperLib.AlgebraicTopology.gradedUCCohomologyFunctor`,
  `PaperLib.AlgebraicTopology.IsEilenbergMacLaneGraded.ucEval`,
  `PaperLib.AlgebraicTopology.IsEilenbergMacLaneGraded.ucClassify`,
  `PaperLib.AlgebraicTopology.IsEilenbergMacLaneGraded.isRepresentableCohomology_uc`,
  `PaperLib.AlgebraicTopology.IsEilenbergMacLaneGraded.ucAddEquiv`,
  `PaperLib.AlgebraicTopology.IsEilenbergMacLaneGraded.isUniversalCohomologyClass`,
  `PaperLib.AlgebraicTopology.IsEilenbergMacLaneGraded.yonedaIso_eq`: universal-coefficient
  cohomology on `GradedObject` over `AddCommGrpCat` and universal classes of graded $K(G, n)$
  group families.
- `PaperLib.AlgebraicTopology.isRepresentableCohomology_neg_int`,
  `PaperLib.AlgebraicTopology.isUniversalCohomologyClass_eilenbergMacLaneModel_int`,
  `PaperLib.AlgebraicTopology.not_isUniversalCohomologyClass_zero`,
  `PaperLib.AlgebraicTopology.not_isRepresentableCohomology_zero`: concrete non-identity
  `Nontrivial` witnesses and non-tautology theorems.
-/

public section

namespace PaperLib.AlgebraicTopology

section FunctorialBrownRepresentability

open CategoryTheory Opposite

variable {C : Type*} [Category C] {F F' : Cᵒᵖ ⥤ AddCommGrpCat}

/-- Pullback evaluation map sending $f : X \longrightarrow K$ to $F(f)(u) \in F(X)$ for a
contravariant cohomology functor $F : C^{\mathrm{op}} \to \mathsf{Ab}$ and $u \in F(K)$. -/
@[expose]
def universalClassEval (F : Cᵒᵖ ⥤ AddCommGrpCat) {K : C} (u : F.obj (op K)) (X : C)
    (f : X ⟶ K) : F.obj (op X) :=
  F.map f.op u

/-- Definitional unfolding of `universalClassEval`. -/
lemma universalClassEval_def (F : Cᵒᵖ ⥤ AddCommGrpCat) {K : C} (u : F.obj (op K)) (X : C) :
    universalClassEval F u X = fun f ↦ F.map f.op u := rfl

/-- Evaluating `universalClassEval` on $f : X \longrightarrow K$ pulls back $u$ along
$f^{\mathrm{op}}$. -/
@[simp, grind =]
lemma universalClassEval_apply (F : Cᵒᵖ ⥤ AddCommGrpCat) {K : C} (u : F.obj (op K)) (X : C)
    (f : X ⟶ K) : universalClassEval F u X f = F.map f.op u := rfl

/-- Evaluating `universalClassEval` on the identity morphism $\mathrm{id}_K$ returns $u$. -/
@[grind =]
lemma universalClassEval_id (F : Cᵒᵖ ⥤ AddCommGrpCat) {K : C} (u : F.obj (op K)) :
    universalClassEval F u K (𝟙 K) = u := by
  rw [universalClassEval_apply, op_id, F.map_id]
  rfl

/-- Contravariant naturality of `universalClassEval` under morphism composition $f \gg g$. -/
@[grind =]
lemma universalClassEval_comp (F : Cᵒᵖ ⥤ AddCommGrpCat) {K X Y : C} (u : F.obj (op K))
    (f : X ⟶ Y) (g : Y ⟶ K) :
    universalClassEval F u X (f ≫ g) = F.map f.op (universalClassEval F u Y g) := by
  simp only [universalClassEval_apply, op_comp, Functor.map_comp, AddCommGrpCat.hom_comp,
    AddMonoidHom.coe_comp, Function.comp_apply]

/-- A cohomology class $u \in F(K)$ is a universal cohomology class for $F : C^{\mathrm{op}} \to
\mathsf{Ab}$ (`AddCommGrpCat`) if `universalClassEval` is bijective on every object $X$ of $C$. -/
@[expose]
def IsUniversalCohomologyClass (F : Cᵒᵖ ⥤ AddCommGrpCat) (K : C) (u : F.obj (op K)) : Prop :=
  ∀ X : C, Function.Bijective (universalClassEval F u X)

/-- Definitional characterization of `IsUniversalCohomologyClass`. -/
@[grind =]
lemma isUniversalCohomologyClass_iff (F : Cᵒᵖ ⥤ AddCommGrpCat) (K : C) (u : F.obj (op K)) :
    IsUniversalCohomologyClass F K u ↔ ∀ X : C, Function.Bijective (universalClassEval F u X) :=
  Iff.rfl

/-- Pullback evaluation along a universal cohomology class $u \in F(K)$ is bijective on $X$. -/
lemma IsUniversalCohomologyClass.bijective {K : C} {u : F.obj (op K)}
    (h : IsUniversalCohomologyClass F K u) (X : C) :
    Function.Bijective (universalClassEval F u X) := h X

/-- Pullback evaluation along a universal cohomology class $u \in F(K)$ is injective on $X$. -/
lemma IsUniversalCohomologyClass.injective {K : C} {u : F.obj (op K)}
    (h : IsUniversalCohomologyClass F K u) (X : C) :
    Function.Injective (universalClassEval F u X) := (h X).injective

/-- Pullback evaluation along a universal cohomology class $u \in F(K)$ is surjective on $X$. -/
lemma IsUniversalCohomologyClass.surjective {K : C} {u : F.obj (op K)}
    (h : IsUniversalCohomologyClass F K u) (X : C) :
    Function.Surjective (universalClassEval F u X) := (h X).surjective

/-- Canonical representation bijection $\mathrm{Hom}_C(X, K) \simeq F(X)$ induced by a universal
cohomology class $u \in F(K)$ via pullback evaluation. -/
@[expose]
noncomputable def IsUniversalCohomologyClass.equiv {K : C} {u : F.obj (op K)}
    (h : IsUniversalCohomologyClass F K u) (X : C) : (X ⟶ K) ≃ F.obj (op X) :=
  Equiv.ofBijective (universalClassEval F u X) (h X)

/-- Definitional unfolding of `IsUniversalCohomologyClass.equiv` via `Equiv.ofBijective`. -/
lemma IsUniversalCohomologyClass.equiv_def {K : C} {u : F.obj (op K)}
    (h : IsUniversalCohomologyClass F K u) (X : C) :
    h.equiv X = Equiv.ofBijective (universalClassEval F u X) (h X) := rfl

/-- Forward evaluation of `IsUniversalCohomologyClass.equiv` pulls back $u$ along
$f^{\mathrm{op}}$. -/
@[simp, grind =]
lemma IsUniversalCohomologyClass.equiv_apply {K : C} {u : F.obj (op K)}
    (h : IsUniversalCohomologyClass F K u) (X : C) (f : X ⟶ K) :
    h.equiv X f = F.map f.op u := rfl

/-- Pulling back $u$ along the classifying morphism `(h.equiv X).symm c` recovers $c$. -/
@[simp, grind =]
lemma IsUniversalCohomologyClass.pullback_equiv_symm {K : C} {u : F.obj (op K)}
    (h : IsUniversalCohomologyClass F K u) (X : C) (c : F.obj (op X)) :
    F.map ((h.equiv X).symm c).op u = c := (h.equiv X).apply_symm_apply c

/-- Classifying the pullback `F.map f.op u` via `(h.equiv X).symm` recovers $f$. -/
@[simp, grind =]
lemma IsUniversalCohomologyClass.equiv_symm_pullback {K : C} {u : F.obj (op K)}
    (h : IsUniversalCohomologyClass F K u) (X : C) (f : X ⟶ K) :
    (h.equiv X).symm (F.map f.op u) = f := (h.equiv X).symm_apply_apply f

/-- Yoneda classification characterization: the inverse of `IsUniversalCohomologyClass.equiv` on
$c \in F(X)$ equals $f : X \longrightarrow K$ if and only if $F(f)(u) = c$. -/
theorem IsUniversalCohomologyClass.equiv_symm_eq_iff {K : C} {u : F.obj (op K)}
    (h : IsUniversalCohomologyClass F K u) {X : C} (c : F.obj (op X)) (f : X ⟶ K) :
    (h.equiv X).symm c = f ↔ F.map f.op u = c :=
  ⟨fun hcf ↦ by rw [← hcf, h.pullback_equiv_symm], fun hf ↦ by rw [← hf, h.equiv_symm_pullback]⟩

/-- Symmetric Yoneda classification characterization: $f : X \longrightarrow K$ equals the inverse
of `IsUniversalCohomologyClass.equiv` on $c \in F(X)$ if and only if $F(f)(u) = c$. -/
theorem IsUniversalCohomologyClass.eq_equiv_symm_iff {K : C} {u : F.obj (op K)}
    (h : IsUniversalCohomologyClass F K u) {X : C} (f : X ⟶ K) (c : F.obj (op X)) :
    f = (h.equiv X).symm c ↔ F.map f.op u = c := by
  rw [eq_comm, h.equiv_symm_eq_iff]

/-- Yoneda extensionality: $f, g : X \longrightarrow K$ are equal whenever they pull back a
universal cohomology class $u \in F(K)$ to the same class in $F(X)$. -/
theorem IsUniversalCohomologyClass.hom_ext {K : C} {u : F.obj (op K)}
    (h : IsUniversalCohomologyClass F K u) {X : C} {f g : X ⟶ K}
    (hfg : F.map f.op u = F.map g.op u) : f = g :=
  h.injective X hfg

/-- Two morphisms $f, g : X \longrightarrow K$ are equal if and only if they pull back a universal
cohomology class $u \in F(K)$ to the same class in $F(X)$. -/
theorem IsUniversalCohomologyClass.hom_eq_iff {K : C} {u : F.obj (op K)}
    (h : IsUniversalCohomologyClass F K u) {X : C} {f g : X ⟶ K} :
    f = g ↔ F.map f.op u = F.map g.op u :=
  (h.injective X).eq_iff.symm

/-- Evaluating `IsUniversalCohomologyClass.equiv` at $\mathrm{id}_K$ recovers $u$. -/
@[grind =]
theorem IsUniversalCohomologyClass.equiv_id {K : C} {u : F.obj (op K)}
    (h : IsUniversalCohomologyClass F K u) : h.equiv K (𝟙 K) = u :=
  universalClassEval_id F u

/-- Classifying a universal class $u \in F(K)$ via `(h.equiv K).symm` recovers $\mathrm{id}_K$. -/
@[simp, grind =]
theorem IsUniversalCohomologyClass.equiv_symm_self {K : C} {u : F.obj (op K)}
    (h : IsUniversalCohomologyClass F K u) : (h.equiv K).symm u = 𝟙 K :=
  (h.equiv_symm_eq_iff u (𝟙 K)).mpr (universalClassEval_id F u)

/-- Contravariant naturality of `IsUniversalCohomologyClass.equiv` under precomposition in $C$. -/
theorem IsUniversalCohomologyClass.equiv_comp {K X Y : C} {u : F.obj (op K)}
    (h : IsUniversalCohomologyClass F K u) (f : X ⟶ Y) (g : Y ⟶ K) :
    h.equiv X (f ≫ g) = F.map f.op (h.equiv Y g) :=
  universalClassEval_comp F u f g

/-- Contravariant naturality of `(h.equiv _).symm`: precomposing the classifying morphism of
$c \in F(Y)$ with $f : X \longrightarrow Y$ classifies $F(f)(c)$. -/
theorem IsUniversalCohomologyClass.comp_equiv_symm {K X Y : C} {u : F.obj (op K)}
    (h : IsUniversalCohomologyClass F K u) (f : X ⟶ Y) (c : F.obj (op Y)) :
    f ≫ (h.equiv Y).symm c = (h.equiv X).symm (F.map f.op c) := by
  rw [h.eq_equiv_symm_iff]
  simp only [op_comp, Functor.map_comp, AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp,
    Function.comp_apply, h.pullback_equiv_symm]

/-- A universal cohomology class $u \in F(K)$ exhibits $F \⋙ \mathrm{forget}$ as representable by
$K$ via `CategoryTheory.Functor.RepresentableBy`. -/
@[expose]
noncomputable def IsUniversalCohomologyClass.representableBy {K : C} {u : F.obj (op K)}
    (h : IsUniversalCohomologyClass F K u) :
    (F ⋙ forget AddCommGrpCat).RepresentableBy K where
  homEquiv {X} := h.equiv X
  homEquiv_comp {X Y} f g := by
    simp only [Functor.comp_obj, equiv_apply, op_comp, Functor.map_comp, AddCommGrpCat.hom_comp,
      AddMonoidHom.coe_comp, Function.comp_apply, Functor.comp_map, TypeCat.hom_ofHom,
      TypeCat.Fun.coe_mk]

/-- The `homEquiv` component of `IsUniversalCohomologyClass.representableBy` agrees with
`IsUniversalCohomologyClass.equiv`. -/
@[simp, grind =]
lemma IsUniversalCohomologyClass.representableBy_homEquiv {K : C} {u : F.obj (op K)}
    (h : IsUniversalCohomologyClass F K u) (X : C) :
    (h.representableBy.homEquiv (X := X)) = h.equiv X := rfl

/-- Conversely, any `CategoryTheory.Functor.RepresentableBy` witness $r$ for
$F \⋙ \mathrm{forget}$ at $K$ equips $K$ with universal class `r.homEquiv (𝟙 K)` in $F(K)$. -/
theorem isUniversalCohomologyClass_of_representableBy {K : C}
    (r : (F ⋙ forget AddCommGrpCat).RepresentableBy K) :
    IsUniversalCohomologyClass F K (r.homEquiv (𝟙 K)) := by
  intro X
  have heq : universalClassEval F (r.homEquiv (𝟙 K)) X = r.homEquiv := by
    ext f
    have hcomp := r.homEquiv_comp f (𝟙 K)
    simp only [Functor.comp_obj, Category.comp_id, Functor.comp_map, TypeCat.hom_ofHom,
      TypeCat.Fun.coe_mk, universalClassEval_apply] at hcomp ⊢
    exact hcomp.symm
  rw [heq]
  exact r.homEquiv.bijective

/-- Given $u \in F(K)$ and a representing pair $(K', u')$, the canonical Yoneda comparison morphism
$K \longrightarrow K'$ in $C$ classifying $u$ via $u'$. -/
@[expose]
noncomputable def IsUniversalCohomologyClass.yonedaHom {K K' : C}
    (u : F.obj (op K)) {u' : F.obj (op K')} (h' : IsUniversalCohomologyClass F K' u') :
    K ⟶ K' :=
  (h'.equiv K).symm u

/-- Definitional unfolding of `IsUniversalCohomologyClass.yonedaHom`. -/
lemma IsUniversalCohomologyClass.yonedaHom_def {K K' : C}
    (u : F.obj (op K)) {u' : F.obj (op K')} (h' : IsUniversalCohomologyClass F K' u') :
    h'.yonedaHom u = (h'.equiv K).symm u := rfl

/-- Pulling back $u'$ along `IsUniversalCohomologyClass.yonedaHom` recovers $u$. -/
@[simp, grind =]
theorem IsUniversalCohomologyClass.pullback_yonedaHom {K K' : C}
    (u : F.obj (op K)) {u' : F.obj (op K')} (h' : IsUniversalCohomologyClass F K' u') :
    F.map (h'.yonedaHom u).op u' = u :=
  h'.pullback_equiv_symm K u

/-- A morphism $f : K \longrightarrow K'$ equals `IsUniversalCohomologyClass.yonedaHom` if and only
if it pulls back $u'$ to $u$. -/
theorem IsUniversalCohomologyClass.eq_yonedaHom_iff {K K' : C}
    (u : F.obj (op K)) {u' : F.obj (op K')} (h' : IsUniversalCohomologyClass F K' u')
    (f : K ⟶ K') : f = h'.yonedaHom u ↔ F.map f.op u' = u :=
  h'.eq_equiv_symm_iff f u

/-- The Yoneda comparison morphism from $(K, u)$ to itself is $\mathrm{id}_K$. -/
@[simp, grind =]
theorem IsUniversalCohomologyClass.yonedaHom_refl {K : C} {u : F.obj (op K)}
    (h : IsUniversalCohomologyClass F K u) : h.yonedaHom u = 𝟙 K :=
  h.equiv_symm_self

/-- The canonical Yoneda comparison morphisms between $(K, u)$ and $(K', u')$ are mutually inverse
in $C$. -/
@[simp, grind =]
theorem IsUniversalCohomologyClass.yonedaHom_comp {K K' : C} {u : F.obj (op K)} {u' : F.obj (op K')}
    (h : IsUniversalCohomologyClass F K u) (h' : IsUniversalCohomologyClass F K' u') :
    h'.yonedaHom u ≫ h.yonedaHom u' = 𝟙 K := by
  apply h.hom_ext
  simp only [← universalClassEval_apply, universalClassEval_comp, universalClassEval_id]
  simp only [universalClassEval_apply, h.pullback_yonedaHom, h'.pullback_yonedaHom]

/-- Yoneda comparison morphisms compose transitively across three representing pairs. -/
@[grind =]
theorem IsUniversalCohomologyClass.yonedaHom_trans {K K' K'' : C} (u : F.obj (op K))
    {u' : F.obj (op K')} {u'' : F.obj (op K'')}
    (h' : IsUniversalCohomologyClass F K' u') (h'' : IsUniversalCohomologyClass F K'' u'') :
    h'.yonedaHom u ≫ h''.yonedaHom u' = h''.yonedaHom u := by
  rw [h''.eq_yonedaHom_iff]
  simp only [op_comp, Functor.map_comp, AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp,
    Function.comp_apply, h''.pullback_yonedaHom, h'.pullback_yonedaHom]

/-- Canonical categorical Yoneda isomorphism $K \cong K'$ (`CategoryTheory.Iso`) in $C$ between two
representing pairs $(K, u)$ and $(K', u')$ of $F$. -/
@[expose]
noncomputable def IsUniversalCohomologyClass.yonedaIso {K K' : C}
    {u : F.obj (op K)} {u' : F.obj (op K')}
    (h : IsUniversalCohomologyClass F K u) (h' : IsUniversalCohomologyClass F K' u') : K ≅ K' where
  hom := h'.yonedaHom u
  inv := h.yonedaHom u'
  hom_inv_id := h.yonedaHom_comp h'
  inv_hom_id := h'.yonedaHom_comp h

/-- The forward morphism of `IsUniversalCohomologyClass.yonedaIso` is `yonedaHom`. -/
@[simp, grind =]
lemma IsUniversalCohomologyClass.yonedaIso_hom {K K' : C} {u : F.obj (op K)} {u' : F.obj (op K')}
    (h : IsUniversalCohomologyClass F K u) (h' : IsUniversalCohomologyClass F K' u') :
    (h.yonedaIso h').hom = h'.yonedaHom u := rfl

/-- The inverse morphism of `IsUniversalCohomologyClass.yonedaIso` is `yonedaHom` in the opposite
direction. -/
@[simp, grind =]
lemma IsUniversalCohomologyClass.yonedaIso_inv {K K' : C} {u : F.obj (op K)} {u' : F.obj (op K')}
    (h : IsUniversalCohomologyClass F K u) (h' : IsUniversalCohomologyClass F K' u') :
    (h.yonedaIso h').inv = h.yonedaHom u' := rfl

/-- Postcomposition with `IsUniversalCohomologyClass.yonedaIso` defines an equivalence
$\mathrm{Hom}_C(X, K) \simeq \mathrm{Hom}_C(X, K')$ for every object $X$ of $C$. -/
@[expose]
noncomputable def IsUniversalCohomologyClass.yonedaHomEquiv {K K' : C}
    {u : F.obj (op K)} {u' : F.obj (op K')}
    (h : IsUniversalCohomologyClass F K u) (h' : IsUniversalCohomologyClass F K' u')
    (X : C) : (X ⟶ K) ≃ (X ⟶ K') :=
  Iso.homToEquiv (h.yonedaIso h')

/-- Forward evaluation of `IsUniversalCohomologyClass.yonedaHomEquiv` postcomposes with
`yonedaHom`. -/
@[simp, grind =]
lemma IsUniversalCohomologyClass.yonedaHomEquiv_apply {K K' : C}
    {u : F.obj (op K)} {u' : F.obj (op K')}
    (h : IsUniversalCohomologyClass F K u) (h' : IsUniversalCohomologyClass F K' u')
    (X : C) (f : X ⟶ K) : h.yonedaHomEquiv h' X f = f ≫ h'.yonedaHom u := rfl

/-- Inverse evaluation of `IsUniversalCohomologyClass.yonedaHomEquiv` postcomposes with the
inverse `yonedaHom`. -/
@[simp, grind =]
lemma IsUniversalCohomologyClass.yonedaHomEquiv_symm_apply {K K' : C}
    {u : F.obj (op K)} {u' : F.obj (op K')}
    (h : IsUniversalCohomologyClass F K u) (h' : IsUniversalCohomologyClass F K' u')
    (X : C) (g : X ⟶ K') : (h.yonedaHomEquiv h' X).symm g = g ≫ h.yonedaHom u' := rfl

/-- `IsUniversalCohomologyClass.yonedaHomEquiv` intertwines `IsUniversalCohomologyClass.equiv` at
every object $X$ of $C$. -/
@[grind =]
theorem IsUniversalCohomologyClass.equiv_yonedaHomEquiv {K K' : C}
    {u : F.obj (op K)} {u' : F.obj (op K')}
    (h : IsUniversalCohomologyClass F K u) (h' : IsUniversalCohomologyClass F K' u')
    (X : C) (f : X ⟶ K) : h'.equiv X (h.yonedaHomEquiv h' X f) = h.equiv X f := by
  simp only [yonedaHomEquiv_apply, equiv_apply, op_comp, Functor.map_comp, AddCommGrpCat.hom_comp,
    AddMonoidHom.coe_comp, Function.comp_apply, pullback_yonedaHom]

/-- Transferring a universal cohomology class $u \in F(K)$ along a natural isomorphism
$e : F \cong F'$ produces a universal cohomology class $e_K(u) \in F'(K)$. -/
theorem IsUniversalCohomologyClass.ofNatIso {K : C} {u : F.obj (op K)}
    (h : IsUniversalCohomologyClass F K u) (e : F ≅ F') :
    IsUniversalCohomologyClass F' K (e.hom.app (op K) u) := by
  intro X
  let eqv : F.obj (op X) ≃ F'.obj (op X) :=
    ((forget AddCommGrpCat).mapIso (e.app (op X))).toEquiv
  have heq : universalClassEval F' (e.hom.app (op K) u) X = ⇑eqv ∘ universalClassEval F u X := by
    ext f
    simp only [universalClassEval_apply, Function.comp_apply, Iso.toEquiv_apply,
      Functor.mapIso_hom, Iso.app_hom, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk,
      NatTrans.naturality_apply, eqv]
  rw [heq]
  exact eqv.bijective.comp (h X)

end FunctorialBrownRepresentability

section AdditiveBrownRepresentability

open CategoryTheory Opposite

variable {Ho H : Type*} [AddZeroClass Ho] [AddZeroClass H] {ev : Ho →+ H} {classify : H →+ Ho}

/-- Canonical bijection $\mathrm{Ho} \simeq H$ (`Equiv`) induced by `IsRepresentableCohomology`. -/
@[expose]
def IsRepresentableCohomology.equiv (h : IsRepresentableCohomology ev classify) : Ho ≃ H where
  toFun := ev
  invFun := classify
  left_inv := h.classify_ev
  right_inv := h.ev_classify

/-- Forward evaluation of `IsRepresentableCohomology.equiv` is `ev`. -/
@[simp, grind =]
lemma IsRepresentableCohomology.equiv_apply (h : IsRepresentableCohomology ev classify)
    (f : Ho) : h.equiv f = ev f := rfl

/-- Inverse evaluation of `IsRepresentableCohomology.equiv` is `classify`. -/
@[simp, grind =]
lemma IsRepresentableCohomology.equiv_symm_apply (h : IsRepresentableCohomology ev classify)
    (c : H) : h.equiv.symm c = classify c := rfl

/-- Symmetry of `IsRepresentableCohomology` corresponds to `Equiv.symm` on `equiv`. -/
@[grind =]
lemma IsRepresentableCohomology.symm_equiv (h : IsRepresentableCohomology ev classify) :
    h.symm.equiv = h.equiv.symm := rfl

/-- Under `IsRepresentableCohomology`, the evaluation homomorphism $\mathrm{ev}$ is injective. -/
theorem IsRepresentableCohomology.injective_ev (h : IsRepresentableCohomology ev classify) :
    Function.Injective ev := h.equiv.injective

/-- Under `IsRepresentableCohomology`, the evaluation homomorphism $\mathrm{ev}$ is surjective. -/
theorem IsRepresentableCohomology.surjective_ev (h : IsRepresentableCohomology ev classify) :
    Function.Surjective ev := h.equiv.surjective

/-- Under `IsRepresentableCohomology`, $\mathrm{classify}$ is injective. -/
theorem IsRepresentableCohomology.injective_classify (h : IsRepresentableCohomology ev classify) :
    Function.Injective classify := h.equiv.symm.injective

/-- Under `IsRepresentableCohomology`, $\mathrm{classify}$ is surjective. -/
theorem IsRepresentableCohomology.surjective_classify (h : IsRepresentableCohomology ev classify) :
    Function.Surjective classify := h.equiv.symm.surjective

/-- Canonical additive isomorphism $\mathrm{Ho} \simeq H$ (`AddEquiv`) induced by
`IsRepresentableCohomology`. -/
@[expose]
def IsRepresentableCohomology.addEquiv (h : IsRepresentableCohomology ev classify) : Ho ≃+ H :=
  { h.equiv with map_add' := ev.map_add }

/-- Forward evaluation of `IsRepresentableCohomology.addEquiv` is `ev`. -/
@[simp, grind =]
lemma IsRepresentableCohomology.addEquiv_apply (h : IsRepresentableCohomology ev classify)
    (f : Ho) : h.addEquiv f = ev f := rfl

/-- Inverse evaluation of `IsRepresentableCohomology.addEquiv` is `classify`. -/
@[simp, grind =]
lemma IsRepresentableCohomology.addEquiv_symm_apply (h : IsRepresentableCohomology ev classify)
    (c : H) : h.addEquiv.symm c = classify c := rfl

/-- The underlying `Equiv` of `IsRepresentableCohomology.addEquiv` is `equiv`. -/
@[grind =]
lemma IsRepresentableCohomology.addEquiv_toEquiv (h : IsRepresentableCohomology ev classify) :
    h.addEquiv.toEquiv = h.equiv := rfl

/-- Symmetry of `IsRepresentableCohomology` corresponds to `AddEquiv.symm` on `addEquiv`. -/
@[grind =]
lemma IsRepresentableCohomology.symm_addEquiv (h : IsRepresentableCohomology ev classify) :
    h.symm.addEquiv = h.addEquiv.symm := rfl

/-- Naturality of classifying maps under `IsRepresentableCohomology`: if evaluation commutes with
$\mathrm{precomp} : \mathrm{Ho}_X \to \mathrm{Ho}_Y$ and $\mathrm{mapH} : H_X \to H_Y$, then so do
the classifying maps. -/
theorem IsRepresentableCohomology.classify_naturality {HoX HoY HX HY : Type*}
    [AddZeroClass HoX] [AddZeroClass HoY] [AddZeroClass HX] [AddZeroClass HY]
    {evX : HoX →+ HX} {classifyX : HX →+ HoX} {evY : HoY →+ HY} {classifyY : HY →+ HoY}
    (hX : IsRepresentableCohomology evX classifyX) (hY : IsRepresentableCohomology evY classifyY)
    (precomp : HoX → HoY) (mapH : HX → HY)
    (h_nat : ∀ f : HoX, evY (precomp f) = mapH (evX f)) (c : HX) :
    precomp (classifyX c) = classifyY (mapH c) := by
  calc
    precomp (classifyX c) = classifyY (evY (precomp (classifyX c))) :=
      (hY.classify_ev (precomp (classifyX c))).symm
    _ = classifyY (mapH (evX (classifyX c))) := by rw [h_nat]
    _ = classifyY (mapH c) := by rw [hX.ev_classify]

/-- Naturality of classifying maps for cohomology represented by `universalClassEval` of
$F : C^{\mathrm{op}} \to \mathsf{Ab}$ (`AddCommGrpCat`). -/
theorem IsRepresentableCohomology.classify_universalClassEval_naturality
    {C : Type*} [Category C] {F : Cᵒᵖ ⥤ AddCommGrpCat}
    {K X Y : C} [AddZeroClass (X ⟶ K)] [AddZeroClass (Y ⟶ K)]
    {evX : (X ⟶ K) →+ F.obj (op X)} {classifyX : F.obj (op X) →+ (X ⟶ K)}
    {evY : (Y ⟶ K) →+ F.obj (op Y)} {classifyY : F.obj (op Y) →+ (Y ⟶ K)} {u : F.obj (op K)}
    (hX : IsRepresentableCohomology evX classifyX) (hY : IsRepresentableCohomology evY classifyY)
    (hevX : ∀ g : X ⟶ K, evX g = universalClassEval F u X g)
    (hevY : ∀ g : Y ⟶ K, evY g = universalClassEval F u Y g)
    (f : X ⟶ Y) (c : F.obj (op Y)) :
    f ≫ classifyY c = classifyX (F.map f.op c) := by
  refine hY.classify_naturality hX (fun g ↦ f ≫ g) (F.map f.op) (fun g ↦ ?_) c
  rw [hevX, hevY, universalClassEval_comp]

variable (ev) in
/-- Given $\mathrm{ev} : \mathrm{Ho} \to H$ and $\mathrm{idMap} \in \mathrm{Ho}$, the Yoneda
fundamental class in $H$ is $\mathrm{ev}(\mathrm{idMap})$. -/
@[expose]
def IsRepresentableCohomology.fundamentalId (idMap : Ho) : H := ev idMap

variable (ev) in
/-- Definitional evaluation of `IsRepresentableCohomology.fundamentalId` as
$\mathrm{ev}(\mathrm{idMap})$. -/
@[simp, grind =]
lemma IsRepresentableCohomology.fundamentalId_eq_ev (idMap : Ho) :
    IsRepresentableCohomology.fundamentalId ev idMap = ev idMap := rfl

/-- Classifying `IsRepresentableCohomology.fundamentalId` recovers $\mathrm{idMap}$. -/
@[grind =]
theorem IsRepresentableCohomology.classify_fundamentalId
    (h : IsRepresentableCohomology ev classify) (idMap : Ho) :
    classify (IsRepresentableCohomology.fundamentalId ev idMap) = idMap :=
  h.classify_ev idMap

/-- When $\mathrm{ev}_K(\mathrm{id}_K)$ agrees with `universalClassEval` of $u \in F(K)$ at
$\mathrm{id}_K$, `IsRepresentableCohomology.fundamentalId` at $\mathrm{id}_K$ equals $u$. -/
theorem IsRepresentableCohomology.fundamentalId_universalClassEval
    {C : Type*} [Category C] {F : Cᵒᵖ ⥤ AddCommGrpCat}
    {K : C} [AddZeroClass (K ⟶ K)] (evK : (K ⟶ K) →+ F.obj (op K)) (u : F.obj (op K))
    (hevK : evK (𝟙 K) = universalClassEval F u K (𝟙 K)) :
    IsRepresentableCohomology.fundamentalId evK (𝟙 K) = u := by
  rw [IsRepresentableCohomology.fundamentalId_eq_ev, hevK, universalClassEval_id]

/-- When $\mathrm{classify}_K$ represents cohomology via `universalClassEval` at $\mathrm{id}_K$,
$\mathrm{classify}_K(u) = \mathrm{id}_K$. -/
theorem IsRepresentableCohomology.classify_universalClassEval_of_id
    {C : Type*} [Category C] {F : Cᵒᵖ ⥤ AddCommGrpCat}
    {K : C} [AddZeroClass (K ⟶ K)] {evK : (K ⟶ K) →+ F.obj (op K)}
    {classifyK : F.obj (op K) →+ (K ⟶ K)} {u : F.obj (op K)}
    (h : IsRepresentableCohomology evK classifyK)
    (hevK : evK (𝟙 K) = universalClassEval F u K (𝟙 K)) :
    classifyK u = 𝟙 K := by
  rw [← IsRepresentableCohomology.fundamentalId_universalClassEval evK u hevK]
  exact h.classify_fundamentalId (𝟙 K)

/-- Under `IsRepresentableCohomology`, $\mathrm{classify}(c) = f \iff \mathrm{ev}(f) = c$. -/
theorem IsRepresentableCohomology.classify_eq_iff (h : IsRepresentableCohomology ev classify)
    (c : H) (f : Ho) : classify c = f ↔ ev f = c :=
  ⟨fun hcf ↦ by rw [← hcf, h.ev_classify], fun hf ↦ by rw [← hf, h.classify_ev]⟩

/-- Under `IsRepresentableCohomology`, $\mathrm{ev}(f) = c \iff f = \mathrm{classify}(c)$. -/
theorem IsRepresentableCohomology.ev_eq_iff (h : IsRepresentableCohomology ev classify)
    (f : Ho) (c : H) : ev f = c ↔ f = classify c := by
  rw [← h.classify_eq_iff, eq_comm]

/-- Uniqueness of the classifying homomorphism among right inverses to $\mathrm{ev}$. -/
theorem IsRepresentableCohomology.classify_unique (h : IsRepresentableCohomology ev classify)
    {classify' : H →+ Ho} (h' : ∀ c : H, ev (classify' c) = c) : classify' = classify :=
  AddMonoidHom.ext fun c ↦ ((h.classify_eq_iff c (classify' c)).mpr (h' c)).symm

/-- Uniqueness of the evaluation homomorphism among left inverses to $\mathrm{classify}$. -/
theorem IsRepresentableCohomology.ev_unique (h : IsRepresentableCohomology ev classify)
    {ev' : Ho →+ H} (h' : ∀ f : Ho, classify (ev' f) = f) : ev' = ev :=
  AddMonoidHom.ext fun f ↦ ((h.classify_eq_iff (ev' f) f).mp (h' f)).symm

/-- Any additive equivalence $e : \mathrm{Ho} \simeq H$ (`AddEquiv`) induces
`IsRepresentableCohomology` via its forward and inverse homomorphisms. -/
theorem isRepresentableCohomology_of_addEquiv (e : Ho ≃+ H) :
    IsRepresentableCohomology e.toAddMonoidHom e.symm.toAddMonoidHom :=
  ⟨e.left_inv, e.right_inv⟩

/-- The `addEquiv` associated with `isRepresentableCohomology_of_addEquiv` recovers $e$. -/
@[grind =]
lemma isRepresentableCohomology_of_addEquiv_addEquiv (e : Ho ≃+ H) :
    (isRepresentableCohomology_of_addEquiv e).addEquiv = e := rfl

variable (H) in
/-- Identity additive homomorphisms on $H$ satisfy `IsRepresentableCohomology`. -/
theorem isRepresentableCohomology_id :
    IsRepresentableCohomology (AddMonoidHom.id H) (AddMonoidHom.id H) :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

variable (H) in
/-- The `addEquiv` associated with `isRepresentableCohomology_id` is `AddEquiv.refl`. -/
@[grind =]
lemma isRepresentableCohomology_id_addEquiv :
    (isRepresentableCohomology_id H).addEquiv = AddEquiv.refl H := rfl

/-- Transferring `IsRepresentableCohomology` along an additive equivalence $e : H \simeq H'$ of
cohomology targets. -/
theorem IsRepresentableCohomology.transAddEquiv {H' : Type*} [AddZeroClass H']
    (h : IsRepresentableCohomology ev classify) (e : H ≃+ H') :
    IsRepresentableCohomology (e.toAddMonoidHom.comp ev) (classify.comp e.symm.toAddMonoidHom) :=
  ⟨fun f ↦ by simp only [AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_ofClass, e.symm_apply_apply, h.classify_ev],
   fun c' ↦ by simp only [AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_ofClass, h.ev_classify, e.apply_symm_apply]⟩

/-- The `addEquiv` of `IsRepresentableCohomology.transAddEquiv` composes `h.addEquiv` with $e$. -/
@[grind =]
lemma IsRepresentableCohomology.transAddEquiv_addEquiv {H' : Type*} [AddZeroClass H']
    (h : IsRepresentableCohomology ev classify) (e : H ≃+ H') :
    (h.transAddEquiv e).addEquiv = h.addEquiv.trans e := rfl

/-- Transferring `IsRepresentableCohomology` along an additive equivalence
$e : \mathrm{Ho}' \simeq \mathrm{Ho}$ of homotopy domains. -/
theorem IsRepresentableCohomology.precompAddEquiv {Ho' : Type*} [AddZeroClass Ho']
    (h : IsRepresentableCohomology ev classify) (e : Ho' ≃+ Ho) :
    IsRepresentableCohomology (ev.comp e.toAddMonoidHom) (e.symm.toAddMonoidHom.comp classify) :=
  ⟨fun f' ↦ by simp only [AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_ofClass, h.classify_ev, e.symm_apply_apply],
   fun c ↦ by simp only [AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_ofClass, e.apply_symm_apply, h.ev_classify]⟩

/-- The `addEquiv` of `IsRepresentableCohomology.precompAddEquiv` composes $e$ with
`h.addEquiv`. -/
@[grind =]
lemma IsRepresentableCohomology.precompAddEquiv_addEquiv {Ho' : Type*} [AddZeroClass Ho']
    (h : IsRepresentableCohomology ev classify) (e : Ho' ≃+ Ho) :
    (h.precompAddEquiv e).addEquiv = e.trans h.addEquiv := rfl

/-- Binary products preserve `IsRepresentableCohomology` via `AddMonoidHom.prodMap`. -/
theorem IsRepresentableCohomology.prod {Ho₁ H₁ Ho₂ H₂ : Type*}
    [AddZeroClass Ho₁] [AddZeroClass H₁] [AddZeroClass Ho₂] [AddZeroClass H₂]
    {ev₁ : Ho₁ →+ H₁} {classify₁ : H₁ →+ Ho₁} {ev₂ : Ho₂ →+ H₂} {classify₂ : H₂ →+ Ho₂}
    (h₁ : IsRepresentableCohomology ev₁ classify₁) (h₂ : IsRepresentableCohomology ev₂ classify₂) :
    IsRepresentableCohomology
      (AddMonoidHom.prodMap ev₁ ev₂) (AddMonoidHom.prodMap classify₁ classify₂) :=
  ⟨fun ⟨f₁, f₂⟩ ↦ Prod.ext (h₁.classify_ev f₁) (h₂.classify_ev f₂),
   fun ⟨c₁, c₂⟩ ↦ Prod.ext (h₁.ev_classify c₁) (h₂.ev_classify c₂)⟩

/-- The `addEquiv` of `IsRepresentableCohomology.prod` is `AddEquiv.prodCongr`. -/
@[grind =]
lemma IsRepresentableCohomology.prod_addEquiv {Ho₁ H₁ Ho₂ H₂ : Type*}
    [AddZeroClass Ho₁] [AddZeroClass H₁] [AddZeroClass Ho₂] [AddZeroClass H₂]
    {ev₁ : Ho₁ →+ H₁} {classify₁ : H₁ →+ Ho₁} {ev₂ : Ho₂ →+ H₂} {classify₂ : H₂ →+ Ho₂}
    (h₁ : IsRepresentableCohomology ev₁ classify₁) (h₂ : IsRepresentableCohomology ev₂ classify₂) :
    (h₁.prod h₂).addEquiv = h₁.addEquiv.prodCongr h₂.addEquiv := rfl

/-- Arbitrary indexed products preserve `IsRepresentableCohomology` via `AddMonoidHom.piMap`. -/
theorem IsRepresentableCohomology.pi {I : Type*} {Ho H : I → Type*}
    [∀ i, AddZeroClass (Ho i)] [∀ i, AddZeroClass (H i)]
    {ev : ∀ i, Ho i →+ H i} {classify : ∀ i, H i →+ Ho i}
    (h : ∀ i, IsRepresentableCohomology (ev i) (classify i)) :
    IsRepresentableCohomology (AddMonoidHom.piMap ev) (AddMonoidHom.piMap classify) :=
  ⟨fun f ↦ funext fun i ↦ (h i).classify_ev (f i),
   fun c ↦ funext fun i ↦ (h i).ev_classify (c i)⟩

/-- The `addEquiv` of `IsRepresentableCohomology.pi` is `AddEquiv.piCongrRight`. -/
@[grind =]
lemma IsRepresentableCohomology.pi_addEquiv {I : Type*} {Ho H : I → Type*}
    [∀ i, AddZeroClass (Ho i)] [∀ i, AddZeroClass (H i)]
    {ev : ∀ i, Ho i →+ H i} {classify : ∀ i, H i →+ Ho i}
    (h : ∀ i, IsRepresentableCohomology (ev i) (classify i)) :
    (IsRepresentableCohomology.pi h).addEquiv =
      AddEquiv.piCongrRight (fun i ↦ (h i).addEquiv) := rfl

end AdditiveBrownRepresentability

section GradedUniversalCohomology

open CategoryTheory Opposite

/- Explicit universe parameters `u` and `v` parameterize the degreewise `AddCommGrpCat.{u}` objects
in `GradedObject ℕ AddCommGrpCat.{u}` and the coefficient group `G : Type v`, whose universal-
coefficient homomorphisms land in `AddCommGrpCat.{max u v}`. -/
universe u v

/-- Packages an $\mathbb{N}$-graded family of additive commutative groups
$(\pi_k)_{k \in \mathbb{N}}$ as an object of `CategoryTheory.GradedObject` over `AddCommGrpCat`. -/
@[expose]
def gradedAddCommGrpObj (π : ℕ → Type u) [∀ k : ℕ, AddCommGroup (π k)] :
    GradedObject ℕ AddCommGrpCat.{u} :=
  fun k ↦ AddCommGrpCat.of (π k)

/-- Evaluating `gradedAddCommGrpObj` in degree $k$ returns `AddCommGrpCat.of (π k)`. -/
@[simp, grind =]
lemma gradedAddCommGrpObj_apply (π : ℕ → Type u) [∀ k : ℕ, AddCommGroup (π k)] (k : ℕ) :
    gradedAddCommGrpObj π k = AddCommGrpCat.of (π k) := rfl

/-- Canonical bijection between morphisms $X \longrightarrow \mathrm{gradedAddCommGrpObj}(K)$ in
`GradedObject` over `AddCommGrpCat` and degreewise families $(X_k \to K_k)_{k \in \mathbb{N}}$. -/
@[expose]
def gradedAddCommGrpHomEquiv {X : GradedObject ℕ AddCommGrpCat.{u}}
    (K : ℕ → Type u) [∀ k : ℕ, AddCommGroup (K k)] :
    (X ⟶ gradedAddCommGrpObj K) ≃ (∀ k : ℕ, X k →+ K k) where
  toFun f k := (f k).hom
  invFun f k := AddCommGrpCat.ofHom (f k)
  left_inv _ := funext fun _ ↦ AddCommGrpCat.ext fun _ ↦ rfl
  right_inv _ := funext fun _ ↦ AddMonoidHom.ext fun _ ↦ rfl

/-- Forward evaluation of `gradedAddCommGrpHomEquiv` extracts the underlying `AddMonoidHom` in each
degree. -/
@[simp, grind =]
lemma gradedAddCommGrpHomEquiv_apply {X : GradedObject ℕ AddCommGrpCat.{u}}
    (K : ℕ → Type u) [∀ k : ℕ, AddCommGroup (K k)] (f : X ⟶ gradedAddCommGrpObj K) (k : ℕ) :
    gradedAddCommGrpHomEquiv K f k = (f k).hom := rfl

/-- Inverse evaluation of `gradedAddCommGrpHomEquiv` wraps each `AddMonoidHom` via
`AddCommGrpCat.ofHom`. -/
@[simp, grind =]
lemma gradedAddCommGrpHomEquiv_symm_apply {X : GradedObject ℕ AddCommGrpCat.{u}}
    (K : ℕ → Type u) [∀ k : ℕ, AddCommGroup (K k)] (f : ∀ k : ℕ, X k →+ K k) (k : ℕ) :
    (gradedAddCommGrpHomEquiv K).symm f k = AddCommGrpCat.ofHom (f k) := rfl

/-- Contravariant universal-coefficient cohomology functor from the opposite of `GradedObject` over
`AddCommGrpCat` to `AddCommGrpCat` sending $X$ to $\mathrm{Hom}(X_n, G)$ via precomposition. -/
@[expose]
def gradedUCCohomologyFunctor (G : Type v) [AddCommGroup G] (n : ℕ) :
    (GradedObject ℕ AddCommGrpCat.{u})ᵒᵖ ⥤ AddCommGrpCat.{max u v} where
  obj X := AddCommGrpCat.of (X.unop n →+ G)
  map f := AddCommGrpCat.ofHom (AddMonoidHom.compHom' (f.unop n).hom)
  map_id _ := by
    ext c x
    simp only [unop_id, GradedObject.categoryOfGradedObjects_id, AddCommGrpCat.hom_id,
      ConcreteCategory.hom_ofHom, AddMonoidHom.compHom'_apply_apply, AddMonoidHom.id_apply]
  map_comp _ _ := by
    ext c x
    simp only [unop_comp, GradedObject.categoryOfGradedObjects_comp, AddCommGrpCat.hom_comp,
      ConcreteCategory.hom_ofHom, AddMonoidHom.compHom'_apply_apply, AddMonoidHom.coe_comp,
      Function.comp_apply]

/-- Object action of `gradedUCCohomologyFunctor`. -/
@[simp, grind =]
lemma gradedUCCohomologyFunctor_obj (G : Type v) [AddCommGroup G] (n : ℕ)
    (X : (GradedObject ℕ AddCommGrpCat.{u})ᵒᵖ) :
    (gradedUCCohomologyFunctor G n).obj X = AddCommGrpCat.of (X.unop n →+ G) := rfl

/-- Morphism action of `gradedUCCohomologyFunctor` via precomposition in degree $n$. -/
@[simp, grind =]
lemma gradedUCCohomologyFunctor_map (G : Type v) [AddCommGroup G] (n : ℕ)
    {X Y : (GradedObject ℕ AddCommGrpCat.{u})ᵒᵖ} (f : X ⟶ Y) :
    (gradedUCCohomologyFunctor G n).map f =
      AddCommGrpCat.ofHom (AddMonoidHom.compHom' (f.unop n).hom) := rfl

section UniversalCoefficientAdditive

variable {G : Type*} [AddCommGroup G] {n : ℕ}
  {K : ℕ → Type*} [∀ k : ℕ, AddCommGroup (K k)] {ι : G →+ K n} {ρ : K n →+ G}

/-- Universal-coefficient evaluation homomorphism sending $(f_k : \pi_k \to K_k)_{k \in \mathbb{N}}$
to $\rho \circ f_n : \pi_n \to G$ for a graded $K(G, n)$ group family $(K, \iota, \rho)$. -/
@[expose]
def IsEilenbergMacLaneGraded.ucEval (h : IsEilenbergMacLaneGraded G n K ι ρ)
    (π : ℕ → Type*) [∀ k : ℕ, AddCommGroup (π k)] :
    (∀ k : ℕ, π k →+ K k) →+ (π n →+ G) :=
  (AddMonoidHom.compHom h.degreeAddEquiv.symm.toAddMonoidHom).comp
    (Pi.evalAddMonoidHom (fun k : ℕ ↦ π k →+ K k) n)

/-- Definitional unfolding of `IsEilenbergMacLaneGraded.ucEval`. -/
lemma IsEilenbergMacLaneGraded.ucEval_def (h : IsEilenbergMacLaneGraded G n K ι ρ)
    (π : ℕ → Type*) [∀ k : ℕ, AddCommGroup (π k)] :
    h.ucEval π = (AddMonoidHom.compHom h.degreeAddEquiv.symm.toAddMonoidHom).comp
      (Pi.evalAddMonoidHom (fun k : ℕ ↦ π k →+ K k) n) := rfl

/-- Pointwise evaluation of `IsEilenbergMacLaneGraded.ucEval` gives $\rho \circ f_n$. -/
@[simp, grind =]
lemma IsEilenbergMacLaneGraded.ucEval_apply (h : IsEilenbergMacLaneGraded G n K ι ρ)
    (π : ℕ → Type*) [∀ k : ℕ, AddCommGroup (π k)] (f : ∀ k : ℕ, π k →+ K k) :
    h.ucEval π f = ρ.comp (f n) := rfl

/-- Universal-coefficient classifying homomorphism extending $c : \pi_n \to G$ to $\iota \circ c$
in degree $n$ and $0$ in degrees $k \ne n$ for a graded $K(G, n)$ group family. -/
@[expose]
def IsEilenbergMacLaneGraded.ucClassify (h : IsEilenbergMacLaneGraded G n K ι ρ)
    (π : ℕ → Type*) [∀ k : ℕ, AddCommGroup (π k)] :
    (π n →+ G) →+ (∀ k : ℕ, π k →+ K k) :=
  AddMonoidHom.pi fun k : ℕ ↦
    if hk : k = n then
      hk ▸ (AddMonoidHom.compHom h.degreeAddEquiv.toAddMonoidHom : (π n →+ G) →+ (π n →+ K n))
    else 0

/-- Definitional unfolding of `IsEilenbergMacLaneGraded.ucClassify`. -/
lemma IsEilenbergMacLaneGraded.ucClassify_def (h : IsEilenbergMacLaneGraded G n K ι ρ)
    (π : ℕ → Type*) [∀ k : ℕ, AddCommGroup (π k)] :
    h.ucClassify π = AddMonoidHom.pi fun k : ℕ ↦
      if hk : k = n then
        hk ▸ (AddMonoidHom.compHom h.degreeAddEquiv.toAddMonoidHom : (π n →+ G) →+ (π n →+ K n))
      else 0 := rfl

/-- In degree $n$, `IsEilenbergMacLaneGraded.ucClassify` evaluates to $\iota \circ c$. -/
@[simp, grind =]
lemma IsEilenbergMacLaneGraded.ucClassify_apply_self (h : IsEilenbergMacLaneGraded G n K ι ρ)
    (π : ℕ → Type*) [∀ k : ℕ, AddCommGroup (π k)] (c : π n →+ G) :
    h.ucClassify π c n = ι.comp c := by
  simp only [IsEilenbergMacLaneGraded.ucClassify_def, AddMonoidHom.pi_apply, ↓reduceDIte]
  rfl

/-- In any degree $k \ne n$, `IsEilenbergMacLaneGraded.ucClassify` evaluates to $0$. -/
@[simp, grind =]
lemma IsEilenbergMacLaneGraded.ucClassify_apply_of_ne (h : IsEilenbergMacLaneGraded G n K ι ρ)
    (π : ℕ → Type*) [∀ k : ℕ, AddCommGroup (π k)] (c : π n →+ G) {k : ℕ} (hk : k ≠ n) :
    h.ucClassify π c k = 0 := by
  simp only [IsEilenbergMacLaneGraded.ucClassify_def, AddMonoidHom.pi_apply]
  rw [dite_eq_right_iff.mpr fun hkn ↦ (hk hkn).elim, AddMonoidHom.zero_apply]

/-- Every graded Eilenberg–Mac Lane $K(G, n)$ group family $(K, \iota, \rho)$ represents
$\mathrm{Hom}(\pi_n, G)$ on any graded abelian group $\pi$ via `ucEval` and `ucClassify`. -/
theorem IsEilenbergMacLaneGraded.isRepresentableCohomology_uc
    (h : IsEilenbergMacLaneGraded G n K ι ρ) (π : ℕ → Type*) [∀ k : ℕ, AddCommGroup (π k)] :
    IsRepresentableCohomology (h.ucEval π) (h.ucClassify π) := by
  refine ⟨fun f ↦ funext fun k ↦ ?_, fun c ↦ ?_⟩
  · by_cases hk : k = n
    · subst hk
      rw [h.ucClassify_apply_self, h.ucEval_apply, ← AddMonoidHom.comp_assoc, h.iota_comp,
        AddMonoidHom.id_comp]
    · rw [h.ucClassify_apply_of_ne π _ hk]
      ext x
      exact (h.eq_zero_of_ne hk (f k x)).symm
  · rw [h.ucEval_apply, h.ucClassify_apply_self, ← AddMonoidHom.comp_assoc, h.comp_iota,
      AddMonoidHom.id_comp]

/-- Canonical additive isomorphism $\prod_{k \in \mathbb{N}} \mathrm{Hom}(\pi_k, K_k) \simeq
\mathrm{Hom}(\pi_n, G)$ induced by a graded $K(G, n)$ group family $(K, \iota, \rho)$. -/
@[expose]
def IsEilenbergMacLaneGraded.ucAddEquiv (h : IsEilenbergMacLaneGraded G n K ι ρ)
    (π : ℕ → Type*) [∀ k : ℕ, AddCommGroup (π k)] :
    (∀ k : ℕ, π k →+ K k) ≃+ (π n →+ G) :=
  (h.isRepresentableCohomology_uc π).addEquiv

/-- Forward evaluation of `IsEilenbergMacLaneGraded.ucAddEquiv` gives $\rho \circ f_n$. -/
@[simp, grind =]
lemma IsEilenbergMacLaneGraded.ucAddEquiv_apply (h : IsEilenbergMacLaneGraded G n K ι ρ)
    (π : ℕ → Type*) [∀ k : ℕ, AddCommGroup (π k)] (f : ∀ k : ℕ, π k →+ K k) :
    h.ucAddEquiv π f = ρ.comp (f n) := rfl

/-- Inverse evaluation of `IsEilenbergMacLaneGraded.ucAddEquiv` gives `ucClassify`. -/
@[simp, grind =]
lemma IsEilenbergMacLaneGraded.ucAddEquiv_symm_apply (h : IsEilenbergMacLaneGraded G n K ι ρ)
    (π : ℕ → Type*) [∀ k : ℕ, AddCommGroup (π k)] (c : π n →+ G) :
    (h.ucAddEquiv π).symm c = h.ucClassify π c := rfl

end UniversalCoefficientAdditive

/-- Every graded Eilenberg–Mac Lane $K(G, n)$ group family $(K, \iota, \rho)$ defines a universal
cohomology class $\rho : K_n \to G$ on `gradedAddCommGrpObj` of $K$ for
`gradedUCCohomologyFunctor`. -/
theorem IsEilenbergMacLaneGraded.isUniversalCohomologyClass {G : Type v} [AddCommGroup G] {n : ℕ}
    {K : ℕ → Type u} [∀ k : ℕ, AddCommGroup (K k)] {ι : G →+ K n} {ρ : K n →+ G}
    (h : IsEilenbergMacLaneGraded G n K ι ρ) :
    IsUniversalCohomologyClass
      (gradedUCCohomologyFunctor.{u, v} G n) (gradedAddCommGrpObj K) ρ := by
  intro X
  have heq : universalClassEval (gradedUCCohomologyFunctor.{u, v} G n)
      (K := gradedAddCommGrpObj K) ρ X =
      ⇑(h.ucEval (fun k ↦ X k)) ∘ ⇑(gradedAddCommGrpHomEquiv K) := rfl
  rw [heq]
  exact (h.isRepresentableCohomology_uc (fun k ↦ X k)).bijective_ev.comp
    (gradedAddCommGrpHomEquiv K).bijective

/-- For two graded $K(G, n)$ group families $(K, \iota, \rho)$ and $(K', \iota', \rho')$, the
Yoneda comparison morphism for `gradedUCCohomologyFunctor` coincides in every degree $k \in
\mathbb{N}$ with `IsEilenbergMacLaneGraded.gradedAddEquiv`. -/
theorem IsEilenbergMacLaneGraded.yonedaHom_eq_gradedAddEquiv {G : Type v} [AddCommGroup G] {n : ℕ}
    {K K' : ℕ → Type u} [∀ k : ℕ, AddCommGroup (K k)] [∀ k : ℕ, AddCommGroup (K' k)]
    {ι : G →+ K n} {ρ : K n →+ G} {ι' : G →+ K' n} {ρ' : K' n →+ G}
    (h : IsEilenbergMacLaneGraded G n K ι ρ) (h' : IsEilenbergMacLaneGraded G n K' ι' ρ') (k : ℕ) :
    (h'.isUniversalCohomologyClass.yonedaHom (K := gradedAddCommGrpObj K) ρ k).hom =
      (h.gradedAddEquiv h' k).toAddMonoidHom := by
  let ψ : gradedAddCommGrpObj K ⟶ gradedAddCommGrpObj K' :=
    h'.isUniversalCohomologyClass.yonedaHom (K := gradedAddCommGrpObj K) ρ
  refine h.eq_gradedAddEquiv_of_comp_iota (f := fun j ↦ (ψ j).hom) h' (fun g ↦ ?_) k
  have h_pull := IsUniversalCohomologyClass.pullback_yonedaHom
    (F := gradedUCCohomologyFunctor.{u, v} G n)
    (K := gradedAddCommGrpObj K) ρ h'.isUniversalCohomologyClass
  have h_eval : ρ' ((ψ n).hom (ι g)) = ρ (ι g) :=
    congrArg (fun φ : K n →+ G ↦ φ (ι g)) h_pull
  exact ((h'.iota_rho ((ψ n).hom (ι g))).symm.trans (congrArg ι' h_eval)).trans
    (congrArg ι' (h.rho_iota g))

/-- The categorical Yoneda isomorphism `yonedaIso` between two graded $K(G, n)$ group families in
`GradedObject` over `AddCommGrpCat` equals `GradedObject.isoMk` of `gradedAddEquiv`. -/
theorem IsEilenbergMacLaneGraded.yonedaIso_eq {G : Type v} [AddCommGroup G] {n : ℕ}
    {K K' : ℕ → Type u} [∀ k : ℕ, AddCommGroup (K k)] [∀ k : ℕ, AddCommGroup (K' k)]
    {ι : G →+ K n} {ρ : K n →+ G} {ι' : G →+ K' n} {ρ' : K' n →+ G}
    (h : IsEilenbergMacLaneGraded G n K ι ρ) (h' : IsEilenbergMacLaneGraded G n K' ι' ρ') :
    h.isUniversalCohomologyClass.yonedaIso h'.isUniversalCohomologyClass =
      GradedObject.isoMk (gradedAddCommGrpObj K) (gradedAddCommGrpObj K')
        (fun k ↦ (h.gradedAddEquiv h' k).toAddCommGrpIso) := by
  apply Iso.ext
  apply GradedObject.hom_ext
  intro k
  apply AddCommGrpCat.ext
  intro x
  exact DFunLike.congr_fun (h.yonedaHom_eq_gradedAddEquiv h' k) x

/-- Precomposing the degree-$n$ cohomology representation of $(K, \iota, \rho)$ with
`(h.gradedAddEquiv h' n).symm` recovers that of $(K', \iota', \rho')$. -/
@[grind =]
theorem IsEilenbergMacLaneGraded.isRepresentableCohomology_gradedAddEquiv
    {G : Type*} [AddCommGroup G] {n : ℕ}
    {K K' : ℕ → Type*} [∀ k : ℕ, AddCommGroup (K k)] [∀ k : ℕ, AddCommGroup (K' k)]
    {ι : G →+ K n} {ρ : K n →+ G} {ι' : G →+ K' n} {ρ' : K' n →+ G}
    (h : IsEilenbergMacLaneGraded G n K ι ρ) (h' : IsEilenbergMacLaneGraded G n K' ι' ρ') :
    (h.isRepresentableCohomology.precompAddEquiv (h.gradedAddEquiv h' n).symm).addEquiv =
      h'.isRepresentableCohomology.addEquiv := by
  rw [h.isRepresentableCohomology.precompAddEquiv_addEquiv]
  ext y
  rw [AddEquiv.trans_apply, h.gradedAddEquiv_symm_apply_self,
    h.isRepresentableCohomology.addEquiv_apply, h'.isRepresentableCohomology.addEquiv_apply,
    h.rho_iota]

/-- Loop-shifting a graded $K(G, n + 1)$ group family preserves its degreewise
`IsRepresentableCohomology` structure. -/
theorem IsEilenbergMacLaneGraded.loopShift_isRepresentableCohomology
    {G : Type*} [AddCommGroup G] {n : ℕ}
    {K : ℕ → Type*} [∀ k : ℕ, AddCommGroup (K k)]
    {ι : G →+ K (n + 1)} {ρ : K (n + 1) →+ G} (h : IsEilenbergMacLaneGraded G (n + 1) K ι ρ) :
    h.loopShift.isRepresentableCohomology = h.isRepresentableCohomology := rfl

end GradedUniversalCohomology

section BrownRepresentabilityExamples

open CategoryTheory Opposite

/-- Negation on $\mathbb{Z}$ provides a concrete non-identity `Nontrivial` instance of
`IsRepresentableCohomology`. -/
theorem isRepresentableCohomology_neg_int :
    IsRepresentableCohomology (-AddMonoidHom.id ℤ) (-AddMonoidHom.id ℤ) :=
  ⟨fun x ↦ neg_neg x, fun x ↦ neg_neg x⟩

/-- There exist `Nontrivial` additive commutative groups and homomorphisms
$\mathrm{ev}, \mathrm{classify} : \mathbb{Z} \to \mathbb{Z}$ satisfying
`IsRepresentableCohomology` with $\mathrm{ev} \ne \mathrm{id}_{\mathbb{Z}}$. -/
theorem exists_nontrivial_isRepresentableCohomology_ne_id :
    ∃ (ev classify : ℤ →+ ℤ),
      Nontrivial ℤ ∧ IsRepresentableCohomology ev classify ∧ ev ≠ AddMonoidHom.id ℤ := by
  refine ⟨-AddMonoidHom.id ℤ, -AddMonoidHom.id ℤ, inferInstance,
    isRepresentableCohomology_neg_int, fun h ↦ ?_⟩
  have h1 : (-AddMonoidHom.id ℤ) (1 : ℤ) = AddMonoidHom.id ℤ (1 : ℤ) := DFunLike.congr_fun h 1
  simp only [AddMonoidHom.neg_apply, AddMonoidHom.id_apply] at h1
  omega

/-- For any $n \in \mathbb{N}$, `eilenbergMacLaneModel` over $\mathbb{Z}$ in degree $n$ equipped
with `eilenbergMacLaneRho` is a concrete `Nontrivial` universal cohomology class for
`gradedUCCohomologyFunctor`. -/
theorem isUniversalCohomologyClass_eilenbergMacLaneModel_int (n : ℕ) :
    IsUniversalCohomologyClass (gradedUCCohomologyFunctor.{0, 0} ℤ n)
      (gradedAddCommGrpObj (eilenbergMacLaneModel ℤ n)) (eilenbergMacLaneRho ℤ n) :=
  (isEilenbergMacLaneGraded_eilenbergMacLaneModel ℤ n).isUniversalCohomologyClass

/-- For any $n \in \mathbb{N}$, there exists a `Nontrivial` representing object and universal
cohomology class for `gradedUCCohomologyFunctor` over $\mathbb{Z}$ in degree $n$. -/
theorem exists_nontrivial_isUniversalCohomologyClass (n : ℕ) :
    ∃ (K : GradedObject ℕ AddCommGrpCat.{0})
      (u : (gradedUCCohomologyFunctor.{0, 0} ℤ n).obj (op K)),
      Nontrivial ((gradedUCCohomologyFunctor.{0, 0} ℤ n).obj (op K)) ∧
      IsUniversalCohomologyClass (gradedUCCohomologyFunctor.{0, 0} ℤ n) K u := by
  refine ⟨gradedAddCommGrpObj (eilenbergMacLaneModel ℤ n), eilenbergMacLaneRho ℤ n,
    ⟨⟨(0 : eilenbergMacLaneModel ℤ n n →+ ℤ), eilenbergMacLaneRho ℤ n, fun h ↦ ?_⟩⟩,
    isUniversalCohomologyClass_eilenbergMacLaneModel_int n⟩
  have h' : (0 : eilenbergMacLaneModel ℤ n n →+ ℤ) = eilenbergMacLaneRho ℤ n := h
  have h1 := DFunLike.congr_fun h' (eilenbergMacLaneIota ℤ n 1)
  simp only [AddMonoidHom.zero_apply, eilenbergMacLaneRho_apply, eilenbergMacLaneIota_apply] at h1
  omega

/-- Non-tautology of `IsUniversalCohomologyClass`: the zero cohomology class $0 \in F(K)$ is never
universal whenever $F(X)$ is `Nontrivial` for some object $X$ of $C$. -/
theorem not_isUniversalCohomologyClass_zero {C : Type*} [Category C]
    (F : Cᵒᵖ ⥤ AddCommGrpCat) (K X : C) [Nontrivial (F.obj (op X))] :
    ¬ IsUniversalCohomologyClass F K 0 := by
  intro h
  obtain ⟨c, hc⟩ := exists_ne (0 : F.obj (op X))
  obtain ⟨f, hf⟩ := (h X).surjective c
  rw [universalClassEval_apply, map_zero] at hf
  exact hc hf.symm

/-- Non-tautology of `IsRepresentableCohomology`: the zero evaluation homomorphism
$0 : \mathrm{Ho} \to H$ never satisfies `IsRepresentableCohomology` for `Nontrivial` $H$. -/
theorem not_isRepresentableCohomology_zero {Ho H : Type*}
    [AddZeroClass Ho] [AddZeroClass H] [Nontrivial H] (classify : H →+ Ho) :
    ¬ IsRepresentableCohomology (0 : Ho →+ H) classify := by
  intro h
  obtain ⟨c, hc⟩ := exists_ne (0 : H)
  have h0 : (0 : Ho →+ H) (classify c) = c := h.ev_classify c
  rw [AddMonoidHom.zero_apply] at h0
  exact hc h0.symm

end BrownRepresentabilityExamples

end PaperLib.AlgebraicTopology
