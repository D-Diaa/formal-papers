module

public import PaperLib.CategoryTheory.NoetherianForm.Consequences

/-!
# Subquotient Morphisms and Exactness Calculus for Noetherian Forms

This module constructs induced morphisms between subquotients in a Goswami--Janelidze Noetherian
form (`CategoryTheory.NoetherianForm`), establishes both their direct-image and inverse-image
zigzag formulas, and characterizes images, kernels, zero morphisms, embeddings, projections,
isomorphisms, and exactness of composable pairs of subquotient morphisms in terms of the ambient
subgroup lattices.

Given a morphism `f : G ⟶ H` and relatively normal pairs `Y ◁ X` in `G` and `V ◁ U` in `H` with
`F.dir f Y ≤ V` and `F.dir f X ≤ U`, the universal properties of the chosen embedding `F.emb` and
projection `F.subquotientProj` yield unique morphisms `F.embLift f ... : X / 1 ⟶ U / 1` and
`F.subquotientMap f ... : X / Y ⟶ U / V`. Direct and inverse images along `F.subquotientMap` are
computed by zigzag chases through the embedding--projection ladder, functorially in `f`.
Specializing to `f = 𝟙 G` yields canonical comparison morphisms `F.subquotientIncl` between
subquotients of the same object. Finally, a composable pair of subquotient morphisms
`U / V ⟶ W / X ⟶ Y / Z` induced by `f : G ⟶ H` and `g : H ⟶ I` is exact at `W / X` if and only
if `F.dir f U ⊔ X = F.inv g Z ⊓ W` in `F.Sub H`.

## Main declarations

- `CategoryTheory.NoetherianForm.embLift`,
  `CategoryTheory.NoetherianForm.embLift_comp_emb`,
  `CategoryTheory.NoetherianForm.embLift_unique`,
  `CategoryTheory.NoetherianForm.dir_embLift`,
  `CategoryTheory.NoetherianForm.inv_embLift`,
  `CategoryTheory.NoetherianForm.im_embLift`,
  `CategoryTheory.NoetherianForm.ker_embLift`,
  `CategoryTheory.NoetherianForm.embLift_id`,
  `CategoryTheory.NoetherianForm.embLift_comp`: intermediate morphism lifts between domains of
  chosen embeddings, with direct/inverse image formulas and functoriality.
- `CategoryTheory.NoetherianForm.subquotientMap`,
  `CategoryTheory.NoetherianForm.subquotientProj_comp_subquotientMap`,
  `CategoryTheory.NoetherianForm.subquotientMap_unique`,
  `CategoryTheory.NoetherianForm.dir_subquotientMap`,
  `CategoryTheory.NoetherianForm.inv_subquotientMap`,
  `CategoryTheory.NoetherianForm.subquotientMap_id`,
  `CategoryTheory.NoetherianForm.subquotientMap_comp`: induced morphisms between subquotients,
  direct-image and inverse-image zigzag formulas, and functoriality.
- `CategoryTheory.NoetherianForm.subquotientIncl`,
  `CategoryTheory.NoetherianForm.subquotientIncl_def`,
  `CategoryTheory.NoetherianForm.subquotientProj_comp_subquotientIncl`,
  `CategoryTheory.NoetherianForm.subquotientIncl_unique`,
  `CategoryTheory.NoetherianForm.dir_subquotientIncl`,
  `CategoryTheory.NoetherianForm.inv_subquotientIncl`,
  `CategoryTheory.NoetherianForm.subquotientIncl_refl`,
  `CategoryTheory.NoetherianForm.subquotientIncl_comp`,
  `CategoryTheory.NoetherianForm.subquotientIncl_comp_subquotientMap`,
  `CategoryTheory.NoetherianForm.subquotientMap_comp_subquotientIncl`: canonical comparison
  morphisms between subquotients of the same object (the identity specialization) and their
  composition laws.
- `CategoryTheory.NoetherianForm.im_subquotientMap`,
  `CategoryTheory.NoetherianForm.ker_subquotientMap`,
  `CategoryTheory.NoetherianForm.im_subquotientIncl`,
  `CategoryTheory.NoetherianForm.ker_subquotientIncl`,
  `CategoryTheory.NoetherianForm.isZeroHom_subquotientMap_iff`,
  `CategoryTheory.NoetherianForm.isZeroHom_subquotientIncl_iff`,
  `CategoryTheory.NoetherianForm.isProjection_subquotientMap_iff`,
  `CategoryTheory.NoetherianForm.isEmbedding_subquotientMap_iff`,
  `CategoryTheory.NoetherianForm.isIso_subquotientMap_iff`,
  `CategoryTheory.NoetherianForm.isProjection_subquotientIncl_iff`,
  `CategoryTheory.NoetherianForm.isEmbedding_subquotientIncl_iff`,
  `CategoryTheory.NoetherianForm.isIso_subquotientIncl_iff`,
  `CategoryTheory.NoetherianForm.subquotientIso`,
  `CategoryTheory.NoetherianForm.subquotientInclIso`: lattice criteria for images, kernels, zero
  morphisms, projections, embeddings, and isomorphisms of induced subquotient morphisms.
- `CategoryTheory.NoetherianForm.exact_subquotientMap_iff`,
  `CategoryTheory.NoetherianForm.exact_subquotientMap_subquotientIncl_iff`,
  `CategoryTheory.NoetherianForm.exact_subquotientIncl_subquotientMap_iff`,
  `CategoryTheory.NoetherianForm.exact_subquotientIncl_iff`: exactness criteria for composable
  pairs of induced subquotient morphisms.

## References

- A. Goswami and Z. Janelidze, *Duality in non-abelian algebra IV. Duality for groups and a
  universal isomorphism theorem*, Adv. Math. 349 (2019), 781--812.
- A. Goswami, *Salamander lemma for non-abelian group-like structures*, J. Algebra Appl. 19 (2)
  (2020), 2050022.
-/

public section

namespace CategoryTheory.NoetherianForm

universe w v u

variable {C : Type u} [Category.{v} C]

/-! ### Intermediate embedding lifts -/

/-- The unique lift `F.embObj hX ⟶ F.embObj hU` of a morphism `f : G ⟶ H` between chosen
embeddings of conormal subgroups `X` and `U` satisfying `F.dir f X ≤ U`. -/
noncomputable def embLift (F : NoetherianForm.{w} C) {G H : C} (f : G ⟶ H)
    {X : F.Sub G} {U : F.Sub H} (hX : F.IsConormal X) (hU : F.IsConormal U)
    (hfX : F.dir f X ≤ U) : F.embObj hX ⟶ F.embObj hU :=
  ((F.isEmbeddingOf_emb hU).existsUnique (F.emb hX ≫ f)
    (by rw [F.im_comp, F.im_emb hX]; exact hfX)).choose

/-- The embedding lift `F.embLift f hX hU hfX` commutes with the chosen embeddings. -/
@[simp]
lemma embLift_comp_emb (F : NoetherianForm.{w} C) {G H : C} (f : G ⟶ H)
    {X : F.Sub G} {U : F.Sub H} (hX : F.IsConormal X) (hU : F.IsConormal U)
    (hfX : F.dir f X ≤ U) :
    F.embLift f hX hU hfX ≫ F.emb hU = F.emb hX ≫ f :=
  ((F.isEmbeddingOf_emb hU).existsUnique (F.emb hX ≫ f)
    (by rw [F.im_comp, F.im_emb hX]; exact hfX)).choose_spec.1

/-- Uniqueness of the embedding lift `F.embLift f hX hU hfX`. -/
lemma embLift_unique (F : NoetherianForm.{w} C) {G H : C} (f : G ⟶ H)
    {X : F.Sub G} {U : F.Sub H} (hX : F.IsConormal X) (hU : F.IsConormal U)
    (hfX : F.dir f X ≤ U) {u : F.embObj hX ⟶ F.embObj hU}
    (hu : u ≫ F.emb hU = F.emb hX ≫ f) :
    u = F.embLift f hX hU hfX := by
  have : Mono (F.emb hU) := F.mono_emb hU
  rw [← cancel_mono (F.emb hU), hu, F.embLift_comp_emb]

/-- Direct-image formula for an embedding lift `F.embLift f hX hU hfX`. -/
lemma dir_embLift (F : NoetherianForm.{w} C) {G H : C} (f : G ⟶ H)
    {X : F.Sub G} {U : F.Sub H} (hX : F.IsConormal X) (hU : F.IsConormal U)
    (hfX : F.dir f X ≤ U) (S : F.Sub (F.embObj hX)) :
    F.dir (F.embLift f hX hU hfX) S =
      F.inv (F.emb hU) (F.dir f (F.dir (F.emb hX) S)) := by
  calc
    F.dir (F.embLift f hX hU hfX) S
        = F.inv (F.emb hU) (F.dir (F.emb hU) (F.dir (F.embLift f hX hU hfX) S)) :=
      (F.inv_dir_emb hU _).symm
    _ = F.inv (F.emb hU) (F.dir (F.embLift f hX hU hfX ≫ F.emb hU) S) := by
      rw [F.dir_comp]
    _ = F.inv (F.emb hU) (F.dir (F.emb hX ≫ f) S) := by
      rw [F.embLift_comp_emb]
    _ = F.inv (F.emb hU) (F.dir f (F.dir (F.emb hX) S)) := by
      rw [F.dir_comp]

/-- Inverse-image formula for an embedding lift `F.embLift f hX hU hfX`. -/
lemma inv_embLift (F : NoetherianForm.{w} C) {G H : C} (f : G ⟶ H)
    {X : F.Sub G} {U : F.Sub H} (hX : F.IsConormal X) (hU : F.IsConormal U)
    (hfX : F.dir f X ≤ U) (T : F.Sub (F.embObj hU)) :
    F.inv (F.embLift f hX hU hfX) T =
      F.inv (F.emb hX) (F.inv f (F.dir (F.emb hU) T)) := by
  calc
    F.inv (F.embLift f hX hU hfX) T
        = F.inv (F.embLift f hX hU hfX) (F.inv (F.emb hU) (F.dir (F.emb hU) T)) := by
      rw [F.inv_dir_emb hU T]
    _ = F.inv (F.embLift f hX hU hfX ≫ F.emb hU) (F.dir (F.emb hU) T) := by
      rw [F.inv_comp]
    _ = F.inv (F.emb hX ≫ f) (F.dir (F.emb hU) T) := by
      rw [F.embLift_comp_emb]
    _ = F.inv (F.emb hX) (F.inv f (F.dir (F.emb hU) T)) := by
      rw [F.inv_comp]

/-- Image of an embedding lift `F.embLift f hX hU hfX`. -/
lemma im_embLift (F : NoetherianForm.{w} C) {G H : C} (f : G ⟶ H)
    {X : F.Sub G} {U : F.Sub H} (hX : F.IsConormal X) (hU : F.IsConormal U)
    (hfX : F.dir f X ≤ U) :
    F.im (F.embLift f hX hU hfX) = F.inv (F.emb hU) (F.dir f X) := by
  rw [F.im_def, F.dir_embLift, ← F.im_def, F.im_emb]

/-- Kernel of an embedding lift `F.embLift f hX hU hfX`. -/
lemma ker_embLift (F : NoetherianForm.{w} C) {G H : C} (f : G ⟶ H)
    {X : F.Sub G} {U : F.Sub H} (hX : F.IsConormal X) (hU : F.IsConormal U)
    (hfX : F.dir f X ≤ U) :
    F.ker (F.embLift f hX hU hfX) = F.inv (F.emb hX) (F.ker f) := by
  rw [F.ker_def, F.inv_embLift, F.dir_bot, ← F.ker_def]

/-- The embedding lift of an identity morphism is the identity. -/
@[simp]
lemma embLift_id (F : NoetherianForm.{w} C) {G : C} {X : F.Sub G} (hX : F.IsConormal X) :
    F.embLift (𝟙 G) hX hX (F.dir_id G X).le = 𝟙 (F.embObj hX) := by
  symm
  apply F.embLift_unique
  rw [Category.id_comp, Category.comp_id]

/-- Embedding lifts preserve morphism composition. -/
lemma embLift_comp (F : NoetherianForm.{w} C) {G H I : C} (f : G ⟶ H) (g : H ⟶ I)
    {X : F.Sub G} {U : F.Sub H} {W : F.Sub I}
    (hX : F.IsConormal X) (hU : F.IsConormal U) (hW : F.IsConormal W)
    (hfX : F.dir f X ≤ U) (hgU : F.dir g U ≤ W) :
    F.embLift f hX hU hfX ≫ F.embLift g hU hW hgU =
      F.embLift (f ≫ g) hX hW ((F.dir_comp f g X).le.trans ((F.dir_mono g hfX).trans hgU)) := by
  apply F.embLift_unique
  rw [Category.assoc, F.embLift_comp_emb, ← Category.assoc, F.embLift_comp_emb, Category.assoc]

/-! ### Induced subquotient morphisms and zigzag formulas -/

/-- The unique induced morphism `F.subquotient hYX ⟶ F.subquotient hVU` determined by a morphism
`f : G ⟶ H` with `F.dir f Y ≤ V` and `F.dir f X ≤ U`. -/
noncomputable def subquotientMap (F : NoetherianForm.{w} C) {G H : C} (f : G ⟶ H)
    {Y X : F.Sub G} {V U : F.Sub H}
    (hYX : F.NormalTo Y X) (hVU : F.NormalTo V U)
    (hfY : F.dir f Y ≤ V) (hfX : F.dir f X ≤ U) :
    F.subquotient hYX ⟶ F.subquotient hVU :=
  ((F.isProjectionOf_subquotientProj hYX).existsUnique
    (F.embLift f hYX.isConormal hVU.isConormal hfX ≫ F.subquotientProj hVU)
    (by
      rw [F.ker_comp, F.ker_subquotientProj, ← F.inv_comp, F.embLift_comp_emb, F.inv_comp]
      exact F.inv_mono (F.emb hYX.isConormal) ((F.gc f Y V).mp hfY))).choose

/-- The induced subquotient morphism `F.subquotientMap f hYX hVU hfY hfX` makes the lower square
of the embedding--projection ladder commute. -/
@[simp]
lemma subquotientProj_comp_subquotientMap (F : NoetherianForm.{w} C) {G H : C} (f : G ⟶ H)
    {Y X : F.Sub G} {V U : F.Sub H}
    (hYX : F.NormalTo Y X) (hVU : F.NormalTo V U)
    (hfY : F.dir f Y ≤ V) (hfX : F.dir f X ≤ U) :
    F.subquotientProj hYX ≫ F.subquotientMap f hYX hVU hfY hfX =
      F.embLift f hYX.isConormal hVU.isConormal hfX ≫ F.subquotientProj hVU :=
  ((F.isProjectionOf_subquotientProj hYX).existsUnique
    (F.embLift f hYX.isConormal hVU.isConormal hfX ≫ F.subquotientProj hVU)
    (by
      rw [F.ker_comp, F.ker_subquotientProj, ← F.inv_comp, F.embLift_comp_emb, F.inv_comp]
      exact F.inv_mono (F.emb hYX.isConormal) ((F.gc f Y V).mp hfY))).choose_spec.1

/-- Uniqueness of the induced subquotient morphism `F.subquotientMap f hYX hVU hfY hfX`. -/
lemma subquotientMap_unique (F : NoetherianForm.{w} C) {G H : C} (f : G ⟶ H)
    {Y X : F.Sub G} {V U : F.Sub H}
    (hYX : F.NormalTo Y X) (hVU : F.NormalTo V U)
    (hfY : F.dir f Y ≤ V) (hfX : F.dir f X ≤ U)
    {v : F.subquotient hYX ⟶ F.subquotient hVU}
    (hv : F.subquotientProj hYX ≫ v =
      F.embLift f hYX.isConormal hVU.isConormal hfX ≫ F.subquotientProj hVU) :
    v = F.subquotientMap f hYX hVU hfY hfX := by
  have : Epi (F.subquotientProj hYX) := F.epi_subquotientProj hYX
  rw [← cancel_epi (F.subquotientProj hYX), hv, F.subquotientProj_comp_subquotientMap]

/-- Direct-image zigzag formula for an induced subquotient morphism. -/
lemma dir_subquotientMap (F : NoetherianForm.{w} C) {G H : C} (f : G ⟶ H)
    {Y X : F.Sub G} {V U : F.Sub H}
    (hYX : F.NormalTo Y X) (hVU : F.NormalTo V U)
    (hfY : F.dir f Y ≤ V) (hfX : F.dir f X ≤ U) (S : F.Sub (F.subquotient hYX)) :
    F.dir (F.subquotientMap f hYX hVU hfY hfX) S =
      F.dir (F.subquotientProj hVU)
        (F.inv (F.emb hVU.isConormal)
          (F.dir f (F.dir (F.emb hYX.isConormal) (F.inv (F.subquotientProj hYX) S)))) := by
  calc
    F.dir (F.subquotientMap f hYX hVU hfY hfX) S
        = F.dir (F.subquotientMap f hYX hVU hfY hfX)
            (F.dir (F.subquotientProj hYX) (F.inv (F.subquotientProj hYX) S)) := by
      rw [F.dir_inv_subquotientProj hYX S]
    _ = F.dir (F.subquotientProj hYX ≫ F.subquotientMap f hYX hVU hfY hfX)
          (F.inv (F.subquotientProj hYX) S) := by
      rw [F.dir_comp]
    _ = F.dir (F.embLift f hYX.isConormal hVU.isConormal hfX ≫ F.subquotientProj hVU)
          (F.inv (F.subquotientProj hYX) S) := by
      rw [F.subquotientProj_comp_subquotientMap]
    _ = F.dir (F.subquotientProj hVU)
          (F.dir (F.embLift f hYX.isConormal hVU.isConormal hfX)
            (F.inv (F.subquotientProj hYX) S)) := by
      rw [F.dir_comp]
    _ = F.dir (F.subquotientProj hVU)
          (F.inv (F.emb hVU.isConormal)
            (F.dir f (F.dir (F.emb hYX.isConormal) (F.inv (F.subquotientProj hYX) S)))) := by
      rw [F.dir_embLift]

/-- Inverse-image zigzag formula for an induced subquotient morphism. -/
lemma inv_subquotientMap (F : NoetherianForm.{w} C) {G H : C} (f : G ⟶ H)
    {Y X : F.Sub G} {V U : F.Sub H}
    (hYX : F.NormalTo Y X) (hVU : F.NormalTo V U)
    (hfY : F.dir f Y ≤ V) (hfX : F.dir f X ≤ U) (T : F.Sub (F.subquotient hVU)) :
    F.inv (F.subquotientMap f hYX hVU hfY hfX) T =
      F.dir (F.subquotientProj hYX)
        (F.inv (F.emb hYX.isConormal)
          (F.inv f (F.dir (F.emb hVU.isConormal) (F.inv (F.subquotientProj hVU) T)))) := by
  calc
    F.inv (F.subquotientMap f hYX hVU hfY hfX) T
        = F.dir (F.subquotientProj hYX)
            (F.inv (F.subquotientProj hYX) (F.inv (F.subquotientMap f hYX hVU hfY hfX) T)) :=
      (F.dir_inv_subquotientProj hYX _).symm
    _ = F.dir (F.subquotientProj hYX)
          (F.inv (F.subquotientProj hYX ≫ F.subquotientMap f hYX hVU hfY hfX) T) := by
      rw [F.inv_comp]
    _ = F.dir (F.subquotientProj hYX)
          (F.inv (F.embLift f hYX.isConormal hVU.isConormal hfX ≫ F.subquotientProj hVU) T) := by
      rw [F.subquotientProj_comp_subquotientMap]
    _ = F.dir (F.subquotientProj hYX)
          (F.inv (F.embLift f hYX.isConormal hVU.isConormal hfX)
            (F.inv (F.subquotientProj hVU) T)) := by
      rw [F.inv_comp]
    _ = F.dir (F.subquotientProj hYX)
          (F.inv (F.emb hYX.isConormal)
            (F.inv f (F.dir (F.emb hVU.isConormal) (F.inv (F.subquotientProj hVU) T)))) := by
      rw [F.inv_embLift]

/-- The induced subquotient morphism of an identity morphism is the identity. -/
@[simp]
lemma subquotientMap_id (F : NoetherianForm.{w} C) {G : C} {Y X : F.Sub G}
    (hYX : F.NormalTo Y X) :
    F.subquotientMap (𝟙 G) hYX hYX (F.dir_id G Y).le (F.dir_id G X).le =
      𝟙 (F.subquotient hYX) := by
  symm
  apply F.subquotientMap_unique
  rw [F.embLift_id, Category.comp_id, Category.id_comp]

/-- Induced subquotient morphisms preserve composition. -/
lemma subquotientMap_comp (F : NoetherianForm.{w} C) {G H I : C} (f : G ⟶ H) (g : H ⟶ I)
    {Y X : F.Sub G} {V U : F.Sub H} {Z W : F.Sub I}
    (hYX : F.NormalTo Y X) (hVU : F.NormalTo V U) (hZW : F.NormalTo Z W)
    (hfY : F.dir f Y ≤ V) (hfX : F.dir f X ≤ U)
    (hgV : F.dir g V ≤ Z) (hgU : F.dir g U ≤ W) :
    F.subquotientMap f hYX hVU hfY hfX ≫ F.subquotientMap g hVU hZW hgV hgU =
      F.subquotientMap (f ≫ g) hYX hZW
        ((F.dir_comp f g Y).le.trans ((F.dir_mono g hfY).trans hgV))
        ((F.dir_comp f g X).le.trans ((F.dir_mono g hfX).trans hgU)) := by
  apply F.subquotientMap_unique
  rw [← Category.assoc, F.subquotientProj_comp_subquotientMap, Category.assoc,
    F.subquotientProj_comp_subquotientMap, ← Category.assoc, F.embLift_comp]

/-! ### Canonical comparison morphisms between subquotients -/

/-- The canonical comparison morphism `F.subquotient hYX ⟶ F.subquotient hVU` induced by the
identity morphism `𝟙 G` whenever `Y ≤ V` and `X ≤ U`. -/
@[expose]
noncomputable def subquotientIncl (F : NoetherianForm.{w} C) {G : C} {Y X V U : F.Sub G}
    (hYX : F.NormalTo Y X) (hVU : F.NormalTo V U) (hYV : Y ≤ V) (hXU : X ≤ U) :
    F.subquotient hYX ⟶ F.subquotient hVU :=
  F.subquotientMap (𝟙 G) hYX hVU ((F.dir_id G Y).le.trans hYV) ((F.dir_id G X).le.trans hXU)

/-- Definitional unfolding of `NoetherianForm.subquotientIncl` as an identity `subquotientMap`. -/
lemma subquotientIncl_def (F : NoetherianForm.{w} C) {G : C} {Y X V U : F.Sub G}
    (hYX : F.NormalTo Y X) (hVU : F.NormalTo V U) (hYV : Y ≤ V) (hXU : X ≤ U) :
    F.subquotientIncl hYX hVU hYV hXU =
      F.subquotientMap (𝟙 G) hYX hVU
        ((F.dir_id G Y).le.trans hYV) ((F.dir_id G X).le.trans hXU) :=
  rfl

/-- The canonical comparison morphism commutes with the subquotient projections and the identity
embedding lift. -/
@[simp]
lemma subquotientProj_comp_subquotientIncl (F : NoetherianForm.{w} C) {G : C} {Y X V U : F.Sub G}
    (hYX : F.NormalTo Y X) (hVU : F.NormalTo V U) (hYV : Y ≤ V) (hXU : X ≤ U) :
    F.subquotientProj hYX ≫ F.subquotientIncl hYX hVU hYV hXU =
      F.embLift (𝟙 G) hYX.isConormal hVU.isConormal ((F.dir_id G X).le.trans hXU) ≫
        F.subquotientProj hVU :=
  F.subquotientProj_comp_subquotientMap (𝟙 G) hYX hVU _ _

/-- Uniqueness of the canonical comparison morphism `F.subquotientIncl`. -/
lemma subquotientIncl_unique (F : NoetherianForm.{w} C) {G : C} {Y X V U : F.Sub G}
    (hYX : F.NormalTo Y X) (hVU : F.NormalTo V U) (hYV : Y ≤ V) (hXU : X ≤ U)
    {v : F.subquotient hYX ⟶ F.subquotient hVU}
    (hv : F.subquotientProj hYX ≫ v =
      F.embLift (𝟙 G) hYX.isConormal hVU.isConormal ((F.dir_id G X).le.trans hXU) ≫
        F.subquotientProj hVU) :
    v = F.subquotientIncl hYX hVU hYV hXU :=
  F.subquotientMap_unique (𝟙 G) hYX hVU _ _ hv

/-- Direct-image zigzag formula for a canonical comparison morphism between subquotients. -/
lemma dir_subquotientIncl (F : NoetherianForm.{w} C) {G : C} {Y X V U : F.Sub G}
    (hYX : F.NormalTo Y X) (hVU : F.NormalTo V U) (hYV : Y ≤ V) (hXU : X ≤ U)
    (S : F.Sub (F.subquotient hYX)) :
    F.dir (F.subquotientIncl hYX hVU hYV hXU) S =
      F.dir (F.subquotientProj hVU)
        (F.inv (F.emb hVU.isConormal)
          (F.dir (F.emb hYX.isConormal) (F.inv (F.subquotientProj hYX) S))) := by
  rw [F.subquotientIncl_def, F.dir_subquotientMap, F.dir_id]

/-- Inverse-image zigzag formula for a canonical comparison morphism between subquotients. -/
lemma inv_subquotientIncl (F : NoetherianForm.{w} C) {G : C} {Y X V U : F.Sub G}
    (hYX : F.NormalTo Y X) (hVU : F.NormalTo V U) (hYV : Y ≤ V) (hXU : X ≤ U)
    (T : F.Sub (F.subquotient hVU)) :
    F.inv (F.subquotientIncl hYX hVU hYV hXU) T =
      F.dir (F.subquotientProj hYX)
        (F.inv (F.emb hYX.isConormal)
          (F.dir (F.emb hVU.isConormal) (F.inv (F.subquotientProj hVU) T))) := by
  rw [F.subquotientIncl_def, F.inv_subquotientMap, F.inv_id]

/-- Reflexivity of canonical subquotient comparison morphisms. -/
@[simp]
lemma subquotientIncl_refl (F : NoetherianForm.{w} C) {G : C} {Y X : F.Sub G}
    (hYX : F.NormalTo Y X) :
    F.subquotientIncl hYX hYX le_rfl le_rfl = 𝟙 (F.subquotient hYX) :=
  F.subquotientMap_id hYX

/-- Composition of canonical subquotient comparison morphisms. -/
lemma subquotientIncl_comp (F : NoetherianForm.{w} C) {G : C} {Y X V U Z W : F.Sub G}
    (hYX : F.NormalTo Y X) (hVU : F.NormalTo V U) (hZW : F.NormalTo Z W)
    (hYV : Y ≤ V) (hXU : X ≤ U) (hVZ : V ≤ Z) (hUW : U ≤ W) :
    F.subquotientIncl hYX hVU hYV hXU ≫ F.subquotientIncl hVU hZW hVZ hUW =
      F.subquotientIncl hYX hZW (hYV.trans hVZ) (hXU.trans hUW) := by
  rw [F.subquotientIncl_def, F.subquotientIncl_def, F.subquotientIncl_def, F.subquotientMap_comp]
  simp only [Category.id_comp]

/-- Precomposing an induced subquotient morphism with a canonical comparison morphism yields the
induced subquotient morphism from the smaller subquotient. -/
lemma subquotientIncl_comp_subquotientMap (F : NoetherianForm.{w} C) {G H : C} (f : G ⟶ H)
    {Y X Y' X' : F.Sub G} {V U : F.Sub H}
    (hYX : F.NormalTo Y X) (hY'X' : F.NormalTo Y' X') (hVU : F.NormalTo V U)
    (hYY' : Y ≤ Y') (hXX' : X ≤ X') (hfY' : F.dir f Y' ≤ V) (hfX' : F.dir f X' ≤ U) :
    F.subquotientIncl hYX hY'X' hYY' hXX' ≫ F.subquotientMap f hY'X' hVU hfY' hfX' =
      F.subquotientMap f hYX hVU
        ((F.dir_mono f hYY').trans hfY') ((F.dir_mono f hXX').trans hfX') := by
  rw [F.subquotientIncl_def, F.subquotientMap_comp]
  simp only [Category.id_comp]

/-- Postcomposing an induced subquotient morphism with a canonical comparison morphism yields the
induced subquotient morphism into the larger subquotient. -/
lemma subquotientMap_comp_subquotientIncl (F : NoetherianForm.{w} C) {G H : C} (f : G ⟶ H)
    {Y X : F.Sub G} {V U V' U' : F.Sub H}
    (hYX : F.NormalTo Y X) (hVU : F.NormalTo V U) (hV'U' : F.NormalTo V' U')
    (hfY : F.dir f Y ≤ V) (hfX : F.dir f X ≤ U) (hVV' : V ≤ V') (hUU' : U ≤ U') :
    F.subquotientMap f hYX hVU hfY hfX ≫ F.subquotientIncl hVU hV'U' hVV' hUU' =
      F.subquotientMap f hYX hV'U' (hfY.trans hVV') (hfX.trans hUU') := by
  rw [F.subquotientIncl_def, F.subquotientMap_comp]
  simp only [Category.comp_id]

/-! ### Images, kernels, embeddings, projections, isomorphisms, and exactness -/

/-- The top endpoint `A` of `[B, A]` maps to `⊤` in `F.Sub (F.subquotient hBA)`. -/
@[simp]
lemma dir_subquotientProj_inv_emb_top (F : NoetherianForm.{w} C) {G : C} {B A : F.Sub G}
    (hBA : F.NormalTo B A) :
    F.dir (F.subquotientProj hBA) (F.inv (F.emb hBA.isConormal) A) = ⊤ := by
  have h := F.inv_im_eq_top (F.emb hBA.isConormal)
  rw [F.im_emb] at h
  rw [h, ← F.im_def, F.im_subquotientProj]

/-- The bottom endpoint `B` of `[B, A]` maps to `⊥` in `F.Sub (F.subquotient hBA)`. -/
@[simp]
lemma dir_subquotientProj_inv_emb_bot (F : NoetherianForm.{w} C) {G : C} {B A : F.Sub G}
    (hBA : F.NormalTo B A) :
    F.dir (F.subquotientProj hBA) (F.inv (F.emb hBA.isConormal) B) = ⊥ := by
  rw [← F.ker_subquotientProj hBA, F.dir_ker_eq_bot]

/-- Two intermediate subgroups in `[B, A]` have the same image in `F.Sub (F.subquotient hBA)` if
and only if they are equal. -/
lemma dir_subquotientProj_inv_emb_eq_iff (F : NoetherianForm.{w} C) {G : C} {B A : F.Sub G}
    (hBA : F.NormalTo B A) {T₁ T₂ : F.Sub G}
    (hBT₁ : B ≤ T₁) (hT₁A : T₁ ≤ A) (hBT₂ : B ≤ T₂) (hT₂A : T₂ ≤ A) :
    F.dir (F.subquotientProj hBA) (F.inv (F.emb hBA.isConormal) T₁) =
      F.dir (F.subquotientProj hBA) (F.inv (F.emb hBA.isConormal) T₂) ↔ T₁ = T₂ := by
  constructor
  · intro h
    have h' := congrArg (fun S ↦ F.dir (F.emb hBA.isConormal) (F.inv (F.subquotientProj hBA) S)) h
    rwa [F.dir_emb_inv_subquotientProj_dir_subquotientProj_inv_emb hBA hBT₁ hT₁A,
      F.dir_emb_inv_subquotientProj_dir_subquotientProj_inv_emb hBA hBT₂ hT₂A] at h'
  · rintro rfl
    rfl

/-- Image of an induced subquotient morphism expressed via the canonical interval representative
`F.dir f X ⊔ V` in `[V, U]`. -/
lemma im_subquotientMap (F : NoetherianForm.{w} C) {G H : C} (f : G ⟶ H)
    {Y X : F.Sub G} {V U : F.Sub H}
    (hYX : F.NormalTo Y X) (hVU : F.NormalTo V U)
    (hfY : F.dir f Y ≤ V) (hfX : F.dir f X ≤ U) :
    F.im (F.subquotientMap f hYX hVU hfY hfX) =
      F.dir (F.subquotientProj hVU) (F.inv (F.emb hVU.isConormal) (F.dir f X ⊔ V)) := by
  calc
    F.im (F.subquotientMap f hYX hVU hfY hfX)
        = F.dir (F.subquotientProj hVU)
            (F.inv (F.emb hVU.isConormal)
              (F.dir f (F.dir (F.emb hYX.isConormal) (F.inv (F.subquotientProj hYX) ⊤)))) := by
      rw [F.im_def, F.dir_subquotientMap]
    _ = F.dir (F.subquotientProj hVU) (F.inv (F.emb hVU.isConormal) (F.dir f X)) := by
      rw [F.inv_top, ← F.im_def, F.im_emb]
    _ = F.dir (F.subquotientProj hVU) (F.inv (F.emb hVU.isConormal) (F.dir f X)) ⊔
          F.dir (F.subquotientProj hVU) (F.inv (F.emb hVU.isConormal) V) := by
      rw [F.dir_subquotientProj_inv_emb_bot hVU, sup_bot_eq]
    _ = F.dir (F.subquotientProj hVU)
          (F.inv (F.emb hVU.isConormal) (F.dir f X) ⊔ F.inv (F.emb hVU.isConormal) V) := by
      rw [F.dir_sup]
    _ = F.dir (F.subquotientProj hVU) (F.inv (F.emb hVU.isConormal) (F.dir f X ⊔ V)) := by
      rw [F.inv_sup_of_sup_le hVU.isConormal (F.isEmbeddingOf_emb hVU.isConormal)
        (sup_le hfX hVU.le)]

/-- Kernel of an induced subquotient morphism expressed via the canonical interval representative
`F.inv f V ⊓ X` in `[Y, X]`. -/
lemma ker_subquotientMap (F : NoetherianForm.{w} C) {G H : C} (f : G ⟶ H)
    {Y X : F.Sub G} {V U : F.Sub H}
    (hYX : F.NormalTo Y X) (hVU : F.NormalTo V U)
    (hfY : F.dir f Y ≤ V) (hfX : F.dir f X ≤ U) :
    F.ker (F.subquotientMap f hYX hVU hfY hfX) =
      F.dir (F.subquotientProj hYX) (F.inv (F.emb hYX.isConormal) (F.inv f V ⊓ X)) := by
  calc
    F.ker (F.subquotientMap f hYX hVU hfY hfX)
        = F.dir (F.subquotientProj hYX)
            (F.inv (F.emb hYX.isConormal)
              (F.inv f (F.dir (F.emb hVU.isConormal) (F.inv (F.subquotientProj hVU) ⊥)))) := by
      rw [F.ker_def, F.inv_subquotientMap]
    _ = F.dir (F.subquotientProj hYX) (F.inv (F.emb hYX.isConormal) (F.inv f V)) := by
      rw [← F.ker_def, F.ker_subquotientProj, F.dir_inv_emb_of_le hVU.isConormal hVU.le]
    _ = F.dir (F.subquotientProj hYX)
          (F.inv (F.emb hYX.isConormal)
            (F.dir (F.emb hYX.isConormal) (F.inv (F.emb hYX.isConormal) (F.inv f V)))) := by
      rw [F.inv_dir_inv]
    _ = F.dir (F.subquotientProj hYX) (F.inv (F.emb hYX.isConormal) (F.inv f V ⊓ X)) := by
      rw [F.dir_inv_emb]

/-- Image of a canonical subquotient comparison morphism. -/
lemma im_subquotientIncl (F : NoetherianForm.{w} C) {G : C} {Y X V U : F.Sub G}
    (hYX : F.NormalTo Y X) (hVU : F.NormalTo V U) (hYV : Y ≤ V) (hXU : X ≤ U) :
    F.im (F.subquotientIncl hYX hVU hYV hXU) =
      F.dir (F.subquotientProj hVU) (F.inv (F.emb hVU.isConormal) (X ⊔ V)) := by
  rw [F.subquotientIncl_def, F.im_subquotientMap, F.dir_id]

/-- Kernel of a canonical subquotient comparison morphism. -/
lemma ker_subquotientIncl (F : NoetherianForm.{w} C) {G : C} {Y X V U : F.Sub G}
    (hYX : F.NormalTo Y X) (hVU : F.NormalTo V U) (hYV : Y ≤ V) (hXU : X ≤ U) :
    F.ker (F.subquotientIncl hYX hVU hYV hXU) =
      F.dir (F.subquotientProj hYX) (F.inv (F.emb hYX.isConormal) (V ⊓ X)) := by
  rw [F.subquotientIncl_def, F.ker_subquotientMap, F.inv_id]

/-- An induced subquotient morphism `X / Y ⟶ U / V` is a zero morphism if and only if
`F.dir f X ≤ V`. -/
lemma isZeroHom_subquotientMap_iff (F : NoetherianForm.{w} C) {G H : C} (f : G ⟶ H)
    {Y X : F.Sub G} {V U : F.Sub H}
    (hYX : F.NormalTo Y X) (hVU : F.NormalTo V U)
    (hfY : F.dir f Y ≤ V) (hfX : F.dir f X ≤ U) :
    F.IsZeroHom (F.subquotientMap f hYX hVU hfY hfX) ↔ F.dir f X ≤ V := by
  rw [F.isZeroHom_iff_im_eq_bot, F.im_subquotientMap, ← F.dir_subquotientProj_inv_emb_bot hVU,
    F.dir_subquotientProj_inv_emb_eq_iff hVU le_sup_right (sup_le hfX hVU.le) le_rfl hVU.le,
    sup_eq_right]

/-- A canonical comparison morphism `X / Y ⟶ U / V` is a zero morphism if and only if `X ≤ V`. -/
lemma isZeroHom_subquotientIncl_iff (F : NoetherianForm.{w} C) {G : C} {Y X V U : F.Sub G}
    (hYX : F.NormalTo Y X) (hVU : F.NormalTo V U) (hYV : Y ≤ V) (hXU : X ≤ U) :
    F.IsZeroHom (F.subquotientIncl hYX hVU hYV hXU) ↔ X ≤ V := by
  rw [F.subquotientIncl_def, F.isZeroHom_subquotientMap_iff, F.dir_id]

/-- An induced subquotient morphism `X / Y ⟶ U / V` is a projection if and only if
`F.dir f X ⊔ V = U`. -/
lemma isProjection_subquotientMap_iff (F : NoetherianForm.{w} C) {G H : C} (f : G ⟶ H)
    {Y X : F.Sub G} {V U : F.Sub H}
    (hYX : F.NormalTo Y X) (hVU : F.NormalTo V U)
    (hfY : F.dir f Y ≤ V) (hfX : F.dir f X ≤ U) :
    F.IsProjection (F.subquotientMap f hYX hVU hfY hfX) ↔ F.dir f X ⊔ V = U := by
  rw [F.isProjection_iff_im_eq_top, F.im_subquotientMap, ← F.dir_subquotientProj_inv_emb_top hVU,
    F.dir_subquotientProj_inv_emb_eq_iff hVU le_sup_right (sup_le hfX hVU.le) hVU.le le_rfl]

/-- An induced subquotient morphism `X / Y ⟶ U / V` is an embedding if and only if
`F.inv f V ⊓ X = Y`. -/
lemma isEmbedding_subquotientMap_iff (F : NoetherianForm.{w} C) {G H : C} (f : G ⟶ H)
    {Y X : F.Sub G} {V U : F.Sub H}
    (hYX : F.NormalTo Y X) (hVU : F.NormalTo V U)
    (hfY : F.dir f Y ≤ V) (hfX : F.dir f X ≤ U) :
    F.IsEmbedding (F.subquotientMap f hYX hVU hfY hfX) ↔ F.inv f V ⊓ X = Y := by
  rw [F.isEmbedding_iff_ker_eq_bot, F.ker_subquotientMap, ← F.dir_subquotientProj_inv_emb_bot hYX,
    F.dir_subquotientProj_inv_emb_eq_iff hYX
      (le_inf ((F.gc f Y V).mp hfY) hYX.le) inf_le_right le_rfl hYX.le]

/-- An induced subquotient morphism `X / Y ⟶ U / V` is an isomorphism if and only if
`F.inv f V ⊓ X = Y` and `F.dir f X ⊔ V = U`. -/
lemma isIso_subquotientMap_iff (F : NoetherianForm.{w} C) {G H : C} (f : G ⟶ H)
    {Y X : F.Sub G} {V U : F.Sub H}
    (hYX : F.NormalTo Y X) (hVU : F.NormalTo V U)
    (hfY : F.dir f Y ≤ V) (hfX : F.dir f X ≤ U) :
    IsIso (F.subquotientMap f hYX hVU hfY hfX) ↔ F.inv f V ⊓ X = Y ∧ F.dir f X ⊔ V = U := by
  rw [F.isIso_iff_isEmbedding_and_isProjection, F.isEmbedding_subquotientMap_iff,
    F.isProjection_subquotientMap_iff]

/-- A canonical comparison morphism `X / Y ⟶ U / V` is a projection if and only if `X ⊔ V = U`. -/
lemma isProjection_subquotientIncl_iff (F : NoetherianForm.{w} C) {G : C} {Y X V U : F.Sub G}
    (hYX : F.NormalTo Y X) (hVU : F.NormalTo V U) (hYV : Y ≤ V) (hXU : X ≤ U) :
    F.IsProjection (F.subquotientIncl hYX hVU hYV hXU) ↔ X ⊔ V = U := by
  rw [F.subquotientIncl_def, F.isProjection_subquotientMap_iff, F.dir_id]

/-- A canonical comparison morphism `X / Y ⟶ U / V` is an embedding if and only if `V ⊓ X = Y`. -/
lemma isEmbedding_subquotientIncl_iff (F : NoetherianForm.{w} C) {G : C} {Y X V U : F.Sub G}
    (hYX : F.NormalTo Y X) (hVU : F.NormalTo V U) (hYV : Y ≤ V) (hXU : X ≤ U) :
    F.IsEmbedding (F.subquotientIncl hYX hVU hYV hXU) ↔ V ⊓ X = Y := by
  rw [F.subquotientIncl_def, F.isEmbedding_subquotientMap_iff, F.inv_id]

/-- A canonical comparison morphism `X / Y ⟶ U / V` is an isomorphism if and only if
`V ⊓ X = Y` and `X ⊔ V = U`. -/
lemma isIso_subquotientIncl_iff (F : NoetherianForm.{w} C) {G : C} {Y X V U : F.Sub G}
    (hYX : F.NormalTo Y X) (hVU : F.NormalTo V U) (hYV : Y ≤ V) (hXU : X ≤ U) :
    IsIso (F.subquotientIncl hYX hVU hYV hXU) ↔ V ⊓ X = Y ∧ X ⊔ V = U := by
  rw [F.subquotientIncl_def, F.isIso_subquotientMap_iff, F.inv_id, F.dir_id]

/-- The bundled isomorphism `F.subquotient hYX ≅ F.subquotient hVU` induced by `f : G ⟶ H` when
`F.inv f V ⊓ X = Y` and `F.dir f X ⊔ V = U`. -/
@[expose]
noncomputable def subquotientIso (F : NoetherianForm.{w} C) {G H : C} (f : G ⟶ H)
    {Y X : F.Sub G} {V U : F.Sub H}
    (hYX : F.NormalTo Y X) (hVU : F.NormalTo V U)
    (hfY : F.dir f Y ≤ V) (hfX : F.dir f X ≤ U)
    (hker : F.inv f V ⊓ X = Y) (him : F.dir f X ⊔ V = U) :
    F.subquotient hYX ≅ F.subquotient hVU :=
  have : IsIso (F.subquotientMap f hYX hVU hfY hfX) :=
    (F.isIso_subquotientMap_iff f hYX hVU hfY hfX).mpr ⟨hker, him⟩
  asIso (F.subquotientMap f hYX hVU hfY hfX)

@[simp]
lemma subquotientIso_hom (F : NoetherianForm.{w} C) {G H : C} (f : G ⟶ H)
    {Y X : F.Sub G} {V U : F.Sub H}
    (hYX : F.NormalTo Y X) (hVU : F.NormalTo V U)
    (hfY : F.dir f Y ≤ V) (hfX : F.dir f X ≤ U)
    (hker : F.inv f V ⊓ X = Y) (him : F.dir f X ⊔ V = U) :
    (F.subquotientIso f hYX hVU hfY hfX hker him).hom =
      F.subquotientMap f hYX hVU hfY hfX :=
  rfl

/-- The canonical isomorphism `F.subquotient hYX ≅ F.subquotient hVU` between subquotients of the
same object whose defining pairs satisfy `Y = V` and `X = U`. -/
@[expose]
noncomputable def subquotientInclIso (F : NoetherianForm.{w} C) {G : C} {Y X V U : F.Sub G}
    (hYX : F.NormalTo Y X) (hVU : F.NormalTo V U) (hYV : Y = V) (hXU : X = U) :
    F.subquotient hYX ≅ F.subquotient hVU where
  hom := F.subquotientIncl hYX hVU hYV.le hXU.le
  inv := F.subquotientIncl hVU hYX hYV.symm.le hXU.symm.le
  hom_inv_id := by
    rw [F.subquotientIncl_comp, F.subquotientIncl_refl]
  inv_hom_id := by
    rw [F.subquotientIncl_comp, F.subquotientIncl_refl]

@[simp]
lemma subquotientInclIso_hom (F : NoetherianForm.{w} C) {G : C} {Y X V U : F.Sub G}
    (hYX : F.NormalTo Y X) (hVU : F.NormalTo V U) (hYV : Y = V) (hXU : X = U) :
    (F.subquotientInclIso hYX hVU hYV hXU).hom = F.subquotientIncl hYX hVU hYV.le hXU.le :=
  rfl

@[simp]
lemma subquotientInclIso_inv (F : NoetherianForm.{w} C) {G : C} {Y X V U : F.Sub G}
    (hYX : F.NormalTo Y X) (hVU : F.NormalTo V U) (hYV : Y = V) (hXU : X = U) :
    (F.subquotientInclIso hYX hVU hYV hXU).inv =
      F.subquotientIncl hVU hYX hYV.symm.le hXU.symm.le :=
  rfl

/-- Exactness criterion for a composable pair of induced subquotient morphisms: the sequence
`U / V ⟶ W / X ⟶ Y / Z` induced by `f : G ⟶ H` and `g : H ⟶ I` is exact at `W / X` if and only
if `F.dir f U ⊔ X = F.inv g Z ⊓ W` in `F.Sub H`. -/
lemma exact_subquotientMap_iff (F : NoetherianForm.{w} C) {G H I : C} (f : G ⟶ H) (g : H ⟶ I)
    {V U : F.Sub G} {X W : F.Sub H} {Z Y : F.Sub I}
    (hVU : F.NormalTo V U) (hXW : F.NormalTo X W) (hZY : F.NormalTo Z Y)
    (hfV : F.dir f V ≤ X) (hfU : F.dir f U ≤ W)
    (hgX : F.dir g X ≤ Z) (hgW : F.dir g W ≤ Y) :
    F.Exact (F.subquotientMap f hVU hXW hfV hfU) (F.subquotientMap g hXW hZY hgX hgW) ↔
      F.dir f U ⊔ X = F.inv g Z ⊓ W := by
  rw [F.exact_iff, F.im_subquotientMap, F.ker_subquotientMap,
    F.dir_subquotientProj_inv_emb_eq_iff hXW
      le_sup_right (sup_le hfU hXW.le) (le_inf ((F.gc g X Z).mp hgX) hXW.le) inf_le_right]

/-- Exactness criterion for an induced subquotient morphism followed by a canonical comparison
morphism. -/
lemma exact_subquotientMap_subquotientIncl_iff (F : NoetherianForm.{w} C) {G H : C} (f : G ⟶ H)
    {V U : F.Sub G} {X W Z Y : F.Sub H}
    (hVU : F.NormalTo V U) (hXW : F.NormalTo X W) (hZY : F.NormalTo Z Y)
    (hfV : F.dir f V ≤ X) (hfU : F.dir f U ≤ W) (hXZ : X ≤ Z) (hWY : W ≤ Y) :
    F.Exact (F.subquotientMap f hVU hXW hfV hfU) (F.subquotientIncl hXW hZY hXZ hWY) ↔
      F.dir f U ⊔ X = Z ⊓ W := by
  rw [F.subquotientIncl_def, F.exact_subquotientMap_iff, F.inv_id]

/-- Exactness criterion for a canonical comparison morphism followed by an induced subquotient
morphism. -/
lemma exact_subquotientIncl_subquotientMap_iff (F : NoetherianForm.{w} C) {H I : C} (g : H ⟶ I)
    {V U X W : F.Sub H} {Z Y : F.Sub I}
    (hVU : F.NormalTo V U) (hXW : F.NormalTo X W) (hZY : F.NormalTo Z Y)
    (hVX : V ≤ X) (hUW : U ≤ W) (hgX : F.dir g X ≤ Z) (hgW : F.dir g W ≤ Y) :
    F.Exact (F.subquotientIncl hVU hXW hVX hUW) (F.subquotientMap g hXW hZY hgX hgW) ↔
      U ⊔ X = F.inv g Z ⊓ W := by
  rw [F.subquotientIncl_def, F.exact_subquotientMap_iff, F.dir_id]

/-- Exactness criterion for a composable pair of canonical comparison morphisms between
subquotients of the same object. -/
lemma exact_subquotientIncl_iff (F : NoetherianForm.{w} C) {G : C} {V U X W Z Y : F.Sub G}
    (hVU : F.NormalTo V U) (hXW : F.NormalTo X W) (hZY : F.NormalTo Z Y)
    (hVX : V ≤ X) (hUW : U ≤ W) (hXZ : X ≤ Z) (hWY : W ≤ Y) :
    F.Exact (F.subquotientIncl hVU hXW hVX hUW) (F.subquotientIncl hXW hZY hXZ hWY) ↔
      U ⊔ X = Z ⊓ W := by
  rw [F.subquotientIncl_def, F.subquotientIncl_def, F.exact_subquotientMap_iff, F.dir_id, F.inv_id]

end CategoryTheory.NoetherianForm
