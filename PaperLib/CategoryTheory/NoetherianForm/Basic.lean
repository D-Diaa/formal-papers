module

public import Mathlib.CategoryTheory.Opposites
public import Mathlib.Order.GaloisConnection.Basic

/-!
# Noetherian Forms and Self-Dual Subgroup Forms

This module formalizes the foundational axioms of Goswami--Janelidze Noetherian forms, a
self-dual axiomatic context for non-abelian group-like structures encompassing semi-abelian
categories (such as groups, rings, loops, and Lie algebras) and Grandis exact categories.

A `CategoryTheory.SubgroupForm` equips a category `C` with a bounded lattice `Sub G` of abstract
subgroups for each object `G : C` and a functorial assignment of Galois connections
`(dir f, inv f)` to each morphism `f : G ⟶ H`. A `CategoryTheory.NoetherianForm` adds four
self-dual axioms: the direct/inverse image identities `dir_inv` and `inv_dir`, existence of
universal embeddings for conormal subgroups and universal projections for normal subgroups,
isomorphism factorization of every morphism through its image and kernel, and closure of normal
subgroups under binary joins and of conormal subgroups under binary meets.

## Main declarations

- `CategoryTheory.SubgroupForm`: functorial assignment of bounded lattices and Galois connections
  `(dir f, inv f)` on a category `C`, together with `SubgroupForm.instLattice` and
  `SubgroupForm.instBoundedOrder`.
- `CategoryTheory.SubgroupForm.im`, `CategoryTheory.SubgroupForm.ker`,
  `CategoryTheory.SubgroupForm.IsZeroHom`, `CategoryTheory.SubgroupForm.IsTrivial`: images,
  kernels, zero morphisms, and trivial objects, with functoriality and characterization APIs.
- `CategoryTheory.SubgroupForm.IsNormal`, `CategoryTheory.SubgroupForm.IsConormal`,
  `CategoryTheory.SubgroupForm.IsEmbeddingOf`, `CategoryTheory.SubgroupForm.IsProjectionOf`,
  `CategoryTheory.SubgroupForm.IsEmbedding`, `CategoryTheory.SubgroupForm.IsProjection`,
  `CategoryTheory.SubgroupForm.Exact`: normality, conormality, universal embeddings and
  projections, exact pairs, and isomorphism invariance / uniqueness (`IsEmbeddingOf.iso`,
  `IsProjectionOf.iso`).
- `CategoryTheory.SubgroupForm.op`: functorial duality sending a subgroup form on `C` to the
  opposite category `Cᵒᵖ` with order-dual subgroup lattices and swapped `dir`/`inv`.
- `CategoryTheory.NoetherianForm`, `CategoryTheory.NoetherianForm.op`,
  `CategoryTheory.NoetherianForm.mkOfSomeFactorization`: the five self-dual axioms of a
  Noetherian form, strict self-duality on `Cᵒᵖ`, and a constructor deducing universal
  factorization from the existence of one factorization.

## References

- A. Goswami and Z. Janelidze, *Duality in non-abelian algebra IV. Duality for groups and a
  universal isomorphism theorem*, Adv. Math. 349 (2019), 781--812.
- A. Goswami, *Salamander lemma for non-abelian group-like structures*, J. Algebra Appl. 19 (2)
  (2020), 2050022.
-/

@[expose] public section

namespace CategoryTheory

open Opposite

universe w v u

/-- A subgroup form on a category `C` assigns to each object `G : C` a bounded lattice `Sub G` of
abstract subgroups and to each morphism `f : G ⟶ H` a Galois connection `(dir f, inv f)` between
`Sub G` and `Sub H` functorially in `f`. -/
structure SubgroupForm (C : Type u) [Category.{v} C] where
  /-- The type of abstract subgroups of an object `G : C`. -/
  Sub : C → Type w
  /-- The lattice structure on `Sub G` for each `G : C`. -/
  instLattice : ∀ G : C, Lattice (Sub G)
  /-- The bounded order structure on `Sub G` for each `G : C`. -/
  instBoundedOrder : ∀ G : C, BoundedOrder (Sub G)
  /-- Direct image of subgroups along a morphism `f : G ⟶ H`. -/
  dir : ∀ {G H : C}, (G ⟶ H) → Sub G → Sub H
  /-- Inverse image of subgroups along a morphism `f : G ⟶ H`. -/
  inv : ∀ {G H : C}, (G ⟶ H) → Sub H → Sub G
  /-- For every morphism `f : G ⟶ H`, `(dir f, inv f)` is a Galois connection. -/
  gc : ∀ {G H : C} (f : G ⟶ H), GaloisConnection (dir f) (inv f)
  /-- Direct image along an identity morphism is the identity. -/
  dir_id : ∀ (G : C) (S : Sub G), dir (𝟙 G) S = S
  /-- Direct image is covariant with respect to morphism composition. -/
  dir_comp : ∀ {G H I : C} (f : G ⟶ H) (g : H ⟶ I) (S : Sub G),
    dir (f ≫ g) S = dir g (dir f S)

attribute [instance] SubgroupForm.instLattice SubgroupForm.instBoundedOrder
attribute [simp] SubgroupForm.dir_id SubgroupForm.dir_comp

namespace SubgroupForm

variable {C : Type u} [Category.{v} C] (F : SubgroupForm.{w} C)

/-! ### Basic Galois-connection and functoriality laws -/

@[simp]
lemma inv_id (G : C) (S : F.Sub G) : F.inv (𝟙 G) S = S := by
  have h : GaloisConnection (F.dir (𝟙 G)) (id : F.Sub G → F.Sub G) := by
    intro A B
    simp [F.dir_id]
  exact (F.gc (𝟙 G)).u_unique h (fun _ ↦ rfl)

@[simp]
lemma inv_comp {G H I : C} (f : G ⟶ H) (g : H ⟶ I) (T : F.Sub I) :
    F.inv (f ≫ g) T = F.inv f (F.inv g T) := by
  have h : GaloisConnection (F.dir (f ≫ g)) (F.inv f ∘ F.inv g) := by
    have hcomp := (F.gc f).compose (F.gc g)
    intro A B
    simpa only [F.dir_comp, Function.comp_apply] using hcomp A B
  exact (F.gc (f ≫ g)).u_unique h (fun _ ↦ rfl)

/-- Direct image along a morphism is monotone. -/
lemma dir_mono {G H : C} (f : G ⟶ H) : Monotone (F.dir f) :=
  (F.gc f).monotone_l

/-- Inverse image along a morphism is monotone. -/
lemma inv_mono {G H : C} (f : G ⟶ H) : Monotone (F.inv f) :=
  (F.gc f).monotone_u

@[simp]
lemma dir_bot {G H : C} (f : G ⟶ H) : F.dir f ⊥ = ⊥ :=
  (F.gc f).l_bot

@[simp]
lemma inv_top {G H : C} (f : G ⟶ H) : F.inv f ⊤ = ⊤ :=
  (F.gc f).u_top

/-- Direct image preserves binary joins of subgroups. -/
@[simp]
lemma dir_sup {G H : C} (f : G ⟶ H) (A B : F.Sub G) :
    F.dir f (A ⊔ B) = F.dir f A ⊔ F.dir f B :=
  (F.gc f).l_sup

/-- Inverse image preserves binary meets of subgroups. -/
@[simp]
lemma inv_inf {G H : C} (f : G ⟶ H) (A B : F.Sub H) :
    F.inv f (A ⊓ B) = F.inv f A ⊓ F.inv f B :=
  (F.gc f).u_inf

/-- Unit inequality of the Galois connection `(dir f, inv f)`. -/
lemma le_inv_dir {G H : C} (f : G ⟶ H) (A : F.Sub G) : A ≤ F.inv f (F.dir f A) :=
  (F.gc f).le_u_l A

/-- Counit inequality of the Galois connection `(dir f, inv f)`. -/
lemma dir_inv_le {G H : C} (f : G ⟶ H) (B : F.Sub H) : F.dir f (F.inv f B) ≤ B :=
  (F.gc f).l_u_le B

/-- Direct image of an inverse image is idempotent under direct image. -/
@[simp]
lemma dir_inv_dir {G H : C} (f : G ⟶ H) (A : F.Sub G) :
    F.dir f (F.inv f (F.dir f A)) = F.dir f A :=
  (F.gc f).l_u_l_eq_l A

/-- Inverse image of a direct image is idempotent under inverse image. -/
@[simp]
lemma inv_dir_inv {G H : C} (f : G ⟶ H) (B : F.Sub H) :
    F.inv f (F.dir f (F.inv f B)) = F.inv f B :=
  (F.gc f).u_l_u_eq_u B

/-! ### Images and kernels -/

/-- The image of a morphism `f : G ⟶ H`, defined as `F.dir f ⊤`. -/
def im {G H : C} (f : G ⟶ H) : F.Sub H :=
  F.dir f ⊤

/-- The kernel of a morphism `f : G ⟶ H`, defined as `F.inv f ⊥`. -/
def ker {G H : C} (f : G ⟶ H) : F.Sub G :=
  F.inv f ⊥

/-- Definitional unfolding of `SubgroupForm.im`. -/
lemma im_def {G H : C} (f : G ⟶ H) : F.im f = F.dir f ⊤ := rfl

/-- Definitional unfolding of `SubgroupForm.ker`. -/
lemma ker_def {G H : C} (f : G ⟶ H) : F.ker f = F.inv f ⊥ := rfl

/-- The image of an identity morphism is `⊤`. -/
lemma im_id (G : C) : F.im (𝟙 G) = ⊤ :=
  F.dir_id G ⊤

/-- The kernel of an identity morphism is `⊥`. -/
lemma ker_id (G : C) : F.ker (𝟙 G) = ⊥ :=
  F.inv_id G ⊥

/-- The image of a composite is the direct image of the first image. -/
lemma im_comp {G H I : C} (f : G ⟶ H) (g : H ⟶ I) : F.im (f ≫ g) = F.dir g (F.im f) :=
  F.dir_comp f g ⊤

/-- The kernel of a composite is the inverse image of the second kernel. -/
lemma ker_comp {G H I : C} (f : G ⟶ H) (g : H ⟶ I) : F.ker (f ≫ g) = F.inv f (F.ker g) :=
  F.inv_comp f g ⊥

/-- Every direct image along `f` is contained in `F.im f`. -/
lemma dir_le_im {G H : C} (f : G ⟶ H) (A : F.Sub G) : F.dir f A ≤ F.im f :=
  F.dir_mono f le_top

/-- The kernel of `f` is contained in every inverse image along `f`. -/
lemma ker_le_inv {G H : C} (f : G ⟶ H) (B : F.Sub H) : F.ker f ≤ F.inv f B :=
  F.inv_mono f bot_le

@[simp]
lemma dir_ker_eq_bot {G H : C} (f : G ⟶ H) : F.dir f (F.ker f) = ⊥ :=
  le_bot_iff.mp (F.dir_inv_le f ⊥)

@[simp]
lemma inv_im_eq_top {G H : C} (f : G ⟶ H) : F.inv f (F.im f) = ⊤ :=
  top_le_iff.mp (F.le_inv_dir f ⊤)

/-! ### Zero morphisms and trivial objects -/

/-- A morphism `f : G ⟶ H` is a zero morphism when its kernel is `⊤`. -/
def IsZeroHom {G H : C} (f : G ⟶ H) : Prop :=
  F.ker f = ⊤

/-- Definitional characterization of `SubgroupForm.IsZeroHom`. -/
lemma isZeroHom_iff {G H : C} (f : G ⟶ H) : F.IsZeroHom f ↔ F.ker f = ⊤ :=
  Iff.rfl

/-- A morphism is a zero morphism if and only if its image is `⊥`. -/
lemma isZeroHom_iff_im_eq_bot {G H : C} (f : G ⟶ H) : F.IsZeroHom f ↔ F.im f = ⊥ := by
  rw [isZeroHom_iff, ker_def, im_def, ← top_le_iff, ← le_bot_iff, F.gc f]

/-- A zero morphism has kernel `⊤`. -/
lemma IsZeroHom.ker_eq_top {F : SubgroupForm.{w} C} {G H : C} {f : G ⟶ H} (hf : F.IsZeroHom f) :
    F.ker f = ⊤ :=
  hf

/-- A zero morphism has image `⊥`. -/
lemma IsZeroHom.im_eq_bot {F : SubgroupForm.{w} C} {G H : C} {f : G ⟶ H} (hf : F.IsZeroHom f) :
    F.im f = ⊥ :=
  (F.isZeroHom_iff_im_eq_bot f).mp hf

/-- Precomposing a zero morphism with any morphism yields a zero morphism. -/
lemma IsZeroHom.comp_left {F : SubgroupForm.{w} C} {G H I : C} (f : G ⟶ H) {g : H ⟶ I}
    (hg : F.IsZeroHom g) : F.IsZeroHom (f ≫ g) := by
  rw [isZeroHom_iff, ker_comp, hg.ker_eq_top, inv_top]

/-- Postcomposing a zero morphism with any morphism yields a zero morphism. -/
lemma IsZeroHom.comp_right {F : SubgroupForm.{w} C} {G H I : C} {f : G ⟶ H} (hf : F.IsZeroHom f)
    (g : H ⟶ I) : F.IsZeroHom (f ≫ g) := by
  rw [isZeroHom_iff_im_eq_bot, im_comp, hf.im_eq_bot, dir_bot]

/-- A composite `f ≫ g` is a zero morphism if and only if `F.im f ≤ F.ker g`. -/
lemma isZeroHom_comp_iff_im_le_ker {G H I : C} (f : G ⟶ H) (g : H ⟶ I) :
    F.IsZeroHom (f ≫ g) ↔ F.im f ≤ F.ker g := by
  rw [isZeroHom_iff_im_eq_bot, im_comp, ← le_bot_iff, F.gc g, ker_def]

/-- An object `G : C` is trivial when its subgroup lattice has `⊥ = ⊤`. -/
def IsTrivial (G : C) : Prop :=
  (⊥ : F.Sub G) = ⊤

/-- Definitional characterization of `SubgroupForm.IsTrivial`. -/
lemma isTrivial_iff (G : C) : F.IsTrivial G ↔ (⊥ : F.Sub G) = ⊤ :=
  Iff.rfl

/-- The subgroup lattice of a trivial object is a subsingleton. -/
lemma IsTrivial.subsingleton {F : SubgroupForm.{w} C} {G : C} (hG : F.IsTrivial G) :
    Subsingleton (F.Sub G) :=
  subsingleton_of_bot_eq_top hG

/-- Every morphism out of a trivial object is a zero morphism. -/
lemma IsTrivial.isZeroHom_from {F : SubgroupForm.{w} C} {G H : C} (hG : F.IsTrivial G)
    (f : G ⟶ H) : F.IsZeroHom f := by
  have : Subsingleton (F.Sub G) := hG.subsingleton
  exact Subsingleton.elim _ _

/-- Every morphism into a trivial object is a zero morphism. -/
lemma IsTrivial.isZeroHom_to {F : SubgroupForm.{w} C} {G H : C} (hH : F.IsTrivial H)
    (f : G ⟶ H) : F.IsZeroHom f := by
  rw [isZeroHom_iff_im_eq_bot]
  have : Subsingleton (F.Sub H) := hH.subsingleton
  exact Subsingleton.elim _ _

/-- Every morphism out of a trivial object has image `⊥`. -/
lemma IsTrivial.im_from {F : SubgroupForm.{w} C} {G H : C} (hG : F.IsTrivial G) (f : G ⟶ H) :
    F.im f = ⊥ :=
  (F.isZeroHom_iff_im_eq_bot f).mp (hG.isZeroHom_from f)

/-- Every morphism into a trivial object has kernel `⊤`. -/
lemma IsTrivial.ker_to {F : SubgroupForm.{w} C} {G H : C} (hH : F.IsTrivial H) (f : G ⟶ H) :
    F.ker f = ⊤ :=
  hH.isZeroHom_to f

/-! ### Normal and conormal subgroups -/

/-- A subgroup `S : F.Sub G` is normal if it is the kernel of some morphism out of `G`. -/
def IsNormal {G : C} (S : F.Sub G) : Prop :=
  ∃ (H : C) (f : G ⟶ H), S = F.ker f

/-- A subgroup `S : F.Sub G` is conormal if it is the image of some morphism into `G`. -/
def IsConormal {G : C} (S : F.Sub G) : Prop :=
  ∃ (E : C) (f : E ⟶ G), S = F.im f

/-- Characterization of normality as being a kernel. -/
lemma isNormal_iff {G : C} (S : F.Sub G) :
    F.IsNormal S ↔ ∃ (H : C) (f : G ⟶ H), S = F.ker f :=
  Iff.rfl

/-- Characterization of conormality as being an image. -/
lemma isConormal_iff {G : C} (S : F.Sub G) :
    F.IsConormal S ↔ ∃ (E : C) (f : E ⟶ G), S = F.im f :=
  Iff.rfl

/-- Every kernel is a normal subgroup. -/
lemma isNormal_ker {G H : C} (f : G ⟶ H) : F.IsNormal (F.ker f) :=
  ⟨H, f, rfl⟩

/-- Every image is a conormal subgroup. -/
lemma isConormal_im {G H : C} (f : G ⟶ H) : F.IsConormal (F.im f) :=
  ⟨G, f, rfl⟩

/-- The bottom subgroup `⊥` is normal (as the kernel of `𝟙 G`). -/
@[simp]
lemma isNormal_bot (G : C) : F.IsNormal (⊥ : F.Sub G) :=
  ⟨G, 𝟙 G, (F.ker_id G).symm⟩

/-- The top subgroup `⊤` is conormal (as the image of `𝟙 G`). -/
@[simp]
lemma isConormal_top (G : C) : F.IsConormal (⊤ : F.Sub G) :=
  ⟨G, 𝟙 G, (F.im_id G).symm⟩

/-- Inverse images of normal subgroups are normal. -/
lemma isNormal_inv {G H : C} (f : G ⟶ H) {S : F.Sub H} (hS : F.IsNormal S) :
    F.IsNormal (F.inv f S) := by
  rcases hS with ⟨I, g, rfl⟩
  exact ⟨I, f ≫ g, (F.ker_comp f g).symm⟩

/-- Direct images of conormal subgroups are conormal. -/
lemma isConormal_dir {G H : C} (f : G ⟶ H) {S : F.Sub G} (hS : F.IsConormal S) :
    F.IsConormal (F.dir f S) := by
  rcases hS with ⟨E, e, rfl⟩
  exact ⟨E, e ≫ f, (F.im_comp e f).symm⟩

/-! ### Embeddings, projections, and exactness -/

/-- A morphism `ι : E ⟶ G` is an embedding of `S : F.Sub G` if `F.im ι ≤ S` and every morphism
`f : U ⟶ G` with `F.im f ≤ S` factors uniquely through `ι`. -/
def IsEmbeddingOf {E G : C} (ι : E ⟶ G) (S : F.Sub G) : Prop :=
  F.im ι ≤ S ∧ ∀ {U : C} (f : U ⟶ G), F.im f ≤ S → ∃! u : U ⟶ E, u ≫ ι = f

/-- A morphism `π : G ⟶ Q` is a projection of `S : F.Sub G` if `S ≤ F.ker π` and every morphism
`g : G ⟶ V` with `S ≤ F.ker g` factors uniquely through `π`. -/
def IsProjectionOf {G Q : C} (π : G ⟶ Q) (S : F.Sub G) : Prop :=
  S ≤ F.ker π ∧ ∀ {V : C} (g : G ⟶ V), S ≤ F.ker g → ∃! v : Q ⟶ V, π ≫ v = g

/-- Definitional characterization of `SubgroupForm.IsEmbeddingOf`. -/
lemma isEmbeddingOf_iff {E G : C} (ι : E ⟶ G) (S : F.Sub G) :
    F.IsEmbeddingOf ι S ↔
      F.im ι ≤ S ∧ ∀ {U : C} (f : U ⟶ G), F.im f ≤ S → ∃! u : U ⟶ E, u ≫ ι = f :=
  Iff.rfl

/-- Definitional characterization of `SubgroupForm.IsProjectionOf`. -/
lemma isProjectionOf_iff {G Q : C} (π : G ⟶ Q) (S : F.Sub G) :
    F.IsProjectionOf π S ↔
      S ≤ F.ker π ∧ ∀ {V : C} (g : G ⟶ V), S ≤ F.ker g → ∃! v : Q ⟶ V, π ≫ v = g :=
  Iff.rfl

/-- An embedding of `S` has image contained in `S`. -/
lemma IsEmbeddingOf.im_le {F : SubgroupForm.{w} C} {E G : C} {ι : E ⟶ G} {S : F.Sub G}
    (hι : F.IsEmbeddingOf ι S) : F.im ι ≤ S :=
  hι.1

/-- Universal property of an embedding of `S`. -/
lemma IsEmbeddingOf.existsUnique {F : SubgroupForm.{w} C} {E G U : C} {ι : E ⟶ G} {S : F.Sub G}
    (hι : F.IsEmbeddingOf ι S) (f : U ⟶ G) (hf : F.im f ≤ S) :
    ∃! u : U ⟶ E, u ≫ ι = f :=
  hι.2 f hf

/-- A projection of `S` has kernel containing `S`. -/
lemma IsProjectionOf.le_ker {F : SubgroupForm.{w} C} {G Q : C} {π : G ⟶ Q} {S : F.Sub G}
    (hπ : F.IsProjectionOf π S) : S ≤ F.ker π :=
  hπ.1

/-- Universal property of a projection of `S`. -/
lemma IsProjectionOf.existsUnique {F : SubgroupForm.{w} C} {G Q V : C} {π : G ⟶ Q} {S : F.Sub G}
    (hπ : F.IsProjectionOf π S) (g : G ⟶ V) (hg : S ≤ F.ker g) :
    ∃! v : Q ⟶ V, π ≫ v = g :=
  hπ.2 g hg

/-- A morphism `ι : E ⟶ G` is an embedding if it is an embedding of some conormal subgroup of
`G`. -/
def IsEmbedding {E G : C} (ι : E ⟶ G) : Prop :=
  ∃ S, F.IsConormal S ∧ F.IsEmbeddingOf ι S

/-- A morphism `π : G ⟶ Q` is a projection if it is a projection of some normal subgroup of
`G`. -/
def IsProjection {G Q : C} (π : G ⟶ Q) : Prop :=
  ∃ S, F.IsNormal S ∧ F.IsProjectionOf π S

/-- Definitional characterization of `SubgroupForm.IsEmbedding`. -/
lemma isEmbedding_iff {E G : C} (ι : E ⟶ G) :
    F.IsEmbedding ι ↔ ∃ S, F.IsConormal S ∧ F.IsEmbeddingOf ι S :=
  Iff.rfl

/-- Definitional characterization of `SubgroupForm.IsProjection`. -/
lemma isProjection_iff {G Q : C} (π : G ⟶ Q) :
    F.IsProjection π ↔ ∃ S, F.IsNormal S ∧ F.IsProjectionOf π S :=
  Iff.rfl

/-- An embedding of a conormal subgroup is an embedding. -/
lemma IsEmbeddingOf.isEmbedding {F : SubgroupForm.{w} C} {E G : C} {ι : E ⟶ G} {S : F.Sub G}
    (hι : F.IsEmbeddingOf ι S) (hS : F.IsConormal S) : F.IsEmbedding ι :=
  ⟨S, hS, hι⟩

/-- A projection of a normal subgroup is a projection. -/
lemma IsProjectionOf.isProjection {F : SubgroupForm.{w} C} {G Q : C} {π : G ⟶ Q} {S : F.Sub G}
    (hπ : F.IsProjectionOf π S) (hS : F.IsNormal S) : F.IsProjection π :=
  ⟨S, hS, hπ⟩

/-- A composable pair `(f, g)` is exact when `F.im f = F.ker g`. -/
def Exact {G H I : C} (f : G ⟶ H) (g : H ⟶ I) : Prop :=
  F.im f = F.ker g

/-- Definitional characterization of `SubgroupForm.Exact`. -/
lemma exact_iff {G H I : C} (f : G ⟶ H) (g : H ⟶ I) :
    F.Exact f g ↔ F.im f = F.ker g :=
  Iff.rfl

/-- An exact pair `(f, g)` satisfies `F.im f = F.ker g`. -/
lemma Exact.im_eq_ker {F : SubgroupForm.{w} C} {G H I : C} {f : G ⟶ H} {g : H ⟶ I}
    (h : F.Exact f g) : F.im f = F.ker g :=
  h

/-- The composite of an exact pair is a zero morphism. -/
lemma Exact.isZeroHom_comp {F : SubgroupForm.{w} C} {G H I : C} {f : G ⟶ H} {g : H ⟶ I}
    (h : F.Exact f g) : F.IsZeroHom (f ≫ g) :=
  (F.isZeroHom_comp_iff_im_le_ker f g).mpr h.im_eq_ker.le

/-! ### Isomorphism invariance and uniqueness of embeddings and projections -/

private lemma inv_eq_dir_inv_of_isIso {G H : C} (f : G ⟶ H) [IsIso f] (B : F.Sub H) :
    F.inv f B = F.dir (CategoryTheory.inv f) B := by
  have h : GaloisConnection (F.dir f) (F.dir (CategoryTheory.inv f)) := by
    intro A C
    constructor
    · intro hle
      calc
        A = F.dir (f ≫ CategoryTheory.inv f) A := by rw [IsIso.hom_inv_id, F.dir_id]
        _ = F.dir (CategoryTheory.inv f) (F.dir f A) := F.dir_comp f (CategoryTheory.inv f) A
        _ ≤ F.dir (CategoryTheory.inv f) C := F.dir_mono _ hle
    · intro hle
      calc
        F.dir f A ≤ F.dir f (F.dir (CategoryTheory.inv f) C) := F.dir_mono f hle
        _ = F.dir (CategoryTheory.inv f ≫ f) C := (F.dir_comp (CategoryTheory.inv f) f C).symm
        _ = C := by rw [IsIso.inv_hom_id, F.dir_id]
  exact (F.gc f).u_unique h (fun _ ↦ rfl)

@[simp]
lemma dir_inv_of_isIso {G H : C} (f : G ⟶ H) [IsIso f] (B : F.Sub H) :
    F.dir f (F.inv f B) = B := by
  rw [F.inv_eq_dir_inv_of_isIso f B, ← F.dir_comp, IsIso.inv_hom_id, F.dir_id]

@[simp]
lemma inv_dir_of_isIso {G H : C} (f : G ⟶ H) [IsIso f] (A : F.Sub G) :
    F.inv f (F.dir f A) = A := by
  rw [F.inv_eq_dir_inv_of_isIso f (F.dir f A), ← F.dir_comp, IsIso.hom_inv_id, F.dir_id]

@[simp]
lemma im_of_isIso {G H : C} (f : G ⟶ H) [IsIso f] : F.im f = ⊤ := by
  rw [im_def, ← F.inv_top f, F.dir_inv_of_isIso]

@[simp]
lemma ker_of_isIso {G H : C} (f : G ⟶ H) [IsIso f] : F.ker f = ⊥ := by
  rw [ker_def, ← F.dir_bot f, F.inv_dir_of_isIso]

@[simp]
lemma dir_iso_hom_inv {G H : C} (e : G ≅ H) (A : F.Sub G) :
    F.dir e.inv (F.dir e.hom A) = A := by
  rw [← F.dir_comp, e.hom_inv_id, F.dir_id]

@[simp]
lemma dir_iso_inv_hom {G H : C} (e : G ≅ H) (B : F.Sub H) :
    F.dir e.hom (F.dir e.inv B) = B := by
  rw [← F.dir_comp, e.inv_hom_id, F.dir_id]

@[simp]
lemma inv_iso_hom_inv {G H : C} (e : G ≅ H) (A : F.Sub G) :
    F.inv e.hom (F.inv e.inv A) = A := by
  rw [← F.inv_comp, e.hom_inv_id, F.inv_id]

@[simp]
lemma inv_iso_inv_hom {G H : C} (e : G ≅ H) (B : F.Sub H) :
    F.inv e.inv (F.inv e.hom B) = B := by
  rw [← F.inv_comp, e.inv_hom_id, F.inv_id]

/-- Triviality is preserved under isomorphisms. -/
lemma IsTrivial.of_iso {F : SubgroupForm.{w} C} {G H : C} (hG : F.IsTrivial G) (e : G ≅ H) :
    F.IsTrivial H := by
  rw [isTrivial_iff, ← F.dir_bot e.hom, hG, ← im_def, F.im_of_isIso]

/-- Direct image along an isomorphism preserves normality. -/
lemma isNormal_of_iso {G H : C} (e : G ≅ H) {S : F.Sub G} (hS : F.IsNormal S) :
    F.IsNormal (F.dir e.hom S) := by
  have h : F.dir e.hom S = F.inv e.inv S := by
    rw [F.inv_eq_dir_inv_of_isIso e.inv S]
    simp
  rw [h]
  exact F.isNormal_inv e.inv hS

/-- Inverse image along an isomorphism preserves conormality. -/
lemma isConormal_of_iso {G H : C} (e : G ≅ H) {S : F.Sub H} (hS : F.IsConormal S) :
    F.IsConormal (F.inv e.hom S) := by
  rw [F.inv_eq_dir_inv_of_isIso e.hom S]
  exact F.isConormal_dir (CategoryTheory.inv e.hom) hS

/-- Every isomorphism is an embedding of `⊤`. -/
lemma isEmbeddingOf_of_isIso {E G : C} (f : E ⟶ G) [IsIso f] :
    F.IsEmbeddingOf f ⊤ := by
  refine ⟨le_top, fun {U} g _ ↦ ⟨g ≫ CategoryTheory.inv f, by simp, fun u hu ↦ ?_⟩⟩
  calc
    u = u ≫ f ≫ CategoryTheory.inv f := by simp
    _ = (u ≫ f) ≫ CategoryTheory.inv f := (Category.assoc u f (CategoryTheory.inv f)).symm
    _ = g ≫ CategoryTheory.inv f := by rw [hu]

/-- Every isomorphism is a projection of `⊥`. -/
lemma isProjectionOf_of_isIso {G Q : C} (f : G ⟶ Q) [IsIso f] :
    F.IsProjectionOf f ⊥ := by
  refine ⟨bot_le, fun {V} g _ ↦ ⟨CategoryTheory.inv f ≫ g, by simp, fun v hv ↦ ?_⟩⟩
  calc
    v = (CategoryTheory.inv f ≫ f) ≫ v := by simp
    _ = CategoryTheory.inv f ≫ f ≫ v := Category.assoc (CategoryTheory.inv f) f v
    _ = CategoryTheory.inv f ≫ g := by rw [hv]

/-- Any two embeddings of the same subgroup `S : F.Sub G` have canonically isomorphic domains. -/
noncomputable def IsEmbeddingOf.iso {F : SubgroupForm.{w} C} {E₁ E₂ G : C} {ι₁ : E₁ ⟶ G}
    {ι₂ : E₂ ⟶ G} {S : F.Sub G} (h₁ : F.IsEmbeddingOf ι₁ S) (h₂ : F.IsEmbeddingOf ι₂ S) :
    E₁ ≅ E₂ := by
  classical
  have h12 := h₂.2 ι₁ h₁.1
  have h21 := h₁.2 ι₂ h₂.1
  let hom : E₁ ⟶ E₂ := h12.choose
  let inv : E₂ ⟶ E₁ := h21.choose
  have hhom : hom ≫ ι₂ = ι₁ := h12.choose_spec.1
  have hinv : inv ≫ ι₁ = ι₂ := h21.choose_spec.1
  refine ⟨hom, inv, ?_, ?_⟩
  · have hcomp : (hom ≫ inv) ≫ ι₁ = ι₁ := by rw [Category.assoc, hinv, hhom]
    exact (h₁.2 ι₁ h₁.1).unique hcomp (Category.id_comp ι₁)
  · have hcomp : (inv ≫ hom) ≫ ι₂ = ι₂ := by rw [Category.assoc, hhom, hinv]
    exact (h₂.2 ι₂ h₂.1).unique hcomp (Category.id_comp ι₂)

/-- The canonical isomorphism between two embeddings of `S` commutes with the embeddings. -/
@[simp]
lemma IsEmbeddingOf.iso_hom_comp {F : SubgroupForm.{w} C} {E₁ E₂ G : C} {ι₁ : E₁ ⟶ G}
    {ι₂ : E₂ ⟶ G} {S : F.Sub G} (h₁ : F.IsEmbeddingOf ι₁ S) (h₂ : F.IsEmbeddingOf ι₂ S) :
    (h₁.iso h₂).hom ≫ ι₂ = ι₁ := by
  classical
  exact (h₂.2 ι₁ h₁.1).choose_spec.1

/-- The inverse of the canonical isomorphism between two embeddings of `S` commutes with them. -/
@[simp]
lemma IsEmbeddingOf.iso_inv_comp {F : SubgroupForm.{w} C} {E₁ E₂ G : C} {ι₁ : E₁ ⟶ G}
    {ι₂ : E₂ ⟶ G} {S : F.Sub G} (h₁ : F.IsEmbeddingOf ι₁ S) (h₂ : F.IsEmbeddingOf ι₂ S) :
    (h₁.iso h₂).inv ≫ ι₁ = ι₂ := by
  classical
  exact (h₁.2 ι₂ h₂.1).choose_spec.1

/-- Any two projections of the same subgroup `S : F.Sub G` have canonically isomorphic
codomains. -/
noncomputable def IsProjectionOf.iso {F : SubgroupForm.{w} C} {G Q₁ Q₂ : C} {π₁ : G ⟶ Q₁}
    {π₂ : G ⟶ Q₂} {S : F.Sub G} (h₁ : F.IsProjectionOf π₁ S) (h₂ : F.IsProjectionOf π₂ S) :
    Q₁ ≅ Q₂ := by
  classical
  have h12 := h₁.2 π₂ h₂.1
  have h21 := h₂.2 π₁ h₁.1
  let hom : Q₁ ⟶ Q₂ := h12.choose
  let inv : Q₂ ⟶ Q₁ := h21.choose
  have hhom : π₁ ≫ hom = π₂ := h12.choose_spec.1
  have hinv : π₂ ≫ inv = π₁ := h21.choose_spec.1
  refine ⟨hom, inv, ?_, ?_⟩
  · have hcomp : π₁ ≫ (hom ≫ inv) = π₁ := by rw [← Category.assoc, hhom, hinv]
    exact (h₁.2 π₁ h₁.1).unique hcomp (Category.comp_id π₁)
  · have hcomp : π₂ ≫ (inv ≫ hom) = π₂ := by rw [← Category.assoc, hinv, hhom]
    exact (h₂.2 π₂ h₂.1).unique hcomp (Category.comp_id π₂)

/-- The canonical isomorphism between two projections of `S` commutes with the projections. -/
@[simp]
lemma IsProjectionOf.comp_iso_hom {F : SubgroupForm.{w} C} {G Q₁ Q₂ : C} {π₁ : G ⟶ Q₁}
    {π₂ : G ⟶ Q₂} {S : F.Sub G} (h₁ : F.IsProjectionOf π₁ S) (h₂ : F.IsProjectionOf π₂ S) :
    π₁ ≫ (h₁.iso h₂).hom = π₂ := by
  classical
  exact (h₁.2 π₂ h₂.1).choose_spec.1

/-- The inverse of the canonical isomorphism between two projections of `S` commutes with them. -/
@[simp]
lemma IsProjectionOf.comp_iso_inv {F : SubgroupForm.{w} C} {G Q₁ Q₂ : C} {π₁ : G ⟶ Q₁}
    {π₂ : G ⟶ Q₂} {S : F.Sub G} (h₁ : F.IsProjectionOf π₁ S) (h₂ : F.IsProjectionOf π₂ S) :
    π₂ ≫ (h₁.iso h₂).inv = π₁ := by
  classical
  exact (h₂.2 π₁ h₁.1).choose_spec.1

/-- Precomposing an embedding of `S` with an isomorphism yields an embedding of `S`. -/
lemma IsEmbeddingOf.comp_iso {F : SubgroupForm.{w} C} {E E' G : C} {ι : E ⟶ G} {S : F.Sub G}
    (hι : F.IsEmbeddingOf ι S) (e : E' ≅ E) : F.IsEmbeddingOf (e.hom ≫ ι) S := by
  refine ⟨?_, fun {U} f hf ↦ ?_⟩
  · rw [F.im_comp, F.im_of_isIso, ← F.im_def]
    exact hι.1
  · obtain ⟨u, hu, huniq⟩ := hι.2 f hf
    refine ⟨u ≫ e.inv, ?_, fun u' hu' ↦ ?_⟩
    · dsimp only
      rw [Category.assoc, e.inv_hom_id_assoc, hu]
    · have h1 : u' ≫ e.hom = u :=
        huniq (u' ≫ e.hom) (by dsimp only at hu' ⊢; rw [Category.assoc, hu'])
      calc
        u' = u' ≫ e.hom ≫ e.inv := by simp
        _ = (u' ≫ e.hom) ≫ e.inv := (Category.assoc u' e.hom e.inv).symm
        _ = u ≫ e.inv := by rw [h1]

/-- Postcomposing a projection of `S` with an isomorphism yields a projection of `S`. -/
lemma IsProjectionOf.iso_comp {F : SubgroupForm.{w} C} {G Q Q' : C} {π : G ⟶ Q} {S : F.Sub G}
    (hπ : F.IsProjectionOf π S) (e : Q ≅ Q') : F.IsProjectionOf (π ≫ e.hom) S := by
  refine ⟨?_, fun {V} g hg ↦ ?_⟩
  · rw [F.ker_comp, F.ker_of_isIso, ← F.ker_def]
    exact hπ.1
  · obtain ⟨v, hv, huniq⟩ := hπ.2 g hg
    refine ⟨e.inv ≫ v, ?_, fun v' hv' ↦ ?_⟩
    · dsimp only
      rw [Category.assoc, e.hom_inv_id_assoc, hv]
    · have h1 : e.hom ≫ v' = v :=
        huniq (e.hom ≫ v') (by dsimp only at hv' ⊢; rw [← Category.assoc, hv'])
      calc
        v' = (e.inv ≫ e.hom) ≫ v' := by simp
        _ = e.inv ≫ e.hom ≫ v' := Category.assoc e.inv e.hom v'
        _ = e.inv ≫ v := by rw [h1]

/-! ### Functorial duality on `Cᵒᵖ` -/

/-- The dual subgroup form on `Cᵒᵖ`, obtained by taking order-dual subgroup lattices `(F.Sub G)ᵒᵈ`
and swapping direct and inverse images. -/
def op : SubgroupForm.{w} Cᵒᵖ where
  Sub X := (F.Sub X.unop)ᵒᵈ
  instLattice X := inferInstance
  instBoundedOrder X := inferInstance
  dir f S := OrderDual.toDual (F.inv f.unop (OrderDual.ofDual S))
  inv f T := OrderDual.toDual (F.dir f.unop (OrderDual.ofDual T))
  gc f A B := by
    change OrderDual.ofDual B ≤ F.inv f.unop (OrderDual.ofDual A) ↔
      F.dir f.unop (OrderDual.ofDual B) ≤ OrderDual.ofDual A
    exact (F.gc f.unop (OrderDual.ofDual B) (OrderDual.ofDual A)).symm
  dir_id X S := by
    change OrderDual.toDual (F.inv (𝟙 X.unop) (OrderDual.ofDual S)) = S
    rw [F.inv_id, OrderDual.toDual_ofDual]
  dir_comp f g S := by
    change OrderDual.toDual (F.inv (g.unop ≫ f.unop) (OrderDual.ofDual S)) =
      OrderDual.toDual (F.inv g.unop (F.inv f.unop (OrderDual.ofDual S)))
    rw [F.inv_comp]

/-- Direct image in `F.op` is the order dual of inverse image in `F`. -/
@[simp]
lemma op_dir {X Y : Cᵒᵖ} (f : X ⟶ Y) (S : F.op.Sub X) :
    F.op.dir f S = OrderDual.toDual (F.inv f.unop (OrderDual.ofDual S)) :=
  rfl

/-- Inverse image in `F.op` is the order dual of direct image in `F`. -/
@[simp]
lemma op_inv {X Y : Cᵒᵖ} (f : X ⟶ Y) (T : F.op.Sub Y) :
    F.op.inv f T = OrderDual.toDual (F.dir f.unop (OrderDual.ofDual T)) :=
  rfl

/-- Images in `F.op` correspond to kernels in `F`. -/
@[simp]
lemma op_im {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    F.op.im f = OrderDual.toDual (F.ker f.unop) :=
  rfl

/-- Kernels in `F.op` correspond to images in `F`. -/
@[simp]
lemma op_ker {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    F.op.ker f = OrderDual.toDual (F.im f.unop) :=
  rfl

/-- Normal subgroups in `F.op` correspond to conormal subgroups in `F`. -/
@[simp]
lemma op_isNormal_iff {X : Cᵒᵖ} (S : F.op.Sub X) :
    F.op.IsNormal S ↔ F.IsConormal (OrderDual.ofDual S) := by
  constructor
  · rintro ⟨Y, f, h⟩
    refine ⟨Y.unop, f.unop, ?_⟩
    exact congrArg OrderDual.ofDual h
  · rintro ⟨E, f, h⟩
    refine ⟨Opposite.op E, f.op, ?_⟩
    exact congrArg OrderDual.toDual h

/-- Conormal subgroups in `F.op` correspond to normal subgroups in `F`. -/
@[simp]
lemma op_isConormal_iff {X : Cᵒᵖ} (S : F.op.Sub X) :
    F.op.IsConormal S ↔ F.IsNormal (OrderDual.ofDual S) := by
  constructor
  · rintro ⟨Y, f, h⟩
    refine ⟨Y.unop, f.unop, ?_⟩
    exact congrArg OrderDual.ofDual h
  · rintro ⟨H, f, h⟩
    refine ⟨Opposite.op H, f.op, ?_⟩
    exact congrArg OrderDual.toDual h

/-- Embeddings of `S` in `F.op` correspond to projections of `OrderDual.ofDual S` in `F`. -/
@[simp]
lemma op_isEmbeddingOf_iff {E G : Cᵒᵖ} (ι : E ⟶ G) (S : F.op.Sub G) :
    F.op.IsEmbeddingOf ι S ↔ F.IsProjectionOf ι.unop (OrderDual.ofDual S) := by
  constructor
  · rintro ⟨hle, hfac⟩
    refine ⟨hle, fun {V} g hg ↦ ?_⟩
    obtain ⟨u, hu, huniq⟩ := hfac g.op hg
    refine ⟨u.unop, congrArg Quiver.Hom.unop hu, fun v hv ↦ ?_⟩
    have hv' : v.op ≫ ι = g.op := by
      apply Quiver.Hom.unop_inj
      simpa using hv
    exact congrArg Quiver.Hom.unop (huniq v.op hv')
  · rintro ⟨hle, hfac⟩
    refine ⟨hle, fun {U} f hf ↦ ?_⟩
    obtain ⟨v, hv, huniq⟩ := hfac f.unop hf
    refine ⟨v.op, ?_, fun u hu ↦ ?_⟩
    · apply Quiver.Hom.unop_inj
      simpa using hv
    · have hu' : ι.unop ≫ u.unop = f.unop := congrArg Quiver.Hom.unop hu
      exact Quiver.Hom.unop_inj (huniq u.unop hu')

/-- Projections of `S` in `F.op` correspond to embeddings of `OrderDual.ofDual S` in `F`. -/
@[simp]
lemma op_isProjectionOf_iff {G Q : Cᵒᵖ} (π : G ⟶ Q) (S : F.op.Sub G) :
    F.op.IsProjectionOf π S ↔ F.IsEmbeddingOf π.unop (OrderDual.ofDual S) := by
  constructor
  · rintro ⟨hle, hfac⟩
    refine ⟨hle, fun {U} f hf ↦ ?_⟩
    obtain ⟨v, hv, huniq⟩ := hfac f.op hf
    refine ⟨v.unop, congrArg Quiver.Hom.unop hv, fun u hu ↦ ?_⟩
    have hu' : π ≫ u.op = f.op := by
      apply Quiver.Hom.unop_inj
      simpa using hu
    exact congrArg Quiver.Hom.unop (huniq u.op hu')
  · rintro ⟨hle, hfac⟩
    refine ⟨hle, fun {V} g hg ↦ ?_⟩
    obtain ⟨u, hu, huniq⟩ := hfac g.unop hg
    refine ⟨u.op, ?_, fun v hv ↦ ?_⟩
    · apply Quiver.Hom.unop_inj
      simpa using hu
    · have hv' : v.unop ≫ π.unop = g.unop := congrArg Quiver.Hom.unop hv
      exact Quiver.Hom.unop_inj (huniq v.unop hv')

/-- Embeddings in `F.op` correspond to projections in `F`. -/
@[simp]
lemma op_isEmbedding_iff {E G : Cᵒᵖ} (ι : E ⟶ G) :
    F.op.IsEmbedding ι ↔ F.IsProjection ι.unop := by
  constructor
  · rintro ⟨S, hS, hι⟩
    exact ⟨OrderDual.ofDual S, (F.op_isConormal_iff S).mp hS,
      (F.op_isEmbeddingOf_iff ι S).mp hι⟩
  · rintro ⟨S, hS, hι⟩
    exact ⟨OrderDual.toDual S, (F.op_isConormal_iff (OrderDual.toDual S)).mpr hS,
      (F.op_isEmbeddingOf_iff ι (OrderDual.toDual S)).mpr hι⟩

/-- Projections in `F.op` correspond to embeddings in `F`. -/
@[simp]
lemma op_isProjection_iff {G Q : Cᵒᵖ} (π : G ⟶ Q) :
    F.op.IsProjection π ↔ F.IsEmbedding π.unop := by
  constructor
  · rintro ⟨S, hS, hπ⟩
    exact ⟨OrderDual.ofDual S, (F.op_isNormal_iff S).mp hS,
      (F.op_isProjectionOf_iff π S).mp hπ⟩
  · rintro ⟨S, hS, hπ⟩
    exact ⟨OrderDual.toDual S, (F.op_isNormal_iff (OrderDual.toDual S)).mpr hS,
      (F.op_isProjectionOf_iff π (OrderDual.toDual S)).mpr hπ⟩

/-- Zero morphisms are self-dual under `SubgroupForm.op`. -/
@[simp]
lemma op_isZeroHom_iff {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    F.op.IsZeroHom f ↔ F.IsZeroHom f.unop := by
  rw [isZeroHom_iff, op_ker, F.isZeroHom_iff_im_eq_bot f.unop]
  exact ⟨fun h ↦ congrArg OrderDual.ofDual h, fun h ↦ congrArg OrderDual.toDual h⟩

/-- Trivial objects are self-dual under `SubgroupForm.op`. -/
@[simp]
lemma op_isTrivial_iff (X : Cᵒᵖ) :
    F.op.IsTrivial X ↔ F.IsTrivial X.unop := by
  rw [isTrivial_iff, isTrivial_iff]
  constructor
  · intro h
    exact (congrArg OrderDual.ofDual h).symm
  · intro h
    exact congrArg OrderDual.toDual h.symm

/-- Exact pairs in `F.op` correspond to reversed exact pairs in `F`. -/
@[simp]
lemma op_exact_iff {X Y Z : Cᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    F.op.Exact f g ↔ F.Exact g.unop f.unop := by
  rw [exact_iff, exact_iff, op_im, op_ker]
  constructor
  · intro h
    exact (congrArg OrderDual.ofDual h).symm
  · intro h
    exact congrArg OrderDual.toDual h.symm

end SubgroupForm

/-- A Noetherian form on a category `C` in the sense of Goswami--Janelidze is a `SubgroupForm`
satisfying four additional self-dual axioms: direct/inverse image identities, existence of
embeddings of conormal subgroups and projections of normal subgroups, isomorphism factorization
through image and kernel, and closure of normal subgroups under binary joins and of conormal
subgroups under binary meets. -/
structure NoetherianForm (C : Type u) [Category.{v} C] extends SubgroupForm.{w} C where
  /-- Direct image of an inverse image is the meet with the image. -/
  dir_inv : ∀ {G H : C} (f : G ⟶ H) (B : Sub H),
    toSubgroupForm.dir f (toSubgroupForm.inv f B) = B ⊓ toSubgroupForm.im f
  /-- Inverse image of a direct image is the join with the kernel. -/
  inv_dir : ∀ {G H : C} (f : G ⟶ H) (A : Sub G),
    toSubgroupForm.inv f (toSubgroupForm.dir f A) = A ⊔ toSubgroupForm.ker f
  /-- Every conormal subgroup admits a universal embedding. -/
  exists_embedding : ∀ {G : C} {S : Sub G}, toSubgroupForm.IsConormal S →
    ∃ (E : C) (ι : E ⟶ G), toSubgroupForm.IsEmbeddingOf ι S
  /-- Every normal subgroup admits a universal projection. -/
  exists_projection : ∀ {G : C} {S : Sub G}, toSubgroupForm.IsNormal S →
    ∃ (Q : C) (π : G ⟶ Q), toSubgroupForm.IsProjectionOf π S
  /-- Every morphism factors through any projection of its kernel and embedding of its image via
  an isomorphism. -/
  exists_factorization : ∀ {G H : C} (f : G ⟶ H) {E Q : C} (ι : E ⟶ H) (π : G ⟶ Q),
    toSubgroupForm.IsEmbeddingOf ι (toSubgroupForm.im f) →
    toSubgroupForm.IsProjectionOf π (toSubgroupForm.ker f) →
    ∃ h : Q ≅ E, π ≫ h.hom ≫ ι = f
  /-- The binary join of two normal subgroups is normal. -/
  isNormal_sup : ∀ {G : C} {A B : Sub G},
    toSubgroupForm.IsNormal A → toSubgroupForm.IsNormal B → toSubgroupForm.IsNormal (A ⊔ B)
  /-- The binary meet of two conormal subgroups is conormal. -/
  isConormal_inf : ∀ {G : C} {A B : Sub G},
    toSubgroupForm.IsConormal A → toSubgroupForm.IsConormal B → toSubgroupForm.IsConormal (A ⊓ B)

namespace NoetherianForm

variable {C : Type u} [Category.{v} C]

/-- The dual Noetherian form on `Cᵒᵖ`, witnessing strict self-duality of the five Goswami--Janelidze
axioms. -/
def op (F : NoetherianForm.{w} C) : NoetherianForm.{w} Cᵒᵖ where
  toSubgroupForm := F.toSubgroupForm.op
  dir_inv f B := by
    rw [SubgroupForm.op_dir, SubgroupForm.op_inv, SubgroupForm.op_im, OrderDual.ofDual_toDual]
    exact congrArg OrderDual.toDual (F.inv_dir f.unop (OrderDual.ofDual B))
  inv_dir f A := by
    rw [SubgroupForm.op_inv, SubgroupForm.op_dir, SubgroupForm.op_ker, OrderDual.ofDual_toDual]
    exact congrArg OrderDual.toDual (F.dir_inv f.unop (OrderDual.ofDual A))
  exists_embedding {X} {S} hS := by
    have hS' : F.IsNormal (OrderDual.ofDual S) := (F.toSubgroupForm.op_isConormal_iff S).mp hS
    obtain ⟨Q, π, hπ⟩ := F.exists_projection hS'
    refine ⟨Opposite.op Q, π.op, ?_⟩
    exact (F.toSubgroupForm.op_isEmbeddingOf_iff π.op S).mpr hπ
  exists_projection {X} {S} hS := by
    have hS' : F.IsConormal (OrderDual.ofDual S) := (F.toSubgroupForm.op_isNormal_iff S).mp hS
    obtain ⟨E, ι, hι⟩ := F.exists_embedding hS'
    refine ⟨Opposite.op E, ι.op, ?_⟩
    exact (F.toSubgroupForm.op_isProjectionOf_iff ι.op S).mpr hι
  exists_factorization := by
    intro G H f E Q ι π hι hπ
    have hι' : F.IsProjectionOf ι.unop (F.ker f.unop) :=
      (F.toSubgroupForm.op_isEmbeddingOf_iff ι (F.toSubgroupForm.op.im f)).mp hι
    have hπ' : F.IsEmbeddingOf π.unop (F.im f.unop) :=
      (F.toSubgroupForm.op_isProjectionOf_iff π (F.toSubgroupForm.op.ker f)).mp hπ
    obtain ⟨h, hh⟩ := F.exists_factorization f.unop π.unop ι.unop hπ' hι'
    refine ⟨h.op, ?_⟩
    apply Quiver.Hom.unop_inj
    simpa [Category.assoc] using hh
  isNormal_sup := fun hA hB ↦ by
    rw [F.toSubgroupForm.op_isNormal_iff] at hA hB ⊢
    exact F.isConormal_inf hA hB
  isConormal_inf := fun hA hB ↦ by
    rw [F.toSubgroupForm.op_isConormal_iff] at hA hB ⊢
    exact F.isNormal_sup hA hB

/-- Constructor for a `NoetherianForm` requiring only the existence of *some* isomorphism
factorization for each morphism `f : G ⟶ H`; the universal `exists_factorization` field follows
from canonical uniqueness of embeddings and projections (`IsEmbeddingOf.iso` and
`IsProjectionOf.iso`). -/
def mkOfSomeFactorization (F : SubgroupForm.{w} C)
    (dir_inv : ∀ {G H : C} (f : G ⟶ H) (B : F.Sub H), F.dir f (F.inv f B) = B ⊓ F.im f)
    (inv_dir : ∀ {G H : C} (f : G ⟶ H) (A : F.Sub G), F.inv f (F.dir f A) = A ⊔ F.ker f)
    (exists_embedding : ∀ {G : C} {S : F.Sub G}, F.IsConormal S →
      ∃ (E : C) (ι : E ⟶ G), F.IsEmbeddingOf ι S)
    (exists_projection : ∀ {G : C} {S : F.Sub G}, F.IsNormal S →
      ∃ (Q : C) (π : G ⟶ Q), F.IsProjectionOf π S)
    (exists_some_factorization : ∀ {G H : C} (f : G ⟶ H),
      ∃ (E Q : C) (ι : E ⟶ H) (π : G ⟶ Q) (h : Q ≅ E),
        F.IsEmbeddingOf ι (F.im f) ∧ F.IsProjectionOf π (F.ker f) ∧ π ≫ h.hom ≫ ι = f)
    (isNormal_sup : ∀ {G : C} {A B : F.Sub G},
      F.IsNormal A → F.IsNormal B → F.IsNormal (A ⊔ B))
    (isConormal_inf : ∀ {G : C} {A B : F.Sub G},
      F.IsConormal A → F.IsConormal B → F.IsConormal (A ⊓ B)) :
    NoetherianForm.{w} C where
  toSubgroupForm := F
  dir_inv := dir_inv
  inv_dir := inv_dir
  exists_embedding := exists_embedding
  exists_projection := exists_projection
  exists_factorization := by
    intro G H f E Q ι π hι hπ
    obtain ⟨E₀, Q₀, ι₀, π₀, h₀, hι₀, hπ₀, hfac⟩ := exists_some_factorization f
    let eQ := hπ.iso hπ₀
    let eE := hι₀.iso hι
    refine ⟨eQ ≪≫ h₀ ≪≫ eE, ?_⟩
    calc
      π ≫ (eQ ≪≫ h₀ ≪≫ eE).hom ≫ ι
          = (π ≫ eQ.hom) ≫ h₀.hom ≫ (eE.hom ≫ ι) := by simp [Category.assoc]
      _ = π₀ ≫ h₀.hom ≫ ι₀ := by rw [hπ.comp_iso_hom hπ₀, hι₀.iso_hom_comp hι]
      _ = f := hfac
  isNormal_sup := isNormal_sup
  isConormal_inf := isConormal_inf

/-- The underlying subgroup form of `F.op` is `F.toSubgroupForm.op`. -/
@[simp]
lemma op_toSubgroupForm (F : NoetherianForm.{w} C) :
    F.op.toSubgroupForm = F.toSubgroupForm.op :=
  rfl

end NoetherianForm

end CategoryTheory
