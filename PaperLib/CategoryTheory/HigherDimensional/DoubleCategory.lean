module

public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete

/-!
# Strict Double Categories, Transpose Duality, and Canonical Models

This module develops strict double categories in the sense of Ehresmann, Grandis–Paré, and
Shulman, their underlying horizontal and vertical strict bicategories, transpose and horizontal
opposite dualities, and the commutative-square and binary-relation canonical models:

1. **Strict double categories and strict double functors**:
   `CategoryTheory.StrictDoubleCategory` equips a vertical category `D` with horizontal proarrows
   `Pro a b`, strict horizontal units `hId` and horizontal composition `hComp`, and 2-dimensional
   squares `Sq M u v M'` supporting vertical composition `vCompSq`, horizontal composition
   `hCompSq`, and the middle-four interchange law `interchange`, together with globular horizontal
   and vertical 2-cells (`GlobularHorSq`, `GlobularVerSq`) and `CategoryTheory.StrictDoubleFunctor`
   with identity and composition (`StrictDoubleFunctor.id`, `StrictDoubleFunctor.comp`).
2. **Horizontal and vertical strict bicategories, transpose duality, and canonical models**:
   - `CategoryTheory.HorBicat` equips any strict double category with `Bicategory` and
     `Bicategory.Strict` instances whose 1-morphisms are proarrows and whose 2-morphisms are
     globular horizontal squares, with functorial action
     `StrictDoubleFunctor.toHorStrictPseudofunctor`.
   - `CategoryTheory.TransposeDouble` exchanges vertical morphisms and proarrows, satisfies an
     involutive round-trip isomorphism (`TransposeDouble.doubleTransposeTo`,
     `TransposeDouble.doubleTransposeFrom`), and yields the vertical strict bicategory
     `CategoryTheory.VerBicat`, while `CategoryTheory.HorOpDouble` reverses horizontal proarrows.
   - `CategoryTheory.SquareDouble` builds the locally discrete strict double category of
     commutative squares in any category `C`, and `CategoryTheory.RelDouble` builds the locally
     thin strict double category of types, functions, and binary relations.

## Main declarations

- `CategoryTheory.StrictDoubleCategory`, `CategoryTheory.StrictDoubleCategory.GlobularHorSq`,
  `CategoryTheory.StrictDoubleCategory.GlobularVerSq`, `CategoryTheory.StrictDoubleFunctor`:
  strict double categories, globular 2-cells, and strict double functors.
- `CategoryTheory.HorBicat`, `CategoryTheory.StrictDoubleFunctor.toHorStrictPseudofunctor`,
  `CategoryTheory.TransposeDouble`, `CategoryTheory.VerBicat`,
  `CategoryTheory.StrictDoubleFunctor.toVerStrictPseudofunctor`, `CategoryTheory.HorOpDouble`:
  horizontal and vertical strict bicategories, transpose duality, and horizontal opposite duality.
- `CategoryTheory.SquareDouble`, `CategoryTheory.RelDouble`: commutative-square and relational
  strict double categories.
-/

@[expose] public section

namespace CategoryTheory

universe w w' v₁ v₁' v₂ v₂' u u'

/-- A strict double category on a type `D` of objects extends a vertical (tight) `Category`
structure on `D` (with vertical morphisms `u : a ⟶ b`, vertical identities `𝟙 a`, and vertical
composition `u ≫ v`) by a family `Pro a b` of horizontal proarrows `M : Pro a b` with strict
horizontal units `hId a` and associative, unital horizontal composition `hComp M N`, together with
squares `Sq M u v M'` equipped with vertical and horizontal identities and compositions satisfying
unitality, associativity, functoriality of `hIdSq`, preservation of vertical identities, and the
middle-four interchange law. -/
class StrictDoubleCategory (D : Type u) extends Category.{v₁} D where
  /-- Type of horizontal proarrows `M : a ↛ b` from `a` to `b`. -/
  Pro : D → D → Type v₂
  /-- Horizontal unit proarrow `U_a : Pro a a` on an object `a`. -/
  hId (a : D) : Pro a a
  /-- Diagrammatic horizontal composition `M ⊙ N : Pro a c` of `M : Pro a b` and `N : Pro b c`. -/
  hComp {a b c : D} : Pro a b → Pro b c → Pro a c
  /-- Strict left unit law `U_a ⊙ M = M` for horizontal composition of proarrows. -/
  hId_hComp {a b : D} (M : Pro a b) : hComp (hId a) M = M
  /-- Strict right unit law `M ⊙ U_b = M` for horizontal composition of proarrows. -/
  hComp_hId {a b : D} (M : Pro a b) : hComp M (hId b) = M
  /-- Strict associativity `(M ⊙ N) ⊙ P = M ⊙ (N ⊙ P)` for horizontal composition of proarrows. -/
  hComp_assoc {a b c d : D} (M : Pro a b) (N : Pro b c) (P : Pro c d) :
    hComp (hComp M N) P = hComp M (hComp N P)
  /-- Type of squares with top proarrow `M`, left vertical morphism `u`, right vertical morphism
  `v`, and bottom proarrow `M'`. -/
  Sq {a b a' b' : D} (M : Pro a b) (u : a ⟶ a') (v : b ⟶ b') (M' : Pro a' b') : Type w
  /-- Vertical identity square `id^v_M` on a proarrow `M : Pro a b`. -/
  vIdSq {a b : D} (M : Pro a b) : Sq M (𝟙 a) (𝟙 b) M
  /-- Vertical composition `α ⋆_v β` of vertically composable squares. -/
  vCompSq {a b a' b' a'' b'' : D} {M : Pro a b} {M' : Pro a' b'} {M'' : Pro a'' b''}
    {u : a ⟶ a'} {v : b ⟶ b'} {u' : a' ⟶ a''} {v' : b' ⟶ b''} :
    Sq M u v M' → Sq M' u' v' M'' → Sq M (u ≫ u') (v ≫ v') M''
  /-- Left unit law for vertical composition of squares. -/
  vIdSq_vCompSq {a b a' b' : D} {M : Pro a b} {M' : Pro a' b'} {u : a ⟶ a'} {v : b ⟶ b'}
    (α : Sq M u v M') : HEq (vCompSq (vIdSq M) α) α
  /-- Right unit law for vertical composition of squares. -/
  vCompSq_vIdSq {a b a' b' : D} {M : Pro a b} {M' : Pro a' b'} {u : a ⟶ a'} {v : b ⟶ b'}
    (α : Sq M u v M') : HEq (vCompSq α (vIdSq M')) α
  /-- Associativity law for vertical composition of squares. -/
  vCompSq_assoc {a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : D}
    {M₀ : Pro a₀ b₀} {M₁ : Pro a₁ b₁} {M₂ : Pro a₂ b₂} {M₃ : Pro a₃ b₃}
    {u₀ : a₀ ⟶ a₁} {v₀ : b₀ ⟶ b₁} {u₁ : a₁ ⟶ a₂} {v₁ : b₁ ⟶ b₂}
    {u₂ : a₂ ⟶ a₃} {v₂ : b₂ ⟶ b₃}
    (α : Sq M₀ u₀ v₀ M₁) (β : Sq M₁ u₁ v₁ M₂) (γ : Sq M₂ u₂ v₂ M₃) :
    HEq (vCompSq (vCompSq α β) γ) (vCompSq α (vCompSq β γ))
  /-- Horizontal identity square `U_u` on a vertical morphism `u : a ⟶ a'`. -/
  hIdSq {a a' : D} (u : a ⟶ a') : Sq (hId a) u u (hId a')
  /-- Horizontal identity square on a vertical identity `𝟙 a` equals `vIdSq (hId a)`. -/
  hIdSq_id (a : D) : hIdSq (𝟙 a) = vIdSq (hId a)
  /-- Vertical functoriality `U_{u ≫ u'} = U_u ⋆_v U_{u'}` of horizontal identity squares. -/
  hIdSq_comp {a a' a'' : D} (u : a ⟶ a') (u' : a' ⟶ a'') :
    hIdSq (u ≫ u') = vCompSq (hIdSq u) (hIdSq u')
  /-- Horizontal composition `α ⋆_h γ` of squares sharing a middle vertical morphism `v`. -/
  hCompSq {a b c a' b' c' : D} {M : Pro a b} {N : Pro b c} {M' : Pro a' b'} {N' : Pro b' c'}
    {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'} :
    Sq M u v M' → Sq N v w N' → Sq (hComp M N) u w (hComp M' N')
  /-- Left horizontal unit law `U_u ⋆_h α ≍ α` for squares. -/
  hIdSq_hCompSq {a b a' b' : D} {M : Pro a b} {M' : Pro a' b'} {u : a ⟶ a'} {v : b ⟶ b'}
    (α : Sq M u v M') : HEq (hCompSq (hIdSq u) α) α
  /-- Right horizontal unit law `α ⋆_h U_v ≍ α` for squares. -/
  hCompSq_hIdSq {a b a' b' : D} {M : Pro a b} {M' : Pro a' b'} {u : a ⟶ a'} {v : b ⟶ b'}
    (α : Sq M u v M') : HEq (hCompSq α (hIdSq v)) α
  /-- Associativity law `(α ⋆_h β) ⋆_h γ ≍ α ⋆_h (β ⋆_h γ)` for horizontal square
  composition. -/
  hCompSq_assoc {a b c d a' b' c' d' : D}
    {M : Pro a b} {N : Pro b c} {P : Pro c d}
    {M' : Pro a' b'} {N' : Pro b' c'} {P' : Pro c' d'}
    {u : a ⟶ a'} {v : b ⟶ b'} {x : c ⟶ c'} {y : d ⟶ d'}
    (α : Sq M u v M') (β : Sq N v x N') (γ : Sq P x y P') :
    HEq (hCompSq (hCompSq α β) γ) (hCompSq α (hCompSq β γ))
  /-- Horizontal composition of vertical identity squares is the vertical identity square. -/
  hCompSq_vIdSq {a b c : D} (M : Pro a b) (N : Pro b c) :
    hCompSq (vIdSq M) (vIdSq N) = vIdSq (hComp M N)
  /-- Middle-four interchange law `(α₁ ⋆_v α₂) ⋆_h (γ₁ ⋆_v γ₂) = (α₁ ⋆_h γ₁) ⋆_v (α₂ ⋆_h γ₂)`. -/
  interchange {a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ : D}
    {M₀ : Pro a₀ b₀} {M₁ : Pro a₁ b₁} {M₂ : Pro a₂ b₂}
    {N₀ : Pro b₀ c₀} {N₁ : Pro b₁ c₁} {N₂ : Pro b₂ c₂}
    {u₁ : a₀ ⟶ a₁} {v₁ : b₀ ⟶ b₁} {w₁ : c₀ ⟶ c₁}
    {u₂ : a₁ ⟶ a₂} {v₂ : b₁ ⟶ b₂} {w₂ : c₁ ⟶ c₂}
    (α₁ : Sq M₀ u₁ v₁ M₁) (α₂ : Sq M₁ u₂ v₂ M₂)
    (γ₁ : Sq N₀ v₁ w₁ N₁) (γ₂ : Sq N₁ v₂ w₂ N₂) :
    hCompSq (vCompSq α₁ α₂) (vCompSq γ₁ γ₂) =
      vCompSq (hCompSq α₁ γ₁) (hCompSq α₂ γ₂)

namespace StrictDoubleCategory

attribute [simp] hId_hComp hComp_hId hIdSq_id hCompSq_vIdSq

section BasicAPI

variable {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]

/-- A globular horizontal 2-cell `α : M ⇒ M'` is a square whose left and right vertical boundaries
are vertical identities `𝟙 a` and `𝟙 b`. -/
abbrev GlobularHorSq {a b : D} (M M' : Pro a b) : Type w :=
  Sq M (𝟙 a) (𝟙 b) M'

/-- A globular vertical 2-cell `θ : u ⇒ v` is a square whose top and bottom proarrows are
horizontal units `hId a` and `hId b`. -/
abbrev GlobularVerSq {a b : D} (u v : a ⟶ b) : Type w :=
  Sq (hId a) u v (hId b)

/-- Transport a square along equalities of its four boundary 1-cells. -/
def castSq {a b a' b' : D} {M₁ M₂ : Pro a b} {u₁ u₂ : a ⟶ a'} {v₁ v₂ : b ⟶ b'}
    {M₁' M₂' : Pro a' b'} (hM : M₁ = M₂) (hu : u₁ = u₂) (hv : v₁ = v₂) (hM' : M₁' = M₂')
    (α : Sq M₁ u₁ v₁ M₁') : Sq M₂ u₂ v₂ M₂' :=
  hM ▸ hu ▸ hv ▸ hM' ▸ α

@[simp]
lemma castSq_rfl {a b a' b' : D} {M : Pro a b} {u : a ⟶ a'} {v : b ⟶ b'} {M' : Pro a' b'}
    (α : Sq M u v M') : castSq rfl rfl rfl rfl α = α := rfl

/-- `castSq` is heterogeneously equal to its input square. -/
lemma castSq_heq {a b a' b' : D} {M₁ M₂ : Pro a b} {u₁ u₂ : a ⟶ a'} {v₁ v₂ : b ⟶ b'}
    {M₁' M₂' : Pro a' b'} (hM : M₁ = M₂) (hu : u₁ = u₂) (hv : v₁ = v₂) (hM' : M₁' = M₂')
    (α : Sq M₁ u₁ v₁ M₁') : HEq (castSq hM hu hv hM' α) α := by
  subst hM hu hv hM'; rfl

@[simp]
lemma castSq_castSq {a b a' b' : D} {M₁ M₂ M₃ : Pro a b} {u₁ u₂ u₃ : a ⟶ a'}
    {v₁ v₂ v₃ : b ⟶ b'} {M₁' M₂' M₃' : Pro a' b'}
    (hM₁ : M₁ = M₂) (hu₁ : u₁ = u₂) (hv₁ : v₁ = v₂) (hM₁' : M₁' = M₂')
    (hM₂ : M₂ = M₃) (hu₂ : u₂ = u₃) (hv₂ : v₂ = v₃) (hM₂' : M₂' = M₃')
    (α : Sq M₁ u₁ v₁ M₁') :
    castSq hM₂ hu₂ hv₂ hM₂' (castSq hM₁ hu₁ hv₁ hM₁' α) =
      castSq (hM₁.trans hM₂) (hu₁.trans hu₂) (hv₁.trans hv₂) (hM₁'.trans hM₂') α := by
  subst hM₁ hu₁ hv₁ hM₁' hM₂ hu₂ hv₂ hM₂'; rfl

/-- Characterization of equality with a `castSq` square via heterogeneous equality `HEq`. -/
lemma castSq_eq_iff_heq {a b a' b' : D} {M₁ M₂ : Pro a b} {u₁ u₂ : a ⟶ a'} {v₁ v₂ : b ⟶ b'}
    {M₁' M₂' : Pro a' b'} (hM : M₁ = M₂) (hu : u₁ = u₂) (hv : v₁ = v₂) (hM' : M₁' = M₂')
    (α : Sq M₁ u₁ v₁ M₁') (β : Sq M₂ u₂ v₂ M₂') :
    castSq hM hu hv hM' α = β ↔ HEq α β := by
  subst hM hu hv hM'
  exact ⟨heq_of_eq, eq_of_heq⟩

/-- Heterogeneous congruence for vertical composition of squares `vCompSq`. -/
lemma vCompSq_heq {a b a' b' a'' b'' : D}
    {M₁ M₂ : Pro a b} {N₁ N₂ : Pro a' b'} {P₁ P₂ : Pro a'' b''}
    {u₁ u₂ : a ⟶ a'} {v₁ v₂ : b ⟶ b'} {u₁' u₂' : a' ⟶ a''} {v₁' v₂' : b' ⟶ b''}
    (hM : M₁ = M₂) (hN : N₁ = N₂) (hP : P₁ = P₂)
    (hu : u₁ = u₂) (hv : v₁ = v₂) (hu' : u₁' = u₂') (hv' : v₁' = v₂')
    {α₁ : Sq M₁ u₁ v₁ N₁} {α₂ : Sq M₂ u₂ v₂ N₂}
    {β₁ : Sq N₁ u₁' v₁' P₁} {β₂ : Sq N₂ u₂' v₂' P₂}
    (hα : HEq α₁ α₂) (hβ : HEq β₁ β₂) :
    HEq (vCompSq α₁ β₁) (vCompSq α₂ β₂) := by
  subst hM hN hP hu hv hu' hv'
  cases hα; cases hβ; rfl

/-- Heterogeneous congruence for horizontal composition of squares `hCompSq`. -/
lemma hCompSq_heq {a b c a' b' c' : D}
    {M₁ M₂ : Pro a b} {N₁ N₂ : Pro b c} {M₁' M₂' : Pro a' b'} {N₁' N₂' : Pro b' c'}
    {u₁ u₂ : a ⟶ a'} {v₁ v₂ : b ⟶ b'} {w₁ w₂ : c ⟶ c'}
    (hM : M₁ = M₂) (hN : N₁ = N₂) (hM' : M₁' = M₂') (hN' : N₁' = N₂')
    (hu : u₁ = u₂) (hv : v₁ = v₂) (hw : w₁ = w₂)
    {α₁ : Sq M₁ u₁ v₁ M₁'} {α₂ : Sq M₂ u₂ v₂ M₂'}
    {γ₁ : Sq N₁ v₁ w₁ N₁'} {γ₂ : Sq N₂ v₂ w₂ N₂'}
    (hα : HEq α₁ α₂) (hγ : HEq γ₁ γ₂) :
    HEq (hCompSq α₁ γ₁) (hCompSq α₂ γ₂) := by
  subst hM hN hM' hN' hu hv hw
  cases hα; cases hγ; rfl

/-- Left horizontal unitality of `vIdSq (hId a)` on a globular horizontal 2-cell. -/
lemma vIdSq_hCompSq_globular {a b : D} {M M' : Pro a b} (α : GlobularHorSq M M') :
    HEq (hCompSq (vIdSq (hId a)) α) α := by
  rw [← hIdSq_id a]; exact hIdSq_hCompSq α

/-- Right horizontal unitality of `vIdSq (hId b)` on a globular horizontal 2-cell. -/
lemma hCompSq_vIdSq_globular {a b : D} {M M' : Pro a b} (α : GlobularHorSq M M') :
    HEq (hCompSq α (vIdSq (hId b))) α := by
  rw [← hIdSq_id b]; exact hCompSq_hIdSq α

/-- Vertical composition of globular horizontal 2-cells, transported along `𝟙 a ≫ 𝟙 a = 𝟙 a` and
`𝟙 b ≫ 𝟙 b = 𝟙 b`. -/
def vCompGlobular {a b : D} {M₁ M₂ M₃ : Pro a b}
    (α : GlobularHorSq M₁ M₂) (β : GlobularHorSq M₂ M₃) : GlobularHorSq M₁ M₃ :=
  castSq rfl (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b)) rfl (vCompSq α β)

/-- `vCompGlobular α β` is heterogeneously equal to `vCompSq α β`. -/
lemma vCompGlobular_heq {a b : D} {M₁ M₂ M₃ : Pro a b}
    (α : GlobularHorSq M₁ M₂) (β : GlobularHorSq M₂ M₃) :
    HEq (vCompGlobular α β) (vCompSq α β) :=
  castSq_heq _ _ _ _ _

/-- Category structure on horizontal proarrows `Pro a b` with globular horizontal 2-cells as
morphisms and vertical square composition. -/
instance instCategoryPro (a b : D) : Category.{w} (Pro a b) where
  Hom M M' := GlobularHorSq M M'
  id M := vIdSq M
  comp α β := vCompGlobular α β
  id_comp α := eq_of_heq ((vCompGlobular_heq _ _).trans (vIdSq_vCompSq α))
  comp_id α := eq_of_heq ((vCompGlobular_heq _ _).trans (vCompSq_vIdSq α))
  assoc α β γ := by
    refine eq_of_heq ?_
    have s1 := vCompGlobular_heq (vCompGlobular α β) γ
    have s2 := vCompSq_heq rfl rfl rfl (Category.id_comp (𝟙 a)).symm (Category.id_comp (𝟙 b)).symm
      rfl rfl (vCompGlobular_heq α β) (HEq.refl γ)
    have s3 := vCompSq_assoc α β γ
    have s4 := vCompSq_heq rfl rfl rfl rfl rfl (Category.id_comp (𝟙 a)) (Category.id_comp (𝟙 b))
      (HEq.refl α) (vCompGlobular_heq β γ).symm
    have s5 := (vCompGlobular_heq α (vCompGlobular β γ)).symm
    exact s1.trans (s2.trans (s3.trans (s4.trans s5)))

end BasicAPI

end StrictDoubleCategory

open StrictDoubleCategory

/-- A strict double functor `F : StrictDoubleFunctor D E` between strict double categories consists
of a vertical functor `toFunctor : D ⥤ E`, a proarrow map `mapPro`, and a square map `mapSq`
strictly preserving all horizontal and vertical identities and compositions. -/
structure StrictDoubleFunctor (D : Type u) [StrictDoubleCategory.{w, v₁, v₂} D]
    (E : Type u') [StrictDoubleCategory.{w', v₁', v₂'} E] extends Functor D E where
  /-- Action of the strict double functor on horizontal proarrows. -/
  mapPro {a b : D} : Pro a b → Pro (obj a) (obj b)
  /-- Strict preservation of horizontal unit proarrows. -/
  mapPro_hId (a : D) : mapPro (hId a) = hId (obj a)
  /-- Strict preservation of horizontal composition of proarrows. -/
  mapPro_hComp {a b c : D} (M : Pro a b) (N : Pro b c) :
    mapPro (hComp M N) = hComp (mapPro M) (mapPro N)
  /-- Action of the strict double functor on squares. -/
  mapSq {a b a' b' : D} {M : Pro a b} {u : a ⟶ a'} {v : b ⟶ b'} {M' : Pro a' b'} :
    Sq M u v M' → Sq (mapPro M) (map u) (map v) (mapPro M')
  /-- Preservation of vertical identity squares. -/
  mapSq_vIdSq {a b : D} (M : Pro a b) :
    HEq (mapSq (vIdSq M)) (vIdSq (mapPro M))
  /-- Preservation of vertical composition of squares. -/
  mapSq_vCompSq {a b a' b' a'' b'' : D} {M : Pro a b} {M' : Pro a' b'} {M'' : Pro a'' b''}
    {u : a ⟶ a'} {v : b ⟶ b'} {u' : a' ⟶ a''} {v' : b' ⟶ b''}
    (α : Sq M u v M') (β : Sq M' u' v' M'') :
    HEq (mapSq (vCompSq α β)) (vCompSq (mapSq α) (mapSq β))
  /-- Preservation of horizontal identity squares. -/
  mapSq_hIdSq {a a' : D} (u : a ⟶ a') :
    HEq (mapSq (hIdSq u)) (hIdSq (map u))
  /-- Preservation of horizontal composition of squares. -/
  mapSq_hCompSq {a b c a' b' c' : D} {M : Pro a b} {N : Pro b c} {M' : Pro a' b'} {N' : Pro b' c'}
    {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'}
    (α : Sq M u v M') (γ : Sq N v w N') :
    HEq (mapSq (hCompSq α γ)) (hCompSq (mapSq α) (mapSq γ))

namespace StrictDoubleFunctor

attribute [simp] mapPro_hId mapPro_hComp

section IdComp

variable {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
  {E : Type u'} [StrictDoubleCategory.{w', v₁', v₂'} E]

/-- Identity strict double functor on `D`. -/
def id (D : Type u) [StrictDoubleCategory.{w, v₁, v₂} D] : StrictDoubleFunctor D D where
  toFunctor := 𝟭 D
  mapPro M := M
  mapPro_hId _ := rfl
  mapPro_hComp _ _ := rfl
  mapSq α := α
  mapSq_vIdSq _ := HEq.rfl
  mapSq_vCompSq _ _ := HEq.rfl
  mapSq_hIdSq _ := HEq.rfl
  mapSq_hCompSq _ _ := HEq.rfl

@[simp] lemma id_toFunctor : (id D).toFunctor = 𝟭 D := rfl

@[simp] lemma id_obj (a : D) : (id D).obj a = a := rfl

@[simp] lemma id_map {a b : D} (u : a ⟶ b) : (id D).map u = u := rfl

@[simp] lemma id_mapPro {a b : D} (M : Pro a b) : (id D).mapPro M = M := rfl

@[simp]
lemma id_mapSq {a b a' b' : D} {M : Pro a b} {u : a ⟶ a'} {v : b ⟶ b'} {M' : Pro a' b'}
    (α : Sq M u v M') : (id D).mapSq α = α := rfl

/-- Heterogeneous congruence for `StrictDoubleFunctor.mapSq`. -/
lemma mapSq_heq (F : StrictDoubleFunctor D E)
    {a b a' b' : D} {M₁ M₂ : Pro a b} {u₁ u₂ : a ⟶ a'} {v₁ v₂ : b ⟶ b'} {M₁' M₂' : Pro a' b'}
    (hM : M₁ = M₂) (hu : u₁ = u₂) (hv : v₁ = v₂) (hM' : M₁' = M₂')
    {α₁ : Sq M₁ u₁ v₁ M₁'} {α₂ : Sq M₂ u₂ v₂ M₂'} (hα : HEq α₁ α₂) :
    HEq (F.mapSq α₁) (F.mapSq α₂) := by
  subst hM hu hv hM'
  cases hα; rfl

/-- Diagrammatic composition `F.comp G` of strict double functors `F : D₁ → D₂` and
`G : D₂ → D₃`. -/
def comp {D₁ : Type*} [StrictDoubleCategory D₁]
    {D₂ : Type*} [StrictDoubleCategory D₂]
    {D₃ : Type*} [StrictDoubleCategory D₃]
    (F : StrictDoubleFunctor D₁ D₂) (G : StrictDoubleFunctor D₂ D₃) :
    StrictDoubleFunctor D₁ D₃ where
  toFunctor := F.toFunctor ⋙ G.toFunctor
  mapPro M := G.mapPro (F.mapPro M)
  mapPro_hId _ := by simp
  mapPro_hComp _ _ := by simp
  mapSq α := G.mapSq (F.mapSq α)
  mapSq_vIdSq M :=
    (G.mapSq_heq rfl (F.map_id _) (F.map_id _) rfl (F.mapSq_vIdSq M)).trans
      (G.mapSq_vIdSq (F.mapPro M))
  mapSq_vCompSq α β :=
    (G.mapSq_heq rfl (F.map_comp _ _) (F.map_comp _ _) rfl (F.mapSq_vCompSq α β)).trans
      (G.mapSq_vCompSq (F.mapSq α) (F.mapSq β))
  mapSq_hIdSq u :=
    (G.mapSq_heq (F.mapPro_hId _) rfl rfl (F.mapPro_hId _) (F.mapSq_hIdSq u)).trans
      (G.mapSq_hIdSq (F.map u))
  mapSq_hCompSq α γ :=
    (G.mapSq_heq (F.mapPro_hComp _ _) rfl rfl (F.mapPro_hComp _ _) (F.mapSq_hCompSq α γ)).trans
      (G.mapSq_hCompSq (F.mapSq α) (F.mapSq γ))

@[simp]
lemma comp_toFunctor {D₁ : Type*} [StrictDoubleCategory D₁]
    {D₂ : Type*} [StrictDoubleCategory D₂] {D₃ : Type*} [StrictDoubleCategory D₃]
    (F : StrictDoubleFunctor D₁ D₂) (G : StrictDoubleFunctor D₂ D₃) :
    (F.comp G).toFunctor = F.toFunctor ⋙ G.toFunctor := rfl

@[simp]
lemma comp_obj {D₁ : Type*} [StrictDoubleCategory D₁]
    {D₂ : Type*} [StrictDoubleCategory D₂] {D₃ : Type*} [StrictDoubleCategory D₃]
    (F : StrictDoubleFunctor D₁ D₂) (G : StrictDoubleFunctor D₂ D₃) (a : D₁) :
    (F.comp G).obj a = G.obj (F.obj a) := rfl

@[simp]
lemma comp_map {D₁ : Type*} [StrictDoubleCategory D₁]
    {D₂ : Type*} [StrictDoubleCategory D₂] {D₃ : Type*} [StrictDoubleCategory D₃]
    (F : StrictDoubleFunctor D₁ D₂) (G : StrictDoubleFunctor D₂ D₃) {a b : D₁} (u : a ⟶ b) :
    (F.comp G).map u = G.map (F.map u) := rfl

@[simp]
lemma comp_mapPro {D₁ : Type*} [StrictDoubleCategory D₁]
    {D₂ : Type*} [StrictDoubleCategory D₂] {D₃ : Type*} [StrictDoubleCategory D₃]
    (F : StrictDoubleFunctor D₁ D₂) (G : StrictDoubleFunctor D₂ D₃) {a b : D₁} (M : Pro a b) :
    (F.comp G).mapPro M = G.mapPro (F.mapPro M) := rfl

@[simp]
lemma comp_mapSq {D₁ : Type*} [StrictDoubleCategory D₁]
    {D₂ : Type*} [StrictDoubleCategory D₂] {D₃ : Type*} [StrictDoubleCategory D₃]
    (F : StrictDoubleFunctor D₁ D₂) (G : StrictDoubleFunctor D₂ D₃)
    {a b a' b' : D₁} {M : Pro a b} {u : a ⟶ a'} {v : b ⟶ b'} {M' : Pro a' b'}
    (α : Sq M u v M') : (F.comp G).mapSq α = G.mapSq (F.mapSq α) := rfl

end IdComp

end StrictDoubleFunctor

/-- Object wrapper for the underlying horizontal strict bicategory `HorBicat D` (`Hor(D)`) of a
strict double category `D`, whose 1-morphisms are horizontal proarrows `Pro a.as b.as` and whose
2-morphisms are globular horizontal 2-cells `GlobularHorSq M M'`. -/
@[ext]
structure HorBicat (D : Type u) where
  /-- Wrap an object of `D` as an object of `HorBicat D`. -/
  mk ::
  /-- Underlying object in `D`. -/
  as : D

namespace HorBicat

@[simp] lemma mk_as {D : Type u} (a : HorBicat D) : mk a.as = a := rfl

section Bicategory

variable {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]

/-- `CategoryStruct` on `HorBicat D` with horizontal proarrows as 1-morphisms. -/
instance instCategoryStruct : CategoryStruct (HorBicat D) where
  Hom a b := Pro a.as b.as
  id a := hId a.as
  comp M N := hComp M N

/-- View a horizontal proarrow `M : Pro a b` in `D` as a 1-morphism `mk a ⟶ mk b` in
`HorBicat D`. -/
def ofPro {a b : D} (M : Pro a b) : mk a ⟶ mk b := M

/-- Underlying proarrow of a 1-morphism `M : a ⟶ b` in `HorBicat D`. -/
abbrev toPro {a b : HorBicat D} (M : a ⟶ b) : Pro a.as b.as := M

/-- Left unit law `𝟙 a ≫ M = M` on 1-morphisms in `HorBicat D`. -/
lemma id_comp_hom {a b : HorBicat D} (M : a ⟶ b) : 𝟙 a ≫ M = M := hId_hComp (toPro M)

/-- Right unit law `M ≫ 𝟙 b = M` on 1-morphisms in `HorBicat D`. -/
lemma comp_id_hom {a b : HorBicat D} (M : a ⟶ b) : M ≫ 𝟙 b = M := hComp_hId (toPro M)

/-- Associativity `(M ≫ N) ≫ P = M ≫ (N ≫ P)` on 1-morphisms in `HorBicat D`. -/
lemma assoc_hom {a b c d : HorBicat D} (M : a ⟶ b) (N : b ⟶ c) (P : c ⟶ d) :
    (M ≫ N) ≫ P = M ≫ (N ≫ P) := hComp_assoc (toPro M) (toPro N) (toPro P)

/-- Hom-category structure on `a ⟶ b` in `HorBicat D` given by globular horizontal 2-cells. -/
instance instCategoryHom (a b : HorBicat D) : Category.{w} (a ⟶ b) :=
  inferInstanceAs (Category.{w} (Pro a.as b.as))

/-- Underlying globular horizontal square of a 2-morphism `α : M ⟶ M'` in `HorBicat D`. -/
abbrev toSq {a b : HorBicat D} {M M' : a ⟶ b} (α : M ⟶ M') :
    GlobularHorSq (toPro M) (toPro M') := α

/-- Horizontal composition of 2-morphisms in `HorBicat D` induced by `hCompSq`. -/
def hComp₂ {a b c : HorBicat D} {M M' : a ⟶ b} {N N' : b ⟶ c}
    (α : M ⟶ M') (γ : N ⟶ N') : (M ≫ N) ⟶ (M' ≫ N') :=
  hCompSq (toSq α) (toSq γ)

@[simp]
lemma hComp₂_id {a b c : HorBicat D} (M : a ⟶ b) (N : b ⟶ c) :
    hComp₂ (𝟙 M) (𝟙 N) = 𝟙 (M ≫ N) :=
  hCompSq_vIdSq (toPro M) (toPro N)

private lemma id_hComp₂_eqToHom {a b c : HorBicat D} (M : a ⟶ b) {N N' : b ⟶ c} (h : N = N') :
    hComp₂ (𝟙 M) (eqToHom h) = eqToHom (h ▸ rfl) := by
  cases h; exact hComp₂_id M N

private lemma eqToHom_hComp₂_id {a b c : HorBicat D} {M M' : a ⟶ b} (h : M = M') (N : b ⟶ c) :
    hComp₂ (eqToHom h) (𝟙 N) = eqToHom (h ▸ rfl) := by
  cases h; exact hComp₂_id M N

/-- Middle-four interchange for horizontal composition `hComp₂` and vertical 2-cell composition in
`HorBicat D`. -/
lemma hComp₂_comp {a b c : HorBicat D} {M₀ M₁ M₂ : a ⟶ b} {N₀ N₁ N₂ : b ⟶ c}
    (α₁ : M₀ ⟶ M₁) (α₂ : M₁ ⟶ M₂) (γ₁ : N₀ ⟶ N₁) (γ₂ : N₁ ⟶ N₂) :
    hComp₂ (α₁ ≫ α₂) (γ₁ ≫ γ₂) = hComp₂ α₁ γ₁ ≫ hComp₂ α₂ γ₂ := by
  refine eq_of_heq ?_
  have s1 := hCompSq_heq rfl rfl rfl rfl
    (Category.id_comp (𝟙 a.as)).symm (Category.id_comp (𝟙 b.as)).symm
    (Category.id_comp (𝟙 c.as)).symm
    (vCompGlobular_heq (toSq α₁) (toSq α₂)) (vCompGlobular_heq (toSq γ₁) (toSq γ₂))
  have s2 := heq_of_eq (interchange (toSq α₁) (toSq α₂) (toSq γ₁) (toSq γ₂))
  have s3 := (vCompGlobular_heq (hCompSq (toSq α₁) (toSq γ₁)) (hCompSq (toSq α₂) (toSq γ₂))).symm
  exact s1.trans (s2.trans s3)

/-- Bicategory structure on `HorBicat D` with proarrows as 1-morphisms and globular horizontal
squares as 2-morphisms. -/
instance instBicategory : Bicategory.{w, v₂} (HorBicat D) where
  homCategory _ _ := inferInstance
  whiskerLeft M _ _ γ := hComp₂ (𝟙 M) γ
  whiskerRight α N := hComp₂ α (𝟙 N)
  associator M N P := eqToIso (assoc_hom M N P)
  leftUnitor M := eqToIso (id_comp_hom M)
  rightUnitor M := eqToIso (comp_id_hom M)
  whiskerLeft_id M N := hComp₂_id M N
  whiskerLeft_comp := by
    intro a b c M g h i γ₁ γ₂
    simpa only [Category.id_comp] using hComp₂_comp (𝟙 M) (𝟙 M) γ₁ γ₂
  id_whiskerLeft := by
    intro a b M M' α
    exact (conj_eqToHom_iff_heq _ _ (id_comp_hom M) (id_comp_hom M')).mpr
      (vIdSq_hCompSq_globular (toSq α))
  comp_whiskerLeft := by
    intro a b c d M N P P' η
    refine (conj_eqToHom_iff_heq _ _ (assoc_hom M N P) (assoc_hom M N P')).mpr ?_
    change HEq (hCompSq (vIdSq (hComp (toPro M) (toPro N))) (toSq η))
      (hCompSq (vIdSq (toPro M)) (hCompSq (vIdSq (toPro N)) (toSq η)))
    rw [← hCompSq_vIdSq]; exact hCompSq_assoc (vIdSq (toPro M)) (vIdSq (toPro N)) (toSq η)
  id_whiskerRight M N := hComp₂_id M N
  comp_whiskerRight := by
    intro a b c M₀ M₁ M₂ α₁ α₂ N
    simpa only [Category.id_comp] using hComp₂_comp α₁ α₂ (𝟙 N) (𝟙 N)
  whiskerRight_id := by
    intro a b M M' α
    exact (conj_eqToHom_iff_heq _ _ (comp_id_hom M) (comp_id_hom M')).mpr
      (hCompSq_vIdSq_globular (toSq α))
  whiskerRight_comp := by
    intro a b c d P P' η M N
    refine (conj_eqToHom_iff_heq _ _ (assoc_hom P M N).symm (assoc_hom P' M N).symm).mpr ?_
    change HEq (hCompSq (toSq η) (vIdSq (hComp (toPro M) (toPro N))))
      (hCompSq (hCompSq (toSq η) (vIdSq (toPro M))) (vIdSq (toPro N)))
    rw [← hCompSq_vIdSq]; exact (hCompSq_assoc (toSq η) (vIdSq (toPro M)) (vIdSq (toPro N))).symm
  whisker_assoc := by
    intro a b c d M P P' α N
    exact (conj_eqToHom_iff_heq _ _ (assoc_hom M P N) (assoc_hom M P' N)).mpr
      (hCompSq_assoc (vIdSq (toPro M)) (toSq α) (vIdSq (toPro N)))
  whisker_exchange := by
    intro a b c M M' N N' α γ
    have h1 := hComp₂_comp α (𝟙 M') (𝟙 N) γ
    have h2 := hComp₂_comp (𝟙 M) α γ (𝟙 N')
    simp only [Category.id_comp, Category.comp_id] at h1 h2
    exact h2.symm.trans h1
  pentagon _ _ _ _ := by
    simp only [eqToIso.hom, id_hComp₂_eqToHom, eqToHom_hComp₂_id, eqToHom_trans]
  triangle _ _ := by
    simp only [eqToIso.hom, id_hComp₂_eqToHom, eqToHom_hComp₂_id, eqToHom_trans]

/-- The horizontal bicategory `HorBicat D` of a strict double category is strict. -/
instance instStrictBicategory : Bicategory.Strict (HorBicat D) where
  id_comp := id_comp_hom
  comp_id := comp_id_hom
  assoc := assoc_hom
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

@[simp]
lemma ofPro_id (a : D) : ofPro (hId a) = 𝟙 (mk a) := rfl

@[simp]
lemma ofPro_hComp {a b c : D} (M : Pro a b) (N : Pro b c) :
    ofPro (hComp M N) = ofPro M ≫ ofPro N := rfl

/-- Underlying proarrow of `HorBicat.ofPro M` is `M`. -/
lemma toPro_ofPro {a b : D} (M : Pro a b) : toPro (ofPro M) = M := rfl

/-- Underlying proarrow of `𝟙 a` in `HorBicat D` is `hId a.as`. -/
lemma toPro_id (a : HorBicat D) : toPro (𝟙 a) = hId a.as := rfl

/-- Underlying proarrow of `M ≫ N` in `HorBicat D` is `hComp (toPro M) (toPro N)`. -/
lemma toPro_comp {a b c : HorBicat D} (M : a ⟶ b) (N : b ⟶ c) :
    toPro (M ≫ N) = hComp (toPro M) (toPro N) := rfl

/-- Underlying globular square of `𝟙 M` in `HorBicat D` is `vIdSq (toPro M)`. -/
lemma toSq_id {a b : HorBicat D} (M : a ⟶ b) : toSq (𝟙 M) = vIdSq (toPro M) := rfl

/-- Underlying globular square of `α ≫ β` in `HorBicat D` is `vCompGlobular (toSq α) (toSq β)`. -/
lemma toSq_comp {a b : HorBicat D} {M₁ M₂ M₃ : a ⟶ b} (α : M₁ ⟶ M₂) (β : M₂ ⟶ M₃) :
    toSq (α ≫ β) = vCompGlobular (toSq α) (toSq β) := rfl

/-- Evaluation of `HorBicat.toSq` on a left whiskering `M ◁ γ`. -/
lemma toSq_whiskerLeft {a b c : HorBicat D} (M : a ⟶ b) {N N' : b ⟶ c} (γ : N ⟶ N') :
    toSq (Bicategory.whiskerLeft M γ) = hCompSq (vIdSq (toPro M)) (toSq γ) := rfl

/-- Evaluation of `HorBicat.toSq` on a right whiskering `α ▷ N`. -/
lemma toSq_whiskerRight {a b c : HorBicat D} {M M' : a ⟶ b} (α : M ⟶ M') (N : b ⟶ c) :
    toSq (Bicategory.whiskerRight α N) = hCompSq (toSq α) (vIdSq (toPro N)) := rfl

end Bicategory

end HorBicat

namespace StrictDoubleFunctor

section HorPseudofunctor

variable {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
  {E : Type u'} [StrictDoubleCategory.{w', v₁', v₂'} E]

/-- Action of a strict double functor `F` on globular horizontal 2-cells. -/
def mapGlobularHorSq (F : StrictDoubleFunctor D E) {a b : D} {M M' : Pro a b}
    (α : GlobularHorSq M M') : GlobularHorSq (F.mapPro M) (F.mapPro M') :=
  castSq rfl (F.map_id a) (F.map_id b) rfl (F.mapSq α)

/-- `F.mapGlobularHorSq α` is heterogeneously equal to `F.mapSq α`. -/
lemma mapGlobularHorSq_heq (F : StrictDoubleFunctor D E) {a b : D} {M M' : Pro a b}
    (α : GlobularHorSq M M') : HEq (F.mapGlobularHorSq α) (F.mapSq α) :=
  castSq_heq _ _ _ _ _

/-- Every strict double functor `F : StrictDoubleFunctor D E` induces a strict pseudofunctor
`HorBicat D → HorBicat E` on underlying horizontal strict bicategories. -/
def toHorStrictPseudofunctor (F : StrictDoubleFunctor D E) :
    StrictPseudofunctor (HorBicat D) (HorBicat E) :=
  let map₁ {a b : HorBicat D} (M : a ⟶ b) :
      HorBicat.mk (F.obj a.as) ⟶ HorBicat.mk (F.obj b.as) :=
    HorBicat.ofPro (F.mapPro (HorBicat.toPro M))
  let map₁_comp {a b c : HorBicat D} (M : a ⟶ b) (N : b ⟶ c) : map₁ (M ≫ N) = map₁ M ≫ map₁ N :=
    F.mapPro_hComp (HorBicat.toPro M) (HorBicat.toPro N)
  StrictPseudofunctor.mk''
    { obj := fun a ↦ HorBicat.mk (F.obj a.as)
      map := map₁
      map₂ := fun α ↦ F.mapGlobularHorSq (HorBicat.toSq α)
      map₂_id := fun M ↦
        eq_of_heq ((F.mapGlobularHorSq_heq (vIdSq (HorBicat.toPro M))).trans
          (F.mapSq_vIdSq (HorBicat.toPro M)))
      map₂_comp := fun {a b} {M₁ M₂ M₃} α β ↦ by
        refine eq_of_heq ?_
        have s1 := F.mapGlobularHorSq_heq (vCompGlobular (HorBicat.toSq α) (HorBicat.toSq β))
        have s2 := F.mapSq_heq rfl (Category.id_comp (𝟙 a.as)).symm
          (Category.id_comp (𝟙 b.as)).symm rfl
          (vCompGlobular_heq (HorBicat.toSq α) (HorBicat.toSq β))
        have s3 := F.mapSq_vCompSq (HorBicat.toSq α) (HorBicat.toSq β)
        have s4 := vCompSq_heq rfl rfl rfl (F.map_id a.as) (F.map_id b.as)
          (F.map_id a.as) (F.map_id b.as)
          (F.mapGlobularHorSq_heq (HorBicat.toSq α)).symm
          (F.mapGlobularHorSq_heq (HorBicat.toSq β)).symm
        have s5 := (vCompGlobular_heq
          (F.mapGlobularHorSq (HorBicat.toSq α)) (F.mapGlobularHorSq (HorBicat.toSq β))).symm
        exact s1.trans (s2.trans (s3.trans (s4.trans s5)))
      map_id := fun a ↦ F.mapPro_hId a.as
      map_comp := map₁_comp
      map₂_whisker_left := fun {a b c} M {N N'} η ↦ by
        refine (conj_eqToHom_iff_heq _ _ (map₁_comp M N) (map₁_comp M N')).mpr ?_
        have t1 := F.mapGlobularHorSq_heq (hCompSq (vIdSq (HorBicat.toPro M)) (HorBicat.toSq η))
        have t2 := F.mapSq_hCompSq (vIdSq (HorBicat.toPro M)) (HorBicat.toSq η)
        have t3 := hCompSq_heq rfl rfl rfl rfl (F.map_id a.as) (F.map_id b.as) (F.map_id c.as)
          (F.mapSq_vIdSq (HorBicat.toPro M)) (F.mapGlobularHorSq_heq (HorBicat.toSq η)).symm
        exact t1.trans (t2.trans t3)
      map₂_whisker_right := fun {a b c} {M M'} η N ↦ by
        refine (conj_eqToHom_iff_heq _ _ (map₁_comp M N) (map₁_comp M' N)).mpr ?_
        have t1 := F.mapGlobularHorSq_heq (hCompSq (HorBicat.toSq η) (vIdSq (HorBicat.toPro N)))
        have t2 := F.mapSq_hCompSq (HorBicat.toSq η) (vIdSq (HorBicat.toPro N))
        have t3 := hCompSq_heq rfl rfl rfl rfl (F.map_id a.as) (F.map_id b.as) (F.map_id c.as)
          (F.mapGlobularHorSq_heq (HorBicat.toSq η)).symm (F.mapSq_vIdSq (HorBicat.toPro N))
        exact t1.trans (t2.trans t3) }

@[simp]
lemma toHorStrictPseudofunctor_obj (F : StrictDoubleFunctor D E) (a : HorBicat D) :
    F.toHorStrictPseudofunctor.obj a = HorBicat.mk (F.obj a.as) := rfl

@[simp]
lemma toHorStrictPseudofunctor_map (F : StrictDoubleFunctor D E) {a b : HorBicat D} (M : a ⟶ b) :
    F.toHorStrictPseudofunctor.map M = HorBicat.ofPro (F.mapPro (HorBicat.toPro M)) := rfl

end HorPseudofunctor

end StrictDoubleFunctor

/-- Transpose strict double category `TransposeDouble D` (`D^⊤`), obtained from `D` by exchanging
vertical morphisms and horizontal proarrows and transposing the four boundaries of every square. -/
@[ext]
structure TransposeDouble (D : Type u) where
  /-- Wrap an object of `D` as an object of `TransposeDouble D`. -/
  mk ::
  /-- Underlying object in `D`. -/
  as : D

namespace TransposeDouble

@[simp] lemma mk_as {D : Type u} (a : TransposeDouble D) : mk a.as = a := rfl

section DoubleCategory

variable {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]

/-- Vertical category on `TransposeDouble D` given by the proarrows of `D`. -/
instance instCategory : Category.{v₂} (TransposeDouble D) where
  Hom a b := Pro a.as b.as
  id a := hId a.as
  comp M N := hComp M N
  id_comp M := hId_hComp M
  comp_id M := hComp_hId M
  assoc M N P := hComp_assoc M N P

/-- Strict double category structure on `TransposeDouble D` exchanging vertical morphisms and
proarrows of `D`. -/
instance instStrictDoubleCategory : StrictDoubleCategory.{w, v₂, v₁} (TransposeDouble D) where
  Pro a b := a.as ⟶ b.as
  hId a := 𝟙 a.as
  hComp u v := u ≫ v
  hId_hComp u := Category.id_comp u
  hComp_hId u := Category.comp_id u
  hComp_assoc u v x := Category.assoc u v x
  Sq u M N v := Sq (D := D) M u v N
  vIdSq u := hIdSq (D := D) u
  vCompSq α γ := hCompSq (D := D) α γ
  vIdSq_vCompSq α := hIdSq_hCompSq (D := D) α
  vCompSq_vIdSq α := hCompSq_hIdSq (D := D) α
  vCompSq_assoc α β γ := hCompSq_assoc (D := D) α β γ
  hIdSq M := vIdSq (D := D) M
  hIdSq_id a := (hIdSq_id (D := D) a.as).symm
  hIdSq_comp M N := (hCompSq_vIdSq (D := D) M N).symm
  hCompSq α β := vCompSq (D := D) α β
  hIdSq_hCompSq α := vIdSq_vCompSq (D := D) α
  hCompSq_hIdSq α := vCompSq_vIdSq (D := D) α
  hCompSq_assoc α β γ := vCompSq_assoc (D := D) α β γ
  hCompSq_vIdSq u v := (hIdSq_comp (D := D) u v).symm
  interchange α₁ α₂ γ₁ γ₂ := (interchange (D := D) α₁ γ₁ α₂ γ₂).symm

/-- Canonical strict double functor `D → TransposeDouble (TransposeDouble D)` witnessing double
transposition `(D^⊤)^⊤ ≅ D`. -/
def doubleTransposeTo (D : Type u) [StrictDoubleCategory.{w, v₁, v₂} D] :
    StrictDoubleFunctor D (TransposeDouble (TransposeDouble D)) where
  obj a := mk (mk a)
  map u := u
  mapPro M := M
  mapPro_hId _ := rfl
  mapPro_hComp _ _ := rfl
  mapSq α := α
  mapSq_vIdSq _ := HEq.rfl
  mapSq_vCompSq _ _ := HEq.rfl
  mapSq_hIdSq _ := HEq.rfl
  mapSq_hCompSq _ _ := HEq.rfl

/-- Canonical inverse strict double functor `TransposeDouble (TransposeDouble D) → D` restoring
every cell definitionally. -/
def doubleTransposeFrom (D : Type u) [StrictDoubleCategory.{w, v₁, v₂} D] :
    StrictDoubleFunctor (TransposeDouble (TransposeDouble D)) D where
  obj a := a.as.as
  map u := u
  mapPro M := M
  mapPro_hId _ := rfl
  mapPro_hComp _ _ := rfl
  mapSq α := α
  mapSq_vIdSq _ := HEq.rfl
  mapSq_vCompSq _ _ := HEq.rfl
  mapSq_hIdSq _ := HEq.rfl
  mapSq_hCompSq _ _ := HEq.rfl

@[simp]
lemma doubleTransposeTo_comp_from :
    (doubleTransposeTo D).comp (doubleTransposeFrom D) = StrictDoubleFunctor.id D := rfl

@[simp]
lemma doubleTransposeFrom_comp_to :
    (doubleTransposeFrom D).comp (doubleTransposeTo D) =
      StrictDoubleFunctor.id (TransposeDouble (TransposeDouble D)) := rfl

end DoubleCategory

end TransposeDouble

/-- Underlying vertical strict bicategory `VerBicat D` (`Ver(D) = Hor(D^⊤)`) of a strict double
category `D`, whose 1-morphisms are vertical morphisms `u : a ⟶ b` and whose 2-morphisms are
globular vertical 2-cells `Sq (hId a) u v (hId b)`. -/
abbrev VerBicat (D : Type u) := HorBicat (TransposeDouble D)

namespace VerBicat

/-- Wrap an object `a : D` as an object of `VerBicat D`. -/
def mk {D : Type u} (a : D) : VerBicat D := HorBicat.mk (TransposeDouble.mk a)

/-- View a vertical morphism `u : a ⟶ b` in `D` as a 1-morphism `mk a ⟶ mk b` in `VerBicat D`. -/
def ofHom {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D] {a b : D} (u : a ⟶ b) :
    mk a ⟶ mk b := u

end VerBicat

namespace StrictDoubleFunctor

section TransposeAndVer

variable {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]
  {E : Type u'} [StrictDoubleCategory.{w', v₁', v₂'} E]

/-- Transpose of a strict double functor `F : StrictDoubleFunctor D E`. -/
def transpose (F : StrictDoubleFunctor D E) :
    StrictDoubleFunctor (TransposeDouble D) (TransposeDouble E) where
  obj a := TransposeDouble.mk (F.obj a.as)
  map M := F.mapPro M
  map_id a := F.mapPro_hId a.as
  map_comp M N := F.mapPro_hComp M N
  mapPro u := F.map u
  mapPro_hId a := F.map_id a.as
  mapPro_hComp u v := F.map_comp u v
  mapSq α := F.mapSq α
  mapSq_vIdSq u := F.mapSq_hIdSq u
  mapSq_vCompSq α γ := F.mapSq_hCompSq α γ
  mapSq_hIdSq M := F.mapSq_vIdSq M
  mapSq_hCompSq α β := F.mapSq_vCompSq α β

/-- Induced strict pseudofunctor `VerBicat D → VerBicat E` on vertical strict bicategories. -/
def toVerStrictPseudofunctor (F : StrictDoubleFunctor D E) :
    StrictPseudofunctor (VerBicat D) (VerBicat E) :=
  F.transpose.toHorStrictPseudofunctor

end TransposeAndVer

end StrictDoubleFunctor

/-- Horizontal opposite of a strict double category `D`, reversing horizontal proarrows and
horizontal square pasting while keeping vertical morphisms unchanged. -/
@[ext]
structure HorOpDouble (D : Type u) where
  /-- Wrap an object of `D` as an object of `HorOpDouble D`. -/
  mk ::
  /-- Underlying object in `D`. -/
  as : D

namespace HorOpDouble

@[simp] lemma mk_as {D : Type u} (a : HorOpDouble D) : mk a.as = a := rfl

section DoubleCategory

variable {D : Type u} [StrictDoubleCategory.{w, v₁, v₂} D]

/-- Vertical category on `HorOpDouble D` coinciding with `D`. -/
instance instCategory : Category.{v₁} (HorOpDouble D) where
  Hom a b := a.as ⟶ b.as
  id a := 𝟙 a.as
  comp u v := u ≫ v
  id_comp u := Category.id_comp u
  comp_id u := Category.comp_id u
  assoc u v x := Category.assoc u v x

/-- View a vertical morphism in `D` as a vertical morphism in `HorOpDouble D`. -/
def ofHom {a b : D} (f : a ⟶ b) : mk a ⟶ mk b := f

/-- Strict double category structure on `HorOpDouble D` reversing horizontal proarrows. -/
instance instStrictDoubleCategory : StrictDoubleCategory.{w, v₁, v₂} (HorOpDouble D) where
  Pro a b := Pro (D := D) b.as a.as
  hId a := hId (D := D) a.as
  hComp M N := hComp (D := D) N M
  hId_hComp M := hComp_hId (D := D) M
  hComp_hId M := hId_hComp (D := D) M
  hComp_assoc M N P := (hComp_assoc (D := D) P N M).symm
  Sq M u v M' := Sq (D := D) M v u M'
  vIdSq M := vIdSq (D := D) M
  vCompSq α β := vCompSq (D := D) α β
  vIdSq_vCompSq α := vIdSq_vCompSq (D := D) α
  vCompSq_vIdSq α := vCompSq_vIdSq (D := D) α
  vCompSq_assoc α β γ := vCompSq_assoc (D := D) α β γ
  hIdSq u := hIdSq (D := D) u
  hIdSq_id a := hIdSq_id (D := D) a.as
  hIdSq_comp u u' := hIdSq_comp (D := D) u u'
  hCompSq α γ := hCompSq (D := D) γ α
  hIdSq_hCompSq α := hCompSq_hIdSq (D := D) α
  hCompSq_hIdSq α := hIdSq_hCompSq (D := D) α
  hCompSq_assoc α β γ := (hCompSq_assoc (D := D) γ β α).symm
  hCompSq_vIdSq M N := hCompSq_vIdSq (D := D) N M
  interchange α₁ α₂ γ₁ γ₂ := interchange (D := D) γ₁ γ₂ α₁ α₂

end DoubleCategory

end HorOpDouble

/-- Object wrapper for the commutative-square strict double category `SquareDouble C` (`𝕊q(C)`) of
an ordinary category `C`, whose vertical morphisms and horizontal proarrows are both morphisms of
`C` and whose squares are commutative squares `u ≫ m' = m ≫ v` in `C`. -/
@[ext]
structure SquareDouble (C : Type u) where
  /-- Wrap an object of `C` as an object of `SquareDouble C`. -/
  mk ::
  /-- Underlying object in `C`. -/
  as : C

namespace SquareDouble

@[simp] lemma mk_as {C : Type u} (X : SquareDouble C) : mk X.as = X := rfl

section Category

variable {C : Type u} [Category.{v₁} C]

/-- Vertical category structure on `SquareDouble C` coinciding with `C`. -/
instance instCategory : Category.{v₁} (SquareDouble C) where
  Hom X Y := X.as ⟶ Y.as
  id X := 𝟙 X.as
  comp f g := f ≫ g
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h

/-- View a morphism `f : X ⟶ Y` in `C` as a vertical morphism `mk X ⟶ mk Y` in `SquareDouble C`. -/
def ofHom {X Y : C} (f : X ⟶ Y) : mk X ⟶ mk Y := f

/-- Underlying morphism in `C` of a vertical morphism in `SquareDouble C`. -/
def toHom {X Y : SquareDouble C} (f : X ⟶ Y) : X.as ⟶ Y.as := f

@[simp]
lemma toHom_id (X : SquareDouble C) : toHom (𝟙 X) = 𝟙 X.as := rfl

@[simp]
lemma toHom_comp {X Y Z : SquareDouble C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    toHom (f ≫ g) = toHom f ≫ toHom g := rfl

@[simp]
lemma toHom_ofHom {X Y : C} (f : X ⟶ Y) : toHom (ofHom f) = f := rfl

@[simp]
lemma ofHom_toHom {X Y : SquareDouble C} (f : X ⟶ Y) : ofHom (toHom f) = f := rfl

/-- Strict double category structure on `SquareDouble C` (`𝕊q(C)`). -/
instance instStrictDoubleCategory : StrictDoubleCategory.{0, v₁, v₁} (SquareDouble C) where
  Pro X Y := X.as ⟶ Y.as
  hId X := 𝟙 X.as
  hComp m n := m ≫ n
  hId_hComp m := Category.id_comp m
  hComp_hId m := Category.comp_id m
  hComp_assoc m n p := Category.assoc m n p
  Sq m u v m' := PLift (toHom u ≫ m' = m ≫ toHom v)
  vIdSq m := ⟨(Category.id_comp m).trans (Category.comp_id m).symm⟩
  vCompSq {X Y X' Y' X'' Y''} {m m' m''} {u v u' v'} α β :=
    ⟨by
      rw [toHom_comp, toHom_comp, Category.assoc, β.down, ← Category.assoc,
        α.down, Category.assoc]⟩
  vIdSq_vCompSq _ := heq_of_cast_eq (by simp) (Subsingleton.elim _ _)
  vCompSq_vIdSq _ := heq_of_cast_eq (by simp) (Subsingleton.elim _ _)
  vCompSq_assoc _ _ _ := heq_of_cast_eq (by simp only [Category.assoc]) (Subsingleton.elim _ _)
  hIdSq u := ⟨(Category.comp_id (toHom u)).trans (Category.id_comp _).symm⟩
  hIdSq_id _ := Subsingleton.elim _ _
  hIdSq_comp _ _ := Subsingleton.elim _ _
  hCompSq α γ := ⟨by rw [← Category.assoc, α.down, Category.assoc, γ.down, Category.assoc]⟩
  hIdSq_hCompSq _ := heq_of_cast_eq (by simp) (Subsingleton.elim _ _)
  hCompSq_hIdSq _ := heq_of_cast_eq (by simp) (Subsingleton.elim _ _)
  hCompSq_assoc _ _ _ := heq_of_cast_eq (by simp only [Category.assoc]) (Subsingleton.elim _ _)
  hCompSq_vIdSq _ _ := Subsingleton.elim _ _
  interchange _ _ _ _ := Subsingleton.elim _ _

/-- Commutativity equation `toHom u ≫ m' = m ≫ toHom v` extracted from a square in
`SquareDouble C`. -/
lemma sq_w {X Y X' Y' : SquareDouble C} {m : Pro X Y} {u : X ⟶ X'} {v : Y ⟶ Y'}
    {m' : Pro X' Y'} (α : Sq m u v m') :
    toHom u ≫ (m' : X'.as ⟶ Y'.as) = (m : X.as ⟶ Y.as) ≫ toHom v :=
  α.down

/-- Construct a square in `SquareDouble C` from the commutativity equation
`toHom u ≫ m' = m ≫ toHom v`. -/
def mkSq {X Y X' Y' : SquareDouble C} {m : Pro X Y} {u : X ⟶ X'} {v : Y ⟶ Y'}
    {m' : Pro X' Y'} (w : toHom u ≫ (m' : X'.as ⟶ Y'.as) = (m : X.as ⟶ Y.as) ≫ toHom v) :
    Sq m u v m' :=
  ⟨w⟩

/-- Squares with fixed boundary in `SquareDouble C` form a subsingleton. -/
instance instSubsingletonSq {X Y X' Y' : SquareDouble C}
    (m : Pro X Y) (u : X ⟶ X') (v : Y ⟶ Y') (m' : Pro X' Y') :
    Subsingleton (Sq m u v m') :=
  inferInstanceAs (Subsingleton (PLift _))

/-- Every horizontal hom-category of `HorBicat (SquareDouble C)` is discrete. -/
instance instIsDiscreteHorHom (a b : HorBicat (SquareDouble C)) : IsDiscrete (a ⟶ b) where
  subsingleton _ _ := inferInstanceAs (Subsingleton (PLift _))
  eq_of_hom {m m'} α := by
    have hw : 𝟙 a.as.as ≫ HorBicat.toPro m' = HorBicat.toPro m ≫ 𝟙 b.as.as := α.down
    exact (Category.comp_id (HorBicat.toPro m)).symm.trans (hw.symm.trans (Category.id_comp _))

/-- `HorBicat (SquareDouble C)` is locally discrete (`Bicategory.IsLocallyDiscrete`). -/
instance instIsLocallyDiscreteHorBicat :
    Bicategory.IsLocallyDiscrete (HorBicat (SquareDouble C)) :=
  fun a b ↦ instIsDiscreteHorHom a b

/-- Every vertical hom-category of `VerBicat (SquareDouble C)` is discrete. -/
instance instIsDiscreteVerHom (a b : VerBicat (SquareDouble C)) : IsDiscrete (a ⟶ b) where
  subsingleton _ _ := inferInstanceAs (Subsingleton (PLift _))
  eq_of_hom {u v} α := by
    have hw : toHom u ≫ 𝟙 b.as.as.as = 𝟙 a.as.as.as ≫ toHom v := α.down
    exact (Category.comp_id (toHom u)).symm.trans (hw.trans (Category.id_comp (toHom v)))

/-- `VerBicat (SquareDouble C)` is locally discrete (`Bicategory.IsLocallyDiscrete`). -/
instance instIsLocallyDiscreteVerBicat :
    Bicategory.IsLocallyDiscrete (VerBicat (SquareDouble C)) :=
  fun a b ↦ instIsDiscreteVerHom a b

@[simp]
lemma ofHom_id (X : C) : ofHom (𝟙 X) = 𝟙 (mk X) := rfl

@[simp]
lemma ofHom_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ofHom (f ≫ g) = ofHom f ≫ ofHom g := rfl

@[simp]
lemma hId_eq (X : SquareDouble C) : hId X = 𝟙 X.as := rfl

@[simp]
lemma hComp_eq {X Y Z : SquareDouble C} (m : Pro X Y) (n : Pro Y Z) :
    hComp m n = (m : X.as ⟶ Y.as) ≫ (n : Y.as ⟶ Z.as) := rfl

/-- `SquareDouble C` inherits `Nontrivial` from `C`. -/
instance instNontrivial [Nontrivial C] : Nontrivial (SquareDouble C) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne C
  exact ⟨mk x, mk y, fun h ↦ hxy (congrArg SquareDouble.as h)⟩

end Category

/-- `SquareDouble (Type u)` is nontrivial (`PEmpty ≠ PUnit`). -/
instance instNontrivialType : Nontrivial (SquareDouble (Type u)) :=
  ⟨mk (ULift.{u} PEmpty), mk (ULift.{u} PUnit), fun h ↦ by
    have hEq : ULift.{u} PEmpty = ULift.{u} PUnit := congrArg SquareDouble.as h
    exact PEmpty.elim (cast hEq.symm ⟨PUnit.unit⟩).down⟩

end SquareDouble

/-- Object carrier of the relational strict double category `RelDouble.{u}` (`ℝel`), whose objects
are types `X : Type u`, vertical morphisms are functions `X → Y`, horizontal proarrows are binary
relations `R : X → Y → Prop` composed by relational composition with `Eq` as units, and squares are
implication witnesses `PLift (∀ x y, R x y → R' (u x) (v y))`. -/
@[ext]
structure RelDouble : Type (u + 1) where
  /-- Wrap a type `X : Type u` as an object of `RelDouble.{u}`. -/
  mk ::
  /-- Underlying type in `Type u`. -/
  as : Type u

namespace RelDouble

@[simp] lemma mk_as (X : RelDouble.{u}) : mk X.as = X := rfl

/-- `RelDouble.{u}` is nontrivial (`PEmpty ≠ PUnit`). -/
instance instNontrivial : Nontrivial RelDouble.{u} :=
  ⟨mk (ULift.{u} PEmpty), mk (ULift.{u} PUnit), fun h ↦ by
    have hEq : ULift.{u} PEmpty = ULift.{u} PUnit := congrArg RelDouble.as h
    exact PEmpty.elim (cast hEq.symm ⟨PUnit.unit⟩).down⟩

/-- Vertical category structure on `RelDouble.{u}` with functions `X.as → Y.as` as morphisms. -/
instance instCategory : Category.{u} RelDouble.{u} where
  Hom X Y := X.as → Y.as
  id _ x := x
  comp f g x := g (f x)

/-- Relational composition `(R ⊙ S) x z ↔ ∃ y, R x y ∧ S y z` of binary relations. -/
def relComp {X Y Z : Type u} (R : X → Y → Prop) (S : Y → Z → Prop) : X → Z → Prop :=
  fun x z ↦ ∃ y, R x y ∧ S y z

@[simp]
lemma relComp_apply {X Y Z : Type u} (R : X → Y → Prop) (S : Y → Z → Prop) (x : X) (z : Z) :
    relComp R S x z ↔ ∃ y, R x y ∧ S y z := Iff.rfl

@[simp]
lemma eq_relComp {X Y : Type u} (R : X → Y → Prop) : relComp Eq R = R := by
  funext x y
  exact propext ⟨fun ⟨_, h₁, h₂⟩ ↦ h₁ ▸ h₂, fun h ↦ ⟨x, rfl, h⟩⟩

@[simp]
lemma relComp_eq {X Y : Type u} (R : X → Y → Prop) : relComp R Eq = R := by
  funext x y
  exact propext ⟨fun ⟨_, h₁, h₂⟩ ↦ h₂ ▸ h₁, fun h ↦ ⟨y, h, rfl⟩⟩

/-- Strict associativity of relational composition `relComp`. -/
lemma relComp_assoc {W X Y Z : Type u}
    (R : W → X → Prop) (S : X → Y → Prop) (T : Y → Z → Prop) :
    relComp (relComp R S) T = relComp R (relComp S T) := by
  funext w z
  exact propext
    ⟨fun ⟨y, ⟨x, hR, hS⟩, hT⟩ ↦ ⟨x, hR, y, hS, hT⟩,
     fun ⟨x, hR, y, hS, hT⟩ ↦ ⟨y, ⟨x, hR, hS⟩, hT⟩⟩

/-- Strict double category structure on `RelDouble.{u}` (`ℝel`). -/
instance instStrictDoubleCategory : StrictDoubleCategory.{0, u, u} RelDouble.{u} where
  Pro X Y := X.as → Y.as → Prop
  hId _ := Eq
  hComp R S := relComp R S
  hId_hComp R := eq_relComp R
  hComp_hId R := relComp_eq R
  hComp_assoc R S T := relComp_assoc R S T
  Sq R u v R' := PLift (∀ x y, R x y → R' (u x) (v y))
  vIdSq _ := ⟨fun _ _ h ↦ h⟩
  vCompSq α β := ⟨fun x y h ↦ β.down _ _ (α.down x y h)⟩
  vIdSq_vCompSq _ := HEq.rfl
  vCompSq_vIdSq _ := HEq.rfl
  vCompSq_assoc _ _ _ := HEq.rfl
  hIdSq u := ⟨fun _ _ h ↦ congrArg u h⟩
  hIdSq_id _ := Subsingleton.elim _ _
  hIdSq_comp _ _ := Subsingleton.elim _ _
  hCompSq α γ := ⟨fun _ _ ⟨y, hR, hS⟩ ↦ ⟨_, α.down _ y hR, γ.down y _ hS⟩⟩
  hIdSq_hCompSq _ := heq_of_cast_eq (by simp) (Subsingleton.elim _ _)
  hCompSq_hIdSq _ := heq_of_cast_eq (by simp) (Subsingleton.elim _ _)
  hCompSq_assoc _ _ _ := heq_of_cast_eq (by simp only [relComp_assoc]) (Subsingleton.elim _ _)
  hCompSq_vIdSq _ _ := Subsingleton.elim _ _
  interchange _ _ _ _ := Subsingleton.elim _ _

/-- Squares with fixed boundary in `RelDouble.{u}` form a subsingleton (thin double category). -/
instance instSubsingletonSq {X Y X' Y' : RelDouble.{u}}
    (R : Pro X Y) (u : X ⟶ X') (v : Y ⟶ Y') (R' : Pro X' Y') :
    Subsingleton (Sq R u v R') :=
  inferInstanceAs (Subsingleton (PLift _))

/-- Every horizontal hom-category of `HorBicat RelDouble.{u}` is thin (poset-enriched). -/
instance instSubsingletonHorHom {a b : HorBicat RelDouble.{u}} (R S : a ⟶ b) :
    Subsingleton (R ⟶ S) :=
  inferInstanceAs (Subsingleton (PLift _))

@[simp]
lemma hId_eq (X : RelDouble.{u}) : hId X = Eq := rfl

@[simp]
lemma hComp_eq {X Y Z : RelDouble.{u}} (R : Pro X Y) (S : Pro Y Z) :
    hComp R S = relComp R S := rfl

end RelDouble

end CategoryTheory
