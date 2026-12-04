module

public import PaperLib.Algebra.Quantale.LawvereModule
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic

/-!
# The Lawvere-Quantale Weighted Relational Category

This module formalizes the Lawvere-quantale weighted relational category `Quantale.LawvereRel`
($\mathbb{L}\mathsf{Rel}$), whose objects are `u`-small types and whose morphisms are
`[0, ∞]`-valued relations composed by tropical matrix multiplication (inf-plus convolution).

## Main declarations

- `Quantale.LawvereRel`, `Quantale.LawvereRel.of`, `Quantale.LawvereRel.Hom`,
  `Quantale.LawvereRel.id`, `Quantale.LawvereRel.comp`, `Quantale.LawvereRel.instCategory`,
  `Quantale.LawvereRel.hom_ext`, `Quantale.LawvereRel.id_entry`, `Quantale.LawvereRel.comp_entry`:
  category structure on `[0, ∞]`-weighted relations.
- `Quantale.LawvereRel.instPartialOrder`, `Quantale.LawvereRel.instCompleteLattice`,
  `Quantale.LawvereRel.instAddCommMonoid`: pointwise complete lattice and tropical commutative
  monoid (`0 := ⊤`, `f + g := min f g`) on hom-sets.
- `Quantale.LawvereRel.ofFun`, `Quantale.LawvereRel.ofEquiv`: graph embedding of functions and
  induced isomorphisms from carrier equivalences.
- `Quantale.LawvereRel.instMonoidalCategory`, `Quantale.LawvereRel.instSymmetricCategory`,
  `Quantale.LawvereRel.ihomFunctor`, `Quantale.LawvereRel.curryEquiv`,
  `Quantale.LawvereRel.instMonoidalClosed`, `Quantale.LawvereRel.ihom_obj_carrier`,
  `Quantale.LawvereRel.curry_entry`, `Quantale.LawvereRel.uncurry_entry`,
  `Quantale.LawvereRel.ev_entry`: symmetric monoidal closed structure with tensor product
  `X × Y`, unit `PUnit`, and internal hom `X ⟹ Z = X × Z`.
-/

@[expose] public section

universe u

namespace Quantale

open CategoryTheory MonoidalCategory
open scoped ENNReal

/-- Objects of the Lawvere-quantale weighted relational category $\mathbb{L}\mathsf{Rel}$:
`u`-small types serving as indices for `[0, ∞]`-valued relations (matrices). -/
structure LawvereRel : Type (u + 1) where
  /-- Underlying carrier type of indices. -/
  carrier : Type u

namespace LawvereRel

/-- Wrap a type `X : Type u` as an object of `LawvereRel.{u}`. -/
def of (X : Type u) : LawvereRel.{u} := ⟨X⟩

/-- Carrier of `LawvereRel.of X`. -/
@[simp]
theorem of_carrier (X : Type u) : (of X).carrier = X := rfl

/-- Morphisms in `LawvereRel`: `[0, ∞]`-weighted relations `X.carrier → Y.carrier → ℝ≥0∞`. -/
@[ext]
structure Hom (X Y : LawvereRel.{u}) : Type u where
  /-- Matrix entry `f(a, b) ∈ [0, ∞]`. -/
  entry : X.carrier → Y.carrier → ℝ≥0∞

/-- Identity weighted relation on `X`: `0` on the diagonal and `⊤` off the diagonal. -/
noncomputable def id (X : LawvereRel.{u}) : Hom X X where
  entry a b := @ite _ (a = b) (Classical.propDecidable _) 0 ⊤

/-- Composition of weighted relations via tropical matrix multiplication
`(f ≫ g)(a, c) = ⨅ b, f(a, b) + g(b, c)`. -/
noncomputable def comp {X Y Z : LawvereRel.{u}} (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  entry a c := ⨅ b : Y.carrier, f.entry a b + g.entry b c

/-- Category instance on `LawvereRel.{u}`. -/
noncomputable instance instCategory : Category.{u, u + 1} LawvereRel.{u} where
  Hom := Hom
  id := LawvereRel.id
  comp := LawvereRel.comp
  id_comp f := by
    classical
    ext a c
    simp only [comp, LawvereRel.id]
    refine le_antisymm (iInf_le_of_le a (by simp)) (le_iInf fun b => ?_)
    by_cases h : a = b
    · subst h; simp
    · simp [h]
  comp_id f := by
    classical
    ext a c
    simp only [comp, LawvereRel.id]
    refine le_antisymm (iInf_le_of_le c (by simp)) (le_iInf fun b => ?_)
    by_cases h : b = c
    · subst h; simp
    · simp [h]
  assoc f g h := by
    ext a d
    simp only [comp]
    calc
      (⨅ c, (⨅ b, f.entry a b + g.entry b c) + h.entry c d)
          = ⨅ c, ⨅ b, (f.entry a b + g.entry b c) + h.entry c d :=
            iInf_congr fun _ => ENNReal.iInf_add
      _ = ⨅ b, ⨅ c, f.entry a b + (g.entry b c + h.entry c d) := by
            rw [iInf_comm]; exact iInf_congr fun _ => iInf_congr fun _ => add_assoc _ _ _
      _ = ⨅ b, f.entry a b + ⨅ c, g.entry b c + h.entry c d :=
            iInf_congr fun _ => ENNReal.add_iInf.symm

/-- Extensionality for morphisms in `LawvereRel`. -/
@[ext]
theorem hom_ext {X Y : LawvereRel.{u}} {f g : X ⟶ Y}
    (h : ∀ a b, f.entry a b = g.entry a b) : f = g :=
  Hom.ext (funext fun a => funext fun b => h a b)

/-- Entry formula for the identity morphism in `LawvereRel`. -/
theorem id_entry (X : LawvereRel.{u}) (a b : X.carrier) [Decidable (a = b)] :
    Hom.entry (𝟙 X) a b = if a = b then 0 else ⊤ := by
  classical
  by_cases h : a = b <;> simp [CategoryStruct.id, LawvereRel.id, h]

/-- Diagonal entry of the identity morphism in `LawvereRel`. -/
@[simp]
theorem id_entry_self (X : LawvereRel.{u}) (a : X.carrier) : Hom.entry (𝟙 X) a a = 0 := by
  classical simp [id_entry]

/-- Off-diagonal entry of the identity morphism in `LawvereRel`. -/
theorem id_entry_of_ne {X : LawvereRel.{u}} {a b : X.carrier} (h : a ≠ b) :
    Hom.entry (𝟙 X) a b = ⊤ := by
  classical simp [id_entry, h]

/-- Entry formula for morphism composition in `LawvereRel`. -/
@[simp]
theorem comp_entry {X Y Z : LawvereRel.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (a : X.carrier) (c : Z.carrier) :
    (f ≫ g).entry a c = ⨅ b : Y.carrier, f.entry a b + g.entry b c := rfl

/-! ### Pointwise complete lattice and tropical additive monoid on hom-sets -/

/-- Pointwise partial order on weighted relations `X ⟶ Y`. -/
instance instPartialOrder (X Y : LawvereRel.{u}) : PartialOrder (X ⟶ Y) :=
  PartialOrder.lift Hom.entry fun _ _ h => hom_ext fun a b => congrFun (congrFun h a) b

/-- Pointwise order characterization on `LawvereRel` morphisms. -/
@[simp]
theorem le_iff {X Y : LawvereRel.{u}} {f g : X ⟶ Y} :
    f ≤ g ↔ ∀ a b, f.entry a b ≤ g.entry a b := Iff.rfl

/-- Pointwise complete lattice structure on weighted relations `X ⟶ Y`. -/
noncomputable instance instCompleteLattice (X Y : LawvereRel.{u}) : CompleteLattice (X ⟶ Y) where
  sup f g := ⟨fun a b => f.entry a b ⊔ g.entry a b⟩
  le_sup_left _ _ _ _ := le_sup_left
  le_sup_right _ _ _ _ := le_sup_right
  sup_le _ _ _ hf hg a b := sup_le (hf a b) (hg a b)
  inf f g := ⟨fun a b => f.entry a b ⊓ g.entry a b⟩
  inf_le_left _ _ _ _ := inf_le_left
  inf_le_right _ _ _ _ := inf_le_right
  le_inf _ _ _ hf hg a b := le_inf (hf a b) (hg a b)
  sSup S := ⟨fun a b => ⨆ f ∈ S, f.entry a b⟩
  isLUB_sSup _ := ⟨fun f hf _ _ => le_iSup₂_of_le f hf le_rfl,
    fun _ hg a b => iSup₂_le fun _ hf => hg hf a b⟩
  sInf S := ⟨fun a b => ⨅ f ∈ S, f.entry a b⟩
  isGLB_sInf _ := ⟨fun f hf _ _ => iInf₂_le_of_le f hf le_rfl,
    fun _ hg a b => le_iInf₂ fun _ hf => hg hf a b⟩
  top := ⟨fun _ _ => ⊤⟩
  le_top _ _ _ := le_top
  bot := ⟨fun _ _ => 0⟩
  bot_le _ _ _ := zero_le

/-- Pointwise `iInf` formula on `LawvereRel` morphisms. -/
@[simp]
theorem iInf_entry {ι : Sort*} {X Y : LawvereRel.{u}} (f : ι → (X ⟶ Y))
    (a : X.carrier) (b : Y.carrier) :
    (⨅ i, f i).entry a b = ⨅ i, (f i).entry a b := by
  change (⨅ g ∈ Set.range f, g.entry a b) = ⨅ i, (f i).entry a b
  rw [iInf_range]

/-- Tropical commutative additive monoid on `LawvereRel` morphisms: `0` is constantly `⊤` and
`f + g` is pointwise `min`. -/
noncomputable instance instAddCommMonoid (X Y : LawvereRel.{u}) : AddCommMonoid (X ⟶ Y) where
  zero := ⟨fun _ _ => ⊤⟩
  add f g := ⟨fun a b => min (f.entry a b) (g.entry a b)⟩
  add_assoc _ _ _ := hom_ext fun _ _ => min_assoc _ _ _
  zero_add _ := hom_ext fun _ _ => min_eq_right le_top
  add_zero _ := hom_ext fun _ _ => min_eq_left le_top
  add_comm _ _ := hom_ext fun _ _ => min_comm _ _
  nsmul n f := match n with | 0 => ⟨fun _ _ => ⊤⟩ | _ + 1 => f
  nsmul_zero _ := rfl
  nsmul_succ n _ := by
    cases n with
    | zero => exact hom_ext fun _ _ => (min_eq_right le_top).symm
    | succ _ => exact hom_ext fun _ _ => (min_self _).symm

/-- Entry formula for the tropical zero morphism in `LawvereRel`. -/
@[simp]
theorem zero_entry (X Y : LawvereRel.{u}) (a : X.carrier) (b : Y.carrier) :
    (0 : X ⟶ Y).entry a b = ⊤ := rfl

/-- Entry formula for tropical addition of morphisms in `LawvereRel`. -/
@[simp]
theorem add_entry {X Y : LawvereRel.{u}} (f g : X ⟶ Y) (a : X.carrier) (b : Y.carrier) :
    (f + g).entry a b = min (f.entry a b) (g.entry a b) := rfl

/-! ### Functional relations, symmetric monoidal structure, and closedness -/

/-- Graph of a function `φ : X.carrier → Y.carrier` as a morphism in `LawvereRel`. -/
noncomputable def ofFun {X Y : LawvereRel.{u}} (φ : X.carrier → Y.carrier) : X ⟶ Y where
  entry a b := @ite _ (φ a = b) (Classical.propDecidable _) 0 ⊤

/-- Entry formula for `LawvereRel.ofFun`. -/
theorem ofFun_entry {X Y : LawvereRel.{u}} (φ : X.carrier → Y.carrier)
    (a : X.carrier) (b : Y.carrier) [Decidable (φ a = b)] :
    (ofFun φ).entry a b = if φ a = b then 0 else ⊤ := by
  classical
  by_cases h : φ a = b <;> simp [ofFun, h]

/-- `ofFun` preserves identities. -/
@[simp]
theorem ofFun_id (X : LawvereRel.{u}) : ofFun (fun a : X.carrier => a) = 𝟙 X := by
  classical exact hom_ext fun a b => by rw [ofFun_entry, id_entry]

/-- Precomposition with `ofFun φ` substitutes `φ` in the first argument. -/
theorem ofFun_comp_entry {X Y Z : LawvereRel.{u}} (φ : X.carrier → Y.carrier) (g : Y ⟶ Z)
    (a : X.carrier) (c : Z.carrier) :
    (ofFun φ ≫ g).entry a c = g.entry (φ a) c := by
  classical
  simp only [comp_entry, ofFun_entry]
  refine le_antisymm (iInf_le_of_le (φ a) (by simp)) (le_iInf fun b => ?_)
  by_cases h : φ a = b
  · subst h; simp
  · simp [h]

/-- `ofFun` preserves function composition. -/
theorem ofFun_comp {X Y Z : LawvereRel.{u}}
    (φ : X.carrier → Y.carrier) (ψ : Y.carrier → Z.carrier) :
    ofFun φ ≫ ofFun ψ = ofFun (ψ ∘ φ) := by
  classical
  exact hom_ext fun a c => by rw [ofFun_comp_entry, ofFun_entry, ofFun_entry]; rfl

/-- Every equivalence of carrier types induces an isomorphism in `LawvereRel`. -/
noncomputable def ofEquiv {X Y : LawvereRel.{u}} (e : X.carrier ≃ Y.carrier) : X ≅ Y where
  hom := ofFun e
  inv := ofFun e.symm
  hom_inv_id := by
    classical
    rw [ofFun_comp]
    exact hom_ext fun a b => by rw [ofFun_entry, id_entry]; simp
  inv_hom_id := by
    classical
    rw [ofFun_comp]
    exact hom_ext fun a b => by rw [ofFun_entry, id_entry]; simp

/-- Forward morphism of `ofEquiv`. -/
@[simp]
theorem ofEquiv_hom {X Y : LawvereRel.{u}} (e : X.carrier ≃ Y.carrier) :
    (ofEquiv e).hom = ofFun e := rfl

/-- Inverse morphism of `ofEquiv`. -/
@[simp]
theorem ofEquiv_inv {X Y : LawvereRel.{u}} (e : X.carrier ≃ Y.carrier) :
    (ofEquiv e).inv = ofFun e.symm := rfl

/-- Entry formula for postcomposition with `(ofEquiv e).hom`. -/
theorem comp_ofEquiv_hom_entry {X Y Z : LawvereRel.{u}} (f : X ⟶ Y)
    (e : Y.carrier ≃ Z.carrier) (a : X.carrier) (c : Z.carrier) :
    (f ≫ (ofEquiv e).hom).entry a c = f.entry a (e.symm c) := by
  classical
  simp only [ofEquiv_hom, comp_entry, ofFun_entry]
  refine le_antisymm (iInf_le_of_le (e.symm c) (by simp)) (le_iInf fun b => ?_)
  by_cases h : e b = c
  · have hb : b = e.symm c := by rw [← h, e.symm_apply_apply]
    subst hb; simp
  · simp [h]

/-- Monoidal category structure on `LawvereRel.{u}` with Cartesian product of carriers as tensor
product and `PUnit` as monoidal unit. -/
noncomputable instance instMonoidalCategory : MonoidalCategory LawvereRel.{u} where
  tensorObj X Y := ⟨X.carrier × Y.carrier⟩
  tensorUnit := ⟨PUnit.{u + 1}⟩
  tensorHom f g := ⟨fun a b => f.entry a.1 b.1 + g.entry a.2 b.2⟩
  whiskerLeft X _ _ g := ⟨fun a b => Hom.entry (𝟙 X) a.1 b.1 + g.entry a.2 b.2⟩
  whiskerRight f Y := ⟨fun a b => f.entry a.1 b.1 + Hom.entry (𝟙 Y) a.2 b.2⟩
  associator X Y Z := ofEquiv (Equiv.prodAssoc X.carrier Y.carrier Z.carrier)
  leftUnitor X := ofEquiv (Equiv.punitProd X.carrier)
  rightUnitor X := ofEquiv (Equiv.prodPUnit X.carrier)
  tensorHom_def {X₁ Y₁ X₂ Y₂} f g := by
    classical
    ext ⟨a₁, a₂⟩ ⟨c₁, c₂⟩
    change f.entry a₁ c₁ + g.entry a₂ c₂ =
      ⨅ b : Y₁.carrier × X₂.carrier,
        (f.entry a₁ b.1 + Hom.entry (𝟙 X₂) a₂ b.2) + (Hom.entry (𝟙 Y₁) b.1 c₁ + g.entry b.2 c₂)
    refine le_antisymm (le_iInf fun ⟨b₁, b₂⟩ => ?_) ?_
    · by_cases h₁ : b₁ = c₁
      · subst h₁
        by_cases h₂ : a₂ = b₂
        · subst h₂; simp
        · simp [id_entry, h₂]
      · simp [id_entry, h₁]
    · exact iInf_le_of_le (c₁, a₂) (by simp)
  id_tensorHom_id X Y := by
    classical
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    change Hom.entry (𝟙 X) a₁ b₁ + Hom.entry (𝟙 Y) a₂ b₂ =
      Hom.entry (𝟙 (⟨X.carrier × Y.carrier⟩ : LawvereRel.{u})) (a₁, a₂) (b₁, b₂)
    rw [id_entry, id_entry, id_entry]
    by_cases h₁ : a₁ = b₁ <;> by_cases h₂ : a₂ = b₂ <;> simp [h₁, h₂]
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    ext ⟨a₁, a₂⟩ ⟨c₁, c₂⟩
    change (⨅ b : _ × _,
        (f₁.entry a₁ b.1 + f₂.entry a₂ b.2) + (g₁.entry b.1 c₁ + g₂.entry b.2 c₂)) =
      (⨅ b₁, f₁.entry a₁ b₁ + g₁.entry b₁ c₁) +
        (⨅ b₂, f₂.entry a₂ b₂ + g₂.entry b₂ c₂)
    calc
      (⨅ b : _ × _,
          (f₁.entry a₁ b.1 + f₂.entry a₂ b.2) + (g₁.entry b.1 c₁ + g₂.entry b.2 c₂))
          = ⨅ b₁, ⨅ b₂,
              (f₁.entry a₁ b₁ + g₁.entry b₁ c₁) + (f₂.entry a₂ b₂ + g₂.entry b₂ c₂) := by
            rw [iInf_prod]; exact iInf_congr fun _ => iInf_congr fun _ => by ac_rfl
      _ = (⨅ b₁, f₁.entry a₁ b₁ + g₁.entry b₁ c₁) +
            (⨅ b₂, f₂.entry a₂ b₂ + g₂.entry b₂ c₂) := by
            rw [ENNReal.iInf_add]; exact iInf_congr fun _ => ENNReal.add_iInf.symm
  whiskerLeft_id X Y := by
    classical
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    change Hom.entry (𝟙 X) a₁ b₁ + Hom.entry (𝟙 Y) a₂ b₂ =
      Hom.entry (𝟙 (⟨X.carrier × Y.carrier⟩ : LawvereRel.{u})) (a₁, a₂) (b₁, b₂)
    rw [id_entry, id_entry, id_entry]
    by_cases h₁ : a₁ = b₁ <;> by_cases h₂ : a₂ = b₂ <;> simp [h₁, h₂]
  id_whiskerRight X Y := by
    classical
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    change Hom.entry (𝟙 X) a₁ b₁ + Hom.entry (𝟙 Y) a₂ b₂ =
      Hom.entry (𝟙 (⟨X.carrier × Y.carrier⟩ : LawvereRel.{u})) (a₁, a₂) (b₁, b₂)
    rw [id_entry, id_entry, id_entry]
    by_cases h₁ : a₁ = b₁ <;> by_cases h₂ : a₂ = b₂ <;> simp [h₁, h₂]
  associator_naturality f₁ f₂ f₃ := by
    ext ⟨⟨a₁, a₂⟩, a₃⟩ ⟨b₁, ⟨b₂, b₃⟩⟩
    rw [comp_ofEquiv_hom_entry, ofEquiv_hom, ofFun_comp_entry]
    exact add_assoc _ _ _
  leftUnitor_naturality f := by
    ext ⟨u, a⟩ b
    rw [comp_ofEquiv_hom_entry, ofEquiv_hom, ofFun_comp_entry]
    change Hom.entry (𝟙 (⟨PUnit.{u + 1}⟩ : LawvereRel.{u})) u PUnit.unit + f.entry a b =
      f.entry a b
    cases u; simp
  rightUnitor_naturality f := by
    ext ⟨a, u⟩ b
    rw [comp_ofEquiv_hom_entry, ofEquiv_hom, ofFun_comp_entry]
    change f.entry a b + Hom.entry (𝟙 (⟨PUnit.{u + 1}⟩ : LawvereRel.{u})) u PUnit.unit =
      f.entry a b
    cases u; simp
  pentagon W X Y Z := by
    classical
    have hR : ∀ {A B : LawvereRel.{u}} (φ : A.carrier → B.carrier) (C : LawvereRel.{u}),
        ({ entry := fun a b => (ofFun φ).entry a.1 b.1 + Hom.entry (𝟙 C) a.2 b.2 } :
          (⟨A.carrier × C.carrier⟩ : LawvereRel.{u}) ⟶ ⟨B.carrier × C.carrier⟩) =
        ofFun (Prod.map φ _root_.id) := by
      intro A B φ C; ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
      change (ofFun φ).entry a₁ b₁ + Hom.entry (𝟙 C) a₂ b₂ =
        (ofFun (Prod.map φ _root_.id)).entry (a₁, a₂) (b₁, b₂)
      rw [ofFun_entry, id_entry, ofFun_entry]
      by_cases h₁ : φ a₁ = b₁ <;> by_cases h₂ : a₂ = b₂ <;> simp [h₁, h₂]
    have hL : ∀ (A : LawvereRel.{u}) {B C : LawvereRel.{u}} (ψ : B.carrier → C.carrier),
        ({ entry := fun a b => Hom.entry (𝟙 A) a.1 b.1 + (ofFun ψ).entry a.2 b.2 } :
          (⟨A.carrier × B.carrier⟩ : LawvereRel.{u}) ⟶ ⟨A.carrier × C.carrier⟩) =
        ofFun (Prod.map _root_.id ψ) := by
      intro A B C ψ; ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
      change Hom.entry (𝟙 A) a₁ b₁ + (ofFun ψ).entry a₂ b₂ =
        (ofFun (Prod.map _root_.id ψ)).entry (a₁, a₂) (b₁, b₂)
      rw [id_entry, ofFun_entry, ofFun_entry]
      by_cases h₁ : a₁ = b₁ <;> by_cases h₂ : ψ a₂ = b₂ <;> simp [h₁, h₂]
    change (Hom.mk (X := ⟨((W.carrier × X.carrier) × Y.carrier) × Z.carrier⟩)
          (Y := ⟨(W.carrier × X.carrier × Y.carrier) × Z.carrier⟩)
          (fun a b => (ofFun (Equiv.prodAssoc W.carrier X.carrier Y.carrier)).entry a.1 b.1 +
            Hom.entry (𝟙 Z) a.2 b.2) ≫
        (ofFun (Equiv.prodAssoc W.carrier (X.carrier × Y.carrier) Z.carrier) ≫
          Hom.mk (X := ⟨W.carrier × (X.carrier × Y.carrier) × Z.carrier⟩)
            (Y := ⟨W.carrier × X.carrier × Y.carrier × Z.carrier⟩)
            (fun a b => Hom.entry (𝟙 W) a.1 b.1 +
              (ofFun (Equiv.prodAssoc X.carrier Y.carrier Z.carrier)).entry a.2 b.2))) =
      ofFun (Equiv.prodAssoc (W.carrier × X.carrier) Y.carrier Z.carrier) ≫
        ofFun (Equiv.prodAssoc W.carrier X.carrier (Y.carrier × Z.carrier))
    rw [hR, hL, ofFun_comp, ofFun_comp, ofFun_comp]
    rfl
  triangle X Y := by
    classical
    ext ⟨⟨x, u⟩, y⟩ ⟨x', y'⟩
    rw [ofEquiv_hom, ofFun_comp_entry]
    change Hom.entry (𝟙 X) x x' + (ofFun (Equiv.punitProd Y.carrier)).entry (u, y) y' =
      (ofFun (Equiv.prodPUnit X.carrier)).entry (x, u) x' + Hom.entry (𝟙 Y) y y'
    simp only [id_entry, ofFun_entry]
    rfl

/-- Carrier of the tensor product in `LawvereRel`. -/
@[simp]
theorem tensorObj_carrier (X Y : LawvereRel.{u}) :
    (X ⊗ Y).carrier = (X.carrier × Y.carrier) := rfl

/-- Carrier of the monoidal unit in `LawvereRel`. -/
@[simp]
theorem tensorUnit_carrier : (𝟙_ LawvereRel.{u}).carrier = PUnit.{u + 1} := rfl

/-- Entry formula for the tensor product of morphisms in `LawvereRel`. -/
@[simp]
theorem tensorHom_entry {X₁ Y₁ X₂ Y₂ : LawvereRel.{u}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (a : X₁.carrier × X₂.carrier) (b : Y₁.carrier × Y₂.carrier) :
    (f ⊗ₘ g).entry a b = f.entry a.1 b.1 + g.entry a.2 b.2 := rfl

/-- Entry formula for left whiskering in `LawvereRel`. -/
@[simp]
theorem whiskerLeft_entry (X : LawvereRel.{u}) {Y Z : LawvereRel.{u}} (g : Y ⟶ Z)
    (a : X.carrier × Y.carrier) (b : X.carrier × Z.carrier) :
    (X ◁ g).entry a b = Hom.entry (𝟙 X) a.1 b.1 + g.entry a.2 b.2 := rfl

/-- Entry formula for right whiskering in `LawvereRel`. -/
@[simp]
theorem whiskerRight_entry {X Y : LawvereRel.{u}} (f : X ⟶ Y) (Z : LawvereRel.{u})
    (a : X.carrier × Z.carrier) (b : Y.carrier × Z.carrier) :
    (f ▷ Z).entry a b = f.entry a.1 b.1 + Hom.entry (𝟙 Z) a.2 b.2 := rfl

/-- Left whiskering of a functional relation is functional. -/
theorem whiskerLeft_ofFun (X : LawvereRel.{u}) {Y Z : LawvereRel.{u}}
    (ψ : Y.carrier → Z.carrier) :
    X ◁ ofFun ψ = ofFun (X := X ⊗ Y) (Y := X ⊗ Z) (Prod.map _root_.id ψ) := by
  classical
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  rw [whiskerLeft_entry, id_entry, ofFun_entry, ofFun_entry]
  by_cases h₁ : a₁ = b₁ <;> by_cases h₂ : ψ a₂ = b₂ <;> simp [h₁, h₂]

/-- Right whiskering of a functional relation is functional. -/
theorem whiskerRight_ofFun {X Y : LawvereRel.{u}} (φ : X.carrier → Y.carrier)
    (Z : LawvereRel.{u}) :
    ofFun φ ▷ Z = ofFun (X := X ⊗ Z) (Y := Y ⊗ Z) (Prod.map φ _root_.id) := by
  classical
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  rw [whiskerRight_entry, ofFun_entry, id_entry, ofFun_entry]
  by_cases h₁ : φ a₁ = b₁ <;> by_cases h₂ : a₂ = b₂ <;> simp [h₁, h₂]

/-- Symmetric monoidal structure on `LawvereRel.{u}` given by swapping product factors. -/
noncomputable instance instSymmetricCategory : SymmetricCategory LawvereRel.{u} where
  braiding X Y := ofEquiv (Equiv.prodComm X.carrier Y.carrier)
  braiding_naturality_left f Z := by
    ext ⟨a₁, a₂⟩ ⟨b₂, b₁⟩
    rw [comp_ofEquiv_hom_entry, ofEquiv_hom, ofFun_comp_entry]
    exact add_comm _ _
  braiding_naturality_right X _ _ g := by
    ext ⟨a₁, a₂⟩ ⟨b₂, b₁⟩
    rw [comp_ofEquiv_hom_entry, ofEquiv_hom, ofFun_comp_entry]
    exact add_comm _ _
  hexagon_forward X Y Z := by
    change (ofFun (Equiv.prodAssoc X.carrier Y.carrier Z.carrier) ≫
        ofFun (Equiv.prodComm X.carrier (Y.carrier × Z.carrier)) ≫
        ofFun (Equiv.prodAssoc Y.carrier Z.carrier X.carrier)) =
      ofFun (Equiv.prodComm X.carrier Y.carrier) ▷ Z ≫
        ofFun (Equiv.prodAssoc Y.carrier X.carrier Z.carrier) ≫
        Y ◁ ofFun (Equiv.prodComm X.carrier Z.carrier)
    rw [whiskerRight_ofFun, whiskerLeft_ofFun, ofFun_comp, ofFun_comp, ofFun_comp, ofFun_comp]
    rfl
  hexagon_reverse X Y Z := by
    change (ofFun (Equiv.prodAssoc X.carrier Y.carrier Z.carrier).symm ≫
        ofFun (Equiv.prodComm (X.carrier × Y.carrier) Z.carrier) ≫
        ofFun (Equiv.prodAssoc Z.carrier X.carrier Y.carrier).symm) =
      X ◁ ofFun (Equiv.prodComm Y.carrier Z.carrier) ≫
        ofFun (Equiv.prodAssoc X.carrier Z.carrier Y.carrier).symm ≫
        ofFun (Equiv.prodComm X.carrier Z.carrier) ▷ Y
    rw [whiskerLeft_ofFun, whiskerRight_ofFun, ofFun_comp, ofFun_comp, ofFun_comp, ofFun_comp]
    rfl
  symmetry X Y := by
    classical
    ext ⟨a, b⟩ ⟨c, d⟩
    change (ofFun (Equiv.prodComm X.carrier Y.carrier) ≫
      ofFun (Equiv.prodComm Y.carrier X.carrier)).entry (a, b) (c, d) =
      Hom.entry (𝟙 (X ⊗ Y)) (a, b) (c, d)
    rw [ofFun_comp_entry, ofFun_entry, id_entry]
    by_cases h : (a, b) = (c, d) <;> simp [h]

/-- Internal hom functor `X ⟹ -` on `LawvereRel.{u}`, sending `Z` to `⟨X.carrier × Z.carrier⟩`.
-/
noncomputable def ihomFunctor (X : LawvereRel.{u}) : LawvereRel.{u} ⥤ LawvereRel.{u} where
  obj Z := ⟨X.carrier × Z.carrier⟩
  map g := X ◁ g
  map_id Z := whiskerLeft_id X Z
  map_comp f g := whiskerLeft_comp X f g

/-- Currying equivalence `(X ⊗ Y ⟶ Z) ≃ (Y ⟶ (X ⟹ Z))` in `LawvereRel`. -/
def curryEquiv (X Y Z : LawvereRel.{u}) :
    (X ⊗ Y ⟶ Z) ≃ (Y ⟶ (ihomFunctor X).obj Z) where
  toFun f := ⟨fun b p => f.entry (p.1, b) p.2⟩
  invFun g := ⟨fun p c => g.entry p.2 (p.1, c)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Entry formula for `curryEquiv`. -/
@[simp]
theorem curryEquiv_entry {X Y Z : LawvereRel.{u}} (f : X ⊗ Y ⟶ Z)
    (b : Y.carrier) (p : X.carrier × Z.carrier) :
    (curryEquiv X Y Z f).entry b p = f.entry (p.1, b) p.2 := rfl

/-- Entry formula for `(curryEquiv X Y Z).symm`. -/
@[simp]
theorem curryEquiv_symm_entry {X Y Z : LawvereRel.{u}} (g : Y ⟶ (ihomFunctor X).obj Z)
    (p : X.carrier × Y.carrier) (c : Z.carrier) :
    ((curryEquiv X Y Z).symm g).entry p c = g.entry p.2 (p.1, c) := rfl

/-- Monoidal closed structure on `LawvereRel.{u}` with internal hom `X ⟹ Z = ⟨X × Z⟩`. -/
noncomputable instance instMonoidalClosed : MonoidalClosed LawvereRel.{u} where
  closed X :=
    { rightAdj := ihomFunctor X
      adj := Adjunction.mkOfHomEquiv
        { homEquiv := curryEquiv X
          homEquiv_naturality_left_symm := fun {Y' Y Z} h g => by
            classical
            ext ⟨a, b'⟩ c
            change (⨅ b : Y.carrier, h.entry b' b + g.entry b (a, c)) =
              ⨅ p : X.carrier × Y.carrier,
                (Hom.entry (𝟙 X) a p.1 + h.entry b' p.2) + g.entry p.2 (p.1, c)
            refine le_antisymm (le_iInf fun ⟨a', b⟩ => ?_) (le_iInf fun b => ?_)
            · by_cases ha : a = a'
              · subst ha; simpa using iInf_le (fun b => h.entry b' b + g.entry b (a, c)) b
              · simp [id_entry, ha]
            · exact iInf_le_of_le (a, b) (by simp)
          homEquiv_naturality_right := fun {Y Z W} f k => by
            classical
            ext b ⟨a, w⟩
            change (⨅ z : Z.carrier, f.entry (a, b) z + k.entry z w) =
              ⨅ p : X.carrier × Z.carrier,
                f.entry (p.1, b) p.2 + (Hom.entry (𝟙 X) p.1 a + k.entry p.2 w)
            refine le_antisymm (le_iInf fun ⟨a', z⟩ => ?_) (le_iInf fun z => ?_)
            · by_cases ha : a' = a
              · subst ha; simpa using iInf_le (fun z => f.entry (a', b) z + k.entry z w) z
              · simp [id_entry, ha]
            · exact iInf_le_of_le (a, z) (by simp) } }

/-- Carrier of the internal hom in `LawvereRel`. -/
@[simp]
theorem ihom_obj_carrier (X Z : LawvereRel.{u}) :
    ((ihom X).obj Z).carrier = (X.carrier × Z.carrier) := rfl

/-- Entry formula for currying in `LawvereRel`. -/
@[simp]
theorem curry_entry {X Y Z : LawvereRel.{u}} (f : X ⊗ Y ⟶ Z)
    (b : Y.carrier) (p : X.carrier × Z.carrier) :
    (MonoidalClosed.curry f).entry b p = f.entry (p.1, b) p.2 := by
  have h : MonoidalClosed.curry f = curryEquiv X Y Z f := by
    change (Adjunction.mkOfHomEquiv (F := tensorLeft X) (G := ihomFunctor X) _).homEquiv Y Z f =
      curryEquiv X Y Z f
    simp [Adjunction.mkOfHomEquiv_homEquiv]
  rw [h]; rfl

/-- Entry formula for uncurrying in `LawvereRel`. -/
@[simp]
theorem uncurry_entry {X Y Z : LawvereRel.{u}} (g : Y ⟶ (ihom X).obj Z)
    (p : X.carrier × Y.carrier) (c : Z.carrier) :
    (MonoidalClosed.uncurry g).entry p c = g.entry p.2 (p.1, c) := by
  have h : MonoidalClosed.uncurry g = (curryEquiv X Y Z).symm g := by
    change ((Adjunction.mkOfHomEquiv (F := tensorLeft X) (G := ihomFunctor X) _).homEquiv
      Y Z).symm g = (curryEquiv X Y Z).symm g
    simp [Adjunction.mkOfHomEquiv_homEquiv]
  rw [h]; rfl

/-- Entry formula for the evaluation morphism in `LawvereRel`. -/
theorem ev_entry (X Z : LawvereRel.{u}) (p : X.carrier × (X.carrier × Z.carrier)) (c : Z.carrier)
    [inst : Decidable (p.2 = (p.1, c))] :
    ((ihom.ev X).app Z).entry p c = if p.2 = (p.1, c) then 0 else ⊤ := by
  rw [← MonoidalClosed.uncurry_id_eq_ev]
  exact (uncurry_entry (𝟙 ((ihom X).obj Z)) p c).trans
    (@id_entry ((ihom X).obj Z) p.2 (p.1, c) inst)

end LawvereRel

end Quantale
