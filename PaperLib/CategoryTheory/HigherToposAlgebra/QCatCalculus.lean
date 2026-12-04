module

public import PaperLib.CategoryTheory.HigherToposAlgebra.HigherFoundations
public import PaperLib.CategoryTheory.InfinityCategory.OppositeDuality.Basic

import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
import TauCeti.AlgebraicTopology.SimplicialSet.Op

/-!
# Quasicategorical `2`-Cell and Adjunction Calculus

Develops the (under standard Lean axioms) calculus of `2`-morphisms, natural equivalences,
opposites,
and
$\infty$-adjunctions in `SSet.QCat`:

* **Bicategorical adjunction transport**: `CategoryTheory.Bicategory.Adjunction.ofIsoLeft` and
  `CategoryTheory.Bicategory.Adjunction.ofIsoRight`.
* **Vertex and `2`-cell bridge**: identifies `CatEnrichedOrdinary.homEquiv` with
  `(ihomObj₀Equiv _ _).symm`, constructs `2`-cells in `SSet.QCat` from edges and homotopies
  `X ⊗ Δ[1] ⟶ Y` (`SSet.qcatHom₂OfEdge`, `SSet.qcatHom₂OfHomotopy`) with strict
  compatibility for identities, `2`-simplices, whiskering, and homotopy-category components, and
  establishes `SSet.areNaturallyEquivalent_iff_nonempty_qcatIso`.
* **Contravariant invariance**: shows `SSet.Edge.opEquiv` preserves equivalences and proves
  `SSet.AreNaturallyEquivalent.opFunctor_map`.
* **Adjunction calculus**: proves composition, natural-equivalence transfer, uniqueness of left and
  right adjoints, and the strict `2`-functor `SSet.QCat.tensorLeftStrictPseudofunctor` giving
  `SSet.IsInfinityAdjunction.tensorLeft` together with its explicit component formula on homotopy
  categories.
-/

public section

section BicategoryTransport

open CategoryTheory Bicategory

/-- Transport a bicategorical adjunction along a `2`-isomorphism on the left adjoint. -/
def CategoryTheory.Bicategory.Adjunction.ofIsoLeft {ℬ : Type*} [Bicategory ℬ]
    {a b : ℬ} {f f' : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) (α : f ≅ f') : f' ⊣ g where
  unit := adj.unit ≫ (α.hom ▷ g)
  counit := (g ◁ α.inv) ≫ adj.counit
  left_triangle := by
    dsimp only [Bicategory.leftZigzag]
    have h1 : (adj.unit ≫ α.hom ▷ g) ▷ f' ⊗≫ f' ◁ (g ◁ α.inv ≫ adj.counit) =
        (𝟙 a ◁ α.inv) ≫ (adj.unit ▷ f ⊗≫ f ◁ adj.counit) ≫
          (α.hom ▷ 𝟙 b) := by
      calc
        _ = (adj.unit ▷ f' ≫ (α.hom ▷ g) ▷ f') ⊗≫
              (f' ◁ (g ◁ α.inv) ≫ f' ◁ adj.counit) := by
          rw [comp_whiskerRight, whiskerLeft_comp]
        _ = (adj.unit ▷ f' ≫ (f ≫ g) ◁ α.inv) ⊗≫
              (α.hom ▷ (g ≫ f) ≫ f' ◁ adj.counit) := by
          have hex : (α.hom ▷ (g ≫ f')) ≫ (f' ◁ (g ◁ α.inv)) =
              (f ◁ (g ◁ α.inv)) ≫ (α.hom ▷ (g ≫ f)) :=
            (whisker_exchange α.hom (g ◁ α.inv)).symm
          calc
            _ = adj.unit ▷ f' ⊗≫ ((α.hom ▷ (g ≫ f')) ≫ (f' ◁ (g ◁ α.inv))) ⊗≫
                  f' ◁ adj.counit := by
              bicategory
            _ = adj.unit ▷ f' ⊗≫ ((f ◁ (g ◁ α.inv)) ≫ (α.hom ▷ (g ≫ f))) ⊗≫
                  f' ◁ adj.counit := by
              rw [hex]
            _ = _ := by bicategory
        _ = (𝟙 a ◁ α.inv ≫ adj.unit ▷ f) ⊗≫
              (f ◁ adj.counit ≫ α.hom ▷ 𝟙 b) := by
          rw [← whisker_exchange adj.unit α.inv, whisker_exchange α.hom adj.counit]
        _ = _ := by bicategory
    have ht : adj.unit ▷ f ⊗≫ f ◁ adj.counit =
        (λ_ f).hom ≫ (ρ_ f).inv := adj.left_triangle
    rw [h1, ht]
    have h2 : (𝟙 a ◁ α.inv) ≫ ((λ_ f).hom ≫ (ρ_ f).inv) ≫ (α.hom ▷ 𝟙 b) =
        (λ_ f').hom ≫ (α.inv ≫ α.hom) ≫ (ρ_ f').inv := by bicategory
    rw [h2, Iso.inv_hom_id]
    bicategory
  right_triangle := by
    dsimp only [Bicategory.rightZigzag]
    calc
      _ = g ◁ adj.unit ⊗≫ ((g ◁ (α.hom ▷ g)) ⊗≫ ((g ◁ α.inv) ▷ g)) ⊗≫
            adj.counit ▷ g := by
        bicategory
      _ = g ◁ adj.unit ⊗≫ ((g ◁ (α.hom ≫ α.inv)) ▷ g) ⊗≫ adj.counit ▷ g := by
        rw [whiskerLeft_comp, comp_whiskerRight]; bicategory
      _ = g ◁ adj.unit ⊗≫ adj.counit ▷ g := by
        rw [Iso.hom_inv_id]; bicategory
      _ = (ρ_ g).hom ≫ (λ_ g).inv := adj.right_triangle

/-- Transport a bicategorical adjunction along a `2`-isomorphism on the right adjoint. -/
def CategoryTheory.Bicategory.Adjunction.ofIsoRight {ℬ : Type*} [Bicategory ℬ]
    {a b : ℬ} {f : a ⟶ b} {g g' : b ⟶ a} (adj : f ⊣ g) (β : g ≅ g') : f ⊣ g' where
  unit := adj.unit ≫ (f ◁ β.hom)
  counit := (β.inv ▷ f) ≫ adj.counit
  left_triangle := by
    dsimp only [Bicategory.leftZigzag]
    calc
      _ = adj.unit ▷ f ⊗≫ (((f ◁ β.hom) ▷ f) ⊗≫ (f ◁ (β.inv ▷ f))) ⊗≫
            f ◁ adj.counit := by
        bicategory
      _ = adj.unit ▷ f ⊗≫ (f ◁ ((β.hom ≫ β.inv) ▷ f)) ⊗≫ f ◁ adj.counit := by
        rw [comp_whiskerRight, whiskerLeft_comp]; bicategory
      _ = adj.unit ▷ f ⊗≫ f ◁ adj.counit := by
        rw [Iso.hom_inv_id]; bicategory
      _ = (λ_ f).hom ≫ (ρ_ f).inv := adj.left_triangle
  right_triangle := by
    dsimp only [Bicategory.rightZigzag]
    have h1 : g' ◁ (adj.unit ≫ f ◁ β.hom) ⊗≫ (β.inv ▷ f ≫ adj.counit) ▷ g' =
        (β.inv ▷ 𝟙 a) ≫ (g ◁ adj.unit ⊗≫ adj.counit ▷ g) ≫
          (𝟙 b ◁ β.hom) := by
      calc
        _ = (g' ◁ adj.unit ≫ g' ◁ (f ◁ β.hom)) ⊗≫
              ((β.inv ▷ f) ▷ g' ≫ adj.counit ▷ g') := by
          rw [whiskerLeft_comp, comp_whiskerRight]
        _ = (g' ◁ adj.unit ≫ β.inv ▷ (f ≫ g)) ⊗≫
              ((g ≫ f) ◁ β.hom ≫ adj.counit ▷ g') := by
          have hex : ((g' ≫ f) ◁ β.hom) ≫ ((β.inv ▷ f) ▷ g') =
              ((β.inv ▷ f) ▷ g) ≫ ((g ≫ f) ◁ β.hom) :=
            whisker_exchange (β.inv ▷ f) β.hom
          calc
            _ = g' ◁ adj.unit ⊗≫ (((g' ≫ f) ◁ β.hom) ≫ ((β.inv ▷ f) ▷ g')) ⊗≫
                  adj.counit ▷ g' := by
              bicategory
            _ = g' ◁ adj.unit ⊗≫ (((β.inv ▷ f) ▷ g) ≫ ((g ≫ f) ◁ β.hom)) ⊗≫
                  adj.counit ▷ g' := by
              rw [hex]
            _ = _ := by bicategory
        _ = (β.inv ▷ 𝟙 a ≫ g ◁ adj.unit) ⊗≫
              (adj.counit ▷ g ≫ 𝟙 b ◁ β.hom) := by
          rw [← whisker_exchange β.inv adj.unit, ← whisker_exchange adj.counit β.hom]
        _ = _ := by bicategory
    have ht : g ◁ adj.unit ⊗≫ adj.counit ▷ g =
        (ρ_ g).hom ≫ (λ_ g).inv := adj.right_triangle
    rw [h1, ht]
    have h2 : (β.inv ▷ 𝟙 a) ≫ ((ρ_ g).hom ≫ (λ_ g).inv) ≫ (𝟙 b ◁ β.hom) =
        (ρ_ g').hom ≫ (β.inv ≫ β.hom) ≫ (λ_ g').inv := by bicategory
    rw [h2, Iso.inv_hom_id]
    bicategory

end BicategoryTransport

open CategoryTheory Bicategory Limits Opposite Simplicial MonoidalCategory
  CartesianMonoidalCategory MonoidalClosed EnrichedCategory

universe u

namespace SSet

/-! ### 1. Products of quasicategories and general helpers -/

section Helpers

/-- The binary product of two quasicategories is a quasicategory. -/
lemma quasicategory_prod (A B : SSet.{u}) [Quasicategory A] [Quasicategory B] :
    Quasicategory (A ⊗ B) where
  hornFilling' _ _ σ₀ h0 hn := by
    obtain ⟨τ₁, hτ₁⟩ := Quasicategory.hornFilling h0 hn (σ₀ ≫ fst A B)
    obtain ⟨τ₂, hτ₂⟩ := Quasicategory.hornFilling h0 hn (σ₀ ≫ snd A B)
    exact ⟨lift τ₁ τ₂,
      CartesianMonoidalCategory.hom_ext _ _ (by simp [hτ₁]) (by simp [hτ₂])⟩

/-- Yoneda isomorphism criterion: a morphism inducing a bijection on all pre-hom-sets is an
isomorphism. -/
lemma isIso_of_bijective_comp {𝒞 : Type*} [Category* 𝒞] {x y : 𝒞} (f : x ⟶ y)
    (hf : ∀ z : 𝒞, Function.Bijective (fun (u : z ⟶ x) ↦ u ≫ f)) : IsIso f := by
  obtain ⟨g, hg⟩ := (hf y).2 (𝟙 y)
  dsimp only at hg
  refine ⟨g, (hf x).1 ?_, hg⟩
  dsimp only
  rw [Category.assoc, hg, Category.comp_id, Category.id_comp]

/-- Evaluating a constant simplicial map at a `0`-simplex returns the constant vertex. -/
lemma const_app_zero_apply {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (const (X := X) y).app (op ⦋0⦌) x = y := by
  have h0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
  rw [const_app, h0, op_id]
  exact Y.map_id (op ⦋0⦌) ▸ rfl

private lemma const_one_eq_σ_zero' :
    SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 := by
  ext i; fin_cases i <;> rfl

private lemma stdSimplex_δ_one_eq_const_zero :
    SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) =
      const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0) :=
  yonedaEquiv.injective (stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl)

private lemma stdSimplex_δ_zero_eq_const_one :
    SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) =
      const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 1) :=
  yonedaEquiv.injective (stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl)

private lemma whiskerLeft_stdSimplex_map_δ_one (X : SSet.{u}) :
    X ◁ SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) =
      fst X Δ[0] ≫ lift (𝟙 X) (const (stdSimplex.obj₀Equiv.symm 0)) := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  rw [whiskerLeft_snd, Category.assoc, lift_snd, stdSimplex_δ_one_eq_const_zero, comp_const,
    comp_const]

private lemma whiskerLeft_stdSimplex_map_δ_zero (X : SSet.{u}) :
    X ◁ SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) =
      fst X Δ[0] ≫ lift (𝟙 X) (const (stdSimplex.obj₀Equiv.symm 1)) := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  rw [whiskerLeft_snd, Category.assoc, lift_snd, stdSimplex_δ_zero_eq_const_one, comp_const,
    comp_const]

private lemma eqToHom_conj_id' {𝒞 : Type*} [Category* 𝒞] {x y : 𝒞} (h : x = y) :
    eqToHom h.symm ≫ 𝟙 x ≫ eqToHom h = 𝟙 y := by subst h; simp

private lemma eqToHom_refl_conj' {𝒞 : Type*} [Category* 𝒞] {x y : 𝒞}
    (p : x = x) (q : y = y) (m : x ⟶ y) :
    eqToHom p ≫ m ≫ eqToHom q = m := by simp

private lemma eqToHom_conj_comp' {𝒞 : Type*} [Category* 𝒞] {x y z x' y' z' : 𝒞}
    (hx : x = x') (hy : y = y') (hz : z = z') (f : x ⟶ y) (g : y ⟶ z) :
    eqToHom hx.symm ≫ (f ≫ g) ≫ eqToHom hz =
      (eqToHom hx.symm ≫ f ≫ eqToHom hy) ≫ (eqToHom hy.symm ≫ g ≫ eqToHom hz) := by
  subst hx hy hz; simp

private lemma eqToHom_inner_conj' {𝒞 : Type*} [Category* 𝒞] {a b b' c c' d : 𝒞}
    (p₁ : a = b) (p₂ : b = b') (m : b' ⟶ c') (q₂ : c' = c) (q₁ : c = d) :
    eqToHom p₁ ≫ (eqToHom p₂ ≫ m ≫ eqToHom q₂) ≫ eqToHom q₁ =
      eqToHom (p₁.trans p₂) ≫ m ≫ eqToHom (q₂.trans q₁) := by
  subst p₁ p₂ q₂ q₁; simp

private lemma functor_map_eqToHom_conj' {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟]
    (F : 𝒞 ⥤ 𝒟) {a b c d : 𝒞} (p : a = b) (m : b ⟶ c) (q : c = d) :
    F.map (eqToHom p ≫ m ≫ eqToHom q) =
      eqToHom (congrArg F.obj p) ≫ F.map m ≫ eqToHom (congrArg F.obj q) := by
  subst p q; simp

private lemma natTrans_app_eqToHom_conj' {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟]
    {F₁ F₂ G₁ G₂ : 𝒞 ⥤ 𝒟} (p : F₁ = F₂) (α : F₂ ⟶ G₂) (q : G₂ = G₁)
    (x : 𝒞) :
    (eqToHom p ≫ α ≫ eqToHom q).app x =
      eqToHom (congrArg (fun K ↦ K.obj x) p) ≫ α.app x ≫
        eqToHom (congrArg (fun K ↦ K.obj x) q) := by
  subst p q; simp

private lemma homMk_conj_eq_of_edge_eq {W : SSet.{u}} {w₀ w₁ : W.HomotopyCategory}
    {x₀ x₁ y₀ y₁ : W _⦋0⦌} (e₁ : W.Edge x₀ x₁) (e₂ : W.Edge y₀ y₁)
    (p₀ : w₀ = HomotopyCategory.mk x₀) (p₁ : HomotopyCategory.mk x₁ = w₁)
    (q₀ : w₀ = HomotopyCategory.mk y₀) (q₁ : HomotopyCategory.mk y₁ = w₁)
    (h : e₁.edge = e₂.edge) :
    eqToHom p₀ ≫ HomotopyCategory.homMk e₁ ≫ eqToHom p₁ =
      eqToHom q₀ ≫ HomotopyCategory.homMk e₂ ≫ eqToHom q₁ := by
  have hx₀ : x₀ = y₀ := e₁.src_eq.symm.trans ((congrArg (W.δ 1) h).trans e₂.src_eq)
  have hx₁ : x₁ = y₁ := e₁.tgt_eq.symm.trans ((congrArg (W.δ 0) h).trans e₂.tgt_eq)
  subst hx₀ hx₁
  obtain rfl : e₁ = e₂ := Edge.ext h
  rfl

end Helpers

/-! ### 2. `QCat` vertex identification and `2`-cells from homotopies -/

section QCatTwoCells

/-- In `Fun(A, B)`, the enriched vertex `unitHomEquiv _ (natTransEquiv.symm f)` coincides with
`(ihomObj₀Equiv A B).symm f`. -/
lemma unitHomEquiv_natTransEquiv_symm_eq_ihomObj₀Equiv_symm {A B : SSet.{u}} (f : A ⟶ B) :
    ((ihom A).obj B).unitHomEquiv (Functor.natTransEquiv.symm f) =
      (ihomObj₀Equiv A B).symm f := by
  apply (ihomObj₀Equiv A B).injective
  rw [Equiv.apply_symm_apply, ihomObj₀Equiv_apply]
  ext ⟨n⟩ a
  rfl

/-- Identifying `CatEnrichedOrdinary.homEquiv f` in `QCat` with
`HomotopyCategory.mk ((ihomObj₀Equiv X.obj Y.obj).symm f.hom)`. -/
lemma catEnrichedOrdinary_homEquiv_eq {X Y : QCat.{u}} (f : X ⟶ Y) :
    CatEnrichedOrdinary.homEquiv f =
      HomotopyCategory.mk ((ihomObj₀Equiv X.obj Y.obj).symm f.hom) :=
  congrArg HomotopyCategory.mk (unitHomEquiv_natTransEquiv_symm_eq_ihomObj₀Equiv_symm f.hom)

/-- In any quasicategory `X`, every morphism in `X.HomotopyCategory` is represented by an edge. -/
theorem homotopyCategory_homMk_surjective {X : SSet.{u}} [Quasicategory X]
    {x₀ x₁ : X _⦋0⦌} (γ : HomotopyCategory.mk x₀ ⟶ HomotopyCategory.mk x₁) :
    ∃ e : X.Edge x₀ x₁, HomotopyCategory.homMk e = γ := by
  let X₂ := (truncation 2).obj X
  let G := Truncated.HomotopyCategory.toHomotopyCategory₂ X₂
  have hfaith : G.Faithful := by
    have hinv := (Truncated.HomotopyCategory₂.equivalence X₂).fullyFaithfulInverse.faithful
    rwa [Truncated.HomotopyCategory₂.equivalence_inverse] at hinv
  obtain ⟨e, he⟩ := Truncated.HomotopyCategory₂.homMk_surjective
    (eqToHom (Truncated.HomotopyCategory.toHomotopyCategory₂_obj_mk X₂ x₀).symm ≫
      G.map γ ≫ eqToHom (Truncated.HomotopyCategory.toHomotopyCategory₂_obj_mk X₂ x₁))
  refine ⟨Edge.ofTruncated e, hfaith.map_injective ?_⟩
  change G.map (Truncated.HomotopyCategory.homMk e) = G.map γ
  rw [Truncated.HomotopyCategory.toHomotopyCategory₂_map_homMk, he]
  simp [G, X₂]

/-- The edge of `Fun(X, Y)` associated to a homotopy `H : X ⊗ Δ[1] ⟶ Y` between `f` and `g`. -/
noncomputable def ihomEdgeOfHomotopy {X Y : SSet.{u}} {f g : X ⟶ Y} (H : X ⊗ Δ[1] ⟶ Y)
    (h0 : lift (𝟙 X) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ H = f)
    (h1 : lift (𝟙 X) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ H = g) :
    ((ihom X).obj Y).Edge ((ihomObj₀Equiv X Y).symm f) ((ihomObj₀Equiv X Y).symm g) :=
  Edge.mk ((ihomObjEquiv X Y).symm H)
    ((ihomObj₀Equiv X Y).injective (by
      rw [Equiv.apply_symm_apply, ← cancel_epi (fst X Δ[0]), fst_comp_ihomObj₀Equiv]
      have hm := ihomObjEquiv_map (K := X) (X := Y) (SimplexCategory.δ (1 : Fin 2))
        ((ihomObjEquiv X Y).symm H)
      rw [Equiv.apply_symm_apply] at hm
      exact hm.trans (by rw [whiskerLeft_stdSimplex_map_δ_one, Category.assoc, h0])))
    ((ihomObj₀Equiv X Y).injective (by
      rw [Equiv.apply_symm_apply, ← cancel_epi (fst X Δ[0]), fst_comp_ihomObj₀Equiv]
      have hm := ihomObjEquiv_map (K := X) (X := Y) (SimplexCategory.δ (0 : Fin 2))
        ((ihomObjEquiv X Y).symm H)
      rw [Equiv.apply_symm_apply] at hm
      exact hm.trans (by rw [whiskerLeft_stdSimplex_map_δ_zero, Category.assoc, h1])))

@[simp]
lemma ihomEdgeOfHomotopy_edge {X Y : SSet.{u}} {f g : X ⟶ Y} (H : X ⊗ Δ[1] ⟶ Y)
    (h0 : lift (𝟙 X) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ H = f)
    (h1 : lift (𝟙 X) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ H = g) :
    (ihomEdgeOfHomotopy H h0 h1).edge = (ihomObjEquiv X Y).symm H := by
  unfold ihomEdgeOfHomotopy; rfl

/-- Evaluating `H : X ⊗ Δ[1] ⟶ Y` at a vertex `x : X _⦋0⦌` yields an edge of `Y`. -/
noncomputable def homotopyEvalEdge {X Y : SSet.{u}} {f g : X ⟶ Y} (H : X ⊗ Δ[1] ⟶ Y)
    (h0 : lift (𝟙 X) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ H = f)
    (h1 : lift (𝟙 X) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ H = g) (x : X _⦋0⦌) :
    Y.Edge (f.app (op ⦋0⦌) x) (g.app (op ⦋0⦌) x) :=
  ((ihomEdgeOfHomotopy H h0 h1).map (evalAt x Y)).ofEq
    (evalAt_app_zero_ihomObj₀Equiv_symm x f)
    (evalAt_app_zero_ihomObj₀Equiv_symm x g)

@[simp]
lemma homotopyEvalEdge_edge {X Y : SSet.{u}} {f g : X ⟶ Y} (H : X ⊗ Δ[1] ⟶ Y)
    (h0 : lift (𝟙 X) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ H = f)
    (h1 : lift (𝟙 X) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ H = g) (x : X _⦋0⦌) :
    (homotopyEvalEdge H h0 h1 x).edge =
      H.app (op ⦋1⦌) ((X.σ 0 x, yonedaEquiv (𝟙 Δ[1])) : (X ⊗ Δ[1]) _⦋1⦌) := by
  unfold homotopyEvalEdge
  change (evalAt x Y).app (op ⦋1⦌) (ihomEdgeOfHomotopy H h0 h1).edge = _
  rw [ihomEdgeOfHomotopy_edge, evalAt_app_one_ihomObjEquiv_symm]

/-- Construct a `2`-morphism in `SSet.QCat` from an edge of `Fun(X, Y)`. -/
noncomputable def qcatHom₂OfEdge {X Y : QCat.{u}} {f g : X ⟶ Y}
    (e : ((ihom X.obj).obj Y.obj).Edge
      ((ihomObj₀Equiv X.obj Y.obj).symm f.hom)
      ((ihomObj₀Equiv X.obj Y.obj).symm g.hom)) : f ⟶ g :=
  .mk (eqToHom (catEnrichedOrdinary_homEquiv_eq f) ≫ HomotopyCategory.homMk e ≫
    eqToHom (catEnrichedOrdinary_homEquiv_eq g).symm)

@[simp]
lemma qcatHom₂OfEdge_base {X Y : QCat.{u}} {f g : X ⟶ Y}
    (e : ((ihom X.obj).obj Y.obj).Edge
      ((ihomObj₀Equiv X.obj Y.obj).symm f.hom)
      ((ihomObj₀Equiv X.obj Y.obj).symm g.hom)) :
    (qcatHom₂OfEdge e).base =
      eqToHom (catEnrichedOrdinary_homEquiv_eq f) ≫ HomotopyCategory.homMk e ≫
        eqToHom (catEnrichedOrdinary_homEquiv_eq g).symm := by
  unfold qcatHom₂OfEdge; rfl

/-- Construct a `2`-morphism in `SSet.QCat` from a homotopy `H : X ⊗ Δ[1] ⟶ Y`. -/
noncomputable def qcatHom₂OfHomotopy {X Y : QCat.{u}} {f g : X ⟶ Y}
    (H : X.obj ⊗ Δ[1] ⟶ Y.obj)
    (h0 : lift (𝟙 X.obj) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ H = f.hom)
    (h1 : lift (𝟙 X.obj) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ H = g.hom) : f ⟶ g :=
  qcatHom₂OfEdge (ihomEdgeOfHomotopy H h0 h1)

@[simp]
lemma qcatHom₂OfEdge_id {X Y : QCat.{u}} (f : X ⟶ Y) :
    qcatHom₂OfEdge (Edge.id ((ihomObj₀Equiv X.obj Y.obj).symm f.hom)) = 𝟙 f := by
  apply CatEnrichedOrdinary.Hom.ext
  exact (qcatHom₂OfEdge_base _).trans
    ((congrArg (fun m ↦ eqToHom _ ≫ m ≫ eqToHom _) (HomotopyCategory.homMk_id _)).trans
      (eqToHom_conj_id' (catEnrichedOrdinary_homEquiv_eq f).symm))

lemma qcatHom₂OfEdge_comp {X Y : QCat.{u}} {f g h : X ⟶ Y}
    {e₀₁ : ((ihom X.obj).obj Y.obj).Edge
      ((ihomObj₀Equiv X.obj Y.obj).symm f.hom) ((ihomObj₀Equiv X.obj Y.obj).symm g.hom)}
    {e₁₂ : ((ihom X.obj).obj Y.obj).Edge
      ((ihomObj₀Equiv X.obj Y.obj).symm g.hom) ((ihomObj₀Equiv X.obj Y.obj).symm h.hom)}
    {e₀₂ : ((ihom X.obj).obj Y.obj).Edge
      ((ihomObj₀Equiv X.obj Y.obj).symm f.hom) ((ihomObj₀Equiv X.obj Y.obj).symm h.hom)}
    (hc : Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    qcatHom₂OfEdge e₀₁ ≫ qcatHom₂OfEdge e₁₂ = qcatHom₂OfEdge e₀₂ := by
  apply CatEnrichedOrdinary.Hom.ext
  change (qcatHom₂OfEdge e₀₁).base ≫ (qcatHom₂OfEdge e₁₂).base =
    (qcatHom₂OfEdge e₀₂).base
  exact (congrArg₂ (· ≫ ·) (qcatHom₂OfEdge_base e₀₁)
      (qcatHom₂OfEdge_base e₁₂)).trans
    (((eqToHom_conj_comp' (catEnrichedOrdinary_homEquiv_eq f).symm
        (catEnrichedOrdinary_homEquiv_eq g).symm
        (catEnrichedOrdinary_homEquiv_eq h).symm _ _).symm).trans
      ((congrArg (fun m ↦ eqToHom _ ≫ m ≫ eqToHom _)
        (HomotopyCategory.homMk_comp_homMk hc)).trans (qcatHom₂OfEdge_base e₀₂).symm))

/-- The constant homotopy `fst X Δ[1] ≫ f` represents the identity `2`-morphism on `f`. -/
lemma qcatHom₂OfHomotopy_const {X Y : QCat.{u}} (f : X ⟶ Y) :
    qcatHom₂OfHomotopy (f := f) (g := f) (fst X.obj Δ[1] ≫ f.hom)
      (by simp) (by simp) = 𝟙 f := by
  rw [← qcatHom₂OfEdge_id f]
  apply congrArg qcatHom₂OfEdge
  apply Edge.ext
  rw [ihomEdgeOfHomotopy_edge]
  apply (ihomObjEquiv X.obj Y.obj).injective
  rw [Equiv.apply_symm_apply]
  have hm := ihomObjEquiv_map (K := X.obj) (X := Y.obj) (SimplexCategory.σ (0 : Fin 1))
    ((ihomObj₀Equiv X.obj Y.obj).symm f.hom)
  rw [ihomObjEquiv_ihomObj₀Equiv_symm] at hm
  exact (hm.trans (by simp)).symm

/-- A `2`-simplex `T : X ⊗ Δ[2] ⟶ Y` witnesses vertical composition of its faces in `QCat`. -/
lemma qcatHom₂OfHomotopy_comp_of_twoSimplex {X Y : QCat.{u}} {f g h : X ⟶ Y}
    (T : X.obj ⊗ Δ[2] ⟶ Y.obj)
    {H₀₁ H₁₂ H₀₂ : X.obj ⊗ Δ[1] ⟶ Y.obj}
    (hf01 : X.obj ◁ stdSimplex.δ (2 : Fin 3) ≫ T = H₀₁)
    (hf12 : X.obj ◁ stdSimplex.δ (0 : Fin 3) ≫ T = H₁₂)
    (hf02 : X.obj ◁ stdSimplex.δ (1 : Fin 3) ≫ T = H₀₂)
    (h01_0 : lift (𝟙 X.obj) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ H₀₁ = f.hom)
    (h01_1 : lift (𝟙 X.obj) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ H₀₁ = g.hom)
    (h12_0 : lift (𝟙 X.obj) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ H₁₂ = g.hom)
    (h12_1 : lift (𝟙 X.obj) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ H₁₂ = h.hom)
    (h02_0 : lift (𝟙 X.obj) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ H₀₂ = f.hom)
    (h02_1 : lift (𝟙 X.obj) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ H₀₂ = h.hom) :
    qcatHom₂OfHomotopy H₀₁ h01_0 h01_1 ≫ qcatHom₂OfHomotopy H₁₂ h12_0 h12_1 =
      qcatHom₂OfHomotopy H₀₂ h02_0 h02_1 := by
  refine qcatHom₂OfEdge_comp (Edge.CompStruct.mk ((ihomObjEquiv X.obj Y.obj).symm T) ?_ ?_ ?_)
  · apply (ihomObjEquiv X.obj Y.obj).injective
    rw [ihomEdgeOfHomotopy_edge, Equiv.apply_symm_apply]
    have hm := ihomObjEquiv_map (K := X.obj) (X := Y.obj) (SimplexCategory.δ (2 : Fin 3))
      ((ihomObjEquiv X.obj Y.obj).symm T)
    rw [Equiv.apply_symm_apply] at hm
    exact hm.trans hf01
  · apply (ihomObjEquiv X.obj Y.obj).injective
    rw [ihomEdgeOfHomotopy_edge, Equiv.apply_symm_apply]
    have hm := ihomObjEquiv_map (K := X.obj) (X := Y.obj) (SimplexCategory.δ (0 : Fin 3))
      ((ihomObjEquiv X.obj Y.obj).symm T)
    rw [Equiv.apply_symm_apply] at hm
    exact hm.trans hf12
  · apply (ihomObjEquiv X.obj Y.obj).injective
    rw [ihomEdgeOfHomotopy_edge, Equiv.apply_symm_apply]
    have hm := ihomObjEquiv_map (K := X.obj) (X := Y.obj) (SimplexCategory.δ (1 : Fin 3))
      ((ihomObjEquiv X.obj Y.obj).symm T)
    rw [Equiv.apply_symm_apply] at hm
    exact hm.trans hf02

private lemma sHomComp_edgeLeft_eq_ihomObjEquiv {A B C : SSet.{u}} (k : A ⟶ B)
    (H : B ⊗ Δ[1] ⟶ C) :
    ((SimplicialCategory.sHomComp A B C).app (op ⦋1⦌)
        ((SimplicialCategory.sHom A B).σ 0
            ((SimplicialCategory.sHom A B).unitHomEquiv (Functor.natTransEquiv.symm k)),
          (ihomObjEquiv B C).symm H)) =
      (ihomObjEquiv A C).symm ((k ⊗ₘ 𝟙 Δ[1]) ≫ H) := by
  apply (ihomObjEquiv A C).injective
  rw [Equiv.apply_symm_apply]
  refine (ihomObjEquiv_apply (K := A) (X := C) _).trans ?_
  ext ⟨n⟩ ⟨a, t⟩
  induction n using SimplexCategory.rec with | _ n
  have hB := congrArg (fun φ : B ⊗ Δ[1] ⟶ C ↦ φ.app (op ⦋n⦌) (k.app (op ⦋n⦌) a, t))
    (Equiv.apply_symm_apply (ihomObjEquiv B C) H)
  rw [ihomObjEquiv_apply] at hB
  exact hB

private lemma sHomComp_edgeRight_eq_ihomObjEquiv {A B C : SSet.{u}} (H : A ⊗ Δ[1] ⟶ B)
    (l : B ⟶ C) :
    ((SimplicialCategory.sHomComp A B C).app (op ⦋1⦌)
        ((ihomObjEquiv A B).symm H,
          (SimplicialCategory.sHom B C).σ 0
            ((SimplicialCategory.sHom B C).unitHomEquiv (Functor.natTransEquiv.symm l)))) =
      (ihomObjEquiv A C).symm (H ≫ l) := by
  apply (ihomObjEquiv A C).injective
  rw [Equiv.apply_symm_apply]
  refine (ihomObjEquiv_apply (K := A) (X := C) _).trans ?_
  ext ⟨n⟩ ⟨a, t⟩
  induction n using SimplexCategory.rec with | _ n
  have hA := congrArg
    (fun φ : A ⊗ Δ[1] ⟶ B ↦ l.app (op ⦋n⦌) (φ.app (op ⦋n⦌) (a, t)))
    (Equiv.apply_symm_apply (ihomObjEquiv A B) H)
  rw [ihomObjEquiv_apply] at hA
  exact hA

private noncomputable def sHomHoComp' (A B C : SSet.{u}) :=
  (Functor.LaxMonoidal.μ hoFunctor (SimplicialCategory.sHom A B)
      (SimplicialCategory.sHom B C)).toFunctor ⋙
    (hoFunctor.map (SimplicialCategory.sHomComp A B C)).toFunctor

private noncomputable def sHomEdgeLeft' {A B C : SSet.{u}}
    (u : (SimplicialCategory.sHom A B) _⦋0⦌)
    {v₀ v₁ : (SimplicialCategory.sHom B C) _⦋0⦌}
    (e : (SimplicialCategory.sHom B C).Edge v₀ v₁) :
    (SimplicialCategory.sHom A C).Edge
      ((SimplicialCategory.sHomComp A B C).app (op ⦋0⦌) (u, v₀))
      ((SimplicialCategory.sHomComp A B C).app (op ⦋0⦌) (u, v₁)) :=
  (Edge.mk (X := SimplicialCategory.sHom A B ⊗ SimplicialCategory.sHom B C) (x₀ := (u, v₀))
    (x₁ := (u, v₁)) ((SimplicialCategory.sHom A B).σ 0 u, e.edge)
    (Prod.ext (Edge.id u).src_eq e.src_eq) (Prod.ext (Edge.id u).tgt_eq e.tgt_eq)).map
      (SimplicialCategory.sHomComp A B C)

private noncomputable def sHomEdgeRight' {A B C : SSet.{u}}
    {u₀ u₁ : (SimplicialCategory.sHom A B) _⦋0⦌}
    (e : (SimplicialCategory.sHom A B).Edge u₀ u₁)
    (v : (SimplicialCategory.sHom B C) _⦋0⦌) :
    (SimplicialCategory.sHom A C).Edge
      ((SimplicialCategory.sHomComp A B C).app (op ⦋0⦌) (u₀, v))
      ((SimplicialCategory.sHomComp A B C).app (op ⦋0⦌) (u₁, v)) :=
  (Edge.mk (X := SimplicialCategory.sHom A B ⊗ SimplicialCategory.sHom B C) (x₀ := (u₀, v))
    (x₁ := (u₁, v)) (e.edge, (SimplicialCategory.sHom B C).σ 0 v)
    (Prod.ext e.src_eq (Edge.id v).src_eq) (Prod.ext e.tgt_eq (Edge.id v).tgt_eq)).map
      (SimplicialCategory.sHomComp A B C)

private lemma sHomHoComp'_map_id_conj {A B C : SSet.{u}}
    (u : (SimplicialCategory.sHom A B) _⦋0⦌)
    {w₀ w₁ : (SimplicialCategory.sHom B C).HomotopyCategory}
    {v₀ v₁ : (SimplicialCategory.sHom B C) _⦋0⦌} (p₀ : w₀ = HomotopyCategory.mk v₀)
    (e : (SimplicialCategory.sHom B C).Edge v₀ v₁) (p₁ : HomotopyCategory.mk v₁ = w₁) :
    (sHomHoComp' A B C).map (Prod.mkHom (𝟙 (HomotopyCategory.mk u))
        (eqToHom p₀ ≫ HomotopyCategory.homMk e ≫ eqToHom p₁)) =
      eqToHom (congrArg (fun w ↦ (sHomHoComp' A B C).obj (HomotopyCategory.mk u, w)) p₀) ≫
        HomotopyCategory.homMk (sHomEdgeLeft' u e) ≫
        eqToHom (congrArg (fun w ↦ (sHomHoComp' A B C).obj (HomotopyCategory.mk u, w)) p₁) := by
  subst p₀ p₁
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

private lemma sHomHoComp'_map_conj_id {A B C : SSet.{u}}
    {w₀ w₁ : (SimplicialCategory.sHom A B).HomotopyCategory}
    {u₀ u₁ : (SimplicialCategory.sHom A B) _⦋0⦌} (p₀ : w₀ = HomotopyCategory.mk u₀)
    (e : (SimplicialCategory.sHom A B).Edge u₀ u₁) (p₁ : HomotopyCategory.mk u₁ = w₁)
    (v : (SimplicialCategory.sHom B C) _⦋0⦌) :
    (sHomHoComp' A B C).map (Prod.mkHom (eqToHom p₀ ≫ HomotopyCategory.homMk e ≫ eqToHom p₁)
        (𝟙 (HomotopyCategory.mk v))) =
      eqToHom (congrArg (fun w ↦ (sHomHoComp' A B C).obj (w, HomotopyCategory.mk v)) p₀) ≫
        HomotopyCategory.homMk (sHomEdgeRight' e v) ≫
        eqToHom (congrArg (fun w ↦ (sHomHoComp' A B C).obj (w, HomotopyCategory.mk v)) p₁) := by
  subst p₀ p₁
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- Left whiskering a `2`-cell represented by a homotopy `H : B ⊗ Δ[1] ⟶ C` by `k : A ⟶ B` is
represented by `(k ⊗ₘ 𝟙 Δ[1]) ≫ H`. -/
lemma whiskerLeft_qcatHom₂OfHomotopy {A B C : QCat.{u}} (k : A ⟶ B) {f g : B ⟶ C}
    (H : B.obj ⊗ Δ[1] ⟶ C.obj)
    (h0 : lift (𝟙 B.obj) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ H = f.hom)
    (h1 : lift (𝟙 B.obj) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ H = g.hom) :
    k ◁ qcatHom₂OfHomotopy H h0 h1 =
      qcatHom₂OfHomotopy (f := k ≫ f) (g := k ≫ g) ((k.hom ⊗ₘ 𝟙 Δ[1]) ≫ H)
        (by
          rw [← Category.assoc]
          have : lift (𝟙 A.obj) (const (stdSimplex.obj₀Equiv.symm 0)) ≫
              (k.hom ⊗ₘ 𝟙 Δ[1]) =
              k.hom ≫ lift (𝟙 B.obj) (const (stdSimplex.obj₀Equiv.symm 0)) :=
            CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
          rw [this, Category.assoc, h0]; rfl)
        (by
          rw [← Category.assoc]
          have : lift (𝟙 A.obj) (const (stdSimplex.obj₀Equiv.symm 1)) ≫
              (k.hom ⊗ₘ 𝟙 Δ[1]) =
              k.hom ≫ lift (𝟙 B.obj) (const (stdSimplex.obj₀Equiv.symm 1)) :=
            CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
          rw [this, Category.assoc, h1]; rfl) := by
  apply CatEnrichedOrdinary.Hom.ext
  let uK := (SimplicialCategory.sHom A.obj B.obj).unitHomEquiv (Functor.natTransEquiv.symm k.hom)
  let eH := ihomEdgeOfHomotopy H h0 h1
  have hlhs : (k ◁ qcatHom₂OfHomotopy H h0 h1).base =
      eqToHom (CatEnrichedOrdinary.homEquiv_comp k f) ≫
        (sHomHoComp' A.obj B.obj C.obj).map
          (Prod.mkHom (𝟙 (HomotopyCategory.mk uK)) (qcatHom₂OfEdge eH).base) ≫
        eqToHom (CatEnrichedOrdinary.homEquiv_comp k g).symm := rfl
  have hmid := (congrArg (fun m ↦ (sHomHoComp' A.obj B.obj C.obj).map
      (Prod.mkHom (𝟙 (HomotopyCategory.mk uK)) m)) (qcatHom₂OfEdge_base eH)).trans
    (sHomHoComp'_map_id_conj uK (catEnrichedOrdinary_homEquiv_eq f) eH
      (catEnrichedOrdinary_homEquiv_eq g).symm)
  refine (hlhs.trans ((congrArg (fun m ↦ eqToHom _ ≫ m ≫ eqToHom _) hmid).trans
    (eqToHom_inner_conj' _ _ _ _ _))).trans ?_
  refine (homMk_conj_eq_of_edge_eq (sHomEdgeLeft' uK eH) _ _ _ _ _
    ((congrArg (fun x ↦ (SimplicialCategory.sHomComp A.obj B.obj C.obj).app (op ⦋1⦌)
        ((SimplicialCategory.sHom A.obj B.obj).σ 0 uK, x)) (ihomEdgeOfHomotopy_edge H h0 h1)).trans
      ((sHomComp_edgeLeft_eq_ihomObjEquiv k.hom H).trans
        (ihomEdgeOfHomotopy_edge _ _ _).symm))).trans (qcatHom₂OfEdge_base _).symm

/-- Right whiskering a `2`-cell represented by a homotopy `H : A ⊗ Δ[1] ⟶ B` by `l : B ⟶ C`
is represented by `H ≫ l`. -/
lemma whiskerRight_qcatHom₂OfHomotopy {A B C : QCat.{u}} {f g : A ⟶ B} (l : B ⟶ C)
    (H : A.obj ⊗ Δ[1] ⟶ B.obj)
    (h0 : lift (𝟙 A.obj) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ H = f.hom)
    (h1 : lift (𝟙 A.obj) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ H = g.hom) :
    qcatHom₂OfHomotopy H h0 h1 ▷ l =
      qcatHom₂OfHomotopy (f := f ≫ l) (g := g ≫ l) (H ≫ l.hom)
        (by rw [← Category.assoc, h0]; rfl)
        (by rw [← Category.assoc, h1]; rfl) := by
  apply CatEnrichedOrdinary.Hom.ext
  let vL := (SimplicialCategory.sHom B.obj C.obj).unitHomEquiv (Functor.natTransEquiv.symm l.hom)
  let eH := ihomEdgeOfHomotopy H h0 h1
  have hlhs : (qcatHom₂OfHomotopy H h0 h1 ▷ l).base =
      eqToHom (CatEnrichedOrdinary.homEquiv_comp f l) ≫
        (sHomHoComp' A.obj B.obj C.obj).map
          (Prod.mkHom (qcatHom₂OfEdge eH).base (𝟙 (HomotopyCategory.mk vL))) ≫
        eqToHom (CatEnrichedOrdinary.homEquiv_comp g l).symm := rfl
  have hmid := (congrArg (fun m ↦ (sHomHoComp' A.obj B.obj C.obj).map
      (Prod.mkHom m (𝟙 (HomotopyCategory.mk vL)))) (qcatHom₂OfEdge_base eH)).trans
    (sHomHoComp'_map_conj_id (catEnrichedOrdinary_homEquiv_eq f) eH
      (catEnrichedOrdinary_homEquiv_eq g).symm vL)
  refine (hlhs.trans ((congrArg (fun m ↦ eqToHom _ ≫ m ≫ eqToHom _) hmid).trans
    (eqToHom_inner_conj' _ _ _ _ _))).trans ?_
  refine (homMk_conj_eq_of_edge_eq (sHomEdgeRight' eH vL) _ _ _ _ _
    ((congrArg (fun x ↦ (SimplicialCategory.sHomComp A.obj B.obj C.obj).app (op ⦋1⦌)
        (x, (SimplicialCategory.sHom B.obj C.obj).σ 0 vL)) (ihomEdgeOfHomotopy_edge H h0 h1)).trans
      ((sHomComp_edgeRight_eq_ihomObjEquiv H l.hom).trans
        (ihomEdgeOfHomotopy_edge _ _ _).symm))).trans (qcatHom₂OfEdge_base _).symm

/-- Component of `mapHomotopyCategoryNatTrans (qcatHom₂OfEdge e)` at `.mk x`. -/
lemma mapHomotopyCategoryNatTrans_qcatHom₂OfEdge_app {X Y : QCat.{u}} {f g : X ⟶ Y}
    (e : ((ihom X.obj).obj Y.obj).Edge
      ((ihomObj₀Equiv X.obj Y.obj).symm f.hom)
      ((ihomObj₀Equiv X.obj Y.obj).symm g.hom))
    (x : X.obj _⦋0⦌) :
    (QCat.mapHomotopyCategoryNatTrans (qcatHom₂OfEdge e)).app (.mk x) =
      eqToHom (congrArg HomotopyCategory.mk (evalAt_app_zero_ihomObj₀Equiv_symm x f.hom).symm) ≫
        HomotopyCategory.homMk (e.map (evalAt x Y.obj)) ≫
        eqToHom (congrArg HomotopyCategory.mk (evalAt_app_zero_ihomObj₀Equiv_symm x g.hom)) := by
  have h1 : (QCat.homotopyCategoryFunctor X Y).map (qcatHom₂OfEdge e) =
      eqToHom (QCat.homotopyCategoryFunctor_obj_eq_ihomHoFunctor_obj f) ≫
        (ihomHoFunctor X.obj Y.obj).map (qcatHom₂OfEdge e).base ≫
        eqToHom (QCat.homotopyCategoryFunctor_obj_eq_ihomHoFunctor_obj g).symm :=
    QCat.homotopyCategoryFunctor_map (qcatHom₂OfEdge e)
  have h2 : (ihomHoFunctor X.obj Y.obj).map (qcatHom₂OfEdge e).base =
      eqToHom (congrArg (ihomHoFunctor X.obj Y.obj).obj (catEnrichedOrdinary_homEquiv_eq f)) ≫
        (ihomHoFunctor X.obj Y.obj).map (HomotopyCategory.homMk e) ≫
        eqToHom (congrArg (ihomHoFunctor X.obj Y.obj).obj
          (catEnrichedOrdinary_homEquiv_eq g).symm) :=
    (congrArg (ihomHoFunctor X.obj Y.obj).map (qcatHom₂OfEdge_base e)).trans
      (functor_map_eqToHom_conj' (ihomHoFunctor X.obj Y.obj) _ _ _)
  have h3 : QCat.mapHomotopyCategoryNatTrans (qcatHom₂OfEdge e) =
      eqToHom _ ≫ (ihomHoFunctor X.obj Y.obj).map (HomotopyCategory.homMk e) ≫ eqToHom _ :=
    (QCat.mapHomotopyCategoryNatTrans_def (qcatHom₂OfEdge e)).trans
      ((congrArg (fun m ↦ eqToHom _ ≫ m ≫ eqToHom _)
        (h1.trans ((congrArg (fun m ↦ eqToHom _ ≫ m ≫ eqToHom _) h2).trans
          (eqToHom_inner_conj' _ _ _ _ _)))).trans (eqToHom_inner_conj' _ _ _ _ _))
  exact (congrArg (fun α ↦ α.app (HomotopyCategory.mk x)) h3).trans
    ((natTrans_app_eqToHom_conj' _ _ _ (HomotopyCategory.mk x)).trans
      ((congrArg (fun m ↦ eqToHom _ ≫ m ≫ eqToHom _)
        (ihomHoFunctor_map_homMk_app_eq_evalAt e x)).trans (eqToHom_inner_conj' _ _ _ _ _)))

/-- The component at `.mk x` of the homotopy-category natural transformation induced by
`qcatHom₂OfHomotopy H h0 h1` is `HomotopyCategory.homMk (homotopyEvalEdge H h0 h1 x)`. -/
@[simp]
lemma mapHomotopyCategoryNatTrans_qcatHom₂OfHomotopy_app {X Y : QCat.{u}} {f g : X ⟶ Y}
    (H : X.obj ⊗ Δ[1] ⟶ Y.obj)
    (h0 : lift (𝟙 X.obj) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ H = f.hom)
    (h1 : lift (𝟙 X.obj) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ H = g.hom)
    (x : X.obj _⦋0⦌) :
    (QCat.mapHomotopyCategoryNatTrans (qcatHom₂OfHomotopy H h0 h1)).app (.mk x) =
      HomotopyCategory.homMk (homotopyEvalEdge H h0 h1 x) :=
  (mapHomotopyCategoryNatTrans_qcatHom₂OfEdge_app (ihomEdgeOfHomotopy H h0 h1) x).trans
    ((homMk_conj_eq_of_edge_eq ((ihomEdgeOfHomotopy H h0 h1).map (evalAt x Y.obj))
      (homotopyEvalEdge H h0 h1 x) _ _ rfl rfl rfl).trans
      (by simp only [eqToHom_refl, Category.id_comp, Category.comp_id]))

/-- A `2`-morphism in `QCat` is invertible iff its homotopy-category natural transformation has
invertible components at all vertices. -/
lemma QCat.isIso_iff_forall_isIso_mapHomotopyCategoryNatTrans_app {X Y : QCat.{u}}
    {f g : X ⟶ Y} (α : f ⟶ g) :
    IsIso α ↔
      ∀ x : X.obj _⦋0⦌, IsIso ((QCat.mapHomotopyCategoryNatTrans α).app (.mk x)) := by
  rw [QCat.isIso_iff_forall_isIso_homotopyCategoryFunctor_map_app]
  refine forall_congr' fun x ↦ ?_
  rw [QCat.mapHomotopyCategoryNatTrans_def, NatTrans.comp_app, NatTrans.comp_app,
    eqToHom_app, eqToHom_app]
  constructor
  · intro h
    have : IsIso (((QCat.homotopyCategoryFunctor X Y).map α).app (.mk x)) := h
    infer_instance
  · intro h
    have h1 : IsIso (((QCat.homotopyCategoryFunctor X Y).map α).app (.mk x) ≫
        eqToHom (congrArg (fun F ↦ F.obj (.mk x)) (QCat.homotopyCategoryFunctor_obj g))) :=
      @IsIso.of_isIso_comp_left _ _ _ _ _
        (eqToHom (congrArg (fun F ↦ F.obj (.mk x)) (QCat.homotopyCategoryFunctor_obj f).symm))
        _ inferInstance h
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _
      (eqToHom (congrArg (fun F ↦ F.obj (.mk x)) (QCat.homotopyCategoryFunctor_obj g)))
      inferInstance h1

/-- Two maps of quasicategories are naturally equivalent iff they are `2`-isomorphic in
`SSet.QCat`. -/
theorem areNaturallyEquivalent_iff_nonempty_qcatIso {A B : SSet.{u}}
    [Quasicategory A] [Quasicategory B] (F G : A ⟶ B) :
    AreNaturallyEquivalent F G ↔
      Nonempty ((ObjectProperty.homMk F :
          (⟨A, inferInstance⟩ : QCat.{u}) ⟶ ⟨B, inferInstance⟩) ≅
        ObjectProperty.homMk G) := by
  let X : QCat.{u} := ⟨A, inferInstance⟩
  let Y : QCat.{u} := ⟨B, inferInstance⟩
  let f : X ⟶ Y := ObjectProperty.homMk F
  let g : X ⟶ Y := ObjectProperty.homMk G
  constructor
  · intro h
    obtain ⟨e, he⟩ := (areNaturallyEquivalent_iff F G).1 h
    have hiso : IsIso (HomotopyCategory.homMk e) :=
      (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk e).1 he
    let β : CatEnrichedOrdinary.homEquiv f ≅ CatEnrichedOrdinary.homEquiv g :=
      eqToIso (catEnrichedOrdinary_homEquiv_eq f) ≪≫ @asIso _ _ _ _ _ hiso ≪≫
        eqToIso (catEnrichedOrdinary_homEquiv_eq g).symm
    exact ⟨{
      hom := .mk β.hom
      inv := .mk β.inv
      hom_inv_id := CatEnrichedOrdinary.Hom.ext _ _ β.hom_inv_id
      inv_hom_id := CatEnrichedOrdinary.Hom.ext _ _ β.inv_hom_id }⟩
  · rintro ⟨γ⟩
    let β : HomotopyCategory.mk ((ihomObj₀Equiv A B).symm F) ≅
        HomotopyCategory.mk ((ihomObj₀Equiv A B).symm G) :=
      eqToIso (catEnrichedOrdinary_homEquiv_eq f).symm ≪≫
        { hom := γ.hom.base
          inv := γ.inv.base
          hom_inv_id := congrArg CatEnrichedOrdinary.Hom.base γ.hom_inv_id
          inv_hom_id := congrArg CatEnrichedOrdinary.Hom.base γ.inv_hom_id } ≪≫
        eqToIso (catEnrichedOrdinary_homEquiv_eq g)
    obtain ⟨e, he⟩ := homotopyCategory_homMk_surjective β.hom
    have hiso : IsIso (HomotopyCategory.homMk e) := he ▸ β.isIso_hom
    exact (areNaturallyEquivalent_iff F G).2
      ⟨e, (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk e).2 hiso⟩

end QCatTwoCells

/-! ### 3. Contravariant invariance under `opFunctor.map` -/

section OpInvariance

/-- Reversing an equivalence edge in `X` yields an equivalence edge in `X.op`. -/
theorem Edge.IsEquivalence.opEquiv {X : SSet.{u}} {x₀ x₁ : X _⦋0⦌} {e : X.Edge x₀ x₁}
    (he : e.IsEquivalence) : (Edge.opEquiv e).IsEquivalence := by
  let I := he.invStruct
  have h1 : Edge.CompStruct (Edge.opEquiv e) (Edge.opEquiv I.inv)
      (Edge.id (X.opObjEquiv.symm x₁)) :=
    Edge.opEquiv_id x₁ ▸ Edge.CompStruct.opEquiv I.invHomId
  have h2 : Edge.CompStruct (Edge.opEquiv I.inv) (Edge.opEquiv e)
      (Edge.id (X.opObjEquiv.symm x₀)) :=
    Edge.opEquiv_id x₀ ▸ Edge.CompStruct.opEquiv I.homInvId
  exact Edge.InvStruct.isEquivalence ⟨Edge.opEquiv I.inv, h1, h2⟩

private lemma opFunctor_map_const_stdSimplex_one (X : SSet.{u}) (e : Fin 2) :
    const (X := X.op) (stdSimplex.obj₀Equiv.symm e.rev) ≫ (stdSimplex.opIso ⦋1⦌).inv =
      opFunctor.map (const (X := X) (stdSimplex.obj₀Equiv.symm e)) := by
  rw [← cancel_mono (stdSimplex.opIso ⦋1⦌).hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  have h := stdSimplex.opFunctor_map_const_comp_opIso_hom (X := X) (n := 1) e
  have hc (i : Fin 2) : stdSimplex.const 1 i (op ⦋0⦌) = stdSimplex.obj₀Equiv.symm i := by
    ext j; fin_cases j; rfl
  rw [hc e, hc e.rev] at h
  exact h.symm

/-- Natural equivalences reverse direction under `opFunctor.map`: if `F ≃ G` into a quasicategory
`B`, then `opFunctor.map G ≃ opFunctor.map F`. -/
theorem AreNaturallyEquivalent.opFunctor_map {A B : SSet.{u}} [Quasicategory B]
    {F G : A ⟶ B} (h : AreNaturallyEquivalent F G) :
    AreNaturallyEquivalent (opFunctor.map G) (opFunctor.map F) := by
  obtain ⟨e, he⟩ := (areNaturallyEquivalent_iff F G).1 h
  let H : A ⊗ Δ[1] ⟶ B := ihomObjEquiv A B e.edge
  have hH0 : lift (𝟙 A) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ H = F := by
    rw [← cancel_epi (fst A Δ[0]), ← Category.assoc, ← whiskerLeft_stdSimplex_map_δ_one]
    have hm := ihomObjEquiv_map (K := A) (X := B) (SimplexCategory.δ (1 : Fin 2)) e.edge
    change A ◁ SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ H = _
    rw [← hm]
    change ihomObjEquiv A B (((ihom A).obj B).δ 1 e.edge) = _
    rw [e.src_eq, ihomObjEquiv_ihomObj₀Equiv_symm]
  have hH1 : lift (𝟙 A) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ H = G := by
    rw [← cancel_epi (fst A Δ[0]), ← Category.assoc, ← whiskerLeft_stdSimplex_map_δ_zero]
    have hm := ihomObjEquiv_map (K := A) (X := B) (SimplexCategory.δ (0 : Fin 2)) e.edge
    change A ◁ SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ H = _
    rw [← hm]
    change ihomObjEquiv A B (((ihom A).obj B).δ 0 e.edge) = _
    rw [e.tgt_eq, ihomObjEquiv_ihomObj₀Equiv_symm]
  let μ : A.op ⊗ Δ[1].op ⟶ opFunctor.obj (A ⊗ Δ[1]) :=
    Functor.LaxMonoidal.μ opFunctor A Δ[1]
  let H' : A.op ⊗ Δ[1] ⟶ B.op :=
    (𝟙 A.op ⊗ₘ (stdSimplex.opIso ⦋1⦌).inv) ≫ μ ≫ opFunctor.map H
  have hH'0 : lift (𝟙 A.op) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ H' =
      opFunctor.map G := by
    have hcomp : lift (𝟙 A.op) (const (stdSimplex.obj₀Equiv.symm 0)) ≫
        (𝟙 A.op ⊗ₘ (stdSimplex.opIso ⦋1⦌).inv) ≫ μ =
        opFunctor.map (lift (𝟙 A) (const (stdSimplex.obj₀Equiv.symm 1))) := by
      have h1 : lift (𝟙 A.op) (const (stdSimplex.obj₀Equiv.symm 0)) ≫
          (𝟙 A.op ⊗ₘ (stdSimplex.opIso ⦋1⦌).inv) =
          lift (𝟙 A.op) (opFunctor.map (const (X := A) (stdSimplex.obj₀Equiv.symm 1))) := by
        refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
        have hrev : (1 : Fin 2).rev = 0 := by decide
        have hc := opFunctor_map_const_stdSimplex_one A 1
        rw [hrev] at hc
        simpa using hc
      rw [← Category.assoc, h1]
      ext ⟨n⟩ a
      rfl
    calc
      _ = (lift (𝟙 A.op) (const (stdSimplex.obj₀Equiv.symm 0)) ≫
            (𝟙 A.op ⊗ₘ (stdSimplex.opIso ⦋1⦌).inv) ≫ μ) ≫ opFunctor.map H := by
        simp [H']
      _ = opFunctor.map (lift (𝟙 A) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ H) := by
        rw [hcomp, ← opFunctor.map_comp]
      _ = opFunctor.map G := congrArg opFunctor.map hH1
  have hH'1 : lift (𝟙 A.op) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ H' =
      opFunctor.map F := by
    have hcomp : lift (𝟙 A.op) (const (stdSimplex.obj₀Equiv.symm 1)) ≫
        (𝟙 A.op ⊗ₘ (stdSimplex.opIso ⦋1⦌).inv) ≫ μ =
        opFunctor.map (lift (𝟙 A) (const (stdSimplex.obj₀Equiv.symm 0))) := by
      have h1 : lift (𝟙 A.op) (const (stdSimplex.obj₀Equiv.symm 1)) ≫
          (𝟙 A.op ⊗ₘ (stdSimplex.opIso ⦋1⦌).inv) =
          lift (𝟙 A.op) (opFunctor.map (const (X := A) (stdSimplex.obj₀Equiv.symm 0))) := by
        refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
        have hrev : (0 : Fin 2).rev = 1 := by decide
        have hc := opFunctor_map_const_stdSimplex_one A 0
        rw [hrev] at hc
        simpa using hc
      rw [← Category.assoc, h1]
      ext ⟨n⟩ a
      rfl
    calc
      _ = (lift (𝟙 A.op) (const (stdSimplex.obj₀Equiv.symm 1)) ≫
            (𝟙 A.op ⊗ₘ (stdSimplex.opIso ⦋1⦌).inv) ≫ μ) ≫ opFunctor.map H := by
        simp [H']
      _ = opFunctor.map (lift (𝟙 A) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ H) := by
        rw [hcomp, ← opFunctor.map_comp]
      _ = opFunctor.map F := congrArg opFunctor.map hH0
  let e' := ihomEdgeOfHomotopy H' hH'0 hH'1
  refine (areNaturallyEquivalent_iff _ _).2
    ⟨e', (Edge.isEquivalence_ihom_iff e').2 fun a ↦ ?_⟩
  let a' : A _⦋0⦌ := A.opObjEquiv a
  have hea' : (Edge.opEquiv (e.map (evalAt a' B))).IsEquivalence :=
    ((Edge.isEquivalence_ihom_iff e).1 he a').opEquiv
  refine (Edge.isEquivalence_iff_of_edge_eq
    (e := e'.map (evalAt a B.op)) (e' := Edge.opEquiv (e.map (evalAt a' B))) ?_).2 hea'
  rw [Edge.opEquiv_edge]
  change (evalAt a B.op).app (op ⦋1⦌) e'.edge =
    B.opObjEquiv.symm ((evalAt a' B).app (op ⦋1⦌) e.edge)
  rw [ihomEdgeOfHomotopy_edge, evalAt_app_one_ihomObjEquiv_symm, evalAt_app_one]
  change B.opObjEquiv.symm (H.app (op ⦋1⦌)
    (A.opObjEquiv (A.op.σ 0 a), Δ[1].opObjEquiv ((stdSimplex.opIso ⦋1⦌).inv.app (op ⦋1⦌)
      (yonedaEquiv (𝟙 Δ[1]))))) = _
  congr 1
  refine congrArg (H.app (op ⦋1⦌)) (Prod.ext ?_ ?_)
  · have hσ : A.op.σ 0 a = A.opObjEquiv.symm (A.σ 0 a') := by simp [a']
    rw [hσ, Equiv.apply_symm_apply]
  · ext j
    rw [stdSimplex.opIso_inv_app_hom_apply, stdSimplex.opObjEquiv_opObjEquiv_symm_apply]
    rw [← stdSimplex.objEquiv_toOrderHom_apply, ← stdSimplex.objEquiv_toOrderHom_apply,
      stdSimplex.objEquiv_yonedaEquiv_id]
    simp

end OpInvariance

/-! ### 4. Adjunction calculus and `tensorLeftStrictPseudofunctor` -/

section AdjunctionCalculus

/-- Composition of $\infty$-adjunctions. -/
theorem IsInfinityAdjunction.comp {A B C : SSet.{u}}
    [Quasicategory A] [Quasicategory B] [Quasicategory C]
    {F₁ : A ⟶ B} {G₁ : B ⟶ A} {F₂ : B ⟶ C} {G₂ : C ⟶ B}
    (h₁ : IsInfinityAdjunction F₁ G₁) (h₂ : IsInfinityAdjunction F₂ G₂) :
    IsInfinityAdjunction (F₁ ≫ F₂) (G₂ ≫ G₁) := by
  obtain ⟨a₁⟩ := (isInfinityAdjunction_iff F₁ G₁).1 h₁
  obtain ⟨a₂⟩ := (isInfinityAdjunction_iff F₂ G₂).1 h₂
  exact (isInfinityAdjunction_iff (F₁ ≫ F₂) (G₂ ≫ G₁)).2 ⟨a₁.comp a₂⟩

/-- Transport an $\infty$-adjunction along a natural equivalence of the left adjoint. -/
theorem IsInfinityAdjunction.of_areNaturallyEquivalent_left {A B : SSet.{u}}
    [Quasicategory A] [Quasicategory B] {F F' : A ⟶ B} {G : B ⟶ A}
    (h : IsInfinityAdjunction F G) (hF : AreNaturallyEquivalent F F') :
    IsInfinityAdjunction F' G := by
  obtain ⟨adj⟩ := (isInfinityAdjunction_iff F G).1 h
  obtain ⟨α⟩ := (areNaturallyEquivalent_iff_nonempty_qcatIso F F').1 hF
  exact (isInfinityAdjunction_iff F' G).2 ⟨adj.ofIsoLeft α⟩

/-- Transport an $\infty$-adjunction along a natural equivalence of the right adjoint. -/
theorem IsInfinityAdjunction.of_areNaturallyEquivalent_right {A B : SSet.{u}}
    [Quasicategory A] [Quasicategory B] {F : A ⟶ B} {G G' : B ⟶ A}
    (h : IsInfinityAdjunction F G) (hG : AreNaturallyEquivalent G G') :
    IsInfinityAdjunction F G' := by
  obtain ⟨adj⟩ := (isInfinityAdjunction_iff F G).1 h
  obtain ⟨β⟩ := (areNaturallyEquivalent_iff_nonempty_qcatIso G G').1 hG
  exact (isInfinityAdjunction_iff F G').2 ⟨adj.ofIsoRight β⟩

/-- Uniqueness of right adjoints up to natural equivalence. -/
theorem IsInfinityAdjunction.rightAdjoint_unique {A B : SSet.{u}}
    [Quasicategory A] [Quasicategory B] {F : A ⟶ B} {G₁ G₂ : B ⟶ A}
    (h₁ : IsInfinityAdjunction F G₁) (h₂ : IsInfinityAdjunction F G₂) :
    AreNaturallyEquivalent G₁ G₂ := by
  obtain ⟨a₁⟩ := (isInfinityAdjunction_iff F G₁).1 h₁
  obtain ⟨a₂⟩ := (isInfinityAdjunction_iff F G₂).1 h₂
  exact (areNaturallyEquivalent_iff_nonempty_qcatIso G₁ G₂).2
    ⟨QCat.rightAdjointUniqueIso a₁ a₂⟩

/-- Uniqueness of left adjoints up to natural equivalence. -/
theorem IsInfinityAdjunction.leftAdjoint_unique {A B : SSet.{u}}
    [Quasicategory A] [Quasicategory B] {F₁ F₂ : A ⟶ B} {G : B ⟶ A}
    (h₁ : IsInfinityAdjunction F₁ G) (h₂ : IsInfinityAdjunction F₂ G) :
    AreNaturallyEquivalent F₁ F₂ := by
  obtain ⟨a₁⟩ := (isInfinityAdjunction_iff F₁ G).1 h₁
  obtain ⟨a₂⟩ := (isInfinityAdjunction_iff F₂ G).1 h₂
  exact (areNaturallyEquivalent_iff_nonempty_qcatIso F₁ F₂).2
    ⟨QCat.leftAdjointUniqueIso a₁ a₂⟩

/-- Simplicial enrichment map `sHom A B ⟶ sHom (K ⊗ A) (K ⊗ B)` induced by `K ⊗ -`. -/
def tensorLeftIhom (K A B : SSet.{u}) :
    SimplicialCategory.sHom A B ⟶ SimplicialCategory.sHom (K ⊗ A) (K ⊗ B) where
  app Δ := TypeCat.ofHom fun α ↦
    { app := fun Δ' φ ↦ TypeCat.ofHom fun p ↦ (p.1, (α.app Δ' φ) p.2)
      naturality := fun {Δ' Δ''} ψ φ ↦ by
        ext ⟨k, a⟩
        refine Prod.ext rfl ?_
        change (α.app Δ'' _) (A.map ψ a) = B.map ψ ((α.app Δ' φ) a)
        exact ConcreteCategory.congr_hom (α.naturality ψ φ) a }
  naturality _ _ _ := by
    ext α
    refine Functor.functorHom_ext fun _ _ ↦ ?_
    ext ⟨_, _⟩
    rfl

@[simp]
lemma tensorLeftIhom_unitHomEquiv (K A B : SSet.{u}) (f : A ⟶ B) :
    (tensorLeftIhom K A B).app (op ⦋0⦌)
        ((SimplicialCategory.sHom A B).unitHomEquiv (Functor.natTransEquiv.symm f)) =
      (SimplicialCategory.sHom (K ⊗ A) (K ⊗ B)).unitHomEquiv
        (Functor.natTransEquiv.symm (𝟙 K ⊗ₘ f)) := by
  refine Functor.functorHom_ext fun _ _ ↦ ?_
  ext ⟨_, _⟩
  rfl

lemma tensorLeftIhom_comp (K A B C : SSet.{u}) :
    (tensorLeftIhom K A B ⊗ₘ tensorLeftIhom K B C) ≫
        SimplicialCategory.sHomComp (K ⊗ A) (K ⊗ B) (K ⊗ C) =
      SimplicialCategory.sHomComp A B C ≫ tensorLeftIhom K A C := by
  ext ⟨n⟩ ⟨α, β⟩
  refine Functor.functorHom_ext fun _ _ ↦ ?_
  ext ⟨_, _⟩
  rfl

private lemma tensorLeftIhom_sHomHoComp' (K A B C : SSet.{u}) :
    sHomHoComp' A B C ⋙ (hoFunctor.map (tensorLeftIhom K A C)).toFunctor =
      (hoFunctor.map (tensorLeftIhom K A B) ⊗ₘ
          hoFunctor.map (tensorLeftIhom K B C)).toFunctor ⋙
        sHomHoComp' (K ⊗ A) (K ⊗ B) (K ⊗ C) := by
  have hμ : ((hoFunctor.map (tensorLeftIhom K A B) ⊗ₘ hoFunctor.map (tensorLeftIhom K B C)) ≫
        Functor.LaxMonoidal.μ hoFunctor
          (SimplicialCategory.sHom (K ⊗ A) (K ⊗ B))
          (SimplicialCategory.sHom (K ⊗ B) (K ⊗ C))).toFunctor =
      (Functor.LaxMonoidal.μ hoFunctor
          (SimplicialCategory.sHom A B) (SimplicialCategory.sHom B C) ≫
        hoFunctor.map (tensorLeftIhom K A B ⊗ₘ tensorLeftIhom K B C)).toFunctor :=
    congrArg Cat.Hom.toFunctor
      (Functor.LaxMonoidal.μ_natural hoFunctor (tensorLeftIhom K A B) (tensorLeftIhom K B C))
  have h1 : (hoFunctor.map (SimplicialCategory.sHomComp A B C ≫
      tensorLeftIhom K A C)).toFunctor =
      (hoFunctor.map (SimplicialCategory.sHomComp A B C)).toFunctor ⋙
        (hoFunctor.map (tensorLeftIhom K A C)).toFunctor :=
    congrArg Cat.Hom.toFunctor
      (hoFunctor.map_comp (SimplicialCategory.sHomComp A B C) (tensorLeftIhom K A C))
  have h2 : (hoFunctor.map ((tensorLeftIhom K A B ⊗ₘ tensorLeftIhom K B C) ≫
      SimplicialCategory.sHomComp (K ⊗ A) (K ⊗ B) (K ⊗ C))).toFunctor =
      (hoFunctor.map (tensorLeftIhom K A B ⊗ₘ tensorLeftIhom K B C)).toFunctor ⋙
        (hoFunctor.map (SimplicialCategory.sHomComp (K ⊗ A) (K ⊗ B) (K ⊗ C))).toFunctor :=
    congrArg Cat.Hom.toFunctor
      (hoFunctor.map_comp (tensorLeftIhom K A B ⊗ₘ tensorLeftIhom K B C)
        (SimplicialCategory.sHomComp (K ⊗ A) (K ⊗ B) (K ⊗ C)))
  have h3 : (hoFunctor.map ((tensorLeftIhom K A B ⊗ₘ tensorLeftIhom K B C) ≫
      SimplicialCategory.sHomComp (K ⊗ A) (K ⊗ B) (K ⊗ C))).toFunctor =
      (hoFunctor.map (SimplicialCategory.sHomComp A B C ≫
        tensorLeftIhom K A C)).toFunctor :=
    congrArg (fun φ ↦ (hoFunctor.map φ).toFunctor) (tensorLeftIhom_comp K A B C)
  calc
    sHomHoComp' A B C ⋙ (hoFunctor.map (tensorLeftIhom K A C)).toFunctor
      = (Functor.LaxMonoidal.μ hoFunctor (SimplicialCategory.sHom A B)
            (SimplicialCategory.sHom B C)).toFunctor ⋙
          (hoFunctor.map (SimplicialCategory.sHomComp A B C ≫
            tensorLeftIhom K A C)).toFunctor := by
        dsimp only [sHomHoComp']
        rw [Functor.assoc, ← h1]
    _ = ((Functor.LaxMonoidal.μ hoFunctor (SimplicialCategory.sHom A B)
            (SimplicialCategory.sHom B C)).toFunctor ⋙
          (hoFunctor.map (tensorLeftIhom K A B ⊗ₘ tensorLeftIhom K B C)).toFunctor) ⋙
          (hoFunctor.map (SimplicialCategory.sHomComp (K ⊗ A) (K ⊗ B)
            (K ⊗ C))).toFunctor := by
        rw [← h3, h2, Functor.assoc]
    _ = _ := by
        dsimp only [sHomHoComp']
        rw [← Functor.assoc]
        exact congrArg (· ⋙ _) hμ.symm

private lemma prod_functor_map_conj_left {𝒞₁ 𝒞₂ 𝒟 : Type*}
    [Category* 𝒞₁] [Category* 𝒞₂] [Category* 𝒟] (F : 𝒞₁ × 𝒞₂ ⥤ 𝒟)
    {a₁ a₂ : 𝒞₁} {b₁ b₂ c₁ c₂ : 𝒞₂}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (m : b₁ ⟶ c₁) :
    F.map (Prod.mkHom (𝟙 a₁) m) =
      eqToHom (congrArg F.obj (Prod.ext ha hb)) ≫
        F.map (Prod.mkHom (𝟙 a₂) (eqToHom hb.symm ≫ m ≫ eqToHom hc)) ≫
        eqToHom (congrArg F.obj (Prod.ext ha.symm hc.symm)) := by
  subst ha hb hc; simp

private lemma prod_functor_map_conj_right {𝒞₁ 𝒞₂ 𝒟 : Type*}
    [Category* 𝒞₁] [Category* 𝒞₂] [Category* 𝒟] (F : 𝒞₁ × 𝒞₂ ⥤ 𝒟)
    {a₁ a₂ b₁ b₂ : 𝒞₁} {c₁ c₂ : 𝒞₂}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (m : a₁ ⟶ b₁) :
    F.map (Prod.mkHom m (𝟙 c₁)) =
      eqToHom (congrArg F.obj (Prod.ext ha hc)) ≫
        F.map (Prod.mkHom (eqToHom ha.symm ≫ m ≫ eqToHom hb) (𝟙 c₂)) ≫
        eqToHom (congrArg F.obj (Prod.ext hb.symm hc.symm)) := by
  subst ha hb hc; simp

namespace QCat

/-- Left tensoring `K ⊗ X` on objects of `QCat`. -/
@[expose] def tensorLeftObj (K X : QCat.{u}) : QCat.{u} :=
  ⟨K.obj ⊗ X.obj, have := K.property; have := X.property; quasicategory_prod K.obj X.obj⟩

/-- Left tensoring `𝟙 K ⊗ₘ f` on `1`-morphisms of `QCat`. -/
@[expose] def tensorLeftMap (K : QCat.{u}) {X Y : QCat.{u}} (f : X ⟶ Y) :
    tensorLeftObj K X ⟶ tensorLeftObj K Y :=
  ObjectProperty.homMk (𝟙 K.obj ⊗ₘ f.hom)

@[simp]
lemma tensorLeftMap_id (K X : QCat.{u}) :
    tensorLeftMap K (𝟙 X) = 𝟙 (tensorLeftObj K X) :=
  ObjectProperty.hom_ext _ (by
    change 𝟙 K.obj ⊗ₘ 𝟙 X.obj = 𝟙 (K.obj ⊗ X.obj)
    simp)

@[simp]
lemma tensorLeftMap_comp (K : QCat.{u}) {X Y Z : QCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    tensorLeftMap K (f ≫ g) = tensorLeftMap K f ≫ tensorLeftMap K g :=
  ObjectProperty.hom_ext _ (by
    change 𝟙 K.obj ⊗ₘ (f.hom ≫ g.hom) =
      (𝟙 K.obj ⊗ₘ f.hom) ≫ (𝟙 K.obj ⊗ₘ g.hom)
    simp)

/-- Identifying `mapHomotopyCategory (tensorLeftIhom ...)` on `CatEnrichedOrdinary.homEquiv`. -/
lemma catEnrichedOrdinary_homEquiv_tensorLeft (K : QCat.{u}) {X Y : QCat.{u}} (f : X ⟶ Y) :
    (mapHomotopyCategory (tensorLeftIhom K.obj X.obj Y.obj)).obj
        (CatEnrichedOrdinary.homEquiv f) =
      CatEnrichedOrdinary.homEquiv (tensorLeftMap K f) :=
  congrArg HomotopyCategory.mk (tensorLeftIhom_unitHomEquiv K.obj X.obj Y.obj f.hom)

private lemma tensorLeft_whiskerLeft_base (K : QCat.{u}) {X Y Z : QCat.{u}}
    (f : X ⟶ Y) {g g' : Y ⟶ Z} (η : g ⟶ g') :
    eqToHom (catEnrichedOrdinary_homEquiv_tensorLeft K (f ≫ g)).symm ≫
      (mapHomotopyCategory (tensorLeftIhom K.obj X.obj Z.obj)).map (f ◁ η).base ≫
      eqToHom (catEnrichedOrdinary_homEquiv_tensorLeft K (f ≫ g')) =
      (eqToHom (congrArg CatEnrichedOrdinary.homEquiv (tensorLeftMap_comp K f g)) ≫
        (CatEnrichedOrdinary.Hom.base (tensorLeftMap K f ◁
          (CatEnrichedOrdinary.Hom.mk
            (eqToHom (catEnrichedOrdinary_homEquiv_tensorLeft K g).symm ≫
              (mapHomotopyCategory (tensorLeftIhom K.obj Y.obj Z.obj)).map η.base ≫
              eqToHom (catEnrichedOrdinary_homEquiv_tensorLeft K g')) :
            tensorLeftMap K g ⟶ tensorLeftMap K g'))) ≫
        eqToHom (congrArg CatEnrichedOrdinary.homEquiv (tensorLeftMap_comp K f g')).symm) := by
  have hstep := Functor.congr_hom (tensorLeftIhom_sHomHoComp' K.obj X.obj Y.obj Z.obj)
    (Prod.mkHom (𝟙 (CatEnrichedOrdinary.homEquiv f)) η.base)
  have h1 : (mapHomotopyCategory (tensorLeftIhom K.obj X.obj Z.obj)).map (f ◁ η).base =
      eqToHom _ ≫
        (mapHomotopyCategory (tensorLeftIhom K.obj X.obj Z.obj)).map
          ((sHomHoComp' X.obj Y.obj Z.obj).map
            (Prod.mkHom (𝟙 (CatEnrichedOrdinary.homEquiv f)) η.base)) ≫
        eqToHom _ :=
    functor_map_eqToHom_conj' (mapHomotopyCategory (tensorLeftIhom K.obj X.obj Z.obj)) _ _ _
  have h2 : ((hoFunctor.map (tensorLeftIhom K.obj X.obj Y.obj) ⊗ₘ
        hoFunctor.map (tensorLeftIhom K.obj Y.obj Z.obj)).toFunctor ⋙
        sHomHoComp' (K.obj ⊗ X.obj) (K.obj ⊗ Y.obj) (K.obj ⊗ Z.obj)).map
        (Prod.mkHom (𝟙 (CatEnrichedOrdinary.homEquiv f)) η.base) =
      (sHomHoComp' (K.obj ⊗ X.obj) (K.obj ⊗ Y.obj) (K.obj ⊗ Z.obj)).map
        (Prod.mkHom (𝟙 _)
          ((mapHomotopyCategory (tensorLeftIhom K.obj Y.obj Z.obj)).map η.base)) :=
    congrArg (sHomHoComp' (K.obj ⊗ X.obj) (K.obj ⊗ Y.obj) (K.obj ⊗ Z.obj)).map
      (Prod.ext ((mapHomotopyCategory (tensorLeftIhom K.obj X.obj Y.obj)).map_id _) rfl)
  have h3 := prod_functor_map_conj_left
    (sHomHoComp' (K.obj ⊗ X.obj) (K.obj ⊗ Y.obj) (K.obj ⊗ Z.obj))
    (catEnrichedOrdinary_homEquiv_tensorLeft K f)
    (catEnrichedOrdinary_homEquiv_tensorLeft K g)
    (catEnrichedOrdinary_homEquiv_tensorLeft K g')
    ((mapHomotopyCategory (tensorLeftIhom K.obj Y.obj Z.obj)).map η.base)
  have h12 := (h1.trans ((congrArg (fun m ↦ eqToHom _ ≫ m ≫ eqToHom _)
    (hstep.trans (congrArg (fun m ↦ eqToHom _ ≫ m ≫ eqToHom _)
      (h2.trans h3)))).trans (eqToHom_inner_conj' _ _ _ _ _))).trans
    (eqToHom_inner_conj' _ _ _ _ _)
  exact ((congrArg (fun m ↦ eqToHom _ ≫ m ≫ eqToHom _) h12).trans
    (eqToHom_inner_conj' _ _ _ _ _)).trans
    (eqToHom_inner_conj' _ _ _ _ _).symm

private lemma tensorLeft_whiskerRight_base (K : QCat.{u}) {X Y Z : QCat.{u}}
    {f f' : X ⟶ Y} (η : f ⟶ f') (g : Y ⟶ Z) :
    eqToHom (catEnrichedOrdinary_homEquiv_tensorLeft K (f ≫ g)).symm ≫
      (mapHomotopyCategory (tensorLeftIhom K.obj X.obj Z.obj)).map (η ▷ g).base ≫
      eqToHom (catEnrichedOrdinary_homEquiv_tensorLeft K (f' ≫ g)) =
      (eqToHom (congrArg CatEnrichedOrdinary.homEquiv (tensorLeftMap_comp K f g)) ≫
        (CatEnrichedOrdinary.Hom.base ((CatEnrichedOrdinary.Hom.mk
            (eqToHom (catEnrichedOrdinary_homEquiv_tensorLeft K f).symm ≫
              (mapHomotopyCategory (tensorLeftIhom K.obj X.obj Y.obj)).map η.base ≫
              eqToHom (catEnrichedOrdinary_homEquiv_tensorLeft K f')) :
            tensorLeftMap K f ⟶ tensorLeftMap K f') ▷ tensorLeftMap K g)) ≫
        eqToHom (congrArg CatEnrichedOrdinary.homEquiv (tensorLeftMap_comp K f' g)).symm) := by
  have hstep := Functor.congr_hom (tensorLeftIhom_sHomHoComp' K.obj X.obj Y.obj Z.obj)
    (Prod.mkHom η.base (𝟙 (CatEnrichedOrdinary.homEquiv g)))
  have h1 : (mapHomotopyCategory (tensorLeftIhom K.obj X.obj Z.obj)).map (η ▷ g).base =
      eqToHom _ ≫
        (mapHomotopyCategory (tensorLeftIhom K.obj X.obj Z.obj)).map
          ((sHomHoComp' X.obj Y.obj Z.obj).map
            (Prod.mkHom η.base (𝟙 (CatEnrichedOrdinary.homEquiv g)))) ≫
        eqToHom _ :=
    functor_map_eqToHom_conj' (mapHomotopyCategory (tensorLeftIhom K.obj X.obj Z.obj)) _ _ _
  have h2 : ((hoFunctor.map (tensorLeftIhom K.obj X.obj Y.obj) ⊗ₘ
        hoFunctor.map (tensorLeftIhom K.obj Y.obj Z.obj)).toFunctor ⋙
        sHomHoComp' (K.obj ⊗ X.obj) (K.obj ⊗ Y.obj) (K.obj ⊗ Z.obj)).map
        (Prod.mkHom η.base (𝟙 (CatEnrichedOrdinary.homEquiv g))) =
      (sHomHoComp' (K.obj ⊗ X.obj) (K.obj ⊗ Y.obj) (K.obj ⊗ Z.obj)).map
        (Prod.mkHom ((mapHomotopyCategory (tensorLeftIhom K.obj X.obj Y.obj)).map η.base)
          (𝟙 _)) :=
    congrArg (sHomHoComp' (K.obj ⊗ X.obj) (K.obj ⊗ Y.obj) (K.obj ⊗ Z.obj)).map
      (Prod.ext rfl ((mapHomotopyCategory (tensorLeftIhom K.obj Y.obj Z.obj)).map_id _))
  have h3 := prod_functor_map_conj_right
    (sHomHoComp' (K.obj ⊗ X.obj) (K.obj ⊗ Y.obj) (K.obj ⊗ Z.obj))
    (catEnrichedOrdinary_homEquiv_tensorLeft K f)
    (catEnrichedOrdinary_homEquiv_tensorLeft K f')
    (catEnrichedOrdinary_homEquiv_tensorLeft K g)
    ((mapHomotopyCategory (tensorLeftIhom K.obj X.obj Y.obj)).map η.base)
  have h12 := (h1.trans ((congrArg (fun m ↦ eqToHom _ ≫ m ≫ eqToHom _)
    (hstep.trans (congrArg (fun m ↦ eqToHom _ ≫ m ≫ eqToHom _)
      (h2.trans h3)))).trans (eqToHom_inner_conj' _ _ _ _ _))).trans
    (eqToHom_inner_conj' _ _ _ _ _)
  exact ((congrArg (fun m ↦ eqToHom _ ≫ m ≫ eqToHom _) h12).trans
    (eqToHom_inner_conj' _ _ _ _ _)).trans
    (eqToHom_inner_conj' _ _ _ _ _).symm

/-- Left tensoring `K ⊗ -` as a strict `2`-functor on `SSet.QCat`. -/
@[expose] noncomputable def tensorLeftStrictPseudofunctor (K : QCat.{u}) :
    StrictPseudofunctor QCat.{u} QCat.{u} :=
  StrictPseudofunctor.mk''
    { obj X := tensorLeftObj K X
      map f := tensorLeftMap K f
      map₂ {X Y f g} β :=
        .mk (eqToHom (catEnrichedOrdinary_homEquiv_tensorLeft K f).symm ≫
            (mapHomotopyCategory (tensorLeftIhom K.obj X.obj Y.obj)).map β.base ≫
            eqToHom (catEnrichedOrdinary_homEquiv_tensorLeft K g))
      map₂_id f := by
        apply CatEnrichedOrdinary.Hom.ext
        exact (congrArg (fun m ↦ eqToHom _ ≫ m ≫ eqToHom _)
            ((mapHomotopyCategory (tensorLeftIhom K.obj _ _)).map_id _)).trans
          (eqToHom_conj_id' (catEnrichedOrdinary_homEquiv_tensorLeft K f))
      map₂_comp α β := by
        apply CatEnrichedOrdinary.Hom.ext
        exact (congrArg (fun m ↦ eqToHom _ ≫ m ≫ eqToHom _)
            ((mapHomotopyCategory (tensorLeftIhom K.obj _ _)).map_comp α.base β.base)).trans
          (eqToHom_conj_comp'
            (catEnrichedOrdinary_homEquiv_tensorLeft K _)
            (catEnrichedOrdinary_homEquiv_tensorLeft K _)
            (catEnrichedOrdinary_homEquiv_tensorLeft K _) _ _)
      map_id X := tensorLeftMap_id K X
      map_comp f g := tensorLeftMap_comp K f g
      map₂_whisker_left {X Y Z} f {g g'} η := by
        apply CatEnrichedOrdinary.Hom.ext
        exact tensorLeft_whiskerLeft_base K f η
      map₂_whisker_right {X Y Z} {f f'} η g := by
        apply CatEnrichedOrdinary.Hom.ext
        exact tensorLeft_whiskerRight_base K η g }

@[simp]
lemma tensorLeftStrictPseudofunctor_obj (K X : QCat.{u}) :
    ((tensorLeftStrictPseudofunctor K).obj X).obj = K.obj ⊗ X.obj := rfl

@[simp]
lemma tensorLeftStrictPseudofunctor_map (K : QCat.{u}) {X Y : QCat.{u}} (f : X ⟶ Y) :
    ((tensorLeftStrictPseudofunctor K).map f).hom = 𝟙 K.obj ⊗ₘ f.hom := rfl

/-- Identifying `ho (𝟙 K ⊗ₘ f) (k, x)` with `ho (lift (const k) (𝟙 Y)) (ho f x)`. -/
lemma mapHomotopyCategory_tensorLeft_obj_eq {K X Y : SSet.{u}} (f : X ⟶ Y)
    (k : K _⦋0⦌) (x : X _⦋0⦌) :
    (mapHomotopyCategory (𝟙 K ⊗ₘ f)).obj (.mk ((k, x) : (K ⊗ X) _⦋0⦌)) =
      (mapHomotopyCategory (lift (const k) (𝟙 Y))).obj
        ((mapHomotopyCategory f).obj (.mk x)) := by
  have h1 : (𝟙 K ⊗ₘ f).app (op ⦋0⦌) (k, x) = (k, f.app (op ⦋0⦌) x) := rfl
  have h2 : (lift (const k) (𝟙 Y)).app (op ⦋0⦌) (f.app (op ⦋0⦌) x) =
      (k, f.app (op ⦋0⦌) x) :=
    (lift_app_apply (const k) (𝟙 Y) (f.app (op ⦋0⦌) x)).trans
      (Prod.ext (const_app_zero_apply k _) rfl)
  exact congrArg HomotopyCategory.mk (h1.trans h2.symm)

/-- Component formula for `tensorLeftStrictPseudofunctor` on `ho`: evaluating
`mapHomotopyCategoryNatTrans ((tensorLeftStrictPseudofunctor K).map₂ β)` at `(k, x)` equals the
image of `(mapHomotopyCategoryNatTrans β).app (.mk x)` under `lift (const k) (𝟙 Y)`. -/
lemma mapHomotopyCategoryNatTrans_tensorLeft_app (K : QCat.{u}) {X Y : QCat.{u}}
    {f g : X ⟶ Y} (β : f ⟶ g) (k : K.obj _⦋0⦌) (x : X.obj _⦋0⦌) :
    (mapHomotopyCategoryNatTrans ((tensorLeftStrictPseudofunctor K).map₂ β)).app
        (HomotopyCategory.mk ((k, x) : (K.obj ⊗ X.obj) _⦋0⦌)) =
      eqToHom (mapHomotopyCategory_tensorLeft_obj_eq f.hom k x) ≫
        (mapHomotopyCategory (lift (const k) (𝟙 Y.obj))).map
          ((mapHomotopyCategoryNatTrans β).app (.mk x)) ≫
        eqToHom (mapHomotopyCategory_tensorLeft_obj_eq g.hom k x).symm := by
  have := Y.property
  let β' : HomotopyCategory.mk ((ihomObj₀Equiv X.obj Y.obj).symm f.hom) ⟶
      HomotopyCategory.mk ((ihomObj₀Equiv X.obj Y.obj).symm g.hom) :=
    eqToHom (catEnrichedOrdinary_homEquiv_eq f).symm ≫ β.base ≫
      eqToHom (catEnrichedOrdinary_homEquiv_eq g)
  obtain ⟨e, he⟩ := homotopyCategory_homMk_surjective β'
  have hβ : β = qcatHom₂OfEdge e := by
    apply CatEnrichedOrdinary.Hom.ext
    symm
    refine (qcatHom₂OfEdge_base e).trans ?_
    exact (congrArg (fun m ↦ eqToHom _ ≫ m ≫ eqToHom _) he).trans
      ((eqToHom_inner_conj' _ _ _ _ _).trans (eqToHom_refl_conj' _ _ _))
  subst hβ
  let kx : (K.obj ⊗ X.obj) _⦋0⦌ := (k, x)
  have hobj_lhs (m : X ⟶ Y) :
      (mapHomotopyCategory ((tensorLeftStrictPseudofunctor K).map m).hom).obj
          (HomotopyCategory.mk kx) =
        HomotopyCategory.mk ((evalAt kx (K.obj ⊗ Y.obj)).app (op ⦋0⦌)
          ((tensorLeftIhom K.obj X.obj Y.obj).app (op ⦋0⦌)
            ((ihomObj₀Equiv X.obj Y.obj).symm m.hom))) := by
    change HomotopyCategory.mk ((𝟙 K.obj ⊗ₘ m.hom).app (op ⦋0⦌) kx) = _
    apply congrArg HomotopyCategory.mk
    exact (evalAt_app_zero_ihomObj₀Equiv_symm kx (𝟙 K.obj ⊗ₘ m.hom)).symm.trans
      (congrArg ((evalAt kx (K.obj ⊗ Y.obj)).app (op ⦋0⦌))
        ((unitHomEquiv_natTransEquiv_symm_eq_ihomObj₀Equiv_symm
            (𝟙 K.obj ⊗ₘ m.hom)).symm.trans
          ((tensorLeftIhom_unitHomEquiv K.obj X.obj Y.obj m.hom).symm.trans
            (congrArg ((tensorLeftIhom K.obj X.obj Y.obj).app (op ⦋0⦌))
              (unitHomEquiv_natTransEquiv_symm_eq_ihomObj₀Equiv_symm m.hom)))))
  have hobj_rhs (m : X ⟶ Y) :
      (mapHomotopyCategory (lift (const k) (𝟙 Y.obj))).obj
          ((mapHomotopyCategory m.hom).obj (.mk x)) =
        HomotopyCategory.mk ((lift (const k) (𝟙 Y.obj)).app (op ⦋0⦌)
          ((evalAt x Y.obj).app (op ⦋0⦌) ((ihomObj₀Equiv X.obj Y.obj).symm m.hom))) :=
    congrArg (fun z ↦ (mapHomotopyCategory (lift (const k) (𝟙 Y.obj))).obj
      (HomotopyCategory.mk z)) (evalAt_app_zero_ihomObj₀Equiv_symm x m.hom).symm
  have hmap_lhs : (mapHomotopyCategoryNatTrans
      ((tensorLeftStrictPseudofunctor K).map₂ (qcatHom₂OfEdge e))).app
        (HomotopyCategory.mk kx) =
      eqToHom (hobj_lhs f) ≫
        HomotopyCategory.homMk ((e.map (tensorLeftIhom K.obj X.obj Y.obj)).map
          (evalAt kx (K.obj ⊗ Y.obj))) ≫
        eqToHom (hobj_lhs g).symm := by
    have h1 : ((tensorLeftStrictPseudofunctor K).map₂ (qcatHom₂OfEdge e)).base =
        eqToHom _ ≫ HomotopyCategory.homMk (e.map (tensorLeftIhom K.obj X.obj Y.obj)) ≫
          eqToHom _ :=
      (congrArg (fun m ↦ eqToHom _ ≫
          (mapHomotopyCategory (tensorLeftIhom K.obj X.obj Y.obj)).map m ≫ eqToHom _)
        (qcatHom₂OfEdge_base e)).trans
        ((congrArg (fun m ↦ eqToHom _ ≫ m ≫ eqToHom _)
          (functor_map_eqToHom_conj' (mapHomotopyCategory (tensorLeftIhom K.obj X.obj Y.obj))
            _ _ _)).trans (eqToHom_inner_conj' _ _ _ _ _))
    have h2 : (ihomHoFunctor (K.obj ⊗ X.obj) (K.obj ⊗ Y.obj)).map
        ((tensorLeftStrictPseudofunctor K).map₂ (qcatHom₂OfEdge e)).base =
        eqToHom _ ≫ (ihomHoFunctor (K.obj ⊗ X.obj) (K.obj ⊗ Y.obj)).map
          (HomotopyCategory.homMk (e.map (tensorLeftIhom K.obj X.obj Y.obj))) ≫ eqToHom _ :=
      (congrArg (ihomHoFunctor (K.obj ⊗ X.obj) (K.obj ⊗ Y.obj)).map h1).trans
        (functor_map_eqToHom_conj' (ihomHoFunctor (K.obj ⊗ X.obj) (K.obj ⊗ Y.obj)) _ _ _)
    have h3 : mapHomotopyCategoryNatTrans
        ((tensorLeftStrictPseudofunctor K).map₂ (qcatHom₂OfEdge e)) =
        eqToHom _ ≫ (ihomHoFunctor (K.obj ⊗ X.obj) (K.obj ⊗ Y.obj)).map
          (HomotopyCategory.homMk (e.map (tensorLeftIhom K.obj X.obj Y.obj))) ≫ eqToHom _ :=
      (mapHomotopyCategoryNatTrans_def _).trans
        ((congrArg (fun m ↦ eqToHom _ ≫ m ≫ eqToHom _)
          ((homotopyCategoryFunctor_map _).trans
            ((congrArg (fun m ↦ eqToHom _ ≫ m ≫ eqToHom _) h2).trans
              (eqToHom_inner_conj' _ _ _ _ _)))).trans (eqToHom_inner_conj' _ _ _ _ _))
    refine (congrArg (fun α ↦ α.app (HomotopyCategory.mk kx)) h3).trans ?_
    refine (natTrans_app_eqToHom_conj' _
      ((ihomHoFunctor (K.obj ⊗ X.obj) (K.obj ⊗ Y.obj)).map
        (HomotopyCategory.homMk (e.map (tensorLeftIhom K.obj X.obj Y.obj))))
      _ (HomotopyCategory.mk kx)).trans ?_
    exact (congrArg (fun m ↦ eqToHom _ ≫ m ≫ eqToHom _)
      (ihomHoFunctor_map_homMk_app_eq_evalAt
        (e.map (tensorLeftIhom K.obj X.obj Y.obj)) kx)).trans
      (eqToHom_inner_conj' _ _ _ _ _)
  have hmap_rhs : (mapHomotopyCategory (lift (const k) (𝟙 Y.obj))).map
      ((mapHomotopyCategoryNatTrans (qcatHom₂OfEdge e)).app (.mk x)) =
      eqToHom (hobj_rhs f) ≫
        HomotopyCategory.homMk ((e.map (evalAt x Y.obj)).map (lift (const k) (𝟙 Y.obj))) ≫
        eqToHom (hobj_rhs g).symm :=
    (congrArg (mapHomotopyCategory (lift (const k) (𝟙 Y.obj))).map
      (mapHomotopyCategoryNatTrans_qcatHom₂OfEdge_app e x)).trans
      (functor_map_eqToHom_conj' (mapHomotopyCategory (lift (const k) (𝟙 Y.obj))) _ _ _)
  refine hmap_lhs.trans (((congrArg (fun m ↦ eqToHom _ ≫ m ≫ eqToHom _) hmap_rhs).trans
    (eqToHom_inner_conj' _ _ _ _ _)).trans ?_).symm
  refine homMk_conj_eq_of_edge_eq
    ((e.map (evalAt x Y.obj)).map (lift (const k) (𝟙 Y.obj)))
    ((e.map (tensorLeftIhom K.obj X.obj Y.obj)).map (evalAt kx (K.obj ⊗ Y.obj)))
    _ _ _ _ ?_
  have hev {A B : SSet.{u}} (z : A _⦋0⦌) (u : ((ihom A).obj B) _⦋1⦌) :
      (evalAt z B).app (op ⦋1⦌) u = (u.app (op ⦋1⦌) (𝟙 (op ⦋1⦌))) (A.σ 0 z) := by
    rw [evalAt_eq, SSet.comp_app, CategoryTheory.comp_apply, lift_app_apply, const_app,
      const_one_eq_σ_zero']
    rfl
  change (lift (const k) (𝟙 Y.obj)).app (op ⦋1⦌) ((evalAt x Y.obj).app (op ⦋1⦌) e.edge) =
    (evalAt kx (K.obj ⊗ Y.obj)).app (op ⦋1⦌)
      ((tensorLeftIhom K.obj X.obj Y.obj).app (op ⦋1⦌) e.edge)
  refine (congrArg ((lift (const k) (𝟙 Y.obj)).app (op ⦋1⦌)) (hev x e.edge)).trans ?_
  refine Eq.trans ?_
    (hev kx ((tensorLeftIhom K.obj X.obj Y.obj).app (op ⦋1⦌) e.edge)).symm
  rw [lift_app_apply, const_app, const_one_eq_σ_zero']
  rfl

end QCat

/-- Tensoring an $\infty$-adjunction on the left with a quasicategory `K` yields an
$\infty$-adjunction `𝟙 K ⊗ₘ L ⊣ 𝟙 K ⊗ₘ R`. -/
theorem IsInfinityAdjunction.tensorLeft (K : SSet.{u}) [Quasicategory K]
    {A B : SSet.{u}} [Quasicategory A] [Quasicategory B]
    {L : A ⟶ B} {R : B ⟶ A} (h : IsInfinityAdjunction L R) :
    have := quasicategory_prod K A
    have := quasicategory_prod K B
    IsInfinityAdjunction (𝟙 K ⊗ₘ L) (𝟙 K ⊗ₘ R) := by
  have := quasicategory_prod K A
  have := quasicategory_prod K B
  obtain ⟨adj⟩ := (isInfinityAdjunction_iff L R).1 h
  exact (isInfinityAdjunction_iff (𝟙 K ⊗ₘ L) (𝟙 K ⊗ₘ R)).2
    ⟨(QCat.tensorLeftStrictPseudofunctor ⟨K, inferInstance⟩).mapAdjunction adj⟩

end AdjunctionCalculus

end SSet
