module

public import PaperLib.AlgebraicTopology.Quasicategory.Limit
public import PaperLib.CategoryTheory.HigherToposAlgebra.SimplicialOperad.PointedFinSet
public import PaperLib.CategoryTheory.InfinityCategory.Cocartesian
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence

/-!
# Simplicial $\infty$-Operads, Symmetric Monoidal $\infty$-Categories, and Algebras

This module develops the core (under standard Lean axioms) definitions of Lurie's $\infty$-operads
as
inner
fibrations over the nerve of `CategoryTheory.PointedFinSet`, together with symmetric monoidal
$\infty$-categories, morphisms of $\infty$-operads, active subcomplexes, $\infty$-categories of
algebras, the trivial $\infty$-operad, and universe lifting of operad projections.

## Main declarations

- `SSet.operadFiber`, `SSet.IsInertEdge`, `SSet.IsActiveEdge`, `SSet.fiberedRightMappingSpace`,
  `SSet.rightMappingSpace.toJoinHom`: fibers over $\langle n \rangle$, inert and active edges, and
  fibered right mapping spaces over morphisms in $\mathrm{Fin}_*$.
- `SSet.IsInfinityOperad`, `SSet.IsSymmetricMonoidalInfinityCat`,
  `SSet.IsInfinityOperadMorphism`, `SSet.IsInertInfinityOperad`,
  `SSet.IsSingleColoredInfinityOperad`: Lurie's definition of $\infty$-operads, symmetric monoidal
  $\infty$-categories, $\infty$-operad morphisms, inert $\infty$-operads, and single-colored
  $\infty$-operads.
- `SSet.activeOperadSubcomplex`, `SSet.operadAlgebra`, `SSet.trivialOperad`,
  `SSet.trivialOperadProj`, `SSet.liftOperadProj`: active subcomplex, $\infty$-category of
  $\mathcal{O}$-algebras in $\mathcal{C}$, the trivial $\infty$-operad, and universe lifting.
-/

public section

universe u v w

namespace SSet

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Simplicial

/-- A product of quasicategories is a quasicategory. -/
instance quasicategory_pi {J : Type w} (F : J → SSet.{u}) [HasProduct F]
    [∀ j, Quasicategory (F j)] : Quasicategory (∏ᶜ F) where
  hornFilling' _ i σ₀ h0 hn := by
    choose τ hτ using fun j ↦ Quasicategory.hornFilling h0 hn (σ₀ ≫ Pi.π F j)
    exact ⟨Pi.lift τ, Pi.hom_ext _ _ fun j ↦ by simp [hτ j]⟩

/-- Every isomorphism between quasicategories defines a categorical equivalence in `QCat`. -/
lemma QCat.IsCategoricalEquivalence.of_isIso {X Y : QCat.{u}} (f : X ⟶ Y) [IsIso f.hom] :
    QCat.IsCategoricalEquivalence f := by
  let g : Y ⟶ X := ObjectProperty.homMk (inv f.hom)
  have hfg : 𝟙 X = f ≫ g := by ext : 1; change 𝟙 X.obj = f.hom ≫ inv f.hom; simp
  have hgf : g ≫ f = 𝟙 Y := by ext : 1; change inv f.hom ≫ f.hom = 𝟙 Y.obj; simp
  exact (QCat.isCategoricalEquivalence_iff_exists_equivalence f).2
    ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (eqToIso hfg) (eqToIso hgf), rfl⟩

/-- The fiber of `p : O ⟶ nerve PointedFinSet` over $\langle n \rangle$. -/
abbrev operadFiber {O : SSet.{u}} (p : O ⟶ nerve PointedFinSet.{u}) (n : ℕ) : O.Subcomplex :=
  SSet.fiber p (ComposableArrows.mk₀ (PointedFinSet.mkObj n))

/-- The fiber `operadFiber p n` of an inner fibration is a quasicategory. -/
instance operadFiber.quasicategory {O : SSet.{u}} (p : O ⟶ nerve PointedFinSet.{u})
    [InnerFibration p] (n : ℕ) : Quasicategory (operadFiber p n) :=
  fiber.quasicategory p _

/-- An edge `e : O _⦋1⦌` is *inert* over `p : O ⟶ nerve PointedFinSet` if its image in
`PointedFinSet` is inert. -/
def IsInertEdge {O : SSet.{u}} (p : O ⟶ nerve PointedFinSet.{u}) (e : O _⦋1⦌) : Prop :=
  PointedFinSet.IsInert ((p.app (op ⦋1⦌) e).map' 0 1)

@[simp, grind =]
lemma isInertEdge_iff {O : SSet.{u}} (p : O ⟶ nerve PointedFinSet.{u}) (e : O _⦋1⦌) :
    IsInertEdge p e ↔ PointedFinSet.IsInert ((p.app (op ⦋1⦌) e).map' 0 1) := by rfl

/-- An edge `e : O _⦋1⦌` is *active* over `p : O ⟶ nerve PointedFinSet` if its image in
`PointedFinSet` is active. -/
def IsActiveEdge {O : SSet.{u}} (p : O ⟶ nerve PointedFinSet.{u}) (e : O _⦋1⦌) : Prop :=
  PointedFinSet.IsActive ((p.app (op ⦋1⦌) e).map' 0 1)

@[simp, grind =]
lemma isActiveEdge_iff {O : SSet.{u}} (p : O ⟶ nerve PointedFinSet.{u}) (e : O _⦋1⦌) :
    IsActiveEdge p e ↔ PointedFinSet.IsActive ((p.app (op ⦋1⦌) e).map' 0 1) := by rfl

/-- The fibered right mapping space $\mathrm{Hom}^{\mathrm{R},\alpha}_{\mathcal{O}}(c, x)$ of maps
from `c` to `x` lying over a base edge `α` of `nerve PointedFinSet`. -/
def fiberedRightMappingSpace {O : SSet.{u}} (p : O ⟶ nerve PointedFinSet.{u}) (c x : O _⦋0⦌)
    (α : (nerve PointedFinSet.{u}).Edge (p.app (op ⦋0⦌) c) (p.app (op ⦋0⦌) x)) :
    (O.rightMappingSpace c x : SSet.{u}).Subcomplex :=
  SSet.fiber (rightMappingSpace.map c x p) (rightMappingSpace.obj₀Equiv.symm α)

lemma fiberedRightMappingSpace_def {O : SSet.{u}} (p : O ⟶ nerve PointedFinSet.{u}) (c x : O _⦋0⦌)
    (α : (nerve PointedFinSet.{u}).Edge (p.app (op ⦋0⦌) c) (p.app (op ⦋0⦌) x)) :
    fiberedRightMappingSpace p c x α =
      SSet.fiber (rightMappingSpace.map c x p) (rightMappingSpace.obj₀Equiv.symm α) := by rfl

@[simp, grind =]
lemma mem_fiberedRightMappingSpace_iff {O : SSet.{u}} (p : O ⟶ nerve PointedFinSet.{u})
    (c x : O _⦋0⦌)
    (α : (nerve PointedFinSet.{u}).Edge (p.app (op ⦋0⦌) c) (p.app (op ⦋0⦌) x))
    {n : SimplexCategoryᵒᵖ} (s : (O.rightMappingSpace c x : SSet.{u}).obj n) :
    s ∈ (fiberedRightMappingSpace p c x α).obj n ↔
      (rightMappingSpace.map c x p).app n s =
        ((nerve PointedFinSet.{u}).rightMappingSpace (p.app (op ⦋0⦌) c)
          (p.app (op ⦋0⦌) x) : SSet.{u}).map (n.unop.const ⦋0⦌ 0).op
          (rightMappingSpace.obj₀Equiv.symm α) :=
  mem_fiber_iff _ _ _

/-- The cone map `join K Δ[0] ⟶ O` corresponding to `u : K ⟶ O.rightMappingSpace c x` via
`rightMappingSpace.fiberSliceIso` and `slice.homEquiv`. -/
noncomputable def rightMappingSpace.toJoinHom {O K : SSet.{u}} {c x : O _⦋0⦌}
    (u : K ⟶ (O.rightMappingSpace c x : SSet.{u})) : join K Δ[0] ⟶ O :=
  (slice.homEquiv (u ≫ (rightMappingSpace.fiberSliceIso c x).hom ≫
    (SSet.fiber (slice.π (SSet.const x : Δ[0] ⟶ O)) c).ι)).1

lemma rightMappingSpace.toJoinHom_def {O K : SSet.{u}} {c x : O _⦋0⦌}
    (u : K ⟶ (O.rightMappingSpace c x : SSet.{u})) :
    rightMappingSpace.toJoinHom u =
      (slice.homEquiv (u ≫ (rightMappingSpace.fiberSliceIso c x).hom ≫
        (SSet.fiber (slice.π (SSet.const x : Δ[0] ⟶ O)) c).ι)).1 := by rfl

/-- Restricting `rightMappingSpace.toJoinHom u` to the cone vertex `Δ[0]` gives `SSet.const x`. -/
lemma rightMappingSpace.inr_comp_toJoinHom {O K : SSet.{u}} {c x : O _⦋0⦌}
    (u : K ⟶ (O.rightMappingSpace c x : SSet.{u})) :
    join.inr K Δ[0] ≫ rightMappingSpace.toJoinHom u = SSet.const x :=
  (slice.homEquiv _).2

/-- Precomposition naturality of `rightMappingSpace.toJoinHom` in the source simplicial set. -/
lemma rightMappingSpace.toJoinHom_precomp {O K L : SSet.{u}} {c x : O _⦋0⦌}
    (f : L ⟶ K) (u : K ⟶ (O.rightMappingSpace c x : SSet.{u})) :
    rightMappingSpace.toJoinHom (f ≫ u) =
      join.map f (𝟙 Δ[0]) ≫ rightMappingSpace.toJoinHom u := by
  dsimp [rightMappingSpace.toJoinHom]; rw [Category.assoc, slice.homEquiv_comp_coe]

/-- Naturality of `rightMappingSpace.toJoinHom` with respect to maps of simplicial sets. -/
lemma rightMappingSpace.toJoinHom_comp {O O' K : SSet.{u}} {c x : O _⦋0⦌}
    (p : O ⟶ O') (u : K ⟶ (O.rightMappingSpace c x : SSet.{u})) :
    rightMappingSpace.toJoinHom u ≫ p =
      rightMappingSpace.toJoinHom (u ≫ rightMappingSpace.map c x p) := by
  have hconst : (𝟙 Δ[0] : Δ[0] ⟶ Δ[0]) ≫ SSet.const x ≫ p = SSet.const (p.app (op ⦋0⦌) x) := by
    rw [Category.id_comp, const_comp]
  let lhs := (rightMappingSpace.fiberSliceIso c x).hom ≫
    (SSet.fiber (slice.π (SSet.const x : Δ[0] ⟶ O)) c).ι ≫ slice.map (𝟙 Δ[0]) p hconst
  let rhs := rightMappingSpace.map c x p ≫
    (rightMappingSpace.fiberSliceIso (p.app (op ⦋0⦌) c) (p.app (op ⦋0⦌) x)).hom ≫
    (SSet.fiber (slice.π (SSet.const (p.app (op ⦋0⦌) x) : Δ[0] ⟶ O')) (p.app (op ⦋0⦌) c)).ι
  have hmap : lhs = rhs := by
    ext ⟨m⟩ s
    cases m using SimplexCategory.rec with | _ m =>
    refine slice.objEquiv.injective (Subtype.ext ?_)
    have hL : lhs.app (op ⦋m⦌) s =
        (slice.map (𝟙 Δ[0]) p hconst).app (op ⦋m⦌) (rightMappingSpace.toFiberSliceSimplex s).1 := by
      dsimp only [lhs]; simp only [NatTrans.comp_app, types_comp_apply]
      rw [rightMappingSpace.fiberSliceIso_hom_app]; rfl
    have hR : rhs.app (op ⦋m⦌) s =
        (rightMappingSpace.toFiberSliceSimplex
          ((rightMappingSpace.map c x p).app (op ⦋m⦌) s)).1 := by
      dsimp only [rhs]; simp only [NatTrans.comp_app, types_comp_apply]
      rw [rightMappingSpace.fiberSliceIso_hom_app]; rfl
    change (slice.objEquiv (lhs.app (op ⦋m⦌) s)).1 = (slice.objEquiv (rhs.app (op ⦋m⦌) s)).1
    rw [hL, hR, slice.objEquiv_map_app_coe, join.map_id, Category.id_comp,
      rightMappingSpace.objEquiv_toFiberSliceSimplex_coe,
      rightMappingSpace.objEquiv_toFiberSliceSimplex_coe, Category.assoc]
    congr 1
    exact (yonedaEquiv_symm_comp (n := ⦋m + 1⦌) (s.1 : O _⦋m + 1⦌) p).trans
      (congrArg (yonedaEquiv (X := O') (n := ⦋m + 1⦌)).symm
        (rightMappingSpace.map_app_coe p s).symm)
  dsimp [rightMappingSpace.toJoinHom]
  have h := slice.homEquiv_comp_map_coe
    (u ≫ (rightMappingSpace.fiberSliceIso c x).hom ≫
      (SSet.fiber (slice.π (SSet.const x : Δ[0] ⟶ O)) c).ι)
    (𝟙 Δ[0]) p hconst
  rw [join.map_id, Category.id_comp] at h
  dsimp only [lhs, rhs] at hmap
  rw [← h, Category.assoc, Category.assoc, hmap, ← Category.assoc, ← Category.assoc]

/-- Constructor for an edge of `nerve PointedFinSet` over `α : a.obj 0 ⟶ m` given an
identification of its target vertex with `ComposableArrows.mk₀ m`. -/
def pointedFinSetEdge {a b : (nerve PointedFinSet.{u}) _⦋0⦌}
    {m : PointedFinSet.{u}} (α : a.obj 0 ⟶ m) (hb : b = ComposableArrows.mk₀ m) :
    (nerve PointedFinSet.{u}).Edge a b :=
  Edge.mk (ComposableArrows.mk₁ α) (ComposableArrows.ext₀ rfl)
    ((ComposableArrows.ext₀ rfl : (nerve PointedFinSet.{u}).δ 0 (ComposableArrows.mk₁ α) =
      ComposableArrows.mk₀ m).trans hb.symm)

@[simp]
lemma pointedFinSetEdge_edge {a b : (nerve PointedFinSet.{u}) _⦋0⦌}
    {m : PointedFinSet.{u}} (α : a.obj 0 ⟶ m) (hb : b = ComposableArrows.mk₀ m) :
    (pointedFinSetEdge α hb).edge = ComposableArrows.mk₁ α := by rfl

/-- Condition (2) of Lurie's $\infty$-operad definition: every inert morphism in `PointedFinSet`
starting at `(p x).obj 0` admits a `p`-cocartesian lift starting at `x`. -/
abbrev HasInertLifts {O : SSet.{u}} (p : O ⟶ nerve PointedFinSet.{u}) : Prop :=
  ∀ (x : O _⦋0⦌) (m : PointedFinSet.{u}) (α : (p.app (op ⦋0⦌) x).obj 0 ⟶ m),
    PointedFinSet.IsInert α →
      ∃ (y : O _⦋0⦌) (e : O.Edge x y),
        e.IsCocartesian p ∧ (e.map p).edge = ComposableArrows.mk₁ α

/-- Condition (3) of Lurie's $\infty$-operad definition: for every `n : ℕ`, there is a categorical
equivalence `operadFiber p n ⟶ ∏ᶜ (fun _ : Fin n ↦ operadFiber p 1)` whose projections are
realized by cocartesian transformations over the inert projections `inertProj n i`. -/
abbrev HasOperadFiberSegal {O : SSet.{u}} (p : O ⟶ nerve PointedFinSet.{u}) [InnerFibration p] :
    Prop :=
  ∀ n : ℕ,
    ∃ F : (operadFiber p n : SSet.{u}) ⟶ ∏ᶜ fun _ : Fin n ↦ (operadFiber p 1 : SSet.{u}),
      QCat.IsCategoricalEquivalence
        (X := ⟨(operadFiber p n : SSet.{u}), inferInstance⟩)
        (Y := ⟨∏ᶜ fun _ : Fin n ↦ (operadFiber p 1 : SSet.{u}), inferInstance⟩)
        (ObjectProperty.homMk F) ∧
      ∀ i : Fin n,
        ∃ H : (operadFiber p n : SSet.{u}) ⊗ Δ[1] ⟶ O,
          ((operadFiber p n : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 2)) ≫ H =
            fst _ Δ[0] ≫ (operadFiber p n).ι ∧
          ((operadFiber p n : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 2)) ≫ H =
            fst _ Δ[0] ≫ F ≫ Pi.π _ i ≫ (operadFiber p 1).ι ∧
          H ≫ p = snd _ Δ[1] ≫
            (yonedaEquiv (X := nerve PointedFinSet.{u})).symm
              (ComposableArrows.mk₁ (PointedFinSet.inertProj n i)) ∧
          ∀ x : (operadFiber p n : SSet.{u}) _⦋0⦌,
            (Edge.mk' (yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ H))).IsCocartesian p

/-- Condition (4) of Lurie's $\infty$-operad definition: for every `c, x : O _⦋0⦌` with `p x = ⟨n⟩`,
every family of `p`-cocartesian lifts `e i : x ⟶ y i` of `inertProj n i`, and every
`α : (p c).obj 0 ⟶ ⟨n⟩`, postcomposition with the `e i` induces a weak homotopy equivalence
`fiberedRightMappingSpace p c x α ⟶ ∏ᶜ i, fiberedRightMappingSpace p c (y i) (α ≫ ρ^i)`. -/
abbrev HasOperadMappingSegal {O : SSet.{u}} (p : O ⟶ nerve PointedFinSet.{u}) : Prop :=
  ∀ (c : O _⦋0⦌) (n : ℕ) (x : O _⦋0⦌)
    (hx : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ (PointedFinSet.mkObj n))
    (y : Fin n → O _⦋0⦌) (e : ∀ i : Fin n, O.Edge x (y i)),
    (∀ i : Fin n, (e i).IsCocartesian p ∧
      ((e i).map p).edge = ComposableArrows.mk₁ (PointedFinSet.inertProj n i)) →
    ∀ (α : (p.app (op ⦋0⦌) c).obj 0 ⟶ PointedFinSet.mkObj n),
      let αEdge := pointedFinSetEdge α hx
      ∃ (hy : ∀ i : Fin n, p.app (op ⦋0⦌) (y i) =
          ComposableArrows.mk₀ (PointedFinSet.mkObj 1)),
        let αCompEdge (i : Fin n) := pointedFinSetEdge (α ≫ PointedFinSet.inertProj n i) (hy i)
        ∃ g : (fiberedRightMappingSpace p c x αEdge : SSet.{u}) ⟶
            ∏ᶜ fun i : Fin n ↦ (fiberedRightMappingSpace p c (y i) (αCompEdge i) : SSet.{u}),
          IsWeakHomotopyEquivalence g ∧
          ∀ i : Fin n,
            ∃ H : join (fiberedRightMappingSpace p c x αEdge : SSet.{u}) Δ[1] ⟶ O,
              join.map (𝟙 _) (stdSimplex.δ (1 : Fin 2)) ≫ H =
                rightMappingSpace.toJoinHom (fiberedRightMappingSpace p c x αEdge).ι ∧
              join.map (𝟙 _) (stdSimplex.δ (0 : Fin 2)) ≫ H =
                rightMappingSpace.toJoinHom
                  (g ≫ Pi.π _ i ≫ (fiberedRightMappingSpace p c (y i) (αCompEdge i)).ι) ∧
              join.inr _ Δ[1] ≫ H = yonedaEquiv.symm (e i).edge ∧
              H ≫ p = join.map (stdSimplex.isTerminalObj₀.from _) (𝟙 Δ[1]) ≫
                (join.stdSimplexIso 0 1).hom ≫
                (yonedaEquiv (X := nerve PointedFinSet.{u})).symm
                  (ComposableArrows.mk₂ α (PointedFinSet.inertProj n i))

/-- A morphism `p : O ⟶ nerve PointedFinSet` is an *$\infty$-operad* (Lurie, *Higher Algebra*,
Definition 2.1.1.10) if it is an inner fibration admitting inert cocartesian lifts and satisfying
both the fiber Segal condition and the multi-ary mapping space Segal condition. -/
def IsInfinityOperad {O : SSet.{u}} (p : O ⟶ nerve PointedFinSet.{u}) : Prop :=
  ∃ hp : InnerFibration p,
    have : InnerFibration p := hp
    HasInertLifts p ∧ HasOperadFiberSegal p ∧ HasOperadMappingSegal p

lemma isInfinityOperad_iff {O : SSet.{u}} (p : O ⟶ nerve PointedFinSet.{u}) :
    IsInfinityOperad p ↔
      ∃ hp : InnerFibration p,
        have : InnerFibration p := hp
        HasInertLifts p ∧ HasOperadFiberSegal p ∧ HasOperadMappingSegal p := by rfl

/-- An $\infty$-operad `p` is an inner fibration. -/
lemma IsInfinityOperad.innerFibration {O : SSet.{u}} {p : O ⟶ nerve PointedFinSet.{u}}
    (hp : IsInfinityOperad p) : InnerFibration p :=
  hp.1

/-- A *symmetric monoidal $\infty$-category* is a cocartesian fibration
`q : C ⟶ nerve PointedFinSet` that is also an $\infty$-operad. -/
def IsSymmetricMonoidalInfinityCat {C : SSet.{u}} (q : C ⟶ nerve PointedFinSet.{u}) : Prop :=
  IsInfinityOperad q ∧ CocartesianFibration q

@[simp, grind =]
lemma isSymmetricMonoidalInfinityCat_iff {C : SSet.{u}} (q : C ⟶ nerve PointedFinSet.{u}) :
    IsSymmetricMonoidalInfinityCat q ↔ IsInfinityOperad q ∧ CocartesianFibration q := by rfl

/-- A *morphism of $\infty$-operads* from `p : O ⟶ nerve PointedFinSet` to
`p' : O' ⟶ nerve PointedFinSet` is a map `f : O ⟶ O'` over `nerve PointedFinSet` that carries
`p`-cocartesian inert edges to `p'`-cocartesian edges. -/
def IsInfinityOperadMorphism {O O' : SSet.{u}} (p : O ⟶ nerve PointedFinSet.{u})
    (p' : O' ⟶ nerve PointedFinSet.{u}) (f : O ⟶ O') : Prop :=
  f ≫ p' = p ∧
    ∀ {x y : O _⦋0⦌} (e : O.Edge x y), IsInertEdge p e.edge → e.IsCocartesian p →
      (e.map f).IsCocartesian p'

@[simp, grind =]
lemma isInfinityOperadMorphism_iff {O O' : SSet.{u}} (p : O ⟶ nerve PointedFinSet.{u})
    (p' : O' ⟶ nerve PointedFinSet.{u}) (f : O ⟶ O') :
    IsInfinityOperadMorphism p p' f ↔
      f ≫ p' = p ∧
        ∀ {x y : O _⦋0⦌} (e : O.Edge x y), IsInertEdge p e.edge → e.IsCocartesian p →
          (e.map f).IsCocartesian p' := by rfl

/-- The identity is a morphism of $\infty$-operads. -/
lemma isInfinityOperadMorphism_id {O : SSet.{u}} (p : O ⟶ nerve PointedFinSet.{u}) :
    IsInfinityOperadMorphism p p (𝟙 O) :=
  ⟨Category.id_comp p, fun _ _ he ↦ he.of_edge_eq rfl⟩

/-- Morphisms of $\infty$-operads are closed under composition. -/
lemma IsInfinityOperadMorphism.comp {O O' O'' : SSet.{u}}
    {p : O ⟶ nerve PointedFinSet.{u}} {p' : O' ⟶ nerve PointedFinSet.{u}}
    {p'' : O'' ⟶ nerve PointedFinSet.{u}} {f : O ⟶ O'} {g : O' ⟶ O''}
    (hf : IsInfinityOperadMorphism p p' f) (hg : IsInfinityOperadMorphism p' p'' g) :
    IsInfinityOperadMorphism p p'' (f ≫ g) := by
  refine ⟨by rw [Category.assoc, hg.1, hf.1], fun e hin hcoc ↦ ?_⟩
  have hin' : IsInertEdge p' (e.map f).edge := by
    rw [isInertEdge_iff, Edge.map_edge,
      show p'.app (op ⦋1⦌) (f.app (op ⦋1⦌) e.edge) = p.app (op ⦋1⦌) e.edge by
        rw [← NatTrans.comp_app_apply, hf.1]]
    exact hin
  exact (hg.2 (e.map f) hin' (hf.2 e hin hcoc)).of_edge_eq rfl

/-- An $\infty$-operad `p : O ⟶ nerve PointedFinSet` is *inert* if every edge of `O` maps to an
inert morphism in `PointedFinSet`. -/
def IsInertInfinityOperad {O : SSet.{u}} (p : O ⟶ nerve PointedFinSet.{u}) : Prop :=
  IsInfinityOperad p ∧ ∀ e : O _⦋1⦌, IsInertEdge p e

@[simp, grind =]
lemma isInertInfinityOperad_iff {O : SSet.{u}} (p : O ⟶ nerve PointedFinSet.{u}) :
    IsInertInfinityOperad p ↔ IsInfinityOperad p ∧ ∀ e : O _⦋1⦌, IsInertEdge p e := by rfl

/-- An $\infty$-operad `p : O ⟶ nerve PointedFinSet` is *single-colored* if its underlying
$\infty$-category `operadFiber p 1` is categorically equivalent to `Δ[0]`. -/
def IsSingleColoredInfinityOperad {O : SSet.{u}} (p : O ⟶ nerve PointedFinSet.{u}) : Prop :=
  ∃ hp : IsInfinityOperad p,
    have : InnerFibration p := hp.innerFibration
    QCat.IsCategoricalEquivalence
      (X := ⟨(operadFiber p 1 : SSet.{u}), inferInstance⟩)
      (Y := ⟨(Δ[0] : SSet.{u}), quasicategory_of_isTerminal stdSimplex.isTerminalObj₀⟩)
      (ObjectProperty.homMk (stdSimplex.isTerminalObj₀.from _))

lemma isSingleColoredInfinityOperad_iff {O : SSet.{u}} (p : O ⟶ nerve PointedFinSet.{u}) :
    IsSingleColoredInfinityOperad p ↔
      ∃ hp : IsInfinityOperad p,
        have : InnerFibration p := hp.innerFibration
        QCat.IsCategoricalEquivalence
          (X := ⟨(operadFiber p 1 : SSet.{u}), inferInstance⟩)
          (Y := ⟨(Δ[0] : SSet.{u}), quasicategory_of_isTerminal stdSimplex.isTerminalObj₀⟩)
          (ObjectProperty.homMk (stdSimplex.isTerminalObj₀.from _)) := by rfl

/-- The *active subcomplex* of `p : O ⟶ nerve PointedFinSet`, consisting of all simplices of `O`
whose image in `nerve PointedFinSet` has exclusively active morphisms. -/
def activeOperadSubcomplex {O : SSet.{u}} (p : O ⟶ nerve PointedFinSet.{u}) : O.Subcomplex where
  obj n := {σ | ∀ (i j : Fin (n.unop.len + 1)) (h : i ≤ j),
    PointedFinSet.IsActive ((p.app n σ).map (homOfLE h))}
  map {_ _} f σ hσ i j h := by
    have hnat := NatTrans.naturality_apply p f σ
    change PointedFinSet.IsActive ((p.app _ (O.map f σ)).map (homOfLE h))
    rw [hnat]
    exact hσ (f.unop.toOrderHom i) (f.unop.toOrderHom j) (f.unop.toOrderHom.monotone h)

@[simp, grind =]
lemma mem_activeOperadSubcomplex_iff {O : SSet.{u}} (p : O ⟶ nerve PointedFinSet.{u})
    {n : SimplexCategoryᵒᵖ} (σ : O.obj n) :
    σ ∈ (activeOperadSubcomplex p).obj n ↔
      ∀ (i j : Fin (n.unop.len + 1)) (h : i ≤ j),
        PointedFinSet.IsActive ((p.app n σ).map (homOfLE h)) := by rfl

/-- A `1`-simplex of `O` lies in `activeOperadSubcomplex p` if and only if it is an active edge. -/
lemma mem_activeOperadSubcomplex_one_iff {O : SSet.{u}} (p : O ⟶ nerve PointedFinSet.{u})
    (e : O _⦋1⦌) :
    e ∈ (activeOperadSubcomplex p).obj (op ⦋1⦌) ↔ IsActiveEdge p e := by
  refine ⟨fun h ↦ h 0 1 (by decide), fun h i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j
  · exact (CategoryTheory.Functor.map_id (p.app (op ⦋1⦌) e) 0).symm ▸ PointedFinSet.isActive_id _
  · exact h
  · exact absurd hij (by decide)
  · exact (CategoryTheory.Functor.map_id (p.app (op ⦋1⦌) e) 1).symm ▸ PointedFinSet.isActive_id _

/-- The $\infty$-category $\mathrm{Alg}_{\mathcal{O}}(\mathcal{C})$ of $\mathcal{O}$-algebras in
$\mathcal{C}$: the full subcomplex of `ihomOver q p` spanned by morphisms of $\infty$-operads
`O ⟶ C`. -/
def operadAlgebra {O C : SSet.{u}} (p : O ⟶ nerve PointedFinSet.{u})
    (q : C ⟶ nerve PointedFinSet.{u}) : ((ihom O).obj C).Subcomplex where
  obj n := {σ | σ ∈ (ihomOver q p).obj n ∧
    ∀ i : Fin (n.unop.len + 1),
      IsInfinityOperadMorphism p q
        (ihomObj₀Equiv O C (((ihom O).obj C).map (SimplexCategory.const ⦋0⦌ n.unop i).op σ))}
  map {m n} f σ hσ := by
    refine ⟨(ihomOver q p).map f hσ.1, fun i ↦ ?_⟩
    have hf : f ≫ (SimplexCategory.const ⦋0⦌ n.unop i).op =
        (SimplexCategory.const ⦋0⦌ m.unop (f.unop.toOrderHom i)).op :=
      Quiver.Hom.unop_inj (by ext j; fin_cases j; rfl)
    rw [← CategoryTheory.Functor.map_comp_apply, hf]
    exact hσ.2 (f.unop.toOrderHom i)

@[simp, grind =]
lemma mem_operadAlgebra_iff {O C : SSet.{u}} (p : O ⟶ nerve PointedFinSet.{u})
    (q : C ⟶ nerve PointedFinSet.{u}) {n : SimplexCategoryᵒᵖ}
    (σ : ((ihom O).obj C).obj n) :
    σ ∈ (operadAlgebra p q).obj n ↔
      σ ∈ (ihomOver q p).obj n ∧
        ∀ i : Fin (n.unop.len + 1),
          IsInfinityOperadMorphism p q
            (ihomObj₀Equiv O C (((ihom O).obj C).map
              (SimplexCategory.const ⦋0⦌ n.unop i).op σ)) := by rfl

/-- A vertex of `(ihom O).obj C` lies in `operadAlgebra p q` if and only if its corresponding map
`O ⟶ C` is a morphism of $\infty$-operads. -/
lemma mem_operadAlgebra_obj₀_iff {O C : SSet.{u}} (p : O ⟶ nerve PointedFinSet.{u})
    (q : C ⟶ nerve PointedFinSet.{u}) (v : ((ihom O).obj C) _⦋0⦌) :
    v ∈ (operadAlgebra p q).obj (op ⦋0⦌) ↔
      IsInfinityOperadMorphism p q (ihomObj₀Equiv O C v) := by
  have hconst : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
  refine ⟨fun hv ↦ by simpa [hconst] using hv.2 0,
    fun hv ↦ ⟨(mem_ihomOver_obj₀_iff v).2 hv.1, fun i ↦ by
      obtain rfl : i = 0 := Fin.eq_zero i; simpa [hconst] using hv⟩⟩

/-- The *trivial $\infty$-operad* $\mathrm{Triv}^\otimes \subseteq N(\mathrm{Fin}_*)$, spanned by
all simplices of `nerve PointedFinSet` whose morphisms are exclusively inert. -/
def trivialOperad : (nerve PointedFinSet.{u}).Subcomplex where
  obj n := {σ | ∀ (i j : Fin (n.unop.len + 1)) (h : i ≤ j),
    PointedFinSet.IsInert (σ.map (homOfLE h))}
  map {_ _} f _ hσ i j h :=
    hσ (f.unop.toOrderHom i) (f.unop.toOrderHom j) (f.unop.toOrderHom.monotone h)

@[simp, grind =]
lemma mem_trivialOperad_iff {n : SimplexCategoryᵒᵖ} (σ : (nerve PointedFinSet.{u}).obj n) :
    σ ∈ (trivialOperad.{u}).obj n ↔
      ∀ (i j : Fin (n.unop.len + 1)) (h : i ≤ j),
        PointedFinSet.IsInert (σ.map (homOfLE h)) := by rfl

/-- A `1`-simplex of `nerve PointedFinSet` lies in `trivialOperad` if and only if its underlying
morphism is inert. -/
lemma mem_trivialOperad_one_iff (σ : (nerve PointedFinSet.{u}) _⦋1⦌) :
    σ ∈ (trivialOperad.{u}).obj (op ⦋1⦌) ↔ PointedFinSet.IsInert (σ.map' 0 1) := by
  refine ⟨fun h ↦ h 0 1 (by decide), fun h i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j
  · exact (CategoryTheory.Functor.map_id σ 0).symm ▸ PointedFinSet.isInert_id _
  · exact h
  · exact absurd hij (by decide)
  · exact (CategoryTheory.Functor.map_id σ 1).symm ▸ PointedFinSet.isInert_id _

/-- The canonical projection `trivialOperad.{u} ⟶ nerve PointedFinSet.{u}`. -/
abbrev trivialOperadProj : (trivialOperad.{u} : SSet.{u}) ⟶ nerve PointedFinSet.{u} :=
  trivialOperad.ι

/-- Universe lift of a projection `p : O ⟶ nerve PointedFinSet.{u}` to
`uliftFunctor.{u + 1, u}.obj O ⟶ nerve PointedFinSet.{u + 1}`. -/
def liftOperadProj {O : SSet.{u}} (p : O ⟶ nerve PointedFinSet.{u}) :
    uliftFunctor.{u + 1, u}.obj O ⟶ nerve PointedFinSet.{u + 1} where
  app n := ↾fun σ ↦
    (PointedFinSet.uliftFunctor.{u, u + 1}.mapComposableArrows n.unop.len).obj (p.app n σ.down)
  naturality _ _ f := by
    ext σ
    exact congrArg ((PointedFinSet.uliftFunctor.{u, u + 1}.mapComposableArrows _).obj)
      (NatTrans.naturality_apply p f σ.down)

@[simp]
lemma liftOperadProj_app {O : SSet.{u}} (p : O ⟶ nerve PointedFinSet.{u})
    {n : SimplexCategoryᵒᵖ} (σ : (uliftFunctor.{u + 1, u}.obj O).obj n) :
    (liftOperadProj p).app n σ =
      (PointedFinSet.uliftFunctor.{u, u + 1}.mapComposableArrows n.unop.len).obj (p.app n σ.down) :=
  by rfl

end SSet
