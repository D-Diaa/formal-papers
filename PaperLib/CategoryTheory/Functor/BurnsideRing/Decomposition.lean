module

public import PaperLib.CategoryTheory.Functor.BurnsideRing.BurnsideRing
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Strongly Connected Component Decomposition of the Simple Burnside Ring

This module formalizes minimal simple `C`-sets, pseudo-sources, strongly connected
categories, the canonical ring isomorphism decomposing `SimpleBurnsideRing C` as the direct
product over the strongly connected component subcategories `C_s = supp(s)`, the orthogonal
primitive idempotent laws, and the four structure theorems for simple functors over a strongly
connected category (including the unique maximal simple functor).

## Main declarations

* `PaperLib.CategoryTheory.MinimalSimpleCSet`, `PaperLib.CategoryTheory.pseudoSources`,
  `PaperLib.CategoryTheory.ComponentObj`, `PaperLib.CategoryTheory.ComponentSubcat`,
  `PaperLib.CategoryTheory.IsStronglyConnectedCategory`.
* `PaperLib.CategoryTheory.disjoint_csetSupport_minimalSimple`,
  `PaperLib.CategoryTheory.hom_isEmpty_of_ne_minimalSimple`,
  `PaperLib.CategoryTheory.hom_isEmpty_of_pseudoSource`,
  `PaperLib.CategoryTheory.existsUnique_hom_to_minimalSimple`: support disjointness, directed
  Hom-vanishing, and unique minimal simple quotients.
* `PaperLib.CategoryTheory.minimalSimpleIdempotent`, `PaperLib.CategoryTheory.componentProj`,
  `PaperLib.CategoryTheory.componentIncl`,
  `PaperLib.CategoryTheory.simpleBurnsideDecompositionEquiv`: canonical
  ring isomorphism `SimpleBurnsideRing C ≃+* ∀ s, SimpleBurnsideRing (ComponentSubcat C s)`.
* `PaperLib.CategoryTheory.isStronglyConnectedCategory_iff_isSimpleCSet_unitCSet`,
  `PaperLib.CategoryTheory.csetSupport_eq_univ_of_isStronglyConnectedCategory`,
  `PaperLib.CategoryTheory.exists_maximalSimpleCSet_of_isStronglyConnectedCategory`,
  `PaperLib.CategoryTheory.socle_homCSet_iso_sigma_maximal`: the four structure theorems for simple
  functors over a strongly connected category.
-/

open CategoryTheory

public section

namespace PaperLib.CategoryTheory

universe u

/-- A minimal simple `C`-set, defined as a simple `C`-subset of the terminal functor
`unitCSet C`. -/
abbrev MinimalSimpleCSet (C : Type u) [SmallCategory C] : Type u :=
  SimpleSubCSet (unitCSet C)

/-- The set of pseudo-sources of `C`: objects not lying in the support of any minimal simple
`C`-set. -/
def pseudoSources (C : Type u) [SmallCategory C] : Set C :=
  Set.ofPred fun x => ∀ s : MinimalSimpleCSet C, x ∉ csetSupport s.1.toCSet

/-- The object predicate defining the component full subcategory `C_s` associated with a minimal
simple `C`-set `s`. -/
abbrev ComponentObj (C : Type u) [SmallCategory C] (s : MinimalSimpleCSet C) :
    ObjectProperty C :=
  fun x => x ∈ csetSupport s.1.toCSet

/-- The full subcategory `C_s` of `C` spanned by `supp(s)`. -/
abbrev ComponentSubcat (C : Type u) [SmallCategory C] (s : MinimalSimpleCSet C) : Type u :=
  (ComponentObj C s).FullSubcategory

/-- A small category `D` is strongly connected if it has at least one object and every hom-set
`Hom_D(x, y)` is nonempty. -/
class IsStronglyConnectedCategory (D : Type u) [SmallCategory D] : Prop where
  /-- A strongly connected category has at least one object. -/
  nonempty : _root_.Nonempty D
  /-- Every ordered pair of objects in a strongly connected category has at least one morphism. -/
  hom_nonempty : ∀ x y : D, _root_.Nonempty (x ⟶ y)

section MinimalSimpleComponents

variable {C : Type u} [SmallCategory C]

theorem mem_pseudoSources_iff {x : C} :
    x ∈ pseudoSources C ↔ ∀ s : MinimalSimpleCSet C, x ∉ csetSupport s.1.toCSet :=
  Iff.rfl

theorem mem_csetSupport_minimalSimple_iff (s : MinimalSimpleCSet C) {x : C} :
    x ∈ csetSupport s.1.toCSet ↔ PUnit.unit ∈ s.1.obj x := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨⟨⟩, hx⟩⟩
    exact hx
  · intro hx
    exact ⟨⟨PUnit.unit, hx⟩⟩

/-- Distinct minimal simple `C`-sets have pairwise disjoint supports. -/
theorem disjoint_csetSupport_minimalSimple {s t : MinimalSimpleCSet C} (hst : s ≠ t) :
    Disjoint (csetSupport s.1.toCSet) (csetSupport t.1.toCSet) := by
  have : IsSimpleCSet s.1.toCSet := s.2
  have : IsSimpleCSet t.1.toCSet := t.2
  have hInfBot : s.1 ⊓ t.1 = ⊥ := disjoint_of_ne_of_isSimpleCSet (fun h => hst (Subtype.ext h))
  rw [Set.disjoint_iff_inter_eq_empty]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hs ht
  have hs' : PUnit.unit ∈ s.1.obj x := (mem_csetSupport_minimalSimple_iff s).mp hs
  have ht' : PUnit.unit ∈ t.1.obj x := (mem_csetSupport_minimalSimple_iff t).mp ht
  have hInf : PUnit.unit ∈ (s.1 ⊓ t.1).obj x := ⟨hs', ht'⟩
  rw [hInfBot] at hInf
  exact hInf

/-- The support of each minimal simple `C`-set is closed under outgoing morphisms. -/
theorem csetSupport_minimalSimple_closed (s : MinimalSimpleCSet C) {x y : C}
    (hx : x ∈ csetSupport s.1.toCSet) (α : x ⟶ y) :
    y ∈ csetSupport s.1.toCSet := by
  have hx' : PUnit.unit ∈ s.1.obj x := (mem_csetSupport_minimalSimple_iff s).mp hx
  exact (mem_csetSupport_minimalSimple_iff s).mpr (s.1.map α hx')

/-- There are no morphisms from `C_s` to `C_t` when `s ≠ t`. -/
theorem hom_isEmpty_of_ne_minimalSimple {s t : MinimalSimpleCSet C} (hst : s ≠ t)
    {x y : C} (hx : x ∈ csetSupport s.1.toCSet) (hy : y ∈ csetSupport t.1.toCSet) :
    IsEmpty (x ⟶ y) :=
  ⟨fun α => (Set.disjoint_left.mp (disjoint_csetSupport_minimalSimple hst)
    (csetSupport_minimalSimple_closed s hx α)) hy⟩

/-- There are no morphisms from `C_s` into any pseudo-source of `C`. -/
theorem hom_isEmpty_of_pseudoSource (s : MinimalSimpleCSet C) {x y : C}
    (hx : x ∈ csetSupport s.1.toCSet) (hy : y ∈ pseudoSources C) :
    IsEmpty (x ⟶ y) :=
  ⟨fun α => hy s (csetSupport_minimalSimple_closed s hx α)⟩

/-- Each component subcategory `C_s` is strongly connected. -/
instance isStronglyConnectedCategory_componentSubcat (s : MinimalSimpleCSet C) :
    IsStronglyConnectedCategory (ComponentSubcat C s) where
  nonempty := by
    have : IsSimpleCSet s.1.toCSet := s.2
    obtain ⟨x, ⟨a⟩⟩ := IsSimpleCSet.nonempty (Ω := s.1.toCSet)
    exact ⟨⟨x, Nonempty.intro a⟩⟩
  hom_nonempty x y := by
    have : IsSimpleCSet s.1.toCSet := s.2
    have hx' : PUnit.unit ∈ s.1.obj x.1 := (mem_csetSupport_minimalSimple_iff s).mp x.2
    have hy' : PUnit.unit ∈ s.1.obj y.1 := (mem_csetSupport_minimalSimple_iff s).mp y.2
    let a : s.1.toCSet.obj x.1 := ⟨PUnit.unit, hx'⟩
    let b : s.1.toCSet.obj y.1 := ⟨PUnit.unit, hy'⟩
    have hb : b ∈ (generatedSubCSet s.1.toCSet x.1 a).obj y.1 := by
      rw [generatedSubCSet_eq_top x.1 a]
      trivial
    rcases hb with ⟨α, _⟩
    exact ⟨ObjectProperty.homMk α⟩

private noncomputable def homToMinimalSimpleOfMem (s : MinimalSimpleCSet C) (T : CSet C)
    (hSub : ∀ y : C, y ∈ csetSupport T → y ∈ csetSupport s.1.toCSet) :
    T ⟶ s.1.toCSet where
  app y := FintypeCat.homMk fun b =>
    ⟨PUnit.unit, (mem_csetSupport_minimalSimple_iff s).mp (hSub y ⟨b⟩)⟩
  naturality _ _ _ := by ext; rfl

/-- For every simple `C`-set `T`, there is a unique minimal simple `C`-set `s` receiving a
natural transformation from `T`; moreover `T ⟶ s.1.toCSet` is componentwise surjective and
satisfies `supp(T) ⊆ supp(s)`. -/
theorem existsUnique_hom_to_minimalSimple (T : CSet C) [IsSimpleCSet T] :
    (∃! s : MinimalSimpleCSet C, _root_.Nonempty (T ⟶ s.1.toCSet)) ∧
      ∀ s : MinimalSimpleCSet C, ∀ η : T ⟶ s.1.toCSet,
        csetSupport T ⊆ csetSupport s.1.toCSet ∧
          ∀ x : C, Function.Surjective (η.app x) := by
  have hProp : ∀ (s : MinimalSimpleCSet C) (η : T ⟶ s.1.toCSet),
      csetSupport T ⊆ csetSupport s.1.toCSet ∧
        ∀ x : C, Function.Surjective (η.app x) := by
    intro s η
    have : IsSimpleCSet s.1.toCSet := s.2
    exact ⟨csetSupport_mono_of_hom η,
      fun x => app_surjective_of_isSimpleCSet η IsSimpleCSet.nonempty x⟩
  refine ⟨?_, hProp⟩
  obtain ⟨x₀, ⟨a₀⟩⟩ := IsSimpleCSet.nonempty (Ω := T)
  let τ : T ⟶ unitCSet C :=
    { app := fun _ => FintypeCat.homMk fun _ => PUnit.unit
      naturality := fun _ _ _ => rfl }
  let τtilde : T ⟶ (csetSocle (unitCSet C)).toCSet := csetSocle.lift τ
  rcases (τtilde.app x₀ a₀).2 with ⟨s, hMem₀⟩
  have hSub : ∀ y : C, y ∈ csetSupport T → y ∈ csetSupport s.1.toCSet := by
    rintro y ⟨b⟩
    have hb : b ∈ (generatedSubCSet T x₀ a₀).obj y := by
      rw [generatedSubCSet_eq_top x₀ a₀]
      trivial
    rcases hb with ⟨α, rfl⟩
    exact csetSupport_minimalSimple_closed s
      ((mem_csetSupport_minimalSimple_iff s).mpr hMem₀) α
  refine ⟨s, ⟨homToMinimalSimpleOfMem s T hSub⟩, ?_⟩
  rintro t ⟨η⟩
  by_contra hNe
  have hSubS := (hProp s (homToMinimalSimpleOfMem s T hSub)).1
  have hSubT := (hProp t η).1
  have hx₀ : x₀ ∈ csetSupport T := ⟨a₀⟩
  exact Set.disjoint_left.mp (disjoint_csetSupport_minimalSimple hNe)
    (hSubT hx₀) (hSubS hx₀)

end MinimalSimpleComponents

section RingDecomposition

variable {C : Type u} [SmallCategory C] [FinCategory C]

instance finite_minimalSimpleCSet : Finite (MinimalSimpleCSet C) := by
  classical
  refine Finite.of_injective
    (fun s : MinimalSimpleCSet C => fun x : C => decide (PUnit.unit ∈ s.1.obj x)) ?_
  intro s₁ s₂ h
  apply Subtype.ext
  ext x p
  cases p
  exact ⟨fun h1 => of_decide_eq_true ((congr_fun h x).symm.trans (decide_eq_true h1)),
    fun h2 => of_decide_eq_true ((congr_fun h x).trans (decide_eq_true h2))⟩

noncomputable instance fintypeMinimalSimpleCSet : Fintype (MinimalSimpleCSet C) :=
  Fintype.ofFinite (MinimalSimpleCSet C)

noncomputable instance fintypeComponentSubcat (s : MinimalSimpleCSet C) :
    Fintype (ComponentSubcat C s) :=
  Fintype.ofInjective (fun x : ComponentSubcat C s => x.1)
    (fun _ _ h => ObjectProperty.FullSubcategory.ext h)

noncomputable instance finCategoryComponentSubcat (s : MinimalSimpleCSet C) :
    FinCategory (ComponentSubcat C s) where
  fintypeObj := fintypeComponentSubcat s
  fintypeHom x y :=
    Fintype.ofEquiv (x.1 ⟶ y.1)
      { toFun := ObjectProperty.homMk
        invFun := fun f => f.hom
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }

/-- Restriction of a `C`-set along the full subcategory inclusion `ComponentSubcat C s ⥤ C`.
-/
@[expose] def resCSet (s : MinimalSimpleCSet C) : CSet C ⥤ CSet (ComponentSubcat C s) where
  obj Ω :=
    { obj := fun x => Ω.obj x.1
      map := fun α => Ω.map α.hom
      map_id := fun x => Ω.map_id x.1
      map_comp := fun α β => Ω.map_comp α.hom β.hom }
  map η :=
    { app := fun x => η.app x.1
      naturality := fun _ _ α => η.naturality α.hom }

omit [FinCategory C] in
@[simp] lemma resCSet_obj_obj (s : MinimalSimpleCSet C) (Ω : CSet C)
    (x : ComponentSubcat C s) :
    ((resCSet s).obj Ω).obj x = Ω.obj x.1 := by rfl

omit [FinCategory C] in
@[simp] lemma resCSet_obj_map (s : MinimalSimpleCSet C) (Ω : CSet C)
    {x y : ComponentSubcat C s} (α : x ⟶ y) :
    ((resCSet s).obj Ω).map α = Ω.map α.hom := by rfl

omit [FinCategory C] in
@[simp] lemma resCSet_map_app (s : MinimalSimpleCSet C) {Ω Λ : CSet C} (η : Ω ⟶ Λ)
    (x : ComponentSubcat C s) :
    ((resCSet s).map η).app x = η.app x.1 := by rfl

/-- Restriction preserves finite coproducts of `C`-sets. -/
def resCSet.sumIso (s : MinimalSimpleCSet C) (Ω Λ : CSet C) :
    (resCSet s).obj (sumCSet Ω Λ) ≅
      sumCSet ((resCSet s).obj Ω) ((resCSet s).obj Λ) :=
  Iso.refl _

/-- Restriction preserves Cartesian products of `C`-sets. -/
def resCSet.prodIso (s : MinimalSimpleCSet C) (Ω Λ : CSet C) :
    (resCSet s).obj (prodCSet Ω Λ) ≅
      prodCSet ((resCSet s).obj Ω) ((resCSet s).obj Λ) :=
  Iso.refl _

/-- Restriction maps the terminal `C`-set `unitCSet C` to `unitCSet (ComponentSubcat C s)`.
-/
def resCSet.unitIso (s : MinimalSimpleCSet C) :
    (resCSet s).obj (unitCSet C) ≅ unitCSet (ComponentSubcat C s) :=
  Iso.refl _

/-- Fiber type of the zero-extension of a `ComponentSubcat C s`-set at `x : C`, avoiding
dependent casts on morphism actions and naturality squares. -/
@[ext]
structure ExtFiber (s : MinimalSimpleCSet C) (G : CSet (ComponentSubcat C s)) (x : C) :
    Type u where
  /-- Proof that `x` belongs to `supp(s)`. -/
  hx : x ∈ csetSupport s.1.toCSet
  /-- Element in the fiber `G.obj ⟨x, hx⟩`. -/
  val : G.obj ⟨x, hx⟩

/-- Equivalence identifying `ExtFiber s G x` with the dependent sum over `x ∈ supp(s)`. -/
def extFiberEquiv (s : MinimalSimpleCSet C)
    (G : CSet (ComponentSubcat C s)) (x : C) :
    (Σ h : PLift (x ∈ csetSupport s.1.toCSet), G.obj ⟨x, h.down⟩) ≃ ExtFiber s G x where
  toFun p := ⟨p.1.down, p.2⟩
  invFun a := ⟨⟨a.hx⟩, a.val⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance finite_extFiber (s : MinimalSimpleCSet C)
    (G : CSet (ComponentSubcat C s)) (x : C) :
    Finite (ExtFiber s G x) :=
  Finite.of_equiv _ (extFiberEquiv s G x)

/-- Extension by zero of a `ComponentSubcat C s`-set to all of `C`. -/
@[expose] def extCSet (s : MinimalSimpleCSet C) :
    CSet (ComponentSubcat C s) ⥤ CSet C where
  obj G :=
    { obj := fun x => FintypeCat.of (ExtFiber s G x)
      map := @fun x y α =>
        FintypeCat.homMk
          ((fun a : ExtFiber s G x =>
            (⟨csetSupport_minimalSimple_closed s a.hx α,
              G.map (ObjectProperty.homMk α :
                ⟨x, a.hx⟩ ⟶ ⟨y, csetSupport_minimalSimple_closed s a.hx α⟩) a.val⟩ :
              ExtFiber s G y)) :
            FintypeCat.of (ExtFiber s G x) → FintypeCat.of (ExtFiber s G y))
      map_id := fun x => by
        ext a
        exact ConcreteCategory.congr_hom (G.map_id ⟨x, a.hx⟩) a.val
      map_comp := @fun x y z α β => by
        ext a
        exact ConcreteCategory.congr_hom
          (G.map_comp
            (ObjectProperty.homMk α :
              ⟨x, a.hx⟩ ⟶ ⟨y, csetSupport_minimalSimple_closed s a.hx α⟩)
            (ObjectProperty.homMk β :
              ⟨y, csetSupport_minimalSimple_closed s a.hx α⟩ ⟶
                ⟨z, csetSupport_minimalSimple_closed s
                  (csetSupport_minimalSimple_closed s a.hx α) β⟩))
          a.val }
  map φ :=
    { app := fun x =>
        FintypeCat.homMk
          ((fun a : ExtFiber s _ x =>
            (⟨a.hx, φ.app ⟨x, a.hx⟩ a.val⟩ : ExtFiber s _ x)) :
            FintypeCat.of (ExtFiber s _ x) → FintypeCat.of (ExtFiber s _ x))
      naturality := @fun x y α => by
        ext a
        exact ConcreteCategory.congr_hom
          (φ.naturality (ObjectProperty.homMk α :
            ⟨x, a.hx⟩ ⟶ ⟨y, csetSupport_minimalSimple_closed s a.hx α⟩))
          a.val }

private def resExtIso (s : MinimalSimpleCSet C)
    (G : CSet (ComponentSubcat C s)) :
    (resCSet s).obj ((extCSet s).obj G) ≅ G where
  hom :=
    { app := fun x =>
        FintypeCat.homMk
          ((fun a : ExtFiber s G x.1 => a.val) :
            ((resCSet s).obj ((extCSet s).obj G)).obj x → G.obj x)
      naturality := @fun _ _ _ => rfl }
  inv :=
    { app := fun x =>
        FintypeCat.homMk
          ((fun b : G.obj x => (⟨x.2, b⟩ : ExtFiber s G x.1)) :
            G.obj x → ((resCSet s).obj ((extCSet s).obj G)).obj x)
      naturality := @fun _ _ _ => rfl }
  hom_inv_id := by
    ext x a
    rfl
  inv_hom_id := rfl

private def resExtIsoEmptyOfNe {s t : MinimalSimpleCSet C} (hst : t ≠ s)
    (G : CSet (ComponentSubcat C s)) :
    (resCSet t).obj ((extCSet s).obj G) ≅ emptyCSet (ComponentSubcat C t) where
  hom :=
    { app := fun x =>
        FintypeCat.homMk
          ((fun a : ExtFiber s G x.1 =>
            have hxT : x.1 ∈ csetSupport t.1.toCSet := x.2
            False.elim (Set.disjoint_left.mp (disjoint_csetSupport_minimalSimple hst) hxT a.hx)) :
            ((resCSet t).obj ((extCSet s).obj G)).obj x →
              (emptyCSet (ComponentSubcat C t)).obj x)
      naturality := @fun x _ _ => by
        ext a
        have hxT : x.1 ∈ csetSupport t.1.toCSet := x.2
        have hxS : x.1 ∈ csetSupport s.1.toCSet := a.hx
        exact False.elim (Set.disjoint_left.mp (disjoint_csetSupport_minimalSimple hst) hxT hxS) }
  inv := emptyCSet.from _
  hom_inv_id := by
    ext x a
    have hxT : x.1 ∈ csetSupport t.1.toCSet := x.2
    have hxS : x.1 ∈ csetSupport s.1.toCSet := a.hx
    exact False.elim (Set.disjoint_left.mp (disjoint_csetSupport_minimalSimple hst) hxT hxS)
  inv_hom_id := emptyCSet.hom_ext _ _

/-- Extension by zero preserves binary coproducts of `ComponentSubcat C s`-sets. -/
def extSumIso (s : MinimalSimpleCSet C)
    (G₁ G₂ : CSet (ComponentSubcat C s)) :
    (extCSet s).obj (sumCSet G₁ G₂) ≅
      sumCSet ((extCSet s).obj G₁) ((extCSet s).obj G₂) where
  hom :=
    { app := fun x =>
        FintypeCat.homMk
          ((fun a : ExtFiber s (sumCSet G₁ G₂) x =>
            match a.val with
            | Sum.inl b => (Sum.inl (⟨a.hx, b⟩ : ExtFiber s G₁ x) :
                ((sumCSet ((extCSet s).obj G₁) ((extCSet s).obj G₂)).obj x))
            | Sum.inr c => (Sum.inr (⟨a.hx, c⟩ : ExtFiber s G₂ x) :
                ((sumCSet ((extCSet s).obj G₁) ((extCSet s).obj G₂)).obj x))) :
            ((extCSet s).obj (sumCSet G₁ G₂)).obj x →
              (sumCSet ((extCSet s).obj G₁) ((extCSet s).obj G₂)).obj x)
      naturality := @fun x y α => by
        ext a
        rcases a with ⟨hx, b | c⟩ <;> rfl }
  inv :=
    sumCSet.desc
      ((extCSet s).map (sumCSet.inl G₁ G₂))
      ((extCSet s).map (sumCSet.inr G₁ G₂))
  hom_inv_id := by
    ext x a
    rcases a with ⟨hx, b | c⟩ <;> rfl
  inv_hom_id := sumCSet.hom_ext
    (by
      ext x a
      rfl)
    (by
      ext x a
      rfl)

omit [FinCategory C] in
private lemma isSimpleCSet_extCSet (s : MinimalSimpleCSet C)
    (G : CSet (ComponentSubcat C s)) [IsSimpleCSet G] :
    IsSimpleCSet ((extCSet s).obj G) where
  nonempty := by
    obtain ⟨⟨x, hx⟩, ⟨a⟩⟩ := IsSimpleCSet.nonempty (Ω := G)
    exact ⟨x, ⟨((⟨hx, a⟩ : ExtFiber s G x) : ((extCSet s).obj G).obj x)⟩⟩
  eq_bot_or_eq_top U := by
    let U' : SubCSet G :=
      { obj := fun x =>
          { a : G.obj x |
            ((⟨x.2, a⟩ : ExtFiber s G x.1) : ((extCSet s).obj G).obj x.1) ∈ U.obj x.1 }
        map := @fun x y α a ha => U.map α.hom ha }
    rcases IsSimpleCSet.eq_bot_or_eq_top U' with hBot | hTop
    · left
      refine Subfunctor.ext ?_
      funext x
      change U.obj x = ∅
      rw [Set.eq_empty_iff_forall_notMem]
      rintro ⟨hx, a⟩ ha
      have hMem : a ∈ U'.obj ⟨x, hx⟩ := ha
      rw [hBot] at hMem
      exact hMem
    · right
      refine Subfunctor.ext ?_
      funext x
      change U.obj x = Set.univ
      rw [Set.eq_univ_iff_forall]
      rintro ⟨hx, a⟩
      have hInTop : a ∈ (⊤ : SubCSet G).obj ⟨x, hx⟩ := Set.mem_univ a
      rw [← hTop] at hInTop
      exact hInTop

omit [FinCategory C] in
private lemma isSimpleCSet_resCSet_of_subset (s : MinimalSimpleCSet C) (T : CSet C)
    [IsSimpleCSet T] (hSub : csetSupport T ⊆ csetSupport s.1.toCSet) :
    IsSimpleCSet ((resCSet s).obj T) where
  nonempty := by
    obtain ⟨x, ⟨a⟩⟩ := IsSimpleCSet.nonempty (Ω := T)
    exact ⟨⟨x, hSub ⟨a⟩⟩, ⟨a⟩⟩
  eq_bot_or_eq_top U := by
    let U' : SubCSet T :=
      { obj := fun x => { a : T.obj x | ∃ hx : x ∈ csetSupport s.1.toCSet, a ∈ U.obj ⟨x, hx⟩ }
        map := @fun x y α a ⟨hx, ha⟩ =>
          ⟨csetSupport_minimalSimple_closed s hx α,
            U.map (ObjectProperty.homMk α :
              ⟨x, hx⟩ ⟶ ⟨y, csetSupport_minimalSimple_closed s hx α⟩) ha⟩ }
    rcases IsSimpleCSet.eq_bot_or_eq_top U' with hBot | hTop
    · left
      refine Subfunctor.ext ?_
      funext x
      rcases x with ⟨x, hx⟩
      change U.obj ⟨x, hx⟩ = ∅
      rw [Set.eq_empty_iff_forall_notMem]
      intro a ha
      have hMem : a ∈ U'.obj x := ⟨hx, ha⟩
      rw [hBot] at hMem
      exact hMem
    · right
      refine Subfunctor.ext ?_
      funext x
      rcases x with ⟨x, hx⟩
      change U.obj ⟨x, hx⟩ = Set.univ
      rw [Set.eq_univ_iff_forall]
      intro a
      have hInTop : a ∈ (⊤ : SubCSet T).obj x := Set.mem_univ a
      rw [← hTop] at hInTop
      rcases hInTop with ⟨_, ha⟩
      exact ha

private def extResIsoOfSubset (s : MinimalSimpleCSet C) (T : CSet C)
    (hSub : csetSupport T ⊆ csetSupport s.1.toCSet) :
    (extCSet s).obj ((resCSet s).obj T) ≅ T where
  hom :=
    { app := fun x =>
        FintypeCat.homMk
          ((fun a : ExtFiber s ((resCSet s).obj T) x => a.val) :
            ((extCSet s).obj ((resCSet s).obj T)).obj x → T.obj x)
      naturality := @fun _ _ _ => rfl }
  inv :=
    { app := fun x =>
        FintypeCat.homMk
          ((fun b : T.obj x => (⟨hSub ⟨b⟩, b⟩ : ExtFiber s ((resCSet s).obj T) x)) :
            T.obj x → ((extCSet s).obj ((resCSet s).obj T)).obj x)
      naturality := @fun _ _ _ => rfl }
  hom_inv_id := by
    ext x a
    rfl
  inv_hom_id := rfl

/-- Restriction along `ComponentSubcat C s` commutes with taking the socle of a `C`-set. -/
noncomputable def resSocleIso (s : MinimalSimpleCSet C) (Ω : CSet C) :
    (resCSet s).obj (csetSocle Ω).toCSet ≅ (csetSocle ((resCSet s).obj Ω)).toCSet := by
  classical
  let hom : (resCSet s).obj (csetSocle Ω).toCSet ⟶ (csetSocle ((resCSet s).obj Ω)).toCSet :=
    { app := fun x => FintypeCat.homMk fun a => ⟨a.1, by
        rcases a.2 with ⟨⟨T, hT⟩, haT⟩
        have : IsSimpleCSet T.toCSet := hT
        have hSub : csetSupport T.toCSet ⊆ csetSupport s.1.toCSet := by
          intro y hy
          rcases hy with ⟨⟨b, hbT⟩⟩
          obtain ⟨s', ⟨η⟩, _⟩ := (existsUnique_hom_to_minimalSimple T.toCSet).1
          have hSubS' := ((existsUnique_hom_to_minimalSimple T.toCSet).2 s' η).1
          have hxS' : x.1 ∈ csetSupport s'.1.toCSet := hSubS' ⟨⟨a.1, haT⟩⟩
          have hsEq : s' = s := by
            by_contra hNe
            exact Set.disjoint_left.mp (disjoint_csetSupport_minimalSimple hNe) hxS' x.2
          rw [← hsEq]
          exact hSubS' ⟨⟨b, hbT⟩⟩
        let T' : SubCSet ((resCSet s).obj Ω) :=
          { obj := fun y => T.obj y.1
            map := @fun _ _ α _ hb => T.map α.hom hb }
        have : IsSimpleCSet T'.toCSet :=
          isSimpleCSet_resCSet_of_subset s T.toCSet hSub
        exact ⟨⟨T', inferInstance⟩, haT⟩⟩
      naturality := @fun _ _ _ => rfl }
  have hIso : IsIso hom := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro x
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨?_, ?_⟩
    · intro a₁ a₂ hEq
      have hVal : a₁.1 = a₂.1 :=
        congrArg
          (fun z : { v : Ω.obj x.1 // v ∈ (csetSocle ((resCSet s).obj Ω)).obj x } => z.1) hEq
      exact Subtype.ext hVal
    · rintro ⟨b, ⟨G, hG⟩, hbG⟩
      have : IsSimpleCSet G.toCSet := hG
      let G' : SubCSet Ω :=
        { obj := fun y => { c : Ω.obj y | ∃ hy : y ∈ csetSupport s.1.toCSet, c ∈ G.obj ⟨y, hy⟩ }
          map := @fun y z α c ⟨hy, hc⟩ =>
            ⟨csetSupport_minimalSimple_closed s hy α,
              G.map (ObjectProperty.homMk α :
                ⟨y, hy⟩ ⟶ ⟨z, csetSupport_minimalSimple_closed s hy α⟩) hc⟩ }
      have hG'Simple : IsSimpleCSet G'.toCSet := by
        refine ⟨⟨x.1, ⟨⟨b, x.2, hbG⟩⟩⟩, ?_⟩
        intro W
        let W' : SubCSet G.toCSet :=
          { obj := fun y => { c : G.toCSet.obj y |
              (⟨c.1, y.2, c.2⟩ : G'.toCSet.obj y.1) ∈ W.obj y.1 }
            map := @fun _ _ α _ hc => W.map α.hom hc }
        rcases IsSimpleCSet.eq_bot_or_eq_top W' with hBot | hTop
        · left
          refine Subfunctor.ext ?_
          funext y
          change W.obj y = ∅
          rw [Set.eq_empty_iff_forall_notMem]
          rintro ⟨c, hy, hc⟩ hMem
          have hIn : (⟨c, hc⟩ : G.toCSet.obj ⟨y, hy⟩) ∈ W'.obj ⟨y, hy⟩ := hMem
          rw [hBot] at hIn
          exact hIn
        · right
          refine Subfunctor.ext ?_
          funext y
          change W.obj y = Set.univ
          rw [Set.eq_univ_iff_forall]
          rintro ⟨c, hy, hc⟩
          have hIn : (⟨c, hc⟩ : G.toCSet.obj ⟨y, hy⟩) ∈ (⊤ : SubCSet G.toCSet).obj ⟨y, hy⟩ :=
            Set.mem_univ _
          rw [← hTop] at hIn
          exact hIn
      have hbSoc : b ∈ (csetSocle Ω).obj x.1 := ⟨⟨G', hG'Simple⟩, x.2, hbG⟩
      exact ⟨⟨b, hbSoc⟩, rfl⟩
  exact asIso hom

instance isSemisimpleCSet_resCSet {s : MinimalSimpleCSet C} (Ω : CSet C)
    [IsSemisimpleCSet Ω] :
    IsSemisimpleCSet ((resCSet s).obj Ω) := by
  have e : (csetSocle ((resCSet s).obj Ω)).toCSet ≅ (resCSet s).obj Ω :=
    (resSocleIso s Ω).symm.trans
      ((resCSet s).mapIso
        ((eqToIso (congrArg SubCSet.toCSet (csetSocle_eq_top Ω))).trans (SubCSet.topIso Ω)))
  exact IsSemisimpleCSet.of_iso e

instance isSemisimpleCSet_extCSet {s : MinimalSimpleCSet C}
    (G : CSet (ComponentSubcat C s)) [IsSemisimpleCSet G] :
    IsSemisimpleCSet ((extCSet s).obj G) := by
  obtain ⟨n, F, hF, ⟨e⟩⟩ :=
    (isSemisimpleCSet_iff_exists_sigma_simple G).mp inferInstance
  have : ∀ i : Fin n, IsSimpleCSet ((extCSet s).obj (F i)) :=
    fun i => isSimpleCSet_extCSet s (F i)
  have eSum : sigmaCSet (fun i : ULift.{u} (Fin n) => (extCSet s).obj (F i.down)) ≅
      (extCSet s).obj (sigmaCSet (fun i : ULift.{u} (Fin n) => F i.down)) := by
    let hom : sigmaCSet (fun i : ULift.{u} (Fin n) => (extCSet s).obj (F i.down)) ⟶
        (extCSet s).obj (sigmaCSet (fun i : ULift.{u} (Fin n) => F i.down)) :=
      sigmaCSet.desc fun ⟨i⟩ =>
        (extCSet s).map (sigmaCSet.iota (fun k : ULift.{u} (Fin n) => F k.down) ⟨i⟩)
    let inv : (extCSet s).obj (sigmaCSet (fun i : ULift.{u} (Fin n) => F i.down)) ⟶
        sigmaCSet (fun i : ULift.{u} (Fin n) => (extCSet s).obj (F i.down)) :=
      { app := fun x =>
          FintypeCat.homMk
            ((fun a : ExtFiber s (sigmaCSet fun i : ULift.{u} (Fin n) => F i.down) x =>
              (⟨⟨a.val.1.down⟩, (⟨a.hx, a.val.2⟩ : ExtFiber s (F a.val.1.down) x)⟩ :
                (sigmaCSet fun i : ULift.{u} (Fin n) => (extCSet s).obj (F i.down)).obj x)) :
              ((extCSet s).obj (sigmaCSet fun i : ULift.{u} (Fin n) => F i.down)).obj x →
                (sigmaCSet fun i : ULift.{u} (Fin n) => (extCSet s).obj (F i.down)).obj x)
        naturality := @fun x y α => by
          ext a
          rcases a with ⟨hx, ⟨⟨i⟩, b⟩⟩
          rfl }
    refine
      { hom := hom
        inv := inv
        hom_inv_id := sigmaCSet.hom_ext fun ⟨i⟩ => by
          ext x a
          rfl
        inv_hom_id := by
          ext x a
          rcases a with ⟨hx, ⟨⟨i⟩, b⟩⟩
          rfl }
  exact IsSemisimpleCSet.of_iso (eSum.trans ((extCSet s).mapIso e.symm))

/-- Component projection ring homomorphism
`componentProj s : SimpleBurnsideRing C →+* SimpleBurnsideRing (ComponentSubcat C s)`. -/
noncomputable def componentProj (s : MinimalSimpleCSet C) :
    SimpleBurnsideRing C →+* SimpleBurnsideRing (ComponentSubcat C s) :=
  SimpleBurnsideRing.liftRingHom
    (fun Ω =>
      have := Ω.2
      SimpleBurnsideRing.of ((resCSet s).obj Ω.1))
    (fun {Ω Λ : SemisimpleCSet C} ⟨e⟩ =>
      have := Ω.2
      have := Λ.2
      SimpleBurnsideRing.of_congr ((resCSet s).mapIso e))
    (fun Ω Λ : SemisimpleCSet C =>
      have := Ω.2
      have := Λ.2
      (SimpleBurnsideRing.of_congr (resCSet.sumIso s Ω.1 Λ.1)).trans
        (SimpleBurnsideRing.of_sumCSet ((resCSet s).obj Ω.1) ((resCSet s).obj Λ.1)))
    (by
      have hIso :
          (resCSet s).obj (csetSocle (unitCSet C)).toCSet ≅
            (csetSocle (unitCSet (ComponentSubcat C s))).toCSet :=
        (resSocleIso s (unitCSet C)).trans (csetSocle.congr (resCSet.unitIso s))
      exact SimpleBurnsideRing.of_congr hIso)
    (fun Ω Λ : SemisimpleCSet C => by
      have := Ω.2
      have := Λ.2
      have hIso :
          (resCSet s).obj (csetSocle (prodCSet Ω.1 Λ.1)).toCSet ≅
            (csetSocle (prodCSet ((resCSet s).obj Ω.1) ((resCSet s).obj Λ.1))).toCSet :=
        (resSocleIso s (prodCSet Ω.1 Λ.1)).trans
          (csetSocle.congr (resCSet.prodIso s Ω.1 Λ.1))
      exact (SimpleBurnsideRing.of_congr hIso).trans
        ((SimpleBurnsideRing.ofSocle_csetSocle _).symm.trans
          (SimpleBurnsideRing.of_prodCSet_of_semisimple
            ((resCSet s).obj Ω.1) ((resCSet s).obj Λ.1))))

@[simp] theorem componentProj_of (s : MinimalSimpleCSet C) (Ω : CSet C) [IsSemisimpleCSet Ω] :
    componentProj s (SimpleBurnsideRing.of Ω) =
      SimpleBurnsideRing.of ((resCSet s).obj Ω) :=
  SimpleBurnsideRing.liftRingHom_of
    (fun Λ : SemisimpleCSet C =>
      have := Λ.2
      SimpleBurnsideRing.of ((resCSet s).obj Λ.1))
    (fun {Ω₁ Ω₂ : SemisimpleCSet C} ⟨e⟩ =>
      have := Ω₁.2
      have := Ω₂.2
      SimpleBurnsideRing.of_congr ((resCSet s).mapIso e))
    (fun Ω₁ Ω₂ : SemisimpleCSet C =>
      have := Ω₁.2
      have := Ω₂.2
      (SimpleBurnsideRing.of_congr (resCSet.sumIso s Ω₁.1 Ω₂.1)).trans
        (SimpleBurnsideRing.of_sumCSet ((resCSet s).obj Ω₁.1) ((resCSet s).obj Ω₂.1)))
    _ _ Ω

/-- Component additive embedding
`componentIncl s : SimpleBurnsideRing (ComponentSubcat C s) →+ SimpleBurnsideRing C`. -/
noncomputable def componentIncl (s : MinimalSimpleCSet C) :
    SimpleBurnsideRing (ComponentSubcat C s) →+ SimpleBurnsideRing C :=
  SimpleBurnsideRing.liftAddHom
    (fun G =>
      have := G.2
      SimpleBurnsideRing.of ((extCSet s).obj G.1))
    (fun {G₁ G₂ : SemisimpleCSet (ComponentSubcat C s)} ⟨e⟩ =>
      have := G₁.2
      have := G₂.2
      SimpleBurnsideRing.of_congr ((extCSet s).mapIso e))
    (fun G₁ G₂ : SemisimpleCSet (ComponentSubcat C s) =>
      have := G₁.2
      have := G₂.2
      (SimpleBurnsideRing.of_congr (extSumIso s G₁.1 G₂.1)).trans
        (SimpleBurnsideRing.of_sumCSet ((extCSet s).obj G₁.1) ((extCSet s).obj G₂.1)))

@[simp] theorem componentIncl_of (s : MinimalSimpleCSet C)
    (G : CSet (ComponentSubcat C s)) [IsSemisimpleCSet G] :
    componentIncl s (SimpleBurnsideRing.of G) =
      SimpleBurnsideRing.of ((extCSet s).obj G) :=
  SimpleBurnsideRing.liftAddHom_of
    (fun H : SemisimpleCSet (ComponentSubcat C s) =>
      have := H.2
      SimpleBurnsideRing.of ((extCSet s).obj H.1))
    (fun {G₁ G₂ : SemisimpleCSet (ComponentSubcat C s)} ⟨e⟩ =>
      have := G₁.2
      have := G₂.2
      SimpleBurnsideRing.of_congr ((extCSet s).mapIso e))
    (fun G₁ G₂ : SemisimpleCSet (ComponentSubcat C s) =>
      have := G₁.2
      have := G₂.2
      (SimpleBurnsideRing.of_congr (extSumIso s G₁.1 G₂.1)).trans
        (SimpleBurnsideRing.of_sumCSet ((extCSet s).obj G₁.1) ((extCSet s).obj G₂.1))) G

private theorem componentProj_componentIncl_self (s : MinimalSimpleCSet C)
    (x : SimpleBurnsideRing (ComponentSubcat C s)) :
    componentProj s (componentIncl s x) = x := by
  induction x using SimpleBurnsideRing.induction_on_simple with
  | h_zero => rw [map_zero, map_zero]
  | h_simple G =>
    rw [componentIncl_of, componentProj_of]
    exact SimpleBurnsideRing.of_congr (resExtIso s G)
  | h_add a b ha hb => rw [map_add, map_add, ha, hb]
  | h_neg a ha => rw [map_neg, map_neg, ha]

private theorem componentProj_componentIncl_of_ne {s t : MinimalSimpleCSet C} (hst : t ≠ s)
    (x : SimpleBurnsideRing (ComponentSubcat C s)) :
    componentProj t (componentIncl s x) = 0 := by
  induction x using SimpleBurnsideRing.induction_on_simple with
  | h_zero => rw [map_zero, map_zero]
  | h_simple G =>
    rw [componentIncl_of, componentProj_of]
    exact (SimpleBurnsideRing.of_congr (resExtIsoEmptyOfNe hst G)).trans
      SimpleBurnsideRing.of_emptyCSet
  | h_add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | h_neg a ha => rw [map_neg, map_neg, ha, neg_zero]

end RingDecomposition

/-- Canonical ring isomorphism decomposing `SimpleBurnsideRing C` as the direct product of
`SimpleBurnsideRing (ComponentSubcat C s)` over all minimal simple `C`-sets `s`. -/
noncomputable def simpleBurnsideDecompositionEquiv (C : Type u)
    [SmallCategory C] [FinCategory C] :
    SimpleBurnsideRing C ≃+*
      (∀ s : MinimalSimpleCSet C, SimpleBurnsideRing (ComponentSubcat C s)) where
  toFun x s := componentProj s x
  invFun y := ∑ s : MinimalSimpleCSet C, componentIncl s (y s)
  left_inv x := by
    induction x using SimpleBurnsideRing.induction_on_simple with
    | h_zero =>
      change ∑ s : MinimalSimpleCSet C, componentIncl s (componentProj s 0) = 0
      simp only [map_zero, Finset.sum_const_zero]
    | h_add a b ha hb =>
      change ∑ s : MinimalSimpleCSet C, componentIncl s (componentProj s (a + b)) = a + b
      have hFun : (fun s : MinimalSimpleCSet C =>
          componentIncl s (componentProj s (a + b))) =
          fun s => componentIncl s (componentProj s a) + componentIncl s (componentProj s b) :=
        funext fun s => by rw [map_add, map_add]
      rw [hFun, Finset.sum_add_distrib]
      exact congrArg₂ HAdd.hAdd ha hb
    | h_neg a ha =>
      change ∑ s : MinimalSimpleCSet C, componentIncl s (componentProj s (-a)) = -a
      have hFun : (fun s : MinimalSimpleCSet C => componentIncl s (componentProj s (-a))) =
          fun s => -componentIncl s (componentProj s a) :=
        funext fun s => by rw [map_neg, map_neg]
      rw [hFun, Finset.sum_neg_distrib]
      exact congrArg Neg.neg ha
    | h_simple T =>
      change ∑ s : MinimalSimpleCSet C,
          componentIncl s (componentProj s (SimpleBurnsideRing.of T)) =
        SimpleBurnsideRing.of T
      obtain ⟨s₀, ⟨η₀⟩, _⟩ := (existsUnique_hom_to_minimalSimple T).1
      have hSub₀ : csetSupport T ⊆ csetSupport s₀.1.toCSet :=
        ((existsUnique_hom_to_minimalSimple T).2 s₀ η₀).1
      have hTerm : ∀ s ∈ (Finset.univ : Finset (MinimalSimpleCSet C)), s ≠ s₀ →
          componentIncl s (componentProj s (SimpleBurnsideRing.of T)) = 0 := by
        intro s _ hsNe
        have hDisj : Disjoint (csetSupport T) (csetSupport s.1.toCSet) :=
          Disjoint.mono_left hSub₀ (disjoint_csetSupport_minimalSimple hsNe.symm)
        have hEmpty : (resCSet s).obj T ≅ emptyCSet (ComponentSubcat C s) :=
          { hom :=
              { app := fun y =>
                  FintypeCat.homMk fun b =>
                    have hyMem : y.1 ∈ csetSupport s.1.toCSet := y.2
                    False.elim (Set.disjoint_left.mp hDisj ⟨b⟩ hyMem)
                naturality := @fun y _ _ => by
                  ext b
                  have hyMem : y.1 ∈ csetSupport s.1.toCSet := y.2
                  exact False.elim (Set.disjoint_left.mp hDisj ⟨b⟩ hyMem) }
            inv := emptyCSet.from _
            hom_inv_id := by
              ext y b
              have hyMem : y.1 ∈ csetSupport s.1.toCSet := y.2
              exact False.elim (Set.disjoint_left.mp hDisj ⟨b⟩ hyMem)
            inv_hom_id := emptyCSet.hom_ext _ _ }
        have hProj0 : componentProj s (SimpleBurnsideRing.of T) = 0 := by
          rw [componentProj_of]
          exact (SimpleBurnsideRing.of_congr hEmpty).trans SimpleBurnsideRing.of_emptyCSet
        rw [hProj0, map_zero]
      rw [Finset.sum_eq_single s₀ hTerm (fun hNot => False.elim (hNot (Finset.mem_univ s₀)))]
      have := isSimpleCSet_resCSet_of_subset s₀ T hSub₀
      rw [componentProj_of, componentIncl_of]
      exact SimpleBurnsideRing.of_congr (extResIsoOfSubset s₀ T hSub₀)
  right_inv y := by
    ext t
    change componentProj t (∑ s : MinimalSimpleCSet C, componentIncl s (y s)) = y t
    rw [map_sum]
    have hTerm : ∀ s ∈ (Finset.univ : Finset (MinimalSimpleCSet C)), s ≠ t →
        componentProj t (componentIncl s (y s)) = 0 :=
      fun _ _ hsNe => componentProj_componentIncl_of_ne hsNe.symm _
    rw [Finset.sum_eq_single t hTerm (fun hNot => False.elim (hNot (Finset.mem_univ t)))]
    exact componentProj_componentIncl_self t (y t)
  map_mul' x y := by ext s; exact map_mul (componentProj s) x y
  map_add' x y := by ext s; exact map_add (componentProj s) x y

section Idempotents

variable {C : Type u} [SmallCategory C] [FinCategory C]

/-- The idempotent element `[s] : SimpleBurnsideRing C` associated with a minimal simple
`C`-set `s`. -/
noncomputable def minimalSimpleIdempotent (s : MinimalSimpleCSet C) :
    SimpleBurnsideRing C :=
  @SimpleBurnsideRing.of C _ _ s.1.toCSet (@IsSimpleCSet.to_isSemisimpleCSet C _ s.1.toCSet s.2)

@[simp] theorem componentProj_minimalSimpleIdempotent_self (s : MinimalSimpleCSet C) :
    componentProj s (minimalSimpleIdempotent s) = 1 := by
  have := s.2
  rw [minimalSimpleIdempotent, componentProj_of]
  have hIso :
      (resCSet s).obj s.1.toCSet ≅ SimpleBurnsideRing.unitSocleCSet (ComponentSubcat C s) := by
    have hResUnit : (resCSet s).obj s.1.toCSet ≅ unitCSet (ComponentSubcat C s) :=
      { hom := { app := fun _ => FintypeCat.homMk fun _ => PUnit.unit }
        inv :=
          { app := fun x =>
              FintypeCat.homMk fun _ =>
                have hxMem : x.1 ∈ csetSupport s.1.toCSet := x.2
                ⟨PUnit.unit, (mem_csetSupport_minimalSimple_iff s).mp hxMem⟩
            naturality := @fun _ _ _ => by ext; rfl } }
    have hUnitSimp : IsSimpleCSet (unitCSet (ComponentSubcat C s)) := by
      obtain ⟨x₀⟩ := IsStronglyConnectedCategory.nonempty (D := ComponentSubcat C s)
      refine ⟨⟨x₀, ⟨PUnit.unit⟩⟩, fun U => ?_⟩
      by_cases hNon : ∃ y, PUnit.unit ∈ U.obj y
      · right
        refine Subfunctor.ext ?_
        funext y
        change U.obj y = Set.univ
        rw [Set.eq_univ_iff_forall]
        rintro ⟨⟩
        rcases hNon with ⟨y₀, hy₀⟩
        obtain ⟨α⟩ := IsStronglyConnectedCategory.hom_nonempty y₀ y
        exact U.map α hy₀
      · left
        refine Subfunctor.ext ?_
        funext y
        change U.obj y = ∅
        rw [Set.eq_empty_iff_forall_notMem]
        rintro ⟨⟩ h
        exact hNon ⟨y, h⟩
    have hSocUnit : (csetSocle (unitCSet (ComponentSubcat C s))).toCSet ≅
        unitCSet (ComponentSubcat C s) :=
      (eqToIso (congrArg SubCSet.toCSet
        (csetSocle_eq_top (unitCSet (ComponentSubcat C s))))).trans
        (SubCSet.topIso (unitCSet (ComponentSubcat C s)))
    exact hResUnit.trans hSocUnit.symm
  exact SimpleBurnsideRing.of_congr hIso

@[simp] theorem componentProj_minimalSimpleIdempotent_of_ne {s t : MinimalSimpleCSet C}
    (hst : t ≠ s) :
    componentProj t (minimalSimpleIdempotent s) = 0 := by
  have := s.2
  rw [minimalSimpleIdempotent, componentProj_of]
  have hDisj := disjoint_csetSupport_minimalSimple hst
  have hEmpty : (resCSet t).obj s.1.toCSet ≅ emptyCSet (ComponentSubcat C t) :=
    { hom :=
        { app := fun x =>
            FintypeCat.homMk fun a =>
              have hxT : x.1 ∈ csetSupport t.1.toCSet := x.2
              False.elim (Set.disjoint_left.mp hDisj hxT ⟨a⟩)
          naturality := @fun x _ _ => by
            ext a
            have hxT : x.1 ∈ csetSupport t.1.toCSet := x.2
            exact False.elim (Set.disjoint_left.mp hDisj hxT ⟨a⟩) }
      inv := emptyCSet.from _
      hom_inv_id := by
        ext x a
        have hxT : x.1 ∈ csetSupport t.1.toCSet := x.2
        exact False.elim (Set.disjoint_left.mp hDisj hxT ⟨a⟩)
      inv_hom_id := emptyCSet.hom_ext _ _ }
  exact (SimpleBurnsideRing.of_congr hEmpty).trans SimpleBurnsideRing.of_emptyCSet

/-- Each `minimalSimpleIdempotent s` is idempotent in `SimpleBurnsideRing C`. -/
@[simp] theorem minimalSimpleIdempotent_mul_self (s : MinimalSimpleCSet C) :
    minimalSimpleIdempotent s * minimalSimpleIdempotent s = minimalSimpleIdempotent s := by
  apply (simpleBurnsideDecompositionEquiv C).injective
  rw [map_mul]
  ext t
  rw [Pi.mul_apply]
  change componentProj t (minimalSimpleIdempotent s) *
      componentProj t (minimalSimpleIdempotent s) =
    componentProj t (minimalSimpleIdempotent s)
  by_cases hst : t = s
  · subst hst
    rw [componentProj_minimalSimpleIdempotent_self, mul_one]
  · rw [componentProj_minimalSimpleIdempotent_of_ne hst, zero_mul]

/-- Distinct minimal simple idempotents are orthogonal in `SimpleBurnsideRing C`. -/
theorem minimalSimpleIdempotent_mul_of_ne {s t : MinimalSimpleCSet C} (hst : s ≠ t) :
    minimalSimpleIdempotent s * minimalSimpleIdempotent t = 0 := by
  apply (simpleBurnsideDecompositionEquiv C).injective
  rw [map_mul, map_zero]
  ext r
  rw [Pi.mul_apply, Pi.zero_apply]
  change componentProj r (minimalSimpleIdempotent s) *
      componentProj r (minimalSimpleIdempotent t) = 0
  by_cases hrs : r = s
  · subst hrs
    rw [componentProj_minimalSimpleIdempotent_of_ne hst, mul_zero]
  · rw [componentProj_minimalSimpleIdempotent_of_ne hrs, zero_mul]

/-- The sum of all minimal simple idempotents equals `1 : SimpleBurnsideRing C`. -/
@[simp] theorem sum_minimalSimpleIdempotent :
    ∑ s : MinimalSimpleCSet C, minimalSimpleIdempotent s = 1 := by
  apply (simpleBurnsideDecompositionEquiv C).injective
  rw [map_sum, map_one]
  ext t
  rw [Finset.sum_apply, Pi.one_apply]
  change ∑ s : MinimalSimpleCSet C, componentProj t (minimalSimpleIdempotent s) = 1
  rw [Finset.sum_eq_single t
    (fun _ _ hNe => componentProj_minimalSimpleIdempotent_of_ne hNe.symm)
    (fun hNot => False.elim (hNot (Finset.mem_univ t)))]
  exact componentProj_minimalSimpleIdempotent_self t

end Idempotents

section StronglyConnected

variable {C : Type u} [SmallCategory C] [FinCategory C]

/-- A finite category `C` is strongly connected if and only if its terminal `C`-set `unitCSet C`
is simple. -/
theorem isStronglyConnectedCategory_iff_isSimpleCSet_unitCSet :
    IsStronglyConnectedCategory C ↔ IsSimpleCSet (unitCSet C) := by
  refine ⟨?_, ?_⟩
  · intro hStrong
    have := hStrong
    obtain ⟨x₀⟩ := IsStronglyConnectedCategory.nonempty (D := C)
    refine ⟨⟨x₀, ⟨PUnit.unit⟩⟩, fun U => ?_⟩
    by_cases hNon : ∃ y : C, PUnit.unit ∈ U.obj y
    · right
      refine Subfunctor.ext ?_
      funext y
      change U.obj y = Set.univ
      rw [Set.eq_univ_iff_forall]
      rintro ⟨⟩
      rcases hNon with ⟨y₀, hy₀⟩
      obtain ⟨α⟩ := IsStronglyConnectedCategory.hom_nonempty y₀ y
      exact U.map α hy₀
    · left
      refine Subfunctor.ext ?_
      funext y
      change U.obj y = ∅
      rw [Set.eq_empty_iff_forall_notMem]
      rintro ⟨⟩ h
      exact hNon ⟨y, h⟩
  · intro hSimple
    have := hSimple
    obtain ⟨x₀, _⟩ := IsSimpleCSet.nonempty (Ω := unitCSet C)
    refine ⟨⟨x₀⟩, fun x y => ?_⟩
    let ux : (unitCSet C).obj x := PUnit.unit
    let uy : (unitCSet C).obj y := PUnit.unit
    have hMemY : uy ∈ (generatedSubCSet (unitCSet C) x ux).obj y := by
      rw [generatedSubCSet_eq_top x ux]
      trivial
    rcases hMemY with ⟨β, _⟩
    exact ⟨β⟩

omit [FinCategory C] in
/-- Over a strongly connected finite category `C`, every simple `C`-set `S` has full support
`supp(S) = Set.univ`. -/
theorem csetSupport_eq_univ_of_isStronglyConnectedCategory [IsStronglyConnectedCategory C]
    (S : CSet C) [IsSimpleCSet S] :
    csetSupport S = Set.univ := by
  ext y
  simp only [Set.mem_univ, iff_true]
  obtain ⟨x, ⟨a⟩⟩ := IsSimpleCSet.nonempty (Ω := S)
  obtain ⟨α⟩ := IsStronglyConnectedCategory.hom_nonempty x y
  exact ⟨S.map α a⟩

/-- Existence, uniqueness up to isomorphism, and universal morphism property of the maximal
simple `C`-set over a strongly connected finite category `C`. -/
theorem exists_maximalSimpleCSet_of_isStronglyConnectedCategory
    [IsStronglyConnectedCategory C] :
    ∃ (M : CSet C) (_ : IsSimpleCSet M),
      (∀ (T : CSet C) [IsSimpleCSet T],
        csetOrder T ≤ csetOrder M ∧
          _root_.Nonempty (M ⟶ T) ∧
          ∀ η : M ⟶ T, ∀ x : C, Function.Surjective (η.app x)) ∧
      (∀ (M' : CSet C) [IsSimpleCSet M'],
        (∀ (T : CSet C) [IsSimpleCSet T], csetOrder T ≤ csetOrder M') →
        _root_.Nonempty (M ≅ M')) := by
  classical
  let hFinCode : Fintype (SimpleCSetCode C) := Fintype.ofFinite (SimpleCSetCode C)
  let rep : SimpleCSetCode C → CSet C := fun c => Classical.choose (simpleCode_surjective c)
  have hrep : ∀ c : SimpleCSetCode C, IsSimpleCSet (rep c) :=
    fun c => (Classical.choose_spec (simpleCode_surjective c)).1
  have hrep_eq : ∀ c : SimpleCSetCode C, @simpleCode C _ _ (rep c) (hrep c) = c :=
    fun c => (Classical.choose_spec (simpleCode_surjective c)).2
  have hUnitSimple : IsSimpleCSet (unitCSet C) :=
    isStronglyConnectedCategory_iff_isSimpleCSet_unitCSet.mp inferInstance
  have hNonempty : (Finset.univ : Finset (SimpleCSetCode C)).Nonempty :=
    ⟨simpleCode (unitCSet C), Finset.mem_univ _⟩
  obtain ⟨c₀, _, hc₀Max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (SimpleCSetCode C))
      (fun c => csetOrder (rep c)) hNonempty
  let M : CSet C := rep c₀
  have hM : IsSimpleCSet M := hrep c₀
  have hM_max : ∀ (T : CSet C) [IsSimpleCSet T], csetOrder T ≤ csetOrder M := by
    intro T hT
    let c := simpleCode T
    obtain ⟨eT⟩ : _root_.Nonempty (T ≅ rep c) :=
      (@simpleCode_eq_iff C _ _ T (rep c) hT (hrep c)).mp (hrep_eq c).symm
    calc
      csetOrder T = csetOrder (rep c) := csetOrder_congr eT
      _ ≤ csetOrder M := hc₀Max c (Finset.mem_univ c)
  have hProps : ∀ (T : CSet C) [IsSimpleCSet T],
      csetOrder T ≤ csetOrder M ∧
        _root_.Nonempty (M ⟶ T) ∧
        ∀ η : M ⟶ T, ∀ x : C, Function.Surjective (η.app x) := by
    intro T hT
    refine ⟨hM_max T, ?_, fun η x => app_surjective_of_isSimpleCSet η IsSimpleCSet.nonempty x⟩
    obtain ⟨x⟩ := IsStronglyConnectedCategory.nonempty (D := C)
    have hxM : x ∈ csetSupport M := by
      rw [csetSupport_eq_univ_of_isStronglyConnectedCategory M]
      trivial
    have hxT : x ∈ csetSupport T := by
      rw [csetSupport_eq_univ_of_isStronglyConnectedCategory T]
      trivial
    rcases hxM with ⟨a⟩
    rcases hxT with ⟨b⟩
    have hProdNon : (prodCSet M T).Nonempty := ⟨x, ⟨(a, b)⟩⟩
    obtain ⟨U, hU⟩ := exists_simple_subCSet_of_nonempty (prodCSet M T) hProdNon
    have : IsSimpleCSet U.toCSet := hU
    let p₁ : U.toCSet ⟶ M := U.incl ≫ prodCSet.fst M T
    let p₂ : U.toCSet ⟶ T := U.incl ≫ prodCSet.snd M T
    have hLe : csetOrder M ≤ csetOrder U.toCSet :=
      csetOrder_le_of_hom_of_isSimpleCSet p₁ IsSimpleCSet.nonempty
    have hGe : csetOrder U.toCSet ≤ csetOrder M := hM_max U.toCSet
    have := isIso_of_hom_of_csetOrder_eq (le_antisymm hGe hLe) p₁
    exact ⟨inv p₁ ≫ p₂⟩
  refine ⟨M, hM, hProps, ?_⟩
  intro M' hM' hM'_max
  obtain ⟨_, ⟨η⟩, _⟩ := hProps M'
  have hEqOrder : csetOrder M = csetOrder M' := le_antisymm (hM'_max M) (hM_max M')
  have := isIso_of_hom_of_csetOrder_eq hEqOrder η
  exact ⟨asIso η⟩

/-- For any object `x : C` in a strongly connected finite category `C` with maximal simple
`C`-set `M`, `soc(Hom_C(x, -))` is a nonempty disjoint union of copies of `M`. -/
theorem socle_homCSet_iso_sigma_maximal [IsStronglyConnectedCategory C]
    (M : CSet C) [IsSimpleCSet M]
    (hMax : ∀ (T : CSet C) [IsSimpleCSet T], csetOrder T ≤ csetOrder M) (x : C) :
    ∃ n : ℕ, 0 < n ∧
      _root_.Nonempty ((csetSocle (homCSet x)).toCSet ≅
        sigmaCSet (fun _ : ULift.{u} (Fin n) => M)) := by
  classical
  have hxM : x ∈ csetSupport M := by
    rw [csetSupport_eq_univ_of_isStronglyConnectedCategory M]
    trivial
  rcases hxM with ⟨a⟩
  let θ : homCSet x ⟶ M :=
    { app := fun _ => FintypeCat.homMk fun α => M.map α a
      naturality := @fun y z β => by
        ext α
        change M.map (α ≫ β) a = M.map β (M.map α a)
        exact ConcreteCategory.congr_hom (M.map_comp α β) a }
  obtain ⟨n, F, hF, ⟨e⟩⟩ :=
    (isSemisimpleCSet_iff_exists_sigma_simple (csetSocle (homCSet x)).toCSet).mp inferInstance
  have hEachIso : ∀ i : Fin n, _root_.Nonempty (F i ≅ M) := by
    intro i
    let η : F i ⟶ M :=
      sigmaCSet.iota (fun k : ULift.{u} (Fin n) => F k.down) ⟨i⟩ ≫
        e.inv ≫ (csetSocle (homCSet x)).incl ≫ θ
    have hLe : csetOrder M ≤ csetOrder (F i) :=
      csetOrder_le_of_hom_of_isSimpleCSet η IsSimpleCSet.nonempty
    have hGe : csetOrder (F i) ≤ csetOrder M := hMax (F i)
    have := isIso_of_hom_of_csetOrder_eq (le_antisymm hGe hLe) η
    exact ⟨asIso η⟩
  let isoChoice : ∀ i : Fin n, F i ≅ M := fun i => Classical.choice (hEachIso i)
  let eSum : sigmaCSet (fun i : ULift.{u} (Fin n) => F i.down) ≅
      sigmaCSet (fun _ : ULift.{u} (Fin n) => M) :=
    { hom := sigmaCSet.desc fun ⟨i⟩ => (isoChoice i).hom ≫
        sigmaCSet.iota (fun _ : ULift.{u} (Fin n) => M) ⟨i⟩
      inv := sigmaCSet.desc fun ⟨i⟩ => (isoChoice i).inv ≫
        sigmaCSet.iota (fun k : ULift.{u} (Fin n) => F k.down) ⟨i⟩
      hom_inv_id := sigmaCSet.hom_ext fun ⟨i⟩ => by
        ext b
        simp
      inv_hom_id := sigmaCSet.hom_ext fun ⟨i⟩ => by
        ext b
        simp }
  have hPos : 0 < n := by
    by_contra hZero
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos hZero
    subst hn0
    obtain ⟨U, hU⟩ := exists_simple_subCSet_of_nonempty (homCSet x) ⟨x, ⟨𝟙 x⟩⟩
    have : IsSimpleCSet U.toCSet := hU
    obtain ⟨y, ⟨⟨f, hf⟩⟩⟩ := IsSimpleCSet.nonempty (Ω := U.toCSet)
    rcases ((e.hom.app y) ⟨f, ⟨⟨U, hU⟩, hf⟩⟩).1 with ⟨k⟩
    exact Fin.elim0 k
  exact ⟨n, hPos, ⟨e.trans eSum⟩⟩

end StronglyConnected

section Counterexample

/-- Three-element left-zero monoid `{e, α, β}` witnessing non-semisimple products of simple
`C`-sets over non-groupoid finite categories. -/
inductive LeftZeroThree : Type
  | e | α | β
  deriving DecidableEq

/-- Multiplication on the three-element left-zero monoid `{e, α, β}`. -/
@[reducible] def leftZeroThreeMul : LeftZeroThree → LeftZeroThree → LeftZeroThree
  | .e, y => y
  | .α, _ => .α
  | .β, _ => .β

instance instMonoidLeftZeroThree : Monoid LeftZeroThree where
  mul := leftZeroThreeMul
  one := LeftZeroThree.e
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl

/-- Action of `LeftZeroThree` on `Bool` sending `e` to `id`, `α` to `const true`, and `β` to
`const false`. -/
@[reducible] def leftZeroAction : LeftZeroThree → Bool → Bool
  | .e, b => b
  | .α, _ => true
  | .β, _ => false

private lemma leftZeroAction_comp (f g : LeftZeroThree) (b : Bool) :
    leftZeroAction (f * g) b = leftZeroAction f (leftZeroAction g b) := by
  cases f <;> cases g <;> cases b <;> rfl

/-- The two-point simple functor over the one-object category of `LeftZeroThree`. -/
def twoPointLeftZeroCSet : CSet (SingleObj LeftZeroThree) where
  obj _ := FintypeCat.of Bool
  map f := FintypeCat.homMk (leftZeroAction f)
  map_id _ := by ext (_ | _) <;> rfl
  map_comp f g := by
    ext (_ | _)
    · exact leftZeroAction_comp g f false
    · exact leftZeroAction_comp g f true

instance isSimpleCSet_twoPointLeftZeroCSet :
    IsSimpleCSet twoPointLeftZeroCSet where
  nonempty := ⟨SingleObj.star LeftZeroThree, ⟨true⟩⟩
  eq_bot_or_eq_top U := by
    let x₀ : SingleObj LeftZeroThree := SingleObj.star LeftZeroThree
    by_cases ht : true ∈ U.obj x₀
    · right
      ext x b
      cases x
      cases b
      · exact iff_true_intro (@U.map x₀ x₀ LeftZeroThree.β true ht)
      · exact iff_true_intro ht
    · by_cases hf : false ∈ U.obj x₀
      · exact False.elim (ht (@U.map x₀ x₀ LeftZeroThree.α false hf))
      · left
        ext x b
        cases x
        cases b
        · exact iff_false_intro hf
        · exact iff_false_intro ht

/-- Counterexample demonstrating that the Cartesian product of two simple `C`-sets need not be
semisimple for general finite categories: over the delooping of the three-element left-zero
monoid `{e, α, β}`, the two-point functor `twoPointLeftZeroCSet` is simple while its self-product
fails to be semisimple. -/
theorem prod_twoPointLeftZeroCSet_not_semisimple :
    ¬ IsSemisimpleCSet (prodCSet twoPointLeftZeroCSet twoPointLeftZeroCSet) := by
  intro hss
  let x₀ : SingleObj LeftZeroThree := SingleObj.star LeftZeroThree
  have hTop : ((true, false) : Bool × Bool) ∈
      (csetSocle (prodCSet twoPointLeftZeroCSet twoPointLeftZeroCSet)).obj x₀ := by
    rw [csetSocle_eq_top]
    trivial
  rcases hTop with ⟨⟨S, hS⟩, htf⟩
  have ha : ((true, true) : Bool × Bool) ∈ S.obj x₀ :=
    @S.map x₀ x₀ LeftZeroThree.α (true, false) htf
  let a : S.toCSet.obj x₀ := ⟨(true, true), ha⟩
  let b : S.toCSet.obj x₀ := ⟨(true, false), htf⟩
  have hb : b ∈ (generatedSubCSet S.toCSet x₀ a).obj x₀ := by
    rw [generatedSubCSet_eq_top x₀ a]
    trivial
  rcases hb with ⟨m, hm⟩
  have hm' : ((prodCSet twoPointLeftZeroCSet twoPointLeftZeroCSet).map m) (true, true) =
      (true, false) := congrArg Subtype.val hm
  cases m <;> cases hm'

end Counterexample

end PaperLib.CategoryTheory
