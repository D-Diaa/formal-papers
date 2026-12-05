/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Pointed.Suspension
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence

/-!
# Sequential Prespectra, Free Prespectra, and Sequential Stabilization

For an arbitrary pointed simplicial set `K : PointedSSet.{u}`, a *sequential `K`-prespectrum*
(`TauCeti.SequentialPrespectrum K`) consists of a sequence of pointed simplicial sets
`level (n : ℕ)` together with based structure morphisms
`structureMap n : K ⊗ level n ⟶ level (n + 1)`. Morphisms commute with the structure morphisms
in every degree. Specializing to the pointed simplicial circle `K = PointedSSet.circle` in
universe `0` yields the category `TauCeti.SequentialSpectrum` of Bousfield–Friedlander sequential
spectra.

We construct the degreewise recursive free `K`-prespectrum functor
`SequentialPrespectrum.free K m : PointedSSet.{u} ⥤ SequentialPrespectrum K` left adjoint to
level-`m` evaluation (`SequentialPrespectrum.freeEvaluationAdjunction`), its sequential
stabilization natural transformation `SequentialPrespectrum.freeStabilization`, and the strict
stabilization recognition criterion (`SequentialPrespectrum.isIso_adjointStructureMap_iff`),
together with basic weak homotopy equivalence and `π₀` helper lemmas in `SSet`.

## Main declarations

* `SSet.isWeakHomotopyEquivalence_iff_of_comm`, `SSet.π₀EquivOfIso`: two-out-of-three transfer
  across commuting squares and `π₀` equivalence induced by an isomorphism of simplicial sets.
* `TauCeti.SequentialPrespectrum`, `TauCeti.SequentialPrespectrum.Hom`,
  `TauCeti.SequentialPrespectrum.evaluation`, `TauCeti.SequentialPrespectrum.adjointStructureMap`,
  `TauCeti.SequentialPrespectrum.point`, `TauCeti.SequentialPrespectrum.isZero_point`,
  `TauCeti.SequentialSpectrum`: sequential `K`-prespectra, adjoint structure maps, zero object,
  and Bousfield–Friedlander sequential spectra.
* `TauCeti.SequentialPrespectrum.freeLevel`, `TauCeti.SequentialPrespectrum.freeObj`,
  `TauCeti.SequentialPrespectrum.free`, `TauCeti.SequentialPrespectrum.freeEvaluationAdjunction`,
  `TauCeti.SequentialPrespectrum.freeStabilization`,
  `TauCeti.SequentialPrespectrum.isIso_adjointStructureMap_iff`: free sequential `K`-prespectra,
  free–evaluation adjunction, sequential stabilization, and strict stabilization recognition.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Limits Simplicial

namespace SSet

/-- Two-out-of-three transfer of weak homotopy equivalences across a commuting square whose
vertical morphisms are weak homotopy equivalences. -/
lemma isWeakHomotopyEquivalence_iff_of_comm {X₁ Y₁ X₂ Y₂ : SSet.{u}}
    {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂} {u : X₁ ⟶ X₂} {v : Y₁ ⟶ Y₂}
    [SSet.IsWeakHomotopyEquivalence u] [SSet.IsWeakHomotopyEquivalence v]
    (h : f ≫ v = u ≫ g) :
    SSet.IsWeakHomotopyEquivalence f ↔ SSet.IsWeakHomotopyEquivalence g := by
  constructor <;> intro _
  · have : SSet.IsWeakHomotopyEquivalence (u ≫ g) := h ▸ inferInstance
    exact SSet.IsWeakHomotopyEquivalence.of_precomp u g
  · have : SSet.IsWeakHomotopyEquivalence (f ≫ v) := h.symm ▸ inferInstance
    exact SSet.IsWeakHomotopyEquivalence.of_postcomp f v

/-- An isomorphism of simplicial sets induces an equivalence on connected components `π₀`. -/
def π₀EquivOfIso {X Y : SSet.{u}} (e : X ≅ Y) : X.π₀ ≃ Y.π₀ where
  toFun := mapπ₀ e.hom
  invFun := mapπ₀ e.inv
  left_inv c := by rw [← mapπ₀_comp_apply, e.hom_inv_id, mapπ₀_id_apply]
  right_inv c := by rw [← mapπ₀_comp_apply, e.inv_hom_id, mapπ₀_id_apply]

/-- Forward map formula for `π₀EquivOfIso e`. -/
@[simp]
lemma π₀EquivOfIso_apply {X Y : SSet.{u}} (e : X ≅ Y) (c : X.π₀) :
    π₀EquivOfIso e c = mapπ₀ e.hom c := rfl

/-- Inverse map formula for `π₀EquivOfIso e`. -/
@[simp]
lemma π₀EquivOfIso_symm_apply {X Y : SSet.{u}} (e : X ≅ Y) (c : Y.π₀) :
    (π₀EquivOfIso e).symm c = mapπ₀ e.inv c := rfl

end SSet

namespace TauCeti

/-! ### Sequential `K`-prespectra, adjoint structure maps, and zero object -/

/-- A sequential `K`-prespectrum over a pointed simplicial set `K : PointedSSet.{u}` consists of
pointed simplicial sets `level n` (`n : ℕ`) and based structure morphisms
`structureMap n : K ⊗ level n ⟶ level (n + 1)`. -/
structure SequentialPrespectrum (K : PointedSSet.{u}) where
  /-- The `n`-th level pointed simplicial set `X_n`. -/
  level (n : ℕ) : PointedSSet.{u}
  /-- The `n`-th structure morphism `σ_n : K ∧ X_n ⟶ X_{n+1}`. -/
  structureMap (n : ℕ) : K ⊗ level n ⟶ level (n + 1)

namespace SequentialPrespectrum

section Basic

variable {K : PointedSSet.{u}}

/-- A morphism `X ⟶ Y` of sequential `K`-prespectra is a degreewise family of based maps
intertwining the structure morphisms in every degree. -/
@[ext]
structure Hom (X Y : SequentialPrespectrum K) where
  /-- The based map `f_n : X_n ⟶ Y_n` in degree `n`. -/
  app (n : ℕ) : X.level n ⟶ Y.level n
  /-- Compatibility `f_{n+1} ∘ σ_n^X = σ_n^Y ∘ (id_K ∧ f_n)` in degree `n`. -/
  comm (n : ℕ) : X.structureMap n ≫ app (n + 1) = K ◁ app n ≫ Y.structureMap n := by cat_disch

attribute [reassoc (attr := simp, grind =)] Hom.comm

/-- Sequential `K`-prespectra form a category under degreewise identities and composition. -/
instance category : Category (SequentialPrespectrum K) where
  Hom := Hom
  id X := { app n := 𝟙 (X.level n) }
  comp f g :=
    { app n := f.app n ≫ g.app n
      comm n := by rw [← Category.assoc, f.comm, Category.assoc, g.comm, whiskerLeft_comp_assoc] }

/-- Level-`n` component of the identity morphism on a sequential `K`-prespectrum. -/
@[simp, grind =] lemma id_app (X : SequentialPrespectrum K) (n : ℕ) :
    Hom.app (𝟙 X) n = 𝟙 (X.level n) := rfl

/-- Level-`n` component of a composite morphism of sequential `K`-prespectra. -/
@[simp, grind =] lemma comp_app {X Y Z : SequentialPrespectrum K} (f : X ⟶ Y) (g : Y ⟶ Z)
    (n : ℕ) : (f ≫ g).app n = f.app n ≫ g.app n := rfl

/-- Two morphisms of sequential `K`-prespectra are equal when their degreewise components agree. -/
@[ext] lemma hom_ext {X Y : SequentialPrespectrum K} {f g : X ⟶ Y} (h : ∀ n, f.app n = g.app n) :
    f = g := Hom.ext (funext h)

/-- Construct an isomorphism of sequential `K`-prespectra from degreewise isomorphisms commuting
with the structure morphisms. -/
@[simps] def isoMk {X Y : SequentialPrespectrum K} (app : ∀ n, X.level n ≅ Y.level n)
    (comm : ∀ n, X.structureMap n ≫ (app (n + 1)).hom = K ◁ (app n).hom ≫ Y.structureMap n := by
      cat_disch) : X ≅ Y where
  hom := { app := fun n ↦ (app n).hom, comm := comm }
  inv :=
    { app := fun n ↦ (app n).inv
      comm := fun n ↦ by
        rw [← cancel_mono (app (n + 1)).hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
          Category.comp_id, comm n, ← Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id,
          whiskerLeft_id, Category.id_comp] }

/-- A morphism of sequential `K`-prespectra whose degreewise components are isomorphisms is an
isomorphism. -/
lemma isIso_of_isIso_app {X Y : SequentialPrespectrum K} (f : X ⟶ Y) [∀ n, IsIso (f.app n)] :
    IsIso f :=
  ⟨(isoMk (fun n ↦ asIso (f.app n)) f.comm).inv,
    hom_ext fun n ↦ IsIso.hom_inv_id (f.app n),
    hom_ext fun n ↦ IsIso.inv_hom_id (f.app n)⟩

/-- A morphism of sequential `K`-prespectra is an isomorphism if and only if every degreewise
component is an isomorphism. -/
theorem isIso_iff_isIso_app {X Y : SequentialPrespectrum K} (f : X ⟶ Y) :
    IsIso f ↔ ∀ n, IsIso (f.app n) :=
  ⟨fun h n ↦ ⟨(@inv _ _ _ _ f h).app n, by have := h; simp [← comp_app],
    by have := h; simp [← comp_app]⟩, fun h ↦ @isIso_of_isIso_app _ _ _ f h⟩

variable (K) in
/-- Evaluation of a sequential `K`-prespectrum at level `n : ℕ`. -/
abbrev evaluation (n : ℕ) : SequentialPrespectrum K ⥤ PointedSSet.{u} where
  obj X := X.level n
  map f := f.app n

/-- Object-level formula for `evaluation K n`. -/
lemma evaluation_obj (n : ℕ) (X : SequentialPrespectrum K) :
    (evaluation K n).obj X = X.level n := rfl

/-- Morphism-level formula for `evaluation K n`. -/
lemma evaluation_map {X Y : SequentialPrespectrum K} (n : ℕ) (f : X ⟶ Y) :
    (evaluation K n).map f = f.app n := rfl

/-- The adjoint structure morphism `X_n ⟶ Map_*(K, X_{n+1})` obtained by currying
`X.structureMap n : K ⊗ X_n ⟶ X_{n+1}`. -/
noncomputable def adjointStructureMap (X : SequentialPrespectrum K) (n : ℕ) :
    X.level n ⟶ (CategoryTheory.ihom K).obj (X.level (n + 1)) :=
  MonoidalClosed.curry (X.structureMap n)

/-- Definitional expansion of `X.adjointStructureMap n`. -/
lemma adjointStructureMap_def (X : SequentialPrespectrum K) (n : ℕ) :
    X.adjointStructureMap n = MonoidalClosed.curry (X.structureMap n) := rfl

/-- Uncurrying `X.adjointStructureMap n` recovers `X.structureMap n`. -/
@[simp, grind =] lemma uncurry_adjointStructureMap (X : SequentialPrespectrum K) (n : ℕ) :
    MonoidalClosed.uncurry (X.adjointStructureMap n) = X.structureMap n :=
  MonoidalClosed.uncurry_curry _

/-- Degreewise maps between sequential `K`-prespectra commute with the `n`-th structure morphism if
and only if they commute with the `n`-th adjoint structure morphism. -/
theorem structureMap_comm_iff_adjointStructureMap_comm {X Y : SequentialPrespectrum K}
    (f : ∀ n, X.level n ⟶ Y.level n) (n : ℕ) :
    X.structureMap n ≫ f (n + 1) = K ◁ f n ≫ Y.structureMap n ↔
      X.adjointStructureMap n ≫ (CategoryTheory.ihom K).map (f (n + 1)) =
        f n ≫ Y.adjointStructureMap n := by
  constructor <;> intro h
  · have hc := congrArg MonoidalClosed.curry h
    rwa [MonoidalClosed.curry_natural_right, MonoidalClosed.curry_natural_left,
      ← adjointStructureMap_def, ← adjointStructureMap_def] at hc
  · have hu := congrArg MonoidalClosed.uncurry h
    rwa [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_left,
      uncurry_adjointStructureMap, uncurry_adjointStructureMap] at hu

/-- Morphisms of sequential `K`-prespectra commute with the adjoint structure morphisms in every
degree. -/
@[reassoc (attr := simp, grind =)]
lemma adjointStructureMap_hom {X Y : SequentialPrespectrum K} (f : X ⟶ Y) (n : ℕ) :
    X.adjointStructureMap n ≫ (CategoryTheory.ihom K).map (f.app (n + 1)) =
      f.app n ≫ Y.adjointStructureMap n :=
  (structureMap_comm_iff_adjointStructureMap_comm f.app n).1 (f.comm n)

/-- The basepoint `(Δ[0], id)` is terminal in `PointedSSet`. -/
noncomputable def isTerminalBasepoint : IsTerminal (Under.mk (𝟙 (Δ[0] : SSet.{u}))) :=
  IsTerminal.ofUniqueHom
    (fun X ↦ Under.homMk (SSet.stdSimplex.isTerminalObj₀.from X.right)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
    (fun _ m ↦ Under.UnderMorphism.ext (SSet.stdSimplex.isTerminalObj₀.hom_ext m.right _))

/-- The basepoint `(Δ[0], id)` is a zero object in `PointedSSet`. -/
lemma isZero_basepoint : IsZero (Under.mk (𝟙 (Δ[0] : SSet.{u}))) where
  unique_to X := ⟨⟨Under.mkIdInitial.to X⟩, fun f ↦ Under.mkIdInitial.hom_ext f _⟩
  unique_from X := ⟨⟨isTerminalBasepoint.from X⟩, fun f ↦ isTerminalBasepoint.hom_ext f _⟩

/-- Every initial object of `PointedSSet` is a zero object. -/
lemma _root_.TauCeti.PointedSSet.isZero_of_isInitial {Z : PointedSSet.{u}} (hZ : IsInitial Z) :
    IsZero Z :=
  isZero_basepoint.of_iso (Under.mkIdInitial.uniqueUpToIso hZ).symm

variable (K) in
/-- The point `K`-prespectrum `*`, having level `(Δ[0], id)` in every degree and the unique based
map into `(Δ[0], id)` as each structure morphism. -/
noncomputable def point : SequentialPrespectrum K where
  level _ := Under.mk (𝟙 (Δ[0] : SSet.{u}))
  structureMap _ := isTerminalBasepoint.from (K ⊗ Under.mk (𝟙 (Δ[0] : SSet.{u})))

/-- Every level of the point `K`-prespectrum `point K` is the basepoint `(Δ[0], id)`. -/
@[simp, grind =] lemma point_level (n : ℕ) :
    (point K).level n = Under.mk (𝟙 (Δ[0] : SSet.{u})) := rfl

/-- There is a unique morphism from the point `K`-prespectrum to any `X`. -/
noncomputable instance uniqueFromPoint (X : SequentialPrespectrum K) : Unique (point K ⟶ X) where
  default :=
    { app n := Under.mkIdInitial.to (X.level n)
      comm n := (IsInitial.isInitialObj (tensorLeft K) _ Under.mkIdInitial).hom_ext
        ((point K).structureMap n ≫ Under.mkIdInitial.to (X.level (n + 1))) _ }
  uniq f := hom_ext fun n ↦ Under.mkIdInitial.hom_ext (f.app n) _

/-- There is a unique morphism from any `X` to the point `K`-prespectrum. -/
noncomputable instance uniqueToPoint (X : SequentialPrespectrum K) : Unique (X ⟶ point K) where
  default :=
    { app n := isTerminalBasepoint.from (X.level n)
      comm n := isTerminalBasepoint.hom_ext
        (X.structureMap n ≫ isTerminalBasepoint.from (X.level (n + 1))) _ }
  uniq f := hom_ext fun n ↦ isTerminalBasepoint.hom_ext (f.app n) _

variable (K) in
/-- The point `K`-prespectrum is a zero object in `SequentialPrespectrum K`. -/
theorem isZero_point : IsZero (point K) where
  unique_to X := ⟨uniqueFromPoint X⟩
  unique_from X := ⟨uniqueToPoint X⟩

/-- The category of sequential `K`-prespectra has a zero object. -/
instance hasZeroObject : HasZeroObject (SequentialPrespectrum K) :=
  ⟨⟨point K, isZero_point K⟩⟩

end Basic

/-! ### Free sequential `K`-prespectra, adjunction, and stabilization -/

section Free

variable (K : PointedSSet.{u}) (m : ℕ) (L : PointedSSet.{u})

/-- Recursive level carrier of `freeObj K m L`: `*` below `m`, `L` at `m`, and `K ⊗ freeLevel k`
at `k + 1` for `k ≥ m`. -/
noncomputable def freeLevel : ℕ → PointedSSet.{u}
  | 0 => if m = 0 then L else Under.mk (𝟙 (Δ[0] : SSet.{u}))
  | k + 1 => if k + 1 < m then Under.mk (𝟙 (Δ[0] : SSet.{u}))
      else if k + 1 = m then L else K ⊗ freeLevel k

/-- Below degree `m`, `freeLevel K m L n` is the basepoint `(Δ[0], id)`. -/
lemma freeLevel_of_lt {n : ℕ} (h : n < m) :
    freeLevel K m L n = Under.mk (𝟙 (Δ[0] : SSet.{u})) := by
  cases n <;> simp [freeLevel, h, Nat.ne_of_gt h]

/-- At degree `m`, `freeLevel K m L m` equals `L`. -/
lemma freeLevel_self : freeLevel K m L m = L := by cases m <;> simp [freeLevel]

/-- Above degree `m`, `freeLevel K m L (k + 1)` equals `K ⊗ freeLevel K m L k`. -/
lemma freeLevel_succ_of_ge {k : ℕ} (h : m ≤ k) :
    freeLevel K m L (k + 1) = K ⊗ freeLevel K m L k := by
  simp [freeLevel, show ¬ k + 1 < m by omega, show ¬ k + 1 = m by omega]

/-- The free sequential `K`-prespectrum generated by `L` in degree `m`, defined explicitly by
degreewise recursion: `*` for `n < m`, `L` at `n = m`, and `K ⊗ level k` at `n = k + 1` with
`k ≥ m`. -/
noncomputable def freeObj : SequentialPrespectrum K where
  level := freeLevel K m L
  structureMap n :=
    if hn : n < m then
      (IsInitial.isInitialObj (tensorLeft K) _
        (IsInitial.ofIso Under.mkIdInitial (eqToIso (freeLevel_of_lt K m L hn).symm))).to
        (freeLevel K m L (n + 1))
    else
      eqToHom (freeLevel_succ_of_ge K m L (Nat.le_of_not_lt hn)).symm

/-- Below degree `m`, the free `K`-prespectrum `freeObj K m L` is the point `(Δ[0], id)`. -/
lemma freeObj_level_of_lt {n : ℕ} (h : n < m) :
    (freeObj K m L).level n = Under.mk (𝟙 (Δ[0] : SSet.{u})) :=
  freeLevel_of_lt K m L h

/-- Below degree `m`, level `n` of `freeObj K m L` is initial in `PointedSSet`. -/
noncomputable def isInitialFreeObjLevel {n : ℕ} (h : n < m) : IsInitial ((freeObj K m L).level n) :=
  IsInitial.ofIso Under.mkIdInitial (eqToIso (freeObj_level_of_lt K m L h).symm)

/-- Below degree `m`, level `n` of `freeObj K m L` is a zero object in `PointedSSet`. -/
lemma isZero_freeObj_level {n : ℕ} (h : n < m) : IsZero ((freeObj K m L).level n) :=
  isZero_basepoint.of_iso (eqToIso (freeObj_level_of_lt K m L h))

/-- At degree `m`, level `m` of `freeObj K m L` equals `L`. -/
lemma freeObj_level_self : (freeObj K m L).level m = L := freeLevel_self K m L

/-- For `n = m`, level `n` of `freeObj K m L` equals `L`. -/
lemma freeObj_level_of_eq {n : ℕ} (h : n = m) : (freeObj K m L).level n = L :=
  h ▸ freeObj_level_self K m L

/-- Above degree `m`, level `k + 1` of `freeObj K m L` equals `K ⊗ level k`. -/
lemma freeObj_level_succ_of_ge {k : ℕ} (h : m ≤ k) :
    (freeObj K m L).level (k + 1) = K ⊗ (freeObj K m L).level k :=
  freeLevel_succ_of_ge K m L h

/-- For `k ≥ m`, the structure map of `freeObj K m L` is the canonical equality isomorphism
`K ⊗ level k ⟶ level (k + 1)`. -/
lemma freeObj_structureMap_of_ge {k : ℕ} (h : m ≤ k) :
    (freeObj K m L).structureMap k = eqToHom (freeObj_level_succ_of_ge K m L h).symm := by
  simp [freeObj, Nat.not_lt.2 h]

/-- For `k ≥ m`, the `k`-th structure morphism of `freeObj K m L` is an isomorphism. -/
instance isIso_freeObj_structureMap {k : ℕ} [Fact (m ≤ k)] :
    IsIso ((freeObj K m L).structureMap k) := by
  rw [freeObj_structureMap_of_ge K m L Fact.out]; infer_instance

/-- The canonical isomorphism `(freeObj K m L).level (k + 1) ≅ K ⊗ (freeObj K m L).level k` for
`k ≥ m`. -/
noncomputable def freeObjLevelSuccIso {k : ℕ} (h : m ≤ k) :
    (freeObj K m L).level (k + 1) ≅ K ⊗ (freeObj K m L).level k :=
  let _ : Fact (m ≤ k) := ⟨h⟩
  (asIso ((freeObj K m L).structureMap k)).symm

/-- The canonical isomorphism identifying `L` with level `m` of `freeObj K m L`. -/
noncomputable def freeιIso : L ≅ (freeObj K m L).level m := eqToIso (freeObj_level_self K m L).symm

/-- The universal generator `L ⟶ (freeObj K m L).level m`. -/
noncomputable def freeι : L ⟶ (freeObj K m L).level m := (freeιIso K m L).hom

/-- Definitional expansion of `freeι K m L`. -/
lemma freeι_def : freeι K m L = (freeιIso K m L).hom := rfl

/-- The universal generator `freeι K m L` is an isomorphism. -/
instance isIso_freeι : IsIso (freeι K m L) := (freeιIso K m L).isIso_hom

variable {K m L}

/-- Recursive degreewise components of `freeDesc X g`. -/
noncomputable def freeDescApp (X : SequentialPrespectrum K) (g : L ⟶ X.level m) :
    ∀ n : ℕ, (freeObj K m L).level n ⟶ X.level n
  | 0 =>
      if h0 : m = 0 then
        eqToHom (freeObj_level_of_eq K m L h0.symm) ≫ g ≫ eqToHom (congrArg X.level h0)
      else
        (isInitialFreeObjLevel K m L (Nat.pos_of_ne_zero h0)).to (X.level 0)
  | k + 1 =>
      if hlt : k + 1 < m then
        (isInitialFreeObjLevel K m L hlt).to (X.level (k + 1))
      else if heq : k + 1 = m then
        eqToHom (freeObj_level_of_eq K m L heq) ≫ g ≫ eqToHom (congrArg X.level heq.symm)
      else
        eqToHom (freeObj_level_succ_of_ge K m L (by omega)) ≫
          K ◁ freeDescApp X g k ≫ X.structureMap k

private lemma freeDescApp_self (X : SequentialPrespectrum K) (g : L ⟶ X.level m) :
    freeDescApp X g m = (freeιIso K m L).inv ≫ g := by
  cases m <;> simp [freeDescApp, freeιIso]

private lemma freeDescApp_succ_of_ge (X : SequentialPrespectrum K) (g : L ⟶ X.level m) {k : ℕ}
    (h : m ≤ k) :
    freeDescApp X g (k + 1) =
      eqToHom (freeObj_level_succ_of_ge K m L h) ≫ K ◁ freeDescApp X g k ≫ X.structureMap k := by
  simp [freeDescApp, show ¬ k + 1 < m by omega, show ¬ k + 1 = m by omega]

/-- The free sequential `K`-prespectrum extension `freeObj K m L ⟶ X` induced by a based map
`g : L ⟶ X.level m`. -/
noncomputable def freeDesc (X : SequentialPrespectrum K) (g : L ⟶ X.level m) :
    freeObj K m L ⟶ X where
  app := freeDescApp X g
  comm n := by
    by_cases hn : n < m
    · exact (IsInitial.isInitialObj (tensorLeft K) _ (isInitialFreeObjLevel K m L hn)).hom_ext _ _
    · have hge : m ≤ n := Nat.le_of_not_lt hn
      rw [freeObj_structureMap_of_ge K m L hge, freeDescApp_succ_of_ge X g hge,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- Level-`n` component of `freeDesc X g`. -/
lemma freeDesc_app (X : SequentialPrespectrum K) (g : L ⟶ X.level m) (n : ℕ) :
    (freeDesc X g).app n = freeDescApp X g n := rfl

/-- Level-`m` component of `freeDesc X g`. -/
lemma freeDesc_app_self (X : SequentialPrespectrum K) (g : L ⟶ X.level m) :
    (freeDesc X g).app m = (freeιIso K m L).inv ≫ g := freeDescApp_self X g

/-- Recursive formula for level `k + 1` of `freeDesc X g` when `m ≤ k`. -/
lemma freeDesc_app_succ_of_ge (X : SequentialPrespectrum K) (g : L ⟶ X.level m) {k : ℕ}
    (h : m ≤ k) :
    (freeDesc X g).app (k + 1) =
      (freeObjLevelSuccIso K m L h).hom ≫ K ◁ (freeDesc X g).app k ≫ X.structureMap k := by
  rw [freeDesc_app, freeDescApp_succ_of_ge X g h, ← freeDesc_app]
  congr 1
  simp [freeObjLevelSuccIso, freeObj_structureMap_of_ge K m L h]

/-- Restricting `freeDesc X g` along the universal generator recovers `g`. -/
@[reassoc (attr := simp, grind =)]
lemma freeι_desc (X : SequentialPrespectrum K) (g : L ⟶ X.level m) :
    freeι K m L ≫ (freeDesc X g).app m = g := by
  rw [freeι_def, freeDesc_app_self, Iso.hom_inv_id_assoc]

/-- Extending the generator restriction of any morphism `f : freeObj K m L ⟶ X` recovers `f`. -/
@[simp, grind =]
lemma freeDesc_ι {X : SequentialPrespectrum K} (f : freeObj K m L ⟶ X) :
    freeDesc X (freeι K m L ≫ f.app m) = f := by
  apply hom_ext; intro n
  induction n with
  | zero =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [freeDesc_app_self, freeι_def, Iso.inv_hom_id_assoc]
    · exact (isInitialFreeObjLevel K m L hm).hom_ext _ _
  | succ k ih =>
    rcases lt_trichotomy (k + 1) m with hlt | rfl | hgt
    · exact (isInitialFreeObjLevel K m L hlt).hom_ext _ _
    · rw [freeDesc_app_self, freeι_def, Iso.inv_hom_id_assoc]
    · have hge : m ≤ k := Nat.le_of_lt_succ hgt
      have hcomm := f.comm k
      rw [freeObj_structureMap_of_ge K m L hge] at hcomm
      rw [freeDesc_app, freeDescApp_succ_of_ge X _ hge, ← freeDesc_app, ih, ← hcomm,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- Morphisms out of `freeObj K m L` are determined by their restriction along `freeι K m L`. -/
@[ext]
lemma free_hom_ext {X : SequentialPrespectrum K} {f g : freeObj K m L ⟶ X}
    (h : freeι K m L ≫ f.app m = freeι K m L ≫ g.app m) : f = g := by
  rw [← freeDesc_ι f, ← freeDesc_ι g, h]

/-- Postcomposing `freeDesc X g` with a morphism `h : X ⟶ Y` postcomposes the generator map with
`h.app m`. -/
@[simp, grind =]
lemma freeDesc_comp {X Y : SequentialPrespectrum K} (g : L ⟶ X.level m) (h : X ⟶ Y) :
    freeDesc X g ≫ h = freeDesc Y (g ≫ h.app m) :=
  free_hom_ext (by simp)

variable (K m)

/-- The free sequential `K`-prespectrum functor
`F_m^seq : PointedSSet.{u} ⥤ SequentialPrespectrum K` in degree `m`. -/
noncomputable abbrev free : PointedSSet.{u} ⥤ SequentialPrespectrum K where
  obj L := freeObj K m L
  map h := freeDesc (freeObj K m _) (h ≫ freeι K m _)
  map_id _ := free_hom_ext (by simp)
  map_comp _ _ := free_hom_ext (by simp)

/-- Object-level formula for `free K m`. -/
lemma free_obj (L : PointedSSet.{u}) : (free K m).obj L = freeObj K m L := rfl

/-- The universal generator `freeι` is natural in the generating pointed simplicial set. -/
@[reassoc]
lemma freeι_naturality {L L' : PointedSSet.{u}} (h : L ⟶ L') :
    h ≫ freeι K m L' = freeι K m L ≫ ((free K m).map h).app m :=
  (freeι_desc (freeObj K m L') (h ≫ freeι K m L')).symm

/-- Precomposing a free extension with `(free K m).map h` precomposes the generator map with `h`. -/
@[reassoc]
lemma free_map_freeDesc {L L' : PointedSSet.{u}} (X : SequentialPrespectrum K) (h : L ⟶ L')
    (g : L' ⟶ X.level m) :
    (free K m).map h ≫ freeDesc X g = freeDesc X (h ≫ g) :=
  free_hom_ext (by rw [comp_app, ← freeι_naturality_assoc, freeι_desc, freeι_desc])

/-- The free–evaluation adjunction `free K m ⊣ evaluation K m` on sequential `K`-prespectra. -/
noncomputable def freeEvaluationAdjunction : free K m ⊣ evaluation K m :=
  Adjunction.mkOfHomEquiv
    { homEquiv L X :=
        { toFun f := freeι K m L ≫ f.app m
          invFun g := freeDesc X g
          left_inv f := freeDesc_ι f
          right_inv g := freeι_desc X g }
      homEquiv_naturality_left_symm h g := (free_map_freeDesc K m _ h g).symm
      homEquiv_naturality_right f k := (Category.assoc (freeι K m _) (f.app m) (k.app m)).symm }

/-- Forward hom-set bijection of `freeEvaluationAdjunction K m`. -/
@[simp, grind =]
lemma freeEvaluationAdjunction_homEquiv_apply {L : PointedSSet.{u}} {X : SequentialPrespectrum K}
    (f : (free K m).obj L ⟶ X) :
    (freeEvaluationAdjunction K m).homEquiv L X f = freeι K m L ≫ f.app m :=
  congrArg (fun e : ((free K m).obj L ⟶ X) ≃ (L ⟶ (evaluation K m).obj X) ↦ e f)
    (congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv _) L) X)

/-- Inverse hom-set bijection of `freeEvaluationAdjunction K m`. -/
@[simp, grind =]
lemma freeEvaluationAdjunction_homEquiv_symm_apply {L : PointedSSet.{u}}
    {X : SequentialPrespectrum K} (g : L ⟶ X.level m) :
    ((freeEvaluationAdjunction K m).homEquiv L X).symm g = freeDesc X g :=
  congrArg (fun e : ((free K m).obj L ⟶ X) ≃ (L ⟶ (evaluation K m).obj X) ↦ e.symm g)
    (congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv _) L) X)

/-- The unit of `freeEvaluationAdjunction K m` is the universal generator `freeι K m`. -/
@[simp, grind =]
lemma freeEvaluationAdjunction_unit_app (L : PointedSSet.{u}) :
    (freeEvaluationAdjunction K m).unit.app L = freeι K m L := by
  rw [← Adjunction.homEquiv_id, freeEvaluationAdjunction_homEquiv_apply, id_app, Category.comp_id]

/-- The counit of `freeEvaluationAdjunction K m` extends the identity on `X.level m`. -/
@[simp, grind =]
lemma freeEvaluationAdjunction_counit_app (X : SequentialPrespectrum K) :
    (freeEvaluationAdjunction K m).counit.app X = freeDesc X (𝟙 (X.level m)) := by
  rw [← Adjunction.homEquiv_symm_id, freeEvaluationAdjunction_homEquiv_symm_apply]

/-- The sequential stabilization morphism
`λ_{m, L}^seq : (free K (m + 1)).obj (K ⊗ L) ⟶ (free K m).obj L`. -/
noncomputable def freeStabilizationMap (L : PointedSSet.{u}) :
    (free K (m + 1)).obj (K ⊗ L) ⟶ (free K m).obj L :=
  freeDesc ((free K m).obj L) (K ◁ freeι K m L ≫ ((free K m).obj L).structureMap m)

/-- Generator restriction of `freeStabilizationMap K m L` in degree `m + 1`. -/
@[reassoc (attr := simp, grind =)]
lemma freeι_stabilizationMap (L : PointedSSet.{u}) :
    freeι K (m + 1) (K ⊗ L) ≫ (freeStabilizationMap K m L).app (m + 1) =
      K ◁ freeι K m L ≫ ((free K m).obj L).structureMap m := freeι_desc _ _

/-- Precomposing `freeDesc X g` with `freeStabilizationMap K m L` suspends `g` and composes with
`X.structureMap m`. -/
@[simp, grind =, reassoc]
lemma freeStabilizationMap_comp_freeDesc {L : PointedSSet.{u}} (X : SequentialPrespectrum K)
    (g : L ⟶ X.level m) :
    freeStabilizationMap K m L ≫ freeDesc X g = freeDesc X (K ◁ g ≫ X.structureMap m) := by
  rw [freeStabilizationMap, freeDesc_comp]
  congr 1
  rw [Category.assoc, Hom.comm, ← whiskerLeft_comp_assoc, freeι_desc]

/-- Naturality of `freeStabilizationMap K m` in the generating pointed simplicial set `L`. -/
@[reassoc]
lemma freeStabilizationMap_naturality {L L' : PointedSSet.{u}} (h : L ⟶ L') :
    (free K (m + 1)).map (K ◁ h) ≫ freeStabilizationMap K m L' =
      freeStabilizationMap K m L ≫ (free K m).map h := by
  apply free_hom_ext
  rw [comp_app, comp_app, ← freeι_naturality_assoc, freeι_stabilizationMap,
    freeι_stabilizationMap_assoc, Hom.comm, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc,
    freeι_naturality]

/-- Sequential stabilization assembled as a natural transformation
`tensorLeft K ⋙ free K (m + 1) ⟶ free K m`. -/
@[simps]
noncomputable def freeStabilization : tensorLeft K ⋙ free K (m + 1) ⟶ free K m where
  app L := freeStabilizationMap K m L
  naturality _ _ h := freeStabilizationMap_naturality K m h

/-- Under `freeEvaluationAdjunction`, precomposing with `freeStabilizationMap` applies the target
structure morphism to the suspended generator restriction. -/
lemma freeEvaluationAdjunction_homEquiv_stabilization {L : PointedSSet.{u}}
    {X : SequentialPrespectrum K} (f : (free K m).obj L ⟶ X) :
    (freeEvaluationAdjunction K (m + 1)).homEquiv (K ⊗ L) X (freeStabilizationMap K m L ≫ f) =
      K ◁ (freeEvaluationAdjunction K m).homEquiv L X f ≫ X.structureMap m := by
  rw [freeEvaluationAdjunction_homEquiv_apply, freeEvaluationAdjunction_homEquiv_apply,
    comp_app, freeι_stabilizationMap_assoc, Hom.comm, whiskerLeft_comp_assoc]

/-- Under `freeEvaluationAdjunction` and currying along `K ⊗ - ⊣ ihom K`, precomposition with
`freeStabilizationMap` corresponds to postcomposition with `X.adjointStructureMap m`. -/
theorem curry_freeEvaluationAdjunction_homEquiv_stabilization {L : PointedSSet.{u}}
    {X : SequentialPrespectrum K} (f : (free K m).obj L ⟶ X) :
    MonoidalClosed.curry
        ((freeEvaluationAdjunction K (m + 1)).homEquiv (K ⊗ L) X
          (freeStabilizationMap K m L ≫ f)) =
      (freeEvaluationAdjunction K m).homEquiv L X f ≫ X.adjointStructureMap m := by
  rw [freeEvaluationAdjunction_homEquiv_stabilization, MonoidalClosed.curry_natural_left,
    adjointStructureMap_def]

/-- Precomposition with `freeStabilizationMap K m L` is bijective on morphisms into `X` if and only
if postcomposition with `X.adjointStructureMap m` is bijective on based maps out of `L`. -/
theorem bijective_freeStabilizationMap_precomp_iff (L : PointedSSet.{u})
    (X : SequentialPrespectrum K) :
    Function.Bijective (fun f : (free K m).obj L ⟶ X ↦ freeStabilizationMap K m L ≫ f) ↔
      Function.Bijective (fun g : L ⟶ X.level m ↦ g ≫ X.adjointStructureMap m) := by
  let e := (freeEvaluationAdjunction K m).homEquiv L X
  let e' := ((freeEvaluationAdjunction K (m + 1)).homEquiv (K ⊗ L) X).trans
    ((ihom.adjunction K).homEquiv L (X.level (m + 1)))
  have h : e' ∘ (fun f : (free K m).obj L ⟶ X ↦ freeStabilizationMap K m L ≫ f) =
      (fun g : L ⟶ X.level m ↦ g ≫ X.adjointStructureMap m) ∘ e :=
    funext fun f ↦ curry_freeEvaluationAdjunction_homEquiv_stabilization K m f
  rw [← Equiv.comp_bijective _ e', h, Equiv.bijective_comp]

/-- The `m`-th adjoint structure morphism of `X` is an isomorphism in `PointedSSet` if and only if
precomposition with `freeStabilizationMap K m L` is bijective on `((free K m).obj L ⟶ X)` for every
`L : PointedSSet.{u}`. -/
theorem isIso_adjointStructureMap_iff (X : SequentialPrespectrum K) :
    IsIso (X.adjointStructureMap m) ↔
      ∀ L : PointedSSet.{u}, Function.Bijective
        (fun f : (free K m).obj L ⟶ X ↦ freeStabilizationMap K m L ≫ f) := by
  rw [isIso_iff_yoneda_map_bijective]
  exact forall_congr' fun L ↦ (bijective_freeStabilizationMap_precomp_iff K m L X).symm

end Free

end SequentialPrespectrum

/-- Bousfield–Friedlander sequential spectra: sequential `S¹`-prespectra over the pointed
simplicial circle `PointedSSet.circle` in universe `0`. -/
abbrev SequentialSpectrum := SequentialPrespectrum PointedSSet.circle

end TauCeti
