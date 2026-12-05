module

public import PaperLib.AlgebraicTopology.SimplicialCategory.Homotopy.Category
public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
public import TauCeti.AlgebraicTopology.SimplicialNerve.Basic
public import TauCeti.AlgebraicTopology.SimplicialNerve.Quasicategory

/-!
# The Simplicial Nerve and Its Homotopy Category

Building on Mathlib and `TauCeti`, this module proves `fromNerve_naturality` and constructs
`edgeHomEquiv`; classifies `2`-simplices via `twoSimplexEquiv : SimplicialNerve C _⦋2⦌ ≃
HomotopyTriangle C` and `compStructEquivHomotopy`; constructs unconditional strict mutual inverses
`toNerveHomotopyCategory` and `fromNerveHomotopyCategory` (`homotopyCategoryEquivalence`,
`hoFunctorObjIso`); and proves `edgeMk_isEquivalence_tfae` on locally Kan `C`, with witnesses.

## Main declarations
* `CategoryTheory.SimplicialThickening.Path.pair`,
  `CategoryTheory.SimplicialNerve.fromNerve_naturality`,
  `CategoryTheory.SimplicialNerve.edgeHomEquiv`.
* `CategoryTheory.SimplicialThickening.pathZeroTwoOrderIso`,
  `CategoryTheory.SimplicialNerve.HomotopyTriangle`,
  `CategoryTheory.SimplicialNerve.twoSimplexEquiv`,
  `CategoryTheory.SimplicialNerve.compStructEquivHomotopy`.
* `CategoryTheory.SimplicialNerve.homotopyCategoryEquivalence`,
  `CategoryTheory.SimplicialNerve.hoFunctorObjIso`,
  `CategoryTheory.SimplicialNerve.edgeMk_isEquivalence_tfae`.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

private lemma yonedaEquiv_toUnit_comp.{v} {M : SSet.{v}} (φ : 𝟙_ SSet.{v} ⟶ M) :
    SSet.yonedaEquiv (toUnit (Δ[0] : SSet.{v}) ≫ φ) = SSet.unitHomEquiv M φ := by
  rw [SSet.yonedaEquiv_comp]; rcases SSet.yonedaEquiv (toUnit (Δ[0] : SSet.{v})) with ⟨⟩; rfl

/-! ### 1. Simplicial thickening paths, functoriality, and low-dimensional nerve API -/
namespace CategoryTheory.SimplicialThickening
universe v u₁ u₂
variable {J : Type v} [LinearOrder J]
/-- Subset-inclusion relation on paths from `i` to `j` in a linear order `J`. -/
instance instLEPath (i j : J) : LE (Path i j) := ⟨fun p q ↦ p.I ⊆ q.I⟩

/-- Order characterization of `Path i j` by subset inclusion of vertex sets. -/
@[simp, grind =] lemma Path.le_iff {i j : J} {p q : Path i j} : p ≤ q ↔ p.I ⊆ q.I := Iff.rfl

/-- The minimal path `{i, j}` from `i` to `j` containing only its two endpoints. -/
def Path.pair {i j : J} (h : i ≤ j) : Path i j where
  I := {i, j}
  left := Set.mem_insert i {j}
  right := Set.mem_insert_of_mem i rfl
  left_le _ hk := (Set.mem_insert_iff.1 hk).elim (·.symm.le)
    fun h' ↦ (Set.mem_singleton_iff.1 h') ▸ h
  le_right _ hk := (Set.mem_insert_iff.1 hk).elim (· ▸ h) fun h' ↦ (Set.mem_singleton_iff.1 h').le

/-- The underlying vertex set of `Path.pair h` is `{i, j}`. -/
@[simp, grind =] lemma Path.pair_I {i j : J} (h : i ≤ j) : (Path.pair h).I = {i, j} := (rfl)

private lemma Path.le_Icc {i j : J} (p : Path i j) : p ≤ Path.Icc p.le := by
  rw [Path.le_iff, Path.Icc_I]; exact fun k hk ↦ ⟨p.left_le k hk, p.le_right k hk⟩

/-- The vertex of `i ⟶[SSet] j` given by the direct two-endpoint path `Path.pair h`. -/
def pairVertex {i j : SimplicialThickening J} (h : i.as ≤ j.as) : 𝟙_ SSet.{v} ⟶ (i ⟶[SSet.{v}] j) :=
  (SSet.unitHomEquiv _).symm (ComposableArrows.mk₀ (Path.pair h))

/-- Under `SSet.unitHomEquiv`, `pairVertex h` corresponds to the `0`-simplex `Path.pair h`. -/
@[simp] lemma unitHomEquiv_pairVertex {i j : SimplicialThickening J} (h : i.as ≤ j.as) :
    SSet.unitHomEquiv _ (pairVertex h) = ComposableArrows.mk₀ (Path.pair h) :=
  (SSet.unitHomEquiv _).apply_symm_apply _

/-- When `Path i.as j.as` is a singleton, `i ⟶[SSet] j` is canonically isomorphic to `Δ[0]`. -/
noncomputable def sHomIsoStdSimplexZero (i j : SimplicialThickening J)
    [Unique (Path i.as j.as)] : (Δ[0] : SSet.{v}) ≅ (i ⟶[SSet.{v}] j) where
  hom := toUnit Δ[0] ≫ pathVertex (default : Path i.as j.as).le
  inv := SSet.stdSimplex.isTerminalObj₀.from (i ⟶[SSet.{v}] j)
  hom_inv_id := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := by
    have : Subsingleton (Path i.as j.as) := inferInstance; exact hom_ext_of_subsingleton _ _

/-- Forward morphism formula for `sHomIsoStdSimplexZero i j`. -/
@[simp] lemma sHomIsoStdSimplexZero_hom (i j : SimplicialThickening J) [Unique (Path i.as j.as)] :
    (sHomIsoStdSimplexZero i j).hom = toUnit Δ[0] ≫ pathVertex (default : Path i.as j.as).le :=
  (rfl)

/-- Postcomposing `ofFunctor G` with `F` agrees with `ofFunctor (G ⋙ F.toFunctor)`. -/
@[simp] theorem ofFunctor_comp_enrichedFunctor {C : Type u₁} {D : Type u₂}
    [Category.{v} C] [SimplicialCategory C] [Category.{v} D] [SimplicialCategory D]
    (G : J ⥤ C) (F : EnrichedFunctor SSet.{v} C D) :
    (ofFunctor G).comp SSet.{v} F = ofFunctor (G ⋙ F.toFunctor) := by
  refine EnrichedFunctor.ext SSet.{v} (fun _ ↦ rfl) fun i j ↦ ?_
  by_cases hij : i.as ≤ j.as
  · change (ofFunctor G).map i j ≫ F.map (G.obj i.as) (G.obj j.as) = _
    rw [ofFunctor_map_eq G hij, ofFunctor_map_eq (G ⋙ F.toFunctor) hij, Category.assoc,
      ← F.eHomEquiv_toFunctor_map]; rfl
  · ext n p; exact absurd (Path.le (p.obj 0)) hij

/-- Taking the underlying functor out of `J` commutes with enriched postcomposition by `F`. -/
@[simp] theorem toFunctor_comp_enrichedFunctor {C : Type u₁} {D : Type u₂}
    [Category.{v} C] [SimplicialCategory C] [Category.{v} D] [SimplicialCategory D]
    (H : EnrichedFunctor SSet.{v} (SimplicialThickening J) C) (F : EnrichedFunctor SSet.{v} C D) :
    toFunctor (H.comp SSet.{v} F) = toFunctor H ⋙ F.toFunctor := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun i j f ↦ Eq.trans ?_
    ((Category.comp_id ((toFunctor H ⋙ F.toFunctor).map f)).symm.trans (Category.id_comp _).symm)
  exact (eHomEquiv SSet.{v}).injective <| (eHomEquiv_toFunctor_map (H.comp SSet.{v} F) f).trans <|
    (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ F.map (H.obj ⟨i⟩) (H.obj ⟨j⟩)) (eHomEquiv_toFunctor_map H f).symm).trans
        (F.eHomEquiv_toFunctor_map ((toFunctor H).map f)).symm
end CategoryTheory.SimplicialThickening
namespace CategoryTheory.SimplicialNerve
section LowDimensionalAPI
universe v u
variable {C D : Type u} [Category.{v} C] [SimplicialCategory C]
  [Category.{v} D] [SimplicialCategory D]
/-- Naturality of `fromNerve` with respect to simplicially enriched functors `F`. -/
@[reassoc] theorem fromNerve_naturality (F : EnrichedFunctor SSet.{v} C D) :
    fromNerve C ≫ simplicialNerveMap F = nerveMap F.toFunctor ≫ fromNerve D := by
  ext n : 2; ext G; change (simplicialNerveMap F).app n ((fromNerve C).app n G) =
    (fromNerve D).app n ((nerveMap F.toFunctor).app n G)
  rw [simplicialNerveMap_app, fromNerve_app_apply,
    SimplicialThickening.ofFunctor_comp_enrichedFunctor, fromNerve_app_apply, nerveMap_app]; rfl

/-- Evaluating `fromNerve C` on `ComposableArrows.mk₀ X` gives `(vertexEquiv C).symm X`. -/
@[simp] lemma fromNerve_app_zero_mk₀ (X : C) :
    (fromNerve C).app (op ⦋0⦌) (ComposableArrows.mk₀ X) = (vertexEquiv C).symm X :=
  (vertexEquiv_symm_apply C X).symm

private lemma vertexEquiv_simplicialNerveMap_app_zero (F : EnrichedFunctor SSet.{v} C D)
    (v : SimplicialNerve C _⦋0⦌) :
    vertexEquiv D ((simplicialNerveMap F).app (op ⦋0⦌) v) = F.obj (vertexEquiv C v) := by
  rw [vertexEquiv_apply, simplicialNerveMap_app, vertexEquiv_apply]; rfl

/-- Postcomposing `(vertexEquiv C).symm X` with `F` yields `(vertexEquiv D).symm (F.obj X)`. -/
@[simp] lemma vertexEquiv_symm_comp_enrichedFunctor (F : EnrichedFunctor SSet.{v} C D) (X : C) :
    ((vertexEquiv C).symm X).comp SSet.{v} F = (vertexEquiv D).symm (F.obj X) :=
  (vertexEquiv D).injective (by rw [← simplicialNerveMap_app,
    vertexEquiv_simplicialNerveMap_app_zero, Equiv.apply_symm_apply, Equiv.apply_symm_apply])

/-- `simplicialNerveMap F` sends `(vertexEquiv C).symm X` to `(vertexEquiv D).symm (F.obj X)`. -/
lemma simplicialNerveMap_app_zero_vertexEquiv_symm (F : EnrichedFunctor SSet.{v} C D) (X : C) :
    (simplicialNerveMap F).app (op ⦋0⦌) ((vertexEquiv C).symm X) =
      (vertexEquiv D).symm (F.obj X) := by simp

/-- The edge of `SimplicialNerve C` associated to `𝟙 X` is the degenerate identity edge. -/
@[simp] theorem edgeMk_id (X : C) : edgeMk (𝟙 X) = SSet.Edge.id ((vertexEquiv C).symm X) :=
  SSet.Edge.ext <| (edgeMk_edge (𝟙 X)).trans <|
    (congrArg ((fromNerve C).app (op ⦋1⦌)) (nerve.σ_zero_nerveEquiv_symm X).symm).trans <|
      (SSet.σ_naturality_apply (fromNerve C) 0 (nerveEquiv.symm X)).trans <|
        (congrArg ((SimplicialNerve C).σ 0) (vertexEquiv_symm_apply C X).symm).trans
          (SSet.Edge.id_edge _).symm

/-- Applying `homEquiv` to the degenerate identity edge at `(vertexEquiv C).symm X` yields `𝟙 X`. -/
@[simp] lemma homEquiv_id (X : C) : homEquiv (SSet.Edge.id ((vertexEquiv C).symm X)) = 𝟙 X := by
  rw [← edgeMk_id, homEquiv_edgeMk]

private lemma simplicialNerveMap_app_one_fromNerve (F : EnrichedFunctor SSet.{v} C D)
    {X Y : C} (f : X ⟶ Y) :
    (simplicialNerveMap F).app (op ⦋1⦌) ((fromNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      (fromNerve D).app (op ⦋1⦌) (ComposableArrows.mk₁ (F.toFunctor.map f)) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (fromNerve_naturality F) (op ⦋1⦌)) _).trans
    (congrArg ((fromNerve D).app (op ⦋1⦌)) (nerveMap_app_mk₁ F.toFunctor f))

/-- `simplicialNerveMap F` maps `edgeMk f` (up to vertex transport) to
`edgeMk (F.toFunctor.map f)`. -/
theorem edgeMk_map_simplicialNerveMap (F : EnrichedFunctor SSet.{v} C D) {X Y : C} (f : X ⟶ Y) :
    ((edgeMk f).map (simplicialNerveMap F)).ofEq
      (simplicialNerveMap_app_zero_vertexEquiv_symm F X)
      (simplicialNerveMap_app_zero_vertexEquiv_symm F Y) = edgeMk (F.toFunctor.map f) :=
  SSet.Edge.ext (by
    change (simplicialNerveMap F).app (op ⦋1⦌) (edgeMk f).edge = (edgeMk (F.toFunctor.map f)).edge
    rw [edgeMk_edge, edgeMk_edge, simplicialNerveMap_app_one_fromNerve])

/-- Equivalence between edges of `SimplicialNerve C` and morphisms in `C`. -/
noncomputable def edgeHomEquiv {v₀ v₁ : SimplicialNerve C _⦋0⦌} :
    (SimplicialNerve C).Edge v₀ v₁ ≃ (vertexEquiv C v₀ ⟶ vertexEquiv C v₁) where
  toFun e := homEquiv (e.ofEq ((vertexEquiv C).symm_apply_apply v₀).symm
    ((vertexEquiv C).symm_apply_apply v₁).symm)
  invFun f := (edgeMk f).ofEq ((vertexEquiv C).symm_apply_apply v₀)
    ((vertexEquiv C).symm_apply_apply v₁)
  left_inv e := SSet.Edge.ext (by
    let e' := e.ofEq ((vertexEquiv C).symm_apply_apply v₀).symm
      ((vertexEquiv C).symm_apply_apply v₁).symm
    change (edgeMk (homEquiv e')).edge = e.edge; rw [edgeMk_homEquiv]; rfl)
  right_inv f := (congrArg homEquiv (SSet.Edge.ext rfl : _ = edgeMk f)).trans (homEquiv_edgeMk f)

/-- Underlying `1`-simplex of `edgeHomEquiv.symm f`. -/
@[simp] lemma edgeHomEquiv_symm_edge {v₀ v₁ : SimplicialNerve C _⦋0⦌}
    (f : vertexEquiv C v₀ ⟶ vertexEquiv C v₁) :
    (edgeHomEquiv.symm f).edge = (fromNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f) :=
  edgeMk_edge f

/-- Applying `fromNerve C` to `ComposableArrows.mk₁ (edgeHomEquiv e)` recovers `e.edge`. -/
@[simp] lemma edgeMk_edgeHomEquiv_edge {v₀ v₁ : SimplicialNerve C _⦋0⦌}
    (e : (SimplicialNerve C).Edge v₀ v₁) :
    (fromNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ (edgeHomEquiv e)) = e.edge := by
  rw [← edgeHomEquiv_symm_edge]; exact congrArg SSet.Edge.edge (edgeHomEquiv.symm_apply_apply e)

/-- `edgeHomEquiv` maps the degenerate identity edge at `v` to `𝟙 (vertexEquiv C v)`. -/
@[simp] lemma edgeHomEquiv_id (v : SimplicialNerve C _⦋0⦌) :
    edgeHomEquiv (SSet.Edge.id v) = 𝟙 (vertexEquiv C v) := by
  change homEquiv ((SSet.Edge.id v).ofEq _ _) = _
  rw [show (SSet.Edge.id v).ofEq _ _ = SSet.Edge.id ((vertexEquiv C).symm (vertexEquiv C v)) from
    SSet.Edge.ext (congrArg ((SimplicialNerve C).σ 0)
      ((vertexEquiv C).symm_apply_apply v).symm), homEquiv_id]
end LowDimensionalAPI
end CategoryTheory.SimplicialNerve

/-! ### 2. Path posets of `[2]` and explicit `2`-simplices of the simplicial nerve -/
namespace CategoryTheory.SimplicialThickening
universe v u
/-- Order isomorphism lifting `Path i j` in a linear order `J` to `ULift J`. -/
def pathULiftOrderIso {J : Type u} [LinearOrder J] (i j : J) :
    Path i j ≃o Path (⟨i⟩ : ULift.{v} J) ⟨j⟩ where
  toFun p := ⟨ULift.down ⁻¹' p.I, p.left, p.right, fun k ↦ p.left_le k.down,
    fun k ↦ p.le_right k.down⟩
  invFun q := ⟨ULift.up ⁻¹' q.I, q.left, q.right, fun k ↦ q.left_le ⟨k⟩, fun k ↦ q.le_right ⟨k⟩⟩
  left_inv _ := Path.ext rfl
  right_inv _ := Path.ext rfl
  map_rel_iff' := ⟨fun h _ hk ↦ h (a := ⟨_⟩) hk, fun h ⟨_⟩ hk ↦ h hk⟩

/-- In `[2] = Fin 3`, `{0, 1}` is the unique path from `0` to `1`. -/
instance instUniquePathZeroOne : Unique (Path (0 : Fin 3) 1) :=
  ⟨⟨Path.Icc (by decide)⟩, fun p ↦
    @Subsingleton.elim _ (Path.subsingleton_of_forall_not_lt fun _ h₁ h₂ ↦ by omega) p _⟩

/-- In `[2] = Fin 3`, `{1, 2}` is the unique path from `1` to `2`. -/
instance instUniquePathOneTwo : Unique (Path (1 : Fin 3) 2) :=
  ⟨⟨Path.Icc (by decide)⟩, fun p ↦
    @Subsingleton.elim _ (Path.subsingleton_of_forall_not_lt fun _ h₁ h₂ ↦ by omega) p _⟩

/-- In `ULift (Fin 3)`, `{⟨0⟩, ⟨1⟩}` is the unique path from `⟨0⟩` to `⟨1⟩`. -/
instance instUniquePathULiftZeroOne : Unique (Path (⟨0⟩ : ULift.{v} (Fin 3)) ⟨1⟩) :=
  (pathULiftOrderIso 0 1).symm.toEquiv.unique

/-- In `ULift (Fin 3)`, `{⟨1⟩, ⟨2⟩}` is the unique path from `⟨1⟩` to `⟨2⟩`. -/
instance instUniquePathULiftOneTwo : Unique (Path (⟨1⟩ : ULift.{v} (Fin 3)) ⟨2⟩) :=
  (pathULiftOrderIso 1 2).symm.toEquiv.unique

private def pathZeroTwoMap (x : Fin 2) : Path (0 : Fin 3) 2 :=
  if x = 0 then Path.pair (by decide) else Path.Icc (by decide)

private noncomputable def pathZeroTwoInv (p : Path (0 : Fin 3) 2) : Fin 2 := by
  classical exact if (1 : Fin 3) ∈ p.I then 1 else 0

/-- Order isomorphism `Fin 2 ≃o Path (0 : Fin 3) 2` sending `0 ↦ {0, 2}` and `1 ↦ {0, 1, 2}`. -/
noncomputable def pathZeroTwoOrderIso : Fin 2 ≃o Path (0 : Fin 3) 2 where
  toFun := pathZeroTwoMap
  invFun := pathZeroTwoInv
  left_inv x := by fin_cases x <;> simp [pathZeroTwoMap, pathZeroTwoInv, Path.Icc_I]
  right_inv p := by
    ext k; classical dsimp [pathZeroTwoInv]
    split_ifs with h1 <;> fin_cases k <;> simp [pathZeroTwoMap, Path.Icc_I, p.left, p.right, h1]
  map_rel_iff' {a b} := by
    fin_cases a <;> fin_cases b
    · exact ⟨fun _ ↦ le_rfl, fun _ ↦ Set.Subset.rfl⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ Path.le_Icc _⟩
    · exact ⟨fun h ↦ absurd (h (by simp [pathZeroTwoMap, Path.Icc_I] : (1 : Fin 3) ∈ _))
        (by simp [pathZeroTwoMap]), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ le_rfl, fun _ ↦ Set.Subset.rfl⟩

/-- `pathZeroTwoOrderIso` sends `0` to the direct path `{0, 2}`. -/
@[simp] lemma pathZeroTwoOrderIso_zero : pathZeroTwoOrderIso 0 = Path.pair (by decide) := (rfl)

/-- `pathZeroTwoOrderIso` sends `1` to the full interval path `{0, 1, 2}`. -/
@[simp] lemma pathZeroTwoOrderIso_one : pathZeroTwoOrderIso 1 = Path.Icc (by decide) := (rfl)

/-- Universe-lifted order isomorphism `ULift (Fin 2) ≃o Path (⟨0⟩ : ULift (Fin 3)) ⟨2⟩`. -/
noncomputable def uliftPathZeroTwoOrderIso :
    ULift.{v} (Fin 2) ≃o Path (⟨0⟩ : ULift.{v} (Fin 3)) ⟨2⟩ :=
  (ULift.orderIso.trans pathZeroTwoOrderIso).trans (pathULiftOrderIso 0 2)

/-- `uliftPathZeroTwoOrderIso` sends `⟨0⟩` to the direct path `{⟨0⟩, ⟨2⟩}`. -/
@[simp] lemma uliftPathZeroTwoOrderIso_zero :
    uliftPathZeroTwoOrderIso.{v} ⟨0⟩ = Path.pair (by decide) := by
  ext ⟨k⟩; fin_cases k <;> simp [uliftPathZeroTwoOrderIso, pathULiftOrderIso]

/-- `uliftPathZeroTwoOrderIso` sends `⟨1⟩` to the full interval path `{⟨0⟩, ⟨1⟩, ⟨2⟩}`. -/
@[simp] lemma uliftPathZeroTwoOrderIso_one :
    uliftPathZeroTwoOrderIso.{v} ⟨1⟩ = Path.Icc (by decide) := by
  ext ⟨k⟩; fin_cases k <;> simp [uliftPathZeroTwoOrderIso, pathULiftOrderIso, Path.Icc_I]

private noncomputable def uliftPathZeroTwoFunctor :
    ULift.{v} (Fin 2) ⥤ Path (⟨0⟩ : ULift.{v} (Fin 3)) ⟨2⟩ where
  obj := uliftPathZeroTwoOrderIso
  map h := InducedCategory.homMk (homOfLE (uliftPathZeroTwoOrderIso.map_rel_iff.2 (leOfHom h)))
  map_id _ := Subsingleton.elim _ _; map_comp _ _ := Subsingleton.elim _ _

private noncomputable def uliftPathZeroTwoInvFunctor :
    Path (⟨0⟩ : ULift.{v} (Fin 3)) ⟨2⟩ ⥤ ULift.{v} (Fin 2) where
  obj := uliftPathZeroTwoOrderIso.symm
  map h := homOfLE (uliftPathZeroTwoOrderIso.symm.map_rel_iff.2 h.hom.le)
  map_id _ := Subsingleton.elim _ _; map_comp _ _ := Subsingleton.elim _ _

/-- Canonical isomorphism `Δ[1] ≅ (⟨⟨0⟩⟩ ⟶[SSet] ⟨⟨2⟩⟩)` on `ULift (Fin 3)`. -/
noncomputable def sHomZeroTwoIso :
    (Δ[1] : SSet.{v}) ≅ (mk (⟨0⟩ : ULift.{v} (Fin 3)) ⟶[SSet.{v}] mk ⟨2⟩) :=
  SSet.stdSimplex.isoNerve.{v} 1 ≪≫
    { hom := nerveMap uliftPathZeroTwoFunctor, inv := nerveMap uliftPathZeroTwoInvFunctor
      hom_inv_id := by
        ext ⟨⟨d⟩⟩ x t; exact congrArg (fun u : ULift.{v} (Fin 2) ↦ u.down.val)
          (uliftPathZeroTwoOrderIso.symm_apply_apply (x.obj t))
      inv_hom_id := by
        ext ⟨⟨d⟩⟩ x; exact nerve.ext_of_isThin (C := Path (⟨0⟩ : ULift.{v} (Fin 3)) ⟨2⟩)
          (funext fun t ↦ uliftPathZeroTwoOrderIso.apply_symm_apply (x.obj t)) }

private lemma unitHomEquiv_pathVertex_zero_two :
    SSet.unitHomEquiv _ (pathVertex (i := mk (⟨0⟩ : ULift.{v} (Fin 3))) (j := mk ⟨2⟩)
      (by decide)) = (ComposableArrows.mk₀ (Path.Icc (by decide)) :
        nerve (Path (⟨0⟩ : ULift.{v} (Fin 3)) ⟨2⟩) _⦋0⦌) := by
  have h₀₁ : (⟨0⟩ : ULift.{v} (Fin 3)) ≤ ⟨1⟩ := by decide
  have h₁₂ : (⟨1⟩ : ULift.{v} (Fin 3)) ≤ ⟨2⟩ := by decide
  rw [← congrArg (SSet.unitHomEquiv _)
    (pathVertex_comp (i := mk (⟨0⟩ : ULift.{v} (Fin 3))) (j := mk ⟨1⟩) (k := mk ⟨2⟩) h₀₁ h₁₂)]
  refine nerve.ext_of_isThin (C := Path (⟨0⟩ : ULift.{v} (Fin 3)) ⟨2⟩) (funext fun t ↦ ?_)
  fin_cases t
  have uIcc {a b : ULift.{v} (Fin 3)} [Subsingleton (Path a b)] (hab : a ≤ b) :
      (pathVertex (i := mk a) (j := mk b) hab).app (op ⦋0⦌) PUnit.unit =
        ComposableArrows.mk₀ (Path.Icc hab) :=
    nerve.ext_of_isThin (C := Path a b) (funext fun _ ↦ Subsingleton.elim _ _)
  change (((pathVertex (i := mk (⟨0⟩ : ULift.{v} (Fin 3))) (j := mk ⟨1⟩) h₀₁).app
      (op ⦋0⦌) PUnit.unit).obj 0 ≫
    ((pathVertex (i := mk (⟨1⟩ : ULift.{v} (Fin 3))) (j := mk ⟨2⟩) h₁₂).app
      (op ⦋0⦌) PUnit.unit).obj 0) = _
  rw [uIcc h₀₁, uIcc h₁₂]; exact Path.ext (by
    change (Path.Icc h₀₁).I ∪ (Path.Icc h₁₂).I = (Path.Icc _).I
    rw [Path.Icc_I, Path.Icc_I, Path.Icc_I, Set.Icc_union_Icc_eq_Icc h₀₁ h₁₂])

private lemma δ_comp_sHomZeroTwoIso_hom_aux (i k : Fin 2)
    (v : 𝟙_ SSet.{v} ⟶ (mk (⟨0⟩ : ULift.{v} (Fin 3)) ⟶[SSet.{v}] mk ⟨2⟩))
    (hv : SSet.unitHomEquiv _ v = (ComposableArrows.mk₀ (uliftPathZeroTwoOrderIso ⟨k⟩) :
      nerve (Path (⟨0⟩ : ULift.{v} (Fin 3)) ⟨2⟩) _⦋0⦌))
    (hik : (SimplexCategory.δ i).toOrderHom 0 = k) :
    SSet.stdSimplex.δ i ≫ sHomZeroTwoIso.{v}.hom = toUnit Δ[0] ≫ v := by
  apply SSet.yonedaEquiv.injective
  rw [yonedaEquiv_toUnit_comp, hv]
  exact nerve.ext_of_isThin (C := Path (⟨0⟩ : ULift.{v} (Fin 3)) ⟨2⟩)
    (funext fun t ↦ by fin_cases t; exact congrArg (fun a ↦ uliftPathZeroTwoOrderIso ⟨a⟩) hik)

/-- Restricting `sHomZeroTwoIso.hom` along `δ 1` (`0`-th vertex of `Δ[1]`) selects `pairVertex`. -/
theorem δ_one_comp_sHomZeroTwoIso_hom :
    SSet.stdSimplex.δ 1 ≫ sHomZeroTwoIso.{v}.hom =
      toUnit Δ[0] ≫ pairVertex (i := mk (⟨0⟩ : ULift.{v} (Fin 3))) (j := mk ⟨2⟩) (by decide) :=
  δ_comp_sHomZeroTwoIso_hom_aux 1 0 _ ((unitHomEquiv_pairVertex _).trans
    (congrArg ComposableArrows.mk₀ uliftPathZeroTwoOrderIso_zero.symm)) rfl

/-- Restricting `sHomZeroTwoIso.hom` along `δ 0` (`1`-st vertex of `Δ[1]`) selects `pathVertex`. -/
theorem δ_zero_comp_sHomZeroTwoIso_hom :
    SSet.stdSimplex.δ 0 ≫ sHomZeroTwoIso.{v}.hom =
      toUnit Δ[0] ≫ pathVertex (i := mk (⟨0⟩ : ULift.{v} (Fin 3))) (j := mk ⟨2⟩) (by decide) :=
  δ_comp_sHomZeroTwoIso_hom_aux 0 1 _ (unitHomEquiv_pathVertex_zero_two.trans
    (congrArg ComposableArrows.mk₀ uliftPathZeroTwoOrderIso_one.symm)) rfl

/-- Coface `δ 1 : ⦋1⦌ ⟶ ⦋2⦌` maps `pathVertex` on `{0, 1}` to `pairVertex` on `{0, 2}`. -/
lemma pathVertex_comp_coface_one :
    pathVertex (i := mk (⟨0⟩ : ULift.{v} (Fin 2))) (j := mk ⟨1⟩) (by decide) ≫
      (functor (SimplexCategory.δ (1 : Fin 3)).toOrderHom.uliftMap).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ =
      pairVertex (i := mk (⟨0⟩ : ULift.{v} (Fin 3))) (j := mk ⟨2⟩) (by decide) := by
  apply (SSet.unitHomEquiv (mk (⟨0⟩ : ULift.{v} (Fin 3)) ⟶[SSet.{v}] mk ⟨2⟩)).injective
  rw [unitHomEquiv_pairVertex]
  refine nerve.ext_of_isThin (C := Path (⟨0⟩ : ULift.{v} (Fin 3)) ⟨2⟩) (funext fun t ↦ ?_)
  fin_cases t
  have : Subsingleton (Path (⟨0⟩ : ULift.{v} (Fin 2)) ⟨1⟩) := Path.subsingleton_of_forall_not_lt
    fun k hk₁ hk₂ ↦ by have : (0 : Fin 2) < k.down := hk₁; have : k.down < (1 : Fin 2) := hk₂; omega
  have u₀₁ : (pathVertex (i := mk (⟨0⟩ : ULift.{v} (Fin 2))) (j := mk ⟨1⟩) (by decide)).app
      (op ⦋0⦌) PUnit.unit = ComposableArrows.mk₀ (Path.Icc (by decide)) := nerve.ext_of_isThin
    (C := Path (⟨0⟩ : ULift.{v} (Fin 2)) ⟨1⟩) (funext fun _ ↦ Subsingleton.elim _ _)
  let φ₁ := (functor (SimplexCategory.δ (1 : Fin 3)).toOrderHom.uliftMap).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩
  change (φ₁.app (op ⦋0⦌) ((pathVertex (i := mk (⟨0⟩ : ULift.{v} (Fin 2))) (j := mk ⟨1⟩)
    (by decide)).app (op ⦋0⦌) PUnit.unit)).obj 0 = _
  rw [u₀₁]; ext ⟨k⟩
  change (⟨k⟩ : ULift.{v} (Fin 3)) ∈ (SimplexCategory.δ (1 : Fin 3)).toOrderHom.uliftMap ''
      (Path.Icc (by decide : (⟨0⟩ : ULift.{v} (Fin 2)) ≤ ⟨1⟩)).I ↔
    (⟨k⟩ : ULift.{v} (Fin 3)) ∈ (Path.pair (by decide : (⟨0⟩ : ULift.{v} (Fin 3)) ≤ ⟨2⟩)).I
  rw [Path.Icc_I, Path.pair_I]
  simp only [Set.mem_image, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
  fin_cases k
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨⟨0⟩, ⟨by decide, by decide⟩, rfl⟩⟩
  · exact ⟨fun ⟨⟨a⟩, _, ha⟩ ↦ by fin_cases a <;> exact absurd ha (by decide),
      fun h ↦ absurd h (by decide)⟩
  · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨⟨1⟩, ⟨by decide, by decide⟩, rfl⟩⟩
end CategoryTheory.SimplicialThickening
namespace CategoryTheory.SimplicialNerve
section TwoSimplices
universe v u
open SimplicialCategory
open _root_.CategoryTheory.SimplicialThickening (pairVertex pathVertex sHomZeroTwoIso toFunctor
  ofFunctor hom_ext_of_subsingleton eHomEquiv_toFunctor_map ofFunctor_map_eq functorEquiv
  δ_one_comp_sHomZeroTwoIso_hom δ_zero_comp_sHomZeroTwoIso_hom pathVertex_comp
  pathVertex_comp_coface_one)
/-- Explicit homotopy-coherent triangle in a simplicial category `C`: objects `obj₀`, `obj₁`,
`obj₂`, boundary morphisms `hom₀₁`, `hom₁₂`, `hom₀₂`, and `Homotopy hom₀₂ (hom₀₁ ≫ hom₁₂)`. -/
@[ext]
structure HomotopyTriangle (C : Type u) [Category.{v} C] [SimplicialCategory C] :
    Type (max u v) where
  /-- Initial vertex (`0`) of the triangle. -/
  obj₀ : C
  /-- Middle vertex (`1`) of the triangle. -/
  obj₁ : C
  /-- Terminal vertex (`2`) of the triangle. -/
  obj₂ : C
  /-- First boundary morphism (`d₂` face, `0 ⟶ 1`). -/
  hom₀₁ : obj₀ ⟶ obj₁
  /-- Second boundary morphism (`d₀` face, `1 ⟶ 2`). -/
  hom₁₂ : obj₁ ⟶ obj₂
  /-- Long boundary morphism (`d₁` face, `0 ⟶ 2`). -/
  hom₀₂ : obj₀ ⟶ obj₂
  /-- Elementary simplicial homotopy witnessing `hom₀₂ ⇒ hom₀₁ ≫ hom₁₂`. -/
  homotopy : Homotopy hom₀₂ (hom₀₁ ≫ hom₁₂)
variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
private abbrev tObj {n : ℕ} (i : Fin n) : SimplicialThickening (ULift.{v} (Fin n)) := ⟨⟨i⟩⟩

private lemma homotopyTriangle_ext {T₁ T₂ : HomotopyTriangle C}
    (ho₀ : T₁.obj₀ = T₂.obj₀) (ho₁ : T₁.obj₁ = T₂.obj₁) (ho₂ : T₁.obj₂ = T₂.obj₂)
    (hf₀₁ : T₁.hom₀₁ ≍ T₂.hom₀₁) (hf₁₂ : T₁.hom₁₂ ≍ T₂.hom₁₂) (hf₀₂ : T₁.hom₀₂ ≍ T₂.hom₀₂)
    (he : T₁.homotopy.edge ≍ T₂.homotopy.edge) : T₁ = T₂ := by
  rcases T₁ with ⟨_, _, _, _, _, _, _⟩; rcases T₂ with ⟨_, _, _, _, _, _, _⟩
  dsimp at ho₀ ho₁ ho₂ hf₀₁ hf₁₂ hf₀₂ he; subst ho₀ ho₁ ho₂
  obtain rfl := eq_of_heq hf₀₁; obtain rfl := eq_of_heq hf₁₂
  obtain rfl := eq_of_heq hf₀₂; exact congrArg _ (SSet.Edge.ext (eq_of_heq he))

private lemma cancel_toUnit_stdSimplex_zero {M : SSet.{v}} {φ ψ : 𝟙_ SSet.{v} ⟶ M}
    (h : toUnit (Δ[0] : SSet.{v}) ≫ φ = toUnit (Δ[0] : SSet.{v}) ≫ ψ) : φ = ψ :=
  (SSet.unitHomEquiv M).injective (by rw [← yonedaEquiv_toUnit_comp, ← yonedaEquiv_toUnit_comp, h])

private noncomputable def twoSimplexToTriangle (σ : SimplicialNerve C _⦋2⦌) : HomotopyTriangle C :=
  let σ' : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 3))) C := σ
  let f₀₁ := (toFunctor σ').map (homOfLE (by decide : (⟨0⟩ : ULift.{v} (Fin 3)) ≤ ⟨1⟩))
  let f₁₂ := (toFunctor σ').map (homOfLE (by decide : (⟨1⟩ : ULift.{v} (Fin 3)) ≤ ⟨2⟩))
  { obj₀ := σ'.obj (tObj 0), obj₁ := σ'.obj (tObj 1), obj₂ := σ'.obj (tObj 2)
    hom₀₁ := f₀₁, hom₁₂ := f₁₂
    hom₀₂ := (eHomEquiv SSet.{v}).symm
      (pairVertex (i := tObj 0) (j := tObj 2) (by decide) ≫ σ'.map (tObj 0) (tObj 2))
    homotopy := SSet.Edge.mk (SSet.yonedaEquiv (sHomZeroTwoIso.hom ≫ σ'.map (tObj 0) (tObj 2)))
      (by
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ_one_comp_sHomZeroTwoIso_hom,
          Category.assoc, yonedaEquiv_toUnit_comp]
        exact congrArg (SSet.unitHomEquiv _) ((eHomEquiv SSet.{v}).apply_symm_apply _).symm)
      (by
        have hc : f₀₁ ≫ f₁₂ = (toFunctor σ').map
            (homOfLE (by decide : (⟨0⟩ : ULift.{v} (Fin 3)) ≤ ⟨2⟩)) := by
          rw [← Functor.map_comp, homOfLE_comp]
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
          δ_zero_comp_sHomZeroTwoIso_hom, Category.assoc, yonedaEquiv_toUnit_comp, hc]
        exact congrArg (SSet.unitHomEquiv _) (eHomEquiv_toFunctor_map σ'
          (homOfLE (by decide : (⟨0⟩ : ULift.{v} (Fin 3)) ≤ ⟨2⟩))).symm) }

private abbrev twoSimplexObjFn (T : HomotopyTriangle C) (i : Fin 3) : C :=
  if i = 0 then T.obj₀ else if i = 1 then T.obj₁ else T.obj₂

private def emptySHomMap {J : Type v} [LinearOrder J] {x y : SimplicialThickening J}
    (h : ¬ x.as ≤ y.as) (M : SSet.{v}) : (x ⟶[SSet.{v}] y) ⟶ M where
  app _ := ↾fun p ↦ absurd (SimplicialThickening.Path.le (p.obj 0)) h
  naturality _ _ _ := by ext p; exact absurd (SimplicialThickening.Path.le (p.obj 0)) h

private noncomputable def twoSimplexMapFn (T : HomotopyTriangle C) (i j : Fin 3) :
    (tObj.{v} i ⟶[SSet.{v}] tObj j) ⟶ (twoSimplexObjFn T i ⟶[SSet.{v}] twoSimplexObjFn T j) :=
  match i, j with
  | 0, 0 => toUnit _ ≫ eId SSet.{v} T.obj₀
  | 1, 1 => toUnit _ ≫ eId SSet.{v} T.obj₁
  | 2, 2 => toUnit _ ≫ eId SSet.{v} T.obj₂
  | 0, 1 => toUnit _ ≫ eHomEquiv SSet.{v} T.hom₀₁
  | 1, 2 => toUnit _ ≫ eHomEquiv SSet.{v} T.hom₁₂
  | 0, 2 => sHomZeroTwoIso.inv ≫ SSet.yonedaEquiv.symm T.homotopy.edge
  | 1, 0 => emptySHomMap (by decide) _
  | 2, 0 => emptySHomMap (by decide) _
  | 2, 1 => emptySHomMap (by decide) _

private lemma twoSimplexMapFn_id (T : HomotopyTriangle C)
    (x : SimplicialThickening (ULift.{v} (Fin 3))) :
    eId SSet.{v} x ≫ twoSimplexMapFn T x.as.down x.as.down =
      eId SSet.{v} (twoSimplexObjFn T x.as.down) :=
  match x with
  | ⟨⟨0⟩⟩ => (comp_toUnit_assoc (eId SSet.{v} _) (eId SSet.{v} T.obj₀)).trans (Category.id_comp _)
  | ⟨⟨1⟩⟩ => (comp_toUnit_assoc (eId SSet.{v} _) (eId SSet.{v} T.obj₁)).trans (Category.id_comp _)
  | ⟨⟨2⟩⟩ => (comp_toUnit_assoc (eId SSet.{v} _) (eId SSet.{v} T.obj₂)).trans (Category.id_comp _)

private lemma map_comp_self_left (T : HomotopyTriangle C)
    (x z : SimplicialThickening (ULift.{v} (Fin 3))) :
    (twoSimplexMapFn T x.as.down x.as.down ⊗ₘ twoSimplexMapFn T x.as.down z.as.down) ≫
      eComp SSet.{v} _ _ _ = eComp SSet.{v} x x z ≫ twoSimplexMapFn T x.as.down z.as.down := by
  let l := (λ_ (x ⟶[SSet.{v}] z)).inv ≫ (eId SSet.{v} x ▷ (x ⟶[SSet.{v}] z))
  have : IsIso l := inferInstance
  rw [← cancel_epi l, show l ≫ eComp SSet.{v} x x z ≫ _ = _ by
      rw [Category.assoc, ← Category.assoc (eId SSet.{v} x ▷ _),
        ← Category.assoc (λ_ _).inv, e_id_comp, Category.id_comp],
    tensorHom_def, Category.assoc, ← Category.assoc (eId SSet.{v} x ▷ _),
    ← Category.assoc (eId SSet.{v} x ▷ _), ← comp_whiskerRight, twoSimplexMapFn_id T x,
    Category.assoc (eId SSet.{v} _ ▷ _), ← whisker_exchange_assoc,
    ← Category.assoc, ← leftUnitor_inv_naturality, Category.assoc, e_id_comp, Category.comp_id]

private lemma map_comp_self_right (T : HomotopyTriangle C)
    (x z : SimplicialThickening (ULift.{v} (Fin 3))) :
    (twoSimplexMapFn T x.as.down z.as.down ⊗ₘ twoSimplexMapFn T z.as.down z.as.down) ≫
      eComp SSet.{v} _ _ _ = eComp SSet.{v} x z z ≫ twoSimplexMapFn T x.as.down z.as.down := by
  let r := (ρ_ (x ⟶[SSet.{v}] z)).inv ≫ ((x ⟶[SSet.{v}] z) ◁ eId SSet.{v} z)
  have : IsIso r := inferInstance
  rw [← cancel_epi r, show r ≫ eComp SSet.{v} x z z ≫ _ = _ by
      rw [Category.assoc, ← Category.assoc (_ ◁ eId SSet.{v} z),
        ← Category.assoc (ρ_ _).inv, e_comp_id, Category.id_comp],
    tensorHom_def', Category.assoc, ← Category.assoc (_ ◁ eId SSet.{v} z),
    ← Category.assoc (_ ◁ eId SSet.{v} z), ← MonoidalCategory.whiskerLeft_comp,
    twoSimplexMapFn_id T z, Category.assoc (_ ◁ eId SSet.{v} _), whisker_exchange_assoc,
    ← Category.assoc, ← rightUnitor_inv_naturality, Category.assoc, e_comp_id, Category.comp_id]

private lemma vertex_comp_twoSimplexMapFn (T : HomotopyTriangle C) (i : Fin 2)
    (v : 𝟙_ SSet.{v} ⟶ (tObj.{v} (0 : Fin 3) ⟶[SSet.{v}] tObj 2)) {f : T.obj₀ ⟶ T.obj₂}
    (hδ : SSet.stdSimplex.δ i ≫ sHomZeroTwoIso.hom = toUnit Δ[0] ≫ v)
    (hf : (T.obj₀ ⟶[SSet.{v}] T.obj₂).δ i T.homotopy.edge = homEquiv' T.obj₀ T.obj₂ f) :
    v ≫ twoSimplexMapFn T 0 2 = eHomEquiv SSet.{v} f := by
  apply cancel_toUnit_stdSimplex_zero; rw [← Category.assoc, ← hδ]
  change (SSet.stdSimplex.δ i ≫ sHomZeroTwoIso.hom) ≫
    (sHomZeroTwoIso.inv ≫ SSet.yonedaEquiv.symm T.homotopy.edge) = _
  rw [Category.assoc, Iso.hom_inv_id_assoc, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, hf]
  exact SSet.yonedaEquiv.injective
    ((Equiv.apply_symm_apply _ _).trans (yonedaEquiv_toUnit_comp _).symm)

private noncomputable def twoSimplexOfTriangle (T : HomotopyTriangle C) :
    SimplicialNerve C _⦋2⦌ where
  obj x := twoSimplexObjFn T x.as.down
  map x y := twoSimplexMapFn T x.as.down y.as.down
  map_id := twoSimplexMapFn_id T
  map_comp x y z := by
    by_cases hxy_eq : x = y
    · subst hxy_eq; exact (map_comp_self_left T x z).symm
    by_cases hyz_eq : y = z
    · subst hyz_eq; exact (map_comp_self_right T x y).symm
    by_cases hxy : x.as ≤ y.as
    · by_cases hyz : y.as ≤ z.as
      · rcases x with ⟨⟨i⟩⟩; rcases y with ⟨⟨j⟩⟩; rcases z with ⟨⟨k⟩⟩; change Fin 3 at i j k
        have hij : i.val < j.val := lt_of_le_of_ne hxy fun h ↦ hxy_eq (congrArg tObj (Fin.ext h))
        have hjk : j.val < k.val := lt_of_le_of_ne hyz fun h ↦ hyz_eq (congrArg tObj (Fin.ext h))
        obtain ⟨rfl, rfl, rfl⟩ : i = 0 ∧ j = 1 ∧ k = 2 :=
          ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩
        have h₀₁ : (⟨0⟩ : ULift.{v} (Fin 3)) ≤ ⟨1⟩ := by decide
        have h₁₂ : (⟨1⟩ : ULift.{v} (Fin 3)) ≤ ⟨2⟩ := by decide
        let u : 𝟙_ SSet.{v} ⟶
            (tObj.{v} (0 : Fin 3) ⟶[SSet.{v}] tObj 1) ⊗ (tObj (1 : Fin 3) ⟶[SSet.{v}] tObj 2) :=
          (λ_ (𝟙_ SSet.{v})).inv ≫ (pathVertex h₀₁ ⊗ₘ pathVertex h₁₂)
        have : IsIso u := ⟨⟨toUnit _, toUnit_unique _ _, CartesianMonoidalCategory.hom_ext _ _
          (hom_ext_of_subsingleton _ _) (hom_ext_of_subsingleton _ _)⟩⟩
        rw [← cancel_epi u]
        have hr : u ≫ (twoSimplexMapFn T 0 1 ⊗ₘ twoSimplexMapFn T 1 2) ≫
            eComp SSet.{v} T.obj₀ T.obj₁ T.obj₂ = eHomEquiv SSet.{v} (T.hom₀₁ ≫ T.hom₁₂) := by
          dsimp only [u, twoSimplexMapFn]; rw [Category.assoc,
            ← Category.assoc (pathVertex h₀₁ ⊗ₘ _), tensorHom_comp_tensorHom, comp_toUnit_assoc,
            comp_toUnit_assoc, toUnit_unit, Category.id_comp, Category.id_comp, eHomEquiv_comp]
        have hl : u ≫ eComp SSet.{v} (tObj (0 : Fin 3)) (tObj 1) (tObj 2) ≫
            twoSimplexMapFn T 0 2 = eHomEquiv SSet.{v} (T.hom₀₁ ≫ T.hom₁₂) := by
          dsimp only [u]; rw [Category.assoc, ← Category.assoc (_ ⊗ₘ _),
            ← Category.assoc (λ_ _).inv, pathVertex_comp,
            vertex_comp_twoSimplexMapFn T 0 _ δ_zero_comp_sHomZeroTwoIso_hom T.homotopy.δ_zero]
        exact hl.trans hr.symm
      · ext n ⟨p, q⟩; exact absurd (SimplicialThickening.Path.le (q.obj 0)) hyz
    · ext n ⟨p, q⟩; exact absurd (SimplicialThickening.Path.le (p.obj 0)) hxy

variable (C) in
/-- Equivalence between `2`-simplices of `SimplicialNerve C` and `HomotopyTriangle C`. -/
noncomputable def twoSimplexEquiv : SimplicialNerve C _⦋2⦌ ≃ HomotopyTriangle C where
  toFun := twoSimplexToTriangle
  invFun := twoSimplexOfTriangle
  left_inv σ := by
    let σ' : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 3))) C := σ
    change twoSimplexOfTriangle (twoSimplexToTriangle σ') = σ'
    refine EnrichedFunctor.ext SSet.{v}
      (fun x ↦ match x with
        | ⟨⟨0⟩⟩ => rfl
        | ⟨⟨1⟩⟩ => rfl
        | ⟨⟨2⟩⟩ => rfl) fun x y ↦ ?_
    have diag (k : Fin 3) :
        toUnit (tObj.{v} k ⟶[SSet.{v}] tObj k) ≫ eId SSet.{v} (σ'.obj (tObj k)) =
          σ'.map (tObj k) (tObj k) := by
      rw [← σ'.map_id (tObj k), ← Category.assoc,
        hom_ext_of_subsingleton (toUnit _ ≫ eId SSet.{v} _) (𝟙 _), Category.id_comp]
    have off {i j : Fin 3} [Subsingleton (SimplicialThickening.Path (⟨i⟩ : ULift.{v} (Fin 3)) ⟨j⟩)]
        (h : (⟨i⟩ : ULift.{v} (Fin 3)) ≤ ⟨j⟩) : toUnit (tObj.{v} i ⟶[SSet.{v}] tObj j) ≫
          eHomEquiv SSet.{v} ((toFunctor σ').map (homOfLE h)) = σ'.map (tObj i) (tObj j) := by
      rw [eHomEquiv_toFunctor_map, ← Category.assoc,
        hom_ext_of_subsingleton (toUnit _ ≫ _) (𝟙 _), Category.id_comp]
    have strip {A B : SSet.{v}} (φ ψ : A ⟶ B) (h : φ = ψ) (heq : B = B) :
        φ ≫ eqToHom heq = ψ := by rw [eqToHom_refl, Category.comp_id, h]
    rcases x with ⟨⟨i⟩⟩; rcases y with ⟨⟨j⟩⟩; fin_cases i <;> fin_cases j
    · exact strip _ _ (diag 0) _
    · exact strip _ _ (off (by decide)) _
    · refine strip _ _ ?_ _; dsimp [twoSimplexOfTriangle, twoSimplexMapFn, twoSimplexToTriangle]
      rw [Equiv.symm_apply_apply, Iso.inv_hom_id_assoc]
    · ext n p; exact absurd (SimplicialThickening.Path.le (p.obj 0)) (by decide)
    · exact strip _ _ (diag 1) _
    · exact strip _ _ (off (by decide)) _
    · ext n p; exact absurd (SimplicialThickening.Path.le (p.obj 0)) (by decide)
    · ext n p; exact absurd (SimplicialThickening.Path.le (p.obj 0)) (by decide)
    · exact strip _ _ (diag 2) _
  right_inv T := by
    let F₂ : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 3))) C :=
      twoSimplexOfTriangle T
    have hhom {a b : ULift.{v} (Fin 3)} (hab : a ≤ b) {g : F₂.obj ⟨a⟩ ⟶ F₂.obj ⟨b⟩}
        (hg : F₂.map ⟨a⟩ ⟨b⟩ = toUnit _ ≫ eHomEquiv SSet.{v} g) :
        (toFunctor F₂).map (homOfLE hab) = g :=
      (eHomEquiv SSet.{v}).injective ((eHomEquiv_toFunctor_map F₂ (homOfLE hab)).trans
        ((congrArg _ hg).trans
          ((comp_toUnit_assoc _ _).trans (by rw [toUnit_unit, Category.id_comp]))))
    refine homotopyTriangle_ext rfl rfl rfl (heq_of_eq (hhom (by decide) rfl))
      (heq_of_eq (hhom (by decide) rfl)) (heq_of_eq ?_) (heq_of_eq ?_)
    · dsimp [twoSimplexToTriangle, twoSimplexOfTriangle]
      rw [vertex_comp_twoSimplexMapFn T 1 _ δ_one_comp_sHomZeroTwoIso_hom T.homotopy.δ_one,
        Equiv.symm_apply_apply]
    · dsimp [twoSimplexToTriangle, twoSimplexOfTriangle, twoSimplexMapFn]
      rw [Iso.hom_inv_id_assoc, Equiv.apply_symm_apply]

/-- Initial object component of `twoSimplexEquiv C σ`. -/
@[simp] lemma twoSimplexEquiv_obj₀ (σ : SimplicialNerve C _⦋2⦌) :
    (twoSimplexEquiv C σ).obj₀ = σ.obj ⟨⟨0⟩⟩ := (rfl)

/-- Middle object component of `twoSimplexEquiv C σ`. -/
@[simp] lemma twoSimplexEquiv_obj₁ (σ : SimplicialNerve C _⦋2⦌) :
    (twoSimplexEquiv C σ).obj₁ = σ.obj ⟨⟨1⟩⟩ := (rfl)

/-- Terminal object component of `twoSimplexEquiv C σ`. -/
@[simp] lemma twoSimplexEquiv_obj₂ (σ : SimplicialNerve C _⦋2⦌) :
    (twoSimplexEquiv C σ).obj₂ = σ.obj ⟨⟨2⟩⟩ := (rfl)

/-- Initial object of `(twoSimplexEquiv C).symm T`. -/
@[simp] lemma twoSimplexEquiv_symm_obj_zero (T : HomotopyTriangle C) :
    ((twoSimplexEquiv C).symm T).obj ⟨⟨0⟩⟩ = T.obj₀ := (rfl)

/-- Middle object of `(twoSimplexEquiv C).symm T`. -/
@[simp] lemma twoSimplexEquiv_symm_obj_one (T : HomotopyTriangle C) :
    ((twoSimplexEquiv C).symm T).obj ⟨⟨1⟩⟩ = T.obj₁ := (rfl)

/-- Terminal object of `(twoSimplexEquiv C).symm T`. -/
@[simp] lemma twoSimplexEquiv_symm_obj_two (T : HomotopyTriangle C) :
    ((twoSimplexEquiv C).symm T).obj ⟨⟨2⟩⟩ = T.obj₂ := (rfl)

private lemma oneSimplex_eq_edgeMk_edge
    (τ : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 2))) C)
    (f : τ.obj (tObj 0) ⟶ τ.obj (tObj 1))
    (hf : pathVertex (i := tObj.{v} (0 : Fin 2)) (j := tObj 1) (by decide) ≫
      τ.map (tObj 0) (tObj 1) = eHomEquiv SSet.{v} f) :
    (τ : SimplicialNerve C _⦋1⦌) = (edgeMk f).edge := by
  have (a b : ULift.{v} (Fin 2)) : Subsingleton (SimplicialThickening.Path a b) :=
    SimplicialThickening.Path.subsingleton_of_forall_not_lt fun k hk₁ hk₂ ↦ by
      have : a.down < k.down := hk₁; have : k.down < b.down := hk₂; omega
  let G' : ULift.{v} (Fin 2) ⥤ C :=
    (Monotone.functor (f := (ULift.down : ULift.{v} (Fin 2) → Fin 2)) fun _ _ h ↦ h) ⋙
      ComposableArrows.mk₁ f
  let e' : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 2))) C := (edgeMk f).edge
  have he' : e' = ofFunctor G' :=
    (edgeMk_edge f).trans (fromNerve_app_apply C (op ⦋1⦌) (ComposableArrows.mk₁ f))
  change τ = e'; apply (functorEquiv (J := ULift.{v} (Fin 2)) (C := C)).symm.injective
  rw [SimplicialThickening.functorEquiv_symm_apply, he',
    ← SimplicialThickening.functorEquiv_apply, Equiv.symm_apply_apply]
  refine CategoryTheory.Functor.ext
    (fun a ↦ match a with
      | ⟨0⟩ => rfl
      | ⟨1⟩ => rfl) fun a b g ↦ ?_
  rcases a with ⟨a⟩; rcases b with ⟨b⟩; fin_cases a <;> fin_cases b
  · obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _; exact ((toFunctor τ).map_id ⟨0⟩).trans (by simp)
  · rw [Subsingleton.elim g (homOfLE (by decide : (⟨0⟩ : ULift.{v} (Fin 2)) ≤ ⟨1⟩)),
      (eHomEquiv SSet.{v}).injective ((eHomEquiv_toFunctor_map τ _).trans hf)]
    exact ((Category.comp_id f).symm.trans (Category.id_comp _).symm)
  · exact absurd (leOfHom g) (by decide)
  · obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _; exact ((toFunctor τ).map_id ⟨1⟩).trans (by simp)

/-- The `2`-nd face (`d₂`) of `(twoSimplexEquiv C).symm T` is `edgeMk T.hom₀₁`. -/
theorem δ_two_twoSimplexEquiv_symm (T : HomotopyTriangle C) :
    (SimplicialNerve C).δ 2 ((twoSimplexEquiv C).symm T) = (edgeMk T.hom₀₁).edge :=
  oneSimplex_eq_edgeMk_edge ((SimplicialNerve C).δ 2 (twoSimplexOfTriangle T)) T.hom₀₁
    ((Category.assoc _ ((SimplicialThickening.functor
      (SimplexCategory.δ (2 : Fin 3)).toOrderHom.uliftMap).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩) _).symm.trans
      ((comp_toUnit_assoc _ (eHomEquiv SSet.{v} T.hom₀₁)).trans
        (by rw [toUnit_unit, Category.id_comp]; rfl)))

/-- The `0`-th face (`d₀`) of `(twoSimplexEquiv C).symm T` is `edgeMk T.hom₁₂`. -/
theorem δ_zero_twoSimplexEquiv_symm (T : HomotopyTriangle C) :
    (SimplicialNerve C).δ 0 ((twoSimplexEquiv C).symm T) = (edgeMk T.hom₁₂).edge :=
  oneSimplex_eq_edgeMk_edge ((SimplicialNerve C).δ 0 (twoSimplexOfTriangle T)) T.hom₁₂
    ((Category.assoc _ ((SimplicialThickening.functor
      (SimplexCategory.δ (0 : Fin 3)).toOrderHom.uliftMap).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩) _).symm.trans
      ((comp_toUnit_assoc _ (eHomEquiv SSet.{v} T.hom₁₂)).trans
        (by rw [toUnit_unit, Category.id_comp]; rfl)))

/-- The `1`-st face (`d₁`) of `(twoSimplexEquiv C).symm T` is `edgeMk T.hom₀₂`. -/
theorem δ_one_twoSimplexEquiv_symm (T : HomotopyTriangle C) :
    (SimplicialNerve C).δ 1 ((twoSimplexEquiv C).symm T) = (edgeMk T.hom₀₂).edge :=
  oneSimplex_eq_edgeMk_edge ((SimplicialNerve C).δ 1 (twoSimplexOfTriangle T)) T.hom₀₂
    ((Category.assoc _ ((SimplicialThickening.functor
      (SimplexCategory.δ (1 : Fin 3)).toOrderHom.uliftMap).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩) _).symm.trans
      ((congrArg (· ≫ twoSimplexMapFn T 0 2) pathVertex_comp_coface_one).trans
        (vertex_comp_twoSimplexMapFn T 1 _ δ_one_comp_sHomZeroTwoIso_hom T.homotopy.δ_one)))

/-- Strict composable pairs `ComposableArrows.mk₂ f₀₁ f₁₂` map under `fromNerve C` and
`twoSimplexEquiv C` to `(f₀₁, f₁₂, f₀₁ ≫ f₁₂, Homotopy.refl (f₀₁ ≫ f₁₂))`. -/
@[simp] theorem twoSimplexEquiv_fromNerve_mk₂ {X₀ X₁ X₂ : C} (f₀₁ : X₀ ⟶ X₁) (f₁₂ : X₁ ⟶ X₂) :
    twoSimplexEquiv C ((fromNerve C).app (op ⦋2⦌) (ComposableArrows.mk₂ f₀₁ f₁₂)) =
      ⟨X₀, X₁, X₂, f₀₁, f₁₂, f₀₁ ≫ f₁₂, Homotopy.refl (f₀₁ ≫ f₁₂)⟩ := by
  let G₂ : ULift.{v} (Fin 3) ⥤ C :=
    (Monotone.functor (f := (ULift.down : ULift.{v} (Fin 3) → Fin 3)) fun _ _ h ↦ h) ⋙
      ComposableArrows.mk₂ f₀₁ f₁₂
  let σ₂ : SimplicialNerve C _⦋2⦌ := ofFunctor G₂
  rw [(fromNerve_app_apply C (op ⦋2⦌) (ComposableArrows.mk₂ f₀₁ f₁₂) : _ = σ₂)]
  change twoSimplexToTriangle σ₂ = _
  have hmap {a b : ULift.{v} (Fin 3)} (hab : a ≤ b) :
      (toFunctor (ofFunctor G₂)).map (homOfLE hab) = G₂.map (homOfLE hab) :=
    (eHomEquiv SSet.{v}).injective <|
      (eHomEquiv_toFunctor_map (ofFunctor G₂) (homOfLE hab)).trans <|
        (congrArg _ (ofFunctor_map_eq G₂ hab)).trans <| (comp_toUnit_assoc _ _).trans
          (by rw [toUnit_unit, Category.id_comp])
  refine homotopyTriangle_ext rfl rfl rfl (heq_of_eq (hmap (by decide)))
    (heq_of_eq (hmap (by decide))) (heq_of_eq ?_) (heq_of_eq ?_)
  · dsimp [twoSimplexToTriangle, σ₂]; rw [ofFunctor_map_eq G₂ (by decide), comp_toUnit_assoc,
      toUnit_unit, Category.id_comp, Equiv.symm_apply_apply]
    exact (ComposableArrows.mk₂ f₀₁ f₁₂).map'_comp 0 1 2
  · dsimp [twoSimplexToTriangle, σ₂]
    rw [ofFunctor_map_eq G₂ (by decide), comp_toUnit_assoc, SSet.yonedaEquiv_comp]
    change (eHomEquiv SSet.{v} (G₂.map (homOfLE (by decide)))).app (op ⦋1⦌) PUnit.unit = _
    rw [show G₂.map (homOfLE (by decide : (⟨0⟩ : ULift.{v} (Fin 3)) ≤ ⟨2⟩)) = f₀₁ ≫ f₁₂ from
      (ComposableArrows.mk₂ f₀₁ f₁₂).map'_comp 0 1 2]
    exact SSet.σ_naturality_apply (eHomEquiv SSet.{v} (f₀₁ ≫ f₁₂)) (n := 0) 0
      (PUnit.unit : (𝟙_ SSet.{v}) _⦋0⦌)

private lemma triangle_eq_of_faces {X₀ X₁ X₂ : C} {f₀₁ : X₀ ⟶ X₁} {f₁₂ : X₁ ⟶ X₂} {f₀₂ : X₀ ⟶ X₂}
    (T : HomotopyTriangle C) (hd₂ : (edgeMk T.hom₀₁).edge = (edgeMk f₀₁).edge)
    (hd₀ : (edgeMk T.hom₁₂).edge = (edgeMk f₁₂).edge)
    (hd₁ : (edgeMk T.hom₀₂).edge = (edgeMk f₀₂).edge) :
    ∃ H : Homotopy f₀₂ (f₀₁ ≫ f₁₂), T = ⟨X₀, X₁, X₂, f₀₁, f₁₂, f₀₂, H⟩ := by
  have hz {A B : C} (g : A ⟶ B) : (edgeMk g).edge.obj ⟨⟨0⟩⟩ = A := by
    rw [edgeMk_edge, fromNerve_app_apply C (op ⦋1⦌) (ComposableArrows.mk₁ g)]; rfl
  have ho {A B : C} (g : A ⟶ B) : (edgeMk g).edge.obj ⟨⟨1⟩⟩ = B := by
    rw [edgeMk_edge, fromNerve_app_apply C (op ⦋1⦌) (ComposableArrows.mk₁ g)]; rfl
  have hobj₀ := (hz T.hom₀₁).symm.trans ((congrArg (·.obj ⟨⟨0⟩⟩) hd₂).trans (hz f₀₁))
  have hobj₁ := (ho T.hom₀₁).symm.trans ((congrArg (·.obj ⟨⟨1⟩⟩) hd₂).trans (ho f₀₁))
  have hobj₂ := (ho T.hom₁₂).symm.trans ((congrArg (·.obj ⟨⟨1⟩⟩) hd₀).trans (ho f₁₂))
  rcases T with ⟨o₀, o₁, o₂, g₀₁, g₁₂, g₀₂, Hg⟩
  dsimp at hobj₀ hobj₁ hobj₂ hd₂ hd₀ hd₁; subst hobj₀ hobj₁ hobj₂
  obtain rfl := edgeMk_injective (SSet.Edge.ext hd₂)
  obtain rfl := edgeMk_injective (SSet.Edge.ext hd₀)
  obtain rfl := edgeMk_injective (SSet.Edge.ext hd₁); exact ⟨Hg, rfl⟩

private lemma compStruct_exists_homotopy {X₀ X₁ X₂ : C} {f₀₁ : X₀ ⟶ X₁} {f₁₂ : X₁ ⟶ X₂}
    {f₀₂ : X₀ ⟶ X₂} (c : SSet.Edge.CompStruct (edgeMk f₀₁) (edgeMk f₁₂) (edgeMk f₀₂)) :
    ∃ H : Homotopy f₀₂ (f₀₁ ≫ f₁₂),
      twoSimplexEquiv C c.simplex = ⟨X₀, X₁, X₂, f₀₁, f₁₂, f₀₂, H⟩ := by
  have hδ (j : Fin 3) := congrArg ((SimplicialNerve C).δ j)
    ((twoSimplexEquiv C).symm_apply_apply c.simplex)
  exact triangle_eq_of_faces _ ((δ_two_twoSimplexEquiv_symm _).symm.trans ((hδ 2).trans c.d₂))
    ((δ_zero_twoSimplexEquiv_symm _).symm.trans ((hδ 0).trans c.d₀))
    ((δ_one_twoSimplexEquiv_symm _).symm.trans ((hδ 1).trans c.d₁))

/-- Fixed-boundary equivalence between `SSet.Edge.CompStruct (edgeMk f₀₁) (edgeMk f₁₂) (edgeMk f₀₂)`
in `SimplicialNerve C` and `Homotopy f₀₂ (f₀₁ ≫ f₁₂)`. -/
noncomputable def compStructEquivHomotopy {X₀ X₁ X₂ : C}
    (f₀₁ : X₀ ⟶ X₁) (f₁₂ : X₁ ⟶ X₂) (f₀₂ : X₀ ⟶ X₂) :
    SSet.Edge.CompStruct (edgeMk f₀₁) (edgeMk f₁₂) (edgeMk f₀₂) ≃ Homotopy f₀₂ (f₀₁ ≫ f₁₂) where
  toFun c := (compStruct_exists_homotopy c).choose
  invFun H := SSet.Edge.CompStruct.mk ((twoSimplexEquiv C).symm ⟨X₀, X₁, X₂, f₀₁, f₁₂, f₀₂, H⟩)
    (δ_two_twoSimplexEquiv_symm _) (δ_zero_twoSimplexEquiv_symm _) (δ_one_twoSimplexEquiv_symm _)
  left_inv c := by
    ext; change (twoSimplexEquiv C).symm ⟨X₀, X₁, X₂, f₀₁, f₁₂, f₀₂, _⟩ = c.simplex
    rw [← (compStruct_exists_homotopy c).choose_spec, Equiv.symm_apply_apply]
  right_inv H := by
    let c := SSet.Edge.CompStruct.mk ((twoSimplexEquiv C).symm ⟨X₀, X₁, X₂, f₀₁, f₁₂, f₀₂, H⟩)
      (δ_two_twoSimplexEquiv_symm _) (δ_zero_twoSimplexEquiv_symm _) (δ_one_twoSimplexEquiv_symm _)
    have heq := ((twoSimplexEquiv C).apply_symm_apply ⟨X₀, X₁, X₂, f₀₁, f₁₂, f₀₂, H⟩).symm.trans
      (compStruct_exists_homotopy c).choose_spec
    exact eq_of_heq (HomotopyTriangle.mk.inj heq).2.2.2.2.2.2.symm

/-- Underlying `2`-simplex of `(compStructEquivHomotopy f₀₁ f₁₂ f₀₂).symm H`. -/
@[simp] lemma compStructEquivHomotopy_symm_simplex {X₀ X₁ X₂ : C}
    (f₀₁ : X₀ ⟶ X₁) (f₁₂ : X₁ ⟶ X₂) (f₀₂ : X₀ ⟶ X₂) (H : Homotopy f₀₂ (f₀₁ ≫ f₁₂)) :
    ((compStructEquivHomotopy f₀₁ f₁₂ f₀₂).symm H).simplex =
      (twoSimplexEquiv C).symm ⟨X₀, X₁, X₂, f₀₁, f₁₂, f₀₂, H⟩ := (rfl)

/-- Existence of a `CompStruct` witness on `edgeMk` edges is equivalent to existence of an
elementary simplicial homotopy `Homotopy f₀₂ (f₀₁ ≫ f₁₂)`. -/
lemma nonempty_compStruct_edgeMk_iff {X₀ X₁ X₂ : C}
    (f₀₁ : X₀ ⟶ X₁) (f₁₂ : X₁ ⟶ X₂) (f₀₂ : X₀ ⟶ X₂) :
    Nonempty (SSet.Edge.CompStruct (edgeMk f₀₁) (edgeMk f₁₂) (edgeMk f₀₂)) ↔
      Nonempty (Homotopy f₀₂ (f₀₁ ≫ f₁₂)) :=
  (compStructEquivHomotopy f₀₁ f₁₂ f₀₂).nonempty_congr

/-- Any homotopy `Homotopy f₀ (f₁ ≫ 𝟙 Y)` between distinct morphisms `f₀ ≠ f₁` yields a `2`-simplex
of `SimplicialNerve C` outside `Set.range ((fromNerve C).app (op ⦋2⦌))`. -/
theorem twoSimplexEquiv_symm_notMem_range_fromNerve {X Y : C} {f₀ f₁ : X ⟶ Y}
    (H : Homotopy f₀ (f₁ ≫ 𝟙 Y)) (hne : f₀ ≠ f₁) :
    (twoSimplexEquiv C).symm ⟨X, Y, Y, f₁, 𝟙 Y, f₀, H⟩ ∉
      Set.range ((fromNerve C).app (op ⦋2⦌)) := by
  rintro ⟨G, hG⟩; obtain ⟨X₀, X₁, X₂, g₀₁, g₁₂, rfl⟩ := ComposableArrows.mk₂_surjective G
  have hT := (twoSimplexEquiv_fromNerve_mk₂ g₀₁ g₁₂).symm.trans
    ((congrArg (twoSimplexEquiv C) hG).trans ((twoSimplexEquiv C).apply_symm_apply _))
  rcases HomotopyTriangle.mk.inj hT with ⟨rfl, rfl, rfl, hg₀₁, hg₁₂, hg₀₂, -⟩
  obtain rfl := eq_of_heq hg₀₁; obtain rfl := eq_of_heq hg₁₂
  exact hne (by simpa using (eq_of_heq hg₀₂).symm)
end TwoSimplices

/-! ### 3. Unconditional comparison of homotopy categories -/
section HomotopyCategoryComparison
universe v u
open SimplicialCategory TauCeti
private lemma homMk_eq_conj_eqToHom.{w} {S : SSet.{w}} {x₀ x₁ y₀ y₁ : S _⦋0⦌}
    (e : S.Edge x₀ x₁) (e' : S.Edge y₀ y₁)
    (h₀ : x₀ = y₀) (h₁ : x₁ = y₁) (he : e.edge = e'.edge) :
    SSet.HomotopyCategory.homMk e =
      eqToHom (congrArg SSet.HomotopyCategory.mk h₀) ≫ SSet.HomotopyCategory.homMk e' ≫
        eqToHom (congrArg SSet.HomotopyCategory.mk h₁).symm := by
  subst h₀ h₁; obtain rfl : e = e' := SSet.Edge.ext he; simp
section SingleCategory
variable (C : Type u) [Category.{v} C] [SimplicialCategory C]
/-- Canonical ordinary functor `C ⥤ (SimplicialNerve C).HomotopyCategory`. -/
@[expose, implicit_reducible]
noncomputable def toNerveHomotopyCategoryFunctor : C ⥤ (SimplicialNerve C).HomotopyCategory where
  obj X := .mk ((vertexEquiv C).symm X)
  map f := SSet.HomotopyCategory.homMk (edgeMk f)
  map_id X := by rw [edgeMk_id, SSet.HomotopyCategory.homMk_id]
  map_comp f g := (SSet.HomotopyCategory.homMk_comp_homMk
    ((compStructEquivHomotopy f g (f ≫ g)).symm (Homotopy.refl (f ≫ g)))).symm

variable {C} in
/-- Simplicially homotopic morphisms map to equal arrows under `toNerveHomotopyCategoryFunctor`. -/
lemma toNerveHomotopyCategoryFunctor_map_eq_of_homotopy {X Y : C} {f g : X ⟶ Y} (H : Homotopy f g) :
    (toNerveHomotopyCategoryFunctor C).map f = (toNerveHomotopyCategoryFunctor C).map g := by
  let H' : Homotopy f (g ≫ 𝟙 Y) :=
    SSet.Edge.mk H.edge H.δ_one (by rw [Category.comp_id]; exact H.δ_zero)
  have hc := SSet.HomotopyCategory.homMk_comp_homMk ((compStructEquivHomotopy g (𝟙 Y) f).symm H')
  rw [edgeMk_id, SSet.HomotopyCategory.homMk_id, Category.comp_id] at hc; exact hc.symm

/-- Canonical comparison functor from `SimplicialHomotopyCategory C` to
`(SimplicialNerve C).HomotopyCategory`. -/
@[expose, implicit_reducible]
noncomputable def toNerveHomotopyCategory :
    SimplicialHomotopyCategory C ⥤ (SimplicialNerve C).HomotopyCategory :=
  SimplicialHomotopyCategory.lift (toNerveHomotopyCategoryFunctor C)
    fun _ _ _ _ H ↦ toNerveHomotopyCategoryFunctor_map_eq_of_homotopy H

/-- Canonical inverse functor `(SimplicialNerve C).HomotopyCategory ⥤
SimplicialHomotopyCategory C`. -/
@[expose, implicit_reducible]
noncomputable def fromNerveHomotopyCategory :
    (SimplicialNerve C).HomotopyCategory ⥤ SimplicialHomotopyCategory C :=
  SSet.Truncated.HomotopyCategory.lift (V := (SSet.truncation 2).obj (SimplicialNerve C))
    (fun v ↦ (toHomotopyCategory C).obj (vertexEquiv C v))
    (fun e ↦ (toHomotopyCategory C).map (edgeHomEquiv (SSet.Edge.ofTruncated e)))
    (fun v ↦ by
      change (toHomotopyCategory C).map (edgeHomEquiv (SSet.Edge.id v)) = _
      rw [edgeHomEquiv_id, Functor.map_id])
    (fun {v₀ v₁ v₂ e₀₁ e₁₂ e₀₂} h ↦ by
      let e₀₁' : (SimplicialNerve C).Edge v₀ v₁ := SSet.Edge.ofTruncated e₀₁
      let e₁₂' : (SimplicialNerve C).Edge v₁ v₂ := SSet.Edge.ofTruncated e₁₂
      let e₀₂' : (SimplicialNerve C).Edge v₀ v₂ := SSet.Edge.ofTruncated e₀₂
      let c : SSet.Edge.CompStruct e₀₁' e₁₂' e₀₂' := SSet.Edge.CompStruct.ofTruncated h
      have he {a b} (x : (SimplicialNerve C).Edge a b) : x.edge = (edgeMk (edgeHomEquiv x)).edge :=
        by rw [edgeMk_edge, edgeMk_edgeHomEquiv_edge]
      have H := compStructEquivHomotopy _ _ _ (c.ofEq (he _) (he _) (he _))
      exact ((toHomotopyCategory C).map_comp _ _).symm.trans H.toHomotopyCategory_map_eq.symm)
section ApplyLemmas
variable {C}
/-- Object action of `toNerveHomotopyCategory C` on `.of X`. -/
@[simp] lemma toNerveHomotopyCategory_obj_of (X : C) :
    (toNerveHomotopyCategory C).obj (.of X) = .mk ((vertexEquiv C).symm X) := (rfl)

/-- Action of `toNerveHomotopyCategory C` on morphisms represented by `homMk u`. -/
@[simp] lemma toNerveHomotopyCategory_map_homMk {X Y : C} (u : (X ⟶[SSet.{v}] Y) _⦋0⦌) :
    (toNerveHomotopyCategory C).map (SimplicialHomotopyCategory.homMk u) =
      SSet.HomotopyCategory.homMk (edgeMk ((homEquiv' X Y).symm u)) :=
  SimplicialHomotopyCategory.lift_map_homMk _ _ u

/-- `toNerveHomotopyCategory C` sends `(toHomotopyCategory C).map f` to `homMk (edgeMk f)`. -/
theorem toNerveHomotopyCategory_map_toHomotopyCategory_map {X Y : C} (f : X ⟶ Y) :
    (toNerveHomotopyCategory C).map ((toHomotopyCategory C).map f) =
      SSet.HomotopyCategory.homMk (edgeMk f) :=
  SimplicialHomotopyCategory.lift_map_toHomotopyCategory_map _ _ f

/-- Object action of `fromNerveHomotopyCategory C` on `.mk v`. -/
@[simp] lemma fromNerveHomotopyCategory_obj_mk (v : SimplicialNerve C _⦋0⦌) :
    (fromNerveHomotopyCategory C).obj (.mk v) = .of (vertexEquiv C v) := (rfl)

/-- Action of `fromNerveHomotopyCategory C` on morphisms represented by `homMk e`. -/
@[simp] lemma fromNerveHomotopyCategory_map_homMk {v₀ v₁ : SimplicialNerve C _⦋0⦌}
    (e : (SimplicialNerve C).Edge v₀ v₁) :
    (fromNerveHomotopyCategory C).map (SSet.HomotopyCategory.homMk e) =
      (toHomotopyCategory C).map (edgeHomEquiv e) :=
  SSet.Truncated.HomotopyCategory.lift_map_homMk _ _ _ _ e.toTruncated

private lemma edgeHomEquiv_eq_conj_eqToHom {v₀ v₁ : SimplicialNerve C _⦋0⦌} {X Y : C}
    (e : (SimplicialNerve C).Edge v₀ v₁) (f : X ⟶ Y)
    (h₀ : vertexEquiv C v₀ = X) (h₁ : vertexEquiv C v₁ = Y) (he : e.edge = (edgeMk f).edge) :
    edgeHomEquiv e = eqToHom h₀ ≫ f ≫ eqToHom h₁.symm := by
  subst h₀ h₁; apply edgeHomEquiv.symm.injective; ext
  rw [edgeHomEquiv.symm_apply_apply, edgeHomEquiv_symm_edge, ← edgeMk_edge, he]; simp
end ApplyLemmas
/-- Precomposing `toNerveHomotopyCategory C` with `toHomotopyCategory C` recovers
`toNerveHomotopyCategoryFunctor C`. -/
@[simp] lemma toHomotopyCategory_comp_toNerveHomotopyCategory :
    toHomotopyCategory C ⋙ toNerveHomotopyCategory C = toNerveHomotopyCategoryFunctor C :=
  SimplicialHomotopyCategory.toHomotopyCategory_comp_lift _ _

/-- `toNerveHomotopyCategory C` followed by `fromNerveHomotopyCategory C` is strictly `𝟭 _`. -/
@[simp] theorem toNerveHomotopyCategory_comp_fromNerveHomotopyCategory :
    toNerveHomotopyCategory C ⋙ fromNerveHomotopyCategory C =
      𝟭 (SimplicialHomotopyCategory C) := by
  apply SimplicialHomotopyCategory.toHomotopyCategory_comp_injective
  refine CategoryTheory.Functor.ext
    (fun X ↦ congrArg SimplicialHomotopyCategory.of ((vertexEquiv C).apply_symm_apply X))
    fun X Y f ↦ (congrArg (fromNerveHomotopyCategory C).map
      (toNerveHomotopyCategory_map_toHomotopyCategory_map f)).trans
      ((fromNerveHomotopyCategory_map_homMk (edgeMk f)).trans ?_)
  rw [edgeHomEquiv_eq_conj_eqToHom (edgeMk f) f ((vertexEquiv C).apply_symm_apply X)
    ((vertexEquiv C).apply_symm_apply Y) rfl, Functor.map_comp, Functor.map_comp,
    eqToHom_map, eqToHom_map]; rfl

/-- `fromNerveHomotopyCategory C` followed by `toNerveHomotopyCategory C` is strictly `𝟭 _`. -/
@[simp] theorem fromNerveHomotopyCategory_comp_toNerveHomotopyCategory :
    fromNerveHomotopyCategory C ⋙ toNerveHomotopyCategory C =
      𝟭 (SimplicialNerve C).HomotopyCategory := by
  refine SSet.Truncated.HomotopyCategory.functor_ext
    (fun v ↦ congrArg SSet.HomotopyCategory.mk ((vertexEquiv C).symm_apply_apply v))
    fun v₀ v₁ e ↦ ?_
  let e' : (SimplicialNerve C).Edge v₀ v₁ := SSet.Edge.ofTruncated e
  exact (congrArg (toNerveHomotopyCategory C).map (fromNerveHomotopyCategory_map_homMk e')).trans
    ((toNerveHomotopyCategory_map_toHomotopyCategory_map (edgeHomEquiv e')).trans
      (homMk_eq_conj_eqToHom (edgeMk (edgeHomEquiv e')) e' ((vertexEquiv C).symm_apply_apply v₀)
        ((vertexEquiv C).symm_apply_apply v₁) (by rw [edgeMk_edge, edgeMk_edgeHomEquiv_edge])))

/-- Equivalence between `SimplicialHomotopyCategory C` and
`(SimplicialNerve C).HomotopyCategory`. -/
noncomputable def homotopyCategoryEquivalence :
    SimplicialHomotopyCategory C ≌ (SimplicialNerve C).HomotopyCategory where
  functor := toNerveHomotopyCategory C
  inverse := fromNerveHomotopyCategory C
  unitIso := eqToIso (toNerveHomotopyCategory_comp_fromNerveHomotopyCategory C).symm
  counitIso := eqToIso (fromNerveHomotopyCategory_comp_toNerveHomotopyCategory C)
  functor_unitIso_comp _ := by simp [eqToHom_map]

/-- Forward functor of `homotopyCategoryEquivalence C`. -/
@[simp] lemma homotopyCategoryEquivalence_functor :
    (homotopyCategoryEquivalence C).functor = toNerveHomotopyCategory C := (rfl)

/-- Inverse functor of `homotopyCategoryEquivalence C`. -/
@[simp] lemma homotopyCategoryEquivalence_inverse :
    (homotopyCategoryEquivalence C).inverse = fromNerveHomotopyCategory C := (rfl)

/-- `toNerveHomotopyCategory C` is an equivalence of categories. -/
instance isEquivalence_toNerveHomotopyCategory : (toNerveHomotopyCategory C).IsEquivalence :=
  (homotopyCategoryEquivalence C).isEquivalence_functor

/-- `fromNerveHomotopyCategory C` is an equivalence of categories. -/
instance isEquivalence_fromNerveHomotopyCategory : (fromNerveHomotopyCategory C).IsEquivalence :=
  (homotopyCategoryEquivalence C).isEquivalence_inverse
end SingleCategory
/-- Isomorphism `Cat.of (SimplicialHomotopyCategory C) ≅ SSet.hoFunctor.obj (SimplicialNerve C)`
for small `C : Type v`. -/
noncomputable def hoFunctorObjIso (C : Type v) [Category.{v} C] [SimplicialCategory C] :
    Cat.of (SimplicialHomotopyCategory C) ≅ SSet.hoFunctor.obj (SimplicialNerve C) where
  hom := (toNerveHomotopyCategory C).toCatHom
  inv := (fromNerveHomotopyCategory C).toCatHom
  hom_inv_id := by ext1; exact toNerveHomotopyCategory_comp_fromNerveHomotopyCategory C
  inv_hom_id := by ext1; exact fromNerveHomotopyCategory_comp_toNerveHomotopyCategory C

/-- Forward morphism of `hoFunctorObjIso C`. -/
@[simp] lemma hoFunctorObjIso_hom (C : Type v) [Category.{v} C] [SimplicialCategory C] :
    (hoFunctorObjIso C).hom = (toNerveHomotopyCategory C).toCatHom := (rfl)

/-- Inverse morphism of `hoFunctorObjIso C`. -/
@[simp] lemma hoFunctorObjIso_inv (C : Type v) [Category.{v} C] [SimplicialCategory C] :
    (hoFunctorObjIso C).inv = (fromNerveHomotopyCategory C).toCatHom := (rfl)
section Naturality
variable {C D : Type u} [Category.{v} C] [SimplicialCategory C]
  [Category.{v} D] [SimplicialCategory D]
/-- Naturality of `toNerveHomotopyCategory` with respect to simplicially enriched functors `F`. -/
theorem toNerveHomotopyCategory_naturality (F : EnrichedFunctor SSet.{v} C D) :
    toNerveHomotopyCategory C ⋙ SSet.mapHomotopyCategory (simplicialNerveMap F) =
      F.mapHomotopyCategory ⋙ toNerveHomotopyCategory D := by
  apply SimplicialHomotopyCategory.toHomotopyCategory_comp_injective
  rw [← Functor.assoc, ← Functor.assoc (toHomotopyCategory C),
    ← toFunctor_comp_toHomotopyCategory F, Functor.assoc]
  refine CategoryTheory.Functor.ext
    (fun X ↦ congrArg SSet.HomotopyCategory.mk (simplicialNerveMap_app_zero_vertexEquiv_symm F X))
    fun X Y f ↦ (congrArg (SSet.mapHomotopyCategory (simplicialNerveMap F)).map
      (toNerveHomotopyCategory_map_toHomotopyCategory_map f)).trans <|
      (SSet.mapHomotopyCategory_map_homMk (simplicialNerveMap F) (edgeMk f)).trans <|
        (homMk_eq_conj_eqToHom ((edgeMk f).map (simplicialNerveMap F)) (edgeMk (F.toFunctor.map f))
          (simplicialNerveMap_app_zero_vertexEquiv_symm F X)
          (simplicialNerveMap_app_zero_vertexEquiv_symm F Y)
          (by rw [SSet.Edge.map_edge, edgeMk_edge, edgeMk_edge,
            simplicialNerveMap_app_one_fromNerve])).trans
          (congrArg (fun φ ↦ eqToHom _ ≫ φ ≫ eqToHom _)
            (toNerveHomotopyCategory_map_toHomotopyCategory_map (F.toFunctor.map f)).symm)

/-- Naturality of `fromNerveHomotopyCategory` with respect to simplicially enriched functors `F`. -/
theorem fromNerveHomotopyCategory_naturality (F : EnrichedFunctor SSet.{v} C D) :
    SSet.mapHomotopyCategory (simplicialNerveMap F) ⋙ fromNerveHomotopyCategory D =
      fromNerveHomotopyCategory C ⋙ F.mapHomotopyCategory := by
  rw [← Functor.id_comp (SSet.mapHomotopyCategory (simplicialNerveMap F) ⋙ _),
    ← fromNerveHomotopyCategory_comp_toNerveHomotopyCategory C, Functor.assoc,
    ← Functor.assoc (toNerveHomotopyCategory C), toNerveHomotopyCategory_naturality F,
    Functor.assoc, toNerveHomotopyCategory_comp_fromNerveHomotopyCategory D, Functor.comp_id]
end Naturality
end HomotopyCategoryComparison

/-! ### 4. Quasicategorical equivalences in the simplicial nerve of a locally Kan category -/
section QuasicategoryEquivalences
universe v u
open SimplicialCategory
variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
/-- Unconditionally, `homMk (edgeMk f)` is an isomorphism in `(SimplicialNerve C).HomotopyCategory`
if and only if `(toHomotopyCategory C).map f` is an isomorphism. -/
theorem isIso_homotopyCategory_homMk_edgeMk_iff {X Y : C} (f : X ⟶ Y) :
    IsIso (SSet.HomotopyCategory.homMk (edgeMk f)) ↔ IsIso ((toHomotopyCategory C).map f) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' : IsIso ((toNerveHomotopyCategory C).map ((toHomotopyCategory C).map f)) := by
      rwa [toNerveHomotopyCategory_map_toHomotopyCategory_map]
    exact @isIso_of_reflects_iso _ _ _ _ _ _
      ((toHomotopyCategory C).map f) (toNerveHomotopyCategory C) h' inferInstance
  · rw [← toNerveHomotopyCategory_map_toHomotopyCategory_map f]
    exact (toNerveHomotopyCategory C).map_isIso ((toHomotopyCategory C).map f)

variable (C) in
/-- For any locally Kan simplicial category `C`, `SimplicialNerve C` is a quasicategory. -/
theorem quasicategory_of_isLocallyKan [IsLocallyKan C] : SSet.Quasicategory (SimplicialNerve C) :=
  inferInstance

/-- In locally Kan `C`, `(edgeMk f).IsEquivalence ↔ IsIso ((toHomotopyCategory C).map f)`. -/
theorem edgeMk_isEquivalence_iff_isIso_toHomotopyCategory_map [IsLocallyKan C] {X Y : C}
    (f : X ⟶ Y) : (edgeMk f).IsEquivalence ↔ IsIso ((toHomotopyCategory C).map f) :=
  (SSet.Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk (edgeMk f)).trans
    (isIso_homotopyCategory_homMk_edgeMk_iff f)

/-- In locally Kan `C`, `(edgeMk f).IsEquivalence ↔ IsHomotopyEquiv f`. -/
@[simp, grind =] theorem edgeMk_isEquivalence_iff [IsLocallyKan C] {X Y : C} (f : X ⟶ Y) :
    (edgeMk f).IsEquivalence ↔ IsHomotopyEquiv f :=
  (edgeMk_isEquivalence_iff_isIso_toHomotopyCategory_map f).trans
    (isIso_toHomotopyCategory_map_iff_isHomotopyEquiv f)

/-- Arbitrary-vertex version of `edgeMk_isEquivalence_iff`. -/
theorem edge_isEquivalence_iff [IsLocallyKan C] {v₀ v₁ : SimplicialNerve C _⦋0⦌}
    (e : (SimplicialNerve C).Edge v₀ v₁) : e.IsEquivalence ↔ IsHomotopyEquiv (edgeHomEquiv e) := by
  rw [← edgeMk_isEquivalence_iff]
  exact SSet.Edge.isEquivalence_iff_of_edge_eq (by rw [edgeMk_edge, edgeMk_edgeHomEquiv_edge])

/-- Three-way `List.TFAE` characterization of quasicategorical equivalences in `SimplicialNerve C`
for a locally Kan simplicial category `C`. -/
theorem edgeMk_isEquivalence_tfae [IsLocallyKan C] {X Y : C} (f : X ⟶ Y) :
    List.TFAE [ (edgeMk f).IsEquivalence, IsIso ((toHomotopyCategory C).map f),
      IsHomotopyEquiv f ] := by
  rw [edgeMk_isEquivalence_iff f, isIso_toHomotopyCategory_map_iff_isHomotopyEquiv f]
  intro a ha b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> exact Iff.rfl
section Witnesses
open scoped TopCat.Simplicial
/-- `TopCat.{u}` is nontrivial: `TopCat.of PEmpty` and `TopCat.of PUnit` are distinct. -/
instance instNontrivialTopCat : Nontrivial TopCat.{u} where
  exists_pair_ne := ⟨TopCat.of PEmpty.{u + 1}, TopCat.of PUnit.{u + 1}, fun h ↦
    PEmpty.elim (cast (congrArg TopCat.carrier h).symm PUnit.unit)⟩

/-- Genuine homotopy-coherent `2`-simplex witness on `[Nontrivial]` locally Kan `TopCat.{0}`. -/
theorem exists_twoSimplex_notMem_range_fromNerve_topCat :
    Nontrivial TopCat.{0} ∧ IsLocallyKan TopCat.{0} ∧
      ∃ σ : SimplicialNerve TopCat.{0} _⦋2⦌,
        σ ∉ Set.range ((fromNerve TopCat.{0}).app (op ⦋2⦌)) := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  let P : TopCat.{0} := TopCat.of PUnit.{1}; let I : TopCat.{0} := TopCat.of unitInterval
  let f₀ : P ⟶ I := TopCat.ofHom ⟨fun _ ↦ 0, continuous_const⟩
  let f₁ : P ⟶ I := TopCat.ofHom ⟨fun _ ↦ 1, continuous_const⟩
  let F : TopCat.Homotopy f₀ (f₁ ≫ 𝟙 I) :=
    ⟨⟨_root_.Prod.fst, continuous_fst⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hne : f₀ ≠ f₁ := fun h ↦ zero_ne_one (congrArg (fun g : P ⟶ I ↦ (g PUnit.unit : ℝ)) h)
  exact ⟨_, twoSimplexEquiv_symm_notMem_range_fromNerve
    ((TopCat.simplicialHomotopyEquiv f₀ (f₁ ≫ 𝟙 I)).symm F) hne⟩

/-- Positive non-isomorphism witness on `[Nontrivial]` locally Kan `TopCat.{0}`: the interval
contraction `unitInterval ⟶ PUnit` is not an isomorphism yet `edgeMk p` is an equivalence. -/
theorem exists_edgeMk_isEquivalence_and_not_isIso_topCat :
    Nontrivial TopCat.{0} ∧ IsLocallyKan TopCat.{0} ∧
      ∃ (X Y : TopCat.{0}) (p : X ⟶ Y), (edgeMk p).IsEquivalence ∧ ¬ IsIso p := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  let I : TopCat.{0} := TopCat.of unitInterval; let P : TopCat.{0} := TopCat.of PUnit.{1}
  let p : I ⟶ P := TopCat.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩
  let i : P ⟶ I := TopCat.ofHom ⟨fun _ ↦ 0, continuous_const⟩
  refine ⟨I, P, p, (edgeMk_isEquivalence_iff p).2 ⟨i, ?_, ⟨Homotopy.ofEq (by ext ⟨⟩)⟩⟩, ?_⟩
  · let F : TopCat.Homotopy (p ≫ i) (𝟙 I) :=
      { toContinuousMap := ⟨fun tx ↦ ⟨tx.1.1 * tx.2.1, unitInterval.mul_mem tx.1.2 tx.2.2⟩,
          (continuous_subtype_val.comp continuous_fst).mul
            (continuous_subtype_val.comp continuous_snd) |>.subtype_mk _⟩
        map_zero_left x := Subtype.ext (zero_mul x.1)
        map_one_left x := Subtype.ext (one_mul x.1) }
    exact ⟨(TopCat.simplicialHomotopyEquiv (p ≫ i) (𝟙 I)).symm F⟩
  · intro hIso
    have h0 := congrArg (fun g : I ⟶ I ↦ g (0 : unitInterval)) (IsIso.hom_inv_id p)
    have h1 := congrArg (fun g : I ⟶ I ↦ g (1 : unitInterval)) (IsIso.hom_inv_id p)
    exact zero_ne_one (congrArg Subtype.val (h0.symm.trans h1))

/-- Negative witness on `[Nontrivial]` locally Kan `DiscreteEnriched (Fin 2)`: the non-identity
arrow `0 ⟶ 1` is not a quasicategorical equivalence in `SimplicialNerve`. -/
theorem exists_not_edgeMk_isEquivalence_discreteEnriched :
    Nontrivial (DiscreteEnriched (Fin 2)) ∧ IsLocallyKan (DiscreteEnriched (Fin 2)) ∧
      ∃ (X Y : DiscreteEnriched (Fin 2)) (f : X ⟶ Y), ¬ (edgeMk f).IsEquivalence := by
  refine ⟨inferInstance, inferInstance, .of 0, .of 1, homOfLE (by decide), ?_⟩
  rw [edgeMk_isEquivalence_iff]; rintro ⟨g, -, -⟩; exact absurd (leOfHom g) (by decide)
end Witnesses
end QuasicategoryEquivalences
end CategoryTheory.SimplicialNerve
