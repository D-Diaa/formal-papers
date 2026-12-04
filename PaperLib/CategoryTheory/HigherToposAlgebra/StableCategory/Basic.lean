module

public import PaperLib.CategoryTheory.HigherToposAlgebra.HigherFoundations
public import PaperLib.CategoryTheory.HigherToposAlgebra.ModuleOperad
public import Mathlib.CategoryTheory.Triangulated.Triangulated
public import TauCeti.AlgebraicTopology.SimplicialNerve.Basic

/-!
# Foundations of Stable $\infty$-Categories, Spectra, and Monadic $\infty$-Adjunctions

Foundations (under standard Lean axioms) for stable $\infty$-categories: suspension and cofiber
squares, integer
shifts, exact-functor preservation laws, triangulated homotopy categories, localizing
subcategories, compact generators, $\Omega$-spectra `SSet.spectraInfty`, endomorphism Morita
equivalence over `SSet.rModInfty`, split simplicial diagrams via $\Delta_{-\infty}$, monadic
$\infty$-adjunctions over `SSet.lModInfty`, and the (under standard Lean axioms)
adjunction-equivalence criterion.

## Main declarations

* **Stable geometry & exact preservation**: `SSet.squareCorner`, `SSet.squareTopSimplex`,
  `SSet.IsSuspensionOf`, `SSet.IsCofiberOf`, `SSet.IsNatSuspension`, `SSet.IsIntShift`,
  `SSet.PreservesFiniteColimits.isInitialVertex`, `SSet.PreservesFiniteLimits.isTerminalVertex`,
  `SSet.IsExactFunctor.isZeroVertex`, `SSet.PreservesFiniteColimits.isPushoutSquare`,
  `SSet.PreservesFiniteLimits.isPullbackSquare`, `SSet.IsExactFunctor.isSuspensionOf`,
  `SSet.IsExactFunctor.isCofiberOf`, `SSet.IsExactFunctor.isNatSuspension`,
  `SSet.IsExactFunctor.isIntShift`.
* **Triangulated homotopy categories, spectra & generators**: `SSet.HasStableTriangulatedHo`,
  `SSet.IsLocalizingSubcategory`, `SSet.IsCompactGenerator`, `SSet.pointedSpacesInfty`,
  `SSet.spectraInfty`, `SSet.omegaInfty`, `SSet.IsEndomorphismMoritaEquivalent`.
* **Split simplicial diagrams & monadicity**: `SSet.SplitSimplexCategory`,
  `SSet.splitSimplexIncl`, `SSet.simplexOpNerve`, `SSet.splitSimplexOpNerve`,
  `SSet.splitSimplexOpIncl`, `SSet.IsSplitSimplicialDiagram`,
  `SSet.PreservesSplitSimplicialColimits`, `SSet.IsMonadicAdjunction`,
  `SSet.IsCategoricalEquivalenceMap.isConservative`,
  `SSet.isCategoricalEquivalenceMap_of_isIso_unit_of_isConservative`.
-/

public section

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra MonoidalCategory
  CartesianMonoidalCategory MonoidalClosed
open scoped SSet.modelCategoryQuillen

universe u

namespace SSet

/-! ### 1. Squares, suspensions, cofibers, integer shifts, and exact preservation -/

/-- The corner vertex `(i, j)` of the commutative square `Δ[1] ⊗ Δ[1]`. -/
@[expose] def squareCorner (i j : Fin 2) : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌ :=
  (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j)
/-- Propositional unfolding of `SSet.squareCorner`. -/
lemma squareCorner_def (i j : Fin 2) :
    squareCorner.{u} i j = (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j) := rfl
/-- The top horizontal `1`-simplex `(0, 0) ⟶ (1, 0)` of `σ : Δ[1] ⊗ Δ[1] ⟶ C`. -/
@[expose] def squareTopSimplex {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : C _⦋1⦌ :=
  σ.app (op ⦋1⦌) (yonedaEquiv (𝟙 (Δ[1] : SSet.{u})),
    (Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0))
/-- Propositional unfolding of `SSet.squareTopSimplex`. -/
lemma squareTopSimplex_def {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    squareTopSimplex σ = σ.app (op ⦋1⦌) (yonedaEquiv (𝟙 (Δ[1] : SSet.{u})),
      (Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0)) := rfl
@[simp, grind =] lemma squareTopSimplex_comp {C D : SSet.{u}}
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (F : C ⟶ D) :
    squareTopSimplex (σ ≫ F) = F.app (op ⦋1⦌) (squareTopSimplex σ) := rfl

/-- `y` is a suspension of `x` (equivalently `x` is a loop object of `y`) in `C` via a bicartesian
square with top-left equivalent to `x`, off-diagonal zero, and bottom-right equivalent to `y`. -/
def IsSuspensionOf (C : SSet.{u}) (x y : C _⦋0⦌) : Prop :=
  ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsPushoutSquare σ ∧ IsPullbackSquare σ ∧
    AreEquivalentVertices C (σ.app (op ⦋0⦌) (squareCorner 0 0)) x ∧
    IsZeroVertex C (σ.app (op ⦋0⦌) (squareCorner 1 0)) ∧
    IsZeroVertex C (σ.app (op ⦋0⦌) (squareCorner 0 1)) ∧
    AreEquivalentVertices C (σ.app (op ⦋0⦌) (squareCorner 1 1)) y
@[simp, grind =] lemma isSuspensionOf_iff (C : SSet.{u}) (x y : C _⦋0⦌) :
    IsSuspensionOf C x y ↔ ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
      IsPushoutSquare σ ∧ IsPullbackSquare σ ∧
      AreEquivalentVertices C (σ.app (op ⦋0⦌) (squareCorner 0 0)) x ∧
      IsZeroVertex C (σ.app (op ⦋0⦌) (squareCorner 1 0)) ∧
      IsZeroVertex C (σ.app (op ⦋0⦌) (squareCorner 0 1)) ∧
      AreEquivalentVertices C (σ.app (op ⦋0⦌) (squareCorner 1 1)) y := Iff.rfl
/-- `IsSuspensionOf` is invariant under vertex equivalences in a quasicategory. -/
theorem IsSuspensionOf.congr {C : SSet.{u}} [Quasicategory C] {x x' y y' : C _⦋0⦌}
    (h : IsSuspensionOf C x y) (hx : AreEquivalentVertices C x x')
    (hy : AreEquivalentVertices C y y') : IsSuspensionOf C x' y' :=
  let ⟨σ, hpo, hpb, h00, h10, h01, h11⟩ := h; ⟨σ, hpo, hpb, h00.trans hx, h10, h01, h11.trans hy⟩

/-- `z` is a cofiber of `e : C.Edge x y` via a pushout square with top edge `e.edge`, zero
bottom-left vertex, and bottom-right vertex equivalent to `z`. -/
def IsCofiberOf {C : SSet.{u}} {x y : C _⦋0⦌} (e : C.Edge x y) (z : C _⦋0⦌) : Prop :=
  ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsPushoutSquare σ ∧ squareTopSimplex σ = e.edge ∧
    IsZeroVertex C (σ.app (op ⦋0⦌) (squareCorner 0 1)) ∧
    AreEquivalentVertices C (σ.app (op ⦋0⦌) (squareCorner 1 1)) z
@[simp, grind =] lemma isCofiberOf_iff {C : SSet.{u}} {x y : C _⦋0⦌} (e : C.Edge x y)
    (z : C _⦋0⦌) : IsCofiberOf e z ↔ ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
      IsPushoutSquare σ ∧ squareTopSimplex σ = e.edge ∧
      IsZeroVertex C (σ.app (op ⦋0⦌) (squareCorner 0 1)) ∧
      AreEquivalentVertices C (σ.app (op ⦋0⦌) (squareCorner 1 1)) z := Iff.rfl

/-- `y` is a `k`-fold suspension of `x` in `C`, defined inductively via `SSet.IsSuspensionOf`. -/
def IsNatSuspension (C : SSet.{u}) (k : ℕ) (x y : C _⦋0⦌) : Prop :=
  match k with
  | 0 => AreEquivalentVertices C x y
  | k + 1 => ∃ w : C _⦋0⦌, IsNatSuspension C k x w ∧ IsSuspensionOf C w y
@[simp, grind =] lemma isNatSuspension_zero (C : SSet.{u}) (x y : C _⦋0⦌) :
    IsNatSuspension C 0 x y ↔ AreEquivalentVertices C x y := by rw [IsNatSuspension]
@[simp, grind =] lemma isNatSuspension_succ (C : SSet.{u}) (k : ℕ) (x y : C _⦋0⦌) :
    IsNatSuspension C (k + 1) x y ↔
      ∃ w : C _⦋0⦌, IsNatSuspension C k x w ∧ IsSuspensionOf C w y := by rw [IsNatSuspension]
/-- `IsNatSuspension` is invariant under target vertex equivalence. -/
lemma IsNatSuspension.congr_right {C : SSet.{u}} [Quasicategory C] {k : ℕ} {x y y' : C _⦋0⦌}
    (h : IsNatSuspension C k x y) (hy : AreEquivalentVertices C y y') :
    IsNatSuspension C k x y' := by
  cases k with
  | zero => exact (isNatSuspension_zero ..).2 (((isNatSuspension_zero ..).1 h).trans hy)
  | succ k =>
    obtain ⟨w, hw, hwy⟩ := (isNatSuspension_succ ..).1 h
    exact (isNatSuspension_succ ..).2 ⟨w, hw, hwy.congr (AreEquivalentVertices.refl C w) hy⟩
/-- `IsNatSuspension` is invariant under source vertex equivalence. -/
lemma IsNatSuspension.congr_left {C : SSet.{u}} [Quasicategory C] {k : ℕ} {x x' y : C _⦋0⦌}
    (h : IsNatSuspension C k x y) (hx : AreEquivalentVertices C x x') :
    IsNatSuspension C k x' y := by
  induction k generalizing y with
  | zero => exact (isNatSuspension_zero ..).2 (hx.symm.trans ((isNatSuspension_zero ..).1 h))
  | succ k ih =>
    obtain ⟨w, hw, hwy⟩ := (isNatSuspension_succ ..).1 h
    exact (isNatSuspension_succ ..).2 ⟨w, ih hw, hwy⟩
/-- Prepending a suspension step shifts `IsNatSuspension` by one. -/
lemma IsNatSuspension.of_left_suspension {C : SSet.{u}} [Quasicategory C] {k : ℕ}
    {x w y : C _⦋0⦌} (hxw : IsSuspensionOf C x w) (hwy : IsNatSuspension C k w y) :
    IsNatSuspension C (k + 1) x y := by
  induction k generalizing y with
  | zero => exact (isNatSuspension_succ ..).2 ⟨x, (isNatSuspension_zero ..).2
      (AreEquivalentVertices.refl C x),
      hxw.congr (AreEquivalentVertices.refl C x) ((isNatSuspension_zero ..).1 hwy)⟩
  | succ k ih =>
    obtain ⟨u, hwu, huy⟩ := (isNatSuspension_succ ..).1 hwy
    exact (isNatSuspension_succ ..).2 ⟨u, ih hwu, huy⟩

/-- `y` is an `n`-fold shift ($\Sigma^n x$) of `x` in `C` for `n : ℤ`. -/
def IsIntShift (C : SSet.{u}) (n : ℤ) (x y : C _⦋0⦌) : Prop :=
  match n with
  | Int.ofNat k => IsNatSuspension C k x y
  | Int.negSucc k => IsNatSuspension C (k + 1) y x
@[simp, grind =] lemma isIntShift_ofNat (C : SSet.{u}) (k : ℕ) (x y : C _⦋0⦌) :
    IsIntShift C (k : ℤ) x y ↔ IsNatSuspension C k x y := Iff.rfl
@[simp, grind =] lemma isIntShift_negSucc (C : SSet.{u}) (k : ℕ) (x y : C _⦋0⦌) :
    IsIntShift C (Int.negSucc k) x y ↔ IsNatSuspension C (k + 1) y x := by rw [IsIntShift]
/-- Zero shift coincides with vertex equivalence. -/
theorem isIntShift_zero_iff (C : SSet.{u}) (x y : C _⦋0⦌) :
    IsIntShift C 0 x y ↔ AreEquivalentVertices C x y := by
  change IsIntShift C ((0 : ℕ) : ℤ) x y ↔ _; rw [isIntShift_ofNat, isNatSuspension_zero]
/-- `IsIntShift` is invariant under vertex equivalences in a quasicategory. -/
theorem IsIntShift.congr {C : SSet.{u}} [Quasicategory C] {n : ℤ} {x x' y y' : C _⦋0⦌}
    (h : IsIntShift C n x y) (hx : AreEquivalentVertices C x x')
    (hy : AreEquivalentVertices C y y') : IsIntShift C n x' y' := by
  cases n with
  | ofNat k =>
    exact (isIntShift_ofNat ..).2 ((((isIntShift_ofNat ..).1 h).congr_left hx).congr_right hy)
  | negSucc k =>
    exact (isIntShift_negSucc ..).2 ((((isIntShift_negSucc ..).1 h).congr_left hy).congr_right hx)

private lemma coslice_isColimit_of_eq {K C : SSet.{u}} {p q : K ⟶ C} (h : p = q)
    {c : (coslice p) _⦋0⦌} (hc : coslice.IsColimit p c) :
    coslice.IsColimit q ((coslice.map (𝟙 K) (𝟙 C) (by simp [h])).app (op ⦋0⦌) c) := by
  subst h; rw [coslice.map_id]; simpa using hc
private lemma slice_isLimit_of_eq {K C : SSet.{u}} {p q : K ⟶ C} (h : p = q)
    {c : (slice p) _⦋0⦌} (hc : slice.IsLimit p c) :
    slice.IsLimit q ((slice.map (𝟙 K) (𝟙 C) (by simp [h])).app (op ⦋0⦌) c) := by
  subst h; rw [slice.map_id]; simpa using hc

/-- Any map preserving finite colimits preserves initial vertices. -/
theorem PreservesFiniteColimits.isInitialVertex {C D : SSet.{u}} {F : C ⟶ D}
    (hF : PreservesFiniteColimits F) {z : C _⦋0⦌} (hz : C.IsInitialVertex z) :
    D.IsInitialVertex (F.app (op ⦋0⦌) z) := by
  let K : SSet.{u} := (⊥ : (Δ[0] : SSet.{u}).Subcomplex); have hK : ¬ K.Nonempty := fun ⟨v⟩ ↦ v.2
  let p : K ⟶ C := (isInitialOfNotNonempty hK).to C
  have : IsIso (coslice.π p) := coslice.isIso_π p hK
  let c := (asIso (coslice.π p)).inv.app (op ⦋0⦌) z
  have hπc : (coslice.π p).app (op ⦋0⦌) c = z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (asIso (coslice.π p)).inv_hom_id (op ⦋0⦌)) z
  have hinit := (coslice.isColimit_iff_isInitialVertex_π (p ≫ F) hK _).1
    ((preservesColimit_iff F p).1 ((preservesFiniteColimits_iff F).1 hF K p) c
      ((coslice.isColimit_iff_isInitialVertex_π p hK c).2 (hπc.symm ▸ hz)))
  have hcomm : (coslice.π (p ≫ F)).app (op ⦋0⦌)
      ((coslice.map (𝟙 K) F (Category.id_comp _)).app (op ⦋0⦌) c) =
      F.app (op ⦋0⦌) ((coslice.π p).app (op ⦋0⦌) c) := ConcreteCategory.congr_hom
    (NatTrans.congr_app (coslice.map_π (𝟙 K) F (p := p) (Category.id_comp _)) (op ⦋0⦌)) c
  rw [hcomm, hπc] at hinit; exact hinit
/-- Any map preserving finite limits preserves terminal vertices. -/
theorem PreservesFiniteLimits.isTerminalVertex {C D : SSet.{u}} {F : C ⟶ D}
    (hF : PreservesFiniteLimits F) {z : C _⦋0⦌} (hz : C.IsTerminalVertex z) :
    D.IsTerminalVertex (F.app (op ⦋0⦌) z) := by
  let K : SSet.{u} := (⊥ : (Δ[0] : SSet.{u}).Subcomplex); have hK : ¬ K.Nonempty := fun ⟨v⟩ ↦ v.2
  let p : K ⟶ C := (isInitialOfNotNonempty hK).to C; have : IsIso (slice.π p) := slice.isIso_π p hK
  let c := (asIso (slice.π p)).inv.app (op ⦋0⦌) z
  have hπc : (slice.π p).app (op ⦋0⦌) c = z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (asIso (slice.π p)).inv_hom_id (op ⦋0⦌)) z
  have hterm := (slice.isLimit_iff_isTerminalVertex_π (p ≫ F) hK _).1
    ((preservesLimit_iff F p).1 ((preservesFiniteLimits_iff F).1 hF K p) c
      ((slice.isLimit_iff_isTerminalVertex_π p hK c).2 (hπc.symm ▸ hz)))
  have hcomm : (slice.π (p ≫ F)).app (op ⦋0⦌)
      ((slice.map (𝟙 K) F (Category.id_comp _)).app (op ⦋0⦌) c) =
      F.app (op ⦋0⦌) ((slice.π p).app (op ⦋0⦌) c) := ConcreteCategory.congr_hom
    (NatTrans.congr_app (slice.map_π (𝟙 K) F (p := p) (Category.id_comp _)) (op ⦋0⦌)) c
  rw [hcomm, hπc] at hterm; exact hterm
/-- Every exact map preserves zero vertices. -/
theorem IsExactFunctor.isZeroVertex {C D : SSet.{u}} {F : C ⟶ D} (hF : IsExactFunctor F)
    {z : C _⦋0⦌} (hz : IsZeroVertex C z) : IsZeroVertex D (F.app (op ⦋0⦌) z) := by
  rw [isZeroVertex_iff] at hz ⊢; rw [isExactFunctor_iff] at hF
  exact ⟨hF.2.isInitialVertex hz.1, hF.1.isTerminalVertex hz.2⟩

/-- Any map preserving finite colimits preserves pushout squares. -/
theorem PreservesFiniteColimits.isPushoutSquare {C D : SSet.{u}} {F : C ⟶ D}
    (hF : PreservesFiniteColimits F) {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hσ : IsPushoutSquare σ) : IsPushoutSquare (σ ≫ F) := by
  have hspan : spanOfSquare σ ≫ F = spanOfSquare (σ ≫ F) := by
    simp only [spanOfSquare_def, Category.assoc]
  have hlhs : ∀ {E : SSet.{u}} (τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ E),
      (coslice.objEquiv (pushoutCoconeOfSquare τ)).1 = pushoutCoconeToSquare ≫ τ := fun τ ↦ by
    rw [pushoutCoconeOfSquare_def]
    exact congrArg Subtype.val (Equiv.apply_symm_apply (coslice.objEquiv (p := spanOfSquare τ)) _)
  have heq : pushoutCoconeOfSquare (σ ≫ F) =
      (coslice.map (𝟙 _) (𝟙 D) (by simp [hspan])).app (op ⦋0⦌)
        ((coslice.map (𝟙 _) F (Category.id_comp _)).app (op ⦋0⦌) (pushoutCoconeOfSquare σ)) := by
    apply coslice.objEquiv.injective; apply Subtype.ext
    rw [hlhs, coslice.objEquiv_apply, ← yonedaEquiv_symm_comp, ← yonedaEquiv_symm_comp,
      coslice.homEquiv_comp_map_coe, coslice.homEquiv_comp_map_coe, join.map_id, Category.id_comp,
      Category.id_comp, Category.comp_id, ← coslice.objEquiv_apply, hlhs, Category.assoc]
  rw [isPushoutSquare_iff, heq]
  exact coslice_isColimit_of_eq hspan ((preservesColimit_iff F (spanOfSquare σ)).1
    ((preservesFiniteColimits_iff F).1 hF (Λ[2, 0] : SSet.{u}) (spanOfSquare σ))
    (pushoutCoconeOfSquare σ) ((isPushoutSquare_iff σ).1 hσ))
/-- Any map preserving finite limits preserves pullback squares. -/
theorem PreservesFiniteLimits.isPullbackSquare {C D : SSet.{u}} {F : C ⟶ D}
    (hF : PreservesFiniteLimits F) {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hσ : IsPullbackSquare σ) : IsPullbackSquare (σ ≫ F) := by
  have hcospan : cospanOfSquare σ ≫ F = cospanOfSquare (σ ≫ F) := by
    simp only [cospanOfSquare_def, Category.assoc]
  have hlhs : ∀ {E : SSet.{u}} (τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ E),
      (slice.objEquiv (pullbackConeOfSquare τ)).1 = pullbackConeToSquare ≫ τ := fun τ ↦ by
    rw [pullbackConeOfSquare_def]
    exact congrArg Subtype.val (Equiv.apply_symm_apply (slice.objEquiv (p := cospanOfSquare τ)) _)
  have heq : pullbackConeOfSquare (σ ≫ F) =
      (slice.map (𝟙 _) (𝟙 D) (by simp [hcospan])).app (op ⦋0⦌)
        ((slice.map (𝟙 _) F (Category.id_comp _)).app (op ⦋0⦌) (pullbackConeOfSquare σ)) := by
    apply slice.objEquiv.injective; apply Subtype.ext
    rw [hlhs, slice.objEquiv_map_app_coe, slice.objEquiv_map_app_coe, join.map_id, Category.id_comp,
      Category.id_comp, Category.comp_id, hlhs, Category.assoc]
  rw [isPullbackSquare_iff, heq]
  exact slice_isLimit_of_eq hcospan ((preservesLimit_iff F (cospanOfSquare σ)).1
    ((preservesFiniteLimits_iff F).1 hF (Λ[2, 2] : SSet.{u}) (cospanOfSquare σ))
    (pullbackConeOfSquare σ) ((isPullbackSquare_iff σ).1 hσ))

/-- Every exact map preserves suspension squares. -/
theorem IsExactFunctor.isSuspensionOf {C D : SSet.{u}} {F : C ⟶ D} (hF : IsExactFunctor F)
    {x y : C _⦋0⦌} (h : IsSuspensionOf C x y) :
    IsSuspensionOf D (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y) := by
  obtain ⟨σ, hpo, hpb, h00, h10, h01, h11⟩ := h; have hF' := (isExactFunctor_iff F).1 hF
  exact ⟨σ ≫ F, hF'.2.isPushoutSquare hpo, hF'.1.isPullbackSquare hpb,
    h00.map F, hF.isZeroVertex h10, hF.isZeroVertex h01, h11.map F⟩
/-- Every exact map preserves cofibers. -/
theorem IsExactFunctor.isCofiberOf {C D : SSet.{u}} {F : C ⟶ D} (hF : IsExactFunctor F)
    {x y : C _⦋0⦌} {e : C.Edge x y} {z : C _⦋0⦌} (h : IsCofiberOf e z) :
    IsCofiberOf (e.map F) (F.app (op ⦋0⦌) z) := by
  obtain ⟨σ, hpo, htop, h01, h11⟩ := h
  exact ⟨σ ≫ F, ((isExactFunctor_iff F).1 hF).2.isPushoutSquare hpo,
    by rw [squareTopSimplex_comp, htop]; rfl, hF.isZeroVertex h01, h11.map F⟩
/-- Every exact map preserves iterated natural suspensions. -/
theorem IsExactFunctor.isNatSuspension {C D : SSet.{u}} {F : C ⟶ D} (hF : IsExactFunctor F)
    {k : ℕ} {x y : C _⦋0⦌} (h : IsNatSuspension C k x y) :
    IsNatSuspension D k (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y) := by
  induction k generalizing y with
  | zero => exact (isNatSuspension_zero D _ _).2 (((isNatSuspension_zero C _ _).1 h).map F)
  | succ k ih =>
    obtain ⟨w, hkw, hwy⟩ := (isNatSuspension_succ C k x y).1 h
    exact (isNatSuspension_succ D k _ _).2 ⟨F.app (op ⦋0⦌) w, ih hkw, hF.isSuspensionOf hwy⟩
/-- Every exact map preserves integer shifts. -/
theorem IsExactFunctor.isIntShift {C D : SSet.{u}} {F : C ⟶ D} (hF : IsExactFunctor F)
    {n : ℤ} {x y : C _⦋0⦌} (h : IsIntShift C n x y) :
    IsIntShift D n (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y) := by
  cases n with
  | ofNat k => exact (isIntShift_ofNat ..).2 (hF.isNatSuspension ((isIntShift_ofNat ..).1 h))
  | negSucc k => exact (isIntShift_negSucc ..).2 (hF.isNatSuspension ((isIntShift_negSucc ..).1 h))

/-! ### 2. Triangulated homotopy categories, localizing subcategories, and compact generators -/

/-- `C.HomotopyCategory` carries a canonical triangulated structure (`IsTriangulated`). -/
def HasStableTriangulatedHo (C : SSet.{u}) : Prop :=
  ∃ (_ : Preadditive C.HomotopyCategory) (_ : HasZeroObject C.HomotopyCategory)
    (_ : HasShift C.HomotopyCategory ℤ) (_ : ∀ n : ℤ, (shiftFunctor C.HomotopyCategory n).Additive)
    (_ : Pretriangulated C.HomotopyCategory), IsTriangulated C.HomotopyCategory
@[simp, grind =] lemma hasStableTriangulatedHo_iff (C : SSet.{u}) : HasStableTriangulatedHo C ↔
    ∃ (_ : Preadditive C.HomotopyCategory) (_ : HasZeroObject C.HomotopyCategory)
      (_ : HasShift C.HomotopyCategory ℤ)
      (_ : ∀ n : ℤ, (shiftFunctor C.HomotopyCategory n).Additive)
      (_ : Pretriangulated C.HomotopyCategory), IsTriangulated C.HomotopyCategory := Iff.rfl

/-- `S : Set (C _⦋0⦌)` is a *localizing subcategory* of `C` when closed under equivalences, zero
vertices, shifts, cofibers, and small colimits. -/
def IsLocalizingSubcategory (C : SSet.{u + 1}) (S : Set (C _⦋0⦌)) : Prop :=
  (∀ x y : C _⦋0⦌, x ∈ S → AreEquivalentVertices C x y → y ∈ S) ∧
  (∀ z : C _⦋0⦌, IsZeroVertex C z → z ∈ S) ∧
  (∀ (n : ℤ) (x y : C _⦋0⦌), x ∈ S → IsIntShift C n x y → y ∈ S) ∧
  (∀ (x y : C _⦋0⦌) (e : C.Edge x y) (z : C _⦋0⦌), x ∈ S → y ∈ S → IsCofiberOf e z → z ∈ S) ∧
  (∀ (K : SSet.{u}) (p : uliftFunctor.{u + 1, u}.obj K ⟶ C) (c : (coslice p) _⦋0⦌),
    (∀ k : K _⦋0⦌, p.app (op ⦋0⦌) (ULift.up k) ∈ S) →
      coslice.IsColimit p c → (coslice.π p).app (op ⦋0⦌) c ∈ S)
@[simp, grind =] lemma isLocalizingSubcategory_iff (C : SSet.{u + 1}) (S : Set (C _⦋0⦌)) :
    IsLocalizingSubcategory C S ↔
      (∀ x y : C _⦋0⦌, x ∈ S → AreEquivalentVertices C x y → y ∈ S) ∧
      (∀ z : C _⦋0⦌, IsZeroVertex C z → z ∈ S) ∧
      (∀ (n : ℤ) (x y : C _⦋0⦌), x ∈ S → IsIntShift C n x y → y ∈ S) ∧
      (∀ (x y : C _⦋0⦌) (e : C.Edge x y) (z : C _⦋0⦌), x ∈ S → y ∈ S → IsCofiberOf e z → z ∈ S) ∧
      (∀ (K : SSet.{u}) (p : uliftFunctor.{u + 1, u}.obj K ⟶ C) (c : (coslice p) _⦋0⦌),
        (∀ k : K _⦋0⦌, p.app (op ⦋0⦌) (ULift.up k) ∈ S) →
          coslice.IsColimit p c → (coslice.π p).app (op ⦋0⦌) c ∈ S) := Iff.rfl

/-- `P : C _⦋0⦌` is a *compact generator* of `C : SSet.{u + 1}` (Lurie HA §7.1.2) when `C` is
presentable and stable, `P` is `ℵ₀`-compact, and `P` detects zero vertices via integer shifts. -/
def IsCompactGenerator (C : SSet.{u + 1}) (P : C _⦋0⦌) : Prop :=
  IsPresentable C ∧ IsStable C ∧ IsKappaCompact Cardinal.aleph0.{u} C P ∧
    ∀ x : C _⦋0⦌, (∀ (n : ℤ) (y : C _⦋0⦌), IsIntShift C n P y →
      IsWeaklyContractible (C.rightMappingSpace y x : SSet.{u + 1})) → IsZeroVertex C x
@[simp, grind =] lemma isCompactGenerator_iff (C : SSet.{u + 1}) (P : C _⦋0⦌) :
    IsCompactGenerator C P ↔ IsPresentable C ∧ IsStable C ∧ IsKappaCompact Cardinal.aleph0.{u} C P ∧
      ∀ x : C _⦋0⦌, (∀ (n : ℤ) (y : C _⦋0⦌), IsIntShift C n P y →
        IsWeaklyContractible (C.rightMappingSpace y x : SSet.{u + 1})) → IsZeroVertex C x := Iff.rfl

/-- The terminal point `Δ[0]` viewed as a vertex of `spacesInfty.{u}`. -/
noncomputable def spacesInftyPoint : spacesInfty.{u} _⦋0⦌ :=
  (SimplicialNerve.vertexEquiv SpacesInftyΔ.{u}).symm
    ⟨⟨(Δ[0] : SSet.{u})⟩, kanComplex_of_isTerminal stdSimplex.isTerminalObj₀⟩
/-- The $\infty$-category $\mathcal{S}_*$ of pointed spaces (Lurie HA §1.4.2). -/
noncomputable abbrev pointedSpacesInfty : SSet.{u + 1} :=
  coslice (const spacesInftyPoint.{u} : (Δ[0] : SSet.{u + 1}) ⟶ spacesInfty.{u})
/-- Forgetful functor $\mathcal{S}_* \to \mathcal{S}$ forgetting the basepoint. -/
noncomputable abbrev pointedSpacesForget : pointedSpacesInfty.{u} ⟶ spacesInfty.{u} :=
  coslice.π (const spacesInftyPoint.{u} : (Δ[0] : SSet.{u + 1}) ⟶ spacesInfty.{u})

/-- The indexing poset `{(a, b) ∈ ℕ × ℕ | a = b ∨ a + 1 = b ∨ b + 1 = a}` of $\Omega$-spectrum
diagrams (Lurie HA Remark 1.4.2.25). -/
abbrev SpectrumGrid : Type :=
  {p : ℕ × ℕ // p.1 = p.2 ∨ p.1 + 1 = p.2 ∨ p.2 + 1 = p.1}
/-- The nerve of `SpectrumGrid` lifted to `SSet.{u + 1}`. -/
abbrev spectrumGridNerve : SSet.{u + 1} := uliftFunctor.{u + 1, 0}.obj (nerve SpectrumGrid)

private def spectrumGridPt (n : ℕ) (i j : Fin 2) : SpectrumGrid :=
  ⟨(n + i.1, n + j.1), by fin_cases i <;> fin_cases j <;> simp⟩
private def spectrumGridSquare (n : ℕ) :
    (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ spectrumGridNerve.{u} where
  app k := ↾fun p ↦ ULift.up
    { obj r := spectrumGridPt n ((stdSimplex.objEquiv p.1).toOrderHom r)
        ((stdSimplex.objEquiv p.2).toOrderHom r)
      map {r s} h := homOfLE ⟨Nat.add_le_add_left ((stdSimplex.objEquiv p.1).toOrderHom.monotone
          (leOfHom h)) n, Nat.add_le_add_left ((stdSimplex.objEquiv p.2).toOrderHom.monotone
          (leOfHom h)) n⟩ }
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext; intro p; apply ULift.ext
    exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
private def spectrumGridVert (n : ℕ) (i j : Fin 2) : spectrumGridNerve.{u} _⦋0⦌ :=
  ULift.up (ComposableArrows.mk₀ (spectrumGridPt n i j))

/-- Full subcomplex of `(ihom spectrumGridNerve).obj pointedSpacesInfty` spanned by
$\Omega$-spectra (Lurie HA Definition 1.4.2.8 & Remark 1.4.2.25). -/
noncomputable def spectraInftySubcomplex :
    ((ihom spectrumGridNerve.{u}).obj pointedSpacesInfty.{u}).Subcomplex where
  obj k := {σ | ∀ i : Fin (k.unop.len + 1),
    let E := ihomObj₀Equiv _ _ (((ihom spectrumGridNerve.{u}).obj pointedSpacesInfty.{u}).map
      (SimplexCategory.const ⦋0⦌ k.unop i).op σ)
    ∀ n : ℕ, IsZeroVertex pointedSpacesInfty.{u} (E.app (op ⦋0⦌) (spectrumGridVert n 1 0)) ∧
      IsZeroVertex pointedSpacesInfty.{u} (E.app (op ⦋0⦌) (spectrumGridVert n 0 1)) ∧
      IsPullbackSquare (spectrumGridSquare.{u} n ≫ E)}
  map {m k} f σ hσ i := by
    have hf : f ≫ (SimplexCategory.const ⦋0⦌ k.unop i).op =
        (SimplexCategory.const ⦋0⦌ m.unop (f.unop.toOrderHom i)).op :=
      Quiver.Hom.unop_inj (by ext j; fin_cases j; rfl)
    simpa only [← CategoryTheory.Functor.map_comp_apply, hf] using hσ (f.unop.toOrderHom i)

/-- The $\infty$-category $\mathrm{Sp} = \mathrm{Sp}(\mathcal{S})$ of spectra. -/
noncomputable abbrev spectraInfty : SSet.{u + 1} := (spectraInftySubcomplex.{u} : SSet.{u + 1})

/-- `spectraInfty.{u}` is a quasicategory (full subcomplex of a quasicategory). -/
noncomputable instance spectraInfty.quasicategory : Quasicategory spectraInfty.{u} where
  hornFilling' n i σ₀ h₀ hn := by
    obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling h₀ hn (σ₀ ≫ spectraInftySubcomplex.{u}.ι)
    have hle : Subcomplex.range σ ≤ spectraInftySubcomplex.{u} := by
      rintro k _ ⟨s, rfl⟩ v
      let w : Fin (n + 3) := (stdSimplex.objEquiv s).toOrderHom v
      have hw : stdSimplex.obj₀Equiv.symm w ∈ (Λ[n + 2, i]).obj (op ⦋0⦌) := by
        rw [horn_obj_eq_univ i 0 (by omega)]; trivial
      have hv : (((ihom spectrumGridNerve.{u}).obj pointedSpacesInfty.{u}).map
          (SimplexCategory.const ⦋0⦌ k.unop v).op (σ.app k s)) =
          (σ₀.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm w, hw⟩).1 := by
        have hnat := NatTrans.naturality_apply σ (SimplexCategory.const ⦋0⦌ k.unop v).op s
        have hpt : (Δ[n + 2] : SSet.{u + 1}).map (SimplexCategory.const ⦋0⦌ k.unop v).op s =
            stdSimplex.obj₀Equiv.symm w :=
          stdSimplex.objEquiv.injective (by ext t; fin_cases t; rfl)
        have hcomm := ConcreteCategory.congr_hom (NatTrans.congr_app hσ (op ⦋0⦌))
          ⟨stdSimplex.obj₀Equiv.symm w, hw⟩
        rw [← hnat, hpt]; exact hcomm.symm
      have hmem := (σ₀.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm w, hw⟩).2 0
      have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
      simpa only [hv, hid, op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
        using hmem
    exact ⟨Subcomplex.lift σ hle, (cancel_mono spectraInftySubcomplex.{u}.ι).1 (by simpa using hσ)⟩

/-- Evaluation of an $\Omega$-spectrum at its `n`-th underlying space $\Omega^{\infty-n}$. -/
noncomputable def spectrumSpaceAt (n : ℕ) : spectraInfty.{u} ⟶ spacesInfty.{u} :=
  spectraInftySubcomplex.{u}.ι ≫ evalAt (spectrumGridVert.{u} n 0 0) pointedSpacesInfty.{u} ≫
    pointedSpacesForget.{u}
/-- The canonical infinite loop space functor $\Omega^\infty : \mathrm{Sp} \to \mathcal{S}$. -/
noncomputable abbrev omegaInfty : spectraInfty.{u} ⟶ spacesInfty.{u} := spectrumSpaceAt.{u} 0


/-- `C` is *endomorphism Morita equivalent* at `P : C _⦋0⦌` (Lurie HA Theorem 7.1.2.1): for a
symmetric monoidal structure `q : SpMon ⟶ nerve PointedFinSet` on `spectraInfty` with
sphere-spectrum unit representing `omegaInfty` and smash product preserving small colimits in each
variable, there exist an associative ring spectrum `R` in `SpMon` and a categorical equivalence
`H : C ⟶ rModInfty q R` sending `P` to the rank-1 free module `R` and identifying
`(H ≫ rModForget q R ≫ eSp ≫ omegaInfty)(x)` with `C.rightMappingSpace P x`. -/
def IsEndomorphismMoritaEquivalent {C : SSet.{u + 1}} [Quasicategory C] (P : C _⦋0⦌) : Prop :=
  ∃ (SpMon : SSet.{u + 1}) (q : SpMon ⟶ nerve PointedFinSet.{u + 1})
    (hQSp : Quasicategory (operadFiber q 1 : SSet.{u + 1}))
    (eSp : (operadFiber q 1 : SSet.{u + 1}) ⟶ spectraInfty.{u})
    (unitSp : (operadFiber q 1 : SSet.{u + 1}) _⦋0⦌)
    (smash : (operadFiber q 1 : SSet.{u + 1}) ⊗ (operadFiber q 1 : SSet.{u + 1}) ⟶
      (operadFiber q 1 : SSet.{u + 1}))
    (R : (operadAlgebra assocOperadProj.{u + 1} q : SSet.{u + 1}) _⦋0⦌)
    (hQR : Quasicategory (rModInfty q R)) (H : C ⟶ rModInfty q R),
    IsSymmetricMonoidalInfinityCat q ∧
      @IsCategoricalEquivalenceMap _ spectraInfty.{u} hQSp _ eSp ∧
      IsMonoidalUnit q unitSp ∧
      (∀ E : spectraInfty.{u} _⦋0⦌, ∃ w : uliftFunctor.{u + 1, u}.obj
          (SimplicialNerve.vertexEquiv SpacesInftyΔ.{u} (omegaInfty.{u}.app (op ⦋0⦌) E)).obj.toSSet
          ⟶ (spectraInfty.{u}.rightMappingSpace (eSp.app (op ⦋0⦌) unitSp) E : SSet.{u + 1}),
        WeakEquivalence w) ∧
      IsMonoidalTensor q smash ∧
      (∀ x : (operadFiber q 1 : SSet.{u + 1}) _⦋0⦌,
        PreservesSmallColimits (lift (const x) (𝟙 _) ≫ smash) ∧
        PreservesSmallColimits (lift (𝟙 _) (const x) ≫ smash)) ∧
      @IsCategoricalEquivalenceMap C (rModInfty q R) _ hQR H ∧
      @IsRightAdjointMap spacesInfty.{u} (rModInfty q R) _ hQR
        (rModForget q R ≫ eSp ≫ omegaInfty.{u}) ∧
      AreEquivalentVertices (operadFiber q 1 : SSet.{u + 1})
        ((rModForget q R).app (op ⦋0⦌) (H.app (op ⦋0⦌) P)) (assocAlgUnderlying q R) ∧
      ∀ x : C _⦋0⦌, ∃ w : uliftFunctor.{u + 1, u}.obj
          (SimplicialNerve.vertexEquiv SpacesInftyΔ.{u}
            ((H ≫ rModForget q R ≫ eSp ≫ omegaInfty.{u}).app (op ⦋0⦌) x)).obj.toSSet ⟶
          (C.rightMappingSpace P x : SSet.{u + 1}), WeakEquivalence w
@[simp, grind =] lemma isEndomorphismMoritaEquivalent_iff {C : SSet.{u + 1}} [Quasicategory C]
    (P : C _⦋0⦌) : IsEndomorphismMoritaEquivalent P ↔
      ∃ (SpMon : SSet.{u + 1}) (q : SpMon ⟶ nerve PointedFinSet.{u + 1})
        (hQSp : Quasicategory (operadFiber q 1 : SSet.{u + 1}))
        (eSp : (operadFiber q 1 : SSet.{u + 1}) ⟶ spectraInfty.{u})
        (unitSp : (operadFiber q 1 : SSet.{u + 1}) _⦋0⦌)
        (smash : (operadFiber q 1 : SSet.{u + 1}) ⊗ (operadFiber q 1 : SSet.{u + 1}) ⟶
          (operadFiber q 1 : SSet.{u + 1}))
        (R : (operadAlgebra assocOperadProj.{u + 1} q : SSet.{u + 1}) _⦋0⦌)
        (hQR : Quasicategory (rModInfty q R)) (H : C ⟶ rModInfty q R),
        IsSymmetricMonoidalInfinityCat q ∧
          @IsCategoricalEquivalenceMap _ spectraInfty.{u} hQSp _ eSp ∧
          IsMonoidalUnit q unitSp ∧
          (∀ E : spectraInfty.{u} _⦋0⦌, ∃ w : uliftFunctor.{u + 1, u}.obj
              (SimplicialNerve.vertexEquiv SpacesInftyΔ.{u}
                (omegaInfty.{u}.app (op ⦋0⦌) E)).obj.toSSet
              ⟶ (spectraInfty.{u}.rightMappingSpace (eSp.app (op ⦋0⦌) unitSp) E : SSet.{u + 1}),
            WeakEquivalence w) ∧
          IsMonoidalTensor q smash ∧
          (∀ x : (operadFiber q 1 : SSet.{u + 1}) _⦋0⦌,
            PreservesSmallColimits (lift (const x) (𝟙 _) ≫ smash) ∧
            PreservesSmallColimits (lift (𝟙 _) (const x) ≫ smash)) ∧
          @IsCategoricalEquivalenceMap C (rModInfty q R) _ hQR H ∧
          @IsRightAdjointMap spacesInfty.{u} (rModInfty q R) _ hQR
            (rModForget q R ≫ eSp ≫ omegaInfty.{u}) ∧
          AreEquivalentVertices (operadFiber q 1 : SSet.{u + 1})
            ((rModForget q R).app (op ⦋0⦌) (H.app (op ⦋0⦌) P)) (assocAlgUnderlying q R) ∧
          ∀ x : C _⦋0⦌, ∃ w : uliftFunctor.{u + 1, u}.obj
              (SimplicialNerve.vertexEquiv SpacesInftyΔ.{u}
                ((H ≫ rModForget q R ≫ eSp ≫ omegaInfty.{u}).app (op ⦋0⦌) x)).obj.toSSet ⟶
              (C.rightMappingSpace P x : SSet.{u + 1}), WeakEquivalence w := Iff.rfl

/-! ### 3. Split simplicial diagrams, monadicity, and adjunction-equivalence criterion -/

/-- The split augmented simplex category $\Delta_{-\infty}$ (Lurie HA Definition 4.7.2.2): nonempty
finite ordinals `[n]` with bottom element `0` (`-∞`) and `0`-preserving monotone maps. -/
structure SplitSimplexCategory : Type where
  /-- Underlying nonempty finite ordinal in `SimplexCategory`. -/
  toSimplex : SimplexCategory
/-- Small category structure on `SplitSimplexCategory` with `0`-preserving monotone maps as
morphisms. -/
instance : SmallCategory SplitSimplexCategory where
  Hom m n := { f : m.toSimplex ⟶ n.toSimplex // f.toOrderHom 0 = 0 }
  id m := ⟨𝟙 m.toSimplex, rfl⟩
  comp f g := ⟨f.1 ≫ g.1, by change g.1.toOrderHom (f.1.toOrderHom 0) = 0; rw [f.2, g.2]⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)
private def shiftOrderHom {m n : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) :
    Fin (m + 2) →o Fin (n + 2) where
  toFun := Fin.cases 0 fun i ↦ (f i).succ
  monotone' i j hij := by
    cases i using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact absurd hij (by simp)
      | succ j' => exact Fin.succ_le_succ_iff.2 (f.monotone (Fin.succ_le_succ_iff.1 hij))
/-- Canonical faithful inclusion $\Delta \hookrightarrow \Delta_{-\infty}$ adjoining `0` (`-∞`). -/
def splitSimplexIncl : SimplexCategory ⥤ SplitSimplexCategory where
  obj m := ⟨⦋m.len + 1⦌⟩
  map f := ⟨SimplexCategory.Hom.mk (shiftOrderHom f.toOrderHom), rfl⟩
  map_id _ := Subtype.ext (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ by
    cases i using Fin.cases <;> rfl)))
  map_comp _ _ := Subtype.ext (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ by
    cases i using Fin.cases <;> rfl)))
@[simp, grind =] theorem splitSimplexIncl_obj (m : SimplexCategory) :
    splitSimplexIncl.obj m = ⟨⦋m.len + 1⦌⟩ := by rfl
/-- The small nerve $N(\Delta^{\mathrm{op}})$ lifted to universe `u`. -/
abbrev simplexOpNerve : SSet.{u} := uliftFunctor.{u, 0}.obj (nerve SimplexCategoryᵒᵖ)
/-- The small nerve $N(\Delta_{-\infty}^{\mathrm{op}})$ lifted to universe `u`. -/
abbrev splitSimplexOpNerve : SSet.{u} := uliftFunctor.{u, 0}.obj (nerve SplitSimplexCategoryᵒᵖ)
/-- Canonical inclusion $N(\Delta^{\mathrm{op}}) \to N(\Delta_{-\infty}^{\mathrm{op}})$. -/
@[expose] def splitSimplexOpIncl : simplexOpNerve.{u} ⟶ splitSimplexOpNerve.{u} :=
  uliftFunctor.{u, 0}.map (CategoryTheory.nerveMap splitSimplexIncl.op)
/-- Propositional unfolding of `SSet.splitSimplexOpIncl`. -/
lemma splitSimplexOpIncl_def : splitSimplexOpIncl.{u} =
    uliftFunctor.{u, 0}.map (CategoryTheory.nerveMap splitSimplexIncl.op) := rfl

/-- A simplicial diagram `Y` in `D` is `U`-split along `U : D ⟶ C` (Lurie HA Definition 4.7.2.2)
when `Y ≫ U` extends along `uliftFunctor.map splitSimplexOpIncl` to
$N(\Delta_{-\infty}^{\mathrm{op}})$. -/
def IsSplitSimplicialDiagram {D C : SSet.{u + 1}} (U : D ⟶ C)
    (Y : uliftFunctor.{u + 1, u}.obj simplexOpNerve.{u} ⟶ D) : Prop :=
  ∃ Z : uliftFunctor.{u + 1, u}.obj splitSimplexOpNerve.{u} ⟶ C,
    uliftFunctor.{u + 1, u}.map splitSimplexOpIncl.{u} ≫ Z = Y ≫ U
@[simp, grind =] lemma isSplitSimplicialDiagram_iff {D C : SSet.{u + 1}} (U : D ⟶ C)
    (Y : uliftFunctor.{u + 1, u}.obj simplexOpNerve.{u} ⟶ D) : IsSplitSimplicialDiagram U Y ↔
      ∃ Z : uliftFunctor.{u + 1, u}.obj splitSimplexOpNerve.{u} ⟶ C,
        uliftFunctor.{u + 1, u}.map splitSimplexOpIncl.{u} ≫ Z = Y ≫ U := Iff.rfl

/-- `U : D ⟶ C` preserves `U`-split simplicial colimits when every `U`-split simplicial diagram `Y`
in `D` admits a colimit in `D` which is preserved by `U`. -/
def PreservesSplitSimplicialColimits {D C : SSet.{u + 1}} (U : D ⟶ C) : Prop :=
  ∀ Y : uliftFunctor.{u + 1, u}.obj simplexOpNerve.{u} ⟶ D,
    IsSplitSimplicialDiagram U Y → HasColimit Y ∧ PreservesColimit U Y
@[simp, grind =] lemma preservesSplitSimplicialColimits_iff {D C : SSet.{u + 1}} (U : D ⟶ C) :
    PreservesSplitSimplicialColimits U ↔
      ∀ Y : uliftFunctor.{u + 1, u}.obj simplexOpNerve.{u} ⟶ D,
        IsSplitSimplicialDiagram U Y → HasColimit Y ∧ PreservesColimit U Y := Iff.rfl
/-- Any map preserving all small colimits out of a cocomplete large simplicial set preserves
`U`-split simplicial colimits. -/
theorem preservesSplitSimplicialColimits_of_hasSmallColimits_and_preservesSmallColimits
    {D C : SSet.{u + 1}} {U : D ⟶ C} (hD : HasSmallColimits D) (hU : PreservesSmallColimits U) :
    PreservesSplitSimplicialColimits U :=
  fun Y _ ↦ ⟨(hasSmallColimits_iff D).1 hD simplexOpNerve.{u} Y,
    (preservesSmallColimits_iff U).1 hU simplexOpNerve.{u} Y⟩

/-- An $\infty$-adjunction `F ⊣ U` between large quasicategories is *monadic* (Lurie HA
Definition 4.7.3.4) when there exists an $\infty$-monad `T : (monadInfty C) _⦋0⦌` with underlying
endofunctor equivalent to `F ≫ U`, free left adjoint `free : C ⟶ lModInfty C T` to the canonical
forgetful functor `lModForget C T`, and a categorical equivalence `comp : D ⟶ lModInfty C T`
over `C` (`comp ≫ lModForget C T = U` and `F ≫ comp ≃ free`). -/
def IsMonadicAdjunction {C D : SSet.{u + 1}} [Quasicategory C] [Quasicategory D]
    (F : C ⟶ D) (U : D ⟶ C) : Prop :=
  IsInfinityAdjunction F U ∧
    ∃ (T : (monadInfty C : SSet.{u + 1}) _⦋0⦌) (hQ : Quasicategory (lModInfty C T))
      (free : C ⟶ lModInfty C T) (comp : D ⟶ lModInfty C T),
      AreNaturallyEquivalent (monadUnderlying C T) (F ≫ U) ∧
      @IsInfinityAdjunction C (lModInfty C T) _ hQ free (lModForget C T) ∧
      comp ≫ lModForget C T = U ∧
      AreNaturallyEquivalent (F ≫ comp) free ∧
      @IsCategoricalEquivalenceMap D (lModInfty C T) _ hQ comp
@[simp, grind =] lemma isMonadicAdjunction_iff {C D : SSet.{u + 1}} [Quasicategory C]
    [Quasicategory D] (F : C ⟶ D) (U : D ⟶ C) : IsMonadicAdjunction F U ↔
      IsInfinityAdjunction F U ∧
        ∃ (T : (monadInfty C : SSet.{u + 1}) _⦋0⦌) (hQ : Quasicategory (lModInfty C T))
          (free : C ⟶ lModInfty C T) (comp : D ⟶ lModInfty C T),
          AreNaturallyEquivalent (monadUnderlying C T) (F ≫ U) ∧
          @IsInfinityAdjunction C (lModInfty C T) _ hQ free (lModForget C T) ∧
          comp ≫ lModForget C T = U ∧
          AreNaturallyEquivalent (F ≫ comp) free ∧
          @IsCategoricalEquivalenceMap D (lModInfty C T) _ hQ comp := Iff.rfl
/-- Every categorical equivalence between quasicategories is conservative. -/
theorem IsCategoricalEquivalenceMap.isConservative {C D : SSet.{u}}
    [Quasicategory C] [Quasicategory D] {F : C ⟶ D}
    (hF : IsCategoricalEquivalenceMap F) : IsConservative F := by
  have : (mapHomotopyCategory F).IsEquivalence :=
    QCat.IsCategoricalEquivalence.isEquivalence_mapHomotopyCategory
      ((isCategoricalEquivalenceMap_iff F).1 hF)
  exact (isConservative_iff_reflectsIsomorphisms_mapHomotopyCategory F).2 inferInstance

private lemma isIso_eqToHom_comp_iff {A B : Type*} [Category* A] [Category* B]
    {F₁ F₂ G₁ G₂ : A ⥤ B} (hF : F₁ = F₂) (hG : G₁ = G₂) (η : F₂ ⟶ G₁) :
    IsIso (eqToHom hF ≫ η ≫ eqToHom hG) ↔ IsIso η := by subst hF hG; simp

/-- Under standard Lean axioms, equivalence criterion for $\infty$-adjunctions: if `adj : F ⊣ G`
in `SSet.QCat` has
conservative right adjoint `G` and its homotopy-category unit is an isomorphism at every vertex,
then both `F` and `G` are categorical equivalences. -/
theorem isCategoricalEquivalenceMap_of_isIso_unit_of_isConservative
    {C D : SSet.{u}} [Quasicategory C] [Quasicategory D] {F : C ⟶ D} {G : D ⟶ C}
    (adj : Bicategory.Adjunction
      (ObjectProperty.homMk F : (⟨C, inferInstance⟩ : QCat.{u}) ⟶ ⟨D, inferInstance⟩)
      (ObjectProperty.homMk G : (⟨D, inferInstance⟩ : QCat.{u}) ⟶ ⟨C, inferInstance⟩))
    (hG : IsConservative G) (hunit : ∀ x : C _⦋0⦌,
      IsIso ((QCat.mapHomotopyCategoryAdjunction adj).unit.app (HomotopyCategory.mk x))) :
    IsCategoricalEquivalenceMap F ∧ IsCategoricalEquivalenceMap G := by
  let f : (⟨C, inferInstance⟩ : QCat.{u}) ⟶ ⟨D, inferInstance⟩ := ObjectProperty.homMk F
  let g : (⟨D, inferInstance⟩ : QCat.{u}) ⟶ ⟨C, inferInstance⟩ := ObjectProperty.homMk G
  let adjHo := QCat.mapHomotopyCategoryAdjunction adj
  have hunit_nat : IsIso adjHo.unit := (NatTrans.isIso_iff_isIso_app adjHo.unit).2 fun a ↦ by
    induction a using HomotopyCategory.rec with | mk x => exact hunit x
  have : IsIso adj.unit := (QCat.isIso_iff_isIso_homotopyCategoryFunctor_map adj.unit).2
    ((isIso_eqToHom_comp_iff _ _ _).1
      ((QCat.mapHomotopyCategoryAdjunction_unit adj).symm ▸ hunit_nat))
  have : (mapHomotopyCategory g.hom).ReflectsIsomorphisms :=
    (isConservative_iff_reflectsIsomorphisms_mapHomotopyCategory G).1 hG
  have hcounit_nat : IsIso adjHo.counit := (NatTrans.isIso_iff_isIso_app adjHo.counit).2 fun b ↦ by
    have : IsIso (adjHo.unit.app ((mapHomotopyCategory g.hom).obj b) ≫
        (mapHomotopyCategory g.hom).map (adjHo.counit.app b)) := by
      rw [adjHo.right_triangle_components b]; exact IsIso.id _
    have := IsIso.of_isIso_comp_left (adjHo.unit.app ((mapHomotopyCategory g.hom).obj b))
      ((mapHomotopyCategory g.hom).map (adjHo.counit.app b))
    exact isIso_of_reflects_iso (adjHo.counit.app b) (mapHomotopyCategory g.hom)
  have : IsIso adj.counit := (QCat.isIso_iff_isIso_homotopyCategoryFunctor_map adj.counit).2
    ((isIso_eqToHom_comp_iff _ _ _).1
      ((QCat.mapHomotopyCategoryAdjunction_counit adj).symm ▸ hcounit_nat))
  exact ⟨(isCategoricalEquivalenceMap_iff F).2
      ((QCat.isCategoricalEquivalence_iff_exists_equivalence f).2
        ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (asIso adj.unit) (asIso adj.counit), rfl⟩),
    (isCategoricalEquivalenceMap_iff G).2
      ((QCat.isCategoricalEquivalence_iff_exists_equivalence g).2
        ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (asIso adj.counit).symm (asIso adj.unit).symm,
          rfl⟩)⟩

end SSet
