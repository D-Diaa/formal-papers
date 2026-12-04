module

public import TauCeti.AlgebraicTopology.DGNerve.Functor
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy
public import TauCeti.CategoryTheory.DG.Functor.Category

/-!
# Twisted Simplices, Evaluation Pairing, and Cylinder Homotopies on the DG Nerve

This module constructs the twisted-simplex prism, simplicial evaluation pairing, functor-space
comparison morphism, and cylinder homotopies induced by closed degree-zero differential graded
natural transformations on Lurie's differential graded nerve `TauCeti.dgNerve`.

Given a composable chain `Φ : ComposableArrows (TauCeti.DGFunctor R C D) k`, a monotone map
`τ : Fin (n + 1) →o Fin (k + 1)`, and an `n`-simplex `σ : DGNerve.Simplex R C n`, we construct
`DGFunctor.evalSimplex Φ τ σ : DGNerve.Simplex R D n` and specialize `τ = OrderHom.id` to
obtain the evaluation morphism `DGFunctor.nerveEval` and curried functor-space comparison
`DGFunctor.nerveToIhom`. Every `α : TauCeti.DGNatTrans F G` induces a cylinder homotopy
`DGNatTrans.dgNerveCylinder` and simplicial homotopy `DGNatTrans.dgNerveHomotopy`
whose vertical track over `X : C` is `(dgNerve.edgeMk R D ⟨α.dgApp X, ...⟩).edge`.

## Main declarations

* `DGFunctor.toEnrichedFunctor_mk`, `DGFunctor.eta`: canonical carrier bridges between
  `TauCeti.DGFunctor R C D` and `CategoryTheory.EnrichedFunctor`.
* `DGFunctor.evalSimplex`, `DGFunctor.evalSimplex_obj`, `DGFunctor.evalSimplex_coh`,
  `DGFunctor.evalSimplex_map`, `DGFunctor.evalSimplex_whiskerLeft`, `DGFunctor.evalSimplex_mk₀`:
  twisted `n`-simplices of `dgNerve R D` along composable chains in `TauCeti.DGFunctor R C D` and
  monotone maps `[n] → [k]`.
* `DGFunctor.nerveEval`, `DGFunctor.nerveToIhom`, `DGFunctor.nerveToIhom_app_nerveEquiv_symm`,
  `DGFunctor.nerveToIhom_app_nerveEquiv_symm_unitHomEquiv`: simplicial evaluation morphism and
  curried comparison `nerve (TauCeti.DGFunctor R C D) ⟶ (ihom (dgNerve R C)).obj (dgNerve R D)`.
* `DGNatTrans.dgNerveCylinder`, `DGNatTrans.dgNerveHomotopy`,
  `DGNatTrans.nerveToIhom_map_edgeMk`, `DGNatTrans.dgNerveCylinder_app_verticalEdge`: cylinder and
  simplicial homotopies of a closed degree-zero natural transformation and vertical-edge
  evaluation.
-/

public section

universe v u u₁ u₂

/-! ### 1. Twisted simplices along chains of DG natural transformations -/

namespace DGFunctor

section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  Finset Simplicial Opposite TauCeti TauCeti.DGNerve SSet

section Prism

variable {R : Type v} [CommRing R] {C : Type u₁} {D : Type u₂} [DGCategory R C] [DGCategory R D]

/-- Extracting the underlying enriched functor from a `TauCeti.DGFunctor` constructor recovers
it. -/
theorem toEnrichedFunctor_mk
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D) :
    (⟨F⟩ : TauCeti.DGFunctor R C D).toEnrichedFunctor = F := rfl

/-- Reconstructing a `TauCeti.DGFunctor` from its underlying enriched functor recovers the
original DG functor. -/
theorem eta (F : TauCeti.DGFunctor R C D) :
    (⟨F.toEnrichedFunctor⟩ : TauCeti.DGFunctor R C D) = F := rfl

/-- Twisted `n`-simplex of `dgNerve R D` obtained by evaluating a composable `k`-chain
`Φ : ComposableArrows (DGFunctor R C D) k` of DG functors and closed degree-zero natural
transformations along `τ : Fin (n + 1) →o Fin (k + 1)` on `σ : DGNerve.Simplex R C n`. -/
@[expose]
noncomputable def evalSimplex {k n : ℕ} (Φ : ComposableArrows (DGFunctor R C D) k)
    (τ : Fin (n + 1) →o Fin (k + 1)) (σ : Simplex R C n) : Simplex R D n where
  obj i := (Φ.obj (τ i)).toEnrichedFunctor.obj (σ.obj i)
  coh i j S d hij hS hd :=
    dgComp R ((Φ.obj (τ i)).toEnrichedFunctor.dgMap d (σ.coh i j S d hij hS hd))
      ((Φ.map (homOfLE (τ.monotone hij))).dgApp (σ.obj j)) (add_zero d)
  coh_self i := by
    have hid : Φ.map (homOfLE (τ.monotone (le_rfl : i ≤ i))) = 𝟙 (Φ.obj (τ i)) := by
      rw [Subsingleton.elim (homOfLE (τ.monotone (le_rfl : i ≤ i))) (𝟙 (τ i)), Φ.map_id]
    rw [σ.coh_self, EnrichedFunctor.dgMap_dgId, hid]
    change dgComp R (dgId R _) ((DGNatTrans.id _).dgApp (σ.obj i)) (add_zero 0) = _
    rw [DGNatTrans.dgApp_id, dgComp_dgId]
  dgDifferential_coh i j S d hij hS hd := by
    have hcomp {W X Y : C} {F G H : DGFunctor R C D} {p q m : ℤ} (f : DGHom R p W X)
        (g : DGHom R q X Y) (hpq : p + q = m) (α : F ⟶ G) (β : G ⟶ H) :
        dgComp R (dgComp R (F.toEnrichedFunctor.dgMap p f) (F.toEnrichedFunctor.dgMap q g) hpq)
          ((α ≫ β).dgApp Y) (add_zero m) =
        dgComp R (dgComp R (F.toEnrichedFunctor.dgMap p f) (α.dgApp X) (add_zero p))
          (dgComp R (G.toEnrichedFunctor.dgMap q g) (β.dgApp Y) (add_zero q)) hpq := by
      change dgComp R (dgComp R (F.toEnrichedFunctor.dgMap p f) (F.toEnrichedFunctor.dgMap q g) hpq)
        ((DGNatTrans.comp α β).dgApp Y) (add_zero m) = _
      rw [DGNatTrans.dgApp_comp, dgCompZero_def, dgComp_assoc R _ _ _ hpq (add_zero q) (by omega),
        ← dgComp_assoc R _ (α.dgApp Y) (β.dgApp Y) (add_zero q) (zero_add 0) (by omega),
        DGNatTrans.dgComp_dgMap_dgApp α g,
        dgComp_assoc R (α.dgApp X) _ (β.dgApp Y) (zero_add q) (add_zero q) (by omega),
        ← dgComp_assoc R _ _ _ (add_zero p) (zero_add q) (by omega)]
    rw [dgDifferential_dgComp,
      (mem_dgCycles R).1 ((Φ.map (homOfLE (τ.monotone hij))).dgApp_mem_dgCycles (σ.obj j)),
      dgComp_zero, smul_zero, add_zero, ← EnrichedFunctor.dgMap_dgDifferential,
      σ.dgDifferential_coh, boundary_def, boundary_def, map_sum, sum_dgComp]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hsub {X Y Z : D} {p q m : ℤ} (a b : DGHom R p X Y) (c : DGHom R q Y Z) (hm : p + q = m) :
        dgComp R (a - b) c hm = dgComp R a c hm - dgComp R b c hm := by
      rw [sub_eq_add_neg, add_dgComp, neg_dgComp, sub_eq_add_neg]
    rw [map_zsmul_unit, units_smul_dgComp, map_sub, hsub, map_zsmul_unit, units_smul_dgComp,
      EnrichedFunctor.dgMap_dgComp]
    congr 2; congr 1
    have hit : i ≤ t.1 := (mem_Ioo.1 (hS t.2)).1.le
    have htj : t.1 ≤ j := (mem_Ioo.1 (hS t.2)).2.le
    rw [show Φ.map (homOfLE (τ.monotone hij)) =
        Φ.map (homOfLE (τ.monotone hit)) ≫ Φ.map (homOfLE (τ.monotone htj)) by
      rw [← homOfLE_comp (τ.monotone hit) (τ.monotone htj), Φ.map_comp], hcomp]

/-- On vertex `i`, `evalSimplex Φ τ σ` applies `(Φ.obj (τ i))` to `σ.obj i`. -/
@[simp, grind =]
theorem evalSimplex_obj {k n : ℕ} (Φ : ComposableArrows (DGFunctor R C D) k)
    (τ : Fin (n + 1) →o Fin (k + 1)) (σ : Simplex R C n) (i : Fin (n + 1)) :
    (evalSimplex Φ τ σ).obj i = (Φ.obj (τ i)).toEnrichedFunctor.obj (σ.obj i) := rfl

/-- On interior vertex set `S ⊆ (i, j)` of degree `d = -#S`, `evalSimplex Φ τ σ` composes the
image of `σ.coh i j S d` under `Φ.obj (τ i)` with `(Φ.map (τ i ≤ τ j)).dgApp (σ.obj j)`. -/
@[simp, grind =]
theorem evalSimplex_coh {k n : ℕ} (Φ : ComposableArrows (DGFunctor R C D) k)
    (τ : Fin (n + 1) →o Fin (k + 1)) (σ : Simplex R C n) (i j : Fin (n + 1))
    (S : Finset (Fin (n + 1))) (d : ℤ) (hij : i ≤ j) (hS : S ⊆ Ioo i j) (hd : d + #S = 0) :
    (evalSimplex Φ τ σ).coh i j S d hij hS hd =
      dgComp R ((Φ.obj (τ i)).toEnrichedFunctor.dgMap d (σ.coh i j S d hij hS hd))
        ((Φ.map (homOfLE (τ.monotone hij))).dgApp (σ.obj j)) (add_zero d) := rfl

/-- Pulling back `evalSimplex Φ τ σ` along any monotone map `γ : Fin (m + 1) →o Fin (n + 1)`
equals `evalSimplex Φ (τ.comp γ) (σ.map γ)`. -/
theorem evalSimplex_map {k m n : ℕ} (Φ : ComposableArrows (DGFunctor R C D) k)
    (τ : Fin (n + 1) →o Fin (k + 1)) (σ : Simplex R C n) (γ : Fin (m + 1) →o Fin (n + 1)) :
    (evalSimplex Φ τ σ).map γ = evalSimplex Φ (τ.comp γ) (σ.map γ) := by
  refine Simplex.ext rfl fun i j S d hij hS hd ↦ heq_of_eq ?_
  rw [Simplex.map_coh]
  by_cases h : #(S.image γ) = #S ∧ S.image γ ⊆ Ioo (γ i) (γ j)
  · rw [(evalSimplex Φ τ σ).mapCoh_eq_coh γ h, evalSimplex_coh, evalSimplex_coh,
      Simplex.map_coh, σ.mapCoh_eq_coh γ h]; rfl
  · rw [(evalSimplex Φ τ σ).mapCoh_eq_zero γ h, evalSimplex_coh,
      Simplex.map_coh, σ.mapCoh_eq_zero γ h]
    have h0 : ((Φ.obj ((τ.comp γ) i)).toEnrichedFunctor.dgMap d)
        (0 : DGHom R d ((σ.obj ∘ γ) i) ((σ.obj ∘ γ) j)) = 0 := map_zero _
    exact (zero_dgComp R ((Φ.map (homOfLE ((τ.comp γ).monotone hij))).dgApp ((σ.map γ).obj j))
      (add_zero d)).symm.trans (congrArg (fun x ↦ dgComp R x _ (add_zero d)) h0.symm)

/-- Reindexing `Φ` on the left by `g : ⦋n⦌ ⟶ ⦋k⦌` and evaluating at `OrderHom.id` coincides with
evaluating `Φ` along `g.toOrderHom`. -/
theorem evalSimplex_whiskerLeft {k n : ℕ} (Φ : ComposableArrows (DGFunctor R C D) k)
    (g : ⦋n⦌ ⟶ ⦋k⦌) (σ : Simplex R C n) :
    evalSimplex (Φ.whiskerLeft (SimplexCategory.toCat.map g).toFunctor) OrderHom.id σ =
      evalSimplex Φ g.toOrderHom σ :=
  Simplex.ext rfl fun _ _ _ _ _ _ _ ↦ heq_of_eq (by rw [evalSimplex_coh, evalSimplex_coh]; rfl)

/-- Evaluating a `0`-chain `ComposableArrows.mk₀ F` along any monotone map `τ : [n] → [0]` acts as
`F.toEnrichedFunctor.mapDGNerveSimplex`. -/
@[simp]
theorem evalSimplex_mk₀ {n : ℕ} (F : DGFunctor R C D) (τ : Fin (n + 1) →o Fin 1)
    (σ : Simplex R C n) :
    evalSimplex (ComposableArrows.mk₀ F) τ σ = F.toEnrichedFunctor.mapDGNerveSimplex σ := by
  refine Simplex.ext (funext fun i ↦ by
      change ((ComposableArrows.mk₀ F).obj (τ i)).toEnrichedFunctor.obj (σ.obj i) = _
      rw [Fin.eq_zero (τ i)]; rfl) fun i j S d hij hS hd ↦ ?_
  rw [evalSimplex_coh, EnrichedFunctor.mapDGNerveSimplex_coh]
  have h0 (a b : Fin 1) (hab : a ≤ b) :
      dgComp R ((((ComposableArrows.mk₀ F).obj a).toEnrichedFunctor.dgMap d)
        (σ.coh i j S d hij hS hd))
        (((ComposableArrows.mk₀ F).map (homOfLE hab)).dgApp (σ.obj j)) (add_zero d) ≍
        (F.toEnrichedFunctor.dgMap d) (σ.coh i j S d hij hS hd) := by
    fin_cases a; fin_cases b
    have hid : (ComposableArrows.mk₀ F).map (homOfLE hab) = 𝟙 F := (ComposableArrows.mk₀ F).map_id 0
    refine heq_of_eq ?_
    change dgComp R ((F.toEnrichedFunctor.dgMap d) (σ.coh i j S d hij hS hd))
      (((ComposableArrows.mk₀ F).map (homOfLE hab)).dgApp (σ.obj j)) (add_zero d) = _
    rw [hid]
    change dgComp R _ ((DGNatTrans.id F.toEnrichedFunctor).dgApp (σ.obj j)) (add_zero d) = _
    rw [DGNatTrans.dgApp_id, dgComp_dgId]
  exact h0 (τ i) (τ j) (τ.monotone hij)

end Prism

/-! ### 2. Simplicial evaluation pairing and functor-space comparison -/

section FunctorSpaceComparison

private lemma ihomObj₀Equiv_symm_eq_unitHomEquiv {K X : SSet.{u}} (f : K ⟶ X) :
    (ihomObj₀Equiv K X).symm f =
      unitHomEquiv ((ihom K).obj X) (Functor.natTransEquiv.symm f : 𝟙_ SSet ⟶ (ihom K).obj X) := by
  let φ : 𝟙_ SSet ⟶ (ihom K).obj X := Functor.natTransEquiv.symm f
  have h1 : SSet.yonedaEquiv.symm (unitHomEquiv ((ihom K).obj X) φ) =
      Limits.IsTerminal.from CartesianMonoidalCategory.isTerminalTensorUnit Δ[0] ≫ φ := by
    ext Δ z; exact (NatTrans.naturality_apply φ _ PUnit.unit).symm
  have hφ : φ = MonoidalClosed.curry' f := by
    apply Functor.natTransEquiv.injective; rw [Equiv.apply_symm_apply]; ext Δ k; rfl
  apply SSet.yonedaEquiv.symm.injective
  rw [yonedaEquiv_symm_ihomObj₀Equiv_symm, h1, hφ]
  apply uncurry_injective
  rw [uncurry_curry, uncurry_natural_left]
  change _ = K ◁ _ ≫ uncurry (curry ((ρ_ K).hom ≫ f))
  rw [uncurry_curry]; ext Δ ⟨k, z⟩; rfl

variable (R : Type v) [CommRing R] (C D : Type u) [DGCategory R C] [DGCategory R D]

/-- The simplicial evaluation morphism `nerve (DGFunctor R C D) ⊗ dgNerve R C ⟶ dgNerve R D`
sending an `n`-simplex `(Φ, σ)` to `evalSimplex Φ OrderHom.id σ`. -/
@[expose]
noncomputable def nerveEval : nerve (DGFunctor R C D) ⊗ dgNerve R C ⟶ dgNerve R D where
  app _ := ↾fun p ↦ evalSimplex p.1 OrderHom.id p.2
  naturality Δ Δ' f := by
    induction Δ using Opposite.rec with | op m => ?_
    induction Δ' using Opposite.rec with | op n => ?_
    induction m using SimplexCategory.rec with | _ m => ?_
    induction n using SimplexCategory.rec with | _ n => ?_
    ext ⟨Φ, σ⟩
    let Φ' : ComposableArrows (DGFunctor R C D) m := Φ; let σ' : Simplex R C m := σ
    change evalSimplex (Φ'.whiskerLeft (SimplexCategory.toCat.map f.unop).toFunctor) OrderHom.id
        (σ'.map f.unop.toOrderHom) = (evalSimplex Φ' OrderHom.id σ').map f.unop.toOrderHom
    rw [evalSimplex_map, evalSimplex_whiskerLeft]; rfl

/-- Propositional unfolding of `DGFunctor.nerveEval` on `Δ`-simplices. -/
lemma nerveEval_def {Δ : SimplexCategoryᵒᵖ}
    (p : (nerve (DGFunctor R C D) ⊗ dgNerve R C).obj Δ) :
    (nerveEval R C D).app Δ p = evalSimplex p.1 OrderHom.id p.2 := rfl

/-- On `Δ`-simplices, `nerveEval R C D` acts by `evalSimplex p.1 OrderHom.id p.2`. -/
@[simp, grind =]
theorem nerveEval_app {Δ : SimplexCategoryᵒᵖ}
    (p : (nerve (DGFunctor R C D)).obj Δ × (dgNerve R C).obj Δ) :
    dsimp% (nerveEval R C D).app Δ p = evalSimplex p.1 OrderHom.id p.2 := rfl

/-- Canonical functor-space comparison morphism
`nerve (DGFunctor R C D) ⟶ (ihom (dgNerve R C)).obj (dgNerve R D)`, obtained by currying
`nerveEval R C D` across the Cartesian closed structure of `SSet`. -/
@[expose]
noncomputable def nerveToIhom :
    nerve (DGFunctor R C D) ⟶ (ihom (dgNerve R C)).obj (dgNerve R D) :=
  MonoidalClosed.curry ((β_ (dgNerve R C) (nerve (DGFunctor R C D))).hom ≫ nerveEval R C D)

/-- Propositional unfolding of `DGFunctor.nerveToIhom`. -/
lemma nerveToIhom_def :
    nerveToIhom R C D =
      MonoidalClosed.curry
        ((β_ (dgNerve R C) (nerve (DGFunctor R C D))).hom ≫ nerveEval R C D) := rfl

variable {R C D}

/-- On vertices, `nerveToIhom R C D` sends `nerveEquiv.symm F` to the vertex of
`(ihom (dgNerve R C)).obj (dgNerve R D)` classifying `F.toEnrichedFunctor.mapDGNerve` under
`SSet.ihomObj₀Equiv`. -/
@[simp, grind =]
theorem nerveToIhom_app_nerveEquiv_symm (F : DGFunctor R C D) :
    (nerveToIhom R C D).app (op ⦋0⦌) (nerveEquiv.symm F) =
      (SSet.ihomObj₀Equiv (dgNerve R C) (dgNerve R D)).symm F.toEnrichedFunctor.mapDGNerve := by
  let x₀ : (nerve (DGFunctor R C D)) _⦋0⦌ := nerveEquiv.symm F
  change (nerveToIhom R C D).app (op ⦋0⦌) x₀ = _
  apply SSet.yonedaEquiv.symm.injective
  rw [yonedaEquiv_symm_ihomObj₀Equiv_symm, ← SSet.yonedaEquiv_symm_comp, nerveToIhom_def,
    ← curry_natural_left]
  congr 1; ext Δ ⟨σ, z⟩
  induction Δ using Opposite.rec with | op n => ?_
  induction n using SimplexCategory.rec with | _ n => ?_
  let σ' : Simplex R C n := σ; let z' : (Δ[0] : SSet) _⦋n⦌ := z
  have hlhs : ((dgNerve R C ◁ SSet.yonedaEquiv.symm x₀ ≫
      (β_ (dgNerve R C) (nerve (DGFunctor R C D))).hom ≫ nerveEval R C D).app (op ⦋n⦌)) (σ, z) =
      evalSimplex ((SSet.yonedaEquiv.symm x₀).app (op ⦋n⦌) z') OrderHom.id σ' :=
    nerveEval_def R C D (((SSet.yonedaEquiv.symm x₀).app (op ⦋n⦌) z', σ') :
      (nerve (DGFunctor R C D) ⊗ dgNerve R C).obj (op ⦋n⦌))
  have hrhs : ((fst (dgNerve R C) Δ[0] ≫ F.toEnrichedFunctor.mapDGNerve).app (op ⦋n⦌)) (σ, z) =
      F.toEnrichedFunctor.mapDGNerve.app (op ⦋n⦌) σ' := rfl
  refine hlhs.trans (Eq.trans ?_ hrhs.symm)
  rw [EnrichedFunctor.mapDGNerve_app]
  have hyon : (SSet.yonedaEquiv.symm x₀).app (op ⦋n⦌) z' =
      (ComposableArrows.mk₀ F).whiskerLeft
        (SimplexCategory.toCat.map (stdSimplex.objEquiv z')).toFunctor := rfl
  rw [hyon, evalSimplex_whiskerLeft, evalSimplex_mk₀]

/-- Reformulation of `nerveToIhom_app_nerveEquiv_symm` in terms of `SSet.unitHomEquiv` and
`Functor.natTransEquiv`, matching `CatEnrichedOrdinary.homEquiv` on `SSet.QCat`. -/
theorem nerveToIhom_app_nerveEquiv_symm_unitHomEquiv (F : DGFunctor R C D) :
    (nerveToIhom R C D).app (op ⦋0⦌) (nerveEquiv.symm F) =
      unitHomEquiv _ (Functor.natTransEquiv.symm F.toEnrichedFunctor.mapDGNerve) := by
  rw [nerveToIhom_app_nerveEquiv_symm, ihomObj₀Equiv_symm_eq_unitHomEquiv]; rfl

end FunctorSpaceComparison

end

end DGFunctor

/-! ### 3. Cylinder homotopies and vertical-edge tracks of DG natural transformations -/

namespace DGNatTrans

section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  Finset Simplicial Opposite TauCeti TauCeti.DGNerve SSet

section CylinderHomotopy

variable {R : Type v} [CommRing R] {C D : Type u} [DGCategory R C] [DGCategory R D]
  {F G : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D}

/-- The simplicial cylinder morphism `dgNerve R C ⊗ Δ[1] ⟶ dgNerve R D` attached to a closed
degree-zero differential graded natural transformation `α : DGNatTrans F G`, acting on `(σ, z)` by
`DGFunctor.evalSimplex (ComposableArrows.mk₁ α) (stdSimplex.asOrderHom z) σ`. -/
@[expose]
noncomputable def dgNerveCylinder (α : DGNatTrans F G) : dgNerve R C ⊗ Δ[1] ⟶ dgNerve R D where
  app _ := ↾fun p ↦ DGFunctor.evalSimplex
    (ComposableArrows.mk₁ (X₀ := (⟨F⟩ : DGFunctor R C D)) (X₁ := ⟨G⟩) α)
    (stdSimplex.asOrderHom p.2) p.1
  naturality Δ Δ' f := by
    induction Δ using Opposite.rec with | op m => ?_
    induction Δ' using Opposite.rec with | op n => ?_
    induction m using SimplexCategory.rec with | _ m => ?_
    induction n using SimplexCategory.rec with | _ n => ?_
    ext ⟨σ, z⟩
    let σ' : Simplex R C m := σ; let z' : (Δ[1] : SSet) _⦋m⦌ := z
    change DGFunctor.evalSimplex _ (stdSimplex.asOrderHom ((Δ[1] : SSet).map f z'))
        (σ'.map f.unop.toOrderHom) =
      (DGFunctor.evalSimplex _ (stdSimplex.asOrderHom z') σ').map f.unop.toOrderHom
    rw [DGFunctor.evalSimplex_map]; rfl

/-- Propositional unfolding of `DGNatTrans.dgNerveCylinder` on `Δ`-simplices. -/
lemma dgNerveCylinder_def {Δ : SimplexCategoryᵒᵖ} (α : DGNatTrans F G)
    (p : (dgNerve R C ⊗ Δ[1]).obj Δ) :
    (dgNerveCylinder α).app Δ p = DGFunctor.evalSimplex
      (ComposableArrows.mk₁ (X₀ := (⟨F⟩ : DGFunctor R C D)) (X₁ := ⟨G⟩) α)
      (stdSimplex.asOrderHom p.2) p.1 := rfl

/-- On `Δ`-simplices, `dgNerveCylinder α` evaluates `ComposableArrows.mk₁ α` along
`stdSimplex.asOrderHom p.2` on `p.1`. -/
@[simp, grind =]
theorem dgNerveCylinder_app {Δ : SimplexCategoryᵒᵖ} (α : DGNatTrans F G)
    (p : (dgNerve R C).obj Δ × (Δ[1] : SSet).obj Δ) :
    dsimp% (dgNerveCylinder α).app Δ p = DGFunctor.evalSimplex
      (ComposableArrows.mk₁ (X₀ := (⟨F⟩ : DGFunctor R C D)) (X₁ := ⟨G⟩) α)
      (stdSimplex.asOrderHom p.2) p.1 := rfl

/-- `dgNerveCylinder α` is the uncurried morphism of the `1`-simplex of
`(ihom (dgNerve R C)).obj (dgNerve R D)` obtained by applying `DGFunctor.nerveToIhom` to
`ComposableArrows.mk₁ α`. -/
theorem dgNerveCylinder_eq_uncurry (α : DGNatTrans F G) :
    dgNerveCylinder α =
      uncurry (SSet.yonedaEquiv.symm ((DGFunctor.nerveToIhom R C D).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (X₀ := (⟨F⟩ : DGFunctor R C D)) (X₁ := ⟨G⟩) α))) := by
  let e₁ : (nerve (DGFunctor R C D)) _⦋1⦌ :=
    ComposableArrows.mk₁ (X₀ := (⟨F⟩ : DGFunctor R C D)) (X₁ := ⟨G⟩) α
  change dgNerveCylinder α =
    uncurry (SSet.yonedaEquiv.symm ((DGFunctor.nerveToIhom R C D).app (op ⦋1⦌) e₁))
  rw [← SSet.yonedaEquiv_symm_comp, DGFunctor.nerveToIhom_def, uncurry_natural_left, uncurry_curry]
  ext Δ ⟨σ, z⟩
  induction Δ using Opposite.rec with | op n => ?_
  induction n using SimplexCategory.rec with | _ n => ?_
  let σ' : Simplex R C n := σ; let z' : (Δ[1] : SSet) _⦋n⦌ := z
  have hlhs : (dgNerveCylinder α).app (op ⦋n⦌) (σ, z) =
      DGFunctor.evalSimplex (ComposableArrows.mk₁ (X₀ := (⟨F⟩ : DGFunctor R C D)) (X₁ := ⟨G⟩) α)
        (stdSimplex.asOrderHom z') σ' := dgNerveCylinder_def α (σ, z)
  have hrhs : ((dgNerve R C ◁ SSet.yonedaEquiv.symm e₁ ≫
      (β_ (dgNerve R C) (nerve (DGFunctor R C D))).hom ≫
      DGFunctor.nerveEval R C D).app (op ⦋n⦌)) (σ, z) =
      DGFunctor.evalSimplex ((SSet.yonedaEquiv.symm e₁).app (op ⦋n⦌) z') OrderHom.id σ' :=
    DGFunctor.nerveEval_def R C D (((SSet.yonedaEquiv.symm e₁).app (op ⦋n⦌) z', σ') :
      (nerve (DGFunctor R C D) ⊗ dgNerve R C).obj (op ⦋n⦌))
  refine hlhs.trans (Eq.trans ?_ hrhs.symm)
  have hyon : (SSet.yonedaEquiv.symm e₁).app (op ⦋n⦌) z' =
      (ComposableArrows.mk₁ (X₀ := (⟨F⟩ : DGFunctor R C D)) (X₁ := ⟨G⟩) α).whiskerLeft
        (SimplexCategory.toCat.map (stdSimplex.objEquiv z')).toFunctor := rfl
  rw [hyon, DGFunctor.evalSimplex_whiskerLeft]; rfl

private noncomputable def ihomEdgeOfDGNatTrans (α : DGNatTrans F G) :
    ((ihom (dgNerve R C)).obj (dgNerve R D)).Edge
      ((ihomObj₀Equiv (dgNerve R C) (dgNerve R D)).symm F.mapDGNerve)
      ((ihomObj₀Equiv (dgNerve R C) (dgNerve R D)).symm G.mapDGNerve) :=
  ((nerve.edgeMk (x := (⟨F⟩ : DGFunctor R C D)) (y := ⟨G⟩) α).map
    (DGFunctor.nerveToIhom R C D)).ofEq
      (DGFunctor.nerveToIhom_app_nerveEquiv_symm ⟨F⟩)
      (DGFunctor.nerveToIhom_app_nerveEquiv_symm ⟨G⟩)

/-- Restricting `dgNerveCylinder α` to the `0`-end `ι₀` of the cylinder recovers `F.mapDGNerve`. -/
@[reassoc (attr := simp)]
theorem ι₀_comp_dgNerveCylinder (α : DGNatTrans F G) : ι₀ ≫ dgNerveCylinder α = F.mapDGNerve := by
  have he : (ihomEdgeOfDGNatTrans α).edge = (DGFunctor.nerveToIhom R C D).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (X₀ := (⟨F⟩ : DGFunctor R C D)) (X₁ := ⟨G⟩) α) := rfl
  have h := (ihomEdgeEquiv F.mapDGNerve G.mapDGNerve (ihomEdgeOfDGNatTrans α)).h₀
  rwa [ihomEdgeEquiv_apply_h, he, ← dgNerveCylinder_eq_uncurry] at h

/-- Restricting `dgNerveCylinder α` to the `1`-end `ι₁` of the cylinder recovers `G.mapDGNerve`. -/
@[reassoc (attr := simp)]
theorem ι₁_comp_dgNerveCylinder (α : DGNatTrans F G) : ι₁ ≫ dgNerveCylinder α = G.mapDGNerve := by
  have he : (ihomEdgeOfDGNatTrans α).edge = (DGFunctor.nerveToIhom R C D).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (X₀ := (⟨F⟩ : DGFunctor R C D)) (X₁ := ⟨G⟩) α) := rfl
  have h := (ihomEdgeEquiv F.mapDGNerve G.mapDGNerve (ihomEdgeOfDGNatTrans α)).h₁
  rwa [ihomEdgeEquiv_apply_h, he, ← dgNerveCylinder_eq_uncurry] at h

/-- The canonical simplicial homotopy `SSet.Homotopy F.mapDGNerve G.mapDGNerve` induced by a closed
degree-zero differential graded natural transformation `α : DGNatTrans F G`. -/
@[expose]
noncomputable def dgNerveHomotopy (α : DGNatTrans F G) :
    SSet.Homotopy F.mapDGNerve G.mapDGNerve :=
  SSet.Homotopy.mk' (dgNerveCylinder α) (ι₀_comp_dgNerveCylinder α) (ι₁_comp_dgNerveCylinder α)

/-- Propositional unfolding of `DGNatTrans.dgNerveHomotopy`. -/
lemma dgNerveHomotopy_def (α : DGNatTrans F G) :
    dgNerveHomotopy α =
      SSet.Homotopy.mk' (dgNerveCylinder α)
        (ι₀_comp_dgNerveCylinder α) (ι₁_comp_dgNerveCylinder α) := rfl

/-- The underlying cylinder morphism of `dgNerveHomotopy α` is `dgNerveCylinder α`. -/
@[simp, grind =]
theorem dgNerveHomotopy_h (α : DGNatTrans F G) : (dgNerveHomotopy α).h = dgNerveCylinder α := rfl

/-- Mapping the edge `nerve.edgeMk α` of `nerve (DGFunctor R C D)` along `DGFunctor.nerveToIhom`
gives the edge of `(ihom (dgNerve R C)).obj (dgNerve R D)` classifying `α.dgNerveHomotopy` under
`SSet.ihomEdgeEquiv`. -/
@[simp]
theorem nerveToIhom_map_edgeMk (α : DGNatTrans F G) :
    ((nerve.edgeMk (x := (⟨F⟩ : DGFunctor R C D)) (y := ⟨G⟩) α).map
      (DGFunctor.nerveToIhom R C D)).ofEq
        (DGFunctor.nerveToIhom_app_nerveEquiv_symm ⟨F⟩)
        (DGFunctor.nerveToIhom_app_nerveEquiv_symm ⟨G⟩) =
      (ihomEdgeEquiv F.mapDGNerve G.mapDGNerve).symm (dgNerveHomotopy α) := by
  apply (ihomEdgeEquiv F.mapDGNerve G.mapDGNerve).injective
  rw [Equiv.apply_symm_apply]; apply RelativeMorphism.Homotopy.ext
  have he : (ihomEdgeOfDGNatTrans α).edge = (DGFunctor.nerveToIhom R C D).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (X₀ := (⟨F⟩ : DGFunctor R C D)) (X₁ := ⟨G⟩) α) := rfl
  change (ihomEdgeEquiv F.mapDGNerve G.mapDGNerve (ihomEdgeOfDGNatTrans α)).h = _
  rw [ihomEdgeEquiv_apply_h, he, dgNerveHomotopy_h]
  exact (dgNerveCylinder_eq_uncurry α).symm

private lemma asOrderHom_verticalEdge_snd {K : SSet} (v : K _⦋0⦌) :
    stdSimplex.asOrderHom (SSet.verticalEdge v).2 = OrderHom.id := by
  apply OrderHom.ext; funext k; fin_cases k
  · change (SSet.verticalEdge v).2 0 = 0; rw [SSet.verticalEdge_snd, stdSimplex.edge_apply_zero]
  · change (SSet.verticalEdge v).2 1 = 1; rw [SSet.verticalEdge_snd, stdSimplex.edge_apply_one]

/-- Evaluating `α.dgNerveCylinder` on the vertical edge over `X : C` yields the `1`-simplex
`(dgNerve.edgeMk R D ⟨α.dgApp X, ...⟩).edge` of `dgNerve R D` classified by `α.dgApp X`. -/
theorem dgNerveCylinder_app_verticalEdge (α : DGNatTrans F G) (X : C) :
    (dgNerveCylinder α).app (op ⦋1⦌) (SSet.verticalEdge ((dgNerveEquiv R C).symm X)) =
      (dgNerve.edgeMk R D ⟨α.dgApp X, α.dgApp_mem_dgCycles X⟩).edge := by
  rw [dgNerveCylinder_def, asOrderHom_verticalEdge_snd, SSet.verticalEdge_fst,
    dgNerveEquiv_symm_apply, dgNerve.edgeMk_edge]
  let s : Simplex R D 1 := DGFunctor.evalSimplex
    (ComposableArrows.mk₁ (X₀ := (⟨F⟩ : DGFunctor R C D)) (X₁ := ⟨G⟩) α)
    OrderHom.id ((dgNerve R C).σ 0 (Simplex.vertex X))
  obtain ⟨c, hc⟩ := Simplex.exists_edge_eq s rfl rfl
  rw [show DGFunctor.evalSimplex _ _ _ = s from rfl, ← hc]; congr 1; apply Subtype.ext
  have heq1 := congr_arg_heq
    (fun y : Simplex R D 1 ↦ y.coh 0 1 ∅ 0 (by decide) (empty_subset _) (by simp)) hc
  rw [Simplex.edge_coh_zero_one] at heq1
  refine (eq_of_heq heq1).trans ?_
  dsimp only [s, DGFunctor.evalSimplex_coh, OrderHom.id_coe, id_eq]
  have hidX : (((dgNerve R C).σ 0 (Simplex.vertex X)).coh 0 1 ∅ 0
      (by decide) (empty_subset _) (by simp)) ≍ dgId R X :=
    heq_of_eq (dgNerve.coh_σ_vertex R C X)
  have hmk₁ : (ComposableArrows.mk₁ (X₀ := (⟨F⟩ : DGFunctor R C D)) (X₁ := ⟨G⟩) α).map
      (homOfLE (x := (0 : Fin 2)) (y := 1) (by decide)) = α := by simp
  have key : ∀ (U V : C), U = X → V = X → ∀ (f : DGHom R 0 U V), f ≍ dgId R X →
      dgComp R (F.dgMap 0 f)
        (((ComposableArrows.mk₁ (X₀ := (⟨F⟩ : DGFunctor R C D)) (X₁ := ⟨G⟩) α).map
          (homOfLE (x := (0 : Fin 2)) (y := 1) (by decide))).dgApp V)
        (add_zero 0) ≍ α.dgApp X := by
    rintro U V rfl rfl f hf; obtain rfl := eq_of_heq hf
    exact heq_of_eq (by rw [F.dgMap_dgId, hmk₁, dgId_dgComp])
  exact eq_of_heq (key _ _ rfl rfl _ hidX)

end CylinderHomotopy

end

end DGNatTrans

end
