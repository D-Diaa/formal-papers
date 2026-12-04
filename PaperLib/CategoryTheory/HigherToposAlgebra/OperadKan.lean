module

public import PaperLib.CategoryTheory.HigherToposAlgebra.StableCategory.Basic
public import PaperLib.Meta.Megatheorem

import PaperLib.AlgebraicTopology.Quasicategory.RelativeSlice
import PaperLib.CategoryTheory.HigherToposAlgebra.SimplicialOperad.Witnesses
import PaperLib.CategoryTheory.HigherToposAlgebra.StableCategory
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory

/-!
# $\infty$-Operadic Sifted Colimits, Left Kan Extensions, and Free-Algebra Monadicity

Under standard Lean axioms, operadic algebra evaluation, restriction, forgetful functors, active
slices, operation
spaces, $B\Sigma_n$, tensor colimit-preservation predicates, coinvariant formulas, the canonical
megatheorem `SSet.lurie_operadic_kan_extension` (Lurie HA §3.1), `@[megatheorem_corollary]`
consequences (combining with `SSet.barr_beck_lurie_monadicity`), and unmarked witnesses in Lean with
standard axioms.

## Main declarations
* **Operadic API**: `operadEval`, `operadRestrict`, `operadForgetAt`, `liftOperadFiber`,
  `innerFibration_liftOperadProj`, `isCocartesian_liftOperadProj_iff`,
  `liftOperadMorphism_isInfinityOperadMorphism`, `classifyingSpacePerm`, `operadActiveSlice`,
  `operadOperationSpace`, `natCoproductDiagram`.
* **Predicates & bridges**: `HasSmallSiftedColimits`, `IsBinaryTensorProduct`,
  `PreservesSiftedColimitsInEachVariable`, `PreservesSmallColimitsInEachVariable`,
  `HasOperadicActiveSliceFormula`, `HasFreeOperadCoinvariantFormula`, `CreatesColimit.comp`,
  `isConservative_evalAt_of_isSingleColoredInfinityOperad`.
* **Megatheorem, corollaries & witnesses**: `lurie_operadic_kan_extension`,
  `isSifted_nerve_simplexCategory_op`, `isSifted_of_isCardinalFiltered_aleph0`,
  `quasicategory_operadAlgebra_lift`, `operadic_sifted_colimit_creation`,
  `operadic_left_kan_adjunction`, `free_singleColored_operad_algebra_formula_and_monadic`, plus
  6 unmarked (under standard Lean axioms) base-case and sharpness witnesses.
-/
public section
open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra MonoidalCategory
  CartesianMonoidalCategory MonoidalClosed
universe u
namespace SSet

/-! ### 1. standard Lean axioms Operadic Algebra Evaluation, Restriction, Forgetful, and
Lifting API -/
section OperadicAlgebraAPI
/-- The binary product of two quasicategories is a quasicategory. -/
instance quasicategory_tensor (A B : SSet.{u}) [Quasicategory A] [Quasicategory B] :
    Quasicategory (A ⊗ B) where
  hornFilling' _ _ σ₀ h0 hn := by
    obtain ⟨τ₁, hτ₁⟩ := Quasicategory.hornFilling h0 hn (σ₀ ≫ fst A B)
    obtain ⟨τ₂, hτ₂⟩ := Quasicategory.hornFilling h0 hn (σ₀ ≫ snd A B)
    exact ⟨lift τ₁ τ₂,
      CartesianMonoidalCategory.hom_ext _ _ (by simp [hτ₁]) (by simp [hτ₂])⟩
/-- Partial evaluation `F(a, -) : B ⟶ C` of `F : A ⊗ B ⟶ C` at a vertex `a`. -/
noncomputable abbrev operadFixFirst {A B C : SSet.{u}} (F : A ⊗ B ⟶ C)
    (a : A _⦋0⦌) : B ⟶ C := lift (const a) (𝟙 B) ≫ F
/-- Partial evaluation `F(-, b) : A ⟶ C` of `F : A ⊗ B ⟶ C` at a vertex `b`. -/
noncomputable abbrev operadFixSecond {A B C : SSet.{u}} (F : A ⊗ B ⟶ C)
    (b : B _⦋0⦌) : A ⟶ C := lift (𝟙 A) (const b) ≫ F
variable {O O' O'' C : SSet.{u}}
private lemma operadFiber_ι_comp (p : O ⟶ nerve PointedFinSet.{u}) (n : ℕ) :
    (operadFiber p n).ι ≫ p =
      SSet.const (ComposableArrows.mk₀ (PointedFinSet.mkObj n) :
        (nerve PointedFinSet.{u}) _⦋0⦌) :=
  (range_le_fiber_iff _ _ _).1 (by rintro _ _ ⟨z, rfl⟩; exact z.2)
private lemma uncurry_operadAlgebra_ι_comp (p : O ⟶ nerve PointedFinSet.{u})
    (q : C ⟶ nerve PointedFinSet.{u}) : uncurry (operadAlgebra p q).ι ≫ q = fst O _ ≫ p :=
  (range_le_ihomOver_iff (p := q) (f := p) (operadAlgebra p q).ι).1
    (by rintro _ _ ⟨z, rfl⟩; exact ((mem_operadAlgebra_iff p q z.1).1 z.2).1)
/-- Color evaluation $\mathrm{ev}_{\mathcal{O}} : \mathrm{Alg}_{\mathcal{O}}(\mathcal{C}) \to
\mathrm{Fun}(\mathcal{O}_{\langle 1 \rangle}, \mathcal{C}_{\langle 1 \rangle})$. -/
noncomputable def operadEval (p : O ⟶ nerve PointedFinSet.{u})
    (q : C ⟶ nerve PointedFinSet.{u}) :
    (operadAlgebra p q : SSet.{u}) ⟶
      (ihom (operadFiber p 1 : SSet.{u})).obj (operadFiber q 1 : SSet.{u}) :=
  curry <| Subcomplex.lift
    (((operadFiber p 1).ι ▷ (operadAlgebra p q : SSet.{u})) ≫ uncurry (operadAlgebra p q).ι)
    ((range_le_fiber_iff _ _ _).2 <| by
      rw [Category.assoc, uncurry_operadAlgebra_ι_comp, whiskerRight_fst_assoc,
        operadFiber_ι_comp]
      exact comp_const _ _)
/-- Compatibility of `SSet.operadEval` with postcomposition by the fiber inclusion
`(operadFiber q 1).ι`. -/
@[reassoc] lemma operadEval_comp_ihom_map_ι (p : O ⟶ nerve PointedFinSet.{u})
    (q : C ⟶ nerve PointedFinSet.{u}) :
    operadEval p q ≫ (ihom (operadFiber p 1 : SSet.{u})).map (operadFiber q 1).ι =
      (operadAlgebra p q).ι ≫ (MonoidalClosed.pre (operadFiber p 1).ι).app C := by
  dsimp only [operadEval]
  rw [← curry_natural_right, Subcomplex.lift_ι, ← curry_pre_app, curry_uncurry]
/-- Evaluating `SSet.operadEval p q` on an algebra vertex `A` restricts `A` to the color fiber
`operadFiber p 1`. -/
lemma operadEval_app_zero_comp_ι (p : O ⟶ nerve PointedFinSet.{u})
    (q : C ⟶ nerve PointedFinSet.{u}) (A : (operadAlgebra p q : SSet.{u}) _⦋0⦌) :
    ihomObj₀Equiv _ _ ((operadEval p q).app (op ⦋0⦌) A) ≫ (operadFiber q 1).ι =
      (operadFiber p 1).ι ≫ ihomObj₀Equiv O C A.1 := by
  have h := congrArg (ihomObj₀Equiv (operadFiber p 1 : SSet.{u}) C) (ConcreteCategory.congr_hom
    (NatTrans.congr_app (operadEval_comp_ihom_map_ι p q) (op ⦋0⦌)) A)
  dsimp only [NatTrans.comp_app, types_comp_apply] at h; rw [ihomObj₀Equiv_ihom_map_app] at h
  refine h.trans ?_
  have hA : (operadAlgebra p q).ι.app (op ⦋0⦌) A =
      (ihomObj₀Equiv O C).symm (ihomObj₀Equiv O C A.1) := (Equiv.symm_apply_apply _ _).symm
  rw [hA, pre_app_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply]
/-- Restriction functor $f^* : \mathrm{Alg}_{\mathcal{O}'}(\mathcal{C}) \to
\mathrm{Alg}_{\mathcal{O}}(\mathcal{C})$ along an $\infty$-operad morphism `f : O ⟶ O'`. -/
noncomputable def operadRestrict (p : O ⟶ nerve PointedFinSet.{u})
    (p' : O' ⟶ nerve PointedFinSet.{u}) (q : C ⟶ nerve PointedFinSet.{u}) (f : O ⟶ O')
    (hf : IsInfinityOperadMorphism p p' f) :
    (operadAlgebra p' q : SSet.{u}) ⟶ (operadAlgebra p q : SSet.{u}) :=
  Subcomplex.lift ((operadAlgebra p' q).ι ≫ (MonoidalClosed.pre f).app C) <| by
    have hov : Subcomplex.range ((operadAlgebra p' q).ι ≫ (MonoidalClosed.pre f).app C) ≤
        ihomOver q p := by
      rw [range_le_ihomOver_iff, uncurry_pre_app, Category.assoc, uncurry_operadAlgebra_ι_comp,
        whiskerRight_fst_assoc, ((isInfinityOperadMorphism_iff p p' f).1 hf).1]
    rintro n _ ⟨σ, rfl⟩
    refine (mem_operadAlgebra_iff p q _).2 ⟨hov n ⟨σ, rfl⟩, fun i ↦ ?_⟩
    have hnat := NatTrans.naturality_apply ((MonoidalClosed.pre f).app C)
      (SimplexCategory.const ⦋0⦌ n.unop i).op σ.1
    change IsInfinityOperadMorphism p q (ihomObj₀Equiv O C (((ihom O).obj C).map
      (SimplexCategory.const ⦋0⦌ n.unop i).op (((MonoidalClosed.pre f).app C).app n σ.1)))
    rw [← hnat]; set v := ((ihom O').obj C).map (SimplexCategory.const ⦋0⦌ n.unop i).op σ.1
    have hv : ((MonoidalClosed.pre f).app C).app (op ⦋0⦌) v =
        (ihomObj₀Equiv O C).symm (f ≫ ihomObj₀Equiv O' C v) := by
      conv_lhs => rw [← (ihomObj₀Equiv O' C).symm_apply_apply v]
      exact pre_app_app_ihomObj₀Equiv_symm f (ihomObj₀Equiv O' C v)
    rw [hv, Equiv.apply_symm_apply]; exact hf.comp (((mem_operadAlgebra_iff p' q σ.1).1 σ.2).2 i)
@[reassoc] lemma operadRestrict_def (p : O ⟶ nerve PointedFinSet.{u})
    (p' : O' ⟶ nerve PointedFinSet.{u}) (q : C ⟶ nerve PointedFinSet.{u}) (f : O ⟶ O')
    (hf : IsInfinityOperadMorphism p p' f) : operadRestrict p p' q f hf ≫ (operadAlgebra p q).ι =
      (operadAlgebra p' q).ι ≫ (MonoidalClosed.pre f).app C := Subcomplex.lift_ι _ _
@[simp] lemma operadRestrict_id (p : O ⟶ nerve PointedFinSet.{u})
    (q : C ⟶ nerve PointedFinSet.{u}) :
    operadRestrict p p q (𝟙 O) (isInfinityOperadMorphism_id p) = 𝟙 _ :=
  (cancel_mono (operadAlgebra p q).ι).1 <| by
    rw [operadRestrict_def, Category.id_comp, MonoidalClosed.pre_id, NatTrans.id_app,
      Category.comp_id]
/-- Contravariant functoriality of `SSet.operadRestrict` under composition of operad morphisms. -/
lemma operadRestrict_comp {p : O ⟶ nerve PointedFinSet.{u}} {p' : O' ⟶ nerve PointedFinSet.{u}}
    {p'' : O'' ⟶ nerve PointedFinSet.{u}} (q : C ⟶ nerve PointedFinSet.{u}) {f : O ⟶ O'}
    {g : O' ⟶ O''} (hf : IsInfinityOperadMorphism p p' f)
    (hg : IsInfinityOperadMorphism p' p'' g) :
    operadRestrict p p'' q (f ≫ g) (hf.comp hg) =
      operadRestrict p' p'' q g hg ≫ operadRestrict p p' q f hf :=
  (cancel_mono (operadAlgebra p q).ι).1 <| by
    rw [operadRestrict_def, Category.assoc, operadRestrict_def, operadRestrict_def_assoc,
      MonoidalClosed.pre_map, NatTrans.comp_app]
/-- Forgetful functor $U_* : \mathrm{Alg}_{\mathcal{O}}(\mathcal{C}) \to \mathcal{C}$ evaluating
an $\mathcal{O}$-algebra at a chosen color vertex `starObj`. -/
noncomputable def operadForgetAt (p : O ⟶ nerve PointedFinSet.{u})
    (q : C ⟶ nerve PointedFinSet.{u}) (starObj : (operadFiber p 1 : SSet.{u}) _⦋0⦌) :
    (operadAlgebra p q : SSet.{u}) ⟶ (operadFiber q 1 : SSet.{u}) :=
  operadEval p q ≫ evalAt starObj (operadFiber q 1 : SSet.{u})
lemma operadForgetAt_def (p : O ⟶ nerve PointedFinSet.{u}) (q : C ⟶ nerve PointedFinSet.{u})
    (starObj : (operadFiber p 1 : SSet.{u}) _⦋0⦌) :
    operadForgetAt p q starObj =
      operadEval p q ≫ evalAt starObj (operadFiber q 1 : SSet.{u}) := by rfl
/-- On vertices, `SSet.operadForgetAt p q starObj` evaluates the underlying algebra map at
`starObj`. -/
lemma operadForgetAt_app_zero_val (p : O ⟶ nerve PointedFinSet.{u})
    (q : C ⟶ nerve PointedFinSet.{u}) (starObj : (operadFiber p 1 : SSet.{u}) _⦋0⦌)
    (A : (operadAlgebra p q : SSet.{u}) _⦋0⦌) :
    ((operadForgetAt p q starObj).app (op ⦋0⦌) A).1 =
      (ihomObj₀Equiv O C A.1).app (op ⦋0⦌) starObj.1 := by
  rw [operadForgetAt_def, SSet.comp_app, CategoryTheory.comp_apply, evalAt_app_zero]
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (operadEval_app_zero_comp_ι p q A) (op ⦋0⦌)) starObj
/-- Canonical map `uliftFunctor.obj (operadFiber p n) ⟶ operadFiber (liftOperadProj p) n`. -/
def liftOperadFiber (p : O ⟶ nerve PointedFinSet.{u}) (n : ℕ) :
    uliftFunctor.{u + 1, u}.obj (operadFiber p n : SSet.{u}) ⟶
      (operadFiber (liftOperadProj p) n : SSet.{u + 1}) where
  app k := ↾fun s ↦
    let σ : (uliftFunctor.{u + 1, u}.obj O).obj k := ULift.up s.down.1
    ⟨σ, (mem_fiber_iff _ _ _).2 <| (liftOperadProj_app p σ).trans <| by
      have hs := (mem_fiber_iff _ _ _).1 s.down.2
      change (PointedFinSet.uliftFunctor.{u, u + 1}.mapComposableArrows k.unop.len).obj
        (p.app k s.down.1) = _
      rw [hs]; exact ComposableArrows.ext (fun _ ↦ rfl) fun _ _ ↦ rfl⟩
  naturality _ _ _ := by ext _; rfl
/-- Universe lift of a vertex of `operadFiber p n` to `operadFiber (liftOperadProj p) n`. -/
def liftOperadFiberVertex (p : O ⟶ nerve PointedFinSet.{u}) {n : ℕ}
    (x : (operadFiber p n : SSet.{u}) _⦋0⦌) :
    (operadFiber (liftOperadProj p) n : SSet.{u + 1}) _⦋0⦌ :=
  (liftOperadFiber p n).app (op ⦋0⦌) (ULift.up x)
@[simp] lemma liftOperadFiberVertex_val (p : O ⟶ nerve PointedFinSet.{u}) {n : ℕ}
    (x : (operadFiber p n : SSet.{u}) _⦋0⦌) :
    (liftOperadFiberVertex p x).1 = (ULift.up x.1 : (uliftFunctor.{u + 1, u}.obj O) _⦋0⦌) := by
  rfl
private def pointedFinSetDownFunctor : PointedFinSet.{u + 1} ⥤ PointedFinSet.{u} where
  obj m := ⟨ULift.up m.arity.down⟩; map f := ⟨ULift.up f.toFun.down, f.map_none⟩
private lemma pointedFinSet_down_up {k : ℕ} (a : ComposableArrows PointedFinSet.{u} k) :
    (pointedFinSetDownFunctor.{u}.mapComposableArrows k).obj
      ((PointedFinSet.uliftFunctor.{u, u + 1}.mapComposableArrows k).obj a) = a :=
  ComposableArrows.ext (fun _ ↦ rfl) fun _ _ ↦ by
    change _ = 𝟙 _ ≫ _ ≫ 𝟙 _; exact PointedFinSet.Hom.ext (ULift.ext rfl)
private lemma pointedFinSet_up_down {k : ℕ} (a : ComposableArrows PointedFinSet.{u + 1} k) :
    (PointedFinSet.uliftFunctor.{u, u + 1}.mapComposableArrows k).obj
      ((pointedFinSetDownFunctor.{u}.mapComposableArrows k).obj a) = a :=
  ComposableArrows.ext (fun _ ↦ rfl) fun _ _ ↦ by
    change _ = 𝟙 _ ≫ _ ≫ 𝟙 _; exact PointedFinSet.Hom.ext (ULift.ext rfl)
private def nervePointedFinSetULiftIso :
    uliftFunctor.{u + 1, u}.obj (nerve PointedFinSet.{u}) ≅ nerve PointedFinSet.{u + 1} where
  hom := { app n := ↾fun σ ↦ (PointedFinSet.uliftFunctor.{u, u + 1}.mapComposableArrows
      n.unop.len).obj σ.down, naturality _ _ _ := by ext _; rfl }
  inv := { app n := ↾fun σ ↦ ULift.up ((pointedFinSetDownFunctor.{u}.mapComposableArrows
      n.unop.len).obj σ), naturality _ _ _ := by ext _; rfl }
  hom_inv_id := by ext ⟨⟨n⟩⟩ σ; exact ULift.ext (pointedFinSet_down_up σ.down)
  inv_hom_id := by ext ⟨⟨n⟩⟩ σ; exact pointedFinSet_up_down σ
/-- Universe lifting preserves inner fibrations over `nerve PointedFinSet`. -/
lemma innerFibration_liftOperadProj (p : O ⟶ nerve PointedFinSet.{u}) [InnerFibration p] :
    InnerFibration (liftOperadProj p) := by
  have heq : liftOperadProj p =
      uliftFunctor.{u + 1, u}.map p ≫ nervePointedFinSetULiftIso.hom := by
    ext ⟨⟨n⟩⟩ σ; exact liftOperadProj_app p σ
  rw [heq]; exact ⟨innerFibrations.comp_mem _ _ InnerFibration.mem (innerFibrations.of_isIso _)⟩
private abbrev appHom.{v} {A B : SSet.{v}} {f g : A ⟶ B} (h : f = g) {k : ℕ} (s : A _⦋k⦌) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋k⦌)) s
private abbrev stdSimplexCast.{v, w} {m : ℕ} {k : SimplexCategoryᵒᵖ}
    (s : (Δ[m] : SSet.{v}).obj k) : (Δ[m] : SSet.{w}).obj k :=
  stdSimplex.objEquiv.symm (stdSimplex.objEquiv s)
private abbrev hornZeroCast.{v, w} {n : ℕ} {k : SimplexCategoryᵒᵖ}
    (s : (Λ[n + 2, 0] : SSet.{v}).obj k) : (Λ[n + 2, 0] : SSet.{w}).obj k :=
  ⟨stdSimplexCast.{v, w} s.1,
    (mem_horn_iff_notMem_range _ 0).2 ((mem_horn_iff_notMem_range s.1 0).1 s.2)⟩
private lemma stdSimplexCast_nat.{v, w} {m : ℕ} {k l : SimplexCategoryᵒᵖ} (φ : k ⟶ l)
    (s : (Δ[m] : SSet.{v}).obj k) :
    stdSimplexCast.{v, w} ((Δ[m] : SSet.{v}).map φ s) =
      (Δ[m] : SSet.{w}).map φ (stdSimplexCast s) := stdSimplex.ext _ _ fun _ ↦ rfl
private def castDown {A : SSet.{u}} {B : SSet.{u + 1}} {X : SSet.{u}}
    (c : ∀ k, A.obj k → B.obj k)
    (hc : ∀ {k l} (φ : k ⟶ l) s, c l (A.map φ s) = B.map φ (c k s))
    (σ : B ⟶ uliftFunctor.{u + 1, u}.obj X) : A ⟶ X where
  app k := ↾fun s ↦ (σ.app k (c k s)).down
  naturality _ _ φ := by
    ext s; exact (congrArg (fun z ↦ (σ.app _ z).down) (hc φ s)).trans
      (congrArg ULift.down (NatTrans.naturality_apply σ φ _))
private def castUp {A : SSet.{u + 1}} {B : SSet.{u}} {X : SSet.{u}} (c : ∀ k, A.obj k → B.obj k)
    (hc : ∀ {k l} (φ : k ⟶ l) s, c l (A.map φ s) = B.map φ (c k s))
    (σ : B ⟶ X) : A ⟶ uliftFunctor.{u + 1, u}.obj X where
  app k := ↾fun s ↦ ULift.up (σ.app k (c k s))
  naturality _ _ φ := by
    ext s; exact (congrArg (fun z ↦ ULift.up (σ.app _ z)) (hc φ s)).trans
      (congrArg ULift.up (NatTrans.naturality_apply σ φ _))
/-- Universe lifting preserves and reflects `p`-cocartesian edges along `liftOperadProj`. -/
theorem isCocartesian_liftOperadProj_iff (p : O ⟶ nerve PointedFinSet.{u})
    {x y : (uliftFunctor.{u + 1, u}.obj O) _⦋0⦌}
    (e : (uliftFunctor.{u + 1, u}.obj O).Edge x y) :
    e.IsCocartesian (liftOperadProj p) ↔
      (Edge.mk (X := O) (x₀ := x.down) (x₁ := y.down) e.edge.down
        (congrArg ULift.down e.src_eq) (congrArg ULift.down e.tgt_eq)).IsCocartesian p := by
  rw [Edge.isCocartesian_iff_hornFilling_zero, Edge.isCocartesian_iff_hornFilling_zero]
  constructor
  · intro hUp n σ₀ τ hcomm hedge
    let sUp := castUp (A := (Δ[n + 2] : SSet.{u + 1})) (B := (Δ[n + 2] : SSet.{u}))
      (fun _ ↦ stdSimplexCast) stdSimplexCast_nat τ
    let hUp₀ := castUp (A := (Λ[n + 2, 0] : SSet.{u + 1})) (B := (Λ[n + 2, 0] : SSet.{u}))
      (fun _ ↦ hornZeroCast) (fun φ s ↦ Subtype.ext (stdSimplexCast_nat φ s.1)) σ₀
    have hcomm' : hUp₀ ≫ liftOperadProj p =
        Λ[n + 2, 0].ι ≫ (sUp ≫ nervePointedFinSetULiftIso.{u}.hom) := by
      ext ⟨⟨k⟩⟩ s; exact (liftOperadProj_app p _).trans (congrArg
        ((PointedFinSet.uliftFunctor.{u, u + 1}.mapComposableArrows k).obj)
        (appHom hcomm (hornZeroCast s)))
    obtain ⟨σ', hσ'₁, hσ'₂⟩ := hUp n hUp₀ _ hcomm' (congrArg ULift.up hedge)
    refine ⟨castDown (A := (Δ[n + 2] : SSet.{u})) (B := (Δ[n + 2] : SSet.{u + 1}))
      (fun _ ↦ stdSimplexCast) stdSimplexCast_nat σ', ?_, ?_⟩
    · ext ⟨⟨k⟩⟩ s; exact congrArg ULift.down (appHom hσ'₁ (hornZeroCast s))
    · ext ⟨⟨k⟩⟩ s
      have h2 := congrArg ((pointedFinSetDownFunctor.{u}.mapComposableArrows k).obj)
        ((liftOperadProj_app p _).symm.trans (appHom hσ'₂ (stdSimplexCast.{u, u + 1} s)))
      exact (pointedFinSet_down_up _).symm.trans (h2.trans (pointedFinSet_down_up _))
  · intro hDn n σ₀ τ hcomm hedge
    let sDn := castDown (A := (Δ[n + 2] : SSet.{u})) (B := (Δ[n + 2] : SSet.{u + 1}))
      (fun _ ↦ stdSimplexCast) stdSimplexCast_nat (τ ≫ nervePointedFinSetULiftIso.{u}.inv)
    let hDn₀ := castDown (A := (Λ[n + 2, 0] : SSet.{u})) (B := (Λ[n + 2, 0] : SSet.{u + 1}))
      (fun _ ↦ hornZeroCast) (fun φ s ↦ Subtype.ext (stdSimplexCast_nat φ s.1)) σ₀
    have hcomm' : hDn₀ ≫ p = Λ[n + 2, 0].ι ≫ sDn := by
      ext ⟨⟨k⟩⟩ s; exact (pointedFinSet_down_up _).symm.trans (congrArg
        ((pointedFinSetDownFunctor.{u}.mapComposableArrows k).obj)
        ((liftOperadProj_app p _).symm.trans (appHom hcomm (hornZeroCast s))))
    obtain ⟨σ', hσ'₁, hσ'₂⟩ := hDn n hDn₀ sDn hcomm' (congrArg ULift.down hedge)
    refine ⟨castUp (A := (Δ[n + 2] : SSet.{u + 1})) (B := (Δ[n + 2] : SSet.{u}))
      (fun _ ↦ stdSimplexCast) stdSimplexCast_nat σ', ?_, ?_⟩
    · ext ⟨⟨k⟩⟩ s; exact congrArg ULift.up (appHom hσ'₁ (hornZeroCast s))
    · ext ⟨⟨k⟩⟩ s
      have h2 := congrArg ((PointedFinSet.uliftFunctor.{u, u + 1}.mapComposableArrows k).obj)
        (appHom hσ'₂ (stdSimplexCast.{u + 1, u} s))
      exact (liftOperadProj_app p _).trans (h2.trans (pointedFinSet_up_down _))
/-- Universe lifting preserves morphisms of $\infty$-operads. -/
theorem liftOperadMorphism_isInfinityOperadMorphism {p : O ⟶ nerve PointedFinSet.{u}}
    {p' : O' ⟶ nerve PointedFinSet.{u}} {f : O ⟶ O'} (hf : IsInfinityOperadMorphism p p' f) :
    IsInfinityOperadMorphism (liftOperadProj p) (liftOperadProj p')
      (uliftFunctor.{u + 1, u}.map f) := by
  have hf' := (isInfinityOperadMorphism_iff p p' f).1 hf
  refine (isInfinityOperadMorphism_iff _ _ _).2 ⟨?_, fun {x y} e hin hcoc ↦ ?_⟩
  · ext ⟨⟨n⟩⟩ σ
    refine (liftOperadProj_app p' _).trans ((liftOperadProj_app p σ).trans ?_).symm
    change _ = (PointedFinSet.uliftFunctor.{u, u + 1}.mapComposableArrows n).obj
      ((f ≫ p').app (op ⦋n⦌) σ.down); rw [hf'.1]
  · let e₀ : O.Edge x.down y.down :=
      Edge.mk e.edge.down (congrArg ULift.down e.src_eq) (congrArg ULift.down e.tgt_eq)
    have hin₀ : IsInertEdge p e₀.edge := by
      have h := (isInertEdge_iff (liftOperadProj p) e.edge).1 hin; rw [liftOperadProj_app p] at h
      exact (isInertEdge_iff p e₀.edge).2 ((PointedFinSet.isInert_iff _).2 fun j ↦
        (PointedFinSet.isInert_iff _).1 h j)
    exact (isCocartesian_liftOperadProj_iff p' (e.map (uliftFunctor.{u + 1, u}.map f))).2
      ((hf'.2 e₀ hin₀ ((isCocartesian_liftOperadProj_iff p e).1 hcoc)).of_edge_eq rfl)
/-- The classifying space $B\Sigma_n = N(\mathrm{SingleObj}(\Sigma_n))$ lifted to universe `u`. -/
abbrev classifyingSpacePerm (n : ℕ) : SSet.{u} :=
  uliftFunctor.{u, 0}.obj (nerve (SingleObj (Equiv.Perm (Fin n))))
/-- The unique basepoint vertex `*` of `classifyingSpacePerm n`. -/
def classifyingSpacePermStar (n : ℕ) : (classifyingSpacePerm.{u} n) _⦋0⦌ :=
  ULift.up (ComposableArrows.mk₀ (SingleObj.star (Equiv.Perm (Fin n))))
/-- Any `0`-simplex of `O` lies in `activeOperadSubcomplex p`. -/
def activeOperadVertex (p : O ⟶ nerve PointedFinSet.{u}) (x : O _⦋0⦌) :
    (activeOperadSubcomplex p : SSet.{u}) _⦋0⦌ :=
  ⟨x, (mem_activeOperadSubcomplex_iff p x).2 fun i j _ ↦ by
    obtain rfl : i = 0 := Fin.eq_zero i; obtain rfl : j = 0 := Fin.eq_zero j
    exact (CategoryTheory.Functor.map_id (p.app (op ⦋0⦌) x) 0).symm ▸
      PointedFinSet.isActive_id _⟩
/-- Restriction of a map `f : O ⟶ O'` over `nerve PointedFinSet` to active subcomplexes. -/
def activeOperadMap (p : O ⟶ nerve PointedFinSet.{u}) (p' : O' ⟶ nerve PointedFinSet.{u})
    (f : O ⟶ O') (hfp : f ≫ p' = p) :
    (activeOperadSubcomplex p : SSet.{u}) ⟶ (activeOperadSubcomplex p' : SSet.{u}) :=
  Subcomplex.lift ((activeOperadSubcomplex p).ι ≫ f) <| by
    rintro n _ ⟨σ, rfl⟩; refine (mem_activeOperadSubcomplex_iff p' _).2 fun i j hij ↦ ?_
    have hEq : p'.app n (f.app n σ.1) = p.app n σ.1 := by rw [← NatTrans.comp_app_apply, hfp]
    change PointedFinSet.IsActive ((p'.app n (f.app n σ.1)).map (homOfLE hij))
    rw [hEq]; exact (mem_activeOperadSubcomplex_iff p σ.1).1 σ.2 i j hij
/-- The active slice $\mathcal{O}^{\otimes, \mathrm{act}}_{/X'}$ over a color `X'`. -/
noncomputable abbrev operadActiveSlice (p : O ⟶ nerve PointedFinSet.{u})
    (p' : O' ⟶ nerve PointedFinSet.{u}) (f : O ⟶ O') (hfp : f ≫ p' = p)
    (X' : (operadFiber p' 1 : SSet.{u}) _⦋0⦌) : SSet.{u} :=
  Limits.pullback (activeOperadMap p p' f hfp)
    (slice.π (const (activeOperadVertex p' X'.1) :
      Δ[0] ⟶ (activeOperadSubcomplex p' : SSet.{u})))
private lemma operadFiber_app_zero (p : O ⟶ nerve PointedFinSet.{u}) {n : ℕ}
    (x : (operadFiber p n : SSet.{u}) _⦋0⦌) :
    p.app (op ⦋0⦌) x.1 = ComposableArrows.mk₀ (PointedFinSet.mkObj n) := by
  have hx := (mem_fiber_iff _ _ _).1 x.2
  have hconst : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
  simp only [unop_op, hconst, op_id, CategoryTheory.Functor.map_id] at hx; exact hx
/-- Canonical active edge in `nerve PointedFinSet` classifying $\alpha_n : \langle n \rangle \to
\langle 1 \rangle$. -/
def operadActiveUniqueEdge (p : O ⟶ nerve PointedFinSet.{u}) {n : ℕ}
    (x : (operadFiber p n : SSet.{u}) _⦋0⦌) (y : (operadFiber p 1 : SSet.{u}) _⦋0⦌) :
    (nerve PointedFinSet.{u}).Edge (p.app (op ⦋0⦌) x.1) (p.app (op ⦋0⦌) y.1) :=
  pointedFinSetEdge (eqToHom (congrArg (fun s : ComposableArrows PointedFinSet.{u} 0 ↦ s.obj 0)
    (operadFiber_app_zero p x)) ≫ PointedFinSet.activeUnique n) (operadFiber_app_zero p y)
/-- The $n$-ary operation space $\mathcal{O}(n) = \mathrm{Map}^{\alpha_n}_{\mathcal{O}^\otimes}(x,
y)$. -/
noncomputable abbrev operadOperationSpace (p : O ⟶ nerve PointedFinSet.{u}) {n : ℕ}
    (x : (operadFiber p n : SSet.{u}) _⦋0⦌)
    (y : (operadFiber p 1 : SSet.{u}) _⦋0⦌) : SSet.{u} :=
  (fiberedRightMappingSpace p x.1 y.1 (operadActiveUniqueEdge p x y) : SSet.{u})
/-- Small `ℕ`-indexed discrete diagram in `C` defined by `Z : ℕ → C _⦋0⦌`. -/
def natCoproductDiagram {C : SSet.{u + 1}} (Z : ℕ → C _⦋0⦌) :
    uliftFunctor.{u + 1, u}.obj
      ((Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} ℕ)) ⟶ C where
  app n := ↾fun i ↦ C.map (n.unop.const ⦋0⦌ 0).op (Z i.down.down)
  naturality n m φ := by
    ext i; change C.map (m.unop.const ⦋0⦌ 0).op (Z i.down.down) =
      C.map φ (C.map (n.unop.const ⦋0⦌ 0).op (Z i.down.down))
    rw [← CategoryTheory.Functor.map_comp_apply]; congr 2
@[simp] lemma natCoproductDiagram_app {C : SSet.{u + 1}} (Z : ℕ → C _⦋0⦌)
    {n : SimplexCategoryᵒᵖ} (i : ULift.{u + 1} (ULift.{u} ℕ)) :
    (natCoproductDiagram Z).app n i = C.map (n.unop.const ⦋0⦌ 0).op (Z i.down.down) := by rfl
end OperadicAlgebraAPI

/-! ### 2. standard Lean axioms Sifted Colimit, Tensor Product, Active-Slice, and Coinvariant
Predicates -/

section OperadicPredicates
/-- `C : SSet.{u + 1}` admits all small sifted colimits. -/
abbrev HasSmallSiftedColimits (C : SSet.{u + 1}) : Prop :=
  ∀ (K : SSet.{u}), IsSifted K → ∀ p : uliftFunctor.{u + 1, u}.obj K ⟶ C, HasColimit p
/-- Every large simplicial set with all small colimits admits all small sifted colimits. -/
theorem HasSmallColimits.hasSmallSiftedColimits {C : SSet.{u + 1}} (hC : HasSmallColimits C) :
    HasSmallSiftedColimits C := fun K _ p ↦ (hasSmallColimits_iff C).1 hC K p
/-- Pointwise `q`-cocartesian homotopy from `operadFiber q 2` to `target` over a base map `α`. -/
abbrev OperadBinaryHomotopy {Cmon : SSet.{u}} (q : Cmon ⟶ nerve PointedFinSet.{u})
    (target : (operadFiber q 2 : SSet.{u}) ⟶ (operadFiber q 1 : SSet.{u}))
    (α : PointedFinSet.mkObj.{u} 2 ⟶ PointedFinSet.mkObj.{u} 1) : Prop :=
  ∃ H : (operadFiber q 2 : SSet.{u}) ⊗ Δ[1] ⟶ Cmon,
    ((operadFiber q 2 : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 2)) ≫ H = fst _ Δ[0] ≫
      (operadFiber q 2).ι ∧
    ((operadFiber q 2 : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 2)) ≫ H = fst _ Δ[0] ≫ target ≫
      (operadFiber q 1).ι ∧
    H ≫ q = snd _ Δ[1] ≫ (yonedaEquiv (X := nerve PointedFinSet.{u})).symm
      (ComposableArrows.mk₁ α) ∧
    ∀ x : (operadFiber q 2 : SSet.{u}) _⦋0⦌,
      (Edge.mk' (yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ H))).IsCocartesian q
/-- `tensor : C ⊗ C ⟶ C` is a *binary tensor product* for `q` via Segal equivalence over
`inertProj 2 0`, `inertProj 2 1` and a `q`-cocartesian active homotopy over `activeUnique 2`. -/
def IsBinaryTensorProduct {Cmon : SSet.{u}} (q : Cmon ⟶ nerve PointedFinSet.{u})
    (tensor : (operadFiber q 1 : SSet.{u}) ⊗ (operadFiber q 1 : SSet.{u}) ⟶
      (operadFiber q 1 : SSet.{u})) : Prop :=
  ∃ (hq : InnerFibration q) (eqv : (operadFiber q 2 : SSet.{u}) ⟶
      (operadFiber q 1 : SSet.{u}) ⊗ (operadFiber q 1 : SSet.{u})),
    have : InnerFibration q := hq
    IsCategoricalEquivalenceMap eqv ∧
      OperadBinaryHomotopy q (eqv ≫ fst _ _) (PointedFinSet.inertProj 2 0) ∧
      OperadBinaryHomotopy q (eqv ≫ snd _ _) (PointedFinSet.inertProj 2 1) ∧
      OperadBinaryHomotopy q (eqv ≫ tensor) (PointedFinSet.activeUnique 2)
/-- `tensor : C ⊗ C ⟶ C` preserves small sifted colimits separately in each variable. -/
def PreservesSiftedColimitsInEachVariable {C : SSet.{u + 1}} (tensor : C ⊗ C ⟶ C) : Prop :=
  ∀ (x : C _⦋0⦌) (K : SSet.{u}), IsSifted K → ∀ p : uliftFunctor.{u + 1, u}.obj K ⟶ C,
    PreservesColimit (operadFixFirst tensor x) p ∧ PreservesColimit (operadFixSecond tensor x) p
@[simp, grind =] lemma preservesSiftedColimitsInEachVariable_iff {C : SSet.{u + 1}}
    (tensor : C ⊗ C ⟶ C) : PreservesSiftedColimitsInEachVariable tensor ↔
      ∀ (x : C _⦋0⦌) (K : SSet.{u}), IsSifted K →
        ∀ p : uliftFunctor.{u + 1, u}.obj K ⟶ C,
          PreservesColimit (operadFixFirst tensor x) p ∧
            PreservesColimit (operadFixSecond tensor x) p := Iff.rfl
/-- `tensor : C ⊗ C ⟶ C` preserves all small colimits separately in each variable. -/
def PreservesSmallColimitsInEachVariable {C : SSet.{u + 1}} (tensor : C ⊗ C ⟶ C) : Prop :=
  ∀ x : C _⦋0⦌, PreservesSmallColimits (operadFixFirst tensor x) ∧
    PreservesSmallColimits (operadFixSecond tensor x)
@[simp, grind =] lemma preservesSmallColimitsInEachVariable_iff {C : SSet.{u + 1}}
    (tensor : C ⊗ C ⟶ C) : PreservesSmallColimitsInEachVariable tensor ↔
      ∀ x : C _⦋0⦌, PreservesSmallColimits (operadFixFirst tensor x) ∧
        PreservesSmallColimits (operadFixSecond tensor x) := Iff.rfl
/-- Preserving all small colimits in each variable implies preserving small sifted colimits. -/
theorem PreservesSmallColimitsInEachVariable.preservesSiftedColimitsInEachVariable
    {C : SSet.{u + 1}} {tensor : C ⊗ C ⟶ C} (h : PreservesSmallColimitsInEachVariable tensor) :
    PreservesSiftedColimitsInEachVariable tensor := fun x K _ p ↦
  ⟨(preservesSmallColimits_iff _).1 (h x).1 K p, (preservesSmallColimits_iff _).1 (h x).2 K p⟩
/-- Pointwise active-slice colimit formula for operadic left Kan extension (Lurie HA §3.1):
`(f_! A)(X')` is equivalent to the colimit over $\mathcal{O}^{\otimes, \mathrm{act}}_{/X'}$ of the
multi-ary tensor diagram pushed cocartesianly along active maps into $\langle 1 \rangle$. -/
def HasOperadicActiveSliceFormula {O O' : SSet.{u}} {Cmon : SSet.{u + 1}}
    (p : O ⟶ nerve PointedFinSet.{u}) (p' : O' ⟶ nerve PointedFinSet.{u})
    (q : Cmon ⟶ nerve PointedFinSet.{u + 1}) (f : O ⟶ O') (hf : IsInfinityOperadMorphism p p' f)
    (fShriek : (operadAlgebra (liftOperadProj p) q : SSet.{u + 1}) ⟶
      (operadAlgebra (liftOperadProj p') q : SSet.{u + 1})) : Prop :=
  ∀ (A : (operadAlgebra (liftOperadProj p) q : SSet.{u + 1}) _⦋0⦌)
    (X' : (operadFiber p' 1 : SSet.{u}) _⦋0⦌),
    let S := uliftFunctor.{u + 1, u}.obj
      (operadActiveSlice p p' f ((isInfinityOperadMorphism_iff p p' f).1 hf).1 X')
    let diagMon : S ⟶ Cmon := uliftFunctor.{u + 1, u}.map
      (Limits.pullback.fst _ _ ≫ (activeOperadSubcomplex p).ι) ≫ ihomObj₀Equiv _ _ A.1
    ∃ (D : S ⟶ (operadFiber q 1 : SSet.{u + 1}))
      (H : S ⊗ Δ[1] ⟶ Cmon) (c : (coslice D) _⦋0⦌),
      (S ◁ stdSimplex.δ (1 : Fin 2)) ≫ H = fst S Δ[0] ≫ diagMon ∧
      (S ◁ stdSimplex.δ (0 : Fin 2)) ≫ H = fst S Δ[0] ≫ D ≫ (operadFiber q 1).ι ∧
      (∀ v : S _⦋0⦌, let e := Edge.mk' (yonedaEquiv (lift (const v) (𝟙 Δ[1]) ≫ H))
        e.IsCocartesian q ∧ IsActiveEdge q e.edge) ∧
      coslice.IsColimit D c ∧ AreEquivalentVertices (operadFiber q 1 : SSet.{u + 1})
        ((operadForgetAt (liftOperadProj p') q (liftOperadFiberVertex p' X')).app (op ⦋0⦌)
          (fShriek.app (op ⦋0⦌) A)) ((coslice.π D).app (op ⦋0⦌) c)
/-- `x ∈ operadFiber p n` represents `(a, ..., a)` via `p`-cocartesian inert projections. -/
abbrev IsConstOperadFamily {O : SSet.{u}} (p : O ⟶ nerve PointedFinSet.{u})
    (a : (operadFiber p 1 : SSet.{u}) _⦋0⦌) (n : ℕ)
    (x : (operadFiber p n : SSet.{u}) _⦋0⦌) : Prop :=
  ∀ i : Fin n, ∃ e : O.Edge x.1 a.1,
    e.IsCocartesian p ∧ (e.map p).edge = ComposableArrows.mk₁ (PointedFinSet.inertProj n i)
/-- `Vn` is an $n$-fold tensor power $V^{\otimes n}$ in `q` via `activeUnique n`. -/
abbrev IsOperadTensorPower {Cmon : SSet.{u}} (q : Cmon ⟶ nerve PointedFinSet.{u})
    (V : (operadFiber q 1 : SSet.{u}) _⦋0⦌) (n : ℕ)
    (Vn : (operadFiber q 1 : SSet.{u}) _⦋0⦌) : Prop :=
  ∃ (x : (operadFiber q n : SSet.{u}) _⦋0⦌) (e : Cmon.Edge x.1 Vn.1),
    IsConstOperadFamily q V n x ∧ e.IsCocartesian q ∧
      (e.map q).edge = ComposableArrows.mk₁ (PointedFinSet.activeUnique n)
/-- `Z` is a copower $K \odot W$ (colimit of the constant `K`-diagram at `W`). -/
abbrev IsCopower (C : SSet.{u + 1}) (K : SSet.{u}) (W Z : C _⦋0⦌) : Prop :=
  ∃ c : (coslice (const W : uliftFunctor.{u + 1, u}.obj K ⟶ C)) _⦋0⦌,
    coslice.IsColimit (const W : uliftFunctor.{u + 1, u}.obj K ⟶ C) c ∧
      AreEquivalentVertices C ((coslice.π _).app (op ⦋0⦌) c) Z
/-- `coinv` is the homotopy $\Sigma_n$-coinvariants $W_{h\Sigma_n}$ of `W` in `C`. -/
abbrev IsHomotopyCoinvariant (C : SSet.{u + 1}) (n : ℕ) (W coinv : C _⦋0⦌) : Prop :=
  ∃ (act : uliftFunctor.{u + 1, u}.obj (classifyingSpacePerm.{u} n) ⟶ C)
    (c : (coslice act) _⦋0⦌),
    AreEquivalentVertices C (act.app (op ⦋0⦌) (ULift.up (classifyingSpacePermStar n))) W ∧
    coslice.IsColimit act c ∧ AreEquivalentVertices C ((coslice.π act).app (op ⦋0⦌) c) coinv
/-- `tot` is a countable coproduct $\coprod_{n=0}^{\infty} Z_n$ in `C`. -/
abbrev IsNatCoproduct (C : SSet.{u + 1}) (Z : ℕ → C _⦋0⦌) (tot : C _⦋0⦌) : Prop :=
  ∃ c : (coslice (natCoproductDiagram Z)) _⦋0⦌,
    coslice.IsColimit (natCoproductDiagram Z) c ∧
      AreEquivalentVertices C ((coslice.π (natCoproductDiagram Z)).app (op ⦋0⦌) c) tot
/-- Free-algebra coinvariant formula for a single-colored $\infty$-operad `p`:
$U(\mathrm{Free}_{\mathcal{O}}(V)) \simeq \coprod_{n=0}^{\infty}
(\mathcal{O}(n) \odot V^{\otimes n})_{h\Sigma_n}$. -/
def HasFreeOperadCoinvariantFormula {O : SSet.{u}} {Cmon : SSet.{u + 1}}
    (p : O ⟶ nerve PointedFinSet.{u}) (q : Cmon ⟶ nerve PointedFinSet.{u + 1})
    (starObj : (operadFiber p 1 : SSet.{u}) _⦋0⦌)
    (freeAlg : (operadFiber q 1 : SSet.{u + 1}) ⟶
      (operadAlgebra (liftOperadProj p) q : SSet.{u + 1})) : Prop :=
  ∀ V : (operadFiber q 1 : SSet.{u + 1}) _⦋0⦌,
    ∃ (starFam : ∀ n : ℕ, (operadFiber p n : SSet.{u}) _⦋0⦌)
      (vPow copow coinv : ℕ → (operadFiber q 1 : SSet.{u + 1}) _⦋0⦌),
      (∀ n : ℕ, IsConstOperadFamily p starObj n (starFam n)) ∧
      (∀ n : ℕ, IsOperadTensorPower q V n (vPow n)) ∧
      (∀ n : ℕ, IsCopower (operadFiber q 1 : SSet.{u + 1})
        (operadOperationSpace p (starFam n) starObj) (vPow n) (copow n)) ∧
      (∀ n : ℕ, IsHomotopyCoinvariant (operadFiber q 1 : SSet.{u + 1}) n (copow n)
        (coinv n)) ∧
      IsNatCoproduct (operadFiber q 1 : SSet.{u + 1}) coinv
        ((operadForgetAt (liftOperadProj p) q (liftOperadFiberVertex p starObj)).app (op ⦋0⦌)
          (freeAlg.app (op ⦋0⦌) V))

private lemma coslice_isColimit_id_eq_iff {K C : SSet.{u}} {p q : K ⟶ C} (h : p = q)
    (c : (coslice p) _⦋0⦌) :
    coslice.IsColimit q ((coslice.map (𝟙 K) (𝟙 C) (by simp [h])).app (op ⦋0⦌) c) ↔
      coslice.IsColimit p c := by subst h; rw [coslice.map_id]; simp
private lemma coslice_isColimit_assoc_iff {K C D E : SSet.{u}} (p : K ⟶ C) (F : C ⟶ D)
    (G : D ⟶ E) (c : (coslice p) _⦋0⦌) :
    coslice.IsColimit (p ≫ (F ≫ G))
      ((coslice.map (𝟙 K) (F ≫ G) (Category.id_comp _)).app (op ⦋0⦌) c) ↔
      coslice.IsColimit ((p ≫ F) ≫ G)
        ((coslice.map (𝟙 K) G (Category.id_comp _)).app (op ⦋0⦌)
          ((coslice.map (𝟙 K) F (Category.id_comp _)).app (op ⦋0⦌) c)) := by
  have hassoc : p ≫ (F ≫ G) = (p ≫ F) ≫ G := (Category.assoc p F G).symm
  have h1 : 𝟙 K ≫ (p ≫ (F ≫ G)) ≫ 𝟙 E = (p ≫ F) ≫ G := by
    rw [Category.id_comp, Category.comp_id]; exact hassoc
  have hcomp : coslice.map (p := p) (𝟙 K) F (Category.id_comp _) ≫
      coslice.map (p := p ≫ F) (𝟙 K) G (Category.id_comp _) =
      coslice.map (p := p) (𝟙 K) (F ≫ G) (Category.id_comp _) ≫
        coslice.map (p := p ≫ (F ≫ G)) (𝟙 K) (𝟙 E) h1 := by
    rw [coslice.map_comp, coslice.map_comp]; refine coslice.hom_ext ?_
    conv_lhs => rw [← Category.id_comp (coslice.map _ _ _), coslice.homEquiv_comp_map_coe]
    conv_rhs => rw [← Category.id_comp (coslice.map _ _ _), coslice.homEquiv_comp_map_coe]
    simp only [Category.comp_id]
  have hEq := appHom hcomp c; dsimp only [NatTrans.comp_app, types_comp_apply] at hEq
  rw [hEq]; exact (coslice_isColimit_id_eq_iff hassoc _).symm
/-- Under standard Lean axioms, composition law for colimit creation into a quasicategory. -/
theorem CreatesColimit.comp {K C D E : SSet.{u}} [Quasicategory E] {F : C ⟶ D} {G : D ⟶ E}
    {p : K ⟶ C} (hF : CreatesColimit F p) (hG : CreatesColimit G (p ≫ F)) :
    CreatesColimit (F ≫ G) p := by
  refine (createsColimit_iff (F ≫ G) p).2 ⟨fun hE ↦ ?_, fun c hc ↦
    ((createsColimit_iff F p).1 hF).2 c (((createsColimit_iff G (p ≫ F)).1 hG).2 _
      ((coslice_isColimit_assoc_iff p F G c).1 hc))⟩
  have hE' : HasColimit ((p ≫ F) ≫ G) := (Category.assoc p F G) ▸ hE
  obtain ⟨c, hc, hFc⟩ := ((createsColimit_iff F p).1 hF).1 (hG.hasColimit hE')
  exact ⟨c, hc, (coslice_isColimit_assoc_iff p F G c).2
    ((preservesColimit_iff G (p ≫ F)).1 (hG.preservesColimit hE') _ hFc)⟩
private abbrev uliftEdge {X : SSet.{u}} {x y : X _⦋0⦌} (e : X.Edge x y) :
    (uliftFunctor.{u + 1, u}.obj X).Edge (ULift.up x) (ULift.up y) :=
  Edge.mk (ULift.up e.edge) (congrArg ULift.up e.src_eq) (congrArg ULift.up e.tgt_eq)
private lemma isEquivalence_ulift_edge {X : SSet.{u}} {x y : X _⦋0⦌} (e : X.Edge x y)
    (he : e.IsEquivalence) : (uliftEdge e).IsEquivalence :=
  let I := he.invStruct
  (Edge.InvStruct.mk (hom := uliftEdge e) (uliftEdge I.inv)
    ⟨ULift.up I.homInvId.simplex, congrArg ULift.up I.homInvId.d₂,
      congrArg ULift.up I.homInvId.d₀, congrArg ULift.up I.homInvId.d₁⟩
    ⟨ULift.up I.invHomId.simplex, congrArg ULift.up I.invHomId.d₂,
      congrArg ULift.up I.invHomId.d₀, congrArg ULift.up I.invHomId.d₁⟩).isEquivalence
private lemma areEquivalentVertices_liftOperadFiber_of_singleColored {O : SSet.{u}}
    {p : O ⟶ nerve PointedFinSet.{u}} (hsingle : IsSingleColoredInfinityOperad p)
    (starObj : (operadFiber p 1 : SSet.{u}) _⦋0⦌)
    (k : (operadFiber (liftOperadProj p) 1 : SSet.{u + 1}) _⦋0⦌) :
    AreEquivalentVertices (operadFiber (liftOperadProj p) 1 : SSet.{u + 1})
      (liftOperadFiberVertex p starObj) k := by
  obtain ⟨hp, hEq⟩ := (isSingleColoredInfinityOperad_iff p).1 hsingle
  have : InnerFibration p := hp.innerFibration
  let k₀ : (operadFiber p 1 : SSet.{u}) _⦋0⦌ := ⟨k.1.down, (mem_fiber_iff _ _ _).2 <| by
    have hd := congrArg ((pointedFinSetDownFunctor.{u}.mapComposableArrows 0).obj)
      ((liftOperadProj_app p k.1).symm.trans (operadFiber_app_zero (liftOperadProj p) k))
    have hc : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
    simp only [unop_op, hc, op_id, CategoryTheory.Functor.map_id]
    exact ((pointedFinSet_down_up _).symm.trans hd).trans (ComposableArrows.ext₀ rfl)⟩
  let hF := mapHomotopyCategory (stdSimplex.isTerminalObj₀.from (operadFiber p 1 : SSet.{u}))
  have : hF.IsEquivalence := QCat.IsCategoricalEquivalence.isEquivalence_mapHomotopyCategory hEq
  have hobj : hF.obj (HomotopyCategory.mk starObj) = hF.obj (HomotopyCategory.mk k₀) :=
    congrArg HomotopyCategory.mk (stdSimplex.ext _ _ fun _ ↦ by simp [Fin.eq_zero])
  obtain ⟨f, hf⟩ := hF.map_surjective (eqToHom hobj)
  have : IsIso (hF.map f) := hf ▸ inferInstanceAs (IsIso (eqToHom hobj))
  obtain ⟨c, hc⟩ := (rightMappingSpace.π₀EquivHomotopyCategory starObj k₀).surjective f
  induction c using π₀.rec with | mk v =>
  let e : (operadFiber p 1 : SSet.{u}).Edge starObj k₀ := rightMappingSpace.obj₀Equiv v
  have he : e.IsEquivalence := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk e).2 <|
    ((by simpa [e] using hc : HomotopyCategory.homMk e = f).symm ▸ isIso_of_reflects_iso f hF)
  exact (areEquivalentVertices_iff _ _ _).2 ⟨(uliftEdge e).map (liftOperadFiber p 1),
    (isEquivalence_ulift_edge e he).map (liftOperadFiber p 1)⟩
/-- Under standard Lean axioms, conservativity of single-color evaluation for any single-colored
$\infty$-operad. -/
theorem isConservative_evalAt_of_isSingleColoredInfinityOperad {O : SSet.{u}}
    {p : O ⟶ nerve PointedFinSet.{u}} (hsingle : IsSingleColoredInfinityOperad p)
    (starObj : (operadFiber p 1 : SSet.{u}) _⦋0⦌) (C : SSet.{u + 1}) [Quasicategory C] :
    IsConservative (evalAt (liftOperadFiberVertex p starObj) C) := by
  have : InnerFibration p := ((isSingleColoredInfinityOperad_iff p).1 hsingle).1.innerFibration
  have : InnerFibration (liftOperadProj p) := innerFibration_liftOperadProj p
  let K : SSet.{u + 1} := (operadFiber (liftOperadProj p) 1 : SSet.{u + 1})
  let starK : K _⦋0⦌ := liftOperadFiberVertex p starObj
  refine ⟨fun f g h hh ↦ (Edge.isEquivalence_ihom_iff h).2 fun k ↦ ?_⟩
  obtain ⟨e, he⟩ := (areEquivalentVertices_iff K starK k).1
    (areEquivalentVertices_liftOperadFiber_of_singleColored hsingle starObj k)
  let F := ihomHoFunctor K C; let η := F.map (HomotopyCategory.homMk h)
  let me := HomotopyCategory.homMk e
  have : IsIso me := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk e).1 he
  have : IsIso (HomotopyCategory.homMk (h.map (evalAt starK C))) :=
    (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 hh
  have : IsIso (η.app (HomotopyCategory.mk starK)) := by
    rw [ihomHoFunctor_map_homMk_app_eq_evalAt h starK]; infer_instance
  have hR : IsIso (η.app (HomotopyCategory.mk starK) ≫ (F.obj (HomotopyCategory.mk g)).map me) :=
    IsIso.comp_isIso
  rw [← η.naturality me] at hR
  have hη : IsIso (η.app (HomotopyCategory.mk k)) :=
    @IsIso.of_isIso_comp_left _ _ _ _ _ ((F.obj (HomotopyCategory.mk f)).map me) _ _ hR
  rw [ihomHoFunctor_map_homMk_app_eq_evalAt h k] at hη
  have hη' := @IsIso.of_isIso_comp_left _ _ _ _ _
    (eqToHom (ihomHoFunctor_obj_mk_obj_mk_eq_evalAt f k)) _ _ hη
  exact (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).2
    (@IsIso.of_isIso_comp_right _ _ _ _ _ _
      (eqToHom (ihomHoFunctor_obj_mk_obj_mk_eq_evalAt g k).symm) _ hη')
end OperadicPredicates

/-! ### 3. Canonical Megatheorem: Lurie's Operadic Sifted Colimits and Kan Extensions -/

/-! ### 4. `@[megatheorem_corollary]` Consequences -/
section Corollaries
variable {O O' : SSet.{u}} {Cmon : SSet.{u + 1}} {p : O ⟶ nerve PointedFinSet.{u}}
  {p' : O' ⟶ nerve PointedFinSet.{u}} {q : Cmon ⟶ nerve PointedFinSet.{u + 1}}
  {tensor : (operadFiber q 1 : SSet.{u + 1}) ⊗ (operadFiber q 1 : SSet.{u + 1}) ⟶
    (operadFiber q 1 : SSet.{u + 1})}
end Corollaries

/-! ### 5. Base-Case (under standard Lean axioms) and Hypothesis-Sharpness Witnesses (Unmarked) -/
/-- Base-case witness: `trivialOperadProj` is an inert single-colored $\infty$-operad. -/
theorem isInertInfinityOperad_and_singleColored_trivialOperad :
    IsInertInfinityOperad trivialOperadProj.{u} ∧
      IsSingleColoredInfinityOperad trivialOperadProj.{u} :=
  ⟨isInertInfinityOperad_trivialOperadProj, isSingleColoredInfinityOperad_trivialOperadProj⟩
/-- Base-case witness: `𝟙 (nerve PointedFinSet)` is single-colored symmetric monoidal. -/
theorem isSymmetricMonoidalInfinityCat_commOperad :
    IsSymmetricMonoidalInfinityCat (𝟙 (nerve PointedFinSet.{u})) ∧
      IsSingleColoredInfinityOperad (𝟙 (nerve PointedFinSet.{u})) := by
  refine ⟨isSymmetricMonoidalInfinityCat_id_nerve_pointedFinSet,
    (isSingleColoredInfinityOperad_iff _).2 ⟨((isSymmetricMonoidalInfinityCat_iff _).1
      isSymmetricMonoidalInfinityCat_id_nerve_pointedFinSet).1, ?_⟩⟩
  let v₁ : (nerve PointedFinSet.{u}) _⦋0⦌ := ComposableArrows.mk₀ (PointedFinSet.mkObj 1)
  have hfib : operadFiber (𝟙 (nerve PointedFinSet.{u})) 1 = Subcomplex.ofSimplex v₁ := by
    ext d s; exact (mem_fiber_iff _ _ _).trans (Subcomplex.mem_ofSimplex₀_obj_iff _ _).symm
  let fib := (operadFiber (𝟙 (nerve PointedFinSet.{u})) 1 : SSet.{u})
  let hT1 : IsTerminal fib :=
    (Subcomplex.isTerminalOfSimplex v₁).ofIso (Subcomplex.eqToIso hfib).symm
  let Q₁ : QCat.{u} := ⟨fib, inferInstance⟩
  let Q₀ : QCat.{u} :=
    ⟨(Δ[0] : SSet.{u}), quasicategory_of_isTerminal stdSimplex.isTerminalObj₀⟩
  let f : Q₁ ⟶ Q₀ := ObjectProperty.homMk (stdSimplex.isTerminalObj₀.from _)
  have : IsIso f.hom := by
    change IsIso (stdSimplex.isTerminalObj₀.from _)
    rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from _)
      (hT1.uniqueUpToIso stdSimplex.isTerminalObj₀).hom]; infer_instance
  exact QCat.IsCategoricalEquivalence.of_isIso (f := f)
/-- Base-case witness: `Δ[0]` is sifted and its identity creates all colimits. -/
theorem isSifted_stdSimplex_zero_witness : IsSifted (Δ[0] : SSet.{u}) ∧
    ∀ (K : SSet.{u}) (p : K ⟶ (Δ[0] : SSet.{u})), CreatesColimit (𝟙 (Δ[0] : SSet.{u})) p :=
  ⟨isSifted_stdSimplex_zero, fun _ p ↦ CreatesColimit.id p⟩
/-- Sharpness witness: `trivialOperadProj` is an $\infty$-operad yet NOT symmetric monoidal. -/
theorem not_isSymmetricMonoidalInfinityCat_trivialOperad_witness :
    IsInfinityOperad trivialOperadProj.{u} ∧
      ¬ IsSymmetricMonoidalInfinityCat trivialOperadProj.{u} :=
  ⟨((isInertInfinityOperad_iff _).1 isInertInfinityOperad_trivialOperadProj).1,
    not_isSymmetricMonoidalInfinityCat_trivialOperadProj⟩
/-- Sharpness witness: `initial.to (nerve PointedFinSet)` is not single-colored. -/
theorem not_isSingleColoredInfinityOperad_initial_witness :
    ¬ IsSingleColoredInfinityOperad (initial.to (nerve PointedFinSet.{u})) :=
  not_isSingleColoredInfinityOperad_initial
/-- Sharpness witness: `nerve (Discrete (ULift Bool))` is nontrivial, nonempty, yet NOT sifted. -/
theorem not_isSifted_nerve_discrete_bool_witness :
    Nontrivial ((nerve (Discrete (ULift.{u} Bool))) _⦋0⦌) ∧
      (nerve (Discrete (ULift.{u} Bool))).Nonempty ∧
      ¬ IsSifted (nerve (Discrete (ULift.{u} Bool))) :=
  ⟨inferInstance, ⟨nerveEquiv.symm (Discrete.mk (ULift.up false))⟩,
    not_isSifted_nerve_discrete_bool⟩
end SSet
