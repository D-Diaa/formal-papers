module

public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.CodiscreteNerve

import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct
import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration

/-!
# Walking Isomorphism and Weak Categorical (Joyal) Equivalences

This module establishes the foundations for weak categorical (Joyal) equivalences on `SSet.{u}`:

1. **Walking Isomorphism `codiscreteBool`** (`J = nerve (Codiscrete (ULift.{u} Bool))`):
   - `SSet.exists_extend_codiscreteBool_of_isEquivalence`: every equivalence edge in a quasicategory
     extends along the monomorphism `codiscreteBoolEdge : Δ[1] ⟶ codiscreteBool`.
   - `SSet.areNaturallyEquivalent_iff_exists_codiscreteBool_homotopy`: natural equivalence of maps
     into a quasicategory coincides with `J`-homotopy.
2. **Weak Categorical Equivalences** (`SSet.joyalWeakEquivalences`):
   - Morphisms `f : A ⟶ B` inducing bijections `joyalHomotopy B Z → joyalHomotopy A Z` for every
     quasicategory `Z`; closed under 2-out-of-3, composition, isomorphisms, and retracts.
   - Contains all `J`-homotopy equivalences, all trivial Kan fibrations (`monomorphisms.rlp`),
     all inner anodyne extensions, and `codiscreteBoolVert₀ : Δ[0] ⟶ codiscreteBool`.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Opposite Simplicial HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

universe u

namespace SSet

/-! ### Part 1: The Walking Isomorphism `codiscreteBool` and `J`-Homotopy -/

section CodiscreteBool

/-- The nerve of the codiscrete groupoid on `ULift.{u} Bool` (the walking isomorphism `J`). -/
abbrev codiscreteBool : SSet.{u} := nerve (Codiscrete (ULift.{u} Bool))

/-- Vertex `false` of `codiscreteBool`. -/
def codiscreteBoolPt₀ : codiscreteBool.{u} _⦋0⦌ :=
  Codiscrete.equivFun.symm (fun _ ↦ ULift.up false)

/-- Vertex `true` of `codiscreteBool`. -/
def codiscreteBoolPt₁ : codiscreteBool.{u} _⦋0⦌ :=
  Codiscrete.equivFun.symm (fun _ ↦ ULift.up true)

/-- Inclusion `{false} : Δ[0] ⟶ codiscreteBool`. -/
def codiscreteBoolVert₀ : (Δ[0] : SSet.{u}) ⟶ codiscreteBool.{u} :=
  yonedaEquiv.symm codiscreteBoolPt₀

/-- Inclusion `{true} : Δ[0] ⟶ codiscreteBool`. -/
def codiscreteBoolVert₁ : (Δ[0] : SSet.{u}) ⟶ codiscreteBool.{u} :=
  yonedaEquiv.symm codiscreteBoolPt₁

/-- The nondegenerate `1`-simplex `false ⟶ true` of `codiscreteBool`. -/
def codiscreteBoolEdge₁ : codiscreteBool.{u} _⦋1⦌ :=
  Codiscrete.equivFun.symm (fun k ↦ if k = 0 then ULift.up false else ULift.up true)

/-- The canonical monomorphism `Δ[1] ⟶ codiscreteBool` classifying `false ⟶ true`. -/
def codiscreteBoolEdge : (Δ[1] : SSet.{u}) ⟶ codiscreteBool.{u} :=
  yonedaEquiv.symm codiscreteBoolEdge₁

/-- The canonical monomorphism `∂Δ[1] ⟶ codiscreteBool` sending `0 ↦ false`, `1 ↦ true`. -/
def codiscreteBoolBoundary : (∂Δ[1] : SSet.{u}) ⟶ codiscreteBool.{u} :=
  ∂Δ[1].ι ≫ codiscreteBoolEdge

lemma codiscreteBoolEdge_app_objEquiv {n : ℕ} (x : (Δ[1] : SSet.{u}) _⦋n⦌) (k : Fin (n + 1)) :
    Codiscrete.equivFun (codiscreteBoolEdge.app (op ⦋n⦌) x) k =
      if (stdSimplex.objEquiv x).toOrderHom k = 0 then ULift.up false else ULift.up true := by
  have hx : x = (Δ[1] : SSet.{u}).map (stdSimplex.objEquiv x).op (yonedaEquiv (𝟙 Δ[1])) := by
    apply stdSimplex.ext; intro j; rfl
  have h1 : codiscreteBoolEdge.app (op ⦋n⦌) x =
      codiscreteBool.map (stdSimplex.objEquiv x).op codiscreteBoolEdge₁ := by
    conv_lhs => rw [hx]
    rw [NatTrans.naturality_apply codiscreteBoolEdge]
    change codiscreteBool.map _ (yonedaEquiv codiscreteBoolEdge) = _
    simp [codiscreteBoolEdge]
  rw [h1]; rfl

instance instJbrU4 : Mono codiscreteBoolEdge.{u} := by
  rw [NatTrans.mono_iff_mono_app]
  intro d; obtain ⟨⟨n⟩⟩ := d
  rw [mono_iff_injective]
  intro x y hxy
  apply stdSimplex.ext; intro k
  have hk := congrArg (fun z ↦ (Codiscrete.equivFun z k).down) hxy
  rw [codiscreteBoolEdge_app_objEquiv, codiscreteBoolEdge_app_objEquiv] at hk
  change (stdSimplex.objEquiv x).toOrderHom k = (stdSimplex.objEquiv y).toOrderHom k
  generalize hx : (stdSimplex.objEquiv x).toOrderHom k = a at hk ⊢
  generalize hy : (stdSimplex.objEquiv y).toOrderHom k = b at hk ⊢
  fin_cases a <;> fin_cases b <;> simp_all

instance instJbrU5 : Mono codiscreteBoolBoundary.{u} := mono_comp _ _

lemma δ_one_comp_codiscreteBoolEdge :
    stdSimplex.δ (1 : Fin 2) ≫ codiscreteBoolEdge.{u} = codiscreteBoolVert₀ := by
  apply yonedaEquiv.injective
  dsimp only [codiscreteBoolEdge, codiscreteBoolVert₀]
  rw [stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply (Codiscrete.equivFun (X := ULift.{u} Bool) (n := 0)).injective
  funext k; fin_cases k; rfl

lemma δ_zero_comp_codiscreteBoolEdge :
    stdSimplex.δ (0 : Fin 2) ≫ codiscreteBoolEdge.{u} = codiscreteBoolVert₁ := by
  apply yonedaEquiv.injective
  dsimp only [codiscreteBoolEdge, codiscreteBoolVert₁]
  rw [stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply (Codiscrete.equivFun (X := ULift.{u} Bool) (n := 0)).injective
  funext k; fin_cases k; rfl

private lemma boundaryOne_const {n : ℕ} (s : (∂Δ[1] : SSet.{u}) _⦋n⦌) (j : Fin (n + 1)) :
    (stdSimplex.objEquiv s.1).toOrderHom j = (stdSimplex.objEquiv s.1).toOrderHom 0 := by
  obtain ⟨u, hu⟩ := (mem_boundary_iff_notMem_range s.1).1 s.2
  have hne (k : Fin (n + 1)) : (stdSimplex.objEquiv s.1).toOrderHom k ≠ u := fun h ↦ hu ⟨k, h⟩
  have hj := hne j; have h0 := hne 0
  generalize ha : (stdSimplex.objEquiv s.1).toOrderHom j = a at hj ⊢
  generalize hb : (stdSimplex.objEquiv s.1).toOrderHom 0 = b at h0 ⊢
  fin_cases u <;> fin_cases a <;> fin_cases b <;> simp_all

private def boundaryOneVert₀ : (∂Δ[1] : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm (0 : Fin 2), by
    rw [mem_boundary_iff_notMem_range]
    exact ⟨1, fun ⟨j, hj⟩ ↦ by fin_cases j; exact absurd hj (by decide)⟩⟩

private def boundaryOneVert₁ : (∂Δ[1] : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm (1 : Fin 2), by
    rw [mem_boundary_iff_notMem_range]
    exact ⟨0, fun ⟨j, hj⟩ ↦ by fin_cases j; exact absurd hj (by decide)⟩⟩

private lemma simplexHom_to_zero_eq {d : SimplexCategory} (f g : d ⟶ ⦋0⦌) : f = g :=
  SimplexCategory.Hom.ext f g (OrderHom.ext _ _ (funext fun j ↦
    Fin.ext ((Nat.lt_one_iff.1 (f.toOrderHom j).2).trans
      (Nat.lt_one_iff.1 (g.toOrderHom j).2).symm)))

private def boundaryOneMap {X : SSet.{u}} (x₀ x₁ : X _⦋0⦌) : (∂Δ[1] : SSet.{u}) ⟶ X where
  app d := ↾fun s ↦
    if (stdSimplex.objEquiv s.1).toOrderHom 0 = 0 then
      X.map (SimplexCategory.const d.unop ⦋0⦌ 0).op x₀
    else
      X.map (SimplexCategory.const d.unop ⦋0⦌ 0).op x₁
  naturality d₁ d₂ θ := by
    ext s
    have hθ : (stdSimplex.objEquiv ((∂Δ[1] : SSet.{u}).map θ s).1).toOrderHom 0 =
        (stdSimplex.objEquiv s.1).toOrderHom 0 := boundaryOne_const s (θ.unop.toOrderHom 0)
    change (if (stdSimplex.objEquiv ((∂Δ[1] : SSet.{u}).map θ s).1).toOrderHom 0 = 0
      then X.map (SimplexCategory.const d₂.unop ⦋0⦌ 0).op x₀
      else X.map (SimplexCategory.const d₂.unop ⦋0⦌ 0).op x₁) =
      X.map θ (if (stdSimplex.objEquiv s.1).toOrderHom 0 = 0
        then X.map (SimplexCategory.const d₁.unop ⦋0⦌ 0).op x₀
        else X.map (SimplexCategory.const d₁.unop ⦋0⦌ 0).op x₁)
    rw [hθ]
    have hcomp : (SimplexCategory.const d₂.unop ⦋0⦌ 0).op =
        (SimplexCategory.const d₁.unop ⦋0⦌ 0).op ≫ θ :=
      Quiver.Hom.unop_inj (simplexHom_to_zero_eq _ _)
    split_ifs <;> rw [hcomp, Functor.map_comp, CategoryTheory.comp_apply]

private lemma boundaryOneMap_vert₀ {X : SSet.{u}} (x₀ x₁ : X _⦋0⦌) :
    (boundaryOneMap x₀ x₁).app (op ⦋0⦌) boundaryOneVert₀ = x₀ := by
  have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := simplexHom_to_zero_eq _ _
  change (if (stdSimplex.objEquiv boundaryOneVert₀.{u}.1).toOrderHom 0 = 0 then
    X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x₀
    else X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x₁) = x₀
  have h0 : (stdSimplex.objEquiv boundaryOneVert₀.{u}.1).toOrderHom 0 = 0 := rfl
  rw [ite_eq_left_iff.2 (fun h ↦ False.elim (h h0))]
  simp [hid]

private lemma boundaryOneMap_vert₁ {X : SSet.{u}} (x₀ x₁ : X _⦋0⦌) :
    (boundaryOneMap x₀ x₁).app (op ⦋0⦌) boundaryOneVert₁ = x₁ := by
  have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := simplexHom_to_zero_eq _ _
  change (if (stdSimplex.objEquiv boundaryOneVert₁.{u}.1).toOrderHom 0 = 0 then
    X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x₀
    else X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x₁) = x₁
  have h1 : (stdSimplex.objEquiv boundaryOneVert₁.{u}.1).toOrderHom 0 ≠ 0 := by decide
  rw [ite_eq_right_iff.2 (fun h ↦ False.elim (h1 h))]
  simp [hid]

private lemma codiscreteBoolBoundary_vert₀ :
    codiscreteBoolBoundary.{u}.app (op ⦋0⦌) boundaryOneVert₀ = codiscreteBoolPt₀ := by
  apply (Codiscrete.equivFun (X := ULift.{u} Bool) (n := 0)).injective
  funext k; fin_cases k; exact codiscreteBoolEdge_app_objEquiv _ 0

private lemma codiscreteBoolBoundary_vert₁ :
    codiscreteBoolBoundary.{u}.app (op ⦋0⦌) boundaryOneVert₁ = codiscreteBoolPt₁ := by
  apply (Codiscrete.equivFun (X := ULift.{u} Bool) (n := 0)).injective
  funext k; fin_cases k; exact codiscreteBoolEdge_app_objEquiv _ 0

lemma const_eq_terminal_comp {A X : SSet.{u}} (x : X _⦋0⦌) :
    (const x : A ⟶ X) = stdSimplex.isTerminalObj₀.from A ≫ yonedaEquiv.symm x := by
  rw [yonedaEquiv_symm_zero, comp_const]

lemma pre_app_evalAt {A B X : SSet.{u}} (f : A ⟶ B) (a : A _⦋0⦌) :
    (MonoidalClosed.pre f).app X ≫ evalAt a X = evalAt (f.app (op ⦋0⦌) a) X := by
  simp only [evalAt_eq, ← Category.assoc]
  have h1 : (MonoidalClosed.pre f).app X ≫ lift (const a) (𝟙 ((ihom A).obj X)) =
      lift (const a) (𝟙 ((ihom B).obj X)) ≫ (A ◁ (MonoidalClosed.pre f).app X) := by
    ext : 1 <;> simp
  have hpre : (A ◁ (MonoidalClosed.pre f).app X) ≫ (ihom.ev A).app X =
      (f ▷ (ihom B).obj X) ≫ (ihom.ev B).app X := by simp
  have h2 : lift (const a) (𝟙 ((ihom B).obj X)) ≫ (f ▷ (ihom B).obj X) =
      lift (const (f.app (op ⦋0⦌) a)) (𝟙 ((ihom B).obj X)) := by
    ext : 1 <;> simp [const_comp]
  rw [h1, Category.assoc, hpre, ← Category.assoc, h2]

lemma uncurry_pre_app {A B C D : SSet.{u}} (f : A ⟶ B) (g : C ⟶ (ihom B).obj D) :
    MonoidalClosed.uncurry (g ≫ (MonoidalClosed.pre f).app D) =
      (f ▷ C) ≫ MonoidalClosed.uncurry g := by
  change (A ◁ (g ≫ (MonoidalClosed.pre f).app D)) ≫ (ihom.ev A).app D =
    (f ▷ C) ≫ (B ◁ g) ≫ (ihom.ev B).app D
  rw [whiskerLeft_comp, Category.assoc]
  have hpre : (A ◁ (MonoidalClosed.pre f).app D) ≫ (ihom.ev A).app D =
      (f ▷ (ihom B).obj D) ≫ (ihom.ev B).app D := by simp
  rw [hpre, ← Category.assoc, ← Category.assoc, whisker_exchange]

lemma ihomObj₀Equiv_pre_app {A B X : SSet.{u}}
    (f : A ⟶ B) (g : ((ihom B).obj X) _⦋0⦌) :
    ihomObj₀Equiv A X (((MonoidalClosed.pre f).app X).app (op ⦋0⦌) g) =
      f ≫ ihomObj₀Equiv B X g := by
  have h := pre_app_app_ihomObj₀Equiv_symm f (ihomObj₀Equiv B X g)
  rw [Equiv.symm_apply_apply] at h
  rw [h, Equiv.apply_symm_apply]

lemma mono_whiskerLeft_sset (X : SSet.{u}) {A B : SSet.{u}} (i : A ⟶ B) [Mono i] :
    Mono (X ◁ i) := by
  rw [NatTrans.mono_iff_mono_app]
  intro d; rw [mono_iff_injective]; intro p q hpq
  have hfst : p.1 = q.1 := by
    have h := congrArg (fun z ↦ (fst X B).app d z) hpq
    change (X ◁ i ≫ fst X B).app d p = (X ◁ i ≫ fst X B).app d q at h
    rw [whiskerLeft_fst] at h; exact h
  have hsnd : i.app d p.2 = i.app d q.2 := by
    have h := congrArg (fun z ↦ (snd X B).app d z) hpq
    change (X ◁ i ≫ snd X B).app d p = (X ◁ i ≫ snd X B).app d q at h
    rw [whiskerLeft_snd] at h; exact h
  exact Prod.ext hfst
    ((mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app i).1 inferInstance d) hsnd)

private lemma edge_codiscreteBool_isEquivalence {α : Type u}
    (y : (nerve (Codiscrete α)) _⦋1⦌) : (Edge.mk' y).IsEquivalence := by
  let a₀ : α := Codiscrete.equivFun y 0
  let a₁ : α := Codiscrete.equivFun y 1
  let invEdge : (nerve (Codiscrete α)) _⦋1⦌ :=
    Codiscrete.equivFun.symm (fun k ↦ if k = 0 then a₁ else a₀)
  let s₁ : (nerve (Codiscrete α)) _⦋2⦌ :=
    Codiscrete.equivFun.symm (fun k ↦ if k = 1 then a₁ else a₀)
  let s₂ : (nerve (Codiscrete α)) _⦋2⦌ :=
    Codiscrete.equivFun.symm (fun k ↦ if k = 1 then a₀ else a₁)
  have hsrc : (nerve (Codiscrete α)).δ 1 invEdge = (nerve (Codiscrete α)).δ 0 y := by
    apply (Codiscrete.equivFun (X := α) (n := 0)).injective; funext k; fin_cases k; rfl
  have htgt : (nerve (Codiscrete α)).δ 0 invEdge = (nerve (Codiscrete α)).δ 1 y := by
    apply (Codiscrete.equivFun (X := α) (n := 0)).injective; funext k; fin_cases k; rfl
  refine Edge.InvStruct.isEquivalence
    { inv := Edge.mk invEdge hsrc htgt
      homInvId := ⟨s₁,
        by apply (Codiscrete.equivFun (X := α) (n := 1)).injective
           funext k; fin_cases k <;> rfl,
        by apply (Codiscrete.equivFun (X := α) (n := 1)).injective
           funext k; fin_cases k <;> rfl,
        by apply (Codiscrete.equivFun (X := α) (n := 1)).injective
           funext k; fin_cases k <;> rfl⟩
      invHomId := ⟨s₂,
        by apply (Codiscrete.equivFun (X := α) (n := 1)).injective
           funext k; fin_cases k <;> rfl,
        by apply (Codiscrete.equivFun (X := α) (n := 1)).injective
           funext k; fin_cases k <;> rfl,
        by apply (Codiscrete.equivFun (X := α) (n := 1)).injective
           funext k; fin_cases k <;> rfl⟩ }

/-- Every equivalence edge in a quasicategory `Z` extends along the canonical monomorphism
`codiscreteBoolEdge : Δ[1] ⟶ codiscreteBool`. -/
theorem exists_extend_codiscreteBool_of_isEquivalence {Z : SSet.{u}} [Quasicategory Z]
    {x y : Z _⦋0⦌} (e : Z.Edge x y) (he : e.IsEquivalence) :
    ∃ H : codiscreteBool.{u} ⟶ Z, codiscreteBoolEdge ≫ H = yonedaEquiv.symm e.edge := by
  let v₀ : ((ihom (Δ[1] : SSet.{u})).obj Z) _⦋0⦌ :=
    (ihomObj₀Equiv Δ[1] Z).symm (const x)
  let v₁ : ((ihom (Δ[1] : SSet.{u})).obj Z) _⦋0⦌ :=
    (ihomObj₀Equiv Δ[1] Z).symm (yonedaEquiv.symm e.edge)
  have hconst_edge : yonedaEquiv (const x : (Δ[1] : SSet.{u}) ⟶ Z) = Z.σ 0 x := by
    have h1 : (const x : (Δ[1] : SSet.{u}) ⟶ Z) =
        stdSimplex.σ (0 : Fin 1) ≫ yonedaEquiv.symm x := by
      rw [const_eq_terminal_comp]; congr 1; exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [h1, stdSimplex.σ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]
  have hv₀_mem : v₀ ∈ (isoSubcomplex Z).obj (op ⦋0⦌) := by
    rw [mem_isoSubcomplex_obj_zero_iff]
    refine (Edge.isEquivalence_iff_of_edge_eq (e := Edge.mk' _) (e' := Edge.id x) ?_).2
      (Edge.isEquivalence_id x)
    dsimp only [v₀]; rw [Equiv.apply_symm_apply]; exact hconst_edge
  have hv₁_mem : v₁ ∈ (isoSubcomplex Z).obj (op ⦋0⦌) := by
    rw [mem_isoSubcomplex_obj_zero_iff]
    exact (Edge.isEquivalence_iff_of_edge_eq (e := Edge.mk' _) (e' := e) (by simp [v₁])).2 he
  let pt₀ : (isoSubcomplex Z : SSet.{u}) _⦋0⦌ := ⟨v₀, hv₀_mem⟩
  let pt₁ : (isoSubcomplex Z : SSet.{u}) _⦋0⦌ := ⟨v₁, hv₁_mem⟩
  have hpt₀_ev : (isoEv₀ Z).app (op ⦋0⦌) pt₀ = x := by
    rw [isoEv₀_app_zero]
    change (evalAt (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) Z).app (op ⦋0⦌) v₀ = x
    rw [evalAt_app_zero_ihomObj₀Equiv_symm]; simp [const_app]
  have hpt₁_ev : (isoEv₀ Z).app (op ⦋0⦌) pt₁ = x := by
    rw [isoEv₀_app_zero]
    change (evalAt (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) Z).app (op ⦋0⦌) v₁ = x
    rw [evalAt_app_zero_ihomObj₀Equiv_symm]
    have hδ1 : stdSimplex.δ (1 : Fin 2) =
        yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
      apply yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    have h1 := congrArg yonedaEquiv (stdSimplex.δ_comp_yonedaEquiv_symm e.edge 1)
    rw [hδ1, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
    exact h1.trans e.src_eq
  let t : (∂Δ[1] : SSet.{u}) ⟶ (isoSubcomplex Z : SSet.{u}) := boundaryOneMap pt₀ pt₁
  have hsq : CommSq t ∂Δ[1].ι (isoEv₀ Z) (const x) := ⟨by
    apply NatTrans.ext; funext d; ext s
    change (isoEv₀ Z).app d
      (if (stdSimplex.objEquiv s.1).toOrderHom 0 = 0 then
        (isoSubcomplex Z : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op pt₀
      else (isoSubcomplex Z : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op pt₁) =
      (const x).app d s.1
    split_ifs
    · rw [NatTrans.naturality_apply (isoEv₀ Z), hpt₀_ev]; rfl
    · rw [NatTrans.naturality_apply (isoEv₀ Z), hpt₁_ev]; rfl⟩
  have : HasLiftingProperty ∂Δ[1].ι (isoEv₀ Z) :=
    (rlp_monomorphisms_isoEv₀ Z) ∂Δ[1].ι inferInstance
  let γ_iso : Δ[1] ⟶ (isoSubcomplex Z : SSet.{u}) := hsq.lift
  let γ_hom : Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj Z := γ_iso ≫ (isoSubcomplex Z).ι
  have hγ_src : ((ihom (Δ[1] : SSet.{u})).obj Z).δ 1 (yonedaEquiv γ_hom) = v₀ := by
    have hδ1 : stdSimplex.δ (1 : Fin 2) = yonedaEquiv.symm boundaryOneVert₀ ≫ ∂Δ[1].ι := by
      apply yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    have h1 := congrArg yonedaEquiv (stdSimplex.δ_comp_yonedaEquiv_symm (yonedaEquiv γ_hom) 1)
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply, hδ1, Category.assoc] at h1
    have h2 : ∂Δ[1].ι ≫ γ_hom = t ≫ (isoSubcomplex Z).ι := by
      dsimp only [γ_hom]; rw [← Category.assoc, hsq.fac_left]
    rw [h2, ← Category.assoc, yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply] at h1
    rw [← h1]; exact congrArg ((isoSubcomplex Z).ι.app (op ⦋0⦌)) (boundaryOneMap_vert₀ pt₀ pt₁)
  have hγ_tgt : ((ihom (Δ[1] : SSet.{u})).obj Z).δ 0 (yonedaEquiv γ_hom) = v₁ := by
    have hδ0 : stdSimplex.δ (0 : Fin 2) = yonedaEquiv.symm boundaryOneVert₁ ≫ ∂Δ[1].ι := by
      apply yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    have h1 := congrArg yonedaEquiv (stdSimplex.δ_comp_yonedaEquiv_symm (yonedaEquiv γ_hom) 0)
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply, hδ0, Category.assoc] at h1
    have h2 : ∂Δ[1].ι ≫ γ_hom = t ≫ (isoSubcomplex Z).ι := by
      dsimp only [γ_hom]; rw [← Category.assoc, hsq.fac_left]
    rw [h2, ← Category.assoc, yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply] at h1
    rw [← h1]; exact congrArg ((isoSubcomplex Z).ι.app (op ⦋0⦌)) (boundaryOneMap_vert₁ pt₀ pt₁)
  let γ : ((ihom (Δ[1] : SSet.{u})).obj Z).Edge v₀ v₁ :=
    Edge.mk (yonedaEquiv γ_hom) hγ_src hγ_tgt
  have hγ_eq : γ.IsEquivalence := by
    rw [Edge.isEquivalence_ihom_iff]
    intro k
    have hk_ev0 : γ_hom ≫ evalAt (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) Z = const x := by
      dsimp only [γ_hom]; rw [Category.assoc]; exact hsq.fac_right
    have hk_cases : stdSimplex.obj₀Equiv k = (0 : Fin 2) ∨ stdSimplex.obj₀Equiv k = (1 : Fin 2) :=
      Fin.eq_zero_or_eq_succ (stdSimplex.obj₀Equiv k) |>.imp_right
        (fun ⟨j, hj⟩ ↦ by fin_cases j; exact hj)
    rcases hk_cases with hkv | hkv
    · have hk0 : k = stdSimplex.obj₀Equiv.symm (0 : Fin 2) := by
        rw [← hkv, Equiv.symm_apply_apply]
      subst hk0
      refine (Edge.isEquivalence_iff_of_edge_eq (e := γ.map _) (e' := Edge.id x) ?_).2
        (Edge.isEquivalence_id x)
      change (evalAt _ Z).app (op ⦋1⦌) (yonedaEquiv γ_hom) = Z.σ 0 x
      rw [← yonedaEquiv_comp, hk_ev0]; exact hconst_edge
    · have hk1 : k = stdSimplex.obj₀Equiv.symm (1 : Fin 2) := by
        rw [← hkv, Equiv.symm_apply_apply]
      subst hk1
      let F : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Z := MonoidalClosed.uncurry γ_hom
      let α₁ : (Δ[2] : SSet.{u}) ⟶ Δ[1] :=
        SSet.stdSimplex.map (SimplexCategory.Hom.mk ⟨fun i ↦ if i = 2 then 1 else 0, by
          intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩)
      let α₂ : (Δ[2] : SSet.{u}) ⟶ Δ[1] :=
        SSet.stdSimplex.map (SimplexCategory.Hom.mk ⟨fun i ↦ if i = 0 then 0 else 1, by
          intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩)
      let σU : Z _⦋2⦌ := yonedaEquiv (lift α₁ α₂ ≫ F)
      let σL : Z _⦋2⦌ := yonedaEquiv (lift α₂ α₁ ≫ F)
      have hface (φ : (Δ[2] : SSet.{u}) ⟶ Z) (j : Fin 3) :
          Z.δ j (yonedaEquiv φ) = yonedaEquiv (stdSimplex.δ j ≫ φ) := by
        have h := congrArg yonedaEquiv (stdSimplex.δ_comp_yonedaEquiv_symm (yonedaEquiv φ) j)
        simpa using h.symm
      have hF_ev (u : Δ[1] _⦋0⦌) :
          lift (const u) (𝟙 Δ[1]) ≫ F = γ_hom ≫ evalAt u Z := by
        simpa [F] using (curry_evalAt u F).symm
      have hF_v (j : Fin 2) :
          lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm j)) ≫ F =
            ihomObj₀Equiv Δ[1] Z (γ_hom.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)) := by
        rw [ihomObj₀Equiv_apply]
        have hc : (const (γ_hom.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)) :
              Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj Z) =
            const (stdSimplex.obj₀Equiv.symm j) ≫ γ_hom := (const_comp _ _).symm
        rw [hc]
        change lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm j)) ≫
          (Δ[1] ◁ γ_hom) ≫ (ihom.ev Δ[1]).app Z = _
        rw [← Category.assoc]
        have hl : lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm j)) ≫ (Δ[1] ◁ γ_hom) =
            lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm j) ≫ γ_hom) := by
          ext : 1 <;> simp
        rw [hl]
      have hγ_app0 : γ_hom.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) = v₀ := by
        rw [← hγ_src]
        have hδ1 : stdSimplex.δ (1 : Fin 2) =
            yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
          apply yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
        have h1 := congrArg yonedaEquiv
          (stdSimplex.δ_comp_yonedaEquiv_symm (yonedaEquiv γ_hom) 1)
        rw [Equiv.symm_apply_apply, hδ1, yonedaEquiv_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply] at h1
        exact h1
      have hγ_app1 : γ_hom.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) = v₁ := by
        rw [← hγ_tgt]
        have hδ0 : stdSimplex.δ (0 : Fin 2) =
            yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
          apply yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
        have h1 := congrArg yonedaEquiv
          (stdSimplex.δ_comp_yonedaEquiv_symm (yonedaEquiv γ_hom) 0)
        rw [Equiv.symm_apply_apply, hδ0, yonedaEquiv_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply] at h1
        exact h1
      obtain ⟨_, _, _, u₀₁, u₁₂, u₀₂, cU, hU⟩ := Edge.CompStruct.exists_of_simplex σU
      obtain ⟨_, _, _, l₀₁, l₁₂, l₀₂, cL, hL⟩ := Edge.CompStruct.exists_of_simplex σL
      have hu₀₁ : u₀₁.IsEquivalence := by
        have hlift : stdSimplex.δ (2 : Fin 3) ≫ lift α₁ α₂ =
            lift (const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 Δ[1]) := by
          ext : 1 <;> (apply yonedaEquiv.injective; apply stdSimplex.ext; intro j
                       fin_cases j <;> rfl)
        refine (Edge.isEquivalence_iff_of_edge_eq (e := u₀₁) (e' := Edge.id x) ?_).2
          (Edge.isEquivalence_id x)
        rw [← cU.d₂, hU, hface, ← Category.assoc, hlift, hF_ev, hk_ev0]; exact hconst_edge
      have hu₁₂ : u₁₂.IsEquivalence := by
        have hlift : stdSimplex.δ (0 : Fin 3) ≫ lift α₁ α₂ =
            lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) := by
          ext : 1 <;> (apply yonedaEquiv.injective; apply stdSimplex.ext; intro j
                       fin_cases j <;> rfl)
        refine (Edge.isEquivalence_iff_of_edge_eq (e := u₁₂) (e' := e) ?_).2 he
        rw [← cU.d₀, hU, hface, ← Category.assoc, hlift, hF_v 1, hγ_app1]; simp [v₁]
      have hu₀₂ : u₀₂.IsEquivalence := cU.isEquivalence₀₂ hu₀₁ hu₁₂
      have hl₀₁ : l₀₁.IsEquivalence := by
        have hlift : stdSimplex.δ (2 : Fin 3) ≫ lift α₂ α₁ =
            lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) := by
          ext : 1 <;> (apply yonedaEquiv.injective; apply stdSimplex.ext; intro j
                       fin_cases j <;> rfl)
        refine (Edge.isEquivalence_iff_of_edge_eq (e := l₀₁) (e' := Edge.id x) ?_).2
          (Edge.isEquivalence_id x)
        rw [← cL.d₂, hL, hface, ← Category.assoc, hlift, hF_v 0, hγ_app0]
        dsimp only [v₀]; rw [Equiv.apply_symm_apply]; exact hconst_edge
      have hdiag : l₀₂.edge = u₀₂.edge := by
        rw [← cL.d₁, ← cU.d₁, hL, hU, hface, hface, ← Category.assoc, ← Category.assoc]
        congr 2
        ext : 1 <;> (apply yonedaEquiv.injective; apply stdSimplex.ext; intro j
                     fin_cases j <;> rfl)
      have hl₀₂ : l₀₂.IsEquivalence :=
        (Edge.isEquivalence_iff_of_edge_eq (e := l₀₂) (e' := u₀₂) hdiag).2 hu₀₂
      have hl₁₂ : l₁₂.IsEquivalence := cL.isEquivalence₁₂ hl₀₁ hl₀₂
      have hlift1 : stdSimplex.δ (0 : Fin 3) ≫ lift α₂ α₁ =
          lift (const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1]) := by
        ext : 1 <;> (apply yonedaEquiv.injective; apply stdSimplex.ext; intro j
                     fin_cases j <;> rfl)
      refine (Edge.isEquivalence_iff_of_edge_eq (e := γ.map _) (e' := l₁₂) ?_).2 hl₁₂
      rw [← cL.d₀, hL, hface, ← Category.assoc, hlift1, hF_ev]
      change (evalAt _ Z).app (op ⦋1⦌) (yonedaEquiv γ_hom) = _
      rw [← yonedaEquiv_comp]
  let q := (MonoidalClosed.pre codiscreteBoolEdge.{u}).app Z
  have : CategoricalFibration q := categoricalFibration_pre_of_mono codiscreteBoolEdge.{u}
  let c₀ : ((ihom codiscreteBool.{u}).obj Z) _⦋0⦌ :=
    (ihomObj₀Equiv codiscreteBool Z).symm (const x)
  have hqc₀ : q.app (op ⦋0⦌) c₀ = v₀ := by
    dsimp only [q, c₀, v₀]; rw [pre_app_app_ihomObj₀Equiv_symm, comp_const]
  let γ' : ((ihom (Δ[1] : SSet.{u})).obj Z).Edge (q.app (op ⦋0⦌) c₀) v₁ :=
    γ.ofEq hqc₀.symm rfl
  have hγ'_eq : γ'.IsEquivalence := (Edge.isEquivalence_ofEq_iff _ _).2 hγ_eq
  obtain ⟨h₁, eH, _, hproj⟩ :=
    CategoricalFibration.exists_isEquivalence_lift (p := q) c₀ γ' hγ'_eq
  refine ⟨ihomObj₀Equiv codiscreteBool Z h₁, ?_⟩
  rw [← ihomObj₀Equiv_pre_app]
  have hqh₁ : q.app (op ⦋0⦌) h₁ = v₁ := by
    have h0 := congrArg (((ihom (Δ[1] : SSet.{u})).obj Z).δ 0) hproj
    exact ((eH.map q).tgt_eq.symm.trans h0).trans γ'.tgt_eq
  rw [hqh₁]; dsimp only [v₁]; rw [Equiv.apply_symm_apply]

/-- Two maps `f g : A ⟶ Z` into a quasicategory `Z` are naturally equivalent iff there exists a
`codiscreteBool`-homotopy `H : A ⊗ codiscreteBool ⟶ Z` between them. -/
theorem areNaturallyEquivalent_iff_exists_codiscreteBool_homotopy {A Z : SSet.{u}}
    [Quasicategory Z] (f g : A ⟶ Z) :
    AreNaturallyEquivalent f g ↔
      ∃ H : A ⊗ codiscreteBool.{u} ⟶ Z,
        lift (𝟙 A) (const codiscreteBoolPt₀) ≫ H = f ∧
        lift (𝟙 A) (const codiscreteBoolPt₁) ≫ H = g := by
  constructor
  · intro h
    rw [areNaturallyEquivalent_iff] at h
    obtain ⟨e, he⟩ := h
    obtain ⟨H_cur, hH⟩ := exists_extend_codiscreteBool_of_isEquivalence e he
    refine ⟨MonoidalClosed.uncurry H_cur, ?_, ?_⟩
    · have h0 : codiscreteBoolVert₀ ≫ H_cur =
          yonedaEquiv.symm ((ihomObj₀Equiv A Z).symm f) := by
        rw [← δ_one_comp_codiscreteBoolEdge, Category.assoc, hH,
          stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq]
      have h1 : lift (𝟙 A) (const codiscreteBoolPt₀) ≫ (A ◁ H_cur) =
          lift (𝟙 A) (const ((ihomObj₀Equiv A Z).symm f)) := by
        ext : 1
        · simp
        · simp only [Category.assoc, whiskerLeft_snd, lift_snd_assoc, lift_snd,
            const_eq_terminal_comp]
          exact congrArg (stdSimplex.isTerminalObj₀.from A ≫ ·) h0
      change lift (𝟙 A) (const codiscreteBoolPt₀) ≫ (A ◁ H_cur) ≫ (ihom.ev A).app Z = f
      rw [← Category.assoc, h1, ← ihomObj₀Equiv_apply, Equiv.apply_symm_apply]
    · have h1' : codiscreteBoolVert₁ ≫ H_cur =
          yonedaEquiv.symm ((ihomObj₀Equiv A Z).symm g) := by
        rw [← δ_zero_comp_codiscreteBoolEdge, Category.assoc, hH,
          stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq]
      have h1 : lift (𝟙 A) (const codiscreteBoolPt₁) ≫ (A ◁ H_cur) =
          lift (𝟙 A) (const ((ihomObj₀Equiv A Z).symm g)) := by
        ext : 1
        · simp
        · simp only [Category.assoc, whiskerLeft_snd, lift_snd_assoc, lift_snd,
            const_eq_terminal_comp]
          exact congrArg (stdSimplex.isTerminalObj₀.from A ≫ ·) h1'
      change lift (𝟙 A) (const codiscreteBoolPt₁) ≫ (A ◁ H_cur) ≫ (ihom.ev A).app Z = g
      rw [← Category.assoc, h1, ← ihomObj₀Equiv_apply, Equiv.apply_symm_apply]
  · rintro ⟨H, hH₀, hH₁⟩
    rw [areNaturallyEquivalent_iff]
    let H_cur : codiscreteBool.{u} ⟶ (ihom A).obj Z := MonoidalClosed.curry H
    have hsrc : ((ihom A).obj Z).δ 1 (H_cur.app (op ⦋1⦌) codiscreteBoolEdge₁) =
        (ihomObj₀Equiv A Z).symm f := by
      apply (ihomObj₀Equiv A Z).injective; rw [Equiv.apply_symm_apply]
      have hnat : ((ihom A).obj Z).δ 1 (H_cur.app (op ⦋1⦌) codiscreteBoolEdge₁) =
          H_cur.app (op ⦋0⦌) codiscreteBoolPt₀ := by
        change ((ihom A).obj Z).map (SimplexCategory.δ (1 : Fin 2)).op
          (H_cur.app (op ⦋1⦌) codiscreteBoolEdge₁) = H_cur.app (op ⦋0⦌) codiscreteBoolPt₀
        rw [← NatTrans.naturality_apply H_cur (SimplexCategory.δ (1 : Fin 2)).op]
        congr 1; apply (Codiscrete.equivFun (X := ULift.{u} Bool) (n := 0)).injective
        funext k; fin_cases k; rfl
      rw [hnat, ihomObj₀Equiv_apply]
      have hc : (const (H_cur.app (op ⦋0⦌) codiscreteBoolPt₀) : A ⟶ (ihom A).obj Z) =
          const codiscreteBoolPt₀ ≫ H_cur := (const_comp _ _).symm
      rw [hc]
      have h1 : lift (𝟙 A) (const codiscreteBoolPt₀ ≫ H_cur) =
          lift (𝟙 A) (const codiscreteBoolPt₀) ≫ (A ◁ H_cur) := by ext : 1 <;> simp
      rw [h1, Category.assoc]
      change lift (𝟙 A) (const codiscreteBoolPt₀) ≫ MonoidalClosed.uncurry H_cur = f
      dsimp only [H_cur]; rw [uncurry_curry]; exact hH₀
    have htgt : ((ihom A).obj Z).δ 0 (H_cur.app (op ⦋1⦌) codiscreteBoolEdge₁) =
        (ihomObj₀Equiv A Z).symm g := by
      apply (ihomObj₀Equiv A Z).injective; rw [Equiv.apply_symm_apply]
      have hnat : ((ihom A).obj Z).δ 0 (H_cur.app (op ⦋1⦌) codiscreteBoolEdge₁) =
          H_cur.app (op ⦋0⦌) codiscreteBoolPt₁ := by
        change ((ihom A).obj Z).map (SimplexCategory.δ (0 : Fin 2)).op
          (H_cur.app (op ⦋1⦌) codiscreteBoolEdge₁) = H_cur.app (op ⦋0⦌) codiscreteBoolPt₁
        rw [← NatTrans.naturality_apply H_cur (SimplexCategory.δ (0 : Fin 2)).op]
        congr 1
      rw [hnat, ihomObj₀Equiv_apply]
      have hc : (const (H_cur.app (op ⦋0⦌) codiscreteBoolPt₁) : A ⟶ (ihom A).obj Z) =
          const codiscreteBoolPt₁ ≫ H_cur := (const_comp _ _).symm
      rw [hc]
      have h1 : lift (𝟙 A) (const codiscreteBoolPt₁ ≫ H_cur) =
          lift (𝟙 A) (const codiscreteBoolPt₁) ≫ (A ◁ H_cur) := by ext : 1 <;> simp
      rw [h1, Category.assoc]
      change lift (𝟙 A) (const codiscreteBoolPt₁) ≫ MonoidalClosed.uncurry H_cur = g
      dsimp only [H_cur]; rw [uncurry_curry]; exact hH₁
    let eH : ((ihom A).obj Z).Edge ((ihomObj₀Equiv A Z).symm f) ((ihomObj₀Equiv A Z).symm g) :=
      Edge.mk (H_cur.app (op ⦋1⦌) codiscreteBoolEdge₁) hsrc htgt
    refine ⟨eH, ?_⟩
    exact (Edge.isEquivalence_iff_of_edge_eq (e := eH)
      (e' := (Edge.mk' codiscreteBoolEdge₁).map H_cur) rfl).2
      ((edge_codiscreteBool_isEquivalence codiscreteBoolEdge₁).map H_cur)

end CodiscreteBool

/-! ### Part 2: Weak Categorical Equivalences (`joyalWeakEquivalences`) -/

section JoyalWeakEquivalences

/-- The setoid of natural equivalences on `A ⟶ Z` for a quasicategory `Z`. -/
def joyalHomotopySetoid (A Z : SSet.{u}) [Quasicategory Z] : Setoid (A ⟶ Z) where
  r := AreNaturallyEquivalent
  iseqv := ⟨AreNaturallyEquivalent.refl, AreNaturallyEquivalent.symm, AreNaturallyEquivalent.trans⟩

/-- The set of natural-equivalence (`J`-homotopy) classes of morphisms `A ⟶ Z` into a
quasicategory `Z`. -/
abbrev joyalHomotopy (A Z : SSet.{u}) [Quasicategory Z] : Type u :=
  Quotient (joyalHomotopySetoid A Z)

/-- Precomposition along `f : A ⟶ B` on `joyalHomotopy _ Z`. -/
def joyalHomotopyPre {A B : SSet.{u}} (f : A ⟶ B) (Z : SSet.{u}) [Quasicategory Z] :
    joyalHomotopy B Z → joyalHomotopy A Z :=
  Quotient.lift (fun g ↦ Quotient.mk (joyalHomotopySetoid A Z) (f ≫ g))
    fun _ _ h ↦ Quotient.sound (h.whiskerLeft f)

@[simp]
lemma joyalHomotopy_mk_eq_iff {A Z : SSet.{u}} [Quasicategory Z] (f g : A ⟶ Z) :
    (Quotient.mk (joyalHomotopySetoid A Z) f : joyalHomotopy A Z) =
      Quotient.mk (joyalHomotopySetoid A Z) g ↔ AreNaturallyEquivalent f g :=
  Quotient.eq (r := joyalHomotopySetoid A Z)

@[simp]
lemma joyalHomotopyPre_mk {A B Z : SSet.{u}} [Quasicategory Z] (f : A ⟶ B) (g : B ⟶ Z) :
    joyalHomotopyPre f Z (Quotient.mk (joyalHomotopySetoid B Z) g) =
      Quotient.mk (joyalHomotopySetoid A Z) (f ≫ g) :=
  rfl

@[simp]
lemma joyalHomotopyPre_id (A Z : SSet.{u}) [Quasicategory Z] :
    joyalHomotopyPre (𝟙 A) Z = _root_.id := by
  funext q; refine Quotient.inductionOn q fun g ↦ ?_
  simp

@[simp]
lemma joyalHomotopyPre_comp {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) (Z : SSet.{u})
    [Quasicategory Z] :
    joyalHomotopyPre (f ≫ g) Z = joyalHomotopyPre f Z ∘ joyalHomotopyPre g Z := by
  funext q; refine Quotient.inductionOn q fun h ↦ ?_
  simp [Category.assoc]

/-- The class of **weak categorical (Joyal) equivalences** of simplicial sets: morphisms
`f : A ⟶ B` such that precomposition `joyalHomotopy B Z → joyalHomotopy A Z` is bijective for
every quasicategory `Z`. -/
def joyalWeakEquivalences : MorphismProperty SSet.{u} :=
  fun _ _ f ↦ ∀ (Z : SSet.{u}) [Quasicategory Z], Function.Bijective (joyalHomotopyPre f Z)

lemma mem_joyalWeakEquivalences_iff {A B : SSet.{u}} (f : A ⟶ B) :
    joyalWeakEquivalences f ↔
      ∀ (Z : SSet.{u}) [Quasicategory Z], Function.Bijective (joyalHomotopyPre f Z) :=
  Iff.rfl

instance instJbrU6 : joyalWeakEquivalences.{u}.HasTwoOutOfThreeProperty where
  of_postcomp f g hg hfg Z _ := by
    have hcomp := hfg Z
    rw [joyalHomotopyPre_comp] at hcomp
    exact (Function.Bijective.of_comp_iff _ (hg Z)).1 hcomp
  of_precomp f g hf hfg Z _ := by
    have hcomp := hfg Z
    rw [joyalHomotopyPre_comp] at hcomp
    exact (Function.Bijective.of_comp_iff' (hf Z) _).1 hcomp
  comp_mem f g hf hg Z _ := by
    rw [joyalHomotopyPre_comp]
    exact (hf Z).comp (hg Z)

instance instJbrU7 : joyalWeakEquivalences.{u}.IsMultiplicative where
  id_mem X Z _ := by rw [joyalHomotopyPre_id]; exact Function.bijective_id
  comp_mem f g hf hg := joyalWeakEquivalences.comp_mem f g hf hg

instance instJbrU8 : joyalWeakEquivalences.{u}.RespectsIso :=
  MorphismProperty.respectsIso_of_isStableUnderComposition fun _ _ f _ Z _ ↦ by
    refine Function.bijective_iff_has_inverse.2 ⟨joyalHomotopyPre (inv f) Z, fun q ↦ ?_, fun q ↦ ?_⟩
    · change (joyalHomotopyPre (inv f) Z ∘ joyalHomotopyPre f Z) q = q
      rw [← joyalHomotopyPre_comp, IsIso.inv_hom_id, joyalHomotopyPre_id]; rfl
    · change (joyalHomotopyPre f Z ∘ joyalHomotopyPre (inv f) Z) q = q
      rw [← joyalHomotopyPre_comp, IsIso.hom_inv_id, joyalHomotopyPre_id]; rfl

instance instJbrU9 : joyalWeakEquivalences.{u}.IsStableUnderRetracts where
  of_retract {A B C D f g} h hg Z _ := by
    have hbi := hg Z
    have hleft : joyalHomotopyPre h.i.left Z ∘ joyalHomotopyPre h.r.left Z = _root_.id := by
      rw [← joyalHomotopyPre_comp, h.retract_left]; exact joyalHomotopyPre_id _ _
    have hright : joyalHomotopyPre h.i.right Z ∘ joyalHomotopyPre h.r.right Z = _root_.id := by
      rw [← joyalHomotopyPre_comp, h.retract_right]; exact joyalHomotopyPre_id _ _
    have hw_i : joyalHomotopyPre h.i.left Z ∘ joyalHomotopyPre g Z =
        joyalHomotopyPre f Z ∘ joyalHomotopyPre h.i.right Z := by
      rw [← joyalHomotopyPre_comp, ← joyalHomotopyPre_comp]
      have hw : h.i.left ≫ g = f ≫ h.i.right := h.i.w
      rw [hw]
    have hw_r : joyalHomotopyPre h.r.left Z ∘ joyalHomotopyPre f Z =
        joyalHomotopyPre g Z ∘ joyalHomotopyPre h.r.right Z := by
      rw [← joyalHomotopyPre_comp, ← joyalHomotopyPre_comp]
      have hw : h.r.left ≫ f = g ≫ h.r.right := h.r.w
      rw [hw]
    constructor
    · intro x y hxy
      have h1 : joyalHomotopyPre g Z (joyalHomotopyPre h.r.right Z x) =
          joyalHomotopyPre g Z (joyalHomotopyPre h.r.right Z y) := by
        change (joyalHomotopyPre g Z ∘ joyalHomotopyPre h.r.right Z) x =
          (joyalHomotopyPre g Z ∘ joyalHomotopyPre h.r.right Z) y
        rw [← hw_r]; exact congrArg (joyalHomotopyPre h.r.left Z) hxy
      have h2 := hbi.1 h1
      have h3 := congrArg (joyalHomotopyPre h.i.right Z) h2
      change (joyalHomotopyPre h.i.right Z ∘ joyalHomotopyPre h.r.right Z) x =
        (joyalHomotopyPre h.i.right Z ∘ joyalHomotopyPre h.r.right Z) y at h3
      rwa [hright] at h3
    · intro y
      obtain ⟨z, hz⟩ := hbi.2 (joyalHomotopyPre h.r.left Z y)
      refine ⟨joyalHomotopyPre h.i.right Z z, ?_⟩
      change (joyalHomotopyPre f Z ∘ joyalHomotopyPre h.i.right Z) z = y
      rw [← hw_i]
      change joyalHomotopyPre h.i.left Z (joyalHomotopyPre g Z z) = y
      rw [hz]
      change (joyalHomotopyPre h.i.left Z ∘ joyalHomotopyPre h.r.left Z) y = y
      rw [hleft]; rfl

/-- Any `codiscreteBool`-homotopy equivalence between arbitrary simplicial sets is a weak
categorical equivalence. -/
theorem joyalWeakEquivalences_of_codiscreteBool_homotopyEquiv {A B : SSet.{u}}
    (f : A ⟶ B) (g : B ⟶ A)
    (H₁ : A ⊗ codiscreteBool.{u} ⟶ A)
    (hH₁₀ : lift (𝟙 A) (const codiscreteBoolPt₀) ≫ H₁ = f ≫ g)
    (hH₁₁ : lift (𝟙 A) (const codiscreteBoolPt₁) ≫ H₁ = 𝟙 A)
    (H₂ : B ⊗ codiscreteBool.{u} ⟶ B)
    (hH₂₀ : lift (𝟙 B) (const codiscreteBoolPt₀) ≫ H₂ = g ≫ f)
    (hH₂₁ : lift (𝟙 B) (const codiscreteBoolPt₁) ≫ H₂ = 𝟙 B) :
    joyalWeakEquivalences f := by
  intro Z _
  refine Function.bijective_iff_has_inverse.2 ⟨joyalHomotopyPre g Z, fun q ↦ ?_, fun q ↦ ?_⟩
  · refine Quotient.inductionOn q fun u ↦ ?_
    simp only [joyalHomotopyPre_mk, joyalHomotopy_mk_eq_iff,
      areNaturallyEquivalent_iff_exists_codiscreteBool_homotopy]
    refine ⟨H₂ ≫ u, ?_, ?_⟩
    · rw [← Category.assoc, hH₂₀, Category.assoc]
    · rw [← Category.assoc, hH₂₁, Category.id_comp]
  · refine Quotient.inductionOn q fun u ↦ ?_
    simp only [joyalHomotopyPre_mk, joyalHomotopy_mk_eq_iff,
      areNaturallyEquivalent_iff_exists_codiscreteBool_homotopy]
    refine ⟨H₁ ≫ u, ?_, ?_⟩
    · rw [← Category.assoc, hH₁₀, Category.assoc]
    · rw [← Category.assoc, hH₁₁, Category.id_comp]

/-- Every trivial Kan fibration (`p ∈ (monomorphisms SSet).rlp`) is a weak categorical
equivalence. -/
theorem rlp_monomorphisms_le_joyalWeakEquivalences :
    (MorphismProperty.monomorphisms SSet.{u}).rlp ≤ joyalWeakEquivalences.{u} := by
  intro X Y p hp
  have hinit : Mono (initial.to Y) := by
    rw [NatTrans.mono_iff_mono_app]; intro d; rw [mono_iff_injective]; intro a
    exact False.elim (((initialIsInitial.to
      ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})).app (op ⦋0⦌)
      ((⊥_ SSet.{u}).map (SimplexCategory.const ⦋0⦌ d.unop 0).op a)).2)
  have : HasLiftingProperty (initial.to Y) p := hp _ hinit
  let sq_sec : CommSq (initial.to X) (initial.to Y) p (𝟙 Y) := ⟨initialIsInitial.hom_ext _ _⟩
  let s : Y ⟶ X := sq_sec.lift
  have hs : s ≫ p = 𝟙 Y := sq_sec.fac_right
  let t_bd : X ⊗ (∂Δ[1] : SSet.{u}) ⟶ X :=
    { app d := ↾fun q ↦
        if (stdSimplex.objEquiv q.2.1).toOrderHom 0 = 0 then (p ≫ s).app d q.1 else q.1
      naturality d₁ d₂ θ := by
        ext q
        have hθ : (stdSimplex.objEquiv ((∂Δ[1] : SSet.{u}).map θ q.2).1).toOrderHom 0 =
            (stdSimplex.objEquiv q.2.1).toOrderHom 0 := boundaryOne_const q.2 (θ.unop.toOrderHom 0)
        change (if (stdSimplex.objEquiv ((∂Δ[1] : SSet.{u}).map θ q.2).1).toOrderHom 0 = 0
          then (p ≫ s).app d₂ (X.map θ q.1) else X.map θ q.1) =
          X.map θ (if (stdSimplex.objEquiv q.2.1).toOrderHom 0 = 0
            then (p ≫ s).app d₁ q.1 else q.1)
        rw [hθ]
        split_ifs
        · exact NatTrans.naturality_apply (p ≫ s) θ q.1
        · rfl }
  have hsqH : CommSq t_bd (X ◁ codiscreteBoolBoundary.{u}) p (fst X codiscreteBool ≫ p) := ⟨by
    apply NatTrans.ext; funext d; ext q
    change p.app d (if (stdSimplex.objEquiv q.2.1).toOrderHom 0 = 0
      then (p ≫ s).app d q.1 else q.1) = p.app d q.1
    split_ifs
    · change (p ≫ s ≫ p).app d q.1 = p.app d q.1; rw [hs, Category.comp_id]
    · rfl⟩
  have : HasLiftingProperty (X ◁ codiscreteBoolBoundary.{u}) p :=
    hp _ (mono_whiskerLeft_sset X codiscreteBoolBoundary.{u})
  let H : X ⊗ codiscreteBool.{u} ⟶ X := hsqH.lift
  have hH₀ : lift (𝟙 X) (const codiscreteBoolPt₀) ≫ H = p ≫ s := by
    have hl : lift (𝟙 X) (const codiscreteBoolPt₀) =
        lift (𝟙 X) (const boundaryOneVert₀) ≫ (X ◁ codiscreteBoolBoundary.{u}) := by
      ext : 1
      · simp
      · simp only [Category.assoc, lift_snd, lift_snd_assoc, whiskerLeft_snd, const_comp]
        rw [codiscreteBoolBoundary_vert₀]
    rw [hl, Category.assoc, hsqH.fac_left]
    apply NatTrans.ext; funext d; ext x
    change (if (0 : Fin 2) = 0 then (p ≫ s).app d x else x) = (p ≫ s).app d x
    simp
  have hH₁ : lift (𝟙 X) (const codiscreteBoolPt₁) ≫ H = 𝟙 X := by
    have hl : lift (𝟙 X) (const codiscreteBoolPt₁) =
        lift (𝟙 X) (const boundaryOneVert₁) ≫ (X ◁ codiscreteBoolBoundary.{u}) := by
      ext : 1
      · simp
      · simp only [Category.assoc, lift_snd, lift_snd_assoc, whiskerLeft_snd, const_comp]
        rw [codiscreteBoolBoundary_vert₁]
    rw [hl, Category.assoc, hsqH.fac_left]
    apply NatTrans.ext; funext d; ext x
    change (if (1 : Fin 2) = 0 then (p ≫ s).app d x else x) = x
    simp
  exact joyalWeakEquivalences_of_codiscreteBool_homotopyEquiv p s H hH₀ hH₁
    (fst Y codiscreteBool) (by rw [hs]; simp) (by simp)

/-- If `(pre f).app Z ∈ monomorphisms.rlp` for every quasicategory `Z`, then `f` is a weak
categorical equivalence. -/
theorem joyalWeakEquivalences_of_pre_rlp_monomorphisms {A B : SSet.{u}} (f : A ⟶ B)
    (hf : ∀ (Z : SSet.{u}) [Quasicategory Z],
      (MorphismProperty.monomorphisms SSet.{u}).rlp ((MonoidalClosed.pre f).app Z)) :
    joyalWeakEquivalences f := by
  intro Z _
  let p := (MonoidalClosed.pre f).app Z
  have hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p := hf Z
  constructor
  · intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun g₁ g₂ hq ↦ ?_) hq
    rw [joyalHomotopy_mk_eq_iff]
    rw [joyalHomotopyPre_mk, joyalHomotopyPre_mk, joyalHomotopy_mk_eq_iff,
      areNaturallyEquivalent_iff_exists_codiscreteBool_homotopy] at hq
    rw [areNaturallyEquivalent_iff_exists_codiscreteBool_homotopy]
    obtain ⟨H_A, hA₀, hA₁⟩ := hq
    let b_cur : codiscreteBool.{u} ⟶ (ihom A).obj Z := MonoidalClosed.curry H_A
    let v₁ : ((ihom B).obj Z) _⦋0⦌ := (ihomObj₀Equiv B Z).symm g₁
    let v₂ : ((ihom B).obj Z) _⦋0⦌ := (ihomObj₀Equiv B Z).symm g₂
    let t_bd : (∂Δ[1] : SSet.{u}) ⟶ (ihom B).obj Z := boundaryOneMap v₁ v₂
    have hpb₀ : codiscreteBoolVert₀ ≫ b_cur = yonedaEquiv.symm (p.app (op ⦋0⦌) v₁) := by
      apply yonedaEquiv.injective; rw [Equiv.apply_symm_apply]
      apply (ihomObj₀Equiv A Z).injective
      rw [ihomObj₀Equiv_pre_app]; dsimp only [v₁]; rw [Equiv.apply_symm_apply, ihomObj₀Equiv_apply]
      have h1 : yonedaEquiv (codiscreteBoolVert₀ ≫ b_cur) =
          b_cur.app (op ⦋0⦌) codiscreteBoolPt₀ := by
        rw [yonedaEquiv_comp, codiscreteBoolVert₀, Equiv.apply_symm_apply]
      rw [h1]
      have hc : (const (b_cur.app (op ⦋0⦌) codiscreteBoolPt₀) : A ⟶ (ihom A).obj Z) =
          const codiscreteBoolPt₀ ≫ b_cur := (const_comp _ _).symm
      rw [hc]
      have hl : lift (𝟙 A) (const codiscreteBoolPt₀ ≫ b_cur) =
          lift (𝟙 A) (const codiscreteBoolPt₀) ≫ (A ◁ b_cur) := by ext : 1 <;> simp
      rw [hl, Category.assoc]
      change lift (𝟙 A) (const codiscreteBoolPt₀) ≫ MonoidalClosed.uncurry b_cur = f ≫ g₁
      dsimp only [b_cur]; rw [uncurry_curry]; exact hA₀
    have hpb₁ : codiscreteBoolVert₁ ≫ b_cur = yonedaEquiv.symm (p.app (op ⦋0⦌) v₂) := by
      apply yonedaEquiv.injective; rw [Equiv.apply_symm_apply]
      apply (ihomObj₀Equiv A Z).injective
      rw [ihomObj₀Equiv_pre_app]; dsimp only [v₂]; rw [Equiv.apply_symm_apply, ihomObj₀Equiv_apply]
      have h1 : yonedaEquiv (codiscreteBoolVert₁ ≫ b_cur) =
          b_cur.app (op ⦋0⦌) codiscreteBoolPt₁ := by
        rw [yonedaEquiv_comp, codiscreteBoolVert₁, Equiv.apply_symm_apply]
      rw [h1]
      have hc : (const (b_cur.app (op ⦋0⦌) codiscreteBoolPt₁) : A ⟶ (ihom A).obj Z) =
          const codiscreteBoolPt₁ ≫ b_cur := (const_comp _ _).symm
      rw [hc]
      have hl : lift (𝟙 A) (const codiscreteBoolPt₁ ≫ b_cur) =
          lift (𝟙 A) (const codiscreteBoolPt₁) ≫ (A ◁ b_cur) := by ext : 1 <;> simp
      rw [hl, Category.assoc]
      change lift (𝟙 A) (const codiscreteBoolPt₁) ≫ MonoidalClosed.uncurry b_cur = f ≫ g₂
      dsimp only [b_cur]; rw [uncurry_curry]; exact hA₁
    have hsq : CommSq t_bd codiscreteBoolBoundary.{u} p b_cur := ⟨by
      apply NatTrans.ext; funext d; obtain ⟨⟨n⟩⟩ := d; ext s
      change p.app (op ⦋n⦌)
        (if (stdSimplex.objEquiv s.1).toOrderHom 0 = 0 then
          ((ihom B).obj Z).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op v₁
        else ((ihom B).obj Z).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op v₂) =
        b_cur.app (op ⦋n⦌) (codiscreteBoolBoundary.app (op ⦋n⦌) s)
      split_ifs with h0
      · have hs_bd : codiscreteBoolBoundary.app (op ⦋n⦌) s =
            codiscreteBool.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op codiscreteBoolPt₀ := by
          apply (Codiscrete.equivFun (X := ULift.{u} Bool) (n := n)).injective
          funext k
          change Codiscrete.equivFun (codiscreteBoolEdge.app (op ⦋n⦌) s.1) k = ULift.up false
          rw [codiscreteBoolEdge_app_objEquiv, boundaryOne_const s k, h0]; rfl
        rw [hs_bd, NatTrans.naturality_apply p, NatTrans.naturality_apply b_cur]
        congr 1
        have h := congrArg yonedaEquiv hpb₀
        rw [yonedaEquiv_comp, Equiv.apply_symm_apply] at h
        simp only [codiscreteBoolVert₀, Equiv.apply_symm_apply] at h
        exact h.symm
      · have hs_bd : codiscreteBoolBoundary.app (op ⦋n⦌) s =
            codiscreteBool.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op codiscreteBoolPt₁ := by
          apply (Codiscrete.equivFun (X := ULift.{u} Bool) (n := n)).injective
          funext k
          change Codiscrete.equivFun (codiscreteBoolEdge.app (op ⦋n⦌) s.1) k = ULift.up true
          rw [codiscreteBoolEdge_app_objEquiv, boundaryOne_const s k,
            ite_eq_right_iff.2 (fun h ↦ False.elim (h0 h))]
        rw [hs_bd, NatTrans.naturality_apply p, NatTrans.naturality_apply b_cur]
        congr 1
        have h := congrArg yonedaEquiv hpb₁
        rw [yonedaEquiv_comp, Equiv.apply_symm_apply] at h
        simp only [codiscreteBoolVert₁, Equiv.apply_symm_apply] at h
        exact h.symm⟩
    have : HasLiftingProperty codiscreteBoolBoundary.{u} p := hp _ inferInstance
    let L : codiscreteBool.{u} ⟶ (ihom B).obj Z := hsq.lift
    refine ⟨MonoidalClosed.uncurry L, ?_, ?_⟩
    · have hL0 : L.app (op ⦋0⦌) codiscreteBoolPt₀ = v₁ := by
        rw [← codiscreteBoolBoundary_vert₀, ← CategoryTheory.comp_apply, ← SSet.comp_app,
          hsq.fac_left]
        exact boundaryOneMap_vert₀ v₁ v₂
      have h1 : lift (𝟙 B) (const codiscreteBoolPt₀) ≫ (B ◁ L) = lift (𝟙 B) (const v₁) := by
        ext : 1 <;> simp [const_comp, hL0]
      change lift (𝟙 B) (const codiscreteBoolPt₀) ≫ (B ◁ L) ≫ (ihom.ev B).app Z = g₁
      rw [← Category.assoc, h1, ← ihomObj₀Equiv_apply]; dsimp only [v₁]; rw [Equiv.apply_symm_apply]
    · have hL1 : L.app (op ⦋0⦌) codiscreteBoolPt₁ = v₂ := by
        rw [← codiscreteBoolBoundary_vert₁, ← CategoryTheory.comp_apply, ← SSet.comp_app,
          hsq.fac_left]
        exact boundaryOneMap_vert₁ v₁ v₂
      have h1 : lift (𝟙 B) (const codiscreteBoolPt₁) ≫ (B ◁ L) = lift (𝟙 B) (const v₂) := by
        ext : 1 <;> simp [const_comp, hL1]
      change lift (𝟙 B) (const codiscreteBoolPt₁) ≫ (B ◁ L) ≫ (ihom.ev B).app Z = g₂
      rw [← Category.assoc, h1, ← ihomObj₀Equiv_apply]; dsimp only [v₂]; rw [Equiv.apply_symm_apply]
  · intro q
    refine Quotient.inductionOn q fun g ↦ ?_
    have : HasLiftingProperty ∂Δ[0].ι p := hp _ inferInstance
    have hinit0 : IsInitial (∂Δ[0] : SSet.{u}) :=
      Subcomplex.isInitialBot.ofIso (Subcomplex.eqToIso boundary_zero).symm
    let sq : CommSq (hinit0.to _) ∂Δ[0].ι p (yonedaEquiv.symm ((ihomObj₀Equiv A Z).symm g)) :=
      ⟨hinit0.hom_ext _ _⟩
    refine ⟨Quotient.mk (joyalHomotopySetoid B Z) (ihomObj₀Equiv B Z (yonedaEquiv sq.lift)), ?_⟩
    rw [joyalHomotopyPre_mk]; congr 1
    rw [← ihomObj₀Equiv_pre_app]
    have h1 := congrArg yonedaEquiv sq.fac_right
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply] at h1
    change ihomObj₀Equiv A Z (p.app (op ⦋0⦌) (yonedaEquiv sq.lift)) = g
    rw [h1, Equiv.apply_symm_apply]

/-- Every inner anodyne extension is a weak categorical equivalence. -/
theorem innerAnodyneExtensions_le_joyalWeakEquivalences :
    innerAnodyneExtensions.{u} ≤ joyalWeakEquivalences.{u} := by
  intro A B i hi
  refine joyalWeakEquivalences_of_pre_rlp_monomorphisms i fun Z _ ↦ ?_
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {t b} sq ↦ ?_⟩
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i ∂Δ[n].ι
  have hP_ia : innerAnodyneExtensions P.ι := innerAnodyneExtensions_pushoutObjObjι' P hi
  have : InnerFibration (stdSimplex.isTerminalObj₀.from Z) :=
    (quasicategory_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).1 inferInstance
  have : HasLiftingProperty P.ι (stdSimplex.isTerminalObj₀.from Z) :=
    hP_ia (stdSimplex.isTerminalObj₀.from Z) (mem_innerFibrations _)
  have h_agree : (i ▷ (∂Δ[n] : SSet.{u})) ≫ MonoidalClosed.uncurry t =
      (A ◁ ∂Δ[n].ι) ≫ MonoidalClosed.uncurry b := by
    rw [← uncurry_natural_left, ← sq.w, uncurry_pre_app]
  let w : P.pt ⟶ Z := P.isPushout.desc (MonoidalClosed.uncurry t) (MonoidalClosed.uncurry b) h_agree
  let sqP : CommSq w P.ι (stdSimplex.isTerminalObj₀.from Z) (stdSimplex.isTerminalObj₀.from _) :=
    ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  let l : Δ[n] ⟶ (ihom B).obj Z := MonoidalClosed.curry sqP.lift
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply MonoidalClosed.uncurry_injective
    rw [uncurry_natural_left]; dsimp only [l]; rw [uncurry_curry]
    have h1 := congrArg (P.inl ≫ ·) sqP.fac_left
    rw [← Category.assoc, P.inl_ι] at h1
    exact h1.trans (P.isPushout.inl_desc _ _ h_agree)
  · apply MonoidalClosed.uncurry_injective
    rw [uncurry_pre_app]; dsimp only [l]; rw [uncurry_curry]
    have h1 := congrArg (P.inr ≫ ·) sqP.fac_left
    rw [← Category.assoc, P.inr_ι] at h1
    exact h1.trans (P.isPushout.inr_desc _ _ h_agree)

/-- The vertex inclusion `codiscreteBoolVert₀ : Δ[0] ⟶ codiscreteBool` is a weak categorical
equivalence. -/
theorem codiscreteBoolVert₀_mem_joyalWeakEquivalences :
    joyalWeakEquivalences codiscreteBoolVert₀.{u} := by
  refine joyalWeakEquivalences_of_pre_rlp_monomorphisms codiscreteBoolVert₀ fun Z _ ↦ ?_
  let ev0 : (ihom (Δ[0] : SSet.{u})).obj Z ⟶ Z := evalAt (stdSimplex.obj₀Equiv.symm 0) Z
  have hev0_iso : IsIso ev0 := by
    refine ⟨MonoidalClosed.curry (snd Δ[0] Z), ?_, ?_⟩
    · apply MonoidalClosed.uncurry_injective
      rw [uncurry_natural_left, uncurry_curry]
      change (Δ[0] ◁ ev0) ≫ snd Δ[0] Z = (ihom.ev Δ[0]).app Z
      rw [whiskerLeft_snd]; dsimp only [ev0]; rw [evalAt_eq, ← Category.assoc]
      have h1 : snd Δ[0] ((ihom (Δ[0] : SSet.{u})).obj Z) ≫
          lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) = 𝟙 _ := by
        ext : 1
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · simp
      rw [h1, Category.id_comp]
    · dsimp only [ev0]; rw [curry_evalAt]; simp
  have hcomp : (MonoidalClosed.pre codiscreteBoolVert₀.{u}).app Z ≫ ev0 =
      evalAt codiscreteBoolPt₀ Z := by
    dsimp only [ev0]; rw [pre_app_evalAt]; congr 1
  have hrlp : (MorphismProperty.monomorphisms SSet.{u}).rlp (evalAt codiscreteBoolPt₀ Z) :=
    eval0_codiscreteBool_rlp_monomorphisms Z
  have heq : (MonoidalClosed.pre codiscreteBoolVert₀.{u}).app Z =
      evalAt codiscreteBoolPt₀ Z ≫ inv ev0 := by
    rw [← hcomp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [heq]
  exact MorphismProperty.comp_mem _ _ _ hrlp (MorphismProperty.of_isIso _ _)

end JoyalWeakEquivalences

end SSet
