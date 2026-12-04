module

public import PaperLib.CategoryTheory.HigherToposAlgebra.AdjointFunctor
public import PaperLib.CategoryTheory.HigherToposAlgebra.PlainFilling
public import PaperLib.CategoryTheory.HigherToposAlgebra.QCatCalculus

/-!
# Plain Adjoint Functor Theorem for Quasicategories

Constructs bicategorical adjunctions `F ⊣ G` in `SSet.QCat` from terminal sections of
`pPlain F : MPlain F ⟶ C` (`SSet.adjunctionOfTerminalSection`,
`SSet.isInfinityAdjunction_of_terminalSection`), identifies the induced homotopy-category counit
(`SSet.mapHomotopyCategoryAdjunction_counit_app_eq`), and deduces the plain Adjoint Functor
Theorem (`SSet.exists_rightAdjoint_of_preservesSmallColimits`).
-/

public section

universe u

open CategoryTheory Bicategory Limits Opposite Simplicial MonoidalCategory
  CartesianMonoidalCategory MorphismProperty

namespace SSet

/-! ### 4. Constructing an $\infty$-adjunction from a terminal section of `MPlain F` -/

section PlainAdjunction

variable {B C : SSet.{u}}

private lemma qcatHom₂OfHomotopy_comp_eqToHom {X Y : QCat.{u}} {f g g' : X ⟶ Y} (h : g = g')
    (H : X.obj ⊗ Δ[1] ⟶ Y.obj) (h0 h1) :
    qcatHom₂OfHomotopy (f := f) (g := g) H h0 h1 ≫ eqToHom h =
      qcatHom₂OfHomotopy (f := f) (g := g') H h0 (h1.trans (congrArg (fun u ↦ u.hom) h)) := by
  subst h; simp

private lemma eqToHom_comp_qcatHom₂OfHomotopy {X Y : QCat.{u}} {f' f g : X ⟶ Y} (h : f' = f)
    (H : X.obj ⊗ Δ[1] ⟶ Y.obj) (h0 h1) :
    eqToHom h ≫ qcatHom₂OfHomotopy (f := f) (g := g) H h0 h1 =
      qcatHom₂OfHomotopy (f := f') (g := g) H (h0.trans (congrArg (fun u ↦ u.hom) h.symm)) h1 := by
  subst h; simp

/-- Every terminal vertex selection for `PullbackSlice F c` yields a terminal section of
`pPlain F : MPlain F ⟶ C`. -/
theorem exists_terminalSection_mPlain [Quasicategory C] (F : B ⟶ C)
    (hTerm : ∀ c : C _⦋0⦌, ∃ t : (PullbackSlice F c) _⦋0⦌,
      (PullbackSlice F c).IsTerminalVertex t) :
    ∃ s : C ⟶ MPlain F, s ≫ pPlain F = 𝟙 C ∧
      ∀ c : C _⦋0⦌, IsTerminalMPlainVertex F (s.app (op ⦋0⦌) c) := by
  classical
  let v : C _⦋0⦌ → (MPlain F) _⦋0⦌ := fun c ↦ mPlainOfPullbackSlice F c (hTerm c).choose
  have hv_p : ∀ c, (pPlain F).app (op ⦋0⦌) (v c) = c := fun _ ↦ rfl
  have hv_term : ∀ c, IsTerminalMPlainVertex F (v c) := fun c ↦ by
    change (PullbackSlice F c).IsTerminalVertex
      (mPlainVertexToPullbackSlice F (mPlainOfPullbackSlice F c (hTerm c).choose))
    rw [mPlainVertexToPullbackSlice_ofPullbackSlice]
    exact (hTerm c).choose_spec
  obtain ⟨s, hs_p, hs_v⟩ := skeletal_terminal_section (pPlain F) (IsTerminalMPlainVertex F)
    (fun m σ₀ τ hp ht ↦ mPlain_terminal_fill F m σ₀ τ hp ht) v hv_p hv_term
  exact ⟨s, hs_p, fun c ↦ (hs_v c).symm ▸ hv_term c⟩

/-- Two morphisms out of `(∂Δ[1] : SSet.{u}) ⊗ Y` agree if their restrictions to the `0`-
and `1`-vertices agree. -/
lemma boundaryOne_prod_hom_ext {Y Z : SSet.{u}} {g₁ g₂ : (∂Δ[1] : SSet.{u}) ⊗ Y ⟶ Z}
    (h0 : lift (const (boundary.vertex 0 0)) (𝟙 Y) ≫ g₁ =
      lift (const (boundary.vertex 0 0)) (𝟙 Y) ≫ g₂)
    (h1 : lift (const (boundary.vertex 0 1)) (𝟙 Y) ≫ g₁ =
      lift (const (boundary.vertex 0 1)) (𝟙 Y) ≫ g₂) : g₁ = g₂ := by
  refine NatTrans.ext (funext fun ⟨⟨d⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨a, ha⟩, y⟩ ↦ ?_)
  have hns : ¬ Function.Surjective (a : (Δ[1] : SSet.{u}) _⦋d⦌) := by
    simpa [boundary] using ha
  have hconst : ∀ i : Fin (d + 1), a i = a 0 := by
    intro i; by_contra hne; apply hns; intro b
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
    · have : a 0 = 0 ∨ a i = 0 := by
        generalize a 0 = u at hne ⊢; generalize a i = v at hne ⊢
        revert hne; fin_cases u <;> fin_cases v <;> decide
      rcases this with h | h
      · exact ⟨0, h⟩
      · exact ⟨i, h⟩
    · have hj : j = 0 := Subsingleton.elim _ _; subst hj
      have : a 0 = 1 ∨ a i = 1 := by
        generalize a 0 = u at hne ⊢; generalize a i = v at hne ⊢
        revert hne; fin_cases u <;> fin_cases v <;> decide
      rcases this with h | h
      · exact ⟨0, h⟩
      · exact ⟨i, h⟩
  by_cases hz : a 0 = 0
  · have ha_eq : (⟨a, ha⟩ : (∂Δ[1] : SSet.{u}) _⦋d⦌) =
        (const (X := Y) (boundary.vertex 0 0)).app (op ⦋d⦌) y := by
      apply Subtype.ext; refine stdSimplex.ext _ _ fun i ↦ ?_
      rw [hconst i, hz]
      change (0 : Fin 2) = ((boundary.vertex 0 0).val : (Δ[1] : SSet.{u}) _⦋0⦌) 0
      rw [boundary.vertex_val]; rfl
    have h0' := ConcreteCategory.congr_hom (NatTrans.congr_app h0 (op ⦋d⦌)) y
    change g₁.app (op ⦋d⦌) ((const (X := Y) (boundary.vertex 0 0)).app (op ⦋d⦌) y, y) =
      g₂.app (op ⦋d⦌) ((const (X := Y) (boundary.vertex 0 0)).app (op ⦋d⦌) y, y) at h0'
    rw [← ha_eq] at h0'
    exact h0'
  · have ho : a 0 = 1 := by
      generalize a 0 = u at hz ⊢; revert hz; fin_cases u <;> decide
    have ha_eq : (⟨a, ha⟩ : (∂Δ[1] : SSet.{u}) _⦋d⦌) =
        (const (X := Y) (boundary.vertex 0 1)).app (op ⦋d⦌) y := by
      apply Subtype.ext; refine stdSimplex.ext _ _ fun i ↦ ?_
      rw [hconst i, ho]
      change (1 : Fin 2) = ((boundary.vertex 0 1).val : (Δ[1] : SSet.{u}) _⦋0⦌) 0
      rw [boundary.vertex_val]; rfl
    have h1' := ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋d⦌)) y
    change g₁.app (op ⦋d⦌) ((const (X := Y) (boundary.vertex 0 1)).app (op ⦋d⦌) y, y) =
      g₂.app (op ⦋d⦌) ((const (X := Y) (boundary.vertex 0 1)).app (op ⦋d⦌) y, y) at h1'
    rw [← ha_eq] at h1'
    exact h1'

/-- The `min` operation `Δ[1] ⊗ Δ[1] ⟶ Δ[1]`, sending `(s, t) ↦ s ⊓ t`. -/
private def minStdSimplexOne : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] where
  app := fun ⟨⟨_⟩⟩ ↦ TypeCat.ofHom fun ⟨s, t⟩ ↦
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨
      fun i ↦ min (s i) (t i),
      fun _ _ hab ↦ min_le_min ((stdSimplex.objEquiv s).toOrderHom.monotone hab)
        ((stdSimplex.objEquiv t).toOrderHom.monotone hab)⟩)
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ stdSimplex.ext _ _ fun _ ↦ rfl

/-- The lower triangle `Δ[2] ⟶ Δ[1] ⊗ Δ[1]` sending `0 ↦ (0, 0), 1 ↦ (1, 0), 2 ↦ (1, 1)`. -/
private def triLo : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  lift
    (SSet.stdSimplex.{u}.map (SimplexCategory.Hom.mk ⟨(![0, 1, 1] : Fin 3 → Fin 2), by decide⟩))
    (SSet.stdSimplex.{u}.map (SimplexCategory.Hom.mk ⟨(![0, 0, 1] : Fin 3 → Fin 2), by decide⟩))

/-- The upper triangle `Δ[2] ⟶ Δ[1] ⊗ Δ[1]` sending `0 ↦ (0, 0), 1 ↦ (0, 1), 2 ↦ (1, 1)`. -/
private def triHi : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  lift
    (SSet.stdSimplex.{u}.map (SimplexCategory.Hom.mk ⟨(![0, 0, 1] : Fin 3 → Fin 2), by decide⟩))
    (SSet.stdSimplex.{u}.map (SimplexCategory.Hom.mk ⟨(![0, 1, 1] : Fin 3 → Fin 2), by decide⟩))

private lemma delta2_comp_triLo :
    stdSimplex.δ (2 : Fin 3) ≫ triLo.{u} =
      lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm 0)) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, triLo, lift_fst, lift_fst]
    refine NatTrans.ext (funext fun ⟨⟨_⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun a ↦
      stdSimplex.ext _ _ fun i ↦ ?_)
    change (![0, 1, 1] : Fin 3 → Fin 2) ((2 : Fin 3).succAbove (a i)) = a i
    generalize a i = x; fin_cases x <;> decide
  · rw [Category.assoc, triLo, lift_snd, lift_snd]
    refine NatTrans.ext (funext fun ⟨⟨_⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun a ↦
      stdSimplex.ext _ _ fun i ↦ ?_)
    change (![0, 0, 1] : Fin 3 → Fin 2) ((2 : Fin 3).succAbove (a i)) = 0
    generalize a i = x; fin_cases x <;> decide

private lemma delta0_comp_triLo :
    stdSimplex.δ (0 : Fin 3) ≫ triLo.{u} =
      lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, triLo, lift_fst, lift_fst]
    refine NatTrans.ext (funext fun ⟨⟨_⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun a ↦
      stdSimplex.ext _ _ fun i ↦ ?_)
    change (![0, 1, 1] : Fin 3 → Fin 2) ((0 : Fin 3).succAbove (a i)) = 1
    generalize a i = x; fin_cases x <;> decide
  · rw [Category.assoc, triLo, lift_snd, lift_snd]
    refine NatTrans.ext (funext fun ⟨⟨_⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun a ↦
      stdSimplex.ext _ _ fun i ↦ ?_)
    change (![0, 0, 1] : Fin 3 → Fin 2) ((0 : Fin 3).succAbove (a i)) = a i
    generalize a i = x; fin_cases x <;> decide

private lemma delta1_comp_triLo :
    stdSimplex.δ (1 : Fin 3) ≫ triLo.{u} = lift (𝟙 Δ[1]) (𝟙 Δ[1]) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, triLo, lift_fst, lift_fst]
    refine NatTrans.ext (funext fun ⟨⟨_⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun a ↦
      stdSimplex.ext _ _ fun i ↦ ?_)
    change (![0, 1, 1] : Fin 3 → Fin 2) ((1 : Fin 3).succAbove (a i)) = a i
    generalize a i = x; fin_cases x <;> decide
  · rw [Category.assoc, triLo, lift_snd, lift_snd]
    refine NatTrans.ext (funext fun ⟨⟨_⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun a ↦
      stdSimplex.ext _ _ fun i ↦ ?_)
    change (![0, 0, 1] : Fin 3 → Fin 2) ((1 : Fin 3).succAbove (a i)) = a i
    generalize a i = x; fin_cases x <;> decide

private lemma delta2_comp_triHi :
    stdSimplex.δ (2 : Fin 3) ≫ triHi.{u} =
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, triHi, lift_fst, lift_fst]
    refine NatTrans.ext (funext fun ⟨⟨_⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun a ↦
      stdSimplex.ext _ _ fun i ↦ ?_)
    change (![0, 0, 1] : Fin 3 → Fin 2) ((2 : Fin 3).succAbove (a i)) = 0
    generalize a i = x; fin_cases x <;> decide
  · rw [Category.assoc, triHi, lift_snd, lift_snd]
    refine NatTrans.ext (funext fun ⟨⟨_⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun a ↦
      stdSimplex.ext _ _ fun i ↦ ?_)
    change (![0, 1, 1] : Fin 3 → Fin 2) ((2 : Fin 3).succAbove (a i)) = a i
    generalize a i = x; fin_cases x <;> decide

private lemma delta0_comp_triHi :
    stdSimplex.δ (0 : Fin 3) ≫ triHi.{u} =
      lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm 1)) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, triHi, lift_fst, lift_fst]
    refine NatTrans.ext (funext fun ⟨⟨_⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun a ↦
      stdSimplex.ext _ _ fun i ↦ ?_)
    change (![0, 0, 1] : Fin 3 → Fin 2) ((0 : Fin 3).succAbove (a i)) = a i
    generalize a i = x; fin_cases x <;> decide
  · rw [Category.assoc, triHi, lift_snd, lift_snd]
    refine NatTrans.ext (funext fun ⟨⟨_⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun a ↦
      stdSimplex.ext _ _ fun i ↦ ?_)
    change (![0, 1, 1] : Fin 3 → Fin 2) ((0 : Fin 3).succAbove (a i)) = 1
    generalize a i = x; fin_cases x <;> decide

private lemma delta1_comp_triHi :
    stdSimplex.δ (1 : Fin 3) ≫ triHi.{u} = lift (𝟙 Δ[1]) (𝟙 Δ[1]) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, triHi, lift_fst, lift_fst]
    refine NatTrans.ext (funext fun ⟨⟨_⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun a ↦
      stdSimplex.ext _ _ fun i ↦ ?_)
    change (![0, 0, 1] : Fin 3 → Fin 2) ((1 : Fin 3).succAbove (a i)) = a i
    generalize a i = x; fin_cases x <;> decide
  · rw [Category.assoc, triHi, lift_snd, lift_snd]
    refine NatTrans.ext (funext fun ⟨⟨_⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun a ↦
      stdSimplex.ext _ _ fun i ↦ ?_)
    change (![0, 1, 1] : Fin 3 → Fin 2) ((1 : Fin 3).succAbove (a i)) = a i
    generalize a i = x; fin_cases x <;> decide

private lemma lift_const_boundary_vertex_zero_comp_ι {Y : SSet.{u}} :
    lift (const (boundary.vertex 0 0)) (𝟙 Y) ≫ (∂Δ[1].ι ▷ Y) =
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Y) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp)
  refine NatTrans.ext (funext fun ⟨_⟩ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    stdSimplex.ext _ _ fun _ ↦ ?_)
  change ((boundary.vertex 0 0).val : (Δ[1] : SSet.{u}) _⦋0⦌) 0 = 0
  rw [boundary.vertex_val]; rfl

private lemma lift_const_boundary_vertex_one_comp_ι {Y : SSet.{u}} :
    lift (const (boundary.vertex 0 1)) (𝟙 Y) ≫ (∂Δ[1].ι ▷ Y) =
      lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Y) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp)
  refine NatTrans.ext (funext fun ⟨_⟩ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    stdSimplex.ext _ _ fun _ ↦ ?_)
  change ((boundary.vertex 0 1).val : (Δ[1] : SSet.{u}) _⦋0⦌) 0 = 1
  rw [boundary.vertex_val]; rfl

/-- The counit edge `F(G(c)) ⟶ c` extracted from a terminal section `s : C ⟶ MPlain F`. -/
noncomputable def counitEdgeOfSection {F : B ⟶ C} (s : C ⟶ MPlain F)
    (hs_p : s ≫ pPlain F = 𝟙 C) (c : C _⦋0⦌) :
    C.Edge (F.app (op ⦋0⦌) ((s ≫ bPlain F).app (op ⦋0⦌) c)) c :=
  homotopyEvalEdge (MPlain.toHomotopy s)
    (MPlain.toHomotopy_comp_zero s)
    ((MPlain.toHomotopy_comp_one s).trans hs_p) c

@[simp]
lemma counitEdgeOfSection_edge {F : B ⟶ C} (s : C ⟶ MPlain F)
    (hs_p : s ≫ pPlain F = 𝟙 C) (c : C _⦋0⦌) :
    (counitEdgeOfSection s hs_p c).edge =
      (MPlain.toHomotopy s).app (op ⦋1⦌)
        ((C.σ 0 c, yonedaEquiv (𝟙 Δ[1])) : (C ⊗ Δ[1]) _⦋1⦌) :=
  homotopyEvalEdge_edge _ _ _ c

private lemma exists_unitLift_of_terminalSection [Quasicategory C]
    {F : B ⟶ C} (s : C ⟶ MPlain F) (hs_p : s ≫ pPlain F = 𝟙 C)
    (hs_term : ∀ c : C _⦋0⦌, IsTerminalMPlainVertex F (s.app (op ⦋0⦌) c)) :
    ∃ L : (Δ[1] : SSet.{u}) ⊗ B ⟶ MPlain F,
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 B) ≫ L =
        MPlain.ofTriple (F := F) (𝟙 B) F (fst B Δ[1] ≫ F) (by simp) (by simp) ∧
      lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 B) ≫ L = F ≫ s ∧
      L ≫ pPlain F = snd Δ[1] B ≫ F := by
  let sId : B ⟶ MPlain F :=
    MPlain.ofTriple (F := F) (𝟙 B) F (fst B Δ[1] ≫ F) (by simp) (by simp)
  let gL : (∂Δ[1] : SSet.{u}) ⊗ B ⟶ MPlain F := boundaryOneProdDesc sId (F ≫ s)
  have hgL_comm : gL ≫ pPlain F = (∂Δ[1].ι ▷ B) ≫ snd Δ[1] B ≫ F := by
    refine boundaryOne_prod_hom_ext ?_ ?_
    · rw [← Category.assoc, lift_const_boundaryOneProdDesc_zero, MPlain.ofTriple_comp_pPlain,
        ← Category.assoc, lift_const_boundary_vertex_zero_comp_ι, ← Category.assoc, lift_snd,
        Category.id_comp]
    · rw [← Category.assoc, lift_const_boundaryOneProdDesc_one, Category.assoc, hs_p,
        Category.comp_id, ← Category.assoc, lift_const_boundary_vertex_one_comp_ι,
        ← Category.assoc, lift_snd, Category.id_comp]
  have hgL_term : ∀ b : B _⦋0⦌,
      IsTerminalMPlainVertex F (gL.app (op ⦋0⦌) (boundary.vertex 0 (Fin.last 1), b)) := fun b ↦ by
    have h1 : Fin.last 1 = (1 : Fin 2) := rfl
    have hv : gL.app (op ⦋0⦌) (boundary.vertex 0 1, b) =
        s.app (op ⦋0⦌) (F.app (op ⦋0⦌) b) := by
      have h := ConcreteCategory.congr_hom
        (NatTrans.congr_app (lift_const_boundaryOneProdDesc_one sId (F ≫ s)) (op ⦋0⦌)) b
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply, lift_app_apply,
        const_app_zero_apply] at h
      exact h
    rw [h1, hv]; exact hs_term (F.app (op ⦋0⦌) b)
  obtain ⟨L, hL_bdry, hL_p⟩ := skeletal_terminal_lift_boundary_prod (pPlain F)
    (IsTerminalMPlainVertex F) (fun m σ₀ τ hp ht ↦ mPlain_terminal_fill F m σ₀ τ hp ht)
    0 (snd Δ[1] B ≫ F) gL hgL_comm hgL_term
  refine ⟨L, ?_, ?_, hL_p⟩
  · rw [← lift_const_boundary_vertex_zero_comp_ι, Category.assoc, hL_bdry,
      lift_const_boundaryOneProdDesc_zero]
  · rw [← lift_const_boundary_vertex_one_comp_ι, Category.assoc, hL_bdry,
      lift_const_boundaryOneProdDesc_one]

private noncomputable def leftTriSwap (B : SSet.{u}) :
    B ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ (Δ[1] ⊗ B) ⊗ Δ[1] :=
  lift (lift (snd B _ ≫ fst Δ[1] Δ[1]) (fst B _)) (snd B _ ≫ snd Δ[1] Δ[1])

private noncomputable def leftTriDiag {B C : SSet.{u}} {F : B ⟶ C}
    (L : (Δ[1] : SSet.{u}) ⊗ B ⟶ MPlain F) : B ⊗ Δ[1] ⟶ C :=
  lift (lift (snd B Δ[1]) (fst B Δ[1])) (snd B Δ[1]) ≫ MPlain.toHomotopy L

private lemma leftTriDiag_zero {B C : SSet.{u}} {F : B ⟶ C}
    (L : (Δ[1] : SSet.{u}) ⊗ B ⟶ MPlain F)
    (hL0 : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 B) ≫ L =
      MPlain.ofTriple (F := F) (𝟙 B) F (fst B Δ[1] ≫ F) (by simp) (by simp)) :
    lift (𝟙 B) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ leftTriDiag L = 𝟙 B ≫ F := by
  have h1 : lift (𝟙 B) (const (stdSimplex.obj₀Equiv.symm 0)) ≫
      lift (lift (snd B Δ[1]) (fst B Δ[1])) (snd B Δ[1]) =
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 B) ≫
        lift (𝟙 (Δ[1] ⊗ B)) (const (stdSimplex.obj₀Equiv.symm 0)) :=
    CartesianMonoidalCategory.hom_ext _ _
      (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
      (by simp)
  dsimp only [leftTriDiag]
  rw [← Category.assoc, h1, Category.assoc, MPlain.toHomotopy_comp_zero,
    ← Category.assoc, ← Category.assoc, hL0, MPlain.ofTriple_comp_bPlain]

private lemma leftTriDiag_one {B C : SSet.{u}} {F : B ⟶ C}
    (s : C ⟶ MPlain F) (hs_p : s ≫ pPlain F = 𝟙 C)
    (L : (Δ[1] : SSet.{u}) ⊗ B ⟶ MPlain F)
    (hL1 : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 B) ≫ L = F ≫ s) :
    lift (𝟙 B) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ leftTriDiag L = F ≫ 𝟙 C := by
  have h1 : lift (𝟙 B) (const (stdSimplex.obj₀Equiv.symm 1)) ≫
      lift (lift (snd B Δ[1]) (fst B Δ[1])) (snd B Δ[1]) =
      lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 B) ≫
        lift (𝟙 (Δ[1] ⊗ B)) (const (stdSimplex.obj₀Equiv.symm 1)) :=
    CartesianMonoidalCategory.hom_ext _ _
      (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
      (by simp)
  dsimp only [leftTriDiag]
  rw [← Category.assoc, h1, Category.assoc, MPlain.toHomotopy_comp_one,
    ← Category.assoc, hL1, Category.assoc, hs_p]

private lemma leftTri_triLo_face2 {B C : SSet.{u}} {F : B ⟶ C}
    (L : (Δ[1] : SSet.{u}) ⊗ B ⟶ MPlain F) :
    (B ◁ stdSimplex.δ (2 : Fin 3)) ≫ (B ◁ triLo ≫ leftTriSwap B ≫ MPlain.toHomotopy L) =
      ((β_ B Δ[1]).hom ≫ L ≫ bPlain F) ≫ F := by
  rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, delta2_comp_triLo, ← Category.assoc]
  have h1 : (B ◁ lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm 0))) ≫ leftTriSwap B =
      (β_ B Δ[1]).hom ≫ lift (𝟙 (Δ[1] ⊗ B)) (const (stdSimplex.obj₀Equiv.symm 0)) :=
    CartesianMonoidalCategory.hom_ext _ _
      (CartesianMonoidalCategory.hom_ext _ _ (by simp [leftTriSwap]) (by simp [leftTriSwap]))
      (by simp [leftTriSwap])
  rw [h1, Category.assoc, MPlain.toHomotopy_comp_zero]
  simp only [Category.assoc]

private lemma leftTri_triLo_face0 {B C : SSet.{u}} {F : B ⟶ C}
    (s : C ⟶ MPlain F) (L : (Δ[1] : SSet.{u}) ⊗ B ⟶ MPlain F)
    (hL1 : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 B) ≫ L = F ≫ s) :
    (B ◁ stdSimplex.δ (0 : Fin 3)) ≫ (B ◁ triLo ≫ leftTriSwap B ≫ MPlain.toHomotopy L) =
      (F ⊗ₘ 𝟙 Δ[1]) ≫ MPlain.toHomotopy s := by
  rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, delta0_comp_triLo, ← Category.assoc]
  have h1 : (B ◁ lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1])) ≫ leftTriSwap B =
      (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 B) ⊗ₘ 𝟙 Δ[1]) :=
    CartesianMonoidalCategory.hom_ext _ _
      (CartesianMonoidalCategory.hom_ext _ _ (by simp [leftTriSwap]) (by simp [leftTriSwap]))
      (by simp [leftTriSwap])
  rw [h1, MPlain.comp_toHomotopy, hL1, ← MPlain.comp_toHomotopy]

private lemma leftTri_triLo_face1 {B C : SSet.{u}} {F : B ⟶ C}
    (L : (Δ[1] : SSet.{u}) ⊗ B ⟶ MPlain F) :
    (B ◁ stdSimplex.δ (1 : Fin 3)) ≫ (B ◁ triLo ≫ leftTriSwap B ≫ MPlain.toHomotopy L) =
      leftTriDiag L := by
  dsimp only [leftTriDiag]
  rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, delta1_comp_triLo, ← Category.assoc]
  congr 1

private lemma leftTri_triHi_face2 {B C : SSet.{u}} {F : B ⟶ C}
    (L : (Δ[1] : SSet.{u}) ⊗ B ⟶ MPlain F)
    (hL0 : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 B) ≫ L =
      MPlain.ofTriple (F := F) (𝟙 B) F (fst B Δ[1] ≫ F) (by simp) (by simp)) :
    (B ◁ stdSimplex.δ (2 : Fin 3)) ≫ (B ◁ triHi ≫ leftTriSwap B ≫ MPlain.toHomotopy L) =
      fst B Δ[1] ≫ F := by
  rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, delta2_comp_triHi, ← Category.assoc]
  have h1 : (B ◁ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1])) ≫ leftTriSwap B =
      (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 B) ⊗ₘ 𝟙 Δ[1]) :=
    CartesianMonoidalCategory.hom_ext _ _
      (CartesianMonoidalCategory.hom_ext _ _ (by simp [leftTriSwap]) (by simp [leftTriSwap]))
      (by simp [leftTriSwap])
  rw [h1, MPlain.comp_toHomotopy, hL0, MPlain.toHomotopy_ofTriple]

private lemma leftTri_triHi_face0 {B C : SSet.{u}} {F : B ⟶ C}
    (L : (Δ[1] : SSet.{u}) ⊗ B ⟶ MPlain F) (hL_p : L ≫ pPlain F = snd Δ[1] B ≫ F) :
    (B ◁ stdSimplex.δ (0 : Fin 3)) ≫ (B ◁ triHi ≫ leftTriSwap B ≫ MPlain.toHomotopy L) =
      fst B Δ[1] ≫ F := by
  rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, delta0_comp_triHi, ← Category.assoc]
  have h1 : (B ◁ lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm 1))) ≫ leftTriSwap B =
      (β_ B Δ[1]).hom ≫ lift (𝟙 (Δ[1] ⊗ B)) (const (stdSimplex.obj₀Equiv.symm 1)) :=
    CartesianMonoidalCategory.hom_ext _ _
      (CartesianMonoidalCategory.hom_ext _ _ (by simp [leftTriSwap]) (by simp [leftTriSwap]))
      (by simp [leftTriSwap])
  rw [h1, Category.assoc, MPlain.toHomotopy_comp_one, hL_p, ← Category.assoc]
  have hsw : (β_ B Δ[1]).hom ≫ snd Δ[1] B = fst B Δ[1] := by simp
  rw [hsw]

private lemma leftTri_triHi_face1 {B C : SSet.{u}} {F : B ⟶ C}
    (L : (Δ[1] : SSet.{u}) ⊗ B ⟶ MPlain F) :
    (B ◁ stdSimplex.δ (1 : Fin 3)) ≫ (B ◁ triHi ≫ leftTriSwap B ≫ MPlain.toHomotopy L) =
      leftTriDiag L := by
  dsimp only [leftTriDiag]
  rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, delta1_comp_triHi, ← Category.assoc]
  congr 1

private lemma leftTri_qcat_comp {Bq Cq : QCat.{u}} (f : Bq ⟶ Cq) (g : Cq ⟶ Bq)
    (ηF Fε diag : Bq.obj ⊗ Δ[1] ⟶ Cq.obj) (Tlo Thi : Bq.obj ⊗ Δ[2] ⟶ Cq.obj)
    (hη0 : lift (𝟙 Bq.obj) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ ηF = (𝟙 Bq ≫ f).hom)
    (hη1 : lift (𝟙 Bq.obj) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ ηF = ((f ≫ g) ≫ f).hom)
    (hε0 : lift (𝟙 Bq.obj) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ Fε = (f ≫ (g ≫ f)).hom)
    (hε1 : lift (𝟙 Bq.obj) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ Fε = (f ≫ 𝟙 Cq).hom)
    (hd0 : lift (𝟙 Bq.obj) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ diag = (𝟙 Bq ≫ f).hom)
    (hd1 : lift (𝟙 Bq.obj) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ diag = (f ≫ 𝟙 Cq).hom)
    (hlo2 : (Bq.obj ◁ stdSimplex.δ (2 : Fin 3)) ≫ Tlo = ηF)
    (hlo0 : (Bq.obj ◁ stdSimplex.δ (0 : Fin 3)) ≫ Tlo = Fε)
    (hlo1 : (Bq.obj ◁ stdSimplex.δ (1 : Fin 3)) ≫ Tlo = diag)
    (hhi2 : (Bq.obj ◁ stdSimplex.δ (2 : Fin 3)) ≫ Thi = fst Bq.obj Δ[1] ≫ f.hom)
    (hhi0 : (Bq.obj ◁ stdSimplex.δ (0 : Fin 3)) ≫ Thi = fst Bq.obj Δ[1] ≫ f.hom)
    (hhi1 : (Bq.obj ◁ stdSimplex.δ (1 : Fin 3)) ≫ Thi = diag) :
    (qcatHom₂OfHomotopy (f := 𝟙 Bq ≫ f) (g := (f ≫ g) ≫ f) ηF hη0 hη1) ≫
      (Bicategory.associator f g f).hom ≫
        (qcatHom₂OfHomotopy (f := f ≫ (g ≫ f)) (g := f ≫ 𝟙 Cq) Fε hε0 hε1) =
      (Bicategory.leftUnitor f).hom ≫ (Bicategory.rightUnitor f).inv := by
  have hass : (Bicategory.associator f g f).hom = eqToHom (Bicategory.Strict.assoc f g f) :=
    congrArg Iso.hom (Bicategory.Strict.associator_eqToIso f g f)
  have hlu : (Bicategory.leftUnitor f).hom = eqToHom (Bicategory.Strict.id_comp f) :=
    congrArg Iso.hom (Bicategory.Strict.leftUnitor_eqToIso f)
  have hru : (Bicategory.rightUnitor f).inv = eqToHom (Bicategory.Strict.comp_id f).symm :=
    congrArg Iso.inv (Bicategory.Strict.rightUnitor_eqToIso f)
  let a1 : 𝟙 Bq ≫ f ⟶ (f ≫ g) ≫ f :=
    qcatHom₂OfHomotopy (f := 𝟙 Bq ≫ f) (g := (f ≫ g) ≫ f) ηF hη0 hη1
  let a2 : f ≫ (g ≫ f) ⟶ f ≫ 𝟙 Cq :=
    qcatHom₂OfHomotopy (f := f ≫ (g ≫ f)) (g := f ≫ 𝟙 Cq) Fε hε0 hε1
  have hL : a1 ≫ (Bicategory.associator f g f).hom ≫ a2 =
      (a1 ≫ eqToHom (Bicategory.Strict.assoc f g f)) ≫ a2 :=
    (congrArg (fun m ↦ a1 ≫ m ≫ a2) hass).trans (Category.assoc a1 _ a2).symm
  have heq : a1 ≫ eqToHom (Bicategory.Strict.assoc f g f) =
      qcatHom₂OfHomotopy (f := 𝟙 Bq ≫ f) (g := f ≫ (g ≫ f)) ηF hη0
        (hη1.trans (congrArg (·.hom) (Bicategory.Strict.assoc f g f))) :=
    qcatHom₂OfHomotopy_comp_eqToHom (Bicategory.Strict.assoc f g f) ηF hη0 hη1
  have hlo : qcatHom₂OfHomotopy (f := 𝟙 Bq ≫ f) (g := f ≫ (g ≫ f)) ηF hη0
        (hη1.trans (congrArg (·.hom) (Bicategory.Strict.assoc f g f))) ≫ a2 =
      qcatHom₂OfHomotopy (f := 𝟙 Bq ≫ f) (g := f ≫ 𝟙 Cq) diag hd0 hd1 :=
    qcatHom₂OfHomotopy_comp_of_twoSimplex Tlo hlo2 hlo0 hlo1 _ _ _ _ hd0 hd1
  have hcf0 : lift (𝟙 Bq.obj) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ fst Bq.obj Δ[1] ≫ f.hom =
      (𝟙 Bq ≫ f).hom := by
    simp only [← Category.assoc, lift_fst, Category.id_comp]; exact (Category.id_comp _).symm
  have hcf1 : lift (𝟙 Bq.obj) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ fst Bq.obj Δ[1] ≫ f.hom =
      f.hom := by simp only [← Category.assoc, lift_fst, Category.id_comp]
  have hcf0' : lift (𝟙 Bq.obj) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ fst Bq.obj Δ[1] ≫ f.hom =
      f.hom := by simp only [← Category.assoc, lift_fst, Category.id_comp]
  have hcf1' : lift (𝟙 Bq.obj) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ fst Bq.obj Δ[1] ≫ f.hom =
      (f ≫ 𝟙 Cq).hom := by
    simp only [← Category.assoc, lift_fst, Category.id_comp]; exact (Category.comp_id _).symm
  have hhi : qcatHom₂OfHomotopy (f := 𝟙 Bq ≫ f) (g := f) (fst Bq.obj Δ[1] ≫ f.hom) hcf0 hcf1 ≫
      qcatHom₂OfHomotopy (f := f) (g := f ≫ 𝟙 Cq) (fst Bq.obj Δ[1] ≫ f.hom) hcf0' hcf1' =
      qcatHom₂OfHomotopy (f := 𝟙 Bq ≫ f) (g := f ≫ 𝟙 Cq) diag hd0 hd1 :=
    qcatHom₂OfHomotopy_comp_of_twoSimplex Thi hhi2 hhi0 hhi1 hcf0 hcf1 hcf0' hcf1' hd0 hd1
  have hid1 : eqToHom (Bicategory.Strict.id_comp f) =
      qcatHom₂OfHomotopy (f := 𝟙 Bq ≫ f) (g := f) (fst Bq.obj Δ[1] ≫ f.hom) hcf0 hcf1 :=
    (Category.comp_id (eqToHom (Bicategory.Strict.id_comp f))).symm.trans
      ((congrArg (eqToHom (Bicategory.Strict.id_comp f) ≫ ·)
          (qcatHom₂OfHomotopy_const f).symm).trans
        (eqToHom_comp_qcatHom₂OfHomotopy (Bicategory.Strict.id_comp f)
          (fst Bq.obj Δ[1] ≫ f.hom) _ _))
  have hid2 : eqToHom (Bicategory.Strict.comp_id f).symm =
      qcatHom₂OfHomotopy (f := f) (g := f ≫ 𝟙 Cq) (fst Bq.obj Δ[1] ≫ f.hom) hcf0' hcf1' :=
    (Category.id_comp (eqToHom (Bicategory.Strict.comp_id f).symm)).symm.trans
      ((congrArg (· ≫ eqToHom (Bicategory.Strict.comp_id f).symm)
          (qcatHom₂OfHomotopy_const f).symm).trans
        (qcatHom₂OfHomotopy_comp_eqToHom (Bicategory.Strict.comp_id f).symm
          (fst Bq.obj Δ[1] ≫ f.hom) _ _))
  have hR : (Bicategory.leftUnitor f).hom ≫ (Bicategory.rightUnitor f).inv =
      qcatHom₂OfHomotopy (f := 𝟙 Bq ≫ f) (g := f) (fst Bq.obj Δ[1] ≫ f.hom) hcf0 hcf1 ≫
        qcatHom₂OfHomotopy (f := f) (g := f ≫ 𝟙 Cq) (fst Bq.obj Δ[1] ≫ f.hom) hcf0' hcf1' :=
    congrArg₂ (· ≫ ·) (hlu.trans hid1) (hru.trans hid2)
  exact hL.trans ((congrArg (· ≫ a2) heq).trans (hlo.trans (hhi.symm.trans hR.symm)))

private lemma plainAdj_left_triangle [Quasicategory B] [Quasicategory C]
    {F : B ⟶ C} (s : C ⟶ MPlain F) (hs_p : s ≫ pPlain F = 𝟙 C)
    (L : (Δ[1] : SSet.{u}) ⊗ B ⟶ MPlain F)
    (hL0 : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 B) ≫ L =
      MPlain.ofTriple (F := F) (𝟙 B) F (fst B Δ[1] ≫ F) (by simp) (by simp))
    (hL1 : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 B) ≫ L = F ≫ s)
    (hL_p : L ≫ pPlain F = snd Δ[1] B ≫ F)
    (hη0 : lift (𝟙 B) (const (stdSimplex.obj₀Equiv.symm 0)) ≫
      ((β_ B Δ[1]).hom ≫ L ≫ bPlain F) = 𝟙 B)
    (hη1 : lift (𝟙 B) (const (stdSimplex.obj₀Equiv.symm 1)) ≫
      ((β_ B Δ[1]).hom ≫ L ≫ bPlain F) = F ≫ s ≫ bPlain F) :
    let Bq : QCat.{u} := ⟨B, inferInstance⟩
    let Cq : QCat.{u} := ⟨C, inferInstance⟩
    let f : Bq ⟶ Cq := ObjectProperty.homMk F
    let g : Cq ⟶ Bq := ObjectProperty.homMk (s ≫ bPlain F)
    let η₂ : 𝟙 Bq ⟶ f ≫ g := qcatHom₂OfHomotopy (f := 𝟙 Bq) (g := f ≫ g)
      ((β_ B Δ[1]).hom ≫ L ≫ bPlain F) hη0 hη1
    let ε₂ : g ≫ f ⟶ 𝟙 Cq := qcatHom₂OfHomotopy (f := g ≫ f) (g := 𝟙 Cq)
      (MPlain.toHomotopy s) (MPlain.toHomotopy_comp_zero s)
      ((MPlain.toHomotopy_comp_one s).trans hs_p)
    (η₂ ▷ f) ≫ (Bicategory.associator f g f).hom ≫ (f ◁ ε₂) =
      (Bicategory.leftUnitor f).hom ≫ (Bicategory.rightUnitor f).inv := by
  intro Bq Cq f g η₂ ε₂
  let η : B ⊗ Δ[1] ⟶ B := (β_ B Δ[1]).hom ≫ L ≫ bPlain F
  let ε : C ⊗ Δ[1] ⟶ C := MPlain.toHomotopy s
  have hηF0 : lift (𝟙 B) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ (η ≫ F) = (𝟙 Bq ≫ f).hom := by
    rw [← Category.assoc, hη0]; rfl
  have hηF1 : lift (𝟙 B) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ (η ≫ F) =
      ((f ≫ g) ≫ f).hom := by
    rw [← Category.assoc, hη1]; rfl
  have hFε0 : lift (𝟙 B) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ ((F ⊗ₘ 𝟙 Δ[1]) ≫ ε) =
      (f ≫ (g ≫ f)).hom := by
    have h1 : lift (𝟙 B) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ (F ⊗ₘ 𝟙 Δ[1]) =
        F ≫ lift (𝟙 C) (const (stdSimplex.obj₀Equiv.symm 0)) :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    rw [← Category.assoc, h1, Category.assoc, MPlain.toHomotopy_comp_zero]; rfl
  have hFε1 : lift (𝟙 B) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ ((F ⊗ₘ 𝟙 Δ[1]) ≫ ε) =
      (f ≫ 𝟙 Cq).hom := by
    have h1 : lift (𝟙 B) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ (F ⊗ₘ 𝟙 Δ[1]) =
        F ≫ lift (𝟙 C) (const (stdSimplex.obj₀Equiv.symm 1)) :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    rw [← Category.assoc, h1, Category.assoc, (MPlain.toHomotopy_comp_one s).trans hs_p]; rfl
  have hw1 : η₂ ▷ f =
      qcatHom₂OfHomotopy (f := 𝟙 Bq ≫ f) (g := (f ≫ g) ≫ f) (η ≫ F) hηF0 hηF1 :=
    whiskerRight_qcatHom₂OfHomotopy (f := 𝟙 Bq) (g := f ≫ g) f η hη0 hη1
  have hw2 : f ◁ ε₂ =
      qcatHom₂OfHomotopy (f := f ≫ (g ≫ f)) (g := f ≫ 𝟙 Cq) ((F ⊗ₘ 𝟙 Δ[1]) ≫ ε) hFε0 hFε1 :=
    whiskerLeft_qcatHom₂OfHomotopy (f := g ≫ f) (g := 𝟙 Cq) f ε
      (MPlain.toHomotopy_comp_zero s) ((MPlain.toHomotopy_comp_one s).trans hs_p)
  exact (congrArg₂ (· ≫ ·) hw1 (congrArg ((Bicategory.associator f g f).hom ≫ ·) hw2)).trans
    (leftTri_qcat_comp f g (η ≫ F) ((F ⊗ₘ 𝟙 Δ[1]) ≫ ε) (leftTriDiag L)
      (B ◁ triLo ≫ leftTriSwap B ≫ MPlain.toHomotopy L)
      (B ◁ triHi ≫ leftTriSwap B ≫ MPlain.toHomotopy L)
      hηF0 hηF1 hFε0 hFε1 (leftTriDiag_zero L hL0) (leftTriDiag_one s hs_p L hL1)
      (leftTri_triLo_face2 L) (leftTri_triLo_face0 s L hL1) (leftTri_triLo_face1 L)
      (leftTri_triHi_face2 L hL0) (leftTri_triHi_face0 L hL_p) (leftTri_triHi_face1 L))

private noncomputable def rightTriH02 {B C : SSet.{u}} {F : B ⟶ C}
    (s : C ⟶ MPlain F) : ((Δ[1] : SSet.{u}) ⊗ C) ⊗ Δ[1] ⟶ C :=
  lift (fst _ _ ≫ snd Δ[1] C)
    (lift (fst _ _ ≫ fst Δ[1] C) (snd _ _) ≫ minStdSimplexOne) ≫ MPlain.toHomotopy s

private lemma rightTriH02_zero {B C : SSet.{u}} {F : B ⟶ C} (s : C ⟶ MPlain F) :
    lift (𝟙 ((Δ[1] : SSet.{u}) ⊗ C)) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ rightTriH02 s =
      (snd Δ[1] C ≫ (s ≫ bPlain F)) ≫ F := by
  dsimp only [rightTriH02]
  have hm : lift (𝟙 ((Δ[1] : SSet.{u}) ⊗ C)) (const (stdSimplex.obj₀Equiv.symm 0)) ≫
      lift (fst _ _ ≫ snd Δ[1] C)
        (lift (fst _ _ ≫ fst Δ[1] C) (snd _ _) ≫ minStdSimplexOne) =
      snd Δ[1] C ≫ lift (𝟙 C) (const (stdSimplex.obj₀Equiv.symm 0)) := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    refine NatTrans.ext (funext fun ⟨⟨_⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun ⟨a, _⟩ ↦
      stdSimplex.ext _ _ fun i ↦ ?_)
    change min (a i) (0 : Fin 2) = 0
    exact min_eq_right (Fin.zero_le _)
  rw [← Category.assoc, hm, Category.assoc, MPlain.toHomotopy_comp_zero]
  simp only [Category.assoc]

private lemma rightTriH02_one {B C : SSet.{u}} {F : B ⟶ C} (s : C ⟶ MPlain F) :
    lift (𝟙 ((Δ[1] : SSet.{u}) ⊗ C)) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ rightTriH02 s =
      (β_ Δ[1] C).hom ≫ MPlain.toHomotopy s := by
  dsimp only [rightTriH02]
  have hm : lift (𝟙 ((Δ[1] : SSet.{u}) ⊗ C)) (const (stdSimplex.obj₀Equiv.symm 1)) ≫
      lift (fst _ _ ≫ snd Δ[1] C)
        (lift (fst _ _ ≫ fst Δ[1] C) (snd _ _) ≫ minStdSimplexOne) =
      (β_ Δ[1] C).hom := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    refine NatTrans.ext (funext fun ⟨⟨_⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun ⟨a, _⟩ ↦
      stdSimplex.ext _ _ fun i ↦ ?_)
    change min (a i) (1 : Fin 2) = a i
    exact min_eq_left (Fin.le_last _)
  rw [← Category.assoc, hm]

private noncomputable def rightTriFace1 {B C : SSet.{u}} {F : B ⟶ C} (s : C ⟶ MPlain F) :
    (Δ[1] : SSet.{u}) ⊗ C ⟶ MPlain F :=
  MPlain.ofTriple (F := F) (snd Δ[1] C ≫ s ≫ bPlain F)
    ((β_ Δ[1] C).hom ≫ MPlain.toHomotopy s) (rightTriH02 s)
    (rightTriH02_zero s) (rightTriH02_one s)

private lemma rightTri_hfv0 {B C : SSet.{u}} {F : B ⟶ C}
    (s : C ⟶ MPlain F) (L : (Δ[1] : SSet.{u}) ⊗ B ⟶ MPlain F)
    (hL0 : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 B) ≫ L =
      MPlain.ofTriple (F := F) (𝟙 B) F (fst B Δ[1] ≫ F) (by simp) (by simp)) :
    lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 C) ≫ rightTriFace1 s =
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 C) ≫ (𝟙 Δ[1] ⊗ₘ (s ≫ bPlain F)) ≫ L := by
  dsimp only [rightTriFace1]
  rw [MPlain.comp_ofTriple]
  have hcomp2 : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 C) ≫
        (𝟙 Δ[1] ⊗ₘ (s ≫ bPlain F)) ≫ L =
      (s ≫ bPlain F) ≫
        MPlain.ofTriple (F := F) (𝟙 B) F (fst B Δ[1] ≫ F) (by simp) (by simp) := by
    have h1 : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 C) ≫ (𝟙 Δ[1] ⊗ₘ (s ≫ bPlain F)) =
        (s ≫ bPlain F) ≫ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 B) :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    rw [← Category.assoc, h1, Category.assoc, hL0]
  rw [hcomp2, MPlain.comp_ofTriple]
  refine MPlain.ofTriple_congr (by simp) ?_ ?_ _ _ _ _
  · have hb : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 C) ≫ (β_ Δ[1] C).hom =
        lift (𝟙 C) (const (stdSimplex.obj₀Equiv.symm 0)) :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    rw [← Category.assoc, hb, MPlain.toHomotopy_comp_zero]
  · have hm_inner : (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 C) ⊗ₘ 𝟙 Δ[1]) ≫
        lift (fst _ _ ≫ snd Δ[1] C)
          (lift (fst _ _ ≫ fst Δ[1] C) (snd _ _) ≫ minStdSimplexOne) =
        fst C Δ[1] ≫ lift (𝟙 C) (const (stdSimplex.obj₀Equiv.symm 0)) := by
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
      refine NatTrans.ext (funext fun ⟨⟨_⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun ⟨_, t⟩ ↦
        stdSimplex.ext _ _ fun i ↦ ?_)
      change min (0 : Fin 2) (t i) = 0
      exact min_eq_left (Fin.zero_le _)
    have hm : (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 C) ⊗ₘ 𝟙 Δ[1]) ≫ rightTriH02 s =
        fst C Δ[1] ≫ lift (𝟙 C) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ MPlain.toHomotopy s := by
      dsimp only [rightTriH02]
      rw [← Category.assoc, hm_inner, Category.assoc]
    rw [hm, MPlain.toHomotopy_comp_zero]
    simp

private lemma rightTri_hfv1 {B C : SSet.{u}} {F : B ⟶ C}
    (s : C ⟶ MPlain F) (L : (Δ[1] : SSet.{u}) ⊗ B ⟶ MPlain F)
    (hL1 : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 B) ≫ L = F ≫ s) :
    lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 C) ≫
        ((β_ Δ[1] C).hom ≫ MPlain.toHomotopy s ≫ s) =
      lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 C) ≫ (𝟙 Δ[1] ⊗ₘ (s ≫ bPlain F)) ≫ L := by
  have hb : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 C) ≫ (β_ Δ[1] C).hom =
      lift (𝟙 C) (const (stdSimplex.obj₀Equiv.symm 0)) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  have h1 : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 C) ≫ (𝟙 Δ[1] ⊗ₘ (s ≫ bPlain F)) =
      (s ≫ bPlain F) ≫ lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 B) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  conv_lhs => rw [← Category.assoc, ← Category.assoc, hb, MPlain.toHomotopy_comp_zero]
  conv_rhs => rw [← Category.assoc, h1, Category.assoc, hL1]
  rw [Category.assoc]

private lemma rightTri_hfv2 {B C : SSet.{u}} {F : B ⟶ C}
    (s : C ⟶ MPlain F) (hs_p : s ≫ pPlain F = 𝟙 C) :
    lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 C) ≫
        ((β_ Δ[1] C).hom ≫ MPlain.toHomotopy s ≫ s) =
      lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 C) ≫ rightTriFace1 s := by
  dsimp only [rightTriFace1]
  have hb : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 C) ≫ (β_ Δ[1] C).hom =
      lift (𝟙 C) (const (stdSimplex.obj₀Equiv.symm 1)) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  have hε1 : lift (𝟙 C) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ MPlain.toHomotopy s = 𝟙 C :=
    (MPlain.toHomotopy_comp_one s).trans hs_p
  rw [← Category.assoc, ← Category.assoc, hb, hε1, Category.id_comp, MPlain.comp_ofTriple]
  conv_lhs => rw [← MPlain.ofTriple_toHomotopy s]
  refine MPlain.ofTriple_congr (by simp) ?_ ?_ _ _ _ _
  · rw [← Category.assoc, hb, hε1, hs_p]
  · dsimp only [rightTriH02]
    rw [← Category.assoc]
    have hid : (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 C) ⊗ₘ 𝟙 Δ[1]) ≫
        lift (fst _ _ ≫ snd Δ[1] C)
          (lift (fst _ _ ≫ fst Δ[1] C) (snd _ _) ≫ minStdSimplexOne) = 𝟙 (C ⊗ Δ[1]) := by
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
      refine NatTrans.ext (funext fun ⟨⟨_⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun ⟨_, t⟩ ↦
        stdSimplex.ext _ _ fun i ↦ ?_)
      change min (1 : Fin 2) (t i) = t i
      exact min_eq_right (Fin.le_last _)
    rw [hid, Category.id_comp]

private lemma rightTri_delta_sigma_zero {C : SSet.{u}} :
    (stdSimplex.δ (0 : Fin 3) ▷ C) ≫ (stdSimplex.σ (0 : Fin 2) ⊗ₘ 𝟙 C) = 𝟙 (Δ[1] ⊗ C) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp)
  refine NatTrans.ext (funext fun ⟨⟨_⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun ⟨a, _⟩ ↦
    stdSimplex.ext _ _ fun i ↦ ?_)
  change (SimplexCategory.σ (0 : Fin 2)).toOrderHom ((0 : Fin 3).succAbove (a i)) = a i
  generalize a i = x; fin_cases x <;> decide

private lemma rightTri_delta_sigma_one {C : SSet.{u}} :
    (stdSimplex.δ (1 : Fin 3) ▷ C) ≫ (stdSimplex.σ (0 : Fin 2) ⊗ₘ 𝟙 C) = 𝟙 (Δ[1] ⊗ C) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp)
  refine NatTrans.ext (funext fun ⟨⟨_⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun ⟨a, _⟩ ↦
    stdSimplex.ext _ _ fun i ↦ ?_)
  change (SimplexCategory.σ (0 : Fin 2)).toOrderHom ((1 : Fin 3).succAbove (a i)) = a i
  generalize a i = x; fin_cases x <;> decide

private lemma rightTri_delta_sigma_two {C : SSet.{u}} :
    (stdSimplex.δ (2 : Fin 3) ▷ C) ≫ (stdSimplex.σ (0 : Fin 2) ⊗ₘ 𝟙 C) ≫
      (β_ Δ[1] C).hom = snd Δ[1] C ≫ lift (𝟙 C) (const (stdSimplex.obj₀Equiv.symm 0)) := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  refine NatTrans.ext (funext fun ⟨⟨_⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun ⟨a, _⟩ ↦
    stdSimplex.ext _ _ fun i ↦ ?_)
  change (SimplexCategory.σ (0 : Fin 2)).toOrderHom ((2 : Fin 3).succAbove (a i)) = 0
  generalize a i = x; fin_cases x <;> decide

private lemma rightTri_exists_R [Quasicategory C] {F : B ⟶ C}
    (s : C ⟶ MPlain F) (hs_p : s ≫ pPlain F = 𝟙 C)
    (hs_term : ∀ c : C _⦋0⦌, IsTerminalMPlainVertex F (s.app (op ⦋0⦌) c))
    (L : (Δ[1] : SSet.{u}) ⊗ B ⟶ MPlain F)
    (hL0 : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 B) ≫ L =
      MPlain.ofTriple (F := F) (𝟙 B) F (fst B Δ[1] ≫ F) (by simp) (by simp))
    (hL1 : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 B) ≫ L = F ≫ s)
    (hL_p : L ≫ pPlain F = snd Δ[1] B ≫ F) :
    ∃ R : (Δ[2] : SSet.{u}) ⊗ C ⟶ MPlain F,
      (stdSimplex.δ (2 : Fin 3) ▷ C) ≫ R = (𝟙 Δ[1] ⊗ₘ (s ≫ bPlain F)) ≫ L ∧
      (stdSimplex.δ (0 : Fin 3) ▷ C) ≫ R = (β_ Δ[1] C).hom ≫ MPlain.toHomotopy s ≫ s ∧
      (stdSimplex.δ (1 : Fin 3) ▷ C) ≫ R = rightTriFace1 s := by
  let face2 : (Δ[1] : SSet.{u}) ⊗ C ⟶ MPlain F := (𝟙 Δ[1] ⊗ₘ (s ≫ bPlain F)) ≫ L
  let face0 : (Δ[1] : SSet.{u}) ⊗ C ⟶ MPlain F := (β_ Δ[1] C).hom ≫ MPlain.toHomotopy s ≫ s
  let gR : (∂Δ[2] : SSet.{u}) ⊗ C ⟶ MPlain F :=
    boundaryTwoProdDesc face0 (rightTriFace1 s) face2
      (rightTri_hfv0 s L hL0) (rightTri_hfv1 s L hL1) (rightTri_hfv2 s hs_p)
  let fR : (Δ[2] : SSet.{u}) ⊗ C ⟶ C :=
    (stdSimplex.σ (0 : Fin 2) ⊗ₘ 𝟙 C) ≫ (β_ Δ[1] C).hom ≫ MPlain.toHomotopy s
  have hgR_comm : gR ≫ pPlain F = (∂Δ[2].ι ▷ C) ≫ fR := by
    refine boundaryTwo_prod_hom_ext fun k ↦ ?_
    rw [← Category.assoc, boundary_ι_whiskerRight_boundaryTwoProdDesc]
    have hbi : (boundary.ι k ▷ C) ≫ (∂Δ[2].ι ▷ C) = (stdSimplex.δ k ▷ C) := by
      rw [← MonoidalCategory.comp_whiskerRight, boundary.ι_ι]
    rw [← Category.assoc, hbi]
    fin_cases k
    · change (β_ Δ[1] C).hom ≫ MPlain.toHomotopy s ≫ s ≫ pPlain F =
        (stdSimplex.δ (0 : Fin 3) ▷ C) ≫ (stdSimplex.σ (0 : Fin 2) ⊗ₘ 𝟙 C) ≫
          (β_ Δ[1] C).hom ≫ MPlain.toHomotopy s
      rw [hs_p, Category.comp_id, ← Category.assoc, ← Category.assoc, rightTri_delta_sigma_zero,
        Category.id_comp]
    · change (rightTriFace1 s) ≫ pPlain F =
        (stdSimplex.δ (1 : Fin 3) ▷ C) ≫ (stdSimplex.σ (0 : Fin 2) ⊗ₘ 𝟙 C) ≫
          (β_ Δ[1] C).hom ≫ MPlain.toHomotopy s
      dsimp only [rightTriFace1]
      rw [MPlain.ofTriple_comp_pPlain, ← Category.assoc, ← Category.assoc, rightTri_delta_sigma_one,
        Category.id_comp]
    · change ((𝟙 Δ[1] ⊗ₘ (s ≫ bPlain F)) ≫ L) ≫ pPlain F =
        (stdSimplex.δ (2 : Fin 3) ▷ C) ≫ (stdSimplex.σ (0 : Fin 2) ⊗ₘ 𝟙 C) ≫
          (β_ Δ[1] C).hom ≫ MPlain.toHomotopy s
      rw [Category.assoc, hL_p]
      have hstep : (stdSimplex.δ (2 : Fin 3) ▷ C) ≫ (stdSimplex.σ (0 : Fin 2) ⊗ₘ 𝟙 C) ≫
          (β_ Δ[1] C).hom ≫ MPlain.toHomotopy s =
          (snd Δ[1] C ≫ lift (𝟙 C) (const (stdSimplex.obj₀Equiv.symm 0))) ≫
            MPlain.toHomotopy s := by
        rw [← Category.assoc (stdSimplex.σ (0 : Fin 2) ⊗ₘ 𝟙 C) (β_ Δ[1] C).hom _,
          ← Category.assoc (stdSimplex.δ (2 : Fin 3) ▷ C) _ _, rightTri_delta_sigma_two]
      rw [hstep, Category.assoc, MPlain.toHomotopy_comp_zero]
      simp
  have hgR_term : ∀ c : C _⦋0⦌,
      IsTerminalMPlainVertex F (gR.app (op ⦋0⦌) (boundary.vertex 1 (Fin.last 2), c)) := fun c ↦ by
    have h0 : ((boundary.ι (0 : Fin 3)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) =
        boundary.vertex 1 (Fin.last 2) := by
      apply Subtype.ext
      rw [boundary.vertex_val]
      have hι : (((boundary.ι (0 : Fin 3)).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 1)).val : (Δ[2] : SSet.{u}) _⦋0⦌) =
          (stdSimplex.δ (0 : Fin 3)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
        have hι_raw := ConcreteCategory.congr_hom
          (NatTrans.congr_app (boundary.ι_ι (0 : Fin 3)) (op ⦋0⦌))
          (stdSimplex.obj₀Equiv.symm 1)
        rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at hι_raw
        exact hι_raw
      rw [hι]
      refine stdSimplex.ext _ _ fun i ↦ ?_
      fin_cases i
      change (0 : Fin 3).succAbove (1 : Fin 2) = Fin.last 2
      decide
    have hface0 : (boundary.ι (0 : Fin 3) ▷ C) ≫ gR = face0 :=
      boundary_ι_whiskerRight_boundaryTwoProdDesc face0 (rightTriFace1 s) face2
        (rightTri_hfv0 s L hL0) (rightTri_hfv1 s L hL1) (rightTri_hfv2 s hs_p) 0
    have h2 : gR.app (op ⦋0⦌) (boundary.vertex 1 (Fin.last 2), c) =
        face0.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, c) := by
      rw [← h0]
      change (((boundary.ι (0 : Fin 3) ▷ C) ≫ gR).app (op ⦋0⦌))
        (stdSimplex.obj₀Equiv.symm (1 : Fin 2), c) = _
      rw [hface0]
    rw [h2]
    have h3 : face0.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, c) = s.app (op ⦋0⦌) c := by
      have hf0 : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 C) ≫ face0 = s := by
        dsimp only [face0]
        have hb : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 C) ≫ (β_ Δ[1] C).hom =
            lift (𝟙 C) (const (stdSimplex.obj₀Equiv.symm 1)) :=
          CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
        rw [← Category.assoc, ← Category.assoc, hb, (MPlain.toHomotopy_comp_one s).trans hs_p,
          Category.id_comp]
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app hf0 (op ⦋0⦌)) c
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply, lift_app_apply,
        const_app_zero_apply] at h
      exact h
    rw [h3]; exact hs_term c
  obtain ⟨R, hR_bdry, _⟩ := skeletal_terminal_lift_boundary_prod (pPlain F)
    (IsTerminalMPlainVertex F) (fun m σ₀ τ hp ht ↦ mPlain_terminal_fill F m σ₀ τ hp ht)
    1 fR gR hgR_comm hgR_term
  refine ⟨R, ?_, ?_, ?_⟩
  · have hb : (stdSimplex.δ (2 : Fin 3) ▷ C) = (boundary.ι (2 : Fin 3) ▷ C) ≫ (∂Δ[2].ι ▷ C) := by
      rw [← MonoidalCategory.comp_whiskerRight, boundary.ι_ι]
    rw [hb, Category.assoc, hR_bdry, boundary_ι_whiskerRight_boundaryTwoProdDesc]; rfl
  · have hb : (stdSimplex.δ (0 : Fin 3) ▷ C) = (boundary.ι (0 : Fin 3) ▷ C) ≫ (∂Δ[2].ι ▷ C) := by
      rw [← MonoidalCategory.comp_whiskerRight, boundary.ι_ι]
    rw [hb, Category.assoc, hR_bdry, boundary_ι_whiskerRight_boundaryTwoProdDesc]; rfl
  · have hb : (stdSimplex.δ (1 : Fin 3) ▷ C) = (boundary.ι (1 : Fin 3) ▷ C) ≫ (∂Δ[2].ι ▷ C) := by
      rw [← MonoidalCategory.comp_whiskerRight, boundary.ι_ι]
    rw [hb, Category.assoc, hR_bdry, boundary_ι_whiskerRight_boundaryTwoProdDesc]; rfl

private lemma rightTri_qcat_comp {Bq Cq : QCat.{u}} (f : Bq ⟶ Cq) (g : Cq ⟶ Bq)
    (Gη εG : Cq.obj ⊗ Δ[1] ⟶ Bq.obj) (T : Cq.obj ⊗ Δ[2] ⟶ Bq.obj)
    (hη0 : lift (𝟙 Cq.obj) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ Gη = (g ≫ 𝟙 Bq).hom)
    (hη1 : lift (𝟙 Cq.obj) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ Gη = (g ≫ (f ≫ g)).hom)
    (hε0 : lift (𝟙 Cq.obj) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ εG = ((g ≫ f) ≫ g).hom)
    (hε1 : lift (𝟙 Cq.obj) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ εG = (𝟙 Cq ≫ g).hom)
    (h2 : (Cq.obj ◁ stdSimplex.δ (2 : Fin 3)) ≫ T = Gη)
    (h0 : (Cq.obj ◁ stdSimplex.δ (0 : Fin 3)) ≫ T = εG)
    (h1 : (Cq.obj ◁ stdSimplex.δ (1 : Fin 3)) ≫ T = fst Cq.obj Δ[1] ≫ g.hom) :
    (qcatHom₂OfHomotopy (f := g ≫ 𝟙 Bq) (g := g ≫ (f ≫ g)) Gη hη0 hη1) ≫
      (Bicategory.associator g f g).inv ≫
        (qcatHom₂OfHomotopy (f := (g ≫ f) ≫ g) (g := 𝟙 Cq ≫ g) εG hε0 hε1) =
      (Bicategory.rightUnitor g).hom ≫ (Bicategory.leftUnitor g).inv := by
  have hass : (Bicategory.associator g f g).inv = eqToHom (Bicategory.Strict.assoc g f g).symm :=
    congrArg Iso.inv (Bicategory.Strict.associator_eqToIso g f g)
  have hru : (Bicategory.rightUnitor g).hom = eqToHom (Bicategory.Strict.comp_id g) :=
    congrArg Iso.hom (Bicategory.Strict.rightUnitor_eqToIso g)
  have hlu : (Bicategory.leftUnitor g).inv = eqToHom (Bicategory.Strict.id_comp g).symm :=
    congrArg Iso.inv (Bicategory.Strict.leftUnitor_eqToIso g)
  let a1 : g ≫ 𝟙 Bq ⟶ g ≫ (f ≫ g) :=
    qcatHom₂OfHomotopy (f := g ≫ 𝟙 Bq) (g := g ≫ (f ≫ g)) Gη hη0 hη1
  let a2 : (g ≫ f) ≫ g ⟶ 𝟙 Cq ≫ g :=
    qcatHom₂OfHomotopy (f := (g ≫ f) ≫ g) (g := 𝟙 Cq ≫ g) εG hε0 hε1
  have hL : a1 ≫ (Bicategory.associator g f g).inv ≫ a2 =
      (a1 ≫ eqToHom (Bicategory.Strict.assoc g f g).symm) ≫ a2 :=
    (congrArg (fun m ↦ a1 ≫ m ≫ a2) hass).trans (Category.assoc a1 _ a2).symm
  have heq : a1 ≫ eqToHom (Bicategory.Strict.assoc g f g).symm =
      qcatHom₂OfHomotopy (f := g ≫ 𝟙 Bq) (g := (g ≫ f) ≫ g) Gη hη0
        (hη1.trans (congrArg (·.hom) (Bicategory.Strict.assoc g f g).symm)) :=
    qcatHom₂OfHomotopy_comp_eqToHom (Bicategory.Strict.assoc g f g).symm Gη hη0 hη1
  have hcg0 : lift (𝟙 Cq.obj) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ fst Cq.obj Δ[1] ≫ g.hom =
      (g ≫ 𝟙 Bq).hom := by
    simp only [← Category.assoc, lift_fst, Category.id_comp]; exact (Category.comp_id _).symm
  have hcg1 : lift (𝟙 Cq.obj) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ fst Cq.obj Δ[1] ≫ g.hom =
      (𝟙 Cq ≫ g).hom := by
    simp only [← Category.assoc, lift_fst, Category.id_comp]; exact (Category.id_comp _).symm
  have hcgm : lift (𝟙 Cq.obj) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ fst Cq.obj Δ[1] ≫ g.hom =
      g.hom := by simp only [← Category.assoc, lift_fst, Category.id_comp]
  have hTR : qcatHom₂OfHomotopy (f := g ≫ 𝟙 Bq) (g := (g ≫ f) ≫ g) Gη hη0
        (hη1.trans (congrArg (·.hom) (Bicategory.Strict.assoc g f g).symm)) ≫ a2 =
      qcatHom₂OfHomotopy (f := g ≫ 𝟙 Bq) (g := 𝟙 Cq ≫ g) (fst Cq.obj Δ[1] ≫ g.hom) hcg0 hcg1 :=
    qcatHom₂OfHomotopy_comp_of_twoSimplex T h2 h0 h1 _ _ hε0 hε1 hcg0 hcg1
  have hR1 : eqToHom (Bicategory.Strict.comp_id g) ≫ eqToHom (Bicategory.Strict.id_comp g).symm =
      eqToHom (Bicategory.Strict.comp_id g) ≫
        (𝟙 g ≫ eqToHom (Bicategory.Strict.id_comp g).symm) :=
    congrArg (eqToHom (Bicategory.Strict.comp_id g) ≫ ·) (Category.id_comp _).symm
  have hR2 : 𝟙 g ≫ eqToHom (Bicategory.Strict.id_comp g).symm =
      qcatHom₂OfHomotopy (f := g) (g := 𝟙 Cq ≫ g) (fst Cq.obj Δ[1] ≫ g.hom) hcgm hcg1 :=
    (congrArg (· ≫ eqToHom (Bicategory.Strict.id_comp g).symm)
        (qcatHom₂OfHomotopy_const g).symm).trans
      (qcatHom₂OfHomotopy_comp_eqToHom (Bicategory.Strict.id_comp g).symm
        (fst Cq.obj Δ[1] ≫ g.hom) _ _)
  have hR3 : eqToHom (Bicategory.Strict.comp_id g) ≫
        qcatHom₂OfHomotopy (f := g) (g := 𝟙 Cq ≫ g) (fst Cq.obj Δ[1] ≫ g.hom) hcgm hcg1 =
      qcatHom₂OfHomotopy (f := g ≫ 𝟙 Bq) (g := 𝟙 Cq ≫ g) (fst Cq.obj Δ[1] ≫ g.hom) hcg0 hcg1 :=
    eqToHom_comp_qcatHom₂OfHomotopy (Bicategory.Strict.comp_id g)
      (fst Cq.obj Δ[1] ≫ g.hom) hcgm hcg1
  have hR : (Bicategory.rightUnitor g).hom ≫ (Bicategory.leftUnitor g).inv =
      qcatHom₂OfHomotopy (f := g ≫ 𝟙 Bq) (g := 𝟙 Cq ≫ g) (fst Cq.obj Δ[1] ≫ g.hom) hcg0 hcg1 :=
    (congrArg₂ (· ≫ ·) hru hlu).trans
      (hR1.trans ((congrArg (eqToHom (Bicategory.Strict.comp_id g) ≫ ·) hR2).trans hR3))
  exact hL.trans ((congrArg (· ≫ a2) heq).trans (hTR.trans hR.symm))

private lemma plainAdj_right_triangle [Quasicategory B] [Quasicategory C]
    {F : B ⟶ C} (s : C ⟶ MPlain F) (hs_p : s ≫ pPlain F = 𝟙 C)
    (hs_term : ∀ c : C _⦋0⦌, IsTerminalMPlainVertex F (s.app (op ⦋0⦌) c))
    (L : (Δ[1] : SSet.{u}) ⊗ B ⟶ MPlain F)
    (hL0 : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 B) ≫ L =
      MPlain.ofTriple (F := F) (𝟙 B) F (fst B Δ[1] ≫ F) (by simp) (by simp))
    (hL1 : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 B) ≫ L = F ≫ s)
    (hL_p : L ≫ pPlain F = snd Δ[1] B ≫ F)
    (hη0 : lift (𝟙 B) (const (stdSimplex.obj₀Equiv.symm 0)) ≫
      ((β_ B Δ[1]).hom ≫ L ≫ bPlain F) = 𝟙 B)
    (hη1 : lift (𝟙 B) (const (stdSimplex.obj₀Equiv.symm 1)) ≫
      ((β_ B Δ[1]).hom ≫ L ≫ bPlain F) = F ≫ s ≫ bPlain F) :
    let Bq : QCat.{u} := ⟨B, inferInstance⟩
    let Cq : QCat.{u} := ⟨C, inferInstance⟩
    let f : Bq ⟶ Cq := ObjectProperty.homMk F
    let g : Cq ⟶ Bq := ObjectProperty.homMk (s ≫ bPlain F)
    let η₂ : 𝟙 Bq ⟶ f ≫ g := qcatHom₂OfHomotopy (f := 𝟙 Bq) (g := f ≫ g)
      ((β_ B Δ[1]).hom ≫ L ≫ bPlain F) hη0 hη1
    let ε₂ : g ≫ f ⟶ 𝟙 Cq := qcatHom₂OfHomotopy (f := g ≫ f) (g := 𝟙 Cq)
      (MPlain.toHomotopy s) (MPlain.toHomotopy_comp_zero s)
      ((MPlain.toHomotopy_comp_one s).trans hs_p)
    (g ◁ η₂) ≫ (Bicategory.associator g f g).inv ≫ (ε₂ ▷ g) =
      (Bicategory.rightUnitor g).hom ≫ (Bicategory.leftUnitor g).inv := by
  intro Bq Cq f g η₂ ε₂
  let G : C ⟶ B := s ≫ bPlain F
  let ε : C ⊗ Δ[1] ⟶ C := MPlain.toHomotopy s
  let η : B ⊗ Δ[1] ⟶ B := (β_ B Δ[1]).hom ≫ L ≫ bPlain F
  have hε0 : lift (𝟙 C) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ ε = G ≫ F :=
    MPlain.toHomotopy_comp_zero s
  have hε1 : lift (𝟙 C) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ ε = 𝟙 C :=
    (MPlain.toHomotopy_comp_one s).trans hs_p
  obtain ⟨R, hR2, hR0, hR1⟩ := rightTri_exists_R s hs_p hs_term L hL0 hL1 hL_p
  have hGη0 : lift (𝟙 C) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ ((G ⊗ₘ 𝟙 Δ[1]) ≫ η) =
      (g ≫ 𝟙 Bq).hom := by
    have h1 : lift (𝟙 C) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ (G ⊗ₘ 𝟙 Δ[1]) =
        G ≫ lift (𝟙 B) (const (stdSimplex.obj₀Equiv.symm 0)) :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    rw [← Category.assoc, h1, Category.assoc, hη0]; rfl
  have hGη1 : lift (𝟙 C) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ ((G ⊗ₘ 𝟙 Δ[1]) ≫ η) =
      (g ≫ (f ≫ g)).hom := by
    have h1 : lift (𝟙 C) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ (G ⊗ₘ 𝟙 Δ[1]) =
        G ≫ lift (𝟙 B) (const (stdSimplex.obj₀Equiv.symm 1)) :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    rw [← Category.assoc, h1, Category.assoc, hη1]; rfl
  have hεG0 : lift (𝟙 C) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ (ε ≫ G) = ((g ≫ f) ≫ g).hom := by
    rw [← Category.assoc, hε0]; rfl
  have hεG1 : lift (𝟙 C) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ (ε ≫ G) = (𝟙 Cq ≫ g).hom := by
    rw [← Category.assoc, hε1]; rfl
  have hw1 : g ◁ η₂ =
      qcatHom₂OfHomotopy (f := g ≫ 𝟙 Bq) (g := g ≫ (f ≫ g)) ((G ⊗ₘ 𝟙 Δ[1]) ≫ η) hGη0 hGη1 :=
    whiskerLeft_qcatHom₂OfHomotopy (f := 𝟙 Bq) (g := f ≫ g) g η hη0 hη1
  have hw2 : ε₂ ▷ g =
      qcatHom₂OfHomotopy (f := (g ≫ f) ≫ g) (g := 𝟙 Cq ≫ g) (ε ≫ G) hεG0 hεG1 :=
    whiskerRight_qcatHom₂OfHomotopy (f := g ≫ f) (g := 𝟙 Cq) g ε hε0 hε1
  refine (congrArg₂ (· ≫ ·) hw1
    (congrArg ((Bicategory.associator g f g).inv ≫ ·) hw2)).trans ?_
  refine rightTri_qcat_comp f g ((G ⊗ₘ 𝟙 Δ[1]) ≫ η) (ε ≫ G)
    ((β_ C Δ[2]).hom ≫ R ≫ bPlain F) hGη0 hGη1 hεG0 hεG1 ?_ ?_ ?_
  · have hb : (C ◁ stdSimplex.δ (2 : Fin 3)) ≫ (β_ C Δ[2]).hom =
        (β_ C Δ[1]).hom ≫ (stdSimplex.δ (2 : Fin 3) ▷ C) :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    rw [← Category.assoc, hb, Category.assoc, ← Category.assoc (stdSimplex.δ _ ▷ C), hR2]
    dsimp only [η]
    have hsw : (β_ C Δ[1]).hom ≫ (𝟙 Δ[1] ⊗ₘ G) = (G ⊗ₘ 𝟙 Δ[1]) ≫ (β_ B Δ[1]).hom :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    rw [Category.assoc (𝟙 Δ[1] ⊗ₘ G), ← Category.assoc (β_ C Δ[1]).hom, hsw, Category.assoc]
  · have hb : (C ◁ stdSimplex.δ (0 : Fin 3)) ≫ (β_ C Δ[2]).hom =
        (β_ C Δ[1]).hom ≫ (stdSimplex.δ (0 : Fin 3) ▷ C) :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    rw [← Category.assoc, hb, Category.assoc, ← Category.assoc (stdSimplex.δ _ ▷ C), hR0]
    have hbb : (β_ C Δ[1]).hom ≫ (β_ Δ[1] C).hom = 𝟙 (C ⊗ Δ[1]) :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    rw [Category.assoc (β_ Δ[1] C).hom, ← Category.assoc (β_ C Δ[1]).hom, hbb, Category.id_comp,
      Category.assoc]
  · have hb : (C ◁ stdSimplex.δ (1 : Fin 3)) ≫ (β_ C Δ[2]).hom =
        (β_ C Δ[1]).hom ≫ (stdSimplex.δ (1 : Fin 3) ▷ C) :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    rw [← Category.assoc, hb, Category.assoc, ← Category.assoc (stdSimplex.δ _ ▷ C), hR1]
    dsimp only [rightTriFace1]
    rw [MPlain.ofTriple_comp_bPlain, ← Category.assoc]
    have hsw : (β_ C Δ[1]).hom ≫ snd Δ[1] C = fst C Δ[1] := by simp
    rw [hsw]; rfl

/-- From a terminal section `s : C ⟶ MPlain F`, construct an explicit bicategorical adjunction
`F ⊣ (s ≫ bPlain F)` in `SSet.QCat` whose counit is represented by `MPlain.toHomotopy s`. -/
noncomputable def adjunctionOfTerminalSection [Quasicategory B] [Quasicategory C]
    {F : B ⟶ C} (s : C ⟶ MPlain F) (hs_p : s ≫ pPlain F = 𝟙 C)
    (hs_term : ∀ c : C _⦋0⦌, IsTerminalMPlainVertex F (s.app (op ⦋0⦌) c)) :
    (ObjectProperty.homMk F : (⟨B, inferInstance⟩ : QCat.{u}) ⟶ ⟨C, inferInstance⟩) ⊣
      ObjectProperty.homMk (s ≫ bPlain F) :=
  let Bq : QCat.{u} := ⟨B, inferInstance⟩
  let Cq : QCat.{u} := ⟨C, inferInstance⟩
  let f : Bq ⟶ Cq := ObjectProperty.homMk F
  let g : Cq ⟶ Bq := ObjectProperty.homMk (s ≫ bPlain F)
  let hexL := exists_unitLift_of_terminalSection s hs_p hs_term
  let L := hexL.choose
  let hL0 := hexL.choose_spec.1
  let hL1 := hexL.choose_spec.2.1
  let hL_p := hexL.choose_spec.2.2
  have hη0 : lift (𝟙 B) (const (stdSimplex.obj₀Equiv.symm 0)) ≫
      ((β_ B Δ[1]).hom ≫ L ≫ bPlain F) = 𝟙 B := by
    have hb : lift (𝟙 B) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ (β_ B Δ[1]).hom =
        lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 B) :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    rw [← Category.assoc, hb, ← Category.assoc, hL0, MPlain.ofTriple_comp_bPlain]
  have hη1 : lift (𝟙 B) (const (stdSimplex.obj₀Equiv.symm 1)) ≫
      ((β_ B Δ[1]).hom ≫ L ≫ bPlain F) = F ≫ s ≫ bPlain F := by
    have hb : lift (𝟙 B) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ (β_ B Δ[1]).hom =
        lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 B) :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    rw [← Category.assoc, hb, ← Category.assoc, hL1, Category.assoc]
  { unit := qcatHom₂OfHomotopy (f := 𝟙 Bq) (g := f ≫ g)
      ((β_ B Δ[1]).hom ≫ L ≫ bPlain F) hη0 hη1
    counit := qcatHom₂OfHomotopy (f := g ≫ f) (g := 𝟙 Cq)
      (MPlain.toHomotopy s)
      (MPlain.toHomotopy_comp_zero s)
      ((MPlain.toHomotopy_comp_one s).trans hs_p)
    left_triangle := plainAdj_left_triangle s hs_p L hL0 hL1 hL_p hη0 hη1
    right_triangle := plainAdj_right_triangle s hs_p hs_term L hL0 hL1 hL_p hη0 hη1 }

lemma adjunctionOfTerminalSection_counit [Quasicategory B] [Quasicategory C]
    {F : B ⟶ C} (s : C ⟶ MPlain F) (hs_p : s ≫ pPlain F = 𝟙 C)
    (hs_term : ∀ c : C _⦋0⦌, IsTerminalMPlainVertex F (s.app (op ⦋0⦌) c)) :
    let Bq : QCat.{u} := ⟨B, inferInstance⟩
    let Cq : QCat.{u} := ⟨C, inferInstance⟩
    let f : Bq ⟶ Cq := ObjectProperty.homMk F
    let g : Cq ⟶ Bq := ObjectProperty.homMk (s ≫ bPlain F)
    (adjunctionOfTerminalSection s hs_p hs_term).counit =
      qcatHom₂OfHomotopy (f := g ≫ f) (g := 𝟙 Cq)
        (MPlain.toHomotopy s)
        (MPlain.toHomotopy_comp_zero s)
        ((MPlain.toHomotopy_comp_one s).trans hs_p) := by
  dsimp only [adjunctionOfTerminalSection]

private lemma mapHomotopyCategoryAdjunction_counit_app_eq_natTrans
    {X Y : QCat.{u}} {f : X ⟶ Y} {g : Y ⟶ X} (adj : f ⊣ g) (c : Y.obj _⦋0⦌) :
    (QCat.mapHomotopyCategoryAdjunction adj).counit.app (.mk c) =
      (QCat.mapHomotopyCategoryNatTrans adj.counit).app (.mk c) := by
  have hc := congrArg (fun α ↦ α.app (.mk c)) (QCat.mapHomotopyCategoryAdjunction_counit adj)
  have hd := congrArg (fun α ↦ α.app (.mk c)) (QCat.mapHomotopyCategoryNatTrans_def adj.counit)
  simp only [NatTrans.comp_app, eqToHom_app] at hc hd
  exact hc.trans hd.symm

/-- Component of the homotopy-category counit of `adjunctionOfTerminalSection` at `.mk c`. -/
lemma mapHomotopyCategoryAdjunction_counit_app_eq [Quasicategory B] [Quasicategory C]
    {F : B ⟶ C} (s : C ⟶ MPlain F) (hs_p : s ≫ pPlain F = 𝟙 C)
    (hs_term : ∀ c : C _⦋0⦌, IsTerminalMPlainVertex F (s.app (op ⦋0⦌) c)) (c : C _⦋0⦌) :
    (QCat.mapHomotopyCategoryAdjunction
      (adjunctionOfTerminalSection s hs_p hs_term)).counit.app (.mk c) =
      HomotopyCategory.homMk (counitEdgeOfSection s hs_p c) := by
  let Bq : QCat.{u} := ⟨B, inferInstance⟩
  let Cq : QCat.{u} := ⟨C, inferInstance⟩
  let f : Bq ⟶ Cq := ObjectProperty.homMk F
  let g : Cq ⟶ Bq := ObjectProperty.homMk (s ≫ bPlain F)
  have h1 := mapHomotopyCategoryAdjunction_counit_app_eq_natTrans
    (adjunctionOfTerminalSection s hs_p hs_term) c
  have h2 := congrArg (fun α ↦ (QCat.mapHomotopyCategoryNatTrans α).app (.mk c))
    (adjunctionOfTerminalSection_counit s hs_p hs_term)
  have h3 := mapHomotopyCategoryNatTrans_qcatHom₂OfHomotopy_app
    (f := g ≫ f) (g := 𝟙 Cq) (MPlain.toHomotopy s)
    (MPlain.toHomotopy_comp_zero s) ((MPlain.toHomotopy_comp_one s).trans hs_p) c
  exact h1.trans (h2.trans h3)

/-- Every terminal section `s : C ⟶ MPlain F` induces an $\infty$-adjunction
`F ⊣ (s ≫ bPlain F)`. -/
theorem isInfinityAdjunction_of_terminalSection [Quasicategory B] [Quasicategory C]
    {F : B ⟶ C} (s : C ⟶ MPlain F) (hs_p : s ≫ pPlain F = 𝟙 C)
    (hs_term : ∀ c : C _⦋0⦌, IsTerminalMPlainVertex F (s.app (op ⦋0⦌) c)) :
    IsInfinityAdjunction F (s ≫ bPlain F) :=
  (isInfinityAdjunction_iff F (s ≫ bPlain F)).2
    ⟨adjunctionOfTerminalSection s hs_p hs_term⟩

/-- **Adjoint Functor Theorem (Plain)**: every colimit-preserving functor `F : B ⟶ C` from a
presentable $\infty$-category `B` to a locally small quasicategory `C` admits a right adjoint. -/
theorem exists_rightAdjoint_of_preservesSmallColimits {B C : SSet.{u + 1}}
    (hB : IsPresentable B) [Quasicategory C] [IsLocallySmall.{u} C]
    (F : B ⟶ C) (hF : PreservesSmallColimits F) :
    ∃ G : C ⟶ B,
      have : Quasicategory B := ((isPresentable_iff B).1 hB).1
      IsInfinityAdjunction F G := by
  have : Quasicategory B := ((isPresentable_iff B).1 hB).1
  obtain ⟨s, hs_p, hs_term⟩ := exists_terminalSection_mPlain F
    (fun c ↦ exists_terminalVertex_pullback_slice_of_isPresentable hB F hF c)
  exact ⟨s ≫ bPlain F, isInfinityAdjunction_of_terminalSection s hs_p hs_term⟩

end PlainAdjunction

end SSet
