module

public import PaperLib.CategoryTheory.HigherToposAlgebra.ParamEquiv

import PaperLib.CategoryTheory.InfinityCategory.OppositeDuality.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Op
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory

/-!
# Parametrized Adjoint Right/Post-Composition and Hom-Exchange

Proves Steps C and D of the parametrized adjoint calculus together with the combined Hom-exchange
equivalence:

* **Step C (`SSet.mParam_precomp_right`)**: precomposing `T : A ⊗ B ⟶ C` in the second variable by
  a left adjoint `L_B : B' ⟶ B` (`L_B ⊣ R_B`) postcomposes the parametrized right adjoint by `R_B`.
* **Step D (`SSet.mParam_postcomp`)**: postcomposing `T : A ⊗ B ⟶ C` by a left adjoint
  `L_C : C ⟶ C'` (`L_C ⊣ R_C`) precomposes the parametrized right adjoint by `𝟙 A.op ⊗ₘ R_C`.
* **Combined Hom-exchange (`SSet.mParam_hom_exchange`)**: combines Steps A–D to deduce the full
  coherent Hom-exchange equivalence for a bifunctor projection formula.
-/

public section

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory
  CartesianMonoidalCategory

namespace SSet

section ParamExchange

/-! ### 0. Auxiliary lifting and homotopy-category lemmas -/

private lemma app_congr {X Y : SSet.{u}} {f g : X ⟶ Y} (h : f = g)
    (n : SimplexCategoryᵒᵖ) (x : X.obj n) : f.app n x = g.app n x := by
  subst h; rfl

private lemma nat_congr {X Y : SSet.{u}} (f : X ⟶ Y) {m n : SimplexCategoryᵒᵖ}
    (φ : m ⟶ n) (x : X.obj m) : f.app n (X.map φ x) = Y.map φ (f.app m x) :=
  ConcreteCategory.congr_hom (f.naturality φ) x

private lemma comp_conj_eqToHom {𝒞 : Type*} [Category 𝒞] {a b c a' b' c' : 𝒞}
    (ha : a' = a) (hb : b' = b) (hc : c' = c) (f : a ⟶ b) (g : b ⟶ c) :
    (eqToHom ha ≫ f ≫ eqToHom hb.symm) ≫ (eqToHom hb ≫ g ≫ eqToHom hc.symm) =
      eqToHom ha ≫ (f ≫ g) ≫ eqToHom hc.symm := by
  subst ha hb hc; simp

private lemma assoc_eqToHom_comp {𝒞 : Type*} [Category 𝒞] {a a' b b' c : 𝒞}
    (ha : a = a') (hb : b = b') (f : a' ⟶ b') (g : b' ⟶ c) (f' : a ⟶ b) (g' : b ⟶ c)
    (hf : eqToHom ha ≫ f ≫ eqToHom hb.symm = f') (hg : eqToHom hb ≫ g = g') :
    eqToHom ha ≫ (f ≫ g) = f' ≫ g' := by
  subst ha hb; subst hf hg; simp

private lemma eqToIso_inv_comp_eq_of_hom_comp {𝒞 : Type*} [Category 𝒞] {a a' c : 𝒞}
    {ha : a = a'} {f : a' ⟶ c} {g : a ⟶ c} (h : eqToHom ha ≫ f = g) :
    f = (eqToIso ha).inv ≫ g := by
  subst ha; simp [← h]

private lemma bijective_comp_left_of_isIso {𝒞 : Type*} [Category 𝒞] {X Y Z : 𝒞}
    (f : Y ⟶ Z) [IsIso f] : Function.Bijective (fun m : X ⟶ Y ↦ m ≫ f) :=
  ⟨fun _ _ h ↦ (cancel_mono f).1 h, fun m ↦ ⟨m ≫ inv f, by simp⟩⟩

private lemma bijective_comp_right_of_isIso {𝒞 : Type*} [Category 𝒞] {X Y Z : 𝒞}
    (f : X ⟶ Y) [IsIso f] : Function.Bijective (fun m : Y ⟶ Z ↦ f ≫ m) :=
  ⟨fun _ _ h ↦ (cancel_epi f).1 h, fun m ↦ ⟨inv f ≫ m, by simp⟩⟩

private lemma homMk_conj_eq_of_edge_eq'' {W : SSet.{u}} {w₀ w₁ : W.HomotopyCategory}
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

private lemma homMk_conj_eq_homMk_of_edge_eq {W : SSet.{u}}
    {x₀ x₁ y₀ y₁ : W _⦋0⦌} (e₁ : W.Edge x₀ x₁) (e₂ : W.Edge y₀ y₁)
    (p₀ : HomotopyCategory.mk y₀ = HomotopyCategory.mk x₀)
    (p₁ : HomotopyCategory.mk x₁ = HomotopyCategory.mk y₁)
    (h : e₁.edge = e₂.edge) :
    eqToHom p₀ ≫ HomotopyCategory.homMk e₁ ≫ eqToHom p₁ = HomotopyCategory.homMk e₂ := by
  have hx₀ : x₀ = y₀ := e₁.src_eq.symm.trans ((congrArg (W.δ 1) h).trans e₂.src_eq)
  have hx₁ : x₁ = y₁ := e₁.tgt_eq.symm.trans ((congrArg (W.δ 0) h).trans e₂.tgt_eq)
  subst hx₀ hx₁
  obtain rfl : e₁ = e₂ := Edge.ext h
  simp

private lemma eqToHom_comp_homMk_eq_of_edge_eq {W : SSet.{u}}
    {x₀ x₁ y₀ : W _⦋0⦌} (e₁ : W.Edge x₀ x₁) (e₂ : W.Edge y₀ x₁)
    (p₀ : HomotopyCategory.mk y₀ = HomotopyCategory.mk x₀)
    (h : e₁.edge = e₂.edge) :
    eqToHom p₀ ≫ HomotopyCategory.homMk e₁ = HomotopyCategory.homMk e₂ := by
  have hx₀ : x₀ = y₀ := e₁.src_eq.symm.trans ((congrArg (W.δ 1) h).trans e₂.src_eq)
  subst hx₀
  obtain rfl : e₁ = e₂ := Edge.ext h
  simp

private lemma tensorHom_id_app_apply {X Y Z : SSet.{u}} (f : Y ⟶ Z) {n : SimplexCategoryᵒᵖ}
    (x : X.obj n) (y : Y.obj n) :
    (𝟙 X ⊗ₘ f).app n (x, y) = (x, f.app n y) := by
  refine Prod.ext ?_ ?_
  · exact app_congr (tensorHom_fst (𝟙 X) f) n (x, y)
  · exact app_congr (tensorHom_snd (𝟙 X) f) n (x, y)

private lemma delta_one_lift_eq' {X Z : SSet.{u}} (L : (Δ[1] : SSet.{u}) ⊗ X ⟶ Z) (x : X _⦋0⦌) :
    Z.δ 1 (L.app (op ⦋1⦌) (yonedaEquiv (𝟙 Δ[1]), X.σ 0 x)) =
      (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 X) ≫ L).app (op ⦋0⦌) x := by
  have hnat := nat_congr L (SimplexCategory.δ (1 : Fin 2)).op (yonedaEquiv (𝟙 Δ[1]), X.σ 0 x)
  refine hnat.symm.trans (congrArg (L.app (op ⦋0⦌)) (Prod.ext ?_ ?_))
  · change (Δ[1] : SSet.{u}).δ 1 (yonedaEquiv (𝟙 Δ[1])) =
      (const (X := X) (stdSimplex.obj₀Equiv.symm 0)).app (op ⦋0⦌) x
    rw [const_app_zero_apply]
    exact stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl
  · exact (Edge.id x).src_eq

private lemma delta_zero_lift_eq' {X Z : SSet.{u}} (L : (Δ[1] : SSet.{u}) ⊗ X ⟶ Z) (x : X _⦋0⦌) :
    Z.δ 0 (L.app (op ⦋1⦌) (yonedaEquiv (𝟙 Δ[1]), X.σ 0 x)) =
      (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 X) ≫ L).app (op ⦋0⦌) x := by
  have hnat := nat_congr L (SimplexCategory.δ (0 : Fin 2)).op (yonedaEquiv (𝟙 Δ[1]), X.σ 0 x)
  refine hnat.symm.trans (congrArg (L.app (op ⦋0⦌)) (Prod.ext ?_ ?_))
  · change (Δ[1] : SSet.{u}).δ 0 (yonedaEquiv (𝟙 Δ[1])) =
      (const (X := X) (stdSimplex.obj₀Equiv.symm 1)).app (op ⦋0⦌) x
    rw [const_app_zero_apply]
    exact stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl
  · exact (Edge.id x).tgt_eq

private lemma lift_const_boundary_comp_whisker' (X : SSet.{u}) (i : Fin 2) :
    lift (const (boundary.vertex 0 i)) (𝟙 X) ≫ (∂Δ[1].ι ▷ X) =
      lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 X) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp)
  rw [Category.assoc, whiskerRight_fst, ← Category.assoc, lift_fst, lift_fst]
  have hv : ∂Δ[1].ι.app (op ⦋0⦌) (boundary.vertex 0 i) = stdSimplex.obj₀Equiv.symm i := by
    change (boundary.vertex 0 i).val = stdSimplex.obj₀Equiv.symm i
    rw [boundary.vertex_val]
  rw [const_comp, hv]

private lemma isIso_edgeFixSecond_of_degenerate' {A B C : SSet.{u}} {T : A ⊗ B ⟶ C}
    (s : (MParam T) _⦋1⦌) (a : A.op _⦋0⦌) (ha : s.a = A.op.σ 0 a) (y : B _⦋0⦌) :
    IsIso (HomotopyCategory.homMk (edgeFixSecond T y (mParamEdgeA T s))) := by
  have hσ : A.opObjEquiv (A.op.σ 0 a) = A.σ 0 (A.opObjEquiv a) := by
    change A.opObjEquiv (A.op.map (SimplexCategory.σ (0 : Fin 1)).op a) =
      A.map (SimplexCategory.σ (0 : Fin 1)).op (A.opObjEquiv a)
    rw [op_map, Equiv.apply_symm_apply]
    have hrev : SimplexCategory.rev.map (SimplexCategory.σ (0 : Fin 1)) =
        SimplexCategory.σ (0 : Fin 1) := by
      ext i; exact (Fin.val_eq_zero _).trans (Fin.val_eq_zero _).symm
    exact congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ ↦ A.map f.op (A.opObjEquiv a)) hrev
  have hedge : (edgeFixSecond T y (mParamEdgeA T s)).edge =
      (Edge.id (T.app (op ⦋0⦌) (A.opObjEquiv a, y))).edge := by
    change T.app (op ⦋1⦌) (A.opObjEquiv s.a, B.σ 0 y) =
      C.σ 0 (T.app (op ⦋0⦌) (A.opObjEquiv a, y))
    rw [ha, hσ]
    exact nat_congr T (SimplexCategory.σ (0 : Fin 1)).op (A.opObjEquiv a, y)
  have hsrc : T.app (op ⦋0⦌) (A.opObjEquiv ((MParam T).δ 0 s).a, y) =
      T.app (op ⦋0⦌) (A.opObjEquiv a, y) :=
    (edgeFixSecond T y (mParamEdgeA T s)).src_eq.symm.trans
      ((congrArg (C.δ 1) hedge).trans (Edge.id _).src_eq)
  have htgt : T.app (op ⦋0⦌) (A.opObjEquiv ((MParam T).δ 1 s).a, y) =
      T.app (op ⦋0⦌) (A.opObjEquiv a, y) :=
    (edgeFixSecond T y (mParamEdgeA T s)).tgt_eq.symm.trans
      ((congrArg (C.δ 0) hedge).trans (Edge.id _).tgt_eq)
  have heq := homMk_conj_eq_of_edge_eq'' (edgeFixSecond T y (mParamEdgeA T s))
    (Edge.id (T.app (op ⦋0⦌) (A.opObjEquiv a, y))) rfl rfl
    (congrArg HomotopyCategory.mk hsrc) (congrArg HomotopyCategory.mk htgt.symm) hedge
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, HomotopyCategory.homMk_id] at heq
  rw [heq]
  infer_instance

private lemma isIso_edgeC_of_degenerate' {C : SSet.{u}} (c : C _⦋0⦌) {c₀ c₁ : C _⦋0⦌}
    (e : C.Edge c₀ c₁) (he : e.edge = C.σ 0 c) :
    IsIso (HomotopyCategory.homMk e) := by
  have hsrc : c₀ = c := e.src_eq.symm.trans ((congrArg (C.δ 1) he).trans (Edge.id c).src_eq)
  have htgt : c₁ = c := e.tgt_eq.symm.trans ((congrArg (C.δ 0) he).trans (Edge.id c).tgt_eq)
  subst hsrc htgt
  obtain rfl : e = Edge.id _ := Edge.ext he
  rw [HomotopyCategory.homMk_id]
  infer_instance

private lemma mapHomotopyCategoryNatTrans_eqToHom {X Y : QCat.{u}} {f g : X ⟶ Y} (h : f = g) :
    QCat.mapHomotopyCategoryNatTrans (eqToHom h) =
      eqToHom (congrArg (fun k : X ⟶ Y ↦ mapHomotopyCategory k.hom) h) := by
  subst h
  exact QCat.mapHomotopyCategoryNatTrans_id f

private lemma eqToHom_self_id {𝒞 : Type*} [Category 𝒞] {x : 𝒞} (h : x = x) :
    eqToHom h = 𝟙 x :=
  eqToHom_refl x h

private lemma eqToHom_conj_defeq {𝒞 : Type*} [Category 𝒞] {x y : 𝒞}
    (hx : x = x) (hy : y = y) (f : x ⟶ y) :
    eqToHom hx ≫ f ≫ eqToHom hy = f := by
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma eqToHom_conj_cancel {𝒞 : Type*} [Category 𝒞] {x y x' y' : 𝒞}
    (hx : x = x') (hy : y' = y) (f : x ⟶ y) :
    eqToHom hx ≫ (eqToHom hx.symm ≫ f ≫ eqToHom hy.symm) ≫ eqToHom hy = f := by
  subst hx hy; simp

private lemma assoc_mParam_precomp {𝒞 : Type*} [Category 𝒞]
    {a b c d e f g h : 𝒞} (m₁ : a ⟶ b) (m₂ : b ⟶ c) (m₃ : c ⟶ d) (m₄ : d ⟶ e)
    (m₅ : e ⟶ f) (m₆ : f ⟶ g) (m₇ : g ⟶ h) :
    m₁ ≫ (m₂ ≫ (m₃ ≫ m₄ ≫ m₅) ≫ m₆) ≫ m₇ =
      m₁ ≫ m₂ ≫ m₃ ≫ m₄ ≫ m₅ ≫ m₆ ≫ m₇ := by
  simp only [Category.assoc]

private lemma assoc_mParam_postcomp {𝒞 : Type*} [Category 𝒞]
    {a b c d e f g : 𝒞} (m₁ : a ⟶ b) (m₂ : b ⟶ c) (m₃ : c ⟶ d) (m₄ : d ⟶ e)
    (m₅ : e ⟶ f) (m₆ : f ⟶ g) :
    m₁ ≫ (m₂ ≫ m₃) ≫ m₄ ≫ m₅ ≫ m₆ =
      m₁ ≫ m₂ ≫ ((m₃ ≫ m₄) ≫ m₅) ≫ m₆ := by
  simp only [Category.assoc]

private lemma mapHomotopyCategoryNatTrans_eqToHom_app {X Y : QCat.{u}} {f g : X ⟶ Y}
    (h : f = g) (x : X.obj _⦋0⦌) :
    (QCat.mapHomotopyCategoryNatTrans (eqToHom h)).app (.mk x) =
      eqToHom (congrArg (fun k : X ⟶ Y ↦ (mapHomotopyCategory k.hom).obj (.mk x)) h) := by
  have heq := congrArg (fun η ↦ η.app (.mk x)) (mapHomotopyCategoryNatTrans_eqToHom h)
  exact heq.trans (eqToHom_app _ _)

private lemma mapHomotopyCategoryNatTrans_whiskerLeft_app {X Y Z : QCat.{u}}
    (f : X ⟶ Y) {g g' : Y ⟶ Z} (η : g ⟶ g') (x : X.obj _⦋0⦌) :
    (QCat.mapHomotopyCategoryNatTrans (Bicategory.whiskerLeft f η)).app (.mk x) =
      (QCat.mapHomotopyCategoryNatTrans η).app (.mk (f.hom.app (op ⦋0⦌) x)) := by
  have h := congrArg (fun τ ↦ τ.app (.mk x))
    (QCat.mapHomotopyCategoryNatTrans_whiskerLeft f η)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, eqToHom_app] at h
  exact h.trans (eqToHom_conj_defeq _ _ _)

private lemma mapHomotopyCategoryNatTrans_whiskerRight_app {X Y Z : QCat.{u}}
    {f f' : X ⟶ Y} (η : f ⟶ f') (g : Y ⟶ Z) (x : X.obj _⦋0⦌) :
    (QCat.mapHomotopyCategoryNatTrans (Bicategory.whiskerRight η g)).app (.mk x) =
      (mapHomotopyCategory g.hom).map ((QCat.mapHomotopyCategoryNatTrans η).app (.mk x)) := by
  have h := congrArg (fun τ ↦ τ.app (.mk x))
    (QCat.mapHomotopyCategoryNatTrans_whiskerRight η g)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, eqToHom_app] at h
  exact h.trans (eqToHom_conj_defeq _ _ _)

private lemma mapHomotopyCategoryAdjunction_unit_app_eq_natTrans
    {X Y : QCat.{u}} {f : X ⟶ Y} {g : Y ⟶ X} (adj : Bicategory.Adjunction f g) (x : X.obj _⦋0⦌) :
    (QCat.mapHomotopyCategoryAdjunction adj).unit.app (.mk x) =
      (QCat.mapHomotopyCategoryNatTrans adj.unit).app (.mk x) := by
  have hu := congrArg (fun α ↦ α.app (.mk x)) (QCat.mapHomotopyCategoryAdjunction_unit adj)
  have hd := congrArg (fun α ↦ α.app (.mk x)) (QCat.mapHomotopyCategoryNatTrans_def adj.unit)
  simp only [NatTrans.comp_app, eqToHom_app] at hu hd
  exact hu.trans hd.symm

private lemma mapHomotopyCategoryAdjunction_counit_app_eq_natTrans'
    {X Y : QCat.{u}} {f : X ⟶ Y} {g : Y ⟶ X} (adj : Bicategory.Adjunction f g) (c : Y.obj _⦋0⦌) :
    (QCat.mapHomotopyCategoryAdjunction adj).counit.app (.mk c) =
      (QCat.mapHomotopyCategoryNatTrans adj.counit).app (.mk c) := by
  have hc := congrArg (fun α ↦ α.app (.mk c)) (QCat.mapHomotopyCategoryAdjunction_counit adj)
  have hd := congrArg (fun α ↦ α.app (.mk c)) (QCat.mapHomotopyCategoryNatTrans_def adj.counit)
  simp only [NatTrans.comp_app, eqToHom_app] at hc hd
  exact hc.trans hd.symm

private lemma whiskerLeft_stdSimplex_map_δ_one'' (X : SSet.{u}) :
    X ◁ SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) =
      fst X Δ[0] ≫ lift (𝟙 X) (const (stdSimplex.obj₀Equiv.symm 0)) := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  have h0 : SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) =
      const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0) :=
    yonedaEquiv.injective (stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl)
  rw [whiskerLeft_snd, Category.assoc, lift_snd, h0, comp_const, comp_const]

private lemma whiskerLeft_stdSimplex_map_δ_zero'' (X : SSet.{u}) :
    X ◁ SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) =
      fst X Δ[0] ≫ lift (𝟙 X) (const (stdSimplex.obj₀Equiv.symm 1)) := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  have h1 : SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) =
      const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 1) :=
    yonedaEquiv.injective (stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl)
  rw [whiskerLeft_snd, Category.assoc, lift_snd, h1, comp_const, comp_const]

/-! ### 1. Step C: Precomposition in the covariant variable by a left adjoint -/

/-- Push a simplex of `MParam ((𝟙 A ⊗ₘ L_B) ≫ T)` forward along `L_B : B' ⟶ B` to `MParam T`. -/
@[expose] def mParamPushRight {A B' B C : SSet.{u}} (L_B : B' ⟶ B) (T : A ⊗ B ⟶ C) :
    MParam ((𝟙 A ⊗ₘ L_B) ≫ T) ⟶ MParam T where
  app m := TypeCat.ofHom fun u ↦
    { a := u.a
      b := L_B.app m u.b
      c := u.c
      h := u.h
      left_eq := by
        rw [u.left_eq, ← Category.assoc _ (𝟙 A ⊗ₘ L_B) T]
        refine congrArg (· ≫ T) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
        · rw [Category.assoc, tensorHom_fst, ← Category.assoc (lift _ _), lift_fst, lift_fst,
            Category.comp_id]
        · rw [Category.assoc, tensorHom_snd, ← Category.assoc (lift _ _), lift_snd, lift_snd]
          dsimp only [Opposite.unop_op]
          rw [Category.assoc, Category.assoc]
          congr 2
          rcases m with ⟨m⟩
          induction m using SimplexCategory.rec with | _ n
          apply yonedaEquiv.injective
          rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      right_eq := u.right_eq }
  naturality m n φ := by
    refine ConcreteCategory.hom_ext _ _ fun u ↦ ?_
    refine MParamSimplex.ext rfl ?_ rfl rfl
    exact nat_congr L_B φ u.b

@[simp]
lemma mParamPushRight_comp_pParam {A B' B C : SSet.{u}} (L_B : B' ⟶ B) (T : A ⊗ B ⟶ C) :
    mParamPushRight L_B T ≫ pParam T = pParam ((𝟙 A ⊗ₘ L_B) ≫ T) := rfl

@[simp]
lemma mParamPushRight_comp_bParam {A B' B C : SSet.{u}} (L_B : B' ⟶ B) (T : A ⊗ B ⟶ C) :
    mParamPushRight L_B T ≫ bParam T = bParam ((𝟙 A ⊗ₘ L_B) ≫ T) ≫ L_B := rfl

private lemma mapFixFirst_comp_mapHomotopyCategory {A B' B C : SSet.{u}}
    (L_B : B' ⟶ B) (T : A ⊗ B ⟶ C) (a : A _⦋0⦌) {x y : B' _⦋0⦌}
    (u : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
    eqToHom (congrArg HomotopyCategory.mk
        (congrArg (T.app (op ⦋0⦌)) (tensorHom_id_app_apply L_B a x))) ≫
      mapFixFirst T a ((mapHomotopyCategory L_B).map u) ≫
      eqToHom (congrArg HomotopyCategory.mk
        (congrArg (T.app (op ⦋0⦌)) (tensorHom_id_app_apply L_B a y)).symm) =
    mapFixFirst ((𝟙 A ⊗ₘ L_B) ≫ T) a u := by
  let e (z : B'.HomotopyCategory) :=
    congrArg HomotopyCategory.mk
      (congrArg (T.app (op ⦋0⦌)) (tensorHom_id_app_apply L_B a z.as.as))
  have h : ∀ {p q : B'.HomotopyCategory} (m : p ⟶ q),
      eqToHom (e p) ≫ mapFixFirst T a ((mapHomotopyCategory L_B).map m) ≫ eqToHom (e q).symm =
      mapFixFirst ((𝟙 A ⊗ₘ L_B) ≫ T) a m := by
    intro p q m
    induction m using HomotopyCategory.hom_rec with
    | @homMk x₀ y₀ eB =>
      have hedge : (edgeFixFirst T a (eB.map L_B)).edge =
          (edgeFixFirst ((𝟙 A ⊗ₘ L_B) ≫ T) a eB).edge := by
        change T.app (op ⦋1⦌) (A.σ 0 a, L_B.app (op ⦋1⦌) eB.edge) =
          T.app (op ⦋1⦌) ((𝟙 A ⊗ₘ L_B).app (op ⦋1⦌) (A.σ 0 a, eB.edge))
        rw [tensorHom_id_app_apply]
      have hmid : mapFixFirst T a ((mapHomotopyCategory L_B).map (HomotopyCategory.homMk eB)) =
          HomotopyCategory.homMk (edgeFixFirst T a (eB.map L_B)) :=
        (congrArg (mapFixFirst T a) (mapHomotopyCategory_map_homMk L_B eB)).trans
          (mapFixFirst_homMk T a (eB.map L_B))
      have hconj : eqToHom (e (.mk x₀)) ≫
          HomotopyCategory.homMk (edgeFixFirst T a (eB.map L_B)) ≫ eqToHom (e (.mk y₀)).symm =
          HomotopyCategory.homMk (edgeFixFirst ((𝟙 A ⊗ₘ L_B) ≫ T) a eB) :=
        homMk_conj_eq_homMk_of_edge_eq (edgeFixFirst T a (eB.map L_B))
          (edgeFixFirst ((𝟙 A ⊗ₘ L_B) ≫ T) a eB) (e (.mk x₀)) (e (.mk y₀)).symm hedge
      exact (congrArg (fun k ↦ eqToHom (e (.mk x₀)) ≫ k ≫ eqToHom (e (.mk y₀)).symm) hmid).trans <|
        hconj.trans (mapFixFirst_homMk ((𝟙 A ⊗ₘ L_B) ≫ T) a eB).symm
    | @comp p₀ q₀ r₀ f g hf hg =>
      have hmap : mapFixFirst T a ((mapHomotopyCategory L_B).map (f ≫ g)) =
          mapFixFirst T a ((mapHomotopyCategory L_B).map f) ≫
            mapFixFirst T a ((mapHomotopyCategory L_B).map g) :=
        (congrArg (mapFixFirst T a) (Functor.map_comp (mapHomotopyCategory L_B) f g)).trans
          (mapFixFirst_comp T a ((mapHomotopyCategory L_B).map f) ((mapHomotopyCategory L_B).map g))
      exact (congrArg (fun k ↦ eqToHom (e p₀) ≫ k ≫ eqToHom (e r₀).symm) hmap).trans <|
        (comp_conj_eqToHom (e p₀) (e q₀) (e r₀) _ _).symm.trans <|
        (congrArg₂ (· ≫ ·) hf hg).trans (mapFixFirst_comp ((𝟙 A ⊗ₘ L_B) ≫ T) a f g).symm
  exact h u

private lemma mParamPhi_mParamPushRight {A B' B C : SSet.{u}}
    (L_B : B' ⟶ B) (T : A ⊗ B ⟶ C) (v : (MParam ((𝟙 A ⊗ₘ L_B) ≫ T)) _⦋0⦌)
    (x : B' _⦋0⦌) (u : HomotopyCategory.mk x ⟶ HomotopyCategory.mk v.b) :
    eqToHom (congrArg HomotopyCategory.mk
        (congrArg (T.app (op ⦋0⦌))
          (tensorHom_id_app_apply L_B (A.opObjEquiv v.a) x))) ≫
      mParamPhi T ((mParamPushRight L_B T).app (op ⦋0⦌) v) (L_B.app (op ⦋0⦌) x)
        ((mapHomotopyCategory L_B).map u) =
      mParamPhi ((𝟙 A ⊗ₘ L_B) ≫ T) v x u := by
  let px := congrArg HomotopyCategory.mk
    (congrArg (T.app (op ⦋0⦌)) (tensorHom_id_app_apply L_B (A.opObjEquiv v.a) x))
  let pb := congrArg HomotopyCategory.mk
    (congrArg (T.app (op ⦋0⦌)) (tensorHom_id_app_apply L_B (A.opObjEquiv v.a) v.b))
  have hc_hom : eqToHom pb ≫
      HomotopyCategory.homMk
        (counitEdgeOfMParamVertex T ((mParamPushRight L_B T).app (op ⦋0⦌) v)) =
      HomotopyCategory.homMk (counitEdgeOfMParamVertex ((𝟙 A ⊗ₘ L_B) ≫ T) v) :=
    eqToHom_comp_homMk_eq_of_edge_eq
      (counitEdgeOfMParamVertex T ((mParamPushRight L_B T).app (op ⦋0⦌) v))
      (counitEdgeOfMParamVertex ((𝟙 A ⊗ₘ L_B) ≫ T) v) pb rfl
  exact (congrArg (eqToHom px ≫ ·)
      (mParamPhi_def T ((mParamPushRight L_B T).app (op ⦋0⦌) v) (L_B.app (op ⦋0⦌) x)
        ((mapHomotopyCategory L_B).map u))).trans <|
    (assoc_eqToHom_comp px pb
      (mapFixFirst T (A.opObjEquiv v.a) ((mapHomotopyCategory L_B).map u))
      (HomotopyCategory.homMk
        (counitEdgeOfMParamVertex T ((mParamPushRight L_B T).app (op ⦋0⦌) v)))
      (mapFixFirst ((𝟙 A ⊗ₘ L_B) ≫ T) (A.opObjEquiv v.a) u)
      (HomotopyCategory.homMk (counitEdgeOfMParamVertex ((𝟙 A ⊗ₘ L_B) ≫ T) v))
      (mapFixFirst_comp_mapHomotopyCategory L_B T (A.opObjEquiv v.a) u) hc_hom).trans
      (mParamPhi_def ((𝟙 A ⊗ₘ L_B) ≫ T) v x u).symm

/-- **Step C**: precomposing `T : A ⊗ B ⟶ C` in its second variable by a left adjoint
`L_B : B' ⟶ B` (`L_B ⊣ R_B`) postcomposes the parametrized right adjoint by `R_B`. -/
theorem mParam_precomp_right {A B' B C : SSet.{u}}
    [Quasicategory A] [Quasicategory B'] [Quasicategory B] [Quasicategory C]
    (T : A ⊗ B ⟶ C) {L_B : B' ⟶ B} {R_B : B ⟶ B'}
    (adj_B : IsInfinityAdjunction L_B R_B)
    (s : A.op ⊗ C ⟶ MParam T) (hs_p : s ≫ pParam T = 𝟙 (A.op ⊗ C))
    (hs_term : ∀ (a : A.op _⦋0⦌) (c : C _⦋0⦌),
      IsTerminalMParamVertex T (s.app (op ⦋0⦌) (a, c)))
    (s' : A.op ⊗ C ⟶ MParam ((𝟙 A ⊗ₘ L_B) ≫ T))
    (hs'_p : s' ≫ pParam ((𝟙 A ⊗ₘ L_B) ≫ T) = 𝟙 (A.op ⊗ C))
    (hs'_term : ∀ (a : A.op _⦋0⦌) (c : C _⦋0⦌),
      IsTerminalMParamVertex ((𝟙 A ⊗ₘ L_B) ≫ T) (s'.app (op ⦋0⦌) (a, c))) :
    AreNaturallyEquivalent (s' ≫ bParam ((𝟙 A ⊗ₘ L_B) ≫ T)) ((s ≫ bParam T) ≫ R_B) := by
  let T' : A ⊗ B' ⟶ C := (𝟙 A ⊗ₘ L_B) ≫ T
  let s'_push : A.op ⊗ C ⟶ MParam T := s' ≫ mParamPushRight L_B T
  have hs'_push_p : s'_push ≫ pParam T = 𝟙 (A.op ⊗ C) := by
    rw [Category.assoc, mParamPushRight_comp_pParam, hs'_p]
  let base : (Δ[1] : SSet.{u}) ⊗ (A.op ⊗ C) ⟶ A.op ⊗ C := snd Δ[1] (A.op ⊗ C)
  have hcomm : boundaryOneProdDesc s'_push s ≫ pParam T =
      (∂Δ[1].ι ▷ (A.op ⊗ C)) ≫ base := by
    refine boundaryOne_prod_hom_ext ?_ ?_
    · rw [← Category.assoc, lift_const_boundaryOneProdDesc_zero, hs'_push_p,
        ← Category.assoc, lift_const_boundary_comp_whisker']
      exact (lift_snd _ _).symm
    · rw [← Category.assoc, lift_const_boundaryOneProdDesc_one, hs_p,
        ← Category.assoc, lift_const_boundary_comp_whisker']
      exact (lift_snd _ _).symm
  have hterm_b : ∀ p : (A.op ⊗ C) _⦋0⦌, IsTerminalMParamVertex T
      ((boundaryOneProdDesc s'_push s).app (op ⦋0⦌)
        (boundary.vertex 0 (Fin.last 1), p)) := by
    rintro ⟨a, c⟩
    have hv : (boundaryOneProdDesc s'_push s).app (op ⦋0⦌)
        (boundary.vertex 0 (Fin.last 1), (a, c)) = s.app (op ⦋0⦌) (a, c) := by
      have h1 := app_congr (lift_const_boundaryOneProdDesc_one s'_push s) (op ⦋0⦌) (a, c)
      have h0 : (const (X := A.op ⊗ C) (boundary.vertex 0 1)).app (op ⦋0⦌) (a, c) =
          boundary.vertex 0 (Fin.last 1) :=
        const_app_zero_apply (X := A.op ⊗ C) _ (a, c)
      change (boundaryOneProdDesc s'_push s).app (op ⦋0⦌)
        ((const (X := A.op ⊗ C) (boundary.vertex 0 1)).app (op ⦋0⦌) (a, c), (a, c)) = _ at h1
      rw [h0] at h1; exact h1
    rw [hv]; exact hs_term a c
  obtain ⟨L, hL_bd, hL_p⟩ := skeletal_terminal_lift_boundary_prod (pParam T)
    (IsTerminalMParamVertex T) (fun m σ₀ τ hp ht ↦ mParam_terminal_fill T m σ₀ τ hp ht)
    0 base (boundaryOneProdDesc s'_push s) hcomm hterm_b
  have hL0 : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (A.op ⊗ C)) ≫ L = s'_push := by
    rw [← lift_const_boundary_comp_whisker' (A.op ⊗ C) 0, Category.assoc, hL_bd,
      lift_const_boundaryOneProdDesc_zero]
  have hL1 : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (A.op ⊗ C)) ≫ L = s := by
    rw [← lift_const_boundary_comp_whisker' (A.op ⊗ C) 1, Category.assoc, hL_bd,
      lift_const_boundaryOneProdDesc_one]
  let H_α : (A.op ⊗ C) ⊗ Δ[1] ⟶ B := (β_ (A.op ⊗ C) Δ[1]).hom ≫ L ≫ bParam T
  have hα0 : lift (𝟙 (A.op ⊗ C)) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ H_α =
      (s' ≫ bParam T') ≫ L_B := by
    rw [← Category.assoc, lift_braiding_hom, ← Category.assoc, hL0, Category.assoc,
      mParamPushRight_comp_bParam, Category.assoc]
  have hα1 : lift (𝟙 (A.op ⊗ C)) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ H_α =
      s ≫ bParam T := by
    rw [← Category.assoc, lift_braiding_hom, ← Category.assoc, hL1]
  have : Quasicategory A.op := (quasicategory_op_iff A).2 inferInstance
  have : Quasicategory (A.op ⊗ C) := quasicategory_prod A.op C
  let P : QCat.{u} := ⟨A.op ⊗ C, inferInstance⟩
  let Bq' : QCat.{u} := ⟨B', inferInstance⟩
  let Bq : QCat.{u} := ⟨B, inferInstance⟩
  let h' : P ⟶ Bq' := ObjectProperty.homMk (s' ≫ bParam T')
  let h : P ⟶ Bq := ObjectProperty.homMk (s ≫ bParam T)
  let lB : Bq' ⟶ Bq := ObjectProperty.homMk L_B
  let rB : Bq ⟶ Bq' := ObjectProperty.homMk R_B
  obtain ⟨adj⟩ := (isInfinityAdjunction_iff L_B R_B).1 adj_B
  let α₂ : h' ≫ lB ⟶ h := qcatHom₂OfHomotopy (f := h' ≫ lB) (g := h) H_α hα0 hα1
  let β₂ : h' ⟶ h ≫ rB :=
    (Bicategory.rightUnitor h').inv ≫ Bicategory.whiskerLeft h' adj.unit ≫
      (Bicategory.associator h' lB rB).inv ≫ Bicategory.whiskerRight α₂ rB
  have hβ_iso : IsIso β₂ := by
    refine (QCat.isIso_iff_forall_isIso_mapHomotopyCategoryNatTrans_app β₂).2 ?_
    rintro ⟨a, c⟩
    let p : (A.op ⊗ C) _⦋0⦌ := (a, c)
    let adj_ho := QCat.mapHomotopyCategoryAdjunction adj
    have hβ_app : (QCat.mapHomotopyCategoryNatTrans β₂).app (.mk p) =
        adj_ho.unit.app (.mk (h'.hom.app (op ⦋0⦌) p)) ≫
          (mapHomotopyCategory R_B).map
            ((QCat.mapHomotopyCategoryNatTrans α₂).app (.mk p)) := by
      have hru : (Bicategory.rightUnitor h').inv =
          eqToHom (Bicategory.Strict.comp_id h').symm :=
        congrArg Iso.inv (Bicategory.Strict.rightUnitor_eqToIso h')
      have hass : (Bicategory.associator h' lB rB).inv =
          eqToHom (Bicategory.Strict.assoc h' lB rB).symm :=
        congrArg Iso.inv (Bicategory.Strict.associator_eqToIso h' lB rB)
      have h1 : QCat.mapHomotopyCategoryNatTrans β₂ =
          QCat.mapHomotopyCategoryNatTrans (Bicategory.rightUnitor h').inv ≫
          QCat.mapHomotopyCategoryNatTrans (Bicategory.whiskerLeft h' adj.unit) ≫
          QCat.mapHomotopyCategoryNatTrans (Bicategory.associator h' lB rB).inv ≫
          QCat.mapHomotopyCategoryNatTrans (Bicategory.whiskerRight α₂ rB) :=
        (QCat.mapHomotopyCategoryNatTrans_comp _ _).trans <|
          congrArg (_ ≫ ·) ((QCat.mapHomotopyCategoryNatTrans_comp _ _).trans <|
            congrArg (_ ≫ ·) (QCat.mapHomotopyCategoryNatTrans_comp _ _))
      have happ : (QCat.mapHomotopyCategoryNatTrans β₂).app (.mk p) =
          (QCat.mapHomotopyCategoryNatTrans (Bicategory.rightUnitor h').inv).app (.mk p) ≫
          (QCat.mapHomotopyCategoryNatTrans (Bicategory.whiskerLeft h' adj.unit)).app (.mk p) ≫
          (QCat.mapHomotopyCategoryNatTrans (Bicategory.associator h' lB rB).inv).app (.mk p) ≫
          (QCat.mapHomotopyCategoryNatTrans (Bicategory.whiskerRight α₂ rB)).app (.mk p) :=
        congrArg (fun η ↦ η.app (.mk p)) h1
      have hru_app : (QCat.mapHomotopyCategoryNatTrans (Bicategory.rightUnitor h').inv).app
          (.mk p) = 𝟙 _ :=
        (congrArg (fun α ↦ (QCat.mapHomotopyCategoryNatTrans α).app (.mk p)) hru).trans <|
          (mapHomotopyCategoryNatTrans_eqToHom_app
            (Bicategory.Strict.comp_id h').symm p).trans (eqToHom_self_id _)
      have hass_app : (QCat.mapHomotopyCategoryNatTrans (Bicategory.associator h' lB rB).inv).app
          (.mk p) = 𝟙 _ :=
        (congrArg (fun α ↦ (QCat.mapHomotopyCategoryNatTrans α).app (.mk p)) hass).trans <|
          (mapHomotopyCategoryNatTrans_eqToHom_app
            (Bicategory.Strict.assoc h' lB rB).symm p).trans (eqToHom_self_id _)
      have hwl_app := mapHomotopyCategoryNatTrans_whiskerLeft_app h' adj.unit p
      have hwr_app := mapHomotopyCategoryNatTrans_whiskerRight_app α₂ rB p
      refine happ.trans ?_
      refine (congrArg₂ (· ≫ ·) hru_app (congrArg₂ (· ≫ ·) hwl_app
        (congrArg₂ (· ≫ ·) hass_app hwr_app))).trans ?_
      refine (Category.id_comp _).trans <|
        (congrArg (_ ≫ ·) (Category.id_comp _)).trans ?_
      exact congrArg (· ≫ _)
        (mapHomotopyCategoryAdjunction_unit_app_eq_natTrans adj
          (h'.hom.app (op ⦋0⦌) p)).symm
    have hα_app : (QCat.mapHomotopyCategoryNatTrans α₂).app (.mk p) =
        HomotopyCategory.homMk (homotopyEvalEdge H_α hα0 hα1 p) :=
      mapHomotopyCategoryNatTrans_qcatHom₂OfHomotopy_app (f := h' ≫ lB) (g := h)
        H_α hα0 hα1 p
    let sE : (MParam T) _⦋1⦌ := L.app (op ⦋1⦌) (yonedaEquiv (𝟙 Δ[1]), (A.op ⊗ C).σ 0 p)
    let eB : B.Edge ((MParam T).δ 1 sE).b ((MParam T).δ 0 sE).b := Edge.mk sE.b rfl rfl
    have hv0 : (MParam T).δ 1 sE = s'_push.app (op ⦋0⦌) p := by
      rw [delta_one_lift_eq' L p, hL0]
    have hv1 : (MParam T).δ 0 sE = s.app (op ⦋0⦌) p := by
      rw [delta_zero_lift_eq' L p, hL1]
    have hedge : (homotopyEvalEdge H_α hα0 hα1 p).edge = eB.edge := by
      rw [homotopyEvalEdge_edge]
      have hsw : (β_ (A.op ⊗ C) Δ[1]).hom.app (op ⦋1⦌)
          ((A.op ⊗ C).σ 0 p, yonedaEquiv (𝟙 Δ[1])) =
          (yonedaEquiv (𝟙 Δ[1]), (A.op ⊗ C).σ 0 p) := by
        have h' : (β_ (A.op ⊗ C) Δ[1]).hom =
            lift (snd (A.op ⊗ C) Δ[1]) (fst (A.op ⊗ C) Δ[1]) :=
          CartesianMonoidalCategory.hom_ext _ _
            (by rw [braiding_hom_fst, lift_fst]) (by rw [braiding_hom_snd, lift_snd])
        exact app_congr h' (op ⦋1⦌) ((A.op ⊗ C).σ 0 p, yonedaEquiv (𝟙 Δ[1]))
      change (bParam T).app (op ⦋1⦌)
        (L.app (op ⦋1⦌) ((β_ (A.op ⊗ C) Δ[1]).hom.app (op ⦋1⦌)
          ((A.op ⊗ C).σ 0 p, yonedaEquiv (𝟙 Δ[1])))) = sE.b
      rw [hsw]; rfl
    have hα_eq : HomotopyCategory.homMk (homotopyEvalEdge H_α hα0 hα1 p) =
        eqToHom (congrArg (fun w : (MParam T) _⦋0⦌ ↦ HomotopyCategory.mk w.b) hv0.symm) ≫
          HomotopyCategory.homMk eB ≫
          eqToHom (congrArg (fun w : (MParam T) _⦋0⦌ ↦ HomotopyCategory.mk w.b) hv1) :=
      (homMk_conj_eq_homMk_of_edge_eq eB (homotopyEvalEdge H_α hα0 hα1 p)
        (congrArg (fun w : (MParam T) _⦋0⦌ ↦ HomotopyCategory.mk w.b) hv0.symm)
        (congrArg (fun w : (MParam T) _⦋0⦌ ↦ HomotopyCategory.mk w.b) hv1) hedge.symm).symm
    refine isIso_of_bijective_comp ((QCat.mapHomotopyCategoryNatTrans β₂).app (.mk p)) fun z ↦ ?_
    obtain ⟨x, rfl⟩ : ∃ x : B' _⦋0⦌, z = HomotopyCategory.mk x := ⟨z.as.as, rfl⟩
    let isoA := HomotopyCategory.homMk
      (edgeFixSecond T (L_B.app (op ⦋0⦌) x) (mParamEdgeA T sE))
    have hIsoA : IsIso isoA := by
      have hp := app_congr hL_p (op ⦋1⦌) (yonedaEquiv (𝟙 Δ[1]), (A.op ⊗ C).σ 0 p)
      exact isIso_edgeFixSecond_of_degenerate' sE a (congrArg Prod.fst hp) (L_B.app (op ⦋0⦌) x)
    let isoC := HomotopyCategory.homMk (Edge.mk (X := C)
      (x₀ := ((MParam T).δ 1 sE).c) (x₁ := ((MParam T).δ 0 sE).c) sE.c rfl rfl)
    have hIsoC : IsIso isoC := by
      have hp := app_congr hL_p (op ⦋1⦌) (yonedaEquiv (𝟙 Δ[1]), (A.op ⊗ C).σ 0 p)
      exact isIso_edgeC_of_degenerate' c _ (congrArg Prod.snd hp)
    let v' : (MParam T') _⦋0⦌ := s'.app (op ⦋0⦌) p
    let v : (MParam T) _⦋0⦌ := s.app (op ⦋0⦌) p
    let e0 : HomotopyCategory.mk (T'.app (op ⦋0⦌) (A.opObjEquiv v'.a, x)) ≅
        HomotopyCategory.mk (T.app (op ⦋0⦌)
          (A.opObjEquiv ((MParam T).δ 1 sE).a, L_B.app (op ⦋0⦌) x)) :=
      eqToIso (congrArg HomotopyCategory.mk
        ((congrArg (T.app (op ⦋0⦌)) (tensorHom_id_app_apply L_B (A.opObjEquiv v'.a) x)).trans
          (congrArg (fun w : (MParam T) _⦋0⦌ ↦
            T.app (op ⦋0⦌) (A.opObjEquiv w.a, L_B.app (op ⦋0⦌) x)) hv0.symm)))
    let e1 : HomotopyCategory.mk (T.app (op ⦋0⦌) (A.opObjEquiv v.a, L_B.app (op ⦋0⦌) x)) ≅
        HomotopyCategory.mk (T.app (op ⦋0⦌)
          (A.opObjEquiv ((MParam T).δ 0 sE).a, L_B.app (op ⦋0⦌) x)) :=
      eqToIso (congrArg (fun w : (MParam T) _⦋0⦌ ↦
        HomotopyCategory.mk (T.app (op ⦋0⦌) (A.opObjEquiv w.a, L_B.app (op ⦋0⦌) x))) hv1.symm)
    let eC0 : HomotopyCategory.mk ((MParam T).δ 1 sE).c ≅ HomotopyCategory.mk v'.c :=
      eqToIso (congrArg (fun w : (MParam T) _⦋0⦌ ↦ HomotopyCategory.mk w.c) hv0)
    let eC1 : HomotopyCategory.mk ((MParam T).δ 0 sE).c ≅ HomotopyCategory.mk v.c :=
      eqToIso (congrArg (fun w : (MParam T) _⦋0⦌ ↦ HomotopyCategory.mk w.c) hv1)
    have hphi_eq : ∀ u : HomotopyCategory.mk x ⟶ HomotopyCategory.mk v'.b,
        mParamPhi T v (L_B.app (op ⦋0⦌) x)
          ((adj_ho.homEquiv (HomotopyCategory.mk x) (HomotopyCategory.mk v.b)).symm
            (u ≫ (QCat.mapHomotopyCategoryNatTrans β₂).app (.mk p))) =
          e1.hom ≫ isoA ≫ e0.inv ≫ mParamPhi T' v' x u ≫ eC0.inv ≫ isoC ≫ eC1.hom := by
      intro u
      have hmate : (adj_ho.homEquiv (HomotopyCategory.mk x) (HomotopyCategory.mk v.b)).symm
            (u ≫ (QCat.mapHomotopyCategoryNatTrans β₂).app (.mk p)) =
          (mapHomotopyCategory L_B).map u ≫
            HomotopyCategory.homMk (homotopyEvalEdge H_α hα0 hα1 p) := by
        have hstep1 : u ≫ (QCat.mapHomotopyCategoryNatTrans β₂).app (.mk p) =
            u ≫ adj_ho.homEquiv (HomotopyCategory.mk v'.b) (HomotopyCategory.mk v.b)
              (HomotopyCategory.homMk (homotopyEvalEdge H_α hα0 hα1 p)) :=
          congrArg (u ≫ ·) <| hβ_app.trans <|
            (congrArg (adj_ho.unit.app _ ≫ ·)
              (congrArg (mapHomotopyCategory R_B).map hα_app)).trans
              (adj_ho.homEquiv_unit (HomotopyCategory.mk v'.b) (HomotopyCategory.mk v.b)
                (HomotopyCategory.homMk (homotopyEvalEdge H_α hα0 hα1 p))).symm
        exact (congrArg (adj_ho.homEquiv (HomotopyCategory.mk x) (HomotopyCategory.mk v.b)).symm
            hstep1).trans <|
          (adj_ho.homEquiv_naturality_left_symm u _).trans
            (congrArg ((mapHomotopyCategory L_B).map u ≫ ·) (Equiv.symm_apply_apply _ _))
      have hsq := mParamPhi_comp_of_edge T sE (L_B.app (op ⦋0⦌) x)
        ((mapHomotopyCategory L_B).map u ≫
          eqToHom (congrArg (fun w : (MParam T) _⦋0⦌ ↦ HomotopyCategory.mk w.b) hv0.symm))
      dsimp only at hsq
      have hL : mParamPhi T v (L_B.app (op ⦋0⦌) x)
          ((mapHomotopyCategory L_B).map u ≫
            eqToHom (congrArg (fun w : (MParam T) _⦋0⦌ ↦ HomotopyCategory.mk w.b) hv0.symm) ≫
            HomotopyCategory.homMk eB ≫
            eqToHom (congrArg (fun w : (MParam T) _⦋0⦌ ↦ HomotopyCategory.mk w.b) hv1)) =
          e1.hom ≫ mParamPhi T ((MParam T).δ 0 sE) (L_B.app (op ⦋0⦌) x)
            (((mapHomotopyCategory L_B).map u ≫
              eqToHom (congrArg (fun w : (MParam T) _⦋0⦌ ↦ HomotopyCategory.mk w.b) hv0.symm)) ≫
              HomotopyCategory.homMk eB) ≫ eC1.hom := by
        have hgen : ∀ (w₁ w₂ : (MParam T) _⦋0⦌) (hw : w₁ = w₂)
            (k : HomotopyCategory.mk (L_B.app (op ⦋0⦌) x) ⟶ HomotopyCategory.mk w₁.b),
            mParamPhi T w₂ (L_B.app (op ⦋0⦌) x)
              (k ≫ eqToHom (congrArg (fun w : (MParam T) _⦋0⦌ ↦ HomotopyCategory.mk w.b) hw)) =
            (eqToIso (congrArg (fun w : (MParam T) _⦋0⦌ ↦
              HomotopyCategory.mk (T.app (op ⦋0⦌) (A.opObjEquiv w.a, L_B.app (op ⦋0⦌) x)))
              hw.symm)).hom ≫
            mParamPhi T w₁ (L_B.app (op ⦋0⦌) x) k ≫
            (eqToIso (congrArg (fun w : (MParam T) _⦋0⦌ ↦ HomotopyCategory.mk w.c) hw)).hom := by
          rintro _ _ rfl k
          simp only [eqToIso_refl, Iso.refl_hom, eqToHom_refl, Category.id_comp, Category.comp_id]
        exact (congrArg (mParamPhi T v (L_B.app (op ⦋0⦌) x))
          ((Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm)).trans
          (hgen ((MParam T).δ 0 sE) v hv1 _)
      have hR : mParamPhi T ((MParam T).δ 1 sE) (L_B.app (op ⦋0⦌) x)
          ((mapHomotopyCategory L_B).map u ≫
            eqToHom (congrArg (fun w : (MParam T) _⦋0⦌ ↦ HomotopyCategory.mk w.b) hv0.symm)) =
          e0.inv ≫ mParamPhi T' v' x u ≫ eC0.inv := by
        have hgen : ∀ (w : (MParam T) _⦋0⦌)
            (hw : w = (mParamPushRight L_B T).app (op ⦋0⦌) v'),
            mParamPhi T w (L_B.app (op ⦋0⦌) x)
              ((mapHomotopyCategory L_B).map u ≫
                eqToHom (congrArg (fun z : (MParam T) _⦋0⦌ ↦ HomotopyCategory.mk z.b) hw.symm)) =
            (eqToIso (congrArg HomotopyCategory.mk
              ((congrArg (T.app (op ⦋0⦌)) (tensorHom_id_app_apply L_B (A.opObjEquiv v'.a) x)).trans
                (congrArg (fun z : (MParam T) _⦋0⦌ ↦
                  T.app (op ⦋0⦌) (A.opObjEquiv z.a, L_B.app (op ⦋0⦌) x)) hw.symm)))).inv ≫
              mParamPhi T' v' x u ≫
              (eqToIso (congrArg (fun z : (MParam T) _⦋0⦌ ↦
                HomotopyCategory.mk z.c) hw)).inv := by
          rintro _ rfl
          simp only [eqToIso_refl, Iso.refl_inv]
          refine (congrArg (mParamPhi T ((mParamPushRight L_B T).app (op ⦋0⦌) v')
            (L_B.app (op ⦋0⦌) x)) ((congrArg (_ ≫ ·) (eqToHom_self_id _)).trans
              (Category.comp_id _))).trans ?_
          exact (eqToIso_inv_comp_eq_of_hom_comp (mParamPhi_mParamPushRight L_B T v' x u)).trans
            (congrArg (_ ≫ ·) (Category.comp_id _).symm)
        exact hgen ((MParam T).δ 1 sE) hv0
      refine (congrArg (mParamPhi T v (L_B.app (op ⦋0⦌) x))
        (hmate.trans (congrArg ((mapHomotopyCategory L_B).map u ≫ ·) hα_eq))).trans ?_
      refine hL.trans ?_
      refine (congrArg (fun k ↦ e1.hom ≫ k ≫ eC1.hom)
        (hsq.trans (congrArg (fun m ↦ isoA ≫ m ≫ isoC) hR))).trans ?_
      exact assoc_mParam_precomp e1.hom isoA e0.inv (mParamPhi T' v' x u) eC0.inv isoC eC1.hom
    have hcomp_eq : (mParamPhi T v (L_B.app (op ⦋0⦌) x)) ∘
        ((adj_ho.homEquiv (HomotopyCategory.mk x) (HomotopyCategory.mk v.b)).symm) ∘
        (· ≫ (QCat.mapHomotopyCategoryNatTrans β₂).app (.mk p)) =
        (fun m ↦ e1.hom ≫ isoA ≫ e0.inv ≫ m ≫ eC0.inv ≫ isoC ≫ eC1.hom) ∘
          (mParamPhi T' v' x) := by
      funext u; exact hphi_eq u
    have hbij_rhs : Function.Bijective
        ((fun m ↦ e1.hom ≫ isoA ≫ e0.inv ≫ m ≫ eC0.inv ≫ isoC ≫ eC1.hom) ∘
          (mParamPhi T' v' x)) := by
      refine Function.Bijective.comp ?_
        (mParam_terminalSection_counit_bijective s' hs'_p hs'_term a c x)
      exact (bijective_comp_right_of_isIso e1.hom).comp <|
        (bijective_comp_right_of_isIso isoA).comp <|
        (bijective_comp_right_of_isIso e0.inv).comp <|
        (bijective_comp_left_of_isIso (eC0.inv ≫ isoC ≫ eC1.hom))
    have hcomp_bij : Function.Bijective
        ((mParamPhi T v (L_B.app (op ⦋0⦌) x)) ∘
          ((adj_ho.homEquiv (HomotopyCategory.mk x) (HomotopyCategory.mk v.b)).symm) ∘
          (· ≫ (QCat.mapHomotopyCategoryNatTrans β₂).app (.mk p))) :=
      hcomp_eq ▸ hbij_rhs
    have hbij_outer : Function.Bijective
        ((mParamPhi T v (L_B.app (op ⦋0⦌) x)) ∘
          (adj_ho.homEquiv (HomotopyCategory.mk x) (HomotopyCategory.mk v.b)).symm) :=
      (mParam_terminalSection_counit_bijective s hs_p hs_term a c (L_B.app (op ⦋0⦌) x)).comp
        (adj_ho.homEquiv (HomotopyCategory.mk x) (HomotopyCategory.mk v.b)).symm.bijective
    exact ⟨fun u₁ u₂ hu ↦ hcomp_bij.1
        (congrArg (mParamPhi T v (L_B.app (op ⦋0⦌) x))
          (congrArg (adj_ho.homEquiv (HomotopyCategory.mk x) (HomotopyCategory.mk v.b)).symm hu)),
      fun w ↦ by
        obtain ⟨u, hu⟩ := hcomp_bij.2
          (mParamPhi T v (L_B.app (op ⦋0⦌) x)
            ((adj_ho.homEquiv (HomotopyCategory.mk x) (HomotopyCategory.mk v.b)).symm w))
        exact ⟨u, hbij_outer.1 hu⟩⟩
  exact (areNaturallyEquivalent_iff_nonempty_qcatIso (s' ≫ bParam T') ((s ≫ bParam T) ≫ R_B)).2
    ⟨@asIso _ _ _ _ β₂ hβ_iso⟩

/-! ### 2. Step D: Postcomposition by a left adjoint -/

/-- Push a simplex of `MParam T` forward along `L_C : C ⟶ C'` to `MParam (T ≫ L_C)`. -/
@[expose] def mParamPushPost {A B C C' : SSet.{u}} (L_C : C ⟶ C') (T : A ⊗ B ⟶ C) :
    MParam T ⟶ MParam (T ≫ L_C) where
  app m := TypeCat.ofHom fun u ↦
    { a := u.a
      b := u.b
      c := L_C.app m u.c
      h := u.h ≫ L_C
      left_eq := by rw [← Category.assoc, u.left_eq, Category.assoc]
      right_eq := by
        rw [← Category.assoc, u.right_eq, Category.assoc]
        congr 1
        rcases m with ⟨m⟩
        induction m using SimplexCategory.rec with | _ n
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply] }
  naturality m n φ := by
    refine ConcreteCategory.hom_ext _ _ fun u ↦ ?_
    refine MParamSimplex.ext rfl rfl ?_ ?_
    · exact nat_congr L_C φ u.c
    · exact Category.assoc _ _ _

@[simp]
lemma mParamPushPost_comp_pParam {A B C C' : SSet.{u}} (L_C : C ⟶ C') (T : A ⊗ B ⟶ C) :
    mParamPushPost L_C T ≫ pParam (T ≫ L_C) = pParam T ≫ (𝟙 A.op ⊗ₘ L_C) := by
  refine NatTrans.ext (funext fun ⟨⟨d⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun u ↦ ?_)
  exact (tensorHom_id_app_apply L_C u.a u.c).symm

@[simp]
lemma mParamPushPost_comp_bParam {A B C C' : SSet.{u}} (L_C : C ⟶ C') (T : A ⊗ B ⟶ C) :
    mParamPushPost L_C T ≫ bParam (T ≫ L_C) = bParam T := rfl

private lemma mapFixFirst_postcomp {A B C C' : SSet.{u}}
    (L_C : C ⟶ C') (T : A ⊗ B ⟶ C) (a : A _⦋0⦌) {x y : B _⦋0⦌}
    (u : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
    mapFixFirst (T ≫ L_C) a u = (mapHomotopyCategory L_C).map (mapFixFirst T a u) := by
  have h : ∀ {p q : B.HomotopyCategory} (m : p ⟶ q),
      mapFixFirst (T ≫ L_C) a (m : HomotopyCategory.mk p.as.as ⟶ HomotopyCategory.mk q.as.as) =
        (mapHomotopyCategory L_C).map
          (mapFixFirst T a (m : HomotopyCategory.mk p.as.as ⟶ HomotopyCategory.mk q.as.as)) := by
    intro p q m
    induction m using HomotopyCategory.hom_rec with
    | homMk eB =>
      exact (mapFixFirst_homMk (T ≫ L_C) a eB).trans <|
        (congrArg HomotopyCategory.homMk (Edge.ext rfl)).trans <|
        (mapHomotopyCategory_map_homMk L_C (edgeFixFirst T a eB)).symm.trans
          (congrArg (mapHomotopyCategory L_C).map (mapFixFirst_homMk T a eB).symm)
    | comp f g hf hg =>
      exact (mapFixFirst_comp (T ≫ L_C) a f g).trans <|
        (congrArg₂ (· ≫ ·) hf hg).trans <|
        (Functor.map_comp (mapHomotopyCategory L_C) _ _).symm.trans
          (congrArg (mapHomotopyCategory L_C).map (mapFixFirst_comp T a f g).symm)
  exact h u

private lemma mParamPhi_mParamPushPost {A B C C' : SSet.{u}}
    (L_C : C ⟶ C') (T : A ⊗ B ⟶ C) (v : (MParam T) _⦋0⦌)
    (x : B _⦋0⦌) (u : HomotopyCategory.mk x ⟶ HomotopyCategory.mk v.b) :
    mParamPhi (T ≫ L_C) ((mParamPushPost L_C T).app (op ⦋0⦌) v) x u =
      (mapHomotopyCategory L_C).map (mParamPhi T v x u) := by
  exact (mParamPhi_def _ _ _ _).trans <|
    (congrArg₂ (· ≫ ·) (mapFixFirst_postcomp L_C T (A.opObjEquiv v.a) u)
      ((congrArg HomotopyCategory.homMk (Edge.ext rfl)).trans
        (mapHomotopyCategory_map_homMk L_C _).symm)).trans <|
    (Functor.map_comp (mapHomotopyCategory L_C) _ _).symm.trans
      (congrArg (mapHomotopyCategory L_C).map (mParamPhi_def _ _ _ _).symm)

/-- **Step D**: postcomposing `T : A ⊗ B ⟶ C` by a left adjoint `L_C : C ⟶ C'` (`L_C ⊣ R_C`)
precomposes the parametrized right adjoint by `𝟙 A.op ⊗ₘ R_C`. -/
theorem mParam_postcomp {A B C C' : SSet.{u}}
    [Quasicategory B] [Quasicategory C] [Quasicategory C']
    (T : A ⊗ B ⟶ C) {L_C : C ⟶ C'} {R_C : C' ⟶ C}
    (adj_C : IsInfinityAdjunction L_C R_C)
    (s : A.op ⊗ C ⟶ MParam T) (hs_p : s ≫ pParam T = 𝟙 (A.op ⊗ C))
    (hs_term : ∀ (a : A.op _⦋0⦌) (c : C _⦋0⦌),
      IsTerminalMParamVertex T (s.app (op ⦋0⦌) (a, c)))
    (s'' : A.op ⊗ C' ⟶ MParam (T ≫ L_C))
    (hs''_p : s'' ≫ pParam (T ≫ L_C) = 𝟙 (A.op ⊗ C'))
    (hs''_term : ∀ (a : A.op _⦋0⦌) (c' : C' _⦋0⦌),
      IsTerminalMParamVertex (T ≫ L_C) (s''.app (op ⦋0⦌) (a, c'))) :
    AreNaturallyEquivalent ((𝟙 A.op ⊗ₘ R_C) ≫ s ≫ bParam T) (s'' ≫ bParam (T ≫ L_C)) := by
  obtain ⟨adj⟩ := (isInfinityAdjunction_iff L_C R_C).1 adj_C
  let Cq : QCat.{u} := ⟨C, inferInstance⟩
  let Cq' : QCat.{u} := ⟨C', inferInstance⟩
  let lC : Cq ⟶ Cq' := ObjectProperty.homMk L_C
  let rC : Cq' ⟶ Cq := ObjectProperty.homMk R_C
  let adj_ho := QCat.mapHomotopyCategoryAdjunction adj
  let β_base : HomotopyCategory.mk ((ihomObj₀Equiv C' C').symm (R_C ≫ L_C)) ⟶
      HomotopyCategory.mk ((ihomObj₀Equiv C' C').symm (𝟙 C')) :=
    eqToHom (catEnrichedOrdinary_homEquiv_eq (rC ≫ lC)).symm ≫ adj.counit.base ≫
      eqToHom (catEnrichedOrdinary_homEquiv_eq (𝟙 Cq'))
  obtain ⟨e_ε, he_ε⟩ := homotopyCategory_homMk_surjective β_base
  let H_ε : C' ⊗ Δ[1] ⟶ C' := ihomObjEquiv C' C' e_ε.edge
  have hε0 : lift (𝟙 C') (const (stdSimplex.obj₀Equiv.symm 0)) ≫ H_ε = R_C ≫ L_C := by
    rw [← cancel_epi (fst C' Δ[0]), ← Category.assoc, ← whiskerLeft_stdSimplex_map_δ_one'']
    have hm := ihomObjEquiv_map (K := C') (X := C') (SimplexCategory.δ (1 : Fin 2)) e_ε.edge
    change C' ◁ SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ H_ε = _
    rw [← hm]
    change ihomObjEquiv C' C' (((ihom C').obj C').δ 1 e_ε.edge) = _
    rw [e_ε.src_eq, ihomObjEquiv_ihomObj₀Equiv_symm]
  have hε1 : lift (𝟙 C') (const (stdSimplex.obj₀Equiv.symm 1)) ≫ H_ε = 𝟙 C' := by
    rw [← cancel_epi (fst C' Δ[0]), ← Category.assoc, ← whiskerLeft_stdSimplex_map_δ_zero'']
    have hm := ihomObjEquiv_map (K := C') (X := C') (SimplexCategory.δ (0 : Fin 2)) e_ε.edge
    change C' ◁ SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ H_ε = _
    rw [← hm]
    change ihomObjEquiv C' C' (((ihom C').obj C').δ 0 e_ε.edge) = _
    rw [e_ε.tgt_eq, ihomObjEquiv_ihomObj₀Equiv_symm]
  have hqε : qcatHom₂OfEdge (f := rC ≫ lC) (g := 𝟙 Cq') e_ε = adj.counit := by
    apply CatEnrichedOrdinary.Hom.ext
    refine (qcatHom₂OfEdge_base (f := rC ≫ lC) (g := 𝟙 Cq') e_ε).trans ?_
    exact (congrArg (fun m ↦ eqToHom _ ≫ m ≫ eqToHom _) he_ε).trans
      (eqToHom_conj_cancel (catEnrichedOrdinary_homEquiv_eq (rC ≫ lC))
        (catEnrichedOrdinary_homEquiv_eq (𝟙 Cq')).symm adj.counit.base)
  have hcounit_eq : ∀ c' : C' _⦋0⦌,
      HomotopyCategory.homMk (homotopyEvalEdge H_ε hε0 hε1 c') =
        adj_ho.counit.app (.mk c') := fun c' ↦ by
    have h1 := mapHomotopyCategoryNatTrans_qcatHom₂OfEdge_app
      (f := rC ≫ lC) (g := 𝟙 Cq') e_ε c'
    have hedge : (e_ε.map (evalAt c' C')).edge = (homotopyEvalEdge H_ε hε0 hε1 c').edge :=
      (evalAt_app_one c' e_ε.edge).trans (homotopyEvalEdge_edge H_ε hε0 hε1 c').symm
    have h2 := homMk_conj_eq_homMk_of_edge_eq (e_ε.map (evalAt c' C'))
      (homotopyEvalEdge H_ε hε0 hε1 c')
      (congrArg HomotopyCategory.mk (evalAt_app_zero_ihomObj₀Equiv_symm c' (R_C ≫ L_C)).symm)
      (congrArg HomotopyCategory.mk (evalAt_app_zero_ihomObj₀Equiv_symm c' (𝟙 C')))
      hedge
    exact h2.symm.trans (h1.symm.trans
      ((congrArg (fun α ↦ (QCat.mapHomotopyCategoryNatTrans α).app (.mk c')) hqε).trans
        (mapHomotopyCategoryAdjunction_counit_app_eq_natTrans' adj c').symm))
  let s₀ : A.op ⊗ C' ⟶ MParam (T ≫ L_C) := (𝟙 A.op ⊗ₘ R_C) ≫ s ≫ mParamPushPost L_C T
  have hs₀_p : s₀ ≫ pParam (T ≫ L_C) = 𝟙 A.op ⊗ₘ (R_C ≫ L_C) := by
    rw [Category.assoc, Category.assoc, mParamPushPost_comp_pParam, ← Category.assoc s,
      hs_p, Category.id_comp]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, tensorHom_fst, Category.comp_id]
    · rw [Category.assoc, tensorHom_snd, ← Category.assoc, tensorHom_snd, Category.assoc,
        tensorHom_snd]
  have hs₀_b : s₀ ≫ bParam (T ≫ L_C) = (𝟙 A.op ⊗ₘ R_C) ≫ s ≫ bParam T := by
    rw [Category.assoc, Category.assoc, mParamPushPost_comp_bParam]
  let base : (Δ[1] : SSet.{u}) ⊗ (A.op ⊗ C') ⟶ A.op ⊗ C' :=
    lift (snd Δ[1] (A.op ⊗ C') ≫ fst A.op C')
      (lift (snd Δ[1] (A.op ⊗ C') ≫ snd A.op C') (fst Δ[1] (A.op ⊗ C')) ≫ H_ε)
  have hcomm : boundaryOneProdDesc s₀ s'' ≫ pParam (T ≫ L_C) =
      (∂Δ[1].ι ▷ (A.op ⊗ C')) ≫ base := by
    refine boundaryOne_prod_hom_ext ?_ ?_
    · rw [← Category.assoc, lift_const_boundaryOneProdDesc_zero, hs₀_p,
        ← Category.assoc, lift_const_boundary_comp_whisker']
      apply CartesianMonoidalCategory.hom_ext
      · simp [base]
      · simp only [base, Category.assoc, tensorHom_snd, lift_snd]
        have h1 : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (A.op ⊗ C')) ≫
            lift (snd Δ[1] (A.op ⊗ C') ≫ snd A.op C') (fst Δ[1] (A.op ⊗ C')) =
            snd A.op C' ≫ lift (𝟙 C') (const (stdSimplex.obj₀Equiv.symm 0)) :=
          CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [comp_const])
        rw [← Category.assoc _ _ H_ε, h1, Category.assoc, hε0]
    · rw [← Category.assoc, lift_const_boundaryOneProdDesc_one, hs''_p,
        ← Category.assoc, lift_const_boundary_comp_whisker']
      apply CartesianMonoidalCategory.hom_ext
      · simp [base]
      · simp only [base, Category.assoc, lift_snd]
        have h1 : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (A.op ⊗ C')) ≫
            lift (snd Δ[1] (A.op ⊗ C') ≫ snd A.op C') (fst Δ[1] (A.op ⊗ C')) =
            snd A.op C' ≫ lift (𝟙 C') (const (stdSimplex.obj₀Equiv.symm 1)) :=
          CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [comp_const])
        rw [← Category.assoc _ _ H_ε, h1, Category.assoc, hε1, Category.comp_id, Category.id_comp]
  have hterm_b : ∀ p : (A.op ⊗ C') _⦋0⦌, IsTerminalMParamVertex (T ≫ L_C)
      ((boundaryOneProdDesc s₀ s'').app (op ⦋0⦌)
        (boundary.vertex 0 (Fin.last 1), p)) := by
    rintro ⟨a, c'⟩
    have hv : (boundaryOneProdDesc s₀ s'').app (op ⦋0⦌)
        (boundary.vertex 0 (Fin.last 1), (a, c')) = s''.app (op ⦋0⦌) (a, c') := by
      have h1 := app_congr (lift_const_boundaryOneProdDesc_one s₀ s'') (op ⦋0⦌) (a, c')
      have h0 : (const (X := A.op ⊗ C') (boundary.vertex 0 1)).app (op ⦋0⦌) (a, c') =
          boundary.vertex 0 (Fin.last 1) :=
        const_app_zero_apply (X := A.op ⊗ C') _ (a, c')
      change (boundaryOneProdDesc s₀ s'').app (op ⦋0⦌)
        ((const (X := A.op ⊗ C') (boundary.vertex 0 1)).app (op ⦋0⦌) (a, c'), (a, c')) = _ at h1
      rw [h0] at h1; exact h1
    rw [hv]; exact hs''_term a c'
  obtain ⟨L, hL_bd, hL_p⟩ := skeletal_terminal_lift_boundary_prod (pParam (T ≫ L_C))
    (IsTerminalMParamVertex (T ≫ L_C))
    (fun m σ₀ τ hp ht ↦ mParam_terminal_fill (T ≫ L_C) m σ₀ τ hp ht)
    0 base (boundaryOneProdDesc s₀ s'') hcomm hterm_b
  have hL0 : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (A.op ⊗ C')) ≫ L = s₀ := by
    rw [← lift_const_boundary_comp_whisker' (A.op ⊗ C') 0, Category.assoc, hL_bd,
      lift_const_boundaryOneProdDesc_zero]
  have hL1 : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (A.op ⊗ C')) ≫ L = s'' := by
    rw [← lift_const_boundary_comp_whisker' (A.op ⊗ C') 1, Category.assoc, hL_bd,
      lift_const_boundaryOneProdDesc_one]
  let H : (A.op ⊗ C') ⊗ Δ[1] ⟶ B := (β_ (A.op ⊗ C') Δ[1]).hom ≫ L ≫ bParam (T ≫ L_C)
  have hH0 : lift (𝟙 (A.op ⊗ C')) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ H =
      (𝟙 A.op ⊗ₘ R_C) ≫ s ≫ bParam T := by
    rw [← Category.assoc, lift_braiding_hom, ← Category.assoc, hL0, hs₀_b]
  have hH1 : lift (𝟙 (A.op ⊗ C')) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ H =
      s'' ≫ bParam (T ≫ L_C) := by
    rw [← Category.assoc, lift_braiding_hom, ← Category.assoc, hL1]
  refine areNaturallyEquivalent_of_homotopy H hH0 hH1 fun ⟨a, c'⟩ ↦ ?_
  let p : (A.op ⊗ C') _⦋0⦌ := (a, c')
  let sE : (MParam (T ≫ L_C)) _⦋1⦌ :=
    L.app (op ⦋1⦌) (yonedaEquiv (𝟙 Δ[1]), (A.op ⊗ C').σ 0 p)
  let eB : B.Edge ((MParam (T ≫ L_C)).δ 1 sE).b ((MParam (T ≫ L_C)).δ 0 sE).b :=
    Edge.mk sE.b rfl rfl
  have hedgeB : (homotopyEvalEdge H hH0 hH1 p).edge = eB.edge := by
    rw [homotopyEvalEdge_edge]
    have hsw : (β_ (A.op ⊗ C') Δ[1]).hom.app (op ⦋1⦌)
        ((A.op ⊗ C').σ 0 p, yonedaEquiv (𝟙 Δ[1])) =
        (yonedaEquiv (𝟙 Δ[1]), (A.op ⊗ C').σ 0 p) := by
      have h' : (β_ (A.op ⊗ C') Δ[1]).hom =
          lift (snd (A.op ⊗ C') Δ[1]) (fst (A.op ⊗ C') Δ[1]) :=
        CartesianMonoidalCategory.hom_ext _ _
          (by rw [braiding_hom_fst, lift_fst]) (by rw [braiding_hom_snd, lift_snd])
      exact app_congr h' (op ⦋1⦌) ((A.op ⊗ C').σ 0 p, yonedaEquiv (𝟙 Δ[1]))
    change (bParam (T ≫ L_C)).app (op ⦋1⦌)
      (L.app (op ⦋1⦌) ((β_ (A.op ⊗ C') Δ[1]).hom.app (op ⦋1⦌)
        ((A.op ⊗ C').σ 0 p, yonedaEquiv (𝟙 Δ[1])))) = sE.b
    rw [hsw]; rfl
  have hv0 : (MParam (T ≫ L_C)).δ 1 sE =
      (mParamPushPost L_C T).app (op ⦋0⦌) (s.app (op ⦋0⦌) (a, R_C.app (op ⦋0⦌) c')) := by
    rw [delta_one_lift_eq' L p, hL0]
    change (mParamPushPost L_C T).app (op ⦋0⦌)
      (s.app (op ⦋0⦌) ((𝟙 A.op ⊗ₘ R_C).app (op ⦋0⦌) (a, c'))) = _
    rw [tensorHom_id_app_apply]
  have hv1 : (MParam (T ≫ L_C)).δ 0 sE = s''.app (op ⦋0⦌) (a, c') := by
    rw [delta_zero_lift_eq' L p, hL1]
  have hp_base := app_congr hL_p (op ⦋1⦌)
    (yonedaEquiv (𝟙 Δ[1]), (A.op ⊗ C').σ 0 p)
  have hba : sE.a = A.op.σ 0 a := congrArg Prod.fst hp_base
  have hbc : sE.c = (homotopyEvalEdge H_ε hε0 hε1 c').edge := by
    have h1 := congrArg Prod.snd hp_base
    rw [homotopyEvalEdge_edge]
    exact h1
  have hiso_eB : IsIso (HomotopyCategory.homMk eB) := by
    refine isIso_of_bijective_comp (HomotopyCategory.homMk eB) fun z ↦ ?_
    obtain ⟨x, rfl⟩ : ∃ x : B _⦋0⦌, z = HomotopyCategory.mk x := ⟨z.as.as, rfl⟩
    let v : (MParam T) _⦋0⦌ := s.app (op ⦋0⦌) (a, R_C.app (op ⦋0⦌) c')
    have hvc : v.c = R_C.app (op ⦋0⦌) c' :=
      congrArg Prod.snd (app_congr hs_p (op ⦋0⦌) (a, R_C.app (op ⦋0⦌) c'))
    let isoA := HomotopyCategory.homMk (edgeFixSecond (T ≫ L_C) x (mParamEdgeA (T ≫ L_C) sE))
    have hIsoA : IsIso isoA := isIso_edgeFixSecond_of_degenerate' sE a hba x
    let eB0 : HomotopyCategory.mk ((MParam (T ≫ L_C)).δ 1 sE).b ≅
        HomotopyCategory.mk v.b :=
      eqToIso (congrArg (fun w : (MParam (T ≫ L_C)) _⦋0⦌ ↦ HomotopyCategory.mk w.b) hv0)
    let eT0 : HomotopyCategory.mk ((T ≫ L_C).app (op ⦋0⦌)
          (A.opObjEquiv ((MParam (T ≫ L_C)).δ 1 sE).a, x)) ≅
        HomotopyCategory.mk ((T ≫ L_C).app (op ⦋0⦌) (A.opObjEquiv v.a, x)) :=
      eqToIso (congrArg (fun w : (MParam (T ≫ L_C)) _⦋0⦌ ↦
        HomotopyCategory.mk ((T ≫ L_C).app (op ⦋0⦌) (A.opObjEquiv w.a, x))) hv0)
    let eC'1 : HomotopyCategory.mk c' ≅ HomotopyCategory.mk ((MParam (T ≫ L_C)).δ 0 sE).c :=
      eqToIso (congrArg HomotopyCategory.mk
        ((congrArg Prod.snd (app_congr hs''_p (op ⦋0⦌) (a, c'))).symm.trans
          (congrArg MParamSimplex.c hv1.symm)))
    let eC0 : HomotopyCategory.mk ((MParam (T ≫ L_C)).δ 1 sE).c ≅
        HomotopyCategory.mk (L_C.app (op ⦋0⦌) v.c) :=
      eqToIso (congrArg (fun w : (MParam (T ≫ L_C)) _⦋0⦌ ↦ HomotopyCategory.mk w.c) hv0)
    let eVC : HomotopyCategory.mk v.c ≅ HomotopyCategory.mk (R_C.app (op ⦋0⦌) c') :=
      eqToIso (congrArg HomotopyCategory.mk hvc)
    have hedgeC : HomotopyCategory.homMk (Edge.mk (X := C')
        (x₀ := ((MParam (T ≫ L_C)).δ 1 sE).c) (x₁ := ((MParam (T ≫ L_C)).δ 0 sE).c)
        sE.c rfl rfl) =
        eC0.hom ≫ (mapHomotopyCategory L_C).map eVC.hom ≫
          adj_ho.counit.app (.mk c') ≫ eC'1.hom := by
      have hm : (mapHomotopyCategory L_C).map eVC.hom =
          eqToHom (congrArg (fun y ↦ HomotopyCategory.mk (L_C.app (op ⦋0⦌) y)) hvc) := by
        have hgen : ∀ (c₁ c₂ : C _⦋0⦌) (h : c₁ = c₂),
            (mapHomotopyCategory L_C).map (eqToIso (congrArg HomotopyCategory.mk h)).hom =
              eqToHom (congrArg (fun y ↦ HomotopyCategory.mk (L_C.app (op ⦋0⦌) y)) h) := by
          rintro _ _ rfl; simp
        exact hgen _ _ hvc
      rw [← hcounit_eq c', hm]
      let p₁ : HomotopyCategory.mk ((MParam (T ≫ L_C)).δ 1 sE).c =
          HomotopyCategory.mk (L_C.app (op ⦋0⦌) v.c) :=
        congrArg (fun w : (MParam (T ≫ L_C)) _⦋0⦌ ↦ HomotopyCategory.mk w.c) hv0
      let p₂ : HomotopyCategory.mk (L_C.app (op ⦋0⦌) v.c) =
          HomotopyCategory.mk (L_C.app (op ⦋0⦌) (R_C.app (op ⦋0⦌) c')) :=
        congrArg (fun y ↦ HomotopyCategory.mk (L_C.app (op ⦋0⦌) y)) hvc
      let p₃ : HomotopyCategory.mk c' =
          HomotopyCategory.mk ((MParam (T ≫ L_C)).δ 0 sE).c :=
        congrArg HomotopyCategory.mk
          ((congrArg Prod.snd (app_congr hs''_p (op ⦋0⦌) (a, c'))).symm.trans
            (congrArg MParamSimplex.c hv1.symm))
      exact (homMk_conj_eq_homMk_of_edge_eq (homotopyEvalEdge H_ε hε0 hε1 c')
        (Edge.mk (X := C') (x₀ := ((MParam (T ≫ L_C)).δ 1 sE).c)
          (x₁ := ((MParam (T ≫ L_C)).δ 0 sE).c) sE.c rfl rfl)
        (p₁.trans p₂) p₃ hbc.symm).symm.trans
        (eqToHom_trans_assoc p₁ p₂ _).symm
    have hphi_eq : ∀ u : HomotopyCategory.mk x ⟶ HomotopyCategory.mk ((MParam (T ≫ L_C)).δ 1 sE).b,
        mParamPhi (T ≫ L_C) ((MParam (T ≫ L_C)).δ 0 sE) x (u ≫ HomotopyCategory.homMk eB) =
          isoA ≫ eT0.hom ≫
            (adj_ho.homEquiv (HomotopyCategory.mk (T.app (op ⦋0⦌) (A.opObjEquiv v.a, x)))
              (HomotopyCategory.mk c')).symm (mParamPhi T v x (u ≫ eB0.hom) ≫ eVC.hom) ≫
            eC'1.hom := by
      intro u
      have hsq := mParamPhi_comp_of_edge (T ≫ L_C) sE x u
      dsimp only at hsq
      have hmid : mParamPhi (T ≫ L_C) ((MParam (T ≫ L_C)).δ 1 sE) x u ≫ eC0.hom =
          eT0.hom ≫ (mapHomotopyCategory L_C).map (mParamPhi T v x (u ≫ eB0.hom)) := by
        have hgen : ∀ (w : (MParam (T ≫ L_C)) _⦋0⦌)
            (hw : w = (mParamPushPost L_C T).app (op ⦋0⦌) v)
            (u' : HomotopyCategory.mk x ⟶ HomotopyCategory.mk w.b),
            mParamPhi (T ≫ L_C) w x u' ≫
              (eqToIso (congrArg (fun z : (MParam (T ≫ L_C)) _⦋0⦌ ↦
                HomotopyCategory.mk z.c) hw)).hom =
            (eqToIso (congrArg (fun z : (MParam (T ≫ L_C)) _⦋0⦌ ↦
                HomotopyCategory.mk ((T ≫ L_C).app (op ⦋0⦌) (A.opObjEquiv z.a, x))) hw)).hom ≫
              (mapHomotopyCategory L_C).map (mParamPhi T v x (u' ≫
                (eqToIso (congrArg (fun z : (MParam (T ≫ L_C)) _⦋0⦌ ↦
                  HomotopyCategory.mk z.b) hw)).hom)) := by
          rintro _ rfl u'
          simp only [eqToIso_refl, Iso.refl_hom]
          exact (Category.comp_id _).trans <| (mParamPhi_mParamPushPost L_C T v x u').trans <|
            (congrArg (fun k ↦ (mapHomotopyCategory L_C).map (mParamPhi T v x k))
              (Category.comp_id
                (f := (u' : HomotopyCategory.mk x ⟶ HomotopyCategory.mk v.b))).symm).trans
              (Category.id_comp _).symm
        exact hgen ((MParam (T ≫ L_C)).δ 1 sE) hv0 u
      have hadj : (mapHomotopyCategory L_C).map (mParamPhi T v x (u ≫ eB0.hom) ≫ eVC.hom) ≫
          adj_ho.counit.app (.mk c') =
          (adj_ho.homEquiv (HomotopyCategory.mk (T.app (op ⦋0⦌) (A.opObjEquiv v.a, x)))
            (.mk c')).symm (mParamPhi T v x (u ≫ eB0.hom) ≫ eVC.hom) :=
        (adj_ho.homEquiv_counit (HomotopyCategory.mk (T.app (op ⦋0⦌) (A.opObjEquiv v.a, x)))
          (.mk c') (mParamPhi T v x (u ≫ eB0.hom) ≫ eVC.hom)).symm
      calc mParamPhi (T ≫ L_C) ((MParam (T ≫ L_C)).δ 0 sE) x (u ≫ HomotopyCategory.homMk eB)
          = isoA ≫ mParamPhi (T ≫ L_C) ((MParam (T ≫ L_C)).δ 1 sE) x u ≫
              HomotopyCategory.homMk (Edge.mk (X := C')
                (x₀ := ((MParam (T ≫ L_C)).δ 1 sE).c)
                (x₁ := ((MParam (T ≫ L_C)).δ 0 sE).c) sE.c rfl rfl) := hsq
        _ = isoA ≫ (mParamPhi (T ≫ L_C) ((MParam (T ≫ L_C)).δ 1 sE) x u ≫ eC0.hom) ≫
              (mapHomotopyCategory L_C).map eVC.hom ≫
                adj_ho.counit.app (.mk c') ≫ eC'1.hom :=
            congrArg (isoA ≫ ·)
              ((congrArg (mParamPhi (T ≫ L_C) ((MParam (T ≫ L_C)).δ 1 sE) x u ≫ ·)
                hedgeC).trans (Category.assoc _ _ _).symm)
        _ = isoA ≫ (eT0.hom ≫ (mapHomotopyCategory L_C).map (mParamPhi T v x (u ≫ eB0.hom))) ≫
              (mapHomotopyCategory L_C).map eVC.hom ≫
                adj_ho.counit.app (.mk c') ≫ eC'1.hom :=
            congrArg (fun k ↦ isoA ≫ k ≫ _) hmid
        _ = isoA ≫ eT0.hom ≫
              ((mapHomotopyCategory L_C).map (mParamPhi T v x (u ≫ eB0.hom) ≫ eVC.hom) ≫
                adj_ho.counit.app (.mk c')) ≫ eC'1.hom :=
            (assoc_mParam_postcomp isoA eT0.hom
              ((mapHomotopyCategory L_C).map (mParamPhi T v x (u ≫ eB0.hom)))
              ((mapHomotopyCategory L_C).map eVC.hom)
              (adj_ho.counit.app (.mk c')) eC'1.hom).trans <|
              congrArg (fun k ↦ isoA ≫ eT0.hom ≫ (k ≫ adj_ho.counit.app (.mk c')) ≫ eC'1.hom)
                (Functor.map_comp (mapHomotopyCategory L_C) _ _).symm
        _ = _ := congrArg (fun k ↦ isoA ≫ eT0.hom ≫ k ≫ eC'1.hom) hadj
    have hcomp_eq : (mParamPhi (T ≫ L_C) ((MParam (T ≫ L_C)).δ 0 sE) x) ∘
        (· ≫ HomotopyCategory.homMk eB) =
        (fun m ↦ isoA ≫ eT0.hom ≫ m ≫ eC'1.hom) ∘
          (adj_ho.homEquiv (HomotopyCategory.mk (T.app (op ⦋0⦌) (A.opObjEquiv v.a, x)))
            (HomotopyCategory.mk c')).symm ∘
          (· ≫ eVC.hom) ∘ (mParamPhi T v x) ∘ (· ≫ eB0.hom) := by
      funext u; exact hphi_eq u
    have hbij_rhs : Function.Bijective
        ((fun m ↦ isoA ≫ eT0.hom ≫ m ≫ eC'1.hom) ∘
          (adj_ho.homEquiv (HomotopyCategory.mk (T.app (op ⦋0⦌) (A.opObjEquiv v.a, x)))
            (HomotopyCategory.mk c')).symm ∘
          (· ≫ eVC.hom) ∘ (mParamPhi T v x) ∘ (· ≫ eB0.hom)) := by
      refine Function.Bijective.comp ?_
        ((adj_ho.homEquiv _ _).symm.bijective.comp
          (Function.Bijective.comp (bijective_comp_left_of_isIso eVC.hom)
            ((mParam_terminalSection_counit_bijective s hs_p hs_term a
              (R_C.app (op ⦋0⦌) c') x).comp (bijective_comp_left_of_isIso eB0.hom))))
      exact (bijective_comp_right_of_isIso isoA).comp
        ((bijective_comp_right_of_isIso eT0.hom).comp (bijective_comp_left_of_isIso eC'1.hom))
    have hcomp_bij : Function.Bijective
        ((mParamPhi (T ≫ L_C) ((MParam (T ≫ L_C)).δ 0 sE) x) ∘
          (· ≫ HomotopyCategory.homMk eB)) :=
      hcomp_eq ▸ hbij_rhs
    have hbij_1 : Function.Bijective
        (mParamPhi (T ≫ L_C) ((MParam (T ≫ L_C)).δ 0 sE) x) := by
      have hgen : ∀ (w₁ w₂ : (MParam (T ≫ L_C)) _⦋0⦌), w₁ = w₂ →
          Function.Bijective (mParamPhi (T ≫ L_C) w₂ x) →
          Function.Bijective (mParamPhi (T ≫ L_C) w₁ x) := by
        rintro _ _ rfl h; exact h
      exact hgen _ _ hv1
        (mParam_terminalSection_counit_bijective s'' hs''_p hs''_term a c' x)
    exact ⟨fun u₁ u₂ hu ↦ hcomp_bij.1
        (congrArg (mParamPhi (T ≫ L_C) ((MParam (T ≫ L_C)).δ 0 sE) x) hu),
      fun w ↦ by
        obtain ⟨u, hu⟩ := hcomp_bij.2
          (mParamPhi (T ≫ L_C) ((MParam (T ≫ L_C)).δ 0 sE) x w)
        exact ⟨u, hbij_1.1 hu⟩⟩
  exact ((Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1
    ((Edge.isEquivalence_iff_of_edge_eq hedgeB).2
      ((Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk eB).2 hiso_eB)))

/-! ### 3. Combined Hom-exchange equivalence -/

/-- **Parametrized Hom-exchange**: combining Steps A–D, any bifunctor projection formula
`((𝟙 X ⊗ₘ L_B) ≫ T₁) ≫ L_C ≃ (u ⊗ₘ 𝟙 B₂) ≫ T₂` with `L_B ⊣ R_B` and `L_C ⊣ R_C` induces the
coherent parametrized Hom-exchange equivalence
`(𝟙 X.op ⊗ₘ R_C) ≫ (s₁ ≫ bParam T₁) ≫ R_B ≃ (opFunctor.map u ⊗ₘ 𝟙 C₂) ≫ s₂ ≫ bParam T₂`. -/
theorem mParam_hom_exchange {X Y B₁ B₂ C₁ C₂ : SSet.{u}}
    [Quasicategory X] [Quasicategory B₁] [Quasicategory B₂]
    [Quasicategory C₁] [Quasicategory C₂]
    (T₁ : X ⊗ B₁ ⟶ C₁) (T₂ : Y ⊗ B₂ ⟶ C₂)
    {L_B : B₂ ⟶ B₁} {R_B : B₁ ⟶ B₂} (adj_B : IsInfinityAdjunction L_B R_B)
    {L_C : C₁ ⟶ C₂} {R_C : C₂ ⟶ C₁} (adj_C : IsInfinityAdjunction L_C R_C)
    (u : X ⟶ Y)
    (hEq : AreNaturallyEquivalent (((𝟙 X ⊗ₘ L_B) ≫ T₁) ≫ L_C) ((u ⊗ₘ 𝟙 B₂) ≫ T₂))
    (s₁ : X.op ⊗ C₁ ⟶ MParam T₁) (hs₁_p : s₁ ≫ pParam T₁ = 𝟙 (X.op ⊗ C₁))
    (hs₁_term : ∀ (a : X.op _⦋0⦌) (c : C₁ _⦋0⦌),
      IsTerminalMParamVertex T₁ (s₁.app (op ⦋0⦌) (a, c)))
    (s₂ : Y.op ⊗ C₂ ⟶ MParam T₂) (hs₂_p : s₂ ≫ pParam T₂ = 𝟙 (Y.op ⊗ C₂))
    (hs₂_term : ∀ (a : Y.op _⦋0⦌) (c : C₂ _⦋0⦌),
      IsTerminalMParamVertex T₂ (s₂.app (op ⦋0⦌) (a, c)))
    (hTerm₁' : ∀ (a : X _⦋0⦌) (c : C₁ _⦋0⦌),
      ∃ t : (PullbackSlice (lift (const a) (𝟙 B₂) ≫ ((𝟙 X ⊗ₘ L_B) ≫ T₁)) c) _⦋0⦌,
        (PullbackSlice (lift (const a) (𝟙 B₂) ≫ ((𝟙 X ⊗ₘ L_B) ≫ T₁)) c).IsTerminalVertex t)
    (hTerm₁'' : ∀ (a : X _⦋0⦌) (c : C₂ _⦋0⦌),
      ∃ t : (PullbackSlice (lift (const a) (𝟙 B₂) ≫ (((𝟙 X ⊗ₘ L_B) ≫ T₁) ≫ L_C)) c) _⦋0⦌,
        (PullbackSlice (lift (const a) (𝟙 B₂) ≫
          (((𝟙 X ⊗ₘ L_B) ≫ T₁) ≫ L_C)) c).IsTerminalVertex t) :
    AreNaturallyEquivalent
      ((𝟙 X.op ⊗ₘ R_C) ≫ (s₁ ≫ bParam T₁) ≫ R_B)
      ((opFunctor.map u ⊗ₘ 𝟙 C₂) ≫ s₂ ≫ bParam T₂) := by
  let T₁' : X ⊗ B₂ ⟶ C₁ := (𝟙 X ⊗ₘ L_B) ≫ T₁
  let T₁'' : X ⊗ B₂ ⟶ C₂ := T₁' ≫ L_C
  obtain ⟨s₁', hs₁'_p, hs₁'_term⟩ := exists_terminalSection_mParam T₁' hTerm₁'
  obtain ⟨s₁'', hs₁''_p, hs₁''_term⟩ := exists_terminalSection_mParam T₁'' hTerm₁''
  have hC : AreNaturallyEquivalent (s₁' ≫ bParam T₁') ((s₁ ≫ bParam T₁) ≫ R_B) :=
    mParam_precomp_right T₁ adj_B s₁ hs₁_p hs₁_term s₁' hs₁'_p hs₁'_term
  have hC' : AreNaturallyEquivalent
      ((𝟙 X.op ⊗ₘ R_C) ≫ s₁' ≫ bParam T₁')
      ((𝟙 X.op ⊗ₘ R_C) ≫ (s₁ ≫ bParam T₁) ≫ R_B) :=
    hC.whiskerLeft (𝟙 X.op ⊗ₘ R_C)
  have hD : AreNaturallyEquivalent
      ((𝟙 X.op ⊗ₘ R_C) ≫ s₁' ≫ bParam T₁') (s₁'' ≫ bParam T₁'') :=
    mParam_postcomp T₁' adj_C s₁' hs₁'_p hs₁'_term s₁'' hs₁''_p hs₁''_term
  let s₂_pb := mParamPullbackLeft u T₂ s₂ hs₂_p
  have hB : AreNaturallyEquivalent (s₁'' ≫ bParam T₁'')
      (s₂_pb ≫ bParam ((u ⊗ₘ 𝟙 B₂) ≫ T₂)) :=
    mParam_equiv_bifunctor hEq s₁'' hs₁''_p hs₁''_term s₂_pb
      (mParamPullbackLeft_comp_pParam u T₂ s₂ hs₂_p)
      (isTerminalMParamVertex_mParamPullbackLeft u T₂ s₂ hs₂_p hs₂_term)
  rw [mParamPullbackLeft_comp_bParam] at hB
  exact (hC'.symm.trans hD).trans hB

end ParamExchange

end SSet
