module

public import PaperLib.CategoryTheory.HigherToposAlgebra.ParamSection

import Mathlib.AlgebraicTopology.SimplicialSet.Op
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory

/-!
# Parametrized Adjoint Uniqueness, Fiber Adjunctions, and Left/Equivalence Invariance

Builds the homotopy-category Yoneda machinery for terminal sections of
`pParam T : MParam T ⟶ A.op ⊗ C`:

* **Zero-simplex bridge**: direct order inverse `qPlainToQPosetZero : QPlain 0 →o QPoset 0` giving
  `mParamVertexToMPlain` (`mPlainToMParam_mParamVertexToMPlain`,
  `isTerminalMPlainVertex_mParamVertexToMPlain`).
* **Universal Hom-set map and master naturality square**: `SSet.mParamPhi` and
  `SSet.mParamPhi_comp_of_edge`, combining `MParam.homotopyCategory_square_eq` with the
  interchange law in `A ⊗ B`.
* **Counit bijectivity**: `SSet.mParam_counit_bijective` and
  `SSet.mParam_terminalSection_counit_bijective` via `adjunctionOfTerminalSection`.
* **Fiber adjunctions and uniqueness**: `SSet.mParam_fiber_isInfinityAdjunction` and
  `SSet.mParam_terminalSection_unique`.
* **Left precomposition (Step A)**: `SSet.mParamPullbackLeft` and `SSet.mParam_precomp_left`.
* **Invariance under natural equivalence of the bifunctor (Step B)**:
  `SSet.mParam_equiv_bifunctor`.
-/

public section

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory
  CartesianMonoidalCategory

namespace SSet

section ParamEquiv

variable {A B C : SSet.{u}}

private lemma nerveMap_id_eq' {α : Type u} [Preorder α] :
    nerveMap (𝟭 α) = 𝟙 (nerve α) :=
  NatTrans.ext (funext fun ⟨⟨_⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _))

private lemma nerveMap_comp_eq' {α β γ : Type u} [Preorder α] [Preorder β] [Preorder γ]
    (F : α ⥤ β) (G : β ⥤ γ) :
    nerveMap (F ⋙ G) = nerveMap F ≫ nerveMap G :=
  NatTrans.ext (funext fun ⟨⟨_⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _))

private lemma app_congr {X Y : SSet.{u}} {f g : X ⟶ Y} (h : f = g)
    (n : SimplexCategoryᵒᵖ) (x : X.obj n) : f.app n x = g.app n x := by
  subst h; rfl

private lemma nat_congr {X Y : SSet.{u}} (f : X ⟶ Y) {m n : SimplexCategoryᵒᵖ}
    (φ : m ⟶ n) (x : X.obj m) : f.app n (X.map φ x) = Y.map φ (f.app m x) :=
  ConcreteCategory.congr_hom (f.naturality φ) x

private lemma conj_eqToHom_id {𝒞 : Type*} [Category 𝒞] {X Y : 𝒞} (h : X = Y) :
    eqToHom h ≫ 𝟙 Y ≫ eqToHom h.symm = 𝟙 X := by
  subst h; simp

private lemma conj_eqToHom_comp {𝒞 : Type*} [Category 𝒞]
    {X₁ X₂ X₃ Y₁ Y₂ Y₃ : 𝒞} (h₁ : X₁ = Y₁) (h₂ : X₂ = Y₂) (h₃ : X₃ = Y₃)
    (f : Y₁ ⟶ Y₂) (g : Y₂ ⟶ Y₃) :
    eqToHom h₁ ≫ (f ≫ g) ≫ eqToHom h₃.symm =
      (eqToHom h₁ ≫ f ≫ eqToHom h₂.symm) ≫ (eqToHom h₂ ≫ g ≫ eqToHom h₃.symm) := by
  subst h₁ h₂ h₃; simp

private lemma comp_square_trans {𝒞 : Type*} [Category 𝒞]
    {A₁ A₂ A₃ B₁ B₂ B₃ : 𝒞}
    {f₁ : A₁ ⟶ A₂} {g₁ : A₂ ⟶ A₃} {f₀ : B₁ ⟶ B₂} {g₀ : B₂ ⟶ B₃}
    {h₁ : A₁ ⟶ B₁} {h₂ : A₂ ⟶ B₂} {h₃ : A₃ ⟶ B₃}
    {fg₁ : A₁ ⟶ A₃} {fg₀ : B₁ ⟶ B₃}
    (hfg₁ : fg₁ = f₁ ≫ g₁) (hfg₀ : fg₀ = f₀ ≫ g₀)
    (hf : f₁ ≫ h₂ = h₁ ≫ f₀) (hg : g₁ ≫ h₃ = h₂ ≫ g₀) :
    fg₁ ≫ h₃ = h₁ ≫ fg₀ := by
  subst hfg₁ hfg₀
  rw [Category.assoc, hg, ← Category.assoc, hf, Category.assoc]

private lemma phi_square_assoc {𝒞 : Type*} [Category 𝒞]
    {A₁ A₂ A₃ B₁ B₂ C₀ C₁ : 𝒞}
    {u1 : A₁ ⟶ A₂} {eb eb' : A₂ ⟶ A₃} {ε₁ : A₃ ⟶ C₁}
    {eaX : A₁ ⟶ B₁} {eaY eaY' : A₂ ⟶ B₂} {u0 : B₁ ⟶ B₂} {ε₀ : B₂ ⟶ C₀} {ec : C₀ ⟶ C₁}
    (heb : eb = eb') (hea : eaY = eaY')
    (hsq : eb' ≫ ε₁ = eaY' ≫ ε₀ ≫ ec)
    (hint : u1 ≫ eaY = eaX ≫ u0) :
    (u1 ≫ eb) ≫ ε₁ = eaX ≫ (u0 ≫ ε₀) ≫ ec := by
  subst heb hea
  rw [Category.assoc, hsq, ← Category.assoc, hint, Category.assoc, Category.assoc]

private lemma bijective_comp_left_of_isIso {𝒞 : Type*} [Category 𝒞] {X Y Z : 𝒞}
    (f : Y ⟶ Z) [IsIso f] : Function.Bijective (fun m : X ⟶ Y ↦ m ≫ f) :=
  ⟨fun _ _ h ↦ (cancel_mono f).1 h, fun m ↦ ⟨m ≫ inv f, by simp⟩⟩

private lemma bijective_comp_right_of_isIso {𝒞 : Type*} [Category 𝒞] {X Y Z : 𝒞}
    (f : X ⟶ Y) [IsIso f] : Function.Bijective (fun m : Y ⟶ Z ↦ f ≫ m) :=
  ⟨fun _ _ h ↦ (cancel_epi f).1 h, fun m ↦ ⟨inv f ≫ m, by simp⟩⟩

/-! ### 1. Direct inverse `qPlainToQPosetZero` and `mParamVertexToMPlain` -/

/-- Order isomorphism inverse to `qPosetToQPlain 0`, mapping `(0, 0) ↦ inl 0 0` and
`(0, 1) ↦ inr 0`. -/
@[expose] def qPlainToQPosetZero : QPlain.{u} 0 →o QPoset.{u} 0 where
  toFun q := ULift.up <| match q.down.2 with
    | 0 => .inl 0 0 le_rfl
    | 1 => .inr 0
  monotone' a b hab := by
    rcases a with ⟨⟨ia, ta⟩⟩; rcases b with ⟨⟨ib, tb⟩⟩
    rw [ULift.up_le] at hab ⊢
    fin_cases ta <;> fin_cases tb
    · exact ⟨le_rfl, le_rfl⟩
    · exact (le_rfl : (0 : Fin 1) ≤ 0)
    · exact False.elim (by
        have h : (1 : Fin 2) ≤ (0 : Fin 2) := hab.2
        revert h; decide)
    · exact (le_rfl : (0 : Fin 1) ≤ 0)

@[simp]
lemma qPosetToQPlain_comp_qPlainToQPosetZero :
    nerveMap (qPosetToQPlain.{u} 0).monotone.functor ≫
        nerveMap qPlainToQPosetZero.{u}.monotone.functor =
      𝟙 (nerve (QPoset.{u} 0)) := by
  rw [← nerveMap_comp_eq', ← nerveMap_id_eq']
  congr 1
  refine CategoryTheory.Functor.ext (fun ⟨q⟩ ↦ ULift.ext ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  cases q with
  | inl i j _ => cases Fin.eq_zero i; cases Fin.eq_zero j; rfl
  | inr k => cases Fin.eq_zero k; rfl

@[simp]
lemma qPlain_coneHom_zero_comp_qPlainToQPosetZero :
    nerveMap (QPlain.coneHom.{u} 0).monotone.functor ≫
        nerveMap qPlainToQPosetZero.{u}.monotone.functor =
      nerveMap (QPoset.coneHom.{u} 0).monotone.functor := by
  rw [← nerveMap_comp_eq']
  congr 1
  refine CategoryTheory.Functor.ext (fun ⟨x⟩ ↦ ULift.ext ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  fin_cases x <;> rfl

/-- Send a vertex `v : (MParam T) _⦋0⦌` directly to a vertex of
`MPlain (lift (const (A.opObjEquiv v.a)) (𝟙 B) ≫ T)`. -/
@[expose] noncomputable def mParamVertexToMPlain (T : A ⊗ B ⟶ C) (v : (MParam T) _⦋0⦌) :
    (MPlain (lift (const (A.opObjEquiv v.a)) (𝟙 B) ≫ T)) _⦋0⦌ where
  b := v.b
  c := v.c
  h := nerveMap qPlainToQPosetZero.{u}.monotone.functor ≫ v.h
  left_eq := by
    have hcomp : nerveMap (QPlain.ofLeft.{u} 0).monotone.functor ≫
        nerveMap qPlainToQPosetZero.{u}.monotone.functor =
        nerveMap (PPoset.lastSlice.{u} 0).monotone.functor ≫
          nerveMap (PPoset.toQ.{u} 0).monotone.functor := by
      rw [← nerveMap_comp_eq', ← nerveMap_comp_eq']
      congr 1
      refine CategoryTheory.Functor.ext (fun ⟨x⟩ ↦ ULift.ext ?_)
        (fun _ _ _ ↦ Subsingleton.elim _ _)
      cases Fin.eq_zero x; rfl
    rw [← Category.assoc, hcomp, Category.assoc, v.left_eq,
      ← Category.assoc (nerveMap (PPoset.lastSlice.{u} 0).monotone.functor)]
    dsimp only [Opposite.unop_op, SimplexCategory.len_mk]
    rw [← Category.assoc (yonedaEquiv.symm v.b) (lift (const (A.opObjEquiv v.a)) (𝟙 B)) T,
      ← Category.assoc (stdSimplex.isoNerve 0).inv _ T]
    refine congrArg (· ≫ T) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp only [Category.assoc, lift_fst]
      have ha : yonedaEquiv.symm (A.opObjEquiv v.a) = const (A.opObjEquiv v.a) :=
        yonedaEquiv.injective (by rw [Equiv.apply_symm_apply, yonedaEquiv_const])
      rw [ha]
      simp only [comp_const]
    · simp only [Category.assoc, lift_snd, Category.comp_id]
      rw [← Category.assoc (nerveMap (PPoset.lastSlice.{u} 0).monotone.functor),
        pPoset_lastSlice_comp_projB, Category.id_comp]
  right_eq := by
    have hcomp : nerveMap (QPlain.ofRight.{u} 0).monotone.functor ≫
        nerveMap qPlainToQPosetZero.{u}.monotone.functor =
        nerveMap (QPoset.ofRight.{u} 0).monotone.functor := by
      rw [← nerveMap_comp_eq']
      congr 1
      refine CategoryTheory.Functor.ext (fun ⟨x⟩ ↦ ULift.ext ?_)
        (fun _ _ _ ↦ Subsingleton.elim _ _)
      cases Fin.eq_zero x; rfl
    rw [← Category.assoc, hcomp, v.right_eq]

@[simp]
lemma mPlainToMParam_mParamVertexToMPlain (T : A ⊗ B ⟶ C) (v : (MParam T) _⦋0⦌) :
    (mPlainToMParam T (A.opObjEquiv v.a)).app (op ⦋0⦌) (mParamVertexToMPlain T v) = v := by
  apply MParamSimplex.ext
  · change A.op.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
      (A.opObjEquiv.symm (A.opObjEquiv v.a)) = v.a
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from Subsingleton.elim _ _,
      op_id, A.op.map_id]
    exact Equiv.symm_apply_apply _ _
  · rfl
  · rfl
  · change nerveMap (qPosetToQPlain.{u} 0).monotone.functor ≫
      nerveMap qPlainToQPosetZero.{u}.monotone.functor ≫ v.h = v.h
    rw [← Category.assoc, qPosetToQPlain_comp_qPlainToQPosetZero, Category.id_comp]

lemma mPlainVertexToPullbackSlice_mParamVertexToMPlain (T : A ⊗ B ⟶ C) (v : (MParam T) _⦋0⦌) :
    mPlainVertexToPullbackSlice (lift (const (A.opObjEquiv v.a)) (𝟙 B) ≫ T)
        (mParamVertexToMPlain T v) =
      mParamVertexToPullbackSlice T v := by
  let Fa := lift (const (A.opObjEquiv v.a)) (𝟙 B) ≫ T
  let x₁ := mPlainVertexToPullbackSlice Fa (mParamVertexToMPlain T v)
  let x₂ := mParamVertexToPullbackSlice T v
  have hfst : (Limits.pullback.fst Fa (slice.π (const v.c))).app (op ⦋0⦌) x₁ =
      (Limits.pullback.fst Fa (slice.π (const v.c))).app (op ⦋0⦌) x₂ :=
    (pullback_fst_mPlainVertexToPullbackSlice Fa (mParamVertexToMPlain T v)).trans
      (pullback_fst_mParamVertexToPullbackSlice T v).symm
  have hsnd : (slice.objEquiv ((Limits.pullback.snd Fa (slice.π (const v.c))).app (op ⦋0⦌)
        x₁)).1 =
      (slice.objEquiv ((Limits.pullback.snd Fa (slice.π (const v.c))).app (op ⦋0⦌) x₂)).1 := by
    refine (pullback_snd_mPlainVertexToPullbackSlice Fa (mParamVertexToMPlain T v)).trans ?_
    refine Eq.trans ?_ (pullback_snd_mParamVertexToPullbackSlice T v).symm
    change (coneToJoin 0).hom ≫ nerveMap (QPlain.coneHom.{u} 0).monotone.functor ≫
        nerveMap qPlainToQPosetZero.{u}.monotone.functor ≫ v.h =
      (coneToJoin 0).hom ≫ nerveMap (QPoset.coneHom.{u} 0).monotone.functor ≫ v.h
    rw [← Category.assoc (nerveMap (QPlain.coneHom.{u} 0).monotone.functor),
      qPlain_coneHom_zero_comp_qPlainToQPosetZero]
  apply yonedaEquiv.symm.injective
  apply Limits.pullback.hom_ext
  · apply yonedaEquiv.injective
    calc yonedaEquiv (yonedaEquiv.symm x₁ ≫ Limits.pullback.fst Fa _)
        = (Limits.pullback.fst Fa _).app (op ⦋0⦌) (yonedaEquiv (yonedaEquiv.symm x₁)) :=
          yonedaEquiv_comp _ _
      _ = (Limits.pullback.fst Fa _).app (op ⦋0⦌) x₁ :=
          congrArg _ (Equiv.apply_symm_apply _ _)
      _ = (Limits.pullback.fst Fa _).app (op ⦋0⦌) x₂ := hfst
      _ = (Limits.pullback.fst Fa _).app (op ⦋0⦌) (yonedaEquiv (yonedaEquiv.symm x₂)) :=
          (congrArg _ (Equiv.apply_symm_apply _ _)).symm
      _ = yonedaEquiv (yonedaEquiv.symm x₂ ≫ Limits.pullback.fst Fa _) :=
          (yonedaEquiv_comp _ _).symm
  · apply yonedaEquiv.injective; apply slice.objEquiv.injective; apply Subtype.ext
    calc (slice.objEquiv (yonedaEquiv (yonedaEquiv.symm x₁ ≫ Limits.pullback.snd Fa _))).1
        = (slice.objEquiv ((Limits.pullback.snd Fa _).app (op ⦋0⦌)
            (yonedaEquiv (yonedaEquiv.symm x₁)))).1 :=
          congrArg (fun z ↦ (slice.objEquiv z).1) (yonedaEquiv_comp _ _)
      _ = (slice.objEquiv ((Limits.pullback.snd Fa _).app (op ⦋0⦌) x₁)).1 :=
          congrArg (fun z ↦ (slice.objEquiv ((Limits.pullback.snd Fa _).app (op ⦋0⦌) z)).1)
            (Equiv.apply_symm_apply _ _)
      _ = (slice.objEquiv ((Limits.pullback.snd Fa _).app (op ⦋0⦌) x₂)).1 := hsnd
      _ = (slice.objEquiv ((Limits.pullback.snd Fa _).app (op ⦋0⦌)
            (yonedaEquiv (yonedaEquiv.symm x₂)))).1 :=
          congrArg (fun z ↦ (slice.objEquiv ((Limits.pullback.snd Fa _).app (op ⦋0⦌) z)).1)
            (Equiv.apply_symm_apply _ _).symm
      _ = (slice.objEquiv (yonedaEquiv (yonedaEquiv.symm x₂ ≫ Limits.pullback.snd Fa _))).1 :=
          congrArg (fun z ↦ (slice.objEquiv z).1) (yonedaEquiv_comp _ _).symm

lemma isTerminalMPlainVertex_mParamVertexToMPlain (T : A ⊗ B ⟶ C) (v : (MParam T) _⦋0⦌)
    (hv : IsTerminalMParamVertex T v) :
    IsTerminalMPlainVertex (lift (const (A.opObjEquiv v.a)) (𝟙 B) ≫ T)
      (mParamVertexToMPlain T v) := by
  change (PullbackSlice (lift (const (A.opObjEquiv v.a)) (𝟙 B) ≫ T) v.c).IsTerminalVertex _
  exact (mPlainVertexToPullbackSlice_mParamVertexToMPlain T v).symm ▸ hv

/-! ### 2. Homotopy-category evaluation maps and master square identity -/

private lemma homMk_conj_eq_of_edge_eq' {W : SSet.{u}} {w₀ w₁ : W.HomotopyCategory}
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

lemma fixFirst_app_zero_eq (T : A ⊗ B ⟶ C) (a : A _⦋0⦌) (b : B _⦋0⦌) :
    (lift (const a) (𝟙 B) ≫ T).app (op ⦋0⦌) b = T.app (op ⦋0⦌) (a, b) := by
  change T.app (op ⦋0⦌) ((const (X := B) a).app (op ⦋0⦌) b, b) = T.app (op ⦋0⦌) (a, b)
  rw [const_app_zero_apply]

/-- Edge of `C` obtained by fixing `a : A _⦋0⦌` in `T : A ⊗ B ⟶ C` along `e : B.Edge x y`. -/
@[expose] def edgeFixFirst (T : A ⊗ B ⟶ C) (a : A _⦋0⦌) {x y : B _⦋0⦌} (e : B.Edge x y) :
    C.Edge (T.app (op ⦋0⦌) (a, x)) (T.app (op ⦋0⦌) (a, y)) :=
  (Edge.mk (X := A ⊗ B) (x₀ := (a, x)) (x₁ := (a, y)) (A.σ 0 a, e.edge)
    (Prod.ext (Edge.id a).src_eq e.src_eq)
    (Prod.ext (Edge.id a).tgt_eq e.tgt_eq)).map T

/-- Edge of `C` obtained by fixing `b : B _⦋0⦌` in `T : A ⊗ B ⟶ C` along `e : A.Edge a₀ a₁`. -/
@[expose] def edgeFixSecond (T : A ⊗ B ⟶ C) (b : B _⦋0⦌) {a₀ a₁ : A _⦋0⦌} (e : A.Edge a₀ a₁) :
    C.Edge (T.app (op ⦋0⦌) (a₀, b)) (T.app (op ⦋0⦌) (a₁, b)) :=
  (Edge.mk (X := A ⊗ B) (x₀ := (a₀, b)) (x₁ := (a₁, b)) (e.edge, B.σ 0 b)
    (Prod.ext e.src_eq (Edge.id b).src_eq)
    (Prod.ext e.tgt_eq (Edge.id b).tgt_eq)).map T

@[simp]
lemma edgeFixFirst_edge (T : A ⊗ B ⟶ C) (a : A _⦋0⦌) {x y : B _⦋0⦌} (e : B.Edge x y) :
    (edgeFixFirst T a e).edge = T.app (op ⦋1⦌) (A.σ 0 a, e.edge) := rfl

@[simp]
lemma edgeFixSecond_edge (T : A ⊗ B ⟶ C) (b : B _⦋0⦌) {a₀ a₁ : A _⦋0⦌} (e : A.Edge a₀ a₁) :
    (edgeFixSecond T b e).edge = T.app (op ⦋1⦌) (e.edge, B.σ 0 b) := rfl

lemma homMk_edgeFixSecond_id (T : A ⊗ B ⟶ C) (b : B _⦋0⦌) (a : A _⦋0⦌) :
    HomotopyCategory.homMk (edgeFixSecond T b (Edge.id a)) =
      𝟙 (HomotopyCategory.mk (T.app (op ⦋0⦌) (a, b))) := by
  have he : edgeFixSecond T b (Edge.id a) = Edge.id (T.app (op ⦋0⦌) (a, b)) := by
    apply Edge.ext
    change T.app (op ⦋1⦌) (A.σ 0 a, B.σ 0 b) = C.σ 0 (T.app (op ⦋0⦌) (a, b))
    exact nat_congr T (SimplexCategory.σ (0 : Fin 1)).op (a, b)
  rw [he, HomotopyCategory.homMk_id]

/-- Induced action of `T(a, -) : B ⟶ C` on morphisms of `B.HomotopyCategory` with unshifted
endpoints `HomotopyCategory.mk (T.app (op ⦋0⦌) (a, x))`. -/
@[expose] noncomputable def mapFixFirst (T : A ⊗ B ⟶ C) (a : A _⦋0⦌) {x y : B _⦋0⦌}
    (u : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
    HomotopyCategory.mk (T.app (op ⦋0⦌) (a, x)) ⟶ HomotopyCategory.mk (T.app (op ⦋0⦌) (a, y)) :=
  eqToHom (congrArg HomotopyCategory.mk (fixFirst_app_zero_eq T a x).symm) ≫
    (mapHomotopyCategory (lift (const a) (𝟙 B) ≫ T)).map u ≫
    eqToHom (congrArg HomotopyCategory.mk (fixFirst_app_zero_eq T a y))

@[simp]
lemma mapFixFirst_id (T : A ⊗ B ⟶ C) (a : A _⦋0⦌) (x : B _⦋0⦌) :
    mapFixFirst T a (𝟙 (HomotopyCategory.mk x)) =
      𝟙 (HomotopyCategory.mk (T.app (op ⦋0⦌) (a, x))) := by
  let F := mapHomotopyCategory (lift (const a) (𝟙 B) ≫ T)
  exact (congrArg (fun m ↦ eqToHom _ ≫ m ≫ eqToHom _) (F.map_id (HomotopyCategory.mk x))).trans
    (conj_eqToHom_id (congrArg HomotopyCategory.mk (fixFirst_app_zero_eq T a x).symm))

@[simp]
lemma mapFixFirst_comp (T : A ⊗ B ⟶ C) (a : A _⦋0⦌) {x y z : B _⦋0⦌}
    (u : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y)
    (w : HomotopyCategory.mk y ⟶ HomotopyCategory.mk z) :
    mapFixFirst T a (u ≫ w) = mapFixFirst T a u ≫ mapFixFirst T a w := by
  let F := mapHomotopyCategory (lift (const a) (𝟙 B) ≫ T)
  exact (congrArg (fun m ↦ eqToHom _ ≫ m ≫ eqToHom _) (F.map_comp u w)).trans
    (conj_eqToHom_comp
      (congrArg HomotopyCategory.mk (fixFirst_app_zero_eq T a x).symm)
      (congrArg HomotopyCategory.mk (fixFirst_app_zero_eq T a y).symm)
      (congrArg HomotopyCategory.mk (fixFirst_app_zero_eq T a z).symm)
      (F.map u) (F.map w))

lemma mapFixFirst_homMk (T : A ⊗ B ⟶ C) (a : A _⦋0⦌) {x y : B _⦋0⦌} (e : B.Edge x y) :
    mapFixFirst T a (HomotopyCategory.homMk e) =
      HomotopyCategory.homMk (edgeFixFirst T a e) := by
  unfold mapFixFirst
  rw [mapHomotopyCategory_map_homMk]
  have hedge : (e.map (lift (const a) (𝟙 B) ≫ T)).edge = (edgeFixFirst T a e).edge := by
    change T.app (op ⦋1⦌) ((const (X := B) a).app (op ⦋1⦌) e.edge, e.edge) =
      T.app (op ⦋1⦌) (A.σ 0 a, e.edge)
    have hconst : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
      ext i; fin_cases i <;> rfl
    change T.app (op ⦋1⦌) (A.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a, e.edge) =
      T.app (op ⦋1⦌) (A.map (SimplexCategory.σ (0 : Fin 1)).op a, e.edge)
    rw [hconst]
  exact (homMk_conj_eq_of_edge_eq' (e.map (lift (const a) (𝟙 B) ≫ T)) (edgeFixFirst T a e)
    _ _ rfl rfl hedge).trans (by simp only [eqToHom_refl, Category.id_comp, Category.comp_id])

private lemma edge_interchange (T : A ⊗ B ⟶ C) {a₁ a₀ : A _⦋0⦌} {x y : B _⦋0⦌}
    (eA : A.Edge a₁ a₀) (eB : B.Edge x y) :
    HomotopyCategory.homMk (edgeFixFirst T a₁ eB) ≫
        HomotopyCategory.homMk (edgeFixSecond T y eA) =
      HomotopyCategory.homMk (edgeFixSecond T x eA) ≫
        HomotopyCategory.homMk (edgeFixFirst T a₀ eB) := by
  let diag : (A ⊗ B).Edge (a₁, x) (a₀, y) :=
    Edge.mk (eA.edge, eB.edge) (Prod.ext eA.src_eq eB.src_eq) (Prod.ext eA.tgt_eq eB.tgt_eq)
  have hd2_s0 : ∀ {X : SSet.{u}} {u v : X _⦋0⦌} (e : X.Edge u v),
      X.δ 2 (X.σ 0 e.edge) = X.σ 0 u := fun {X u _} e ↦ by
    have hfac : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
        SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2) := by
      ext i; fin_cases i <;> rfl
    change (X.map (SimplexCategory.σ (0 : Fin 2)).op ≫
      X.map (SimplexCategory.δ (2 : Fin 3)).op) e.edge = _
    rw [← X.map_comp, ← op_comp, hfac, op_comp, X.map_comp]
    change X.σ 0 (X.δ 1 e.edge) = X.σ 0 u
    rw [e.src_eq]
  have hd0_s0 : ∀ {X : SSet.{u}} (x : X _⦋1⦌), X.δ 0 (X.σ 0 x) = x := fun {X} x ↦ by
    have hfac : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ := by
      ext i; fin_cases i <;> rfl
    change (X.map (SimplexCategory.σ (0 : Fin 2)).op ≫
      X.map (SimplexCategory.δ (0 : Fin 3)).op) x = x
    rw [← X.map_comp, ← op_comp, hfac, op_id, X.map_id]; rfl
  have hd1_s0 : ∀ {X : SSet.{u}} (x : X _⦋1⦌), X.δ 1 (X.σ 0 x) = x := fun {X} x ↦ by
    have hfac : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ := by
      ext i; fin_cases i <;> rfl
    change (X.map (SimplexCategory.σ (0 : Fin 2)).op ≫
      X.map (SimplexCategory.δ (1 : Fin 3)).op) x = x
    rw [← X.map_comp, ← op_comp, hfac, op_id, X.map_id]; rfl
  have hd0_s1 : ∀ {X : SSet.{u}} {u v : X _⦋0⦌} (e : X.Edge u v),
      X.δ 0 (X.σ 1 e.edge) = X.σ 0 v := fun {X _ v} e ↦ by
    have hfac : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
        SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2) := by
      ext i; fin_cases i <;> rfl
    change (X.map (SimplexCategory.σ (1 : Fin 2)).op ≫
      X.map (SimplexCategory.δ (0 : Fin 3)).op) e.edge = _
    rw [← X.map_comp, ← op_comp, hfac, op_comp, X.map_comp]
    change X.σ 0 (X.δ 0 e.edge) = X.σ 0 v
    rw [e.tgt_eq]
  have hd1_s1 : ∀ {X : SSet.{u}} (x : X _⦋1⦌), X.δ 1 (X.σ 1 x) = x := fun {X} x ↦ by
    have hfac : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ := by
      ext i; fin_cases i <;> rfl
    change (X.map (SimplexCategory.σ (1 : Fin 2)).op ≫
      X.map (SimplexCategory.δ (1 : Fin 3)).op) x = x
    rw [← X.map_comp, ← op_comp, hfac, op_id, X.map_id]; rfl
  have hd2_s1 : ∀ {X : SSet.{u}} (x : X _⦋1⦌), X.δ 2 (X.σ 1 x) = x := fun {X} x ↦ by
    have hfac : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ := by
      ext i; fin_cases i <;> rfl
    change (X.map (SimplexCategory.σ (1 : Fin 2)).op ≫
      X.map (SimplexCategory.δ (2 : Fin 3)).op) x = x
    rw [← X.map_comp, ← op_comp, hfac, op_id, X.map_id]; rfl
  let c₁ : Edge.CompStruct
      (Edge.mk (X := A ⊗ B) (x₀ := (a₁, x)) (x₁ := (a₁, y)) (A.σ 0 a₁, eB.edge)
        (Prod.ext (Edge.id a₁).src_eq eB.src_eq) (Prod.ext (Edge.id a₁).tgt_eq eB.tgt_eq))
      (Edge.mk (X := A ⊗ B) (x₀ := (a₁, y)) (x₁ := (a₀, y)) (eA.edge, B.σ 0 y)
        (Prod.ext eA.src_eq (Edge.id y).src_eq) (Prod.ext eA.tgt_eq (Edge.id y).tgt_eq))
      diag :=
    Edge.CompStruct.mk (A.σ 0 eA.edge, B.σ 1 eB.edge)
      (Prod.ext (hd2_s0 eA) (hd2_s1 eB.edge))
      (Prod.ext (hd0_s0 eA.edge) (hd0_s1 eB))
      (Prod.ext (hd1_s0 eA.edge) (hd1_s1 eB.edge))
  let c₂ : Edge.CompStruct
      (Edge.mk (X := A ⊗ B) (x₀ := (a₁, x)) (x₁ := (a₀, x)) (eA.edge, B.σ 0 x)
        (Prod.ext eA.src_eq (Edge.id x).src_eq) (Prod.ext eA.tgt_eq (Edge.id x).tgt_eq))
      (Edge.mk (X := A ⊗ B) (x₀ := (a₀, x)) (x₁ := (a₀, y)) (A.σ 0 a₀, eB.edge)
        (Prod.ext (Edge.id a₀).src_eq eB.src_eq) (Prod.ext (Edge.id a₀).tgt_eq eB.tgt_eq))
      diag :=
    Edge.CompStruct.mk (A.σ 1 eA.edge, B.σ 0 eB.edge)
      (Prod.ext (hd2_s1 eA.edge) (hd2_s0 eB))
      (Prod.ext (hd0_s1 eA) (hd0_s0 eB.edge))
      (Prod.ext (hd1_s1 eA.edge) (hd1_s0 eB.edge))
  exact (HomotopyCategory.homMk_comp_homMk (c₁.map T)).trans
    (HomotopyCategory.homMk_comp_homMk (c₂.map T)).symm

/-- General interchange law between `mapFixFirst` and `edgeFixSecond` in `C.HomotopyCategory`. -/
lemma mapFixFirst_comp_edgeFixSecond (T : A ⊗ B ⟶ C) {a₁ a₀ : A _⦋0⦌}
    (eA : A.Edge a₁ a₀) {x y : B _⦋0⦌}
    (u : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
    mapFixFirst T a₁ u ≫ HomotopyCategory.homMk (edgeFixSecond T y eA) =
      HomotopyCategory.homMk (edgeFixSecond T x eA) ≫ mapFixFirst T a₀ u := by
  have h : ∀ {p q : B.HomotopyCategory} (m : p ⟶ q),
      mapFixFirst T a₁ (m : HomotopyCategory.mk p.as.as ⟶ HomotopyCategory.mk q.as.as) ≫
        HomotopyCategory.homMk (edgeFixSecond T q.as.as eA) =
      HomotopyCategory.homMk (edgeFixSecond T p.as.as eA) ≫
        mapFixFirst T a₀ (m : HomotopyCategory.mk p.as.as ⟶ HomotopyCategory.mk q.as.as) := by
    intro p q m
    induction m using HomotopyCategory.hom_rec with
    | homMk eB =>
      exact (congrArg (· ≫ HomotopyCategory.homMk (edgeFixSecond T _ eA))
          (mapFixFirst_homMk T a₁ eB)).trans
        ((edge_interchange T eA eB).trans
          (congrArg (HomotopyCategory.homMk (edgeFixSecond T _ eA) ≫ ·)
            (mapFixFirst_homMk T a₀ eB).symm))
    | comp f g hf hg =>
      exact comp_square_trans (mapFixFirst_comp T a₁ f g) (mapFixFirst_comp T a₀ f g) hf hg
  exact h u

/-- Universal Hom-set map induced by `v : (MParam T) _⦋0⦌` at a test object `x : B _⦋0⦌`. -/
@[expose] noncomputable def mParamPhi (T : A ⊗ B ⟶ C) (v : (MParam T) _⦋0⦌) (x : B _⦋0⦌)
    (u : HomotopyCategory.mk x ⟶ HomotopyCategory.mk v.b) :
    HomotopyCategory.mk (T.app (op ⦋0⦌) (A.opObjEquiv v.a, x)) ⟶ HomotopyCategory.mk v.c :=
  mapFixFirst T (A.opObjEquiv v.a) u ≫ HomotopyCategory.homMk (counitEdgeOfMParamVertex T v)

/-- Unfolding lemma for `mParamPhi`. -/
lemma mParamPhi_def (T : A ⊗ B ⟶ C) (v : (MParam T) _⦋0⦌) (x : B _⦋0⦌)
    (u : HomotopyCategory.mk x ⟶ HomotopyCategory.mk v.b) :
    mParamPhi T v x u =
      mapFixFirst T (A.opObjEquiv v.a) u ≫
        HomotopyCategory.homMk (counitEdgeOfMParamVertex T v) := rfl

/-- The `A`-edge extracted from `s : (MParam T) _⦋1⦌`, directed contravariantly from
`opObjEquiv (δ 0 s).a` to `opObjEquiv (δ 1 s).a`. -/
@[expose] def mParamEdgeA (T : A ⊗ B ⟶ C) (s : (MParam T) _⦋1⦌) :
    A.Edge (A.opObjEquiv ((MParam T).δ 0 s).a) (A.opObjEquiv ((MParam T).δ 1 s).a) :=
  Edge.mk (A.opObjEquiv s.a)
    (by
      change A.map (SimplexCategory.δ (1 : Fin 2)).op (A.opObjEquiv s.a) =
        A.opObjEquiv (A.op.map (SimplexCategory.δ (0 : Fin 2)).op s.a)
      rw [op_map, Equiv.apply_symm_apply]
      have hrev : SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2)) =
          SimplexCategory.δ (1 : Fin 2) := by ext i; fin_cases i; rfl
      exact congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ ↦ A.map f.op (A.opObjEquiv s.a)) hrev.symm)
    (by
      change A.map (SimplexCategory.δ (0 : Fin 2)).op (A.opObjEquiv s.a) =
        A.opObjEquiv (A.op.map (SimplexCategory.δ (1 : Fin 2)).op s.a)
      rw [op_map, Equiv.apply_symm_apply]
      have hrev : SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2)) =
          SimplexCategory.δ (0 : Fin 2) := by ext i; fin_cases i; rfl
      exact congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ ↦ A.map f.op (A.opObjEquiv s.a)) hrev.symm)

@[simp]
lemma mParamEdgeA_edge (T : A ⊗ B ⟶ C) (s : (MParam T) _⦋1⦌) :
    (mParamEdgeA T s).edge = A.opObjEquiv s.a := rfl

/-- **Master naturality square**: for every `1`-simplex `s : (MParam T) _⦋1⦌` between
`v₀ = δ 1 s` and `v₁ = δ 0 s`, composing a morphism `u : x → v₀.b` with `s.b : v₀.b → v₁.b`
under `mParamPhi T v₁ x` conjugates `mParamPhi T v₀ x u` by `mParamEdgeA T s` on the left and
`s.c` on the right. -/
theorem mParamPhi_comp_of_edge (T : A ⊗ B ⟶ C) (s : (MParam T) _⦋1⦌) (x : B _⦋0⦌)
    (u : HomotopyCategory.mk x ⟶ HomotopyCategory.mk ((MParam T).δ 1 s).b) :
    let v₀ : (MParam T) _⦋0⦌ := (MParam T).δ 1 s
    let v₁ : (MParam T) _⦋0⦌ := (MParam T).δ 0 s
    mParamPhi T v₁ x (u ≫ HomotopyCategory.homMk (Edge.mk (X := B) (x₀ := v₀.b) (x₁ := v₁.b)
        s.b rfl rfl)) =
      HomotopyCategory.homMk (edgeFixSecond T x (mParamEdgeA T s)) ≫
        mParamPhi T v₀ x u ≫
        HomotopyCategory.homMk (Edge.mk (X := C) (x₀ := v₀.c) (x₁ := v₁.c) s.c rfl rfl) := by
  intro v₀ v₁
  let sb : B.Edge v₀.b v₁.b := Edge.mk s.b rfl rfl
  have h1 : mParamPhi T v₁ x (u ≫ HomotopyCategory.homMk sb) =
      (mapFixFirst T (A.opObjEquiv v₁.a) u ≫
        HomotopyCategory.homMk (edgeFixFirst T (A.opObjEquiv v₁.a) sb)) ≫
        HomotopyCategory.homMk (counitEdgeOfMParamVertex T v₁) :=
    congrArg (· ≫ HomotopyCategory.homMk (counitEdgeOfMParamVertex T v₁))
      ((mapFixFirst_comp T (A.opObjEquiv v₁.a) u (HomotopyCategory.homMk sb)).trans
        (congrArg (mapFixFirst T (A.opObjEquiv v₁.a) u ≫ ·)
          (mapFixFirst_homMk T (A.opObjEquiv v₁.a) sb)))
  have hsq := MParam.homotopyCategory_square_eq T s
  dsimp only at hsq
  have heb : edgeFixFirst T (A.opObjEquiv v₁.a) sb =
      (Edge.mk (X := A ⊗ B) (x₀ := (A.opObjEquiv v₁.a, v₀.b))
        (x₁ := (A.opObjEquiv v₁.a, v₁.b)) (A.σ 0 (A.opObjEquiv v₁.a), s.b)
        (Prod.ext (Edge.id (A.opObjEquiv v₁.a)).src_eq rfl)
        (Prod.ext (Edge.id (A.opObjEquiv v₁.a)).tgt_eq rfl)).map T :=
    Edge.ext rfl
  have hea : edgeFixSecond T v₀.b (mParamEdgeA T s) =
      (Edge.mk (X := A ⊗ B) (x₀ := (A.opObjEquiv v₁.a, v₀.b))
        (x₁ := (A.opObjEquiv v₀.a, v₀.b)) (A.opObjEquiv s.a, B.σ 0 v₀.b)
        (Prod.ext (mParamEdgeA T s).src_eq (Edge.id v₀.b).src_eq)
        (Prod.ext (mParamEdgeA T s).tgt_eq (Edge.id v₀.b).tgt_eq)).map T :=
    Edge.ext rfl
  exact h1.trans (phi_square_assoc
    (congrArg HomotopyCategory.homMk heb)
    (congrArg HomotopyCategory.homMk hea)
    hsq (mapFixFirst_comp_edgeFixSecond T (mParamEdgeA T s) u))

/-! ### 3. Counit bijectivity at terminal vertices -/

/-- At any terminal vertex `v : (MParam T) _⦋0⦌` whose fiber
`Fa := lift (const (opObjEquiv v.a)) (𝟙 B) ≫ T` admits terminal vertices over all `c : C _⦋0⦌`,
the universal map `mParamPhi T v x` is bijective. -/
theorem mParam_counit_bijective [Quasicategory B] [Quasicategory C]
    (T : A ⊗ B ⟶ C) (v : (MParam T) _⦋0⦌) (hv : IsTerminalMParamVertex T v)
    (hAll : ∀ c : C _⦋0⦌,
      ∃ w : (PullbackSlice (lift (const (A.opObjEquiv v.a)) (𝟙 B) ≫ T) c) _⦋0⦌,
        (PullbackSlice (lift (const (A.opObjEquiv v.a)) (𝟙 B) ≫ T) c).IsTerminalVertex w)
    (x : B _⦋0⦌) :
    Function.Bijective (mParamPhi T v x) := by
  classical
  let a : A _⦋0⦌ := A.opObjEquiv v.a
  let Fa : B ⟶ C := lift (const a) (𝟙 B) ≫ T
  let w : C _⦋0⦌ → (MPlain Fa) _⦋0⦌ := fun c ↦
    if c = v.c then mParamVertexToMPlain T v else mPlainOfPullbackSlice Fa c (hAll c).choose
  have hw_p : ∀ c : C _⦋0⦌, (pPlain Fa).app (op ⦋0⦌) (w c) = c := fun c ↦ by
    dsimp only [w]
    by_cases hc : c = v.c
    · simp only [hc, ↓reduceIte]; rfl
    · simp only [hc, ↓reduceIte]; rfl
  have hw_term : ∀ c : C _⦋0⦌, IsTerminalMPlainVertex Fa (w c) := fun c ↦ by
    dsimp only [w]
    by_cases hc : c = v.c
    · simp only [hc, ↓reduceIte]
      exact isTerminalMPlainVertex_mParamVertexToMPlain T v hv
    · simp only [hc, ↓reduceIte]
      change (PullbackSlice Fa c).IsTerminalVertex
        (mPlainVertexToPullbackSlice Fa (mPlainOfPullbackSlice Fa c (hAll c).choose))
      rw [mPlainVertexToPullbackSlice_ofPullbackSlice]
      exact (hAll c).choose_spec
  obtain ⟨t, ht_p, ht_v⟩ := skeletal_terminal_section (pPlain Fa) (IsTerminalMPlainVertex Fa)
    (fun m σ₀ τ hp ht ↦ mPlain_terminal_fill Fa m σ₀ τ hp ht) w hw_p hw_term
  have ht_term : ∀ c : C _⦋0⦌, IsTerminalMPlainVertex Fa (t.app (op ⦋0⦌) c) :=
    fun c ↦ (ht_v c).symm ▸ hw_term c
  have ht_vc : t.app (op ⦋0⦌) v.c = mParamVertexToMPlain T v := by
    have h := ht_v v.c
    dsimp only [w] at h
    simp only [↓reduceIte] at h
    exact h
  have htb : (t ≫ bPlain Fa).app (op ⦋0⦌) v.c = v.b := by
    change (t.app (op ⦋0⦌) v.c).b = v.b
    rw [ht_vc]; rfl
  let adj := QCat.mapHomotopyCategoryAdjunction (adjunctionOfTerminalSection t ht_p ht_term)
  have hbij_adj : Function.Bijective
      (fun u : HomotopyCategory.mk x ⟶ HomotopyCategory.mk ((t ≫ bPlain Fa).app (op ⦋0⦌) v.c) ↦
        (mapHomotopyCategory Fa).map u ≫ adj.counit.app (HomotopyCategory.mk v.c)) := by
    have hEq : (fun u : HomotopyCategory.mk x ⟶
          (mapHomotopyCategory (t ≫ bPlain Fa)).obj (HomotopyCategory.mk v.c) ↦
          (mapHomotopyCategory Fa).map u ≫ adj.counit.app (HomotopyCategory.mk v.c)) =
        (adj.homEquiv (HomotopyCategory.mk x) (HomotopyCategory.mk v.c)).symm := by
      ext u; rfl
    exact hEq ▸ (adj.homEquiv (HomotopyCategory.mk x) (HomotopyCategory.mk v.c)).symm.bijective
  have hcounit : adj.counit.app (HomotopyCategory.mk v.c) =
      HomotopyCategory.homMk (counitEdgeOfSection t ht_p v.c) :=
    mapHomotopyCategoryAdjunction_counit_app_eq t ht_p ht_term v.c
  have hedge : (counitEdgeOfMParamVertex T v).edge = (counitEdgeOfSection t ht_p v.c).edge := by
    have h1 := counitEdgeOfMParamVertex_mPlainToMParam_edge T a t ht_p v.c
    rw [ht_vc, mPlainToMParam_mParamVertexToMPlain] at h1
    exact h1
  let eL : HomotopyCategory.mk (T.app (op ⦋0⦌) (a, x)) ≅
      HomotopyCategory.mk (Fa.app (op ⦋0⦌) x) :=
    eqToIso (congrArg HomotopyCategory.mk (fixFirst_app_zero_eq T a x).symm)
  let eB : HomotopyCategory.mk v.b ≅
      HomotopyCategory.mk ((t ≫ bPlain Fa).app (op ⦋0⦌) v.c) :=
    eqToIso (congrArg HomotopyCategory.mk htb.symm)
  have hmap_eq : ∀ {y z : B _⦋0⦌} (h : y = z),
      (mapHomotopyCategory Fa).map (eqToHom (congrArg HomotopyCategory.mk h)) =
        eqToHom (congrArg (fun z ↦ HomotopyCategory.mk (Fa.app (op ⦋0⦌) z)) h) := by
    rintro y _ rfl; simp
  have hmid : (mapHomotopyCategory Fa).map eB.hom =
      eqToHom (congrArg (fun z ↦ HomotopyCategory.mk (Fa.app (op ⦋0⦌) z)) htb.symm) :=
    hmap_eq htb.symm
  have hcc : eqToHom (congrArg HomotopyCategory.mk (fixFirst_app_zero_eq T a v.b)) ≫
        HomotopyCategory.homMk (counitEdgeOfMParamVertex T v) =
      eqToHom (congrArg (fun z ↦ HomotopyCategory.mk (Fa.app (op ⦋0⦌) z)) htb.symm) ≫
        HomotopyCategory.homMk (counitEdgeOfSection t ht_p v.c) := by
    simpa only [eqToHom_refl, Category.comp_id] using
      homMk_conj_eq_of_edge_eq' (counitEdgeOfMParamVertex T v)
        (counitEdgeOfSection t ht_p v.c)
        (congrArg HomotopyCategory.mk (fixFirst_app_zero_eq T a v.b)) rfl
        (congrArg (fun z ↦ HomotopyCategory.mk (Fa.app (op ⦋0⦌) z)) htb.symm) rfl hedge
  have hfac : mParamPhi T v x =
      (fun m ↦ eL.hom ≫ m) ∘
        (fun u ↦ (mapHomotopyCategory Fa).map u ≫ adj.counit.app (HomotopyCategory.mk v.c)) ∘
        (fun u ↦ u ≫ eB.hom) := by
    funext u
    have hlhs : mParamPhi T v x u =
        eL.hom ≫ (mapHomotopyCategory Fa).map u ≫
          (eqToHom (congrArg HomotopyCategory.mk (fixFirst_app_zero_eq T a v.b)) ≫
            HomotopyCategory.homMk (counitEdgeOfMParamVertex T v)) := by
      change (eL.hom ≫ (mapHomotopyCategory Fa).map u ≫
          eqToHom (congrArg HomotopyCategory.mk (fixFirst_app_zero_eq T a v.b))) ≫
          HomotopyCategory.homMk (counitEdgeOfMParamVertex T v) = _
      exact (Category.assoc _ _ _).trans (congrArg (eL.hom ≫ ·) (Category.assoc _ _ _))
    have hrhs : eL.hom ≫ ((mapHomotopyCategory Fa).map (u ≫ eB.hom) ≫
          adj.counit.app (HomotopyCategory.mk v.c)) =
        eL.hom ≫ (mapHomotopyCategory Fa).map u ≫
          (eqToHom (congrArg (fun z ↦ HomotopyCategory.mk (Fa.app (op ⦋0⦌) z)) htb.symm) ≫
            HomotopyCategory.homMk (counitEdgeOfSection t ht_p v.c)) := by
      refine congrArg (eL.hom ≫ ·) ?_
      calc (mapHomotopyCategory Fa).map (u ≫ eB.hom) ≫ adj.counit.app (HomotopyCategory.mk v.c)
          = ((mapHomotopyCategory Fa).map u ≫ (mapHomotopyCategory Fa).map eB.hom) ≫
              HomotopyCategory.homMk (counitEdgeOfSection t ht_p v.c) :=
            congrArg₂ (· ≫ ·) ((mapHomotopyCategory Fa).map_comp u eB.hom) hcounit
        _ = (mapHomotopyCategory Fa).map u ≫
              (mapHomotopyCategory Fa).map eB.hom ≫
              HomotopyCategory.homMk (counitEdgeOfSection t ht_p v.c) := Category.assoc _ _ _
        _ = (mapHomotopyCategory Fa).map u ≫
              (eqToHom (congrArg (fun z ↦ HomotopyCategory.mk (Fa.app (op ⦋0⦌) z)) htb.symm) ≫
              HomotopyCategory.homMk (counitEdgeOfSection t ht_p v.c)) :=
            congrArg ((mapHomotopyCategory Fa).map u ≫ ·) (congrArg (· ≫ _) hmid)
    exact hlhs.trans ((congrArg (fun m ↦ eL.hom ≫ (mapHomotopyCategory Fa).map u ≫ m) hcc).trans
      hrhs.symm)
  rw [hfac]
  exact Function.Bijective.comp (bijective_comp_right_of_isIso eL.hom)
    (Function.Bijective.comp hbij_adj (bijective_comp_left_of_isIso eB.hom))

/-- Every terminal section `s : A.op ⊗ C ⟶ MParam T` yields bijective `mParamPhi` at every
vertex `(aOp, c)` and every test object `x : B _⦋0⦌`. -/
theorem mParam_terminalSection_counit_bijective [Quasicategory B] [Quasicategory C]
    {T : A ⊗ B ⟶ C} (s : A.op ⊗ C ⟶ MParam T) (hs_p : s ≫ pParam T = 𝟙 (A.op ⊗ C))
    (hs_term : ∀ (a : A.op _⦋0⦌) (c : C _⦋0⦌), IsTerminalMParamVertex T (s.app (op ⦋0⦌) (a, c)))
    (a : A.op _⦋0⦌) (c : C _⦋0⦌) (x : B _⦋0⦌) :
    Function.Bijective (mParamPhi T (s.app (op ⦋0⦌) (a, c)) x) := by
  have ha : (s.app (op ⦋0⦌) (a, c)).a = a := congrArg Prod.fst (app_congr hs_p (op ⦋0⦌) (a, c))
  refine mParam_counit_bijective T (s.app (op ⦋0⦌) (a, c)) (hs_term a c) (fun c' ↦ ?_) x
  have ha' : (s.app (op ⦋0⦌) (a, c')).a = a := congrArg Prod.fst (app_congr hs_p (op ⦋0⦌) (a, c'))
  have hc' : (s.app (op ⦋0⦌) (a, c')).c = c' := congrArg Prod.snd (app_congr hs_p (op ⦋0⦌) (a, c'))
  have hEq : PullbackSlice (lift (const (A.opObjEquiv (s.app (op ⦋0⦌) (a, c')).a)) (𝟙 B) ≫ T)
        (s.app (op ⦋0⦌) (a, c')).c =
      PullbackSlice (lift (const (A.opObjEquiv (s.app (op ⦋0⦌) (a, c)).a)) (𝟙 B) ≫ T) c' := by
    rw [ha, ha', hc']
  have hgen : ∀ (X Y : SSet.{u}) (hXY : X = Y) (w : X _⦋0⦌),
      X.IsTerminalVertex w → ∃ y : Y _⦋0⦌, Y.IsTerminalVertex y := by
    rintro X _ rfl w hw; exact ⟨w, hw⟩
  exact hgen _ _ hEq (mParamVertexToPullbackSlice T (s.app (op ⦋0⦌) (a, c'))) (hs_term a c')

/-! ### 4. Master equivalence criterion for homotopies into `MParam T` -/

/-- General criterion for `AreNaturallyEquivalent f g` from a homotopy `H : X ⊗ Δ[1] ⟶ Y`
into a quasicategory `Y`: it suffices that every vertex evaluation edge is an isomorphism in
`Y.HomotopyCategory`. -/
theorem areNaturallyEquivalent_of_homotopy {X Y : SSet.{u}} [Quasicategory Y]
    {f g : X ⟶ Y} (H : X ⊗ Δ[1] ⟶ Y)
    (h0 : lift (𝟙 X) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ H = f)
    (h1 : lift (𝟙 X) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ H = g)
    (hiso : ∀ x : X _⦋0⦌, IsIso (HomotopyCategory.homMk (homotopyEvalEdge H h0 h1 x))) :
    AreNaturallyEquivalent f g := by
  let e := ihomEdgeOfHomotopy H h0 h1
  refine (areNaturallyEquivalent_iff f g).2
    ⟨e, (Edge.isEquivalence_ihom_iff e).2 fun x ↦ ?_⟩
  have hedge : (e.map (evalAt x Y)).edge = (homotopyEvalEdge H h0 h1 x).edge := by
    change (evalAt x Y).app (op ⦋1⦌) e.edge = (homotopyEvalEdge H h0 h1 x).edge
    rw [homotopyEvalEdge_edge, ihomEdgeOfHomotopy_edge, evalAt_app_one_ihomObjEquiv_symm]
  refine (Edge.isEquivalence_iff_of_edge_eq
    (e := e.map (evalAt x Y)) (e' := homotopyEvalEdge H h0 h1 x) hedge).2
    ((Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).2 (hiso x))

/-- Given any morphism `L : Δ[1] ⊗ X ⟶ MParam T` whose `0`- and `1`-endpoints at every `x : X _⦋0⦌`
have bijective `mParamPhi`, and whose `A`- and `C`-edges are isomorphisms in `C.HomotopyCategory`,
the induced homotopy `(β_ X Δ[1]).hom ≫ L ≫ bParam T` is a natural equivalence. -/
theorem areNaturallyEquivalent_of_mParam_homotopy [Quasicategory B]
    {X : SSet.{u}} (T : A ⊗ B ⟶ C) (L : (Δ[1] : SSet.{u}) ⊗ X ⟶ MParam T)
    {g₀ g₁ : X ⟶ B}
    (hg₀ : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 X) ≫ L ≫ bParam T = g₀)
    (hg₁ : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 X) ≫ L ≫ bParam T = g₁)
    (hPhi₀ : ∀ (x : X _⦋0⦌) (y : B _⦋0⦌),
      Function.Bijective (mParamPhi T
        ((MParam T).δ 1 (L.app (op ⦋1⦌) (yonedaEquiv (𝟙 Δ[1]), X.σ 0 x))) y))
    (hPhi₁ : ∀ (x : X _⦋0⦌) (y : B _⦋0⦌),
      Function.Bijective (mParamPhi T
        ((MParam T).δ 0 (L.app (op ⦋1⦌) (yonedaEquiv (𝟙 Δ[1]), X.σ 0 x))) y))
    (hIsoA : ∀ (x : X _⦋0⦌) (y : B _⦋0⦌),
      IsIso (HomotopyCategory.homMk
        (edgeFixSecond T y (mParamEdgeA T (L.app (op ⦋1⦌) (yonedaEquiv (𝟙 Δ[1]), X.σ 0 x))))))
    (hIsoC : ∀ x : X _⦋0⦌,
      IsIso (HomotopyCategory.homMk (Edge.mk (X := C)
        (x₀ := ((MParam T).δ 1 (L.app (op ⦋1⦌) (yonedaEquiv (𝟙 Δ[1]), X.σ 0 x))).c)
        (x₁ := ((MParam T).δ 0 (L.app (op ⦋1⦌) (yonedaEquiv (𝟙 Δ[1]), X.σ 0 x))).c)
        (L.app (op ⦋1⦌) (yonedaEquiv (𝟙 Δ[1]), X.σ 0 x)).c rfl rfl))) :
    AreNaturallyEquivalent g₀ g₁ := by
  let H : X ⊗ Δ[1] ⟶ B := (β_ X Δ[1]).hom ≫ L ≫ bParam T
  have hH0 : lift (𝟙 X) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ H = g₀ := by
    have hb : lift (𝟙 X) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ (β_ X Δ[1]).hom =
        lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 X) :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    rw [← Category.assoc, hb, hg₀]
  have hH1 : lift (𝟙 X) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ H = g₁ := by
    have hb : lift (𝟙 X) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ (β_ X Δ[1]).hom =
        lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 X) :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    rw [← Category.assoc, hb, hg₁]
  refine areNaturallyEquivalent_of_homotopy H hH0 hH1 fun x ↦ ?_
  let sE : (MParam T) _⦋1⦌ := L.app (op ⦋1⦌) (yonedaEquiv (𝟙 Δ[1]), X.σ 0 x)
  let eB : B.Edge ((MParam T).δ 1 sE).b ((MParam T).δ 0 sE).b := Edge.mk sE.b rfl rfl
  have hedge : (homotopyEvalEdge H hH0 hH1 x).edge = eB.edge := by
    rw [homotopyEvalEdge_edge]
    have hsw : (β_ X Δ[1]).hom.app (op ⦋1⦌) (X.σ 0 x, yonedaEquiv (𝟙 Δ[1])) =
        (yonedaEquiv (𝟙 Δ[1]), X.σ 0 x) := by
      have h := CartesianMonoidalCategory.hom_ext (β_ X Δ[1]).hom (lift (snd X Δ[1]) (fst X Δ[1]))
        (by simp) (by simp)
      exact congrArg (fun f : X ⊗ Δ[1] ⟶ Δ[1] ⊗ X ↦
        f.app (op ⦋1⦌) (X.σ 0 x, yonedaEquiv (𝟙 Δ[1]))) h
    change (bParam T).app (op ⦋1⦌)
      (L.app (op ⦋1⦌) ((β_ X Δ[1]).hom.app (op ⦋1⦌) (X.σ 0 x, yonedaEquiv (𝟙 Δ[1])))) = sE.b
    rw [hsw]; rfl
  have hiso_eB : IsIso (HomotopyCategory.homMk eB) := by
    refine isIso_of_bijective_comp (HomotopyCategory.homMk eB) fun z ↦ ?_
    obtain ⟨y, rfl⟩ : ∃ y : B _⦋0⦌, z = HomotopyCategory.mk y := ⟨z.as.as, rfl⟩
    have heq : (mParamPhi T ((MParam T).δ 0 sE) y) ∘ (· ≫ HomotopyCategory.homMk eB) =
        (fun m ↦ HomotopyCategory.homMk (edgeFixSecond T y (mParamEdgeA T sE)) ≫ m) ∘
          (fun m ↦ m ≫ HomotopyCategory.homMk (Edge.mk (X := C)
            (x₀ := ((MParam T).δ 1 sE).c) (x₁ := ((MParam T).δ 0 sE).c) sE.c rfl rfl)) ∘
          (mParamPhi T ((MParam T).δ 1 sE) y) := by
      funext u
      exact mParamPhi_comp_of_edge T sE y u
    have hcomp_bij : Function.Bijective
        ((mParamPhi T ((MParam T).δ 0 sE) y) ∘ (· ≫ HomotopyCategory.homMk eB)) := by
      rw [heq]
      let fA := HomotopyCategory.homMk (edgeFixSecond T y (mParamEdgeA T sE))
      let fC := HomotopyCategory.homMk (Edge.mk (X := C)
        (x₀ := ((MParam T).δ 1 sE).c) (x₁ := ((MParam T).δ 0 sE).c) sE.c rfl rfl)
      exact Function.Bijective.comp (@bijective_comp_right_of_isIso _ _ _ _ _ fA (hIsoA x y))
        (Function.Bijective.comp (@bijective_comp_left_of_isIso _ _ _ _ _ fC (hIsoC x))
          (hPhi₀ x y))
    have hbij₁ := hPhi₁ x y
    exact ⟨fun u₁ u₂ h ↦ hcomp_bij.1 (congrArg (mParamPhi T ((MParam T).δ 0 sE) y) h),
      fun w ↦ by
        obtain ⟨u, hu⟩ := hcomp_bij.2 (mParamPhi T ((MParam T).δ 0 sE) y w)
        exact ⟨u, hbij₁.1 hu⟩⟩
  exact ((Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1
    ((Edge.isEquivalence_iff_of_edge_eq hedge).2
      ((Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk eB).2 hiso_eB)))

private lemma delta_one_lift_eq {X Z : SSet.{u}} (L : (Δ[1] : SSet.{u}) ⊗ X ⟶ Z) (x : X _⦋0⦌) :
    Z.δ 1 (L.app (op ⦋1⦌) (yonedaEquiv (𝟙 Δ[1]), X.σ 0 x)) =
      (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 X) ≫ L).app (op ⦋0⦌) x := by
  have hnat := nat_congr L (SimplexCategory.δ (1 : Fin 2)).op (yonedaEquiv (𝟙 Δ[1]), X.σ 0 x)
  refine hnat.symm.trans (congrArg (L.app (op ⦋0⦌)) (Prod.ext ?_ ?_))
  · change (Δ[1] : SSet.{u}).δ 1 (yonedaEquiv (𝟙 Δ[1])) =
      (const (X := X) (stdSimplex.obj₀Equiv.symm 0)).app (op ⦋0⦌) x
    rw [const_app_zero_apply]
    exact stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl
  · exact (Edge.id x).src_eq

private lemma delta_zero_lift_eq {X Z : SSet.{u}} (L : (Δ[1] : SSet.{u}) ⊗ X ⟶ Z) (x : X _⦋0⦌) :
    Z.δ 0 (L.app (op ⦋1⦌) (yonedaEquiv (𝟙 Δ[1]), X.σ 0 x)) =
      (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 X) ≫ L).app (op ⦋0⦌) x := by
  have hnat := nat_congr L (SimplexCategory.δ (0 : Fin 2)).op (yonedaEquiv (𝟙 Δ[1]), X.σ 0 x)
  refine hnat.symm.trans (congrArg (L.app (op ⦋0⦌)) (Prod.ext ?_ ?_))
  · change (Δ[1] : SSet.{u}).δ 0 (yonedaEquiv (𝟙 Δ[1])) =
      (const (X := X) (stdSimplex.obj₀Equiv.symm 1)).app (op ⦋0⦌) x
    rw [const_app_zero_apply]
    exact stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl
  · exact (Edge.id x).tgt_eq

private lemma lift_const_boundary_comp_whisker (X : SSet.{u}) (i : Fin 2) :
    lift (const (boundary.vertex 0 i)) (𝟙 X) ≫ (∂Δ[1].ι ▷ X) =
      lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 X) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp)
  rw [Category.assoc, whiskerRight_fst, ← Category.assoc, lift_fst, lift_fst]
  have hv : ∂Δ[1].ι.app (op ⦋0⦌) (boundary.vertex 0 i) = stdSimplex.obj₀Equiv.symm i := by
    change (boundary.vertex 0 i).val = stdSimplex.obj₀Equiv.symm i
    rw [boundary.vertex_val]
  rw [const_comp, hv]

private lemma isIso_edgeFixSecond_of_degenerate {T : A ⊗ B ⟶ C} (s : (MParam T) _⦋1⦌)
    (a : A.op _⦋0⦌) (ha : s.a = A.op.σ 0 a) (y : B _⦋0⦌) :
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
    change T.app (op ⦋1⦌) (A.opObjEquiv s.a, B.σ 0 y) = C.σ 0 (T.app (op ⦋0⦌) (A.opObjEquiv a, y))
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
  have heq := homMk_conj_eq_of_edge_eq' (edgeFixSecond T y (mParamEdgeA T s))
    (Edge.id (T.app (op ⦋0⦌) (A.opObjEquiv a, y))) rfl rfl
    (congrArg HomotopyCategory.mk hsrc) (congrArg HomotopyCategory.mk htgt.symm) hedge
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, HomotopyCategory.homMk_id] at heq
  rw [heq]
  infer_instance

private lemma isIso_edgeC_of_degenerate (c : C _⦋0⦌) {c₀ c₁ : C _⦋0⦌} (e : C.Edge c₀ c₁)
    (he : e.edge = C.σ 0 c) :
    IsIso (HomotopyCategory.homMk e) := by
  have hsrc : c₀ = c := e.src_eq.symm.trans ((congrArg (C.δ 1) he).trans (Edge.id c).src_eq)
  have htgt : c₁ = c := e.tgt_eq.symm.trans ((congrArg (C.δ 0) he).trans (Edge.id c).tgt_eq)
  subst hsrc htgt
  obtain rfl : e = Edge.id _ := Edge.ext he
  rw [HomotopyCategory.homMk_id]
  infer_instance

/-! ### 5. Fiber adjunctions and uniqueness of terminal sections -/

/-- Each fiber `a : A _⦋0⦌` of a terminal section `s : A.op ⊗ C ⟶ MParam T` yields a right adjoint
`lift (const (opObjEquiv.symm a)) (𝟙 C) ≫ s ≫ bParam T` to `lift (const a) (𝟙 B) ≫ T`. -/
theorem mParam_fiber_isInfinityAdjunction [Quasicategory B] [Quasicategory C]
    {T : A ⊗ B ⟶ C} (s : A.op ⊗ C ⟶ MParam T) (hs_p : s ≫ pParam T = 𝟙 (A.op ⊗ C))
    (hs_term : ∀ (a : A.op _⦋0⦌) (c : C _⦋0⦌), IsTerminalMParamVertex T (s.app (op ⦋0⦌) (a, c)))
    (a : A _⦋0⦌) :
    IsInfinityAdjunction (lift (const a) (𝟙 B) ≫ T)
      (lift (const (A.opObjEquiv.symm a)) (𝟙 C) ≫ s ≫ bParam T) := by
  let aOp : A.op _⦋0⦌ := A.opObjEquiv.symm a
  let Fa : B ⟶ C := lift (const a) (𝟙 B) ≫ T
  have hTermFa : ∀ c : C _⦋0⦌,
      ∃ w : (PullbackSlice Fa c) _⦋0⦌, (PullbackSlice Fa c).IsTerminalVertex w := fun c ↦ by
    have ha : A.opObjEquiv (s.app (op ⦋0⦌) (aOp, c)).a = a := by
      have h := congrArg Prod.fst (app_congr hs_p (op ⦋0⦌) (aOp, c))
      change (s.app (op ⦋0⦌) (aOp, c)).a = aOp at h
      rw [h]; exact Equiv.apply_symm_apply _ _
    have hc : (s.app (op ⦋0⦌) (aOp, c)).c = c :=
      congrArg Prod.snd (app_congr hs_p (op ⦋0⦌) (aOp, c))
    have hgen : ∀ (X Y : SSet.{u}) (hXY : X = Y) (w : X _⦋0⦌),
        X.IsTerminalVertex w → ∃ y : Y _⦋0⦌, Y.IsTerminalVertex y := by
      rintro X _ rfl w hw; exact ⟨w, hw⟩
    exact hgen _ _ (by rw [ha, hc]) (mParamVertexToPullbackSlice T (s.app (op ⦋0⦌) (aOp, c)))
      (hs_term aOp c)
  obtain ⟨t, ht_p, ht_term⟩ := exists_terminalSection_mPlain Fa hTermFa
  let g₀ : C ⟶ MParam T := t ≫ mPlainToMParam T a
  let g₁ : C ⟶ MParam T := lift (const aOp) (𝟙 C) ≫ s
  let base : (Δ[1] : SSet.{u}) ⊗ C ⟶ A.op ⊗ C := snd Δ[1] C ≫ lift (const aOp) (𝟙 C)
  have hcomm : boundaryOneProdDesc g₀ g₁ ≫ pParam T = (∂Δ[1].ι ▷ C) ≫ base := by
    refine boundaryOne_prod_hom_ext ?_ ?_
    · rw [← Category.assoc, lift_const_boundaryOneProdDesc_zero, Category.assoc,
        mPlainToMParam_comp_pParam, ← Category.assoc, ht_p, Category.id_comp,
        ← Category.assoc, lift_const_boundary_comp_whisker]
      dsimp only [base]
      rw [← Category.assoc, lift_snd, Category.id_comp]
    · rw [← Category.assoc, lift_const_boundaryOneProdDesc_one, Category.assoc,
        hs_p, Category.comp_id, ← Category.assoc, lift_const_boundary_comp_whisker]
      dsimp only [base]
      rw [← Category.assoc, lift_snd, Category.id_comp]
  have hterm_b : ∀ c : C _⦋0⦌, IsTerminalMParamVertex T
      ((boundaryOneProdDesc g₀ g₁).app (op ⦋0⦌) (boundary.vertex 0 (Fin.last 1), c)) := fun c ↦ by
    have hv : (boundaryOneProdDesc g₀ g₁).app (op ⦋0⦌) (boundary.vertex 0 (Fin.last 1), c) =
        s.app (op ⦋0⦌) (aOp, c) := by
      have h1 := app_congr (lift_const_boundaryOneProdDesc_one g₀ g₁) (op ⦋0⦌) c
      have h0 : (const (X := C) (boundary.vertex 0 1)).app (op ⦋0⦌) c =
          boundary.vertex 0 (Fin.last 1) := const_app_zero_apply _ c
      change (boundaryOneProdDesc g₀ g₁).app (op ⦋0⦌)
        ((const (X := C) (boundary.vertex 0 1)).app (op ⦋0⦌) c, c) = g₁.app (op ⦋0⦌) c at h1
      rw [h0] at h1
      refine h1.trans ?_
      change s.app (op ⦋0⦌) ((const (X := C) aOp).app (op ⦋0⦌) c, c) = s.app (op ⦋0⦌) (aOp, c)
      rw [const_app_zero_apply]
    rw [hv]; exact hs_term aOp c
  obtain ⟨L, hL_bd, hL_p⟩ := skeletal_terminal_lift_boundary_prod (pParam T)
    (IsTerminalMParamVertex T) (fun m σ₀ τ hp ht ↦ mParam_terminal_fill T m σ₀ τ hp ht)
    0 base (boundaryOneProdDesc g₀ g₁) hcomm hterm_b
  have hL0 : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 C) ≫ L = g₀ := by
    rw [← lift_const_boundary_comp_whisker C 0, Category.assoc, hL_bd,
      lift_const_boundaryOneProdDesc_zero]
  have hL1 : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 C) ≫ L = g₁ := by
    rw [← lift_const_boundary_comp_whisker C 1, Category.assoc, hL_bd,
      lift_const_boundaryOneProdDesc_one]
  have hEq : AreNaturallyEquivalent (t ≫ bPlain Fa) (lift (const aOp) (𝟙 C) ≫ s ≫ bParam T) := by
    refine areNaturallyEquivalent_of_mParam_homotopy T L
      (by rw [← Category.assoc, hL0, Category.assoc, mPlainToMParam_comp_bParam])
      (by rw [← Category.assoc, hL1, Category.assoc])
      (fun c y ↦ ?_) (fun c y ↦ ?_) (fun c y ↦ ?_) (fun c ↦ ?_)
    · rw [delta_one_lift_eq L c, hL0]
      have ht_m : IsTerminalMParamVertex T (g₀.app (op ⦋0⦌) c) :=
        isTerminalMParamVertex_mPlainToMParam T a (t.app (op ⦋0⦌) c) (ht_term c)
      have ha_eq : A.opObjEquiv (g₀.app (op ⦋0⦌) c).a = a := by
        change A.opObjEquiv (A.op.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op aOp) = a
        rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from Subsingleton.elim _ _,
          op_id, A.op.map_id]; exact Equiv.apply_symm_apply _ _
      exact mParam_counit_bijective T (g₀.app (op ⦋0⦌) c) ht_m
        (fun c' ↦ ha_eq.symm ▸ hTermFa c') y
    · rw [delta_zero_lift_eq L c, hL1]
      have hv : g₁.app (op ⦋0⦌) c = s.app (op ⦋0⦌) (aOp, c) := by
        change s.app (op ⦋0⦌) ((const (X := C) aOp).app (op ⦋0⦌) c, c) = s.app (op ⦋0⦌) (aOp, c)
        rw [const_app_zero_apply]
      rw [hv]
      exact mParam_terminalSection_counit_bijective s hs_p hs_term aOp c y
    · have hp := app_congr hL_p (op ⦋1⦌) (yonedaEquiv (𝟙 Δ[1]), C.σ 0 c)
      have ha : (L.app (op ⦋1⦌) (yonedaEquiv (𝟙 Δ[1]), C.σ 0 c)).a = A.op.σ 0 aOp := by
        have h1 := congrArg Prod.fst hp
        change (L.app (op ⦋1⦌) (yonedaEquiv (𝟙 Δ[1]), C.σ 0 c)).a =
          (const (X := C) aOp).app (op ⦋1⦌) (C.σ 0 c) at h1
        refine h1.trans ?_
        change A.op.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op aOp =
          A.op.map (SimplexCategory.σ (0 : Fin 1)).op aOp
        have hconst : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
          ext i; fin_cases i <;> rfl
        rw [hconst]
      exact isIso_edgeFixSecond_of_degenerate _ aOp ha y
    · have hp := app_congr hL_p (op ⦋1⦌) (yonedaEquiv (𝟙 Δ[1]), C.σ 0 c)
      have hc : (L.app (op ⦋1⦌) (yonedaEquiv (𝟙 Δ[1]), C.σ 0 c)).c = C.σ 0 c :=
        congrArg Prod.snd hp
      exact isIso_edgeC_of_degenerate c _ hc
  exact (isInfinityAdjunction_of_terminalSection t ht_p ht_term).of_areNaturallyEquivalent_right hEq

/-- Uniqueness of terminal sections of `MParam T` up to natural equivalence. -/
theorem mParam_terminalSection_unique [Quasicategory B] [Quasicategory C]
    {T : A ⊗ B ⟶ C} (s₁ s₂ : A.op ⊗ C ⟶ MParam T)
    (hs₁_p : s₁ ≫ pParam T = 𝟙 (A.op ⊗ C))
    (hs₁_term : ∀ (a : A.op _⦋0⦌) (c : C _⦋0⦌), IsTerminalMParamVertex T (s₁.app (op ⦋0⦌) (a, c)))
    (hs₂_p : s₂ ≫ pParam T = 𝟙 (A.op ⊗ C))
    (hs₂_term : ∀ (a : A.op _⦋0⦌) (c : C _⦋0⦌), IsTerminalMParamVertex T (s₂.app (op ⦋0⦌) (a, c))) :
    AreNaturallyEquivalent (s₁ ≫ bParam T) (s₂ ≫ bParam T) := by
  let base : (Δ[1] : SSet.{u}) ⊗ (A.op ⊗ C) ⟶ A.op ⊗ C := snd Δ[1] (A.op ⊗ C)
  have hcomm : boundaryOneProdDesc s₁ s₂ ≫ pParam T = (∂Δ[1].ι ▷ (A.op ⊗ C)) ≫ base := by
    refine boundaryOne_prod_hom_ext ?_ ?_
    · rw [← Category.assoc, lift_const_boundaryOneProdDesc_zero, hs₁_p,
        ← Category.assoc, lift_const_boundary_comp_whisker]
      exact (lift_snd _ _).symm
    · rw [← Category.assoc, lift_const_boundaryOneProdDesc_one, hs₂_p,
        ← Category.assoc, lift_const_boundary_comp_whisker]
      exact (lift_snd _ _).symm
  have hterm_b : ∀ p : (A.op ⊗ C) _⦋0⦌, IsTerminalMParamVertex T
      ((boundaryOneProdDesc s₁ s₂).app (op ⦋0⦌) (boundary.vertex 0 (Fin.last 1), p)) := by
    rintro ⟨a, c⟩
    have hv : (boundaryOneProdDesc s₁ s₂).app (op ⦋0⦌)
        (boundary.vertex 0 (Fin.last 1), (a, c)) = s₂.app (op ⦋0⦌) (a, c) := by
      have h1 := app_congr (lift_const_boundaryOneProdDesc_one s₁ s₂) (op ⦋0⦌) (a, c)
      have h0 : (const (X := A.op ⊗ C) (boundary.vertex 0 1)).app (op ⦋0⦌) (a, c) =
          boundary.vertex 0 (Fin.last 1) :=
        const_app_zero_apply (X := A.op ⊗ C) _ (a, c)
      change (boundaryOneProdDesc s₁ s₂).app (op ⦋0⦌)
        ((const (X := A.op ⊗ C) (boundary.vertex 0 1)).app (op ⦋0⦌) (a, c), (a, c)) = _ at h1
      rw [h0] at h1; exact h1
    rw [hv]; exact hs₂_term a c
  obtain ⟨L, hL_bd, hL_p⟩ := skeletal_terminal_lift_boundary_prod (pParam T)
    (IsTerminalMParamVertex T) (fun m σ₀ τ hp ht ↦ mParam_terminal_fill T m σ₀ τ hp ht)
    0 base (boundaryOneProdDesc s₁ s₂) hcomm hterm_b
  have hL0 : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (A.op ⊗ C)) ≫ L = s₁ := by
    rw [← lift_const_boundary_comp_whisker (A.op ⊗ C) 0, Category.assoc, hL_bd,
      lift_const_boundaryOneProdDesc_zero]
  have hL1 : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (A.op ⊗ C)) ≫ L = s₂ := by
    rw [← lift_const_boundary_comp_whisker (A.op ⊗ C) 1, Category.assoc, hL_bd,
      lift_const_boundaryOneProdDesc_one]
  refine areNaturallyEquivalent_of_mParam_homotopy T L
    (by rw [← Category.assoc, hL0]) (by rw [← Category.assoc, hL1])
    (fun ⟨a, c⟩ y ↦ ?_) (fun ⟨a, c⟩ y ↦ ?_) (fun ⟨a, c⟩ y ↦ ?_) (fun ⟨a, c⟩ ↦ ?_)
  · rw [delta_one_lift_eq L (a, c), hL0]
    exact mParam_terminalSection_counit_bijective s₁ hs₁_p hs₁_term a c y
  · rw [delta_zero_lift_eq L (a, c), hL1]
    exact mParam_terminalSection_counit_bijective s₂ hs₂_p hs₂_term a c y
  · have hp := app_congr hL_p (op ⦋1⦌) (yonedaEquiv (𝟙 Δ[1]), (A.op ⊗ C).σ 0 (a, c))
    exact isIso_edgeFixSecond_of_degenerate _ a (congrArg Prod.fst hp) y
  · have hp := app_congr hL_p (op ⦋1⦌) (yonedaEquiv (𝟙 Δ[1]), (A.op ⊗ C).σ 0 (a, c))
    exact isIso_edgeC_of_degenerate c _ (congrArg Prod.snd hp)

/-! ### 6. Step A: Precomposition in the contravariant variable -/

private lemma opObjEquiv_opFunctor_map {X Y : SSet.{u}} (u : X ⟶ Y) (n : ℕ) (x : X.op _⦋n⦌) :
    Y.opObjEquiv ((opFunctor.map u).app (op ⦋n⦌) x) = u.app (op ⦋n⦌) (X.opObjEquiv x) := by
  rfl

/-- Pull back a section `s : A.op ⊗ C ⟶ MParam T` along `u : A' ⟶ A` to a section of
`MParam ((u ⊗ₘ 𝟙 B) ≫ T)`. -/
@[expose] def mParamPullbackLeft {A' : SSet.{u}} (u : A' ⟶ A) (T : A ⊗ B ⟶ C)
    (s : A.op ⊗ C ⟶ MParam T) (hs_p : s ≫ pParam T = 𝟙 (A.op ⊗ C)) :
    A'.op ⊗ C ⟶ MParam ((u ⊗ₘ 𝟙 B) ≫ T) where
  app m := TypeCat.ofHom fun ⟨a', c⟩ ↦
    let w : MParamSimplex T m.unop.len := s.app m ((opFunctor.map u).app m a', c)
    { a := a'
      b := w.b
      c := c
      h := w.h
      left_eq := by
        have hwa : w.a = (opFunctor.map u).app m a' :=
          congrArg Prod.fst (app_congr hs_p m ((opFunctor.map u).app m a', c))
        rw [w.left_eq, ← Category.assoc _ (u ⊗ₘ 𝟙 B) T]
        refine congrArg (· ≫ T) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
        · rw [lift_fst, Category.assoc, tensorHom_fst, ← Category.assoc (lift _ _), lift_fst]
          rw [Category.assoc, Category.assoc]
          congr 2
          rcases m with ⟨m⟩
          induction m using SimplexCategory.rec with | _ n
          apply yonedaEquiv.injective
          exact (Equiv.apply_symm_apply yonedaEquiv (A.opObjEquiv w.a)).trans <|
            (congrArg A.opObjEquiv hwa).trans <|
            (opObjEquiv_opFunctor_map u n a').trans <|
            (congrArg (u.app (op ⦋n⦌)) (Equiv.apply_symm_apply _ _).symm).trans
            (yonedaEquiv_comp _ _).symm
        · rw [lift_snd, Category.assoc, tensorHom_snd, ← Category.assoc (lift _ _), lift_snd,
            Category.comp_id]
      right_eq := by
        have hwc : w.c = c :=
          congrArg Prod.snd (app_congr hs_p m ((opFunctor.map u).app m a', c))
        exact w.right_eq.trans
          (congrArg (fun x ↦ (stdSimplex.isoNerve m.unop.len).inv ≫ yonedaEquiv.symm x) hwc) }
  naturality m n φ := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨a', c⟩ ↦ MParamSimplex.ext rfl ?_ rfl ?_
    · have hnat := nat_congr s φ ((opFunctor.map u).app m a', c)
      have hunat := nat_congr (opFunctor.map u) φ a'
      change (s.app n ((opFunctor.map u).app n (A'.op.map φ a'), C.map φ c)).b =
        B.map φ (s.app m ((opFunctor.map u).app m a', c)).b
      rw [hunat]; exact congrArg MParamSimplex.b hnat
    · have hnat := nat_congr s φ ((opFunctor.map u).app m a', c)
      have hunat := nat_congr (opFunctor.map u) φ a'
      change (s.app n ((opFunctor.map u).app n (A'.op.map φ a'), C.map φ c)).h =
        nerveMap (QPoset.map.{u} φ.unop).monotone.functor ≫
          (s.app m ((opFunctor.map u).app m a', c)).h
      rw [hunat]; exact congrArg MParamSimplex.h hnat

@[simp]
lemma mParamPullbackLeft_comp_pParam {A' : SSet.{u}} (u : A' ⟶ A) (T : A ⊗ B ⟶ C)
    (s : A.op ⊗ C ⟶ MParam T) (hs_p : s ≫ pParam T = 𝟙 (A.op ⊗ C)) :
    mParamPullbackLeft u T s hs_p ≫ pParam ((u ⊗ₘ 𝟙 B) ≫ T) = 𝟙 (A'.op ⊗ C) := rfl

@[simp]
lemma mParamPullbackLeft_comp_bParam {A' : SSet.{u}} (u : A' ⟶ A) (T : A ⊗ B ⟶ C)
    (s : A.op ⊗ C ⟶ MParam T) (hs_p : s ≫ pParam T = 𝟙 (A.op ⊗ C)) :
    mParamPullbackLeft u T s hs_p ≫ bParam ((u ⊗ₘ 𝟙 B) ≫ T) =
      (opFunctor.map u ⊗ₘ 𝟙 C) ≫ s ≫ bParam T := rfl

private lemma mParamPullbackLeft_app_zero_a {A' : SSet.{u}} (u : A' ⟶ A) (T : A ⊗ B ⟶ C)
    (s : A.op ⊗ C ⟶ MParam T) (hs_p : s ≫ pParam T = 𝟙 (A.op ⊗ C))
    (a' : A'.op _⦋0⦌) (c : C _⦋0⦌) :
    ((mParamPullbackLeft u T s hs_p).app (op ⦋0⦌) (a', c)).a = a' := rfl

private lemma mParamPullbackLeft_app_zero_b {A' : SSet.{u}} (u : A' ⟶ A) (T : A ⊗ B ⟶ C)
    (s : A.op ⊗ C ⟶ MParam T) (hs_p : s ≫ pParam T = 𝟙 (A.op ⊗ C))
    (a' : A'.op _⦋0⦌) (c : C _⦋0⦌) :
    ((mParamPullbackLeft u T s hs_p).app (op ⦋0⦌) (a', c)).b =
      (s.app (op ⦋0⦌) ((opFunctor.map u).app (op ⦋0⦌) a', c)).b := rfl

private lemma mParamPullbackLeft_app_zero_c {A' : SSet.{u}} (u : A' ⟶ A) (T : A ⊗ B ⟶ C)
    (s : A.op ⊗ C ⟶ MParam T) (hs_p : s ≫ pParam T = 𝟙 (A.op ⊗ C))
    (a' : A'.op _⦋0⦌) (c : C _⦋0⦌) :
    ((mParamPullbackLeft u T s hs_p).app (op ⦋0⦌) (a', c)).c = c := rfl

private lemma mParamPullbackLeft_app_zero_h {A' : SSet.{u}} (u : A' ⟶ A) (T : A ⊗ B ⟶ C)
    (s : A.op ⊗ C ⟶ MParam T) (hs_p : s ≫ pParam T = 𝟙 (A.op ⊗ C))
    (a' : A'.op _⦋0⦌) (c : C _⦋0⦌) :
    ((mParamPullbackLeft u T s hs_p).app (op ⦋0⦌) (a', c)).h =
      (s.app (op ⦋0⦌) ((opFunctor.map u).app (op ⦋0⦌) a', c)).h := rfl

lemma isTerminalMParamVertex_mParamPullbackLeft {A' : SSet.{u}} (u : A' ⟶ A) (T : A ⊗ B ⟶ C)
    (s : A.op ⊗ C ⟶ MParam T) (hs_p : s ≫ pParam T = 𝟙 (A.op ⊗ C))
    (hs_term : ∀ (a : A.op _⦋0⦌) (c : C _⦋0⦌), IsTerminalMParamVertex T (s.app (op ⦋0⦌) (a, c)))
    (a' : A'.op _⦋0⦌) (c : C _⦋0⦌) :
    IsTerminalMParamVertex ((u ⊗ₘ 𝟙 B) ≫ T)
      ((mParamPullbackLeft u T s hs_p).app (op ⦋0⦌) (a', c)) := by
  let a : A.op _⦋0⦌ := (opFunctor.map u).app (op ⦋0⦌) a'
  let w := s.app (op ⦋0⦌) (a, c)
  let v := (mParamPullbackLeft u T s hs_p).app (op ⦋0⦌) (a', c)
  have hva : v.a = a' := mParamPullbackLeft_app_zero_a u T s hs_p a' c
  have hvc : v.c = c := mParamPullbackLeft_app_zero_c u T s hs_p a' c
  have hwa : w.a = a := congrArg Prod.fst (app_congr hs_p (op ⦋0⦌) (a, c))
  have hwc : w.c = c := congrArg Prod.snd (app_congr hs_p (op ⦋0⦌) (a, c))
  have hF : lift (const (A'.opObjEquiv v.a)) (𝟙 B) ≫ (u ⊗ₘ 𝟙 B) ≫ T =
      lift (const (A.opObjEquiv w.a)) (𝟙 B) ≫ T := by
    rw [← Category.assoc _ (u ⊗ₘ 𝟙 B) T]
    refine congrArg (· ≫ T) (CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp))
    calc (lift (const (A'.opObjEquiv v.a)) (𝟙 B) ≫ (u ⊗ₘ 𝟙 B)) ≫ fst A B
        = (lift (const (A'.opObjEquiv a')) (𝟙 B) ≫ (u ⊗ₘ 𝟙 B)) ≫ fst A B :=
          congrArg (fun z ↦ (lift (const (A'.opObjEquiv z)) (𝟙 B) ≫ (u ⊗ₘ 𝟙 B)) ≫ fst A B) hva
      _ = lift (const (A'.opObjEquiv a')) (𝟙 B) ≫ (fst A' B ≫ u) := by
          rw [Category.assoc, tensorHom_fst]
      _ = const (A'.opObjEquiv a') ≫ u := by rw [← Category.assoc, lift_fst]
      _ = const (A.opObjEquiv a) := by
          rw [const_comp]; exact congrArg const (opObjEquiv_opFunctor_map u 0 a').symm
      _ = const (A.opObjEquiv w.a) := congrArg (fun z ↦ const (A.opObjEquiv z)) hwa.symm
      _ = lift (const (A.opObjEquiv w.a)) (𝟙 B) ≫ fst A B := (lift_fst _ _).symm
  have hc : v.c = w.c := hvc.trans hwc.symm
  change (PullbackSlice _ _).IsTerminalVertex _
  have hgen : ∀ (X Y : SSet.{u}) (hXY : Y = X) (x : X _⦋0⦌) (y : Y _⦋0⦌),
      x = (eqToHom hXY).app (op ⦋0⦌) y → Y.IsTerminalVertex y → X.IsTerminalVertex x := by
    rintro X _ rfl x y rfl hy; exact hy
  refine hgen _ _ (by rw [hF, hc])
    (mParamVertexToPullbackSlice ((u ⊗ₘ 𝟙 B) ≫ T) v)
    (mParamVertexToPullbackSlice T w) ?_ (hs_term a c)
  refine pullbackSlice_vertex_eq_eqToHom hF hc
    (mParamVertexToPullbackSlice ((u ⊗ₘ 𝟙 B) ≫ T) v)
    (mParamVertexToPullbackSlice T w) ?_ ?_
  · rw [pullback_fst_mParamVertexToPullbackSlice, pullback_fst_mParamVertexToPullbackSlice]
    exact mParamPullbackLeft_app_zero_b u T s hs_p a' c
  · rw [pullback_snd_mParamVertexToPullbackSlice, pullback_snd_mParamVertexToPullbackSlice]
    rw [mParamPullbackLeft_app_zero_h u T s hs_p a' c]

/-- **Step A**: precomposing `T : A ⊗ B ⟶ C` in its first variable by `u : A' ⟶ A` corresponds
to precomposing the parametrized right adjoint by `opFunctor.map u ⊗ₘ 𝟙 C`. -/
theorem mParam_precomp_left [Quasicategory B] [Quasicategory C]
    {A' : SSet.{u}} (u : A' ⟶ A) (T : A ⊗ B ⟶ C)
    (s : A.op ⊗ C ⟶ MParam T) (hs_p : s ≫ pParam T = 𝟙 (A.op ⊗ C))
    (hs_term : ∀ (a : A.op _⦋0⦌) (c : C _⦋0⦌), IsTerminalMParamVertex T (s.app (op ⦋0⦌) (a, c)))
    (s' : A'.op ⊗ C ⟶ MParam ((u ⊗ₘ 𝟙 B) ≫ T))
    (hs'_p : s' ≫ pParam ((u ⊗ₘ 𝟙 B) ≫ T) = 𝟙 (A'.op ⊗ C))
    (hs'_term : ∀ (a' : A'.op _⦋0⦌) (c : C _⦋0⦌),
      IsTerminalMParamVertex ((u ⊗ₘ 𝟙 B) ≫ T) (s'.app (op ⦋0⦌) (a', c))) :
    AreNaturallyEquivalent (s' ≫ bParam ((u ⊗ₘ 𝟙 B) ≫ T))
      ((opFunctor.map u ⊗ₘ 𝟙 C) ≫ s ≫ bParam T) := by
  have h := mParam_terminalSection_unique s' (mParamPullbackLeft u T s hs_p) hs'_p hs'_term
    (mParamPullbackLeft_comp_pParam u T s hs_p)
    (isTerminalMParamVertex_mParamPullbackLeft u T s hs_p hs_term)
  rwa [mParamPullbackLeft_comp_bParam] at h

/-! ### 7. Step B: Invariance under natural equivalence of the bifunctor -/

private lemma opFunctor_map_const_stdSimplex_one' (X : SSet.{u}) (e : Fin 2) :
    const (X := X.op) (stdSimplex.obj₀Equiv.symm e.rev) ≫ (stdSimplex.opIso ⦋1⦌).inv =
      opFunctor.map (const (X := X) (stdSimplex.obj₀Equiv.symm e)) := by
  rw [← cancel_mono (stdSimplex.opIso ⦋1⦌).hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  have h := stdSimplex.opFunctor_map_const_comp_opIso_hom (X := X) (n := 1) e
  have hc (i : Fin 2) : stdSimplex.const 1 i (op ⦋0⦌) = stdSimplex.obj₀Equiv.symm i := by
    ext j; fin_cases j; rfl
  rw [hc e, hc e.rev] at h
  exact h.symm

private lemma whiskerLeft_stdSimplex_map_δ_one' (X : SSet.{u}) :
    X ◁ SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) =
      fst X Δ[0] ≫ lift (𝟙 X) (const (stdSimplex.obj₀Equiv.symm 0)) := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  have h0 : SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) =
      const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0) :=
    yonedaEquiv.injective (stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl)
  rw [whiskerLeft_snd, Category.assoc, lift_snd, h0, comp_const, comp_const]

private lemma whiskerLeft_stdSimplex_map_δ_zero' (X : SSet.{u}) :
    X ◁ SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) =
      fst X Δ[0] ≫ lift (𝟙 X) (const (stdSimplex.obj₀Equiv.symm 1)) := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  have h1 : SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) =
      const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 1) :=
    yonedaEquiv.injective (stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl)
  rw [whiskerLeft_snd, Category.assoc, lift_snd, h1, comp_const, comp_const]

private lemma lift_const_pair_eq_comp_tensor {A B : SSet.{u}} (a : A _⦋0⦌) (k : Fin 2) :
    lift (const (X := B) ((a, stdSimplex.obj₀Equiv.symm k) : (A ⊗ Δ[1]) _⦋0⦌)) (𝟙 B) =
      lift (const a) (𝟙 B) ≫ (lift (𝟙 A) (const (stdSimplex.obj₀Equiv.symm k)) ⊗ₘ 𝟙 B) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [lift_fst, Category.assoc, tensorHom_fst, ← Category.assoc, lift_fst, const_comp]
    refine congrArg (const (X := B)) ?_
    exact ((lift_app_apply (𝟙 A) (const (X := A) (stdSimplex.obj₀Equiv.symm k)) a).trans
      (Prod.ext rfl (const_app_zero_apply (X := A) _ a))).symm
  · rw [lift_snd, Category.assoc, tensorHom_snd, ← Category.assoc, lift_snd, Category.comp_id]

/-- **Step B**: naturally equivalent bifunctors `T₁ ≃ T₂ : A ⊗ B ⟶ C` have naturally equivalent
parametrized right adjoints. -/
theorem mParam_equiv_bifunctor [Quasicategory B] [Quasicategory C]
    {T₁ T₂ : A ⊗ B ⟶ C} (hEq : AreNaturallyEquivalent T₁ T₂)
    (s₁ : A.op ⊗ C ⟶ MParam T₁) (hs₁_p : s₁ ≫ pParam T₁ = 𝟙 (A.op ⊗ C))
    (hs₁_term : ∀ (a : A.op _⦋0⦌) (c : C _⦋0⦌),
      IsTerminalMParamVertex T₁ (s₁.app (op ⦋0⦌) (a, c)))
    (s₂ : A.op ⊗ C ⟶ MParam T₂) (hs₂_p : s₂ ≫ pParam T₂ = 𝟙 (A.op ⊗ C))
    (hs₂_term : ∀ (a : A.op _⦋0⦌) (c : C _⦋0⦌),
      IsTerminalMParamVertex T₂ (s₂.app (op ⦋0⦌) (a, c))) :
    AreNaturallyEquivalent (s₁ ≫ bParam T₁) (s₂ ≫ bParam T₂) := by
  obtain ⟨e, he⟩ := (areNaturallyEquivalent_iff T₁ T₂).1 hEq
  let H : (A ⊗ B) ⊗ Δ[1] ⟶ C := ihomObjEquiv (A ⊗ B) C e.edge
  have hH0 : lift (𝟙 (A ⊗ B)) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ H = T₁ := by
    rw [← cancel_epi (fst (A ⊗ B) Δ[0]), ← Category.assoc, ← whiskerLeft_stdSimplex_map_δ_one']
    have hm := ihomObjEquiv_map (K := A ⊗ B) (X := C) (SimplexCategory.δ (1 : Fin 2)) e.edge
    change (A ⊗ B) ◁ SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ H = _
    rw [← hm]
    change ihomObjEquiv (A ⊗ B) C (((ihom (A ⊗ B)).obj C).δ 1 e.edge) = _
    rw [e.src_eq, ihomObjEquiv_ihomObj₀Equiv_symm]
  have hH1 : lift (𝟙 (A ⊗ B)) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ H = T₂ := by
    rw [← cancel_epi (fst (A ⊗ B) Δ[0]), ← Category.assoc, ← whiskerLeft_stdSimplex_map_δ_zero']
    have hm := ihomObjEquiv_map (K := A ⊗ B) (X := C) (SimplexCategory.δ (0 : Fin 2)) e.edge
    change (A ⊗ B) ◁ SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ H = _
    rw [← hm]
    change ihomObjEquiv (A ⊗ B) C (((ihom (A ⊗ B)).obj C).δ 0 e.edge) = _
    rw [e.tgt_eq, ihomObjEquiv_ihomObj₀Equiv_symm]
  let reassoc : (A ⊗ Δ[1]) ⊗ B ⟶ (A ⊗ B) ⊗ Δ[1] :=
    lift (lift (fst (A ⊗ Δ[1]) B ≫ fst A Δ[1]) (snd (A ⊗ Δ[1]) B))
      (fst (A ⊗ Δ[1]) B ≫ snd A Δ[1])
  let T' : (A ⊗ Δ[1]) ⊗ B ⟶ C := reassoc ≫ H
  let i₀ : A ⟶ A ⊗ Δ[1] := lift (𝟙 A) (const (stdSimplex.obj₀Equiv.symm 0))
  let i₁ : A ⟶ A ⊗ Δ[1] := lift (𝟙 A) (const (stdSimplex.obj₀Equiv.symm 1))
  have hT'0 : (i₀ ⊗ₘ 𝟙 B) ≫ T' = T₁ := by
    have hr : (i₀ ⊗ₘ 𝟙 B) ≫ reassoc = lift (𝟙 (A ⊗ B)) (const (stdSimplex.obj₀Equiv.symm 0)) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · simp [reassoc, i₀]
        · simp [reassoc, i₀]
      · simp [reassoc, i₀, comp_const]
    rw [← Category.assoc, hr, hH0]
  have hT'1 : (i₁ ⊗ₘ 𝟙 B) ≫ T' = T₂ := by
    have hr : (i₁ ⊗ₘ 𝟙 B) ≫ reassoc = lift (𝟙 (A ⊗ B)) (const (stdSimplex.obj₀Equiv.symm 1)) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · simp [reassoc, i₁]
        · simp [reassoc, i₁]
      · simp [reassoc, i₁, comp_const]
    rw [← Category.assoc, hr, hH1]
  have hTerm' : ∀ (p : (A ⊗ Δ[1]) _⦋0⦌) (c : C _⦋0⦌),
      ∃ w : (PullbackSlice (lift (const p) (𝟙 B) ≫ T') c) _⦋0⦌,
        (PullbackSlice (lift (const p) (𝟙 B) ≫ T') c).IsTerminalVertex w := by
    rintro ⟨a, t⟩ c
    have hcase : t = stdSimplex.obj₀Equiv.symm 0 ∨ t = stdSimplex.obj₀Equiv.symm 1 := by
      obtain ⟨k, hk⟩ : ∃ k : Fin 2, t = stdSimplex.obj₀Equiv.symm k :=
        ⟨stdSimplex.obj₀Equiv t, (Equiv.symm_apply_apply _ _).symm⟩
      subst hk; fin_cases k
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hcase with rfl | rfl
    · have hF : lift (const (a, stdSimplex.obj₀Equiv.symm 0)) (𝟙 B) ≫ T' =
          lift (const a) (𝟙 B) ≫ T₁ := by
        rw [lift_const_pair_eq_comp_tensor a 0]
        exact (Category.assoc _ _ _).trans (congrArg (lift (const a) (𝟙 B) ≫ ·) hT'0)
      have ha : A.opObjEquiv (s₁.app (op ⦋0⦌) (A.opObjEquiv.symm a, c)).a = a := by
        have h := congrArg Prod.fst (app_congr hs₁_p (op ⦋0⦌) (A.opObjEquiv.symm a, c))
        change (s₁.app (op ⦋0⦌) (A.opObjEquiv.symm a, c)).a = A.opObjEquiv.symm a at h
        rw [h]; exact Equiv.apply_symm_apply _ _
      have hc : (s₁.app (op ⦋0⦌) (A.opObjEquiv.symm a, c)).c = c :=
        congrArg Prod.snd (app_congr hs₁_p (op ⦋0⦌) (A.opObjEquiv.symm a, c))
      have hgen : ∀ (X Y : SSet.{u}) (hXY : X = Y) (w : X _⦋0⦌),
          X.IsTerminalVertex w → ∃ y : Y _⦋0⦌, Y.IsTerminalVertex y := by
        rintro X _ rfl w hw; exact ⟨w, hw⟩
      exact hgen _ _ (by rw [ha, hc, ← hF])
        (mParamVertexToPullbackSlice T₁ (s₁.app (op ⦋0⦌) (A.opObjEquiv.symm a, c)))
        (hs₁_term (A.opObjEquiv.symm a) c)
    · have hF : lift (const (a, stdSimplex.obj₀Equiv.symm 1)) (𝟙 B) ≫ T' =
          lift (const a) (𝟙 B) ≫ T₂ := by
        rw [lift_const_pair_eq_comp_tensor a 1]
        exact (Category.assoc _ _ _).trans (congrArg (lift (const a) (𝟙 B) ≫ ·) hT'1)
      have ha : A.opObjEquiv (s₂.app (op ⦋0⦌) (A.opObjEquiv.symm a, c)).a = a := by
        have h := congrArg Prod.fst (app_congr hs₂_p (op ⦋0⦌) (A.opObjEquiv.symm a, c))
        change (s₂.app (op ⦋0⦌) (A.opObjEquiv.symm a, c)).a = A.opObjEquiv.symm a at h
        rw [h]; exact Equiv.apply_symm_apply _ _
      have hc : (s₂.app (op ⦋0⦌) (A.opObjEquiv.symm a, c)).c = c :=
        congrArg Prod.snd (app_congr hs₂_p (op ⦋0⦌) (A.opObjEquiv.symm a, c))
      have hgen : ∀ (X Y : SSet.{u}) (hXY : X = Y) (w : X _⦋0⦌),
          X.IsTerminalVertex w → ∃ y : Y _⦋0⦌, Y.IsTerminalVertex y := by
        rintro X _ rfl w hw; exact ⟨w, hw⟩
      exact hgen _ _ (by rw [ha, hc, ← hF])
        (mParamVertexToPullbackSlice T₂ (s₂.app (op ⦋0⦌) (A.opObjEquiv.symm a, c)))
        (hs₂_term (A.opObjEquiv.symm a) c)
  obtain ⟨s', hs'_p, hs'_term⟩ := exists_terminalSection_mParam T' hTerm'
  let μ : A.op ⊗ Δ[1] ⟶ (A ⊗ Δ[1]).op :=
    (𝟙 A.op ⊗ₘ (stdSimplex.opIso ⦋1⦌).inv) ≫ Functor.LaxMonoidal.μ opFunctor A Δ[1]
  have hμ0 : lift (𝟙 A.op) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ μ = opFunctor.map i₁ := by
    have h1 : lift (𝟙 A.op) (const (stdSimplex.obj₀Equiv.symm 0)) ≫
        (𝟙 A.op ⊗ₘ (stdSimplex.opIso ⦋1⦌).inv) =
        lift (𝟙 A.op) (opFunctor.map (const (X := A) (stdSimplex.obj₀Equiv.symm 1))) := by
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
      have hrev : (1 : Fin 2).rev = 0 := by decide
      have hc := opFunctor_map_const_stdSimplex_one' A 1
      rw [hrev] at hc; simpa using hc
    rw [← Category.assoc, h1]; ext ⟨n⟩ a; rfl
  have hμ1 : lift (𝟙 A.op) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ μ = opFunctor.map i₀ := by
    have h1 : lift (𝟙 A.op) (const (stdSimplex.obj₀Equiv.symm 1)) ≫
        (𝟙 A.op ⊗ₘ (stdSimplex.opIso ⦋1⦌).inv) =
        lift (𝟙 A.op) (opFunctor.map (const (X := A) (stdSimplex.obj₀Equiv.symm 0))) := by
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
      have hrev : (0 : Fin 2).rev = 1 := by decide
      have hc := opFunctor_map_const_stdSimplex_one' A 0
      rw [hrev] at hc; simpa using hc
    rw [← Category.assoc, h1]; ext ⟨n⟩ a; rfl
  let baseL : (Δ[1] : SSet.{u}) ⊗ (A.op ⊗ C) ⟶ (A ⊗ Δ[1]).op ⊗ C :=
    lift (lift (snd Δ[1] (A.op ⊗ C) ≫ fst A.op C) (fst Δ[1] (A.op ⊗ C)) ≫ μ)
      (snd Δ[1] (A.op ⊗ C) ≫ snd A.op C)
  let L : (Δ[1] : SSet.{u}) ⊗ (A.op ⊗ C) ⟶ MParam T' := baseL ≫ s'
  have hbL0 : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (A.op ⊗ C)) ≫ baseL =
      opFunctor.map i₁ ⊗ₘ 𝟙 C := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp [baseL])
    simp only [baseL, lift_fst, Category.assoc]
    have h1 : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (A.op ⊗ C)) ≫
        lift (snd Δ[1] (A.op ⊗ C) ≫ fst A.op C) (fst Δ[1] (A.op ⊗ C)) =
        fst A.op C ≫ lift (𝟙 A.op) (const (stdSimplex.obj₀Equiv.symm 0)) :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [comp_const])
    rw [← Category.assoc, h1, Category.assoc, hμ0]; simp
  have hbL1 : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (A.op ⊗ C)) ≫ baseL =
      opFunctor.map i₀ ⊗ₘ 𝟙 C := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp [baseL])
    simp only [baseL, lift_fst, Category.assoc]
    have h1 : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (A.op ⊗ C)) ≫
        lift (snd Δ[1] (A.op ⊗ C) ≫ fst A.op C) (fst Δ[1] (A.op ⊗ C)) =
        fst A.op C ≫ lift (𝟙 A.op) (const (stdSimplex.obj₀Equiv.symm 1)) :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [comp_const])
    rw [← Category.assoc, h1, Category.assoc, hμ1]; simp
  have hmid : AreNaturallyEquivalent
      ((opFunctor.map i₁ ⊗ₘ 𝟙 C) ≫ s' ≫ bParam T')
      ((opFunctor.map i₀ ⊗ₘ 𝟙 C) ≫ s' ≫ bParam T') := by
    refine areNaturallyEquivalent_of_mParam_homotopy T' L
      (by rw [← Category.assoc, ← Category.assoc, hbL0, Category.assoc])
      (by rw [← Category.assoc, ← Category.assoc, hbL1, Category.assoc])
      (fun ⟨aOp, c⟩ y ↦ ?_) (fun ⟨aOp, c⟩ y ↦ ?_) (fun ⟨aOp, c⟩ y ↦ ?_) (fun ⟨aOp, c⟩ ↦ ?_)
    · rw [delta_one_lift_eq L (aOp, c)]
      have h1 : (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (A.op ⊗ C)) ≫ L).app (op ⦋0⦌)
            (aOp, c) =
          s'.app (op ⦋0⦌) ((opFunctor.map i₁).app (op ⦋0⦌) aOp, c) := by
        change (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (A.op ⊗ C)) ≫ baseL ≫ s').app
          (op ⦋0⦌) (aOp, c) = _
        rw [← Category.assoc, hbL0]; rfl
      rw [h1]
      exact mParam_terminalSection_counit_bijective s' hs'_p hs'_term _ c y
    · rw [delta_zero_lift_eq L (aOp, c)]
      have h1 : (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (A.op ⊗ C)) ≫ L).app (op ⦋0⦌)
            (aOp, c) =
          s'.app (op ⦋0⦌) ((opFunctor.map i₀).app (op ⦋0⦌) aOp, c) := by
        change (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (A.op ⊗ C)) ≫ baseL ≫ s').app
          (op ⦋0⦌) (aOp, c) = _
        rw [← Category.assoc, hbL1]; rfl
      rw [h1]
      exact mParam_terminalSection_counit_bijective s' hs'_p hs'_term _ c y
    · let sE := L.app (op ⦋1⦌) (yonedaEquiv (𝟙 Δ[1]), (A.op ⊗ C).σ 0 (aOp, c))
      have hp := app_congr hs'_p (op ⦋1⦌)
        (baseL.app (op ⦋1⦌) (yonedaEquiv (𝟙 Δ[1]), (A.op ⊗ C).σ 0 (aOp, c)))
      have haE : sE.a = μ.app (op ⦋1⦌) (A.op.σ 0 aOp, yonedaEquiv (𝟙 Δ[1])) :=
        congrArg Prod.fst hp
      have hop : (A ⊗ Δ[1]).opObjEquiv sE.a =
          (A.σ 0 (A.opObjEquiv aOp), yonedaEquiv (𝟙 Δ[1])) := by
        rw [haE]
        refine Prod.ext ?_ ?_
        · have hσ : A.op.σ 0 aOp = A.opObjEquiv.symm (A.σ 0 (A.opObjEquiv aOp)) := by simp
          change A.opObjEquiv (A.op.σ 0 aOp) = A.σ 0 (A.opObjEquiv aOp)
          rw [hσ, Equiv.apply_symm_apply]
        · change Δ[1].opObjEquiv ((stdSimplex.opIso ⦋1⦌).inv.app (op ⦋1⦌)
            (yonedaEquiv (𝟙 Δ[1]))) = yonedaEquiv (𝟙 Δ[1])
          ext j
          rw [stdSimplex.opIso_inv_app_hom_apply, stdSimplex.opObjEquiv_opObjEquiv_symm_apply]
          rw [← stdSimplex.objEquiv_toOrderHom_apply, ← stdSimplex.objEquiv_toOrderHom_apply,
            stdSimplex.objEquiv_yonedaEquiv_id]
          simp
      have hedge : (edgeFixSecond T' y (mParamEdgeA T' sE)).edge =
          (e.map (evalAt (A.opObjEquiv aOp, y) C)).edge := by
        change T'.app (op ⦋1⦌) ((A ⊗ Δ[1]).opObjEquiv sE.a, B.σ 0 y) =
          (evalAt (A.opObjEquiv aOp, y) C).app (op ⦋1⦌) e.edge
        have hre : T'.app (op ⦋1⦌)
            ((A.σ 0 (A.opObjEquiv aOp), yonedaEquiv (𝟙 Δ[1])), B.σ 0 y) =
            H.app (op ⦋1⦌) (((A ⊗ B).σ 0 ((A.opObjEquiv aOp, y) : (A ⊗ B) _⦋0⦌),
              yonedaEquiv (𝟙 Δ[1])) : ((A ⊗ B) ⊗ Δ[1]) _⦋1⦌) := rfl
        exact (congrArg (fun p : (A ⊗ Δ[1]) _⦋1⦌ ↦ T'.app (op ⦋1⦌) (p, B.σ 0 y)) hop).trans
          (hre.trans (evalAt_app_one ((A.opObjEquiv aOp, y) : (A ⊗ B) _⦋0⦌) e.edge).symm)
      have hev : (e.map (evalAt (A.opObjEquiv aOp, y) C)).IsEquivalence :=
        (Edge.isEquivalence_ihom_iff e).1 he (A.opObjEquiv aOp, y)
      exact (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1
        ((Edge.isEquivalence_iff_of_edge_eq hedge).2 hev)
    · have hp := app_congr hs'_p (op ⦋1⦌)
        (baseL.app (op ⦋1⦌) (yonedaEquiv (𝟙 Δ[1]), (A.op ⊗ C).σ 0 (aOp, c)))
      exact isIso_edgeC_of_degenerate c _ (congrArg Prod.snd hp)
  have hpull : ∀ (j : A ⟶ A ⊗ Δ[1]) (T₀ : A ⊗ B ⟶ C) (hTj : (j ⊗ₘ 𝟙 B) ≫ T' = T₀)
      (s₀ : A.op ⊗ C ⟶ MParam T₀),
      s₀ ≫ pParam T₀ = 𝟙 (A.op ⊗ C) →
      (∀ (a : A.op _⦋0⦌) (c : C _⦋0⦌), IsTerminalMParamVertex T₀ (s₀.app (op ⦋0⦌) (a, c))) →
      AreNaturallyEquivalent (s₀ ≫ bParam T₀) ((opFunctor.map j ⊗ₘ 𝟙 C) ≫ s' ≫ bParam T') := by
    rintro j _ rfl s₀ hs₀_p hs₀_term
    exact mParam_precomp_left j T' s' hs'_p hs'_term s₀ hs₀_p hs₀_term
  have h1 := hpull i₀ T₁ hT'0 s₁ hs₁_p hs₁_term
  have h2 := hpull i₁ T₂ hT'1 s₂ hs₂_p hs₂_term
  exact (h1.trans hmid.symm).trans h2.symm

end ParamEquiv

end SSet
