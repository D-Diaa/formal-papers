module

public import PaperLib.AlgebraicTopology.PersistentHomology.BottleneckDistance

import PaperLib.AlgebraicTopology.PersistentHomology.RankInvariant
import Mathlib.Basic.ENNReal.Real
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Rank-Box Inequality and Disjoint-Squares Bottleneck Stability

This module establishes the subquotient rank-box inequality and the Disjoint-Squares Bottleneck
Stability Lemma for 1-parameter finite-type persistence modules over arbitrary division rings
under standard Lean axioms, building on
`PaperLib.AlgebraicTopology.PersistentHomology.BottleneckDistance`:

1. **Subquotient rank-box inequality**: `CategoryTheory.boxNum`, `CategoryTheory.boxRank`,
   `CategoryTheory.boxRank_le_of_interleaving`, and `CategoryTheory.boxRank_directSum_IocTop`
   relating interleaving maps to box counts of bars in `[s₁, s₂) × [t₁, t₂)`.
2. **Disjoint-squares stability (`d_B ≤ ε`)**:
   `CategoryTheory.barcodeBottleneckDist_le_of_interleaving_of_gap`, showing that any
   `ε`-interleaving below `1 / 6` of the minimum finite bar length and distinct-coordinate gap of
   `B` yields `barcodeBottleneckDist B C ≤ ENNReal.ofReal ε`.

## Main declarations

- `CategoryTheory.boxNum`, `CategoryTheory.boxNum_def`, `CategoryTheory.boxNum_top`,
  `CategoryTheory.boxNum_coe`, `CategoryTheory.boxRank`, `CategoryTheory.boxRank_def`: subquotient
  box numerator and rank invariant on `[s₁, s₂) × [t₁, t₂)`.
- `CategoryTheory.boxRank_le_of_interleaving`, `CategoryTheory.boxRank_directSum_IocTop`:
  interleaving erosion bound and finite-barcode evaluation of `boxRank`.
- `CategoryTheory.barcodeBottleneckDist_le_of_interleaving_of_gap`: Disjoint-Squares bottleneck
  stability below `gap / 6`.
-/

public section

namespace CategoryTheory

open Limits PaperLib.CategoryTheory PaperLib.Set
open scoped NNReal ENNReal ZeroObject

universe u w₁ w₂

section RankBoxAndDisjointSquares

/-! ### Subquotient Rank-Box Inequality -/

/-- Numerator submodule at `s₂` for an upper bound `t₂ : WithTop ℝ`: `⊤` when `t₂ = ⊤`,
`ker(M(s₂ ≤ r))` when `t₂ = (r : WithTop ℝ)` with `s₂ ≤ r`, and `⊥` otherwise. -/
@[expose] noncomputable def boxNum {F : Type u} [Ring F] (M : ℝ ⥤ ModuleCat.{u} F) (s₂ : ℝ)
    (t₂ : WithTop ℝ) : Submodule F (M.obj s₂) :=
  match t₂ with
  | ⊤ => ⊤
  | (r : ℝ) => if h : s₂ ≤ r then LinearMap.ker (M.map (homOfLE h)).hom else ⊥

/-- Definitional unfolding of `CategoryTheory.boxNum`. -/
lemma boxNum_def {F : Type u} [Ring F] (M : ℝ ⥤ ModuleCat.{u} F) (s₂ : ℝ) (t₂ : WithTop ℝ) :
    boxNum M s₂ t₂ = match t₂ with
      | ⊤ => ⊤
      | (r : ℝ) => if h : s₂ ≤ r then LinearMap.ker (M.map (homOfLE h)).hom else ⊥ := rfl

/-- Evaluation of `CategoryTheory.boxNum` at `⊤`. -/
@[simp, grind =] lemma boxNum_top {F : Type u} [Ring F] (M : ℝ ⥤ ModuleCat.{u} F) (s₂ : ℝ) :
    boxNum M s₂ ⊤ = ⊤ := rfl

/-- Evaluation of `CategoryTheory.boxNum` at a finite endpoint `(r : WithTop ℝ)`. -/
@[simp, grind =] lemma boxNum_coe {F : Type u} [Ring F] (M : ℝ ⥤ ModuleCat.{u} F) (s₂ r : ℝ) :
    boxNum M s₂ (r : WithTop ℝ) =
      if h : s₂ ≤ r then LinearMap.ker (M.map (homOfLE h)).hom else ⊥ := rfl

/-- Subquotient box rank counting bars born in `[s₁, s₂)` and dying in `[t₁, t₂)` (or at `⊤`
when `t₂ = ⊤`). -/
@[expose] noncomputable def boxRank {F : Type u} [Ring F] (M : ℝ ⥤ ModuleCat.{u} F) {s₁ s₂ t₁ : ℝ}
    {t₂ : WithTop ℝ} (h₁ : s₁ ≤ s₂) (h₂ : s₂ ≤ t₁) (_h₃ : (t₁ : WithTop ℝ) ≤ t₂) :
    Cardinal.{u} :=
  Module.rank F (LinearMap.range
    (((LinearMap.range (M.map (homOfLE (h₁.trans h₂))).hom).mkQ.comp
      (M.map (homOfLE h₂)).hom).comp (boxNum M s₂ t₂).subtype))

/-- Definitional unfolding of `CategoryTheory.boxRank`. -/
lemma boxRank_def {F : Type u} [Ring F] (M : ℝ ⥤ ModuleCat.{u} F) {s₁ s₂ t₁ : ℝ}
    {t₂ : WithTop ℝ} (h₁ : s₁ ≤ s₂) (h₂ : s₂ ≤ t₁) (h₃ : (t₁ : WithTop ℝ) ≤ t₂) :
    boxRank M h₁ h₂ h₃ = Module.rank F (LinearMap.range
      (((LinearMap.range (M.map (homOfLE (h₁.trans h₂))).hom).mkQ.comp
        (M.map (homOfLE h₂)).hom).comp (boxNum M s₂ t₂).subtype)) := rfl

private lemma boxRank_le_of_factor {F : Type u} [DivisionRing F] {V₁ V₂ W₁ W₂ : Type u}
    [AddCommGroup V₁] [Module F V₁] [AddCommGroup V₂] [Module F V₂]
    [AddCommGroup W₁] [Module F W₁] [AddCommGroup W₂] [Module F W₂]
    (α : V₁ →ₗ[F] W₁) (g : W₁ →ₗ[F] W₂) (β : W₂ →ₗ[F] V₂) :
    Module.rank F (LinearMap.range (β.comp (g.comp α))) ≤ Module.rank F (LinearMap.range g) := by
  calc Module.rank F (LinearMap.range (β.comp (g.comp α)))
    _ = Module.rank F ((LinearMap.range (g.comp α)).map β) := by rw [LinearMap.range_comp]
    _ ≤ Module.rank F (LinearMap.range (g.comp α)) := rank_map_le β _
    _ ≤ Module.rank F (LinearMap.range g) :=
      Submodule.rank_mono (by rintro _ ⟨x, rfl⟩; exact ⟨α x, rfl⟩)

private lemma boxRank_le_of_interleaving_aux {F : Type u} [DivisionRing F]
    {M N : ℝ ⥤ ModuleCat.{u} F} {ε : ℝ≥0}
    (I : Interleaving M N (monotone_shift_nonneg Preorder.monotone_realShiftRay ε))
    {s₁ s₂ t₁ : ℝ} {t₂ : WithTop ℝ} (h₁ : s₁ ≤ s₂) (h₂ : s₂ ≤ t₁) (h₃ : (t₁ : WithTop ℝ) ≤ t₂)
    {s₁' s₂' t₁' : ℝ} {t₂' : WithTop ℝ} (h₁' : s₁' ≤ s₂') (h₂' : s₂' ≤ t₁')
    (h₃' : (t₁' : WithTop ℝ) ≤ t₂')
    (hs₁ : s₁' + (ε : ℝ) ≤ s₁) (hs₂ : s₂ + (ε : ℝ) ≤ s₂') (ht₁ : t₁' + (ε : ℝ) ≤ t₁)
    (ht₂ : ∀ (r r' : ℝ), t₂ = (r : WithTop ℝ) → t₂' = (r' : WithTop ℝ) → r + (ε : ℝ) ≤ r')
    (htop : t₂ = ⊤ → t₂' = ⊤) : boxRank M h₁ h₂ h₃ ≤ boxRank N h₁' h₂' h₃' := by
  have hs₁' : s₁' + Preorder.realShiftRay ε ≤ s₁ := hs₁
  have hs₂' : s₂ + Preorder.realShiftRay ε ≤ s₂' := hs₂
  have ht₁' : t₁' + Preorder.realShiftRay ε ≤ t₁ := ht₁
  have hα_mem : ∀ x ∈ boxNum M s₂ t₂,
      (I.φ s₂ ≫ N.map (homOfLE hs₂')).hom x ∈ boxNum N s₂' t₂' := by
    intro x hx; cases t₂' with
    | top => trivial
    | coe r' =>
      cases t₂ with
      | top => exact absurd (htop rfl) WithTop.coe_ne_top
      | coe r =>
        have hrr' : r + Preorder.realShiftRay ε ≤ r' := ht₂ r r' rfl rfl
        have hs₂r : s₂ ≤ r := h₂.trans (WithTop.coe_le_coe.mp h₃)
        have hs₂'r' : s₂' ≤ r' := h₂'.trans (WithTop.coe_le_coe.mp h₃')
        simp only [boxNum_coe, hs₂r, hs₂'r', ↓reduceDIte, LinearMap.mem_ker] at hx ⊢
        have hcomp : (I.φ s₂ ≫ N.map (homOfLE hs₂')) ≫ N.map (homOfLE hs₂'r') =
            M.map (homOfLE hs₂r) ≫ I.φ r ≫ N.map (homOfLE hrr') := by
          rw [Category.assoc, ← N.map_comp, ← Category.assoc (M.map _), I.naturality_φ,
            Category.assoc, ← N.map_comp]
          exact congrArg (I.φ s₂ ≫ N.map ·) (Subsingleton.elim _ _)
        have h1 := congrArg (fun m : M.obj s₂ ⟶ N.obj r' ↦ m.hom x) hcomp
        change (N.map (homOfLE hs₂'r')).hom ((I.φ s₂ ≫ N.map (homOfLE hs₂')).hom x) =
          (N.map (homOfLE hrr')).hom ((I.φ r).hom ((M.map (homOfLE hs₂r)).hom x)) at h1
        rw [h1, hx, map_zero, map_zero]
  let α : boxNum M s₂ t₂ →ₗ[F] boxNum N s₂' t₂' :=
    ((I.φ s₂ ≫ N.map (homOfLE hs₂')).hom).restrict hα_mem
  have hβ_le : LinearMap.range (N.map (homOfLE (h₁'.trans h₂'))).hom ≤
      Submodule.comap (I.ψ t₁' ≫ M.map (homOfLE ht₁')).hom
        (LinearMap.range (M.map (homOfLE (h₁.trans h₂))).hom) := by
    rintro _ ⟨y, rfl⟩; refine ⟨(I.ψ s₁' ≫ M.map (homOfLE hs₁')).hom y, ?_⟩
    have hcomp : (I.ψ s₁' ≫ M.map (homOfLE hs₁')) ≫ M.map (homOfLE (h₁.trans h₂)) =
        N.map (homOfLE (h₁'.trans h₂')) ≫ I.ψ t₁' ≫ M.map (homOfLE ht₁') := by
      rw [Category.assoc, ← M.map_comp, ← Category.assoc (N.map _), I.naturality_ψ,
        Category.assoc, ← M.map_comp]
      exact congrArg (I.ψ s₁' ≫ M.map ·) (Subsingleton.elim _ _)
    exact congrArg (fun m : N.obj s₁' ⟶ M.obj t₁ ↦ m.hom y) hcomp
  let β := Submodule.mapQ _ _ (I.ψ t₁' ≫ M.map (homOfLE ht₁')).hom hβ_le
  have hfac : (((LinearMap.range (M.map (homOfLE (h₁.trans h₂))).hom).mkQ.comp
        (M.map (homOfLE h₂)).hom).comp (boxNum M s₂ t₂).subtype) =
      β.comp ((((LinearMap.range (N.map (homOfLE (h₁'.trans h₂'))).hom).mkQ.comp
        (N.map (homOfLE h₂')).hom).comp (boxNum N s₂' t₂').subtype).comp α) := by
    ext ⟨x, hx⟩; refine congrArg Submodule.Quotient.mk ?_
    have hm := I.map_eq_comp_of_le (p := s₂) (r := s₂') (s := t₁') (q := t₁) hs₂' h₂' ht₁'
    change (M.map (homOfLE h₂)).hom x =
      (I.ψ t₁' ≫ M.map (homOfLE ht₁')).hom
        ((N.map (homOfLE h₂')).hom ((I.φ s₂ ≫ N.map (homOfLE hs₂')).hom x))
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
      congrArg (fun m : M.obj s₂ ⟶ M.obj t₁ ↦ m.hom x) hm
  rw [boxRank_def, boxRank_def, hfac]; exact boxRank_le_of_factor _ _ _

/-- **Rank-Box Inequality (`boxRank_le_of_interleaving`)**: if `M` and `N` are `ε`-interleaved,
then the subquotient box rank of `M` on `[s₁, s₂) × [t₁, t₂)` is bounded by that of `N` on
`[s₁ - ε, s₂ + ε) × [t₁ - ε, t₂ + ε)` (or with `t₂ = ⊤`). -/
theorem boxRank_le_of_interleaving {F : Type u} [DivisionRing F] {M N : ℝ ⥤ ModuleCat.{u} F}
    {ε : ℝ≥0} (I : Interleaving M N (monotone_shift_nonneg Preorder.monotone_realShiftRay ε))
    {s₁ s₂ t₁ : ℝ} {t₂ : WithTop ℝ} (h₁ : s₁ ≤ s₂) (h₂ : s₂ + 2 * (ε : ℝ) ≤ t₁)
    (h₃ : (t₁ : WithTop ℝ) ≤ t₂) :
    boxRank M h₁ (by linarith [NNReal.coe_nonneg ε]) h₃ ≤
      boxRank N (show s₁ - (ε : ℝ) ≤ s₂ + (ε : ℝ) by linarith [NNReal.coe_nonneg ε])
        (show s₂ + (ε : ℝ) ≤ t₁ - (ε : ℝ) by linarith [NNReal.coe_nonneg ε])
        (show ((t₁ - (ε : ℝ) : ℝ) : WithTop ℝ) ≤
            (match t₂ with | ⊤ => ⊤ | (r : ℝ) => ((r + (ε : ℝ) : ℝ) : WithTop ℝ)) by
          cases t₂ with
          | top => exact le_top
          | coe r => rw [WithTop.coe_le_coe] at h₃ ⊢; linarith [NNReal.coe_nonneg ε]) :=
  boxRank_le_of_interleaving_aux I h₁ (by linarith [NNReal.coe_nonneg ε]) h₃ _ _ _
    (by simp) le_rfl (by simp)
    (fun r r' hr hr' ↦ by subst hr; simp only [WithTop.coe_inj] at hr'; linarith)
    (fun ht ↦ by subst ht; rfl)

private lemma boxRank_congr_iso {F : Type u} [DivisionRing F] {M N : ℝ ⥤ ModuleCat.{u} F}
    (e : M ≅ N) {s₁ s₂ t₁ : ℝ} {t₂ : WithTop ℝ} (h₁ : s₁ ≤ s₂) (h₂ : s₂ ≤ t₁)
    (h₃ : (t₁ : WithTop ℝ) ≤ t₂) : boxRank M h₁ h₂ h₃ = boxRank N h₁ h₂ h₃ := by
  have hle : ∀ {A B : ℝ ⥤ ModuleCat.{u} F} (f : A ≅ B),
      boxRank A h₁ h₂ h₃ ≤ boxRank B h₁ h₂ h₃ := fun f ↦
    boxRank_le_of_interleaving_aux (ε := 0) (Interleaving.ofIso f) h₁ h₂ h₃ h₁ h₂ h₃
      (by simp) (by simp) (by simp)
      (fun r r' h1 h2 ↦ by rw [h1] at h2; simp only [WithTop.coe_inj] at h2; simp [h2]) id
  exact le_antisymm (hle e) (hle e.symm)

private lemma boxRank_biprod {F : Type u} [DivisionRing F] (M N : ℝ ⥤ ModuleCat.{u} F)
    {s₁ s₂ t₁ : ℝ} {t₂ : WithTop ℝ} (h₁ : s₁ ≤ s₂) (h₂ : s₂ ≤ t₁) (h₃ : (t₁ : WithTop ℝ) ≤ t₂) :
    boxRank (M ⊞ N) h₁ h₂ h₃ = boxRank M h₁ h₂ h₃ + boxRank N h₁ h₂ h₃ := by
  rw [boxRank_def, boxRank_def, boxRank_def]
  let mkF (A : ℝ ⥤ ModuleCat.{u} F) :=
    ((LinearMap.range (A.map (homOfLE (h₁.trans h₂))).hom).mkQ.comp
      (A.map (homOfLE h₂)).hom).comp (boxNum A s₂ t₂).subtype
  have hnat : ∀ {A B : ℝ ⥤ ModuleCat.{u} F} (η : A ⟶ B) {p q : ℝ} (hpq : p ≤ q) (x : A.obj p),
      (η.app q).hom ((A.map (homOfLE hpq)).hom x) =
        (B.map (homOfLE hpq)).hom ((η.app p).hom x) :=
    fun {A B} η {_ _} hpq x ↦ by
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
        congrArg (fun m : A.obj _ ⟶ B.obj _ ↦ m.hom x) (η.naturality (homOfLE hpq))
  have hnum : ∀ {A B : ℝ ⥤ ModuleCat.{u} F} (η : A ⟶ B) {x : A.obj s₂},
      x ∈ boxNum A s₂ t₂ → (η.app s₂).hom x ∈ boxNum B s₂ t₂ :=
    fun {_ _} η {x} hx ↦ by
      cases t₂ with | top => trivial | coe r =>
        have hs₂r : s₂ ≤ r := h₂.trans (WithTop.coe_le_coe.mp h₃)
        simp only [boxNum_coe, hs₂r, ↓reduceDIte, LinearMap.mem_ker] at hx ⊢
        rw [← hnat η hs₂r x, hx, map_zero]
  have hden : ∀ {A B : ℝ ⥤ ModuleCat.{u} F} (η : A ⟶ B),
      LinearMap.range (A.map (homOfLE (h₁.trans h₂))).hom ≤
        Submodule.comap (η.app t₁).hom (LinearMap.range (B.map (homOfLE (h₁.trans h₂))).hom) :=
    fun {_ _} η _ ⟨x, hx⟩ ↦ ⟨(η.app s₁).hom x, hx ▸ (hnat η _ x).symm⟩
  let p₁ := Submodule.mapQ _ _ ((biprod.fst : M ⊞ N ⟶ M).app t₁).hom (hden biprod.fst)
  let p₂ := Submodule.mapQ _ _ ((biprod.snd : M ⊞ N ⟶ N).app t₁).hom (hden biprod.snd)
  let i₁ := Submodule.mapQ _ _ ((biprod.inl : M ⟶ M ⊞ N).app t₁).hom (hden biprod.inl)
  let i₂ := Submodule.mapQ _ _ ((biprod.inr : N ⟶ M ⊞ N).app t₁).hom (hden biprod.inr)
  let eqv : LinearMap.range (mkF (M ⊞ N)) ≃ₗ[F]
      LinearMap.range (mkF M) × LinearMap.range (mkF N) :=
    { toFun := fun y ↦
        (⟨p₁ y.1, let ⟨⟨x, hx⟩, hfx⟩ := y.2; ⟨⟨((biprod.fst : M ⊞ N ⟶ M).app s₂).hom x,
            hnum biprod.fst hx⟩,
            hfx ▸ congrArg Submodule.Quotient.mk (hnat biprod.fst h₂ x).symm⟩⟩,
         ⟨p₂ y.1, let ⟨⟨x, hx⟩, hfx⟩ := y.2; ⟨⟨((biprod.snd : M ⊞ N ⟶ N).app s₂).hom x,
            hnum biprod.snd hx⟩,
            hfx ▸ congrArg Submodule.Quotient.mk (hnat biprod.snd h₂ x).symm⟩⟩)
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp
      invFun := fun z ↦ ⟨i₁ z.1.1 + i₂ z.2.1, by
        rcases z.1.2 with ⟨⟨x₁, hx₁⟩, h₁x⟩; rcases z.2.2 with ⟨⟨x₂, hx₂⟩, h₂x⟩
        refine ⟨⟨((biprod.inl : M ⟶ M ⊞ N).app s₂).hom x₁ +
          ((biprod.inr : N ⟶ M ⊞ N).app s₂).hom x₂,
          Submodule.add_mem _ (hnum biprod.inl hx₁) (hnum biprod.inr hx₂)⟩, ?_⟩
        rw [← h₁x, ← h₂x]
        change Submodule.Quotient.mk (((M ⊞ N).map (homOfLE h₂)).hom (_ + _)) =
          Submodule.Quotient.mk
            (((biprod.inl : M ⟶ M ⊞ N).app t₁).hom ((M.map (homOfLE h₂)).hom x₁)) +
          Submodule.Quotient.mk
            (((biprod.inr : N ⟶ M ⊞ N).app t₁).hom ((N.map (homOfLE h₂)).hom x₂))
        rw [← Submodule.Quotient.mk_add, map_add, ← hnat biprod.inl h₂ x₁,
          ← hnat biprod.inr h₂ x₂]⟩
      left_inv := fun ⟨q, _⟩ ↦ Subtype.ext <| by
        induction q using Submodule.Quotient.induction_on with | H y =>
        change Submodule.Quotient.mk _ + Submodule.Quotient.mk _ = Submodule.Quotient.mk y
        rw [← Submodule.Quotient.mk_add]; exact congrArg Submodule.Quotient.mk (by
          simpa only [NatTrans.app_add, NatTrans.comp_app, NatTrans.id_app, ModuleCat.hom_add,
            ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.add_apply, LinearMap.comp_apply,
            LinearMap.id_apply] using congrArg (fun α : M ⊞ N ⟶ M ⊞ N ↦ (α.app t₁).hom y)
              (biprod.total (X := M) (Y := N)))
      right_inv := fun ⟨⟨q₁, _⟩, ⟨q₂, _⟩⟩ ↦ by
        induction q₁ using Submodule.Quotient.induction_on with | H y₁ =>
        induction q₂ using Submodule.Quotient.induction_on with | H y₂ =>
        ext
        · change p₁ (Submodule.Quotient.mk _ + Submodule.Quotient.mk _) = Submodule.Quotient.mk y₁
          rw [← Submodule.Quotient.mk_add]
          change Submodule.Quotient.mk (((biprod.fst : M ⊞ N ⟶ M).app t₁).hom (_ + _)) = _
          rw [map_add]; exact congrArg Submodule.Quotient.mk (by
            simpa only [NatTrans.comp_app, NatTrans.id_app, NatTrans.app_zero, ModuleCat.hom_comp,
              ModuleCat.hom_id, ModuleCat.hom_zero, LinearMap.comp_apply, LinearMap.id_apply,
              LinearMap.zero_apply, add_zero] using congrArg₂ (· + ·)
              (congrArg (fun α : M ⟶ M ↦ (α.app t₁).hom y₁) (biprod.inl_fst (X := M) (Y := N)))
              (congrArg (fun α : N ⟶ M ↦ (α.app t₁).hom y₂) (biprod.inr_fst (X := M) (Y := N))))
        · change p₂ (Submodule.Quotient.mk _ + Submodule.Quotient.mk _) = Submodule.Quotient.mk y₂
          rw [← Submodule.Quotient.mk_add]
          change Submodule.Quotient.mk (((biprod.snd : M ⊞ N ⟶ N).app t₁).hom (_ + _)) = _
          rw [map_add]; exact congrArg Submodule.Quotient.mk (by
            simpa only [NatTrans.comp_app, NatTrans.id_app, NatTrans.app_zero, ModuleCat.hom_comp,
              ModuleCat.hom_id, ModuleCat.hom_zero, LinearMap.comp_apply, LinearMap.id_apply,
              LinearMap.zero_apply, zero_add] using congrArg₂ (· + ·)
              (congrArg (fun α : M ⟶ N ↦ (α.app t₁).hom y₁) (biprod.inl_snd (X := M) (Y := N)))
              (congrArg (fun α : N ⟶ N ↦ (α.app t₁).hom y₂) (biprod.inr_snd (X := M) (Y := N)))) }
  rw [eqv.rank_eq, rank_prod']

private lemma boxRank_intervalModule_IocTop {F : Type u} [DivisionRing F]
    {a : ℝ} {b : WithTop ℝ} {s₁ s₂ t₁ : ℝ} {t₂ : WithTop ℝ}
    (h₁ : s₁ ≤ s₂) (h₂ : s₂ ≤ t₁) (h₃ : (t₁ : WithTop ℝ) ≤ t₂) :
    boxRank (intervalModule F (Set.IocTop a b)) h₁ h₂ h₃ =
      if s₁ ≤ a ∧ a < s₂ ∧ (t₁ : WithTop ℝ) ≤ b ∧ (t₂ = ⊤ ∨ b < t₂) then 1 else 0 := by
  classical
  let M := intervalModule F (Set.IocTop a b); rw [boxRank_def]
  split_ifs with hin
  · rcases hin with ⟨hs₁a, has₂, ht₁b, hbt₂⟩
    have hs₂m : s₂ ∈ Set.IocTop a b := ⟨has₂, (WithTop.coe_le_coe.mpr h₂).trans ht₁b⟩
    have ht₁m : t₁ ∈ Set.IocTop a b := ⟨has₂.trans_le h₂, ht₁b⟩
    have hnum_top : boxNum M s₂ t₂ = ⊤ := by
      cases t₂ with | top => rfl | coe r =>
        rcases hbt₂ with htop | hbr
        · exact absurd htop WithTop.coe_ne_top
        · have hs₂r : s₂ ≤ r := h₂.trans (WithTop.coe_le_coe.mp h₃)
          simp only [boxNum_coe, hs₂r, ↓reduceDIte, show (M.map (homOfLE hs₂r)).hom = 0 from
            congrArg ModuleCat.Hom.hom (intervalModule_map_eq_zero_of_notMem_right F _ fun hm ↦
              not_lt_of_ge hm.2 hbr), LinearMap.ker_zero]
    have hden_bot : LinearMap.range (M.map (homOfLE (h₁.trans h₂))).hom = ⊥ := by
      rw [show (M.map (homOfLE (h₁.trans h₂))).hom = 0 from congrArg ModuleCat.Hom.hom
        (intervalModule_map_eq_zero_of_notMem_left F _ fun hm ↦ not_lt_of_ge hs₁a hm.1)]
      exact LinearMap.range_zero
    have hsurj : Function.Surjective
        (((LinearMap.range (M.map (homOfLE (h₁.trans h₂))).hom).mkQ.comp
          (M.map (homOfLE h₂)).hom).comp (boxNum M s₂ t₂).subtype) := by
      intro q; induction q using Submodule.Quotient.induction_on with | H y =>
      have : IsIso (M.map (homOfLE h₂)) := isIso_intervalModule_map_of_mem F _ hs₂m ht₁m
      obtain ⟨x, hx⟩ := (asIso (M.map (homOfLE h₂))).toLinearEquiv.surjective y
      exact ⟨⟨x, hnum_top ▸ trivial⟩, congrArg Submodule.Quotient.mk hx⟩
    rw [LinearMap.range_eq_top.mpr hsurj, rank_top,
      (Submodule.quotEquivOfEqBot _ hden_bot).rank_eq,
      (intervalModuleObjLinearEquiv F ht₁m).rank_eq, Module.rank_self]
  · have hzero : (((LinearMap.range (M.map (homOfLE (h₁.trans h₂))).hom).mkQ.comp
        (M.map (homOfLE h₂)).hom).comp (boxNum M s₂ t₂).subtype) = 0 := by
      ext ⟨x, hx⟩
      by_cases hs₂m : s₂ ∈ Set.IocTop a b
      · by_cases ht₁m : t₁ ∈ Set.IocTop a b
        · by_cases hs₁m : s₁ ∈ Set.IocTop a b
          · have : IsIso (M.map (homOfLE h₁)) := isIso_intervalModule_map_of_mem F _ hs₁m hs₂m
            obtain ⟨z, hz⟩ := (asIso (M.map (homOfLE h₁))).toLinearEquiv.surjective x
            change Submodule.Quotient.mk ((M.map (homOfLE h₂)).hom x) = 0
            rw [Submodule.Quotient.mk_eq_zero]; refine ⟨z, ?_⟩
            have hz' : (M.map (homOfLE h₁)).hom z = x := hz
            rw [← hz', ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← M.map_comp,
              Subsingleton.elim (homOfLE h₁ ≫ homOfLE h₂) (homOfLE (h₁.trans h₂))]
          · have hs₁a : s₁ ≤ a := le_of_not_gt fun has₁ ↦
              hs₁m ⟨has₁, (WithTop.coe_le_coe.mpr h₁).trans hs₂m.2⟩
            cases t₂ with
            | top => exact absurd ⟨hs₁a, hs₂m.1, ht₁m.2, Or.inl rfl⟩ hin
            | coe r =>
              have hs₂r : s₂ ≤ r := h₂.trans (WithTop.coe_le_coe.mp h₃)
              have hrm : r ∈ Set.IocTop a b := ⟨hs₂m.1.trans_le hs₂r,
                le_of_not_gt fun hbr ↦ hin ⟨hs₁a, hs₂m.1, ht₁m.2, Or.inr hbr⟩⟩
              have : IsIso (M.map (homOfLE hs₂r)) := isIso_intervalModule_map_of_mem F _ hs₂m hrm
              simp only [boxNum_coe, hs₂r, ↓reduceDIte, LinearMap.mem_ker] at hx
              have hx0 : x = 0 := (asIso (M.map (homOfLE hs₂r))).toLinearEquiv.injective (by
                change (M.map (homOfLE hs₂r)).hom x = (M.map (homOfLE hs₂r)).hom 0
                rw [hx, map_zero])
              change Submodule.Quotient.mk ((M.map (homOfLE h₂)).hom x) = 0
              rw [hx0, map_zero, Submodule.Quotient.mk_zero]
        · have h0 : (M.map (homOfLE h₂)).hom = 0 :=
            congrArg ModuleCat.Hom.hom (intervalModule_map_eq_zero_of_notMem_right F _ ht₁m)
          change Submodule.Quotient.mk ((M.map (homOfLE h₂)).hom x) = 0; rw [h0]; simp
      · have h0 : (M.map (homOfLE h₂)).hom = 0 :=
          congrArg ModuleCat.Hom.hom (intervalModule_map_eq_zero_of_notMem_left F _ hs₂m)
        change Submodule.Quotient.mk ((M.map (homOfLE h₂)).hom x) = 0; rw [h0]; simp
    rw [hzero, LinearMap.range_zero]; exact rank_subsingleton' F _

private lemma sigma_ι_congr_iso {ι : Type*} {C : Type*} [Category* C] (Y : ι → C) [HasCoproduct Y]
    {i j : ι} (h : i = j) : eqToHom (congrArg Y h) ≫ Sigma.ι Y j = Sigma.ι Y i := by subst h; simp

private noncomputable def coprodEquivIsoLocal {C : Type*} [Category* C] {ι₁ ι₂ : Type*}
    (Y : ι₁ → C) (e : ι₂ ≃ ι₁) [HasCoproduct Y] [HasCoproduct fun k : ι₂ ↦ Y (e k)] :
    (∐ fun i : ι₁ ↦ Y i) ≅ (∐ fun k : ι₂ ↦ Y (e k)) where
  hom := Sigma.desc fun i ↦ eqToHom (congrArg Y (e.apply_symm_apply i).symm) ≫
    Sigma.ι (fun k ↦ Y (e k)) (e.symm i)
  inv := Sigma.desc fun k ↦ Sigma.ι Y (e k)
  hom_inv_id := Sigma.hom_ext _ _ fun i ↦ by
    rw [← Category.assoc, Sigma.ι_comp_desc, Category.assoc, Sigma.ι_comp_desc, Category.comp_id]
    exact sigma_ι_congr_iso Y (e.apply_symm_apply i).symm
  inv_hom_id := Sigma.hom_ext _ _ fun k ↦ by
    rw [← Category.assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc, Category.comp_id]
    exact sigma_ι_congr_iso (fun k' ↦ Y (e k')) (e.symm_apply_apply k).symm

private noncomputable def coprodFinZeroIsoLocal {C : Type*} [Category* C] [HasZeroMorphisms C]
    [HasZeroObject C] (Z : Fin 0 → C) [HasCoproduct Z] : (∐ Z) ≅ 0 :=
  ((IsZero.iff_id_eq_zero _).mpr (Sigma.hom_ext _ _ fun k ↦ k.elim0)).isoZero

private noncomputable def coprodFinSuccIsoLocal {C : Type*} [Category* C] [HasZeroMorphisms C]
    [HasBinaryBiproducts C] {n : ℕ} (Z : Fin (n + 1) → C)
    [HasCoproduct Z] [HasCoproduct fun k : Fin n ↦ Z k.succ] :
    (∐ fun k : Fin (n + 1) ↦ Z k) ≅ Z 0 ⊞ (∐ fun k : Fin n ↦ Z k.succ) where
  hom := Sigma.desc (Fin.cases biprod.inl fun k ↦ Sigma.ι (fun j : Fin n ↦ Z j.succ) k ≫
    biprod.inr)
  inv := biprod.desc (Sigma.ι Z 0) (Sigma.desc fun k : Fin n ↦ Sigma.ι Z k.succ)
  hom_inv_id := Sigma.hom_ext _ _ (Fin.cases (by simp) fun k ↦ by simp)
  inv_hom_id := biprod.hom_ext' _ _ (by simp)
    (by
      rw [← Category.assoc, biprod.inr_desc, Category.comp_id]
      exact Sigma.hom_ext _ _ fun k ↦ by simp)

private lemma subsingleton_of_isZero_mod_local {F : Type u} [Ring F] {V : ModuleCat.{u} F}
    (hz : IsZero V) : Subsingleton V :=
  ⟨fun x y ↦ by
    have h := (IsZero.iff_id_eq_zero _).mp hz
    exact (congrArg (fun f : V ⟶ V ↦ f.hom x) h).trans
      (congrArg (fun f : V ⟶ V ↦ f.hom y) h).symm⟩

/-- Evaluation of `CategoryTheory.boxRank` on a finite direct sum of `Set.IocTop` interval
modules: equals the cardinal count of bars `(a, b]` with `s₁ ≤ a < s₂`, `t₁ ≤ b`, and
`t₂ = ⊤ ∨ b < t₂`. -/
theorem boxRank_directSum_IocTop {F : Type u} [DivisionRing F] {ι : Type w₁} [Finite ι]
    (B : ι → ℝ × WithTop ℝ)
    [HasCoproduct fun i : ι ↦ intervalModule F (Set.IocTop (B i).1 (B i).2)]
    {s₁ s₂ t₁ : ℝ} {t₂ : WithTop ℝ} (h₁ : s₁ ≤ s₂) (h₂ : s₂ ≤ t₁) (h₃ : (t₁ : WithTop ℝ) ≤ t₂) :
    boxRank (∐ fun i : ι ↦ intervalModule F (Set.IocTop (B i).1 (B i).2)) h₁ h₂ h₃ =
      (Nat.card {i : ι // s₁ ≤ (B i).1 ∧ (B i).1 < s₂ ∧ (t₁ : WithTop ℝ) ≤ (B i).2 ∧
        (t₂ = ⊤ ∨ (B i).2 < t₂)} : Cardinal.{u}) := by
  classical
  let _ := Fintype.ofFinite ι; let e := (Fintype.equivFin ι).symm
  rw [boxRank_congr_iso (coprodEquivIsoLocal
    (fun i ↦ intervalModule F (Set.IocTop (B i).1 (B i).2)) e) h₁ h₂ h₃]
  have hfin : ∀ (n : ℕ) (D : Fin n → ℝ × WithTop ℝ),
      boxRank (∐ fun k : Fin n ↦ intervalModule F (Set.IocTop (D k).1 (D k).2)) h₁ h₂ h₃ =
        ((Finset.univ.filter fun k : Fin n ↦ s₁ ≤ (D k).1 ∧ (D k).1 < s₂ ∧
          (t₁ : WithTop ℝ) ≤ (D k).2 ∧ (t₂ = ⊤ ∨ (D k).2 < t₂)).card : Cardinal.{u}) := by
    intro n; induction n with
    | zero =>
      intro D; rw [boxRank_congr_iso (coprodFinZeroIsoLocal _) h₁ h₂ h₃, boxRank_def]
      have : Subsingleton (LinearMap.range (((LinearMap.range ((0 : ℝ ⥤ ModuleCat.{u} F).map
          (homOfLE (h₁.trans h₂))).hom).mkQ.comp ((0 : ℝ ⥤ ModuleCat.{u} F).map
          (homOfLE h₂)).hom).comp (boxNum (0 : ℝ ⥤ ModuleCat.{u} F) s₂ t₂).subtype)) :=
        ⟨fun ⟨x, ⟨⟨a, _⟩, ha⟩⟩ ⟨y, ⟨⟨b, _⟩, hb⟩⟩ ↦ Subtype.ext (by
          have hs := subsingleton_of_isZero_mod_local (F := F) (Functor.zero_obj s₂)
          exact ha.symm.trans ((congrArg _ (Subtype.ext (hs.elim a b))).trans hb))⟩
      simp [rank_subsingleton']
    | succ n ih =>
      intro D; rw [boxRank_congr_iso (coprodFinSuccIsoLocal
          (fun k : Fin (n + 1) ↦ intervalModule F (Set.IocTop (D k).1 (D k).2))) h₁ h₂ h₃,
        boxRank_biprod, boxRank_intervalModule_IocTop, ih (fun k ↦ D k.succ)]
      have hcard : (Finset.univ.filter fun k : Fin (n + 1) ↦ s₁ ≤ (D k).1 ∧ (D k).1 < s₂ ∧
            (t₁ : WithTop ℝ) ≤ (D k).2 ∧ (t₂ = ⊤ ∨ (D k).2 < t₂)).card =
          (if s₁ ≤ (D 0).1 ∧ (D 0).1 < s₂ ∧ (t₁ : WithTop ℝ) ≤ (D 0).2 ∧
              (t₂ = ⊤ ∨ (D 0).2 < t₂) then 1 else 0) +
            (Finset.univ.filter fun k : Fin n ↦ s₁ ≤ (D k.succ).1 ∧ (D k.succ).1 < s₂ ∧
              (t₁ : WithTop ℝ) ≤ (D k.succ).2 ∧ (t₂ = ⊤ ∨ (D k.succ).2 < t₂)).card := by
        rw [Finset.card_filter, Fin.sum_univ_succ, Finset.card_filter]
      rw [hcard, Nat.cast_add]; split_ifs <;> simp
  have heq := hfin (Fintype.card ι) (B ∘ e)
  dsimp only [Function.comp_def] at heq; rw [heq, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1; exact Finset.card_bij (fun k _ ↦ e k) (fun k hk ↦ by simpa using hk)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun i hi ↦ ⟨e.symm i, by simpa using hi, e.apply_symm_apply i⟩)

private lemma card_box_le_of_interleaving {F : Type u} [DivisionRing F]
    {ι₁ : Type w₁} {ι₂ : Type w₂} [Finite ι₁] [Finite ι₂]
    (B : ι₁ → ℝ × WithTop ℝ) (C : ι₂ → ℝ × WithTop ℝ)
    [HasCoproduct fun i : ι₁ ↦ intervalModule F (Set.IocTop (B i).1 (B i).2)]
    [HasCoproduct fun j : ι₂ ↦ intervalModule F (Set.IocTop (C j).1 (C j).2)]
    {ε : ℝ≥0} (I : Interleaving
      (∐ fun i : ι₁ ↦ intervalModule F (Set.IocTop (B i).1 (B i).2))
      (∐ fun j : ι₂ ↦ intervalModule F (Set.IocTop (C j).1 (C j).2))
      (monotone_shift_nonneg Preorder.monotone_realShiftRay ε))
    {s₁ s₂ t₁ : ℝ} {t₂ : WithTop ℝ} (h₁ : s₁ ≤ s₂) (h₂ : s₂ + 2 * (ε : ℝ) ≤ t₁)
    (h₃ : (t₁ : WithTop ℝ) ≤ t₂) :
    Nat.card {i : ι₁ // s₁ ≤ (B i).1 ∧ (B i).1 < s₂ ∧ (t₁ : WithTop ℝ) ≤ (B i).2 ∧
        (t₂ = ⊤ ∨ (B i).2 < t₂)} ≤
      Nat.card {j : ι₂ // s₁ - (ε : ℝ) ≤ (C j).1 ∧ (C j).1 < s₂ + (ε : ℝ) ∧
        ((t₁ - (ε : ℝ) : ℝ) : WithTop ℝ) ≤ (C j).2 ∧
        (t₂ = ⊤ ∨ (C j).2 < match t₂ with
          | ⊤ => ⊤ | (r : ℝ) => ((r + (ε : ℝ) : ℝ) : WithTop ℝ))} := by
  have hle := boxRank_le_of_interleaving I h₁ h₂ h₃
  rw [boxRank_directSum_IocTop, boxRank_directSum_IocTop] at hle
  refine (Nat.cast_le (α := Cardinal.{u}).mp hle).trans_eq (Nat.card_congr ?_)
  exact Equiv.subtypeEquivRight fun j ↦ by cases t₂ <;> simp

private lemma card_box_le_of_interleaving_top {F : Type u} [DivisionRing F]
    {ι₁ : Type w₁} {ι₂ : Type w₂} [Finite ι₁] [Finite ι₂]
    (B : ι₁ → ℝ × WithTop ℝ) (C : ι₂ → ℝ × WithTop ℝ)
    [HasCoproduct fun i : ι₁ ↦ intervalModule F (Set.IocTop (B i).1 (B i).2)]
    [HasCoproduct fun j : ι₂ ↦ intervalModule F (Set.IocTop (C j).1 (C j).2)]
    {ε : ℝ≥0} (I : Interleaving
      (∐ fun i : ι₁ ↦ intervalModule F (Set.IocTop (B i).1 (B i).2))
      (∐ fun j : ι₂ ↦ intervalModule F (Set.IocTop (C j).1 (C j).2))
      (monotone_shift_nonneg Preorder.monotone_realShiftRay ε))
    {s₁ s₂ t₁ : ℝ} (h₁ : s₁ ≤ s₂) (h₂ : s₂ + 2 * (ε : ℝ) ≤ t₁) :
    Nat.card {i : ι₁ // s₁ ≤ (B i).1 ∧ (B i).1 < s₂ ∧ (t₁ : WithTop ℝ) ≤ (B i).2} ≤
      Nat.card {j : ι₂ // s₁ - (ε : ℝ) ≤ (C j).1 ∧ (C j).1 < s₂ + (ε : ℝ) ∧
        ((t₁ - (ε : ℝ) : ℝ) : WithTop ℝ) ≤ (C j).2} := by
  have h := card_box_le_of_interleaving B C I h₁ h₂ (le_top : (t₁ : WithTop ℝ) ≤ ⊤)
  have e₁ : {i : ι₁ // s₁ ≤ (B i).1 ∧ (B i).1 < s₂ ∧ (t₁ : WithTop ℝ) ≤ (B i).2} ≃
      {i : ι₁ // s₁ ≤ (B i).1 ∧ (B i).1 < s₂ ∧ (t₁ : WithTop ℝ) ≤ (B i).2 ∧
        ((⊤ : WithTop ℝ) = ⊤ ∨ (B i).2 < ⊤)} :=
    Equiv.subtypeEquivRight fun _ ↦ by simp
  have e₂ : {j : ι₂ // s₁ - (ε : ℝ) ≤ (C j).1 ∧ (C j).1 < s₂ + (ε : ℝ) ∧
        ((t₁ - (ε : ℝ) : ℝ) : WithTop ℝ) ≤ (C j).2 ∧
        ((⊤ : WithTop ℝ) = ⊤ ∨ (C j).2 < ⊤)} ≃
      {j : ι₂ // s₁ - (ε : ℝ) ≤ (C j).1 ∧ (C j).1 < s₂ + (ε : ℝ) ∧
        ((t₁ - (ε : ℝ) : ℝ) : WithTop ℝ) ≤ (C j).2} :=
    Equiv.subtypeEquivRight fun _ ↦ by simp
  rw [Nat.card_congr e₁, ← Nat.card_congr e₂]
  exact h

private lemma card_box_le_of_interleaving_fin {F : Type u} [DivisionRing F]
    {ι₁ : Type w₁} {ι₂ : Type w₂} [Finite ι₁] [Finite ι₂]
    (B : ι₁ → ℝ × WithTop ℝ) (C : ι₂ → ℝ × WithTop ℝ)
    [HasCoproduct fun i : ι₁ ↦ intervalModule F (Set.IocTop (B i).1 (B i).2)]
    [HasCoproduct fun j : ι₂ ↦ intervalModule F (Set.IocTop (C j).1 (C j).2)]
    {ε : ℝ≥0} (I : Interleaving
      (∐ fun i : ι₁ ↦ intervalModule F (Set.IocTop (B i).1 (B i).2))
      (∐ fun j : ι₂ ↦ intervalModule F (Set.IocTop (C j).1 (C j).2))
      (monotone_shift_nonneg Preorder.monotone_realShiftRay ε))
    {s₁ s₂ t₁ t₂ : ℝ} (h₁ : s₁ ≤ s₂) (h₂ : s₂ + 2 * (ε : ℝ) ≤ t₁) (h₃ : t₁ ≤ t₂) :
    Nat.card {i : ι₁ // s₁ ≤ (B i).1 ∧ (B i).1 < s₂ ∧ (t₁ : WithTop ℝ) ≤ (B i).2 ∧
        (B i).2 < (t₂ : WithTop ℝ)} ≤
      Nat.card {j : ι₂ // s₁ - (ε : ℝ) ≤ (C j).1 ∧ (C j).1 < s₂ + (ε : ℝ) ∧
        ((t₁ - (ε : ℝ) : ℝ) : WithTop ℝ) ≤ (C j).2 ∧
        (C j).2 < ((t₂ + (ε : ℝ) : ℝ) : WithTop ℝ)} := by
  have h := card_box_le_of_interleaving B C I h₁ h₂ (WithTop.coe_le_coe.mpr h₃)
  have e₁ : {i : ι₁ // s₁ ≤ (B i).1 ∧ (B i).1 < s₂ ∧ (t₁ : WithTop ℝ) ≤ (B i).2 ∧
        (B i).2 < (t₂ : WithTop ℝ)} ≃
      {i : ι₁ // s₁ ≤ (B i).1 ∧ (B i).1 < s₂ ∧ (t₁ : WithTop ℝ) ≤ (B i).2 ∧
        ((t₂ : WithTop ℝ) = ⊤ ∨ (B i).2 < (t₂ : WithTop ℝ))} :=
    Equiv.subtypeEquivRight fun _ ↦ by simp [WithTop.coe_ne_top]
  have e₂ : {j : ι₂ // s₁ - (ε : ℝ) ≤ (C j).1 ∧ (C j).1 < s₂ + (ε : ℝ) ∧
        ((t₁ - (ε : ℝ) : ℝ) : WithTop ℝ) ≤ (C j).2 ∧
        ((t₂ : WithTop ℝ) = ⊤ ∨ (C j).2 < ((t₂ + (ε : ℝ) : ℝ) : WithTop ℝ))} ≃
      {j : ι₂ // s₁ - (ε : ℝ) ≤ (C j).1 ∧ (C j).1 < s₂ + (ε : ℝ) ∧
        ((t₁ - (ε : ℝ) : ℝ) : WithTop ℝ) ≤ (C j).2 ∧
        (C j).2 < ((t₂ + (ε : ℝ) : ℝ) : WithTop ℝ)} :=
    Equiv.subtypeEquivRight fun _ ↦ by simp [WithTop.coe_ne_top]
  rw [Nat.card_congr e₁, ← Nat.card_congr e₂]
  exact h

/-! ### Disjoint-Squares Bottleneck Stability -/

private noncomputable def maxFiniteCoordFinset {ι : Type*} [Fintype ι]
    (B : ι → ℝ × WithTop ℝ) : Finset ℝ :=
  insert (0 : ℝ) (Finset.univ.image fun i ↦ match (B i).2 with
    | ⊤ => |(B i).1| | (r : ℝ) => max |(B i).1| |r|)

private noncomputable def maxFiniteCoord {ι : Type*} [Fintype ι] (B : ι → ℝ × WithTop ℝ) : ℝ :=
  (maxFiniteCoordFinset B).sup' (Finset.insert_nonempty _ _) id

private lemma abs_fst_le_maxFiniteCoord {ι : Type*} [Fintype ι] (B : ι → ℝ × WithTop ℝ) (i : ι) :
    |(B i).1| ≤ maxFiniteCoord B := by
  have hm : (match (B i).2 with | ⊤ => |(B i).1| | (r : ℝ) => max |(B i).1| |r|) ≤
      maxFiniteCoord B :=
    Finset.le_sup' (s := maxFiniteCoordFinset B) id (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem (fun j : ι ↦ match (B j).2 with
        | ⊤ => |(B j).1| | (r : ℝ) => max |(B j).1| |r|) (Finset.mem_univ i)))
  cases h : (B i).2 with
  | top => rwa [h] at hm
  | coe r => rw [h] at hm; exact (le_max_left _ _).trans hm

private lemma abs_snd_le_maxFiniteCoord {ι : Type*} [Fintype ι] (B : ι → ℝ × WithTop ℝ)
    {i : ι} {r : ℝ} (hr : (B i).2 = (r : WithTop ℝ)) : |r| ≤ maxFiniteCoord B := by
  have hm : (match (B i).2 with | ⊤ => |(B i).1| | (r : ℝ) => max |(B i).1| |r|) ≤
      maxFiniteCoord B :=
    Finset.le_sup' (s := maxFiniteCoordFinset B) id (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem (fun j : ι ↦ match (B j).2 with
        | ⊤ => |(B j).1| | (r : ℝ) => max |(B j).1| |r|) (Finset.mem_univ i)))
  rw [hr] at hm; exact (le_max_right |(B i).1| |r|).trans hm

private lemma maxFiniteCoord_nonneg {ι : Type*} [Fintype ι] (B : ι → ℝ × WithTop ℝ) :
    0 ≤ maxFiniteCoord B :=
  Finset.le_sup' (s := maxFiniteCoordFinset B) id (Finset.mem_insert_self (0 : ℝ) _)

private lemma isFinite_barSnd_of_lt_coe {b : WithTop ℝ} {x : ℝ} (h : b < (x : WithTop ℝ)) :
    ∃ r : ℝ, b = (r : WithTop ℝ) ∧ r < x := by
  cases b with
  | top => exact absurd h (not_lt_of_ge le_top)
  | coe r => exact ⟨r, rfl, WithTop.coe_lt_coe.mp h⟩

/-- **Disjoint-Squares Stability Lemma (`d_B ≤ ε`)**: if `B` and `C` are finite barcodes,
`g > 0` bounds every finite bar length `b - a` of `B` and every gap `|x - y|` between distinct
finite coordinates of `B` from below, and the persistence modules of `B` and `C` are
`ε`-interleaved with `ε < g / 6`, then `barcodeBottleneckDist B C ≤ ENNReal.ofReal ε`. -/
theorem barcodeBottleneckDist_le_of_interleaving_of_gap {F : Type u} [DivisionRing F]
    {ι₁ : Type w₁} {ι₂ : Type w₂} [Finite ι₁] [Finite ι₂]
    (B : ι₁ → ℝ × WithTop ℝ) (C : ι₂ → ℝ × WithTop ℝ)
    [HasCoproduct fun i : ι₁ ↦ intervalModule F (Set.IocTop (B i).1 (B i).2)]
    [HasCoproduct fun j : ι₂ ↦ intervalModule F (Set.IocTop (C j).1 (C j).2)]
    {g : ℝ}
    (hglen : ∀ i : ι₁, ∀ r : ℝ, (B i).2 = (r : WithTop ℝ) → g ≤ r - (B i).1)
    (hggap : ∀ i₁ i₂ : ι₁,
      ∀ x ∈ ({(B i₁).1} ∪ Option.toFinset (B i₁).2 : Finset ℝ),
        ∀ y ∈ ({(B i₂).1} ∪ Option.toFinset (B i₂).2 : Finset ℝ), x ≠ y → g ≤ |x - y|)
    {ε : ℝ≥0} (I : Interleaving
      (∐ fun i : ι₁ ↦ intervalModule F (Set.IocTop (B i).1 (B i).2))
      (∐ fun j : ι₂ ↦ intervalModule F (Set.IocTop (C j).1 (C j).2))
      (monotone_shift_nonneg Preorder.monotone_realShiftRay ε))
    (hεg : (ε : ℝ) < g / 6) :
    barcodeBottleneckDist B C ≤ ENNReal.ofReal (ε : ℝ) := by
  classical
  let _ := Fintype.ofFinite ι₁; let _ := Fintype.ofFinite ι₂
  rw [ENNReal.ofReal_coe_nnreal]
  refine ENNReal.le_of_forall_pos_le_add fun η₀ hη₀ _ ↦ ?_
  have hmin_pos : 0 < min ((η₀ : ℝ) / 2) ((g / 6 - (ε : ℝ)) / 3) :=
    lt_min (half_pos hη₀) (by linarith)
  let η : ℝ := min ((η₀ : ℝ) / 2) ((g / 6 - (ε : ℝ)) / 3)
  have hη : 0 < η := hmin_pos
  have hη_le : 2 * η ≤ (η₀ : ℝ) := by
    have := min_le_left ((η₀ : ℝ) / 2) ((g / 6 - (ε : ℝ)) / 3); linarith
  have hεη_gap : (ε : ℝ) + 2 * η < g / 6 := by
    have := min_le_right ((η₀ : ℝ) / 2) ((g / 6 - (ε : ℝ)) / 3); linarith
  let δ : ℝ := (ε : ℝ) + η
  let δ' : ℝ := (ε : ℝ) + 2 * η
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith [NNReal.coe_nonneg ε]
  have hδ'_le : δ' ≤ (ε : ℝ) + (η₀ : ℝ) := by dsimp only [δ']; linarith
  have h2δg : 2 * δ < g := by dsimp only [δ]; linarith
  have h2εηg : 2 * (ε : ℝ) + η < g := by linarith
  let M_fin : ℝ := max (maxFiniteCoord B) (maxFiniteCoord C)
  have hM_nonneg : 0 ≤ M_fin := le_max_of_le_left (maxFiniteCoord_nonneg B)
  let T_large : ℝ := M_fin + 4 * (ε : ℝ) + 4 * η + 2
  have hB_lt_T : ∀ i : ι₁, ∀ r : ℝ, (B i).2 = (r : WithTop ℝ) →
      r < T_large - 4 * (ε : ℝ) - η := fun i r hr ↦ by
    have hle : r ≤ M_fin := (abs_le.mp ((abs_snd_le_maxFiniteCoord B hr).trans (le_max_left _ _))).2
    dsimp only [T_large]; linarith [NNReal.coe_nonneg ε, hη]
  have hC_lt_T : ∀ j : ι₂, ∀ d : ℝ, (C j).2 = (d : WithTop ℝ) →
      d < T_large - 4 * (ε : ℝ) - η := fun j d hd ↦ by
    have hle : d ≤ M_fin :=
      (abs_le.mp ((abs_snd_le_maxFiniteCoord C hd).trans (le_max_right _ _))).2
    dsimp only [T_large]; linarith [NNReal.coe_nonneg ε, hη]
  have hB_fst_lt_T : ∀ i : ι₁, (B i).1 < T_large - 4 * (ε : ℝ) - η := fun i ↦ by
    have hle : (B i).1 ≤ M_fin :=
      (abs_le.mp ((abs_fst_le_maxFiniteCoord B i).trans (le_max_left _ _))).2
    dsimp only [T_large]; linarith [NNReal.coe_nonneg ε, hη]
  have hmem_snd : ∀ (i : ι₁) {r : ℝ}, (B i).2 = (r : WithTop ℝ) →
      r ∈ ({(B i).1} ∪ Option.toFinset (B i).2 : Finset ℝ) := fun i {r} hr ↦
    Finset.mem_union_right _ (by rw [hr]; change r ∈ Option.toFinset (some r : Option ℝ); simp)
  have hcoord_close : ∀ (i₁ i₂ : ι₁) {x y : ℝ},
      x ∈ ({(B i₁).1} ∪ Option.toFinset (B i₁).2 : Finset ℝ) →
      y ∈ ({(B i₂).1} ∪ Option.toFinset (B i₂).2 : Finset ℝ) →
      |x - y| < g → x = y := by
    intro i₁ i₂ x y hx hy hlt
    by_contra hne
    exact absurd (hggap i₁ i₂ x hx y hy hne) (not_le_of_gt hlt)
  let isFinMatch (p : ℝ × WithTop ℝ) (j : ι₂) : Prop :=
    match p.2 with
    | ⊤ => (C j).2 = ⊤ ∧ p.1 - δ ≤ (C j).1 ∧ (C j).1 < p.1 + δ
    | (r : ℝ) => ∃ d : ℝ, (C j).2 = (d : WithTop ℝ) ∧
        p.1 - δ ≤ (C j).1 ∧ (C j).1 < p.1 + δ ∧ r - δ ≤ d ∧ d < r + δ
  have hC_disj : ∀ {p q : ℝ × WithTop ℝ}, p ∈ Set.range B → q ∈ Set.range B → p ≠ q →
      ∀ j : ι₂, ¬ (isFinMatch p j ∧ isFinMatch q j) := by
    rintro p q ⟨i₁, rfl⟩ ⟨i₂, rfl⟩ hpq j ⟨hpj, hqj⟩
    cases hb₁ : (B i₁).2 with
    | top =>
      cases hb₂ : (B i₂).2 with
      | top =>
        simp only [isFinMatch, hb₁, hb₂] at hpj hqj
        have heq1 : (B i₁).1 = (B i₂).1 := hcoord_close i₁ i₂ (by simp) (by simp) (by
          rw [abs_sub_lt_iff]; constructor <;> linarith [hpj.2.1, hpj.2.2, hqj.2.1, hqj.2.2])
        exact hpq (Prod.ext heq1 (hb₁.trans hb₂.symm))
      | coe r₂ =>
        simp only [isFinMatch, hb₁, hb₂] at hpj hqj
        rcases hqj with ⟨d, hd, _⟩; rw [hpj.1] at hd; exact absurd hd WithTop.top_ne_coe
    | coe r₁ =>
      cases hb₂ : (B i₂).2 with
      | top =>
        simp only [isFinMatch, hb₁, hb₂] at hpj hqj
        rcases hpj with ⟨d, hd, _⟩; rw [hqj.1] at hd; exact absurd hd WithTop.top_ne_coe
      | coe r₂ =>
        simp only [isFinMatch, hb₁, hb₂] at hpj hqj
        rcases hpj with ⟨d₁, hd₁, hc1l, hc1u, hr1l, hr1u⟩
        rcases hqj with ⟨d₂, hd₂, hc2l, hc2u, hr2l, hr2u⟩
        have hd_eq : d₁ = d₂ := WithTop.coe_inj.mp (hd₁.symm.trans hd₂)
        subst hd_eq
        have h1 : (B i₁).1 = (B i₂).1 := hcoord_close i₁ i₂ (by simp) (by simp) (by
          rw [abs_sub_lt_iff]; constructor <;> linarith)
        have h2 : r₁ = r₂ := hcoord_close i₁ i₂ (hmem_snd i₁ hb₁) (hmem_snd i₂ hb₂) (by
          rw [abs_sub_lt_iff]; constructor <;> linarith)
        exact hpq (Prod.ext h1 (hb₁.trans (congrArg _ h2 |>.trans hb₂.symm)))
  have hfiber_card : ∀ p ∈ Set.range B,
      Fintype.card {i : ι₁ // B i = p} = Fintype.card {j : ι₂ // isFinMatch p j} := by
    rintro p ⟨i₀, rfl⟩
    cases hb₀ : (B i₀).2 with
    | top =>
      let a := (B i₀).1
      have eB_sub : {i : ι₁ // B i = (a, ⊤)} ≃
          {i : ι₁ // a - η ≤ (B i).1 ∧ (B i).1 < a + η ∧ (T_large : WithTop ℝ) ≤ (B i).2} :=
        Equiv.subtypeEquivRight fun i ↦ by
          simp only [Prod.ext_iff]
          refine ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith, h2 ▸ le_top⟩, fun ⟨hl, hu, hT⟩ ↦ ?_⟩
          have h1 : (B i).1 = a := hcoord_close i i₀ (by simp) (by simp [a]) (by
            rw [abs_sub_lt_iff]; constructor <;> linarith)
          refine ⟨h1, ?_⟩
          cases hb : (B i).2 with
          | top => rfl
          | coe r =>
            exact absurd ((WithTop.coe_le_coe.mp (hb ▸ hT)).trans_lt
              (by have := hB_lt_T i r hb; linarith [NNReal.coe_nonneg ε])) (lt_irrefl _)
      have eB_outer :
          {i : ι₁ // a - (2 * (ε : ℝ) + η) ≤ (B i).1 ∧ (B i).1 < a + (2 * (ε : ℝ) + η) ∧
            ((T_large - 2 * (ε : ℝ) : ℝ) : WithTop ℝ) ≤ (B i).2} ≃
          {i : ι₁ // B i = (a, ⊤)} :=
        Equiv.subtypeEquivRight fun i ↦ by
          simp only [Prod.ext_iff]
          refine ⟨fun ⟨hl, hu, hT⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦
            ⟨by linarith [NNReal.coe_nonneg ε], by linarith [NNReal.coe_nonneg ε], h2 ▸ le_top⟩⟩
          have h1 : (B i).1 = a := hcoord_close i i₀ (by simp) (by simp [a]) (by
            rw [abs_sub_lt_iff]; constructor <;> linarith)
          refine ⟨h1, ?_⟩
          cases hb : (B i).2 with
          | top => rfl
          | coe r =>
            exact absurd ((WithTop.coe_le_coe.mp (hb ▸ hT)).trans_lt
              (by have := hB_lt_T i r hb; linarith [NNReal.coe_nonneg ε])) (lt_irrefl _)
      have eC_sub : {j : ι₂ // isFinMatch (a, ⊤) j} ≃
          {j : ι₂ // a - δ ≤ (C j).1 ∧ (C j).1 < a + δ ∧
            ((T_large - (ε : ℝ) : ℝ) : WithTop ℝ) ≤ (C j).2} :=
        Equiv.subtypeEquivRight fun j ↦ by
          simp only [isFinMatch]
          refine ⟨fun ⟨hjtop, hl, hu⟩ ↦ ⟨hl, hu, hjtop ▸ le_top⟩, fun ⟨hl, hu, hT⟩ ↦ ⟨?_, hl, hu⟩⟩
          cases hc : (C j).2 with
          | top => rfl
          | coe d =>
            exact absurd ((WithTop.coe_le_coe.mp (hc ▸ hT)).trans_lt
              (by have := hC_lt_T j d hc; linarith [NNReal.coe_nonneg ε])) (lt_irrefl _)
      have hle1 := card_box_le_of_interleaving_top B C I (s₁ := a - η) (s₂ := a + η)
        (t₁ := T_large) (by linarith)
        (by have := hB_fst_lt_T i₀; dsimp only [a]; linarith [NNReal.coe_nonneg ε])
      have hle2 := card_box_le_of_interleaving_top C B I.symm (s₁ := a - δ) (s₂ := a + δ)
        (t₁ := T_large - (ε : ℝ)) (by linarith)
        (by have := hB_fst_lt_T i₀; dsimp only [a, δ]; linarith [NNReal.coe_nonneg ε])
      rw [show a - η - (ε : ℝ) = a - δ by dsimp only [δ]; ring,
        show a + η + (ε : ℝ) = a + δ by dsimp only [δ]; ring] at hle1
      rw [show a - δ - (ε : ℝ) = a - (2 * (ε : ℝ) + η) by dsimp only [δ]; ring,
        show a + δ + (ε : ℝ) = a + (2 * (ε : ℝ) + η) by dsimp only [δ]; ring,
        show T_large - (ε : ℝ) - (ε : ℝ) = T_large - 2 * (ε : ℝ) by ring] at hle2
      have h1' : Nat.card {i : ι₁ // B i = (a, ⊤)} ≤
          Nat.card {j : ι₂ // isFinMatch (a, ⊤) j} := by
        rw [Nat.card_congr eB_sub, Nat.card_congr eC_sub]; exact hle1
      have h2' : Nat.card {j : ι₂ // isFinMatch (a, ⊤) j} ≤
          Nat.card {i : ι₁ // B i = (a, ⊤)} := by
        rw [Nat.card_congr eC_sub, ← Nat.card_congr eB_outer]; exact hle2
      have hcard_eq : Nat.card {i : ι₁ // B i = B i₀} =
          Nat.card {j : ι₂ // isFinMatch (B i₀) j} := by
        have hbi : B i₀ = (a, ⊤) := Prod.ext rfl hb₀
        rw [hbi]; exact le_antisymm h1' h2'
      simpa only [Nat.card_eq_fintype_card] using hcard_eq
    | coe r =>
      let a := (B i₀).1
      have har_gap : g ≤ r - a := hglen i₀ r hb₀
      have eB_sub : {i : ι₁ // B i = (a, (r : WithTop ℝ))} ≃
          {i : ι₁ // a - η ≤ (B i).1 ∧ (B i).1 < a + η ∧
            ((r - η : ℝ) : WithTop ℝ) ≤ (B i).2 ∧ (B i).2 < ((r + η : ℝ) : WithTop ℝ)} :=
        Equiv.subtypeEquivRight fun i ↦ by
          simp only [Prod.ext_iff]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨by linarith, by linarith, h2 ▸ WithTop.coe_le_coe.mpr (by linarith),
              h2 ▸ WithTop.coe_lt_coe.mpr (by linarith)⟩
          · rintro ⟨hl, hu, hrl, hru⟩
            have h1 : (B i).1 = a := hcoord_close i i₀ (by simp) (by simp [a]) (by
              rw [abs_sub_lt_iff]; constructor <;> linarith)
            obtain ⟨r', hr', hlt⟩ := isFinite_barSnd_of_lt_coe hru
            have hr_le : r - η ≤ r' := WithTop.coe_le_coe.mp (hr' ▸ hrl)
            have h2 : r' = r := hcoord_close i i₀ (hmem_snd i hr') (hmem_snd i₀ hb₀) (by
              rw [abs_sub_lt_iff]; constructor <;> linarith)
            exact ⟨h1, hr'.trans (congrArg _ h2)⟩
      have eB_outer :
          {i : ι₁ // a - (2 * (ε : ℝ) + η) ≤ (B i).1 ∧ (B i).1 < a + (2 * (ε : ℝ) + η) ∧
            ((r - (2 * (ε : ℝ) + η) : ℝ) : WithTop ℝ) ≤ (B i).2 ∧
            (B i).2 < ((r + (2 * (ε : ℝ) + η) : ℝ) : WithTop ℝ)} ≃
          {i : ι₁ // B i = (a, (r : WithTop ℝ))} :=
        Equiv.subtypeEquivRight fun i ↦ by
          simp only [Prod.ext_iff]
          constructor
          · rintro ⟨hl, hu, hrl, hru⟩
            have h1 : (B i).1 = a := hcoord_close i i₀ (by simp) (by simp [a]) (by
              rw [abs_sub_lt_iff]; constructor <;> linarith)
            obtain ⟨r', hr', hlt⟩ := isFinite_barSnd_of_lt_coe hru
            have hr_le : r - (2 * (ε : ℝ) + η) ≤ r' := WithTop.coe_le_coe.mp (hr' ▸ hrl)
            have h2 : r' = r := hcoord_close i i₀ (hmem_snd i hr') (hmem_snd i₀ hb₀) (by
              rw [abs_sub_lt_iff]; constructor <;> linarith)
            exact ⟨h1, hr'.trans (congrArg _ h2)⟩
          · rintro ⟨h1, h2⟩
            exact ⟨by linarith [NNReal.coe_nonneg ε], by linarith [NNReal.coe_nonneg ε],
              h2 ▸ WithTop.coe_le_coe.mpr (by linarith [NNReal.coe_nonneg ε]),
              h2 ▸ WithTop.coe_lt_coe.mpr (by linarith [NNReal.coe_nonneg ε])⟩
      have eC_sub : {j : ι₂ // isFinMatch (a, (r : WithTop ℝ)) j} ≃
          {j : ι₂ // a - δ ≤ (C j).1 ∧ (C j).1 < a + δ ∧
            ((r - δ : ℝ) : WithTop ℝ) ≤ (C j).2 ∧ (C j).2 < ((r + δ : ℝ) : WithTop ℝ)} :=
        Equiv.subtypeEquivRight fun j ↦ by
          simp only [isFinMatch]
          constructor
          · rintro ⟨d, hd, h1, h2, h3, h4⟩
            exact ⟨h1, h2, hd ▸ WithTop.coe_le_coe.mpr h3, hd ▸ WithTop.coe_lt_coe.mpr h4⟩
          · rintro ⟨h1, h2, h3, h4⟩
            obtain ⟨d, hd, hlt⟩ := isFinite_barSnd_of_lt_coe h4
            exact ⟨d, hd, h1, h2, WithTop.coe_le_coe.mp (hd ▸ h3), hlt⟩
      have hle1 := card_box_le_of_interleaving_fin B C I (s₁ := a - η) (s₂ := a + η)
        (t₁ := r - η) (t₂ := r + η) (by linarith) (by linarith) (by linarith)
      have hle2 := card_box_le_of_interleaving_fin C B I.symm (s₁ := a - δ) (s₂ := a + δ)
        (t₁ := r - δ) (t₂ := r + δ) (by linarith) (by dsimp only [δ]; linarith) (by linarith)
      rw [show a - η - (ε : ℝ) = a - δ by dsimp only [δ]; ring,
        show a + η + (ε : ℝ) = a + δ by dsimp only [δ]; ring,
        show r - η - (ε : ℝ) = r - δ by dsimp only [δ]; ring,
        show r + η + (ε : ℝ) = r + δ by dsimp only [δ]; ring] at hle1
      rw [show a - δ - (ε : ℝ) = a - (2 * (ε : ℝ) + η) by dsimp only [δ]; ring,
        show a + δ + (ε : ℝ) = a + (2 * (ε : ℝ) + η) by dsimp only [δ]; ring,
        show r - δ - (ε : ℝ) = r - (2 * (ε : ℝ) + η) by dsimp only [δ]; ring,
        show r + δ + (ε : ℝ) = r + (2 * (ε : ℝ) + η) by dsimp only [δ]; ring] at hle2
      have h1' : Nat.card {i : ι₁ // B i = (a, (r : WithTop ℝ))} ≤
          Nat.card {j : ι₂ // isFinMatch (a, (r : WithTop ℝ)) j} := by
        rw [Nat.card_congr eB_sub, Nat.card_congr eC_sub]; exact hle1
      have h2' : Nat.card {j : ι₂ // isFinMatch (a, (r : WithTop ℝ)) j} ≤
          Nat.card {i : ι₁ // B i = (a, (r : WithTop ℝ))} := by
        rw [Nat.card_congr eC_sub, ← Nat.card_congr eB_outer]; exact hle2
      have hcard_eq : Nat.card {i : ι₁ // B i = B i₀} =
          Nat.card {j : ι₂ // isFinMatch (B i₀) j} := by
        have hbi : B i₀ = (a, (r : WithTop ℝ)) := Prod.ext rfl hb₀
        rw [hbi]; exact le_antisymm h1' h2'
      simpa only [Nat.card_eq_fintype_card] using hcard_eq
  let e_fib : ∀ p : Set.range B, {i : ι₁ // B i = p.1} ≃ {j : ι₂ // isFinMatch p.1 j} :=
    fun p ↦ Fintype.equivOfCardEq (hfiber_card p.1 p.2)
  have hj_uniq : ∀ {j : ι₂} {p₁ p₂ : Set.range B},
      isFinMatch p₁.1 j → isFinMatch p₂.1 j → p₁ = p₂ := by
    intro j p₁ p₂ h₁ h₂
    by_contra hne
    exact hC_disj p₁.2 p₂.2 (fun h ↦ hne (Subtype.ext h)) j ⟨h₁, h₂⟩
  have hsymm_congr : ∀ {j : ι₂} {p p' : Set.range B} (hp : isFinMatch p.1 j)
      (hp' : isFinMatch p'.1 j), p = p' →
      ((e_fib p).symm ⟨j, hp⟩).1 = ((e_fib p').symm ⟨j, hp'⟩).1 := by
    rintro _ _ _ _ _ rfl; rfl
  let toFun : ι₁ → Option ι₂ := fun i ↦ some (e_fib ⟨B i, i, rfl⟩ ⟨i, rfl⟩).1
  let invFun : ι₂ → Option ι₁ := fun j ↦
    if h : ∃ p : Set.range B, isFinMatch p.1 j then
      let p := Classical.choose h
      some ((e_fib p).symm ⟨j, Classical.choose_spec h⟩).1
    else none
  have hinv_iff : ∀ i j, invFun j = some i ↔ toFun i = some j := by
    intro i j
    simp only [toFun, Option.some.injEq]
    constructor
    · intro hinv
      by_cases hex : ∃ p : Set.range B, isFinMatch p.1 j
      · simp only [invFun, hex, ↓reduceDIte, Option.some.injEq] at hinv
        let p := Classical.choose hex
        have hsp : isFinMatch p.1 j := Classical.choose_spec hex
        have hi_eq : ((e_fib p).symm ⟨j, hsp⟩).1 = i := hinv
        have hBi : B i = p.1 := hi_eq ▸ ((e_fib p).symm ⟨j, hsp⟩).2
        have hp_eq : p = ⟨B i, i, rfl⟩ := Subtype.ext hBi.symm
        have hst : (⟨i, hBi⟩ : {i' : ι₁ // B i' = p.1}) = (e_fib p).symm ⟨j, hsp⟩ :=
          Subtype.ext hi_eq.symm
        have happ := congrArg (fun x ↦ ((e_fib p) x).1) hst
        simp only [Equiv.apply_symm_apply] at happ
        have hf : ∀ {q : Set.range B} (hq : B i = q.1), p = q →
            ((e_fib q) ⟨i, hq⟩).1 = j := by rintro q hq rfl; exact happ
        exact hf (rfl : B i = (⟨B i, i, rfl⟩ : Set.range B).1) hp_eq
      · dsimp only [invFun] at hinv; rw [dite_eq_right hex] at hinv; cases hinv
    · rintro rfl
      have hex : ∃ p : Set.range B, isFinMatch p.1 (e_fib ⟨B i, i, rfl⟩ ⟨i, rfl⟩).1 :=
        ⟨⟨B i, i, rfl⟩, (e_fib ⟨B i, i, rfl⟩ ⟨i, rfl⟩).2⟩
      simp only [invFun, hex, ↓reduceDIte, Option.some.injEq]
      have hsp := Classical.choose_spec hex
      have hp_id : Classical.choose hex = ⟨B i, i, rfl⟩ :=
        hj_uniq hsp (e_fib ⟨B i, i, rfl⟩ ⟨i, rfl⟩).2
      rw [hsymm_congr hsp (e_fib ⟨B i, i, rfl⟩ ⟨i, rfl⟩).2 hp_id]
      exact congrArg Subtype.val ((e_fib ⟨B i, i, rfl⟩).symm_apply_apply ⟨i, rfl⟩)
  let μ : ι₁ ≃. ι₂ := { toFun := toFun, invFun := invFun, inv := hinv_iff }
  have hMatch : BarcodeMatching B C δ' := by
    refine ⟨by dsimp only [δ']; linarith [NNReal.coe_nonneg ε], μ, ?_, ?_, ?_⟩
    · intro i j hij
      have hj : j = (e_fib ⟨B i, i, rfl⟩ ⟨i, rfl⟩).1 := Option.some.inj hij.symm
      have hm : isFinMatch (B i) j := hj ▸ (e_fib ⟨B i, i, rfl⟩ ⟨i, rfl⟩).2
      cases hb : (B i).2 with
      | top =>
        simp only [isFinMatch, hb] at hm
        rw [show B i = ((B i).1, ⊤) from Prod.ext rfl hb,
          show C j = ((C j).1, ⊤) from Prod.ext rfl hm.1, barDist_top_top]
        exact ENNReal.ofReal_le_ofReal (abs_sub_le_iff.mpr
          ⟨by dsimp only [δ, δ']; linarith [hm.2.1],
            by dsimp only [δ, δ']; linarith [hm.2.2]⟩)
      | coe r =>
        simp only [isFinMatch, hb] at hm
        rcases hm with ⟨d, hd, h1, h2, h3, h4⟩
        rw [show B i = ((B i).1, (r : WithTop ℝ)) from Prod.ext rfl hb,
          show C j = ((C j).1, (d : WithTop ℝ)) from Prod.ext rfl hd, barDist_coe_coe]
        exact ENNReal.ofReal_le_ofReal (max_le
          (abs_sub_le_iff.mpr ⟨by dsimp only [δ, δ']; linarith, by dsimp only [δ, δ']; linarith⟩)
          (abs_sub_le_iff.mpr ⟨by dsimp only [δ, δ']; linarith, by dsimp only [δ, δ']; linarith⟩))
    · intro i hi; simp [μ, toFun] at hi
    · intro j hj
      have hno : ¬ ∃ p : Set.range B, isFinMatch p.1 j := by
        intro hex
        change invFun j = none at hj
        dsimp only [invFun] at hj
        rw [dite_eq_left hex] at hj
        cases hj
      cases hc : (C j).2 with
      | top =>
        have h_top_le : Nat.card {j' : ι₂ // (C j').2 = ⊤} ≤
            Nat.card {i' : ι₁ // (B i').2 = ⊤} := by
          let L := -M_fin - 1
          let R := M_fin + 1
          have hLR : L ≤ R := by dsimp only [L, R]; linarith
          have hRT : R + 2 * (ε : ℝ) ≤ T_large - (ε : ℝ) := by
            dsimp only [R, T_large]; linarith [NNReal.coe_nonneg ε, hη]
          have eC_top : {j' : ι₂ // (C j').2 = ⊤} ≃
              {j' : ι₂ // L ≤ (C j').1 ∧ (C j').1 < R ∧
                ((T_large - (ε : ℝ) : ℝ) : WithTop ℝ) ≤ (C j').2} :=
            Equiv.subtypeEquivRight fun j' ↦ by
              constructor
              · intro htop
                have hm : |(C j').1| ≤ M_fin :=
                  (abs_fst_le_maxFiniteCoord C j').trans (le_max_right _ _)
                have habs := abs_le.mp hm
                exact ⟨by dsimp only [L]; linarith, by dsimp only [R]; linarith, htop ▸ le_top⟩
              · rintro ⟨_, _, hT⟩
                cases hc' : (C j').2 with
                | top => rfl
                | coe d' =>
                  exact absurd ((WithTop.coe_le_coe.mp (hc' ▸ hT)).trans_lt
                    (by have := hC_lt_T j' d' hc'; linarith [NNReal.coe_nonneg ε])) (lt_irrefl _)
          have eB_top : {i' : ι₁ // L - (ε : ℝ) ≤ (B i').1 ∧ (B i').1 < R + (ε : ℝ) ∧
                ((T_large - (ε : ℝ) - (ε : ℝ) : ℝ) : WithTop ℝ) ≤ (B i').2} ≃
              {i' : ι₁ // (B i').2 = ⊤} :=
            Equiv.subtypeEquivRight fun i' ↦ by
              constructor
              · rintro ⟨_, _, hT⟩
                cases hb' : (B i').2 with
                | top => rfl
                | coe r' =>
                  exact absurd ((WithTop.coe_le_coe.mp (hb' ▸ hT)).trans_lt
                    (by have := hB_lt_T i' r' hb'; linarith [NNReal.coe_nonneg ε])) (lt_irrefl _)
              · intro htop
                have hm : |(B i').1| ≤ M_fin :=
                  (abs_fst_le_maxFiniteCoord B i').trans (le_max_left _ _)
                have habs := abs_le.mp hm
                exact ⟨by dsimp only [L]; linarith [NNReal.coe_nonneg ε],
                  by dsimp only [R]; linarith [NNReal.coe_nonneg ε], htop ▸ le_top⟩
          have hle := card_box_le_of_interleaving_top C B I.symm hLR hRT
          rw [Nat.card_congr eC_top, ← Nat.card_congr eB_top]; exact hle
        let ranB_top : Finset (ℝ × WithTop ℝ) :=
          (Finset.univ.image B).filter fun p ↦ p.2 = ⊤
        have hdisj_C : (ranB_top : Set (ℝ × WithTop ℝ)).PairwiseDisjoint
            fun p ↦ Finset.univ.filter fun j' : ι₂ ↦ isFinMatch p j' := by
          intro p₁ hp₁ p₂ hp₂ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro j' hj₁ hj₂
          have hp₁B : p₁ ∈ Set.range B := by
            rcases Finset.mem_image.mp (Finset.mem_filter.mp hp₁).1 with ⟨i', _, rfl⟩
            exact ⟨i', rfl⟩
          have hp₂B : p₂ ∈ Set.range B := by
            rcases Finset.mem_image.mp (Finset.mem_filter.mp hp₂).1 with ⟨i', _, rfl⟩
            exact ⟨i', rfl⟩
          exact hC_disj hp₁B hp₂B hne j'
            ⟨(Finset.mem_filter.mp hj₁).2, (Finset.mem_filter.mp hj₂).2⟩
        have hcard_B_top : Fintype.card {i' : ι₁ // (B i').2 = ⊤} =
            ∑ p ∈ ranB_top, Fintype.card {i' : ι₁ // B i' = p} := by
          rw [Fintype.card_subtype]
          have hpart : (Finset.univ.filter fun i' : ι₁ ↦ (B i').2 = ⊤) =
              ranB_top.biUnion fun p ↦ Finset.univ.filter fun i' : ι₁ ↦ B i' = p := by
            ext i'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
              ranB_top, Finset.mem_image]
            exact ⟨fun hi ↦ ⟨B i', ⟨⟨i', rfl⟩, hi⟩, rfl⟩,
              fun ⟨p, ⟨_, hp⟩, hBi⟩ ↦ hBi ▸ hp⟩
          rw [hpart, Finset.card_biUnion]
          · exact Finset.sum_congr rfl fun p _ ↦ (Fintype.card_subtype _).symm
          · intro p₁ _ p₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro i hi₁ hi₂
            exact hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
        have hcard_C_sub : ∑ p ∈ ranB_top, Fintype.card {j' : ι₂ // isFinMatch p j'} ≤
            Fintype.card {j' : ι₂ // (C j').2 = ⊤} := by
          have hsub_disj :
              (ranB_top.biUnion fun p ↦ Finset.univ.filter fun j' : ι₂ ↦ isFinMatch p j') ⊆
                Finset.univ.filter fun j' : ι₂ ↦ (C j').2 = ⊤ := by
            intro j' hj'
            simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
              ranB_top, Finset.mem_image] at hj' ⊢
            rcases hj' with ⟨p, ⟨⟨i', rfl⟩, hp2⟩, hm⟩
            simp only [isFinMatch, hp2] at hm
            exact hm.1
          have hle_bi := Finset.card_le_card hsub_disj
          rw [Finset.card_biUnion hdisj_C] at hle_bi
          simpa only [Fintype.card_subtype] using hle_bi
        have hsum_eq : ∑ p ∈ ranB_top, Fintype.card {i' : ι₁ // B i' = p} =
            ∑ p ∈ ranB_top, Fintype.card {j' : ι₂ // isFinMatch p j'} :=
          Finset.sum_congr rfl fun p hp ↦ hfiber_card p (by
            rcases Finset.mem_image.mp (Finset.mem_filter.mp hp).1 with ⟨i', _, rfl⟩
            exact ⟨i', rfl⟩)
        have hset_eq : (ranB_top.biUnion fun p ↦ Finset.univ.filter fun j' : ι₂ ↦
              isFinMatch p j') = Finset.univ.filter fun j' : ι₂ ↦ (C j').2 = ⊤ := by
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro j' hj'
            simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
              ranB_top, Finset.mem_image] at hj' ⊢
            rcases hj' with ⟨p, ⟨⟨i', rfl⟩, hp2⟩, hm⟩
            simp only [isFinMatch, hp2] at hm; exact hm.1
          · rw [Finset.card_biUnion hdisj_C]
            simp only [Nat.card_eq_fintype_card] at h_top_le
            simp only [Fintype.card_subtype] at hcard_C_sub hcard_B_top hsum_eq h_top_le ⊢
            omega
        have hj_mem : j ∈ Finset.univ.filter fun j' : ι₂ ↦ (C j').2 = ⊤ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
        rw [← hset_eq, Finset.mem_biUnion] at hj_mem
        rcases hj_mem with ⟨p, hp, hm⟩
        have hpB : p ∈ Set.range B := by
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hp).1 with ⟨i', _, rfl⟩; exact ⟨i', rfl⟩
        exact absurd ⟨⟨p, hpB⟩, (Finset.mem_filter.mp hm).2⟩ hno
      | coe d =>
        rw [barDiagDist_def, hc]
        apply ENNReal.ofReal_le_ofReal
        by_contra! hgt
        let c := (C j).1
        have h2dc : 2 * δ' < d - c := by dsimp only [c]; linarith
        have hle := card_box_le_of_interleaving_fin C B I.symm (s₁ := c - η / 2)
          (s₂ := c + η / 2) (t₁ := d - η / 2) (t₂ := d + η / 2) (by linarith)
          (by dsimp only [δ'] at h2dc; linarith) (by linarith)
        have hpos_C : 0 < Nat.card {j' : ι₂ // c - η / 2 ≤ (C j').1 ∧ (C j').1 < c + η / 2 ∧
            ((d - η / 2 : ℝ) : WithTop ℝ) ≤ (C j').2 ∧
            (C j').2 < ((d + η / 2 : ℝ) : WithTop ℝ)} := by
          rw [Nat.card_eq_fintype_card, Fintype.card_pos_iff]
          exact ⟨⟨j, by linarith, by linarith, hc ▸ WithTop.coe_le_coe.mpr (by linarith),
            hc ▸ WithTop.coe_lt_coe.mpr (by linarith)⟩⟩
        have hpos_B := hpos_C.trans_le hle
        rw [Nat.card_eq_fintype_card, Fintype.card_pos_iff] at hpos_B
        obtain ⟨⟨i, hi1, hi2, hi3, hi4⟩⟩ := hpos_B
        obtain ⟨r, hr, hrt⟩ := isFinite_barSnd_of_lt_coe hi4
        have hri_ge : d - η / 2 - (ε : ℝ) ≤ r := WithTop.coe_le_coe.mp (hr ▸ hi3)
        refine hno ⟨⟨B i, i, rfl⟩, ?_⟩
        simp only [isFinMatch, hr]
        refine ⟨d, hc, ?_, ?_, ?_, ?_⟩
        · dsimp only [c] at hi2; dsimp only [δ]; linarith
        · dsimp only [c] at hi1; dsimp only [δ]; linarith
        · dsimp only [δ]; linarith
        · dsimp only [δ]; linarith
  exact (barcodeBottleneckDist_le_of_matching hMatch).trans
    ((ENNReal.ofReal_le_ofReal hδ'_le).trans_eq
      ((ENNReal.ofReal_add (NNReal.coe_nonneg ε) η₀.coe_nonneg).trans
        (by rw [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal])))

end RankBoxAndDisjointSquares

end CategoryTheory

end
