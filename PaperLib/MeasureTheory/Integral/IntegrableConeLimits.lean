/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Order.Domain.ConeLimits
public import PaperLib.MeasureTheory.Integral.IntegrableCone
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Subobject.WellPowered
public import Mathlib.CategoryTheory.Generator.Basic
public import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems

/-!
# Limits, Well-Poweredness, Adjoint Functor Theorem, and Colimits for Integrable Cones

Given a measurability base `Ctx : MeasurabilityBase.{u}`, this module constructs all small limits
in `MeasurableCone Ctx` and `IntegrableCone Ctx`, proves the Special Adjoint Functor Theorem for
`IntegrableCone Ctx`, and deduces cocompleteness (`HasColimitsOfSize.{u, u}`).

## Main Definitions and Results

* `MeasureTheory.conePiMeasurableCone`, `MeasureTheory.conePiIntegrableCone`: small products on
  `Order.ConePi`, giving `HasProducts.{u} (MeasurableCone Ctx)` and
  `HasProducts.{u} (IntegrableCone Ctx)`.
* `MeasureTheory.coneEqualizerMeasurableCone`, `MeasureTheory.coneEqualizerIntegrableCone`: binary
  equalizers on `Order.ConeEqualizer` with order-reflecting inclusion
  `MeasureTheory.coneEqualizerIncl_reflects_le`, giving `HasEqualizers` and `HasLimitsOfSize.{u, u}`
  for both `MeasurableCone Ctx` and `IntegrableCone Ctx`.
* `MeasureTheory.integrableConeOfEquiv`, `MeasureTheory.integrableConeOfEquivIso`: transport of an
  integrable cone structure along a bijection `e : C ≃ S`.
* `MeasureTheory.isSeparator_unitIntegrableCone`,
  `MeasureTheory.isCoseparator_unitIntegrableCone`,
  `MeasureTheory.instWellPoweredIntegrableCone`: separator, coseparator, and `u`-well-poweredness.
* `MeasureTheory.isRightAdjoint_of_preservesLimits_integrableCone`,
  `MeasureTheory.instHasColimitsIntegrableCone`: Special Adjoint Functor Theorem and cocompleteness.

## Axioms

All results rely only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open CategoryTheory CategoryTheory.Limits
open Order.PositiveCone
open scoped NNReal ENNReal

namespace MeasureTheory

universe u v w

variable {Ctx : MeasurabilityBase.{u}}

/-! ### 1. Small Products of Measurable and Integrable Cones -/

section ConePi

/-- Pull back a measurability test `m` on `C i` along `Order.ConePi.proj i`. -/
noncomputable def conePiTest {I : Type u} (C : I → MeasurableCone Ctx) {X : Ctx.Obj} (i : I)
    (m : Ctx.Carrier X → Order.ConeDual (C i)) :
    Ctx.Carrier X → Order.ConeDual (Order.ConePi fun j : I ↦ (C j : Type u)) :=
  fun r ↦ (m r).comp (Order.ConePi.proj (P := fun j : I ↦ (C j : Type u)) i).toConeLinearMap

/-- Definitional characterization of `conePiTest`. -/
theorem conePiTest_def {I : Type u} (C : I → MeasurableCone Ctx) {X : Ctx.Obj} (i : I)
    (m : Ctx.Carrier X → Order.ConeDual (C i)) :
    conePiTest C i m =
      fun r ↦
        (m r).comp (Order.ConePi.proj (P := fun j : I ↦ (C j : Type u)) i).toConeLinearMap := by
  rfl

/-- Evaluating a pulled-back product test at `(r, x)` equals `m r (x.toFun i)`. -/
@[simp]
theorem conePiTest_apply {I : Type u} (C : I → MeasurableCone Ctx) {X : Ctx.Obj} (i : I)
    (m : Ctx.Carrier X → Order.ConeDual (C i)) (r : Ctx.Carrier X)
    (x : Order.ConePi fun j : I ↦ (C j : Type u)) :
    conePiTest C i m r x = m r (x.toFun i) := by
  rfl

private noncomputable def conePiSingle {I : Type u} (C : I → MeasurableCone Ctx) (i : I)
    (y : C i) : Order.ConePi fun j : I ↦ (C j : Type u) := by
  classical
  refine Order.ConePi.mk' (fun j ↦ if h : j = i then h ▸ y else 0) ⟨coneNorm y, fun j ↦ ?_⟩
  split_ifs with h
  · subst h; exact le_rfl
  · simp

private theorem conePiSingle_apply_self {I : Type u} (C : I → MeasurableCone Ctx) (i : I)
    (y : C i) : (conePiSingle C i y).toFun i = y := by
  classical simp [conePiSingle]

private theorem coneNorm_conePiSingle_le {I : Type u} (C : I → MeasurableCone Ctx) (i : I)
    (y : C i) : coneNorm (conePiSingle C i y) ≤ coneNorm y := by
  classical
  rw [Order.ConePi.coneNorm_le_iff]
  intro j
  simp only [conePiSingle, Order.ConePi.mk'_toFun]
  split_ifs with h
  · subst h; exact le_rfl
  · simp

/-- Pulling back a factor test along a product projection preserves its dual norm. -/
theorem coneDualNorm_conePiTest {I : Type u} (C : I → MeasurableCone Ctx) {X : Ctx.Obj} (i : I)
    {m : Ctx.Carrier X → Order.ConeDual (C i)} (hm : m ∈ (C i).ms.tests X) (r : Ctx.Carrier X) :
    Order.coneDualNorm (conePiTest C i m r) = Order.coneDualNorm (m r) := by
  have hmem_i : ∀ {x : Order.ConePi fun j : I ↦ (C j : Type u)},
      x ∈ Order.unitBall (Order.ConePi fun j : I ↦ (C j : Type u)) →
      x.toFun i ∈ Order.unitBall (C i) := fun hx ↦
    Order.mem_unitBall_iff.mpr <|
      (Order.ConePi.coneNorm_apply_le _ i).trans (Order.mem_unitBall_iff.mp hx)
  have hb_pi : BddAbove ((conePiTest C i m r) '' Order.unitBall
      (Order.ConePi fun j : I ↦ (C j : Type u))) :=
    ⟨1, by rintro _ ⟨x, hx, rfl⟩; exact (C i).ms.le_one_of_mem_unitBall hm r _ (hmem_i hx)⟩
  apply le_antisymm
  · refine Order.coneDualNorm_le_of_forall_unitBall fun x hx ↦ ?_
    rw [Order.coneDualNorm_def]
    exact le_csSup ((C i).ms.bddAbove_image_unitBall hm r) ⟨x.toFun i, hmem_i hx, rfl⟩
  · rw [Order.coneDualNorm_def]
    refine csSup_le' ?_
    rintro _ ⟨y, hy, rfl⟩
    have hx_ball : conePiSingle C i y ∈
        Order.unitBall (Order.ConePi fun j : I ↦ (C j : Type u)) :=
      Order.mem_unitBall_iff.mpr <|
        (coneNorm_conePiSingle_le C i y).trans (Order.mem_unitBall_iff.mp hy)
    rw [Order.coneDualNorm_def]
    refine le_csSup hb_pi ⟨conePiSingle C i y, hx_ball, ?_⟩
    simp [conePiTest_apply, conePiSingle_apply_self]

/-- The product measurability structure on `Order.ConePi fun i ↦ (C i : Type u)`. -/
noncomputable def conePiMeasurabilityStructure {I : Type u} (C : I → MeasurableCone Ctx) :
    MeasurabilityStructure Ctx (Order.ConePi fun i : I ↦ (C i : Type u)) where
  tests X := { p | ∃ (i : I) (m : Ctx.Carrier X → Order.ConeDual (C i)),
    m ∈ (C i).ms.tests X ∧ p = conePiTest C i m }
  le_one_of_mem_unitBall := by
    rintro X p ⟨i, m, hm, rfl⟩ r x hx
    exact (C i).ms.le_one_of_mem_unitBall hm r (x.toFun i) <|
      Order.mem_unitBall_iff.mpr <|
        (Order.ConePi.coneNorm_apply_le x i).trans (Order.mem_unitBall_iff.mp hx)
  measurable_eval_of_mem_unitBall := by
    rintro X p ⟨i, m, hm, rfl⟩ x hx
    exact (C i).ms.measurable_eval_of_mem_unitBall hm (x.toFun i) <|
      Order.mem_unitBall_iff.mpr <|
        (Order.ConePi.coneNorm_apply_le x i).trans (Order.mem_unitBall_iff.mp hx)
  comp_mem := by
    rintro X Y p ⟨i, m, hm, rfl⟩ φ hφ
    exact ⟨i, fun s ↦ m (φ s), (C i).ms.comp_mem hm hφ, rfl⟩
  sep x₁ x₂ h :=
    Order.ConePi.ext (funext fun i ↦ (C i).ms.sep (x₁.toFun i) (x₂.toFun i) fun m hm ↦
      h (conePiTest C i m) ⟨i, m, hm, rfl⟩)
  norm_eq_sSup := by
    refine MeasurabilityStructure.norm_eq_sSup_of_forall_pos ?_ ?_
    · rintro p ⟨i, m, hm, rfl⟩ x hx
      exact (C i).ms.le_one_of_mem_unitBall hm default (x.toFun i) <|
        Order.mem_unitBall_iff.mpr <|
          (Order.ConePi.coneNorm_apply_le x i).trans (Order.mem_unitBall_iff.mp hx)
    · intro x hx ε hε
      have hpos : 0 < coneNorm x := Order.coneNorm_pos_iff.mpr hx
      have hne_I : Nonempty I := by
        by_contra hI
        have _ : IsEmpty I := not_nonempty_iff.mp hI
        exact hpos.ne' (Order.ConePi.coneNorm_of_isEmpty x)
      let δ : ℝ≥0 := min (ε / 2) (coneNorm x / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hpos)
      have hδ_lt : δ < coneNorm x := (min_le_right _ _).trans_lt (half_lt_self hpos)
      have hlt_sSup : coneNorm x - δ < sSup (Set.range fun i : I ↦ coneNorm (x.toFun i)) := by
        rw [← Order.ConePi.coneNorm_def]
        exact tsub_lt_self hpos hδ_pos
      rcases exists_lt_of_lt_csSup (Set.range_nonempty _) hlt_sSup with ⟨_, ⟨i, rfl⟩, hi⟩
      have hxi_ne : x.toFun i ≠ 0 := Order.coneNorm_pos_iff.mp ((tsub_pos_of_lt hδ_lt).trans hi)
      have hnorm_le_i : coneNorm x ≤ coneNorm (x.toFun i) + ε / 2 := by
        have h1 : coneNorm x ≤ coneNorm (x.toFun i) + δ := by
          rw [← tsub_add_cancel_of_le hδ_lt.le]
          exact add_le_add_left hi.le δ
        exact h1.trans (add_le_add_right (min_le_left _ _) _)
      rcases (C i).ms.norm_le_div_add_of_pos hxi_ne (half_pos hε) with ⟨m, hm, hm0, hmi⟩
      refine ⟨conePiTest C i m, ⟨i, m, hm, rfl⟩, ?_, ?_⟩
      · intro hp0
        apply hm0
        ext y
        have hpy : conePiTest C i m default (conePiSingle C i y) = 0 := by rw [hp0]; rfl
        simpa [conePiTest_apply, conePiSingle_apply_self] using hpy
      · rw [coneDualNorm_conePiTest C i hm default, conePiTest_apply]
        calc
          coneNorm x ≤ coneNorm (x.toFun i) + ε / 2 := hnorm_le_i
          _ ≤ (m default (x.toFun i) / Order.coneDualNorm (m default) + ε / 2) + ε / 2 :=
            add_le_add_left hmi _
          _ = m default (x.toFun i) / Order.coneDualNorm (m default) + ε := by
            rw [add_assoc, add_halves]

/-- Definitional characterization of the tests of `conePiMeasurabilityStructure`. -/
theorem conePiMeasurabilityStructure_tests {I : Type u} (C : I → MeasurableCone Ctx)
    (X : Ctx.Obj) :
    (conePiMeasurabilityStructure C).tests X =
      { p | ∃ (i : I) (m : Ctx.Carrier X → Order.ConeDual (C i)),
        m ∈ (C i).ms.tests X ∧ p = conePiTest C i m } := by
  rfl

/-- The small product of measurable cones `C : I → MeasurableCone Ctx`. -/
@[expose]
noncomputable def conePiMeasurableCone {I : Type u} (C : I → MeasurableCone Ctx) :
    MeasurableCone Ctx :=
  MeasurableCone.of (Order.ConePi fun i : I ↦ (C i : Type u)) (conePiMeasurabilityStructure C)

/-- The underlying carrier of `conePiMeasurableCone C` is `Order.ConePi`. -/
@[simp]
theorem conePiMeasurableCone_carrier {I : Type u} (C : I → MeasurableCone Ctx) :
    (conePiMeasurableCone C : Type u) = Order.ConePi fun i : I ↦ (C i : Type u) :=
  rfl

/-- The `i`-th projection morphism from `conePiMeasurableCone C` to `C i`. -/
noncomputable def conePiProjMeasurableHom {I : Type u} (C : I → MeasurableCone Ctx) (i : I) :
    MeasurableConeHom (conePiMeasurableCone C) (C i) where
  toConeHom := Order.ConePi.proj i
  map_measurablePath' X γ hγ := by
    rw [isMeasurablePath_iff] at hγ ⊢
    refine ⟨?_, fun Y m hm ↦ hγ.2 Y (conePiTest C i m) ⟨i, m, hm, rfl⟩⟩
    rcases Order.isConeBounded_iff.mp hγ.1 with ⟨c, hc⟩
    exact Order.isConeBounded_iff.mpr ⟨c, by
      rintro _ ⟨r, rfl⟩; exact (Order.ConePi.coneNorm_apply_le (γ r) i).trans (hc (γ r) ⟨r, rfl⟩)⟩

/-- Evaluating `conePiProjMeasurableHom C i` returns the `i`-th coordinate. -/
theorem conePiProjMeasurableHom_apply {I : Type u} (C : I → MeasurableCone Ctx) (i : I)
    (x : conePiMeasurableCone C) : conePiProjMeasurableHom C i x = x.toFun i := by
  rfl

/-- The universal morphism into `conePiMeasurableCone C` induced by `f : ∀ i, D ⟶ C i`. -/
noncomputable def conePiLiftMeasurableHom {I : Type u} {D : MeasurableCone Ctx}
    {C : I → MeasurableCone Ctx} (f : ∀ i : I, MeasurableConeHom D (C i)) :
    MeasurableConeHom D (conePiMeasurableCone C) where
  toConeHom := Order.ConePi.lift fun i ↦ (f i).toConeHom
  map_measurablePath' X γ hγ := by
    rw [isMeasurablePath_iff]
    refine ⟨?_, fun Y p hp ↦ ?_⟩
    · rcases Order.isConeBounded_iff.mp hγ.isConeBounded with ⟨c, hc⟩
      exact Order.isConeBounded_iff.mpr ⟨c, by
        rintro _ ⟨r, rfl⟩
        exact ((Order.ConePi.lift fun i ↦ (f i).toConeHom).coneNorm_le (γ r)).trans
          (hc (γ r) ⟨r, rfl⟩)⟩
    · rcases hp with ⟨i, m, hm, rfl⟩
      exact ((f i).map_isMeasurablePath hγ).measurable_pair hm

/-- Coordinate evaluation of `conePiLiftMeasurableHom`. -/
theorem conePiLiftMeasurableHom_apply {I : Type u} {D : MeasurableCone Ctx}
    {C : I → MeasurableCone Ctx} (f : ∀ i : I, MeasurableConeHom D (C i)) (y : D) (i : I) :
    (conePiLiftMeasurableHom f y).toFun i = f i y := by
  rfl

/-- Small products exist in `MeasurableCone Ctx`. -/
noncomputable instance instHasProductsMeasurableCone :
    HasProducts.{u} (MeasurableCone Ctx) :=
  hasProducts_of_limit_fans
    (fun {_} C ↦ Fan.mk (conePiMeasurableCone C) fun i ↦ conePiProjMeasurableHom C i)
    (fun {_} C ↦ Fan.IsLimit.mk _
      (fun s ↦ conePiLiftMeasurableHom fun i ↦ s.proj i)
      (fun _ _ ↦ MeasurableConeHom.ext fun _ ↦ rfl)
      (fun s _ hm ↦ MeasurableConeHom.ext fun x ↦ Order.ConePi.ext (funext fun i ↦
        DFunLike.congr_fun (F := MeasurableConeHom s.pt (C i)) (hm i) x)))

/-- The product of a family of integrable cones is integrable, with coordinatewise integration. -/
theorem isIntegrableCone_conePi {I : Type u} (C : I → IntegrableCone Ctx) :
    IsIntegrableCone (conePiMeasurableCone fun i ↦ (C i).toMeasurableCone) := by
  rw [isIntegrableCone_iff]
  intro X β μ _
  let proj : ∀ i : I, MeasurableConeHom (conePiMeasurableCone fun j ↦ (C j).toMeasurableCone)
      (C i).toMeasurableCone :=
    fun i ↦ conePiProjMeasurableHom (fun j ↦ (C j).toMeasurableCone) i
  have hnorm_le : ∀ i : I,
      coneNorm ((C i).coneIntegral ((proj i).mapPath β) μ) ≤
        β.pathNorm * (μ Set.univ).toNNReal := fun i ↦ by
    have hpath_le : ((proj i).mapPath β).pathNorm ≤ β.pathNorm :=
      MeasurablePath.pathNorm_le_of_forall fun r ↦
        (Order.ConePi.coneNorm_apply_le (β r) i).trans (β.coneNorm_apply_le_pathNorm r)
    exact ((C i).coneNorm_coneIntegral_le ((proj i).mapPath β) μ).trans (mul_le_mul_left hpath_le _)
  let x : Order.ConePi fun i : I ↦ (C i : Type u) :=
    Order.ConePi.mk' (fun i ↦ (C i).coneIntegral ((proj i).mapPath β) μ)
      ⟨β.pathNorm * (μ Set.univ).toNNReal, hnorm_le⟩
  refine ⟨x, hasConeIntegral_iff.mpr ?_⟩
  rintro p ⟨i, m, hm, rfl⟩
  exact (C i).test_coneIntegral ((proj i).mapPath β) μ hm

/-- The small product of integrable cones `C : I → IntegrableCone Ctx`. -/
@[expose]
noncomputable def conePiIntegrableCone {I : Type u} (C : I → IntegrableCone Ctx) :
    IntegrableCone Ctx :=
  IntegrableCone.of (conePiMeasurableCone fun i ↦ (C i).toMeasurableCone)
    (isIntegrableCone_conePi C)

/-- The underlying carrier of `conePiIntegrableCone C` is `Order.ConePi`. -/
@[simp]
theorem conePiIntegrableCone_carrier {I : Type u} (C : I → IntegrableCone Ctx) :
    (conePiIntegrableCone C : Type u) = Order.ConePi fun i : I ↦ (C i : Type u) :=
  rfl

/-- The underlying measurable cone of `conePiIntegrableCone C` is `conePiMeasurableCone`. -/
@[simp]
theorem conePiIntegrableCone_toMeasurableCone {I : Type u} (C : I → IntegrableCone Ctx) :
    (conePiIntegrableCone C).toMeasurableCone =
      conePiMeasurableCone fun i ↦ (C i).toMeasurableCone :=
  rfl

/-- Cone integration in `conePiIntegrableCone C` is computed coordinatewise. -/
theorem conePiIntegrableCone_coneIntegral_apply {I : Type u} (C : I → IntegrableCone Ctx)
    {X : Ctx.Obj} (β : MeasurablePath (conePiIntegrableCone C).toMeasurableCone X)
    (μ : Measure (Ctx.Carrier X)) [IsFiniteMeasure μ] (i : I) :
    ((conePiIntegrableCone C).coneIntegral β μ).toFun i =
      (C i).coneIntegral
        ((conePiProjMeasurableHom (fun j ↦ (C j).toMeasurableCone) i).mapPath β) μ := by
  refine ((C i).coneIntegral_eq_of_hasConeIntegral ?_).symm
  rw [hasConeIntegral_iff]
  intro m hm
  exact (conePiIntegrableCone C).test_coneIntegral β μ
    (m := conePiTest (fun j ↦ (C j).toMeasurableCone) i m) ⟨i, m, hm, rfl⟩

/-- The `i`-th projection morphism from `conePiIntegrableCone C` to `C i`. -/
noncomputable def conePiProj {I : Type u} (C : I → IntegrableCone Ctx) (i : I) :
    IntegrableConeHom (conePiIntegrableCone C) (C i) where
  toMeasurableConeHom := conePiProjMeasurableHom (fun j ↦ (C j).toMeasurableCone) i
  map_coneIntegral' _ β μ _ := conePiIntegrableCone_coneIntegral_apply C β μ i

/-- Evaluating `conePiProj C i` returns the `i`-th coordinate. -/
theorem conePiProj_apply {I : Type u} (C : I → IntegrableCone Ctx) (i : I)
    (x : conePiIntegrableCone C) : conePiProj C i x = x.toFun i := by
  rfl

/-- The universal morphism into `conePiIntegrableCone C` induced by `f : ∀ i, D ⟶ C i`. -/
noncomputable def conePiLift {I : Type u} {D : IntegrableCone Ctx} {C : I → IntegrableCone Ctx}
    (f : ∀ i : I, IntegrableConeHom D (C i)) :
    IntegrableConeHom D (conePiIntegrableCone C) where
  toMeasurableConeHom := conePiLiftMeasurableHom fun i ↦ (f i).toMeasurableConeHom
  map_coneIntegral' _ β μ _ := by
    refine Order.ConePi.ext (funext fun i ↦ ?_)
    change f i (D.coneIntegral β μ) = ((conePiIntegrableCone C).coneIntegral _ μ).toFun i
    rw [conePiIntegrableCone_coneIntegral_apply, (f i).map_coneIntegral β μ]
    congr 1

/-- Coordinate evaluation of `conePiLift`. -/
theorem conePiLift_apply {I : Type u} {D : IntegrableCone Ctx} {C : I → IntegrableCone Ctx}
    (f : ∀ i : I, IntegrableConeHom D (C i)) (y : D) (i : I) :
    (conePiLift f y).toFun i = f i y := by
  rfl

/-- Small products exist in `IntegrableCone Ctx`. -/
noncomputable instance instHasProductsIntegrableCone :
    HasProducts.{u} (IntegrableCone Ctx) :=
  hasProducts_of_limit_fans
    (fun {_} C ↦ Fan.mk (conePiIntegrableCone C) fun i ↦ conePiProj C i)
    (fun {_} C ↦ Fan.IsLimit.mk _
      (fun s ↦ conePiLift fun i ↦ s.proj i)
      (fun _ _ ↦ IntegrableConeHom.ext fun _ ↦ rfl)
      (fun s _ hm ↦ IntegrableConeHom.ext fun x ↦ Order.ConePi.ext (funext fun i ↦
        DFunLike.congr_fun (F := IntegrableConeHom s.pt (C i)) (hm i) x)))

end ConePi

/-! ### 2. Binary Equalizers and Completeness -/

section ConeEqualizer

/-- Restrict a measurability test on `C` along `Order.ConeEqualizer.incl`. -/
def coneEqualizerTest {C D : MeasurableCone Ctx} (f g : MeasurableConeHom C D) {X : Ctx.Obj}
    (m : Ctx.Carrier X → Order.ConeDual C) :
    Ctx.Carrier X → Order.ConeDual (Order.ConeEqualizer f.toConeHom g.toConeHom) :=
  fun r ↦ (m r).comp Order.ConeEqualizer.incl.toConeLinearMap

/-- Definitional characterization of `coneEqualizerTest`. -/
theorem coneEqualizerTest_def {C D : MeasurableCone Ctx} (f g : MeasurableConeHom C D)
    {X : Ctx.Obj} (m : Ctx.Carrier X → Order.ConeDual C) :
    coneEqualizerTest f g m = fun r ↦ (m r).comp Order.ConeEqualizer.incl.toConeLinearMap := by
  rfl

/-- Evaluating a restricted equalizer test at `(r, x)` equals `m r x.val`. -/
@[simp]
theorem coneEqualizerTest_apply {C D : MeasurableCone Ctx} (f g : MeasurableConeHom C D)
    {X : Ctx.Obj} (m : Ctx.Carrier X → Order.ConeDual C) (r : Ctx.Carrier X)
    (x : Order.ConeEqualizer f.toConeHom g.toConeHom) :
    coneEqualizerTest f g m r x = m r x.val := by
  rfl

/-- Restricting a measurability test to the equalizer does not increase its dual norm. -/
theorem coneDualNorm_coneEqualizerTest_le {C D : MeasurableCone Ctx} (f g : MeasurableConeHom C D)
    {X : Ctx.Obj} {m : Ctx.Carrier X → Order.ConeDual C} (hm : m ∈ C.ms.tests X)
    (r : Ctx.Carrier X) :
    Order.coneDualNorm (coneEqualizerTest f g m r) ≤ Order.coneDualNorm (m r) := by
  refine Order.coneDualNorm_le_of_forall_unitBall fun x hx ↦ ?_
  have hx_val : x.val ∈ Order.unitBall C := by
    rw [Order.mem_unitBall_iff] at hx ⊢
    rwa [← Order.ConeEqualizer.coneNorm_eq]
  rw [Order.coneDualNorm_def]
  exact le_csSup (C.ms.bddAbove_image_unitBall hm r) ⟨x.val, hx_val, rfl⟩

/-- The equalizer measurability structure on `Order.ConeEqualizer f.toConeHom g.toConeHom`. -/
def coneEqualizerMeasurabilityStructure {C D : MeasurableCone Ctx} (f g : MeasurableConeHom C D) :
    MeasurabilityStructure Ctx (Order.ConeEqualizer f.toConeHom g.toConeHom) where
  tests X := { p | ∃ m ∈ C.ms.tests X, p = coneEqualizerTest f g m }
  le_one_of_mem_unitBall := by
    rintro X p ⟨m, hm, rfl⟩ r x hx
    exact C.ms.le_one_of_mem_unitBall hm r x.val <|
      Order.mem_unitBall_iff.mpr <|
        (Order.ConeEqualizer.coneNorm_eq x).symm.trans_le (Order.mem_unitBall_iff.mp hx)
  measurable_eval_of_mem_unitBall := by
    rintro X p ⟨m, hm, rfl⟩ x hx
    exact C.ms.measurable_eval_of_mem_unitBall hm x.val <|
      Order.mem_unitBall_iff.mpr <|
        (Order.ConeEqualizer.coneNorm_eq x).symm.trans_le (Order.mem_unitBall_iff.mp hx)
  comp_mem := by
    rintro X Y p ⟨m, hm, rfl⟩ φ hφ
    exact ⟨fun s ↦ m (φ s), C.ms.comp_mem hm hφ, rfl⟩
  sep x₁ x₂ h :=
    Order.ConeEqualizer.ext (C.ms.sep x₁.val x₂.val fun m hm ↦
      h (coneEqualizerTest f g m) ⟨m, hm, rfl⟩)
  norm_eq_sSup := by
    refine MeasurabilityStructure.norm_eq_sSup_of_forall_pos ?_ ?_
    · rintro p ⟨m, hm, rfl⟩ x hx
      exact C.ms.le_one_of_mem_unitBall hm default x.val <|
        Order.mem_unitBall_iff.mpr <|
          (Order.ConeEqualizer.coneNorm_eq x).symm.trans_le (Order.mem_unitBall_iff.mp hx)
    · intro x hx ε hε
      have hx_val_ne : x.val ≠ 0 := fun h0 ↦ hx (Order.ConeEqualizer.ext h0)
      have hx_val_pos : 0 < coneNorm x.val := Order.coneNorm_pos_iff.mpr hx_val_ne
      let ε' : ℝ≥0 := min ε (coneNorm x.val / 2)
      have hε'_pos : 0 < ε' := lt_min hε (half_pos hx_val_pos)
      have hε'_lt : ε' < coneNorm x.val := (min_le_right _ _).trans_lt (half_lt_self hx_val_pos)
      rcases C.ms.norm_le_div_add_of_pos hx_val_ne hε'_pos with ⟨m, hm, _, hxm⟩
      have hmx_ne : m default x.val ≠ 0 := fun h0 ↦ by
        rw [h0, zero_div, zero_add] at hxm
        exact not_lt_of_ge hxm hε'_lt
      have hp0 : coneEqualizerTest f g m default ≠ 0 := fun h0 ↦ hmx_ne <| by
        have hpx : coneEqualizerTest f g m default x = 0 := by rw [h0]; rfl
        exact hpx
      have hbp : BddAbove ((coneEqualizerTest f g m default) ''
          Order.unitBall (Order.ConeEqualizer f.toConeHom g.toConeHom)) :=
        ⟨1, by
          rintro _ ⟨y, hy, rfl⟩
          exact C.ms.le_one_of_mem_unitBall hm default y.val <|
            Order.mem_unitBall_iff.mpr <|
              (Order.ConeEqualizer.coneNorm_eq y).symm.trans_le (Order.mem_unitBall_iff.mp hy)⟩
      have hp_pos : 0 < Order.coneDualNorm (coneEqualizerTest f g m default) :=
        Order.coneDualNorm_pos_of_ne_zero hbp hp0
      have hp_le := coneDualNorm_coneEqualizerTest_le f g hm default
      refine ⟨coneEqualizerTest f g m, ⟨m, hm, rfl⟩, hp0, ?_⟩
      rw [Order.ConeEqualizer.coneNorm_eq, coneEqualizerTest_apply]
      exact hxm.trans
        (add_le_add (div_le_div_of_nonneg_left zero_le hp_pos hp_le) (min_le_left _ _))

/-- Definitional characterization of the tests of `coneEqualizerMeasurabilityStructure`. -/
theorem coneEqualizerMeasurabilityStructure_tests {C D : MeasurableCone Ctx}
    (f g : MeasurableConeHom C D) (X : Ctx.Obj) :
    (coneEqualizerMeasurabilityStructure f g).tests X =
      { p | ∃ m ∈ C.ms.tests X, p = coneEqualizerTest f g m } := by
  rfl

/-- The equalizer measurable cone of `f g : MeasurableConeHom C D`. -/
@[expose]
def coneEqualizerMeasurableCone {C D : MeasurableCone Ctx} (f g : MeasurableConeHom C D) :
    MeasurableCone Ctx :=
  MeasurableCone.of (Order.ConeEqualizer f.toConeHom g.toConeHom)
    (coneEqualizerMeasurabilityStructure f g)

/-- The underlying carrier of `coneEqualizerMeasurableCone f g` is `Order.ConeEqualizer`. -/
@[simp]
theorem coneEqualizerMeasurableCone_carrier {C D : MeasurableCone Ctx}
    (f g : MeasurableConeHom C D) :
    (coneEqualizerMeasurableCone f g : Type u) = Order.ConeEqualizer f.toConeHom g.toConeHom :=
  rfl

/-- The canonical equalizer inclusion morphism in `MeasurableCone Ctx`. -/
def coneEqualizerInclMeasurableHom {C D : MeasurableCone Ctx} (f g : MeasurableConeHom C D) :
    MeasurableConeHom (coneEqualizerMeasurableCone f g) C where
  toConeHom := Order.ConeEqualizer.incl
  map_measurablePath' X γ hγ := by
    rw [isMeasurablePath_iff] at hγ ⊢
    refine ⟨?_, fun Y m hm ↦ hγ.2 Y (coneEqualizerTest f g m) ⟨m, hm, rfl⟩⟩
    rcases Order.isConeBounded_iff.mp hγ.1 with ⟨c, hc⟩
    refine Order.isConeBounded_iff.mpr ⟨c, ?_⟩
    rintro _ ⟨r, rfl⟩
    let y : Order.ConeEqualizer f.toConeHom g.toConeHom := γ r
    change coneNorm y.val ≤ c
    rw [← Order.ConeEqualizer.coneNorm_eq]
    exact hc (γ r) ⟨r, rfl⟩

/-- Evaluating `coneEqualizerInclMeasurableHom` extracts `.val`. -/
theorem coneEqualizerInclMeasurableHom_apply {C D : MeasurableCone Ctx}
    (f g : MeasurableConeHom C D) (x : coneEqualizerMeasurableCone f g) :
    coneEqualizerInclMeasurableHom f g x = x.val := by
  rfl

/-- The universal lift into `coneEqualizerMeasurableCone f g`. -/
def coneEqualizerLiftMeasurableHom {H C D : MeasurableCone Ctx} {f g : MeasurableConeHom C D}
    (h : MeasurableConeHom H C) (hh : f.comp h = g.comp h) :
    MeasurableConeHom H (coneEqualizerMeasurableCone f g) where
  toConeHom := Order.ConeEqualizer.lift h.toConeHom (congrArg MeasurableConeHom.toConeHom hh)
  map_measurablePath' X γ hγ := by
    rw [isMeasurablePath_iff]
    refine ⟨?_, fun Y p hp ↦ ?_⟩
    · rcases Order.isConeBounded_iff.mp hγ.isConeBounded with ⟨c, hc⟩
      exact Order.isConeBounded_iff.mpr ⟨c, by
        rintro _ ⟨r, rfl⟩; exact (h.coneNorm_le (γ r)).trans (hc (γ r) ⟨r, rfl⟩)⟩
    · rcases hp with ⟨m, hm, rfl⟩
      exact (h.map_isMeasurablePath hγ).measurable_pair hm

/-- Evaluating `coneEqualizerLiftMeasurableHom` yields `h z` as the underlying element. -/
theorem coneEqualizerLiftMeasurableHom_apply {H C D : MeasurableCone Ctx}
    {f g : MeasurableConeHom C D} (h : MeasurableConeHom H C) (hh : f.comp h = g.comp h) (z : H) :
    (coneEqualizerLiftMeasurableHom h hh z).val = h z := by
  rfl

/-- Equalizers exist in `MeasurableCone Ctx`. -/
instance instHasEqualizersMeasurableCone :
    HasEqualizers (MeasurableCone Ctx) :=
  @hasEqualizers_of_hasLimit_parallelPair (MeasurableCone Ctx) _ fun {C _} f g ↦
    HasLimit.mk
      ⟨Fork.ofι (P := coneEqualizerMeasurableCone f g) (coneEqualizerInclMeasurableHom f g)
        (MeasurableConeHom.ext fun x ↦ x.eq'),
      Fork.IsLimit.mk _
        (fun s ↦ coneEqualizerLiftMeasurableHom s.ι s.condition)
        (fun _ ↦ MeasurableConeHom.ext fun _ ↦ rfl)
        (fun s _ hm ↦ MeasurableConeHom.ext fun x ↦ Order.ConeEqualizer.ext
          (DFunLike.congr_fun (F := MeasurableConeHom s.pt C) hm x))⟩

/-- `MeasurableCone Ctx` has all small limits (completeness). -/
noncomputable instance instHasLimitsMeasurableCone :
    HasLimitsOfSize.{u, u} (MeasurableCone Ctx) :=
  has_limits_of_hasEqualizers_and_products

/-- The equalizer of two parallel morphisms of integrable cones is integrable. -/
theorem isIntegrableCone_coneEqualizer {C D : IntegrableCone Ctx} (f g : IntegrableConeHom C D) :
    IsIntegrableCone
      (coneEqualizerMeasurableCone f.toMeasurableConeHom g.toMeasurableConeHom) := by
  rw [isIntegrableCone_iff]
  intro X β μ _
  let inclM := coneEqualizerInclMeasurableHom f.toMeasurableConeHom g.toMeasurableConeHom
  let βC : MeasurablePath C.toMeasurableCone X := inclM.mapPath β
  let xC : C := C.coneIntegral βC μ
  have hpath_eq : f.toMeasurableConeHom.mapPath βC = g.toMeasurableConeHom.mapPath βC :=
    MeasurablePath.ext fun r ↦ (β r).eq'
  have hx_eq : f.toConeHom xC = g.toConeHom xC := by
    change f xC = g xC
    rw [f.map_coneIntegral βC μ, g.map_coneIntegral βC μ, hpath_eq]
  refine ⟨⟨xC, hx_eq⟩, hasConeIntegral_iff.mpr ?_⟩
  rintro p ⟨m, hm, rfl⟩
  exact C.test_coneIntegral βC μ hm

/-- The binary equalizer of two parallel morphisms `f g : IntegrableConeHom C D`. -/
@[expose]
def coneEqualizerIntegrableCone {C D : IntegrableCone Ctx} (f g : IntegrableConeHom C D) :
    IntegrableCone Ctx :=
  IntegrableCone.of (coneEqualizerMeasurableCone f.toMeasurableConeHom g.toMeasurableConeHom)
    (isIntegrableCone_coneEqualizer f g)

/-- The underlying carrier of `coneEqualizerIntegrableCone f g` is `Order.ConeEqualizer`. -/
@[simp]
theorem coneEqualizerIntegrableCone_carrier {C D : IntegrableCone Ctx}
    (f g : IntegrableConeHom C D) :
    (coneEqualizerIntegrableCone f g : Type u) = Order.ConeEqualizer f.toConeHom g.toConeHom :=
  rfl

/-- The underlying measurable cone of `coneEqualizerIntegrableCone f g`. -/
@[simp]
theorem coneEqualizerIntegrableCone_toMeasurableCone {C D : IntegrableCone Ctx}
    (f g : IntegrableConeHom C D) :
    (coneEqualizerIntegrableCone f g).toMeasurableCone =
      coneEqualizerMeasurableCone f.toMeasurableConeHom g.toMeasurableConeHom :=
  rfl

/-- Cone integration in `coneEqualizerIntegrableCone f g` agrees with integration in `C`. -/
theorem coneEqualizerIntegrableCone_coneIntegral_val {C D : IntegrableCone Ctx}
    (f g : IntegrableConeHom C D) {X : Ctx.Obj}
    (β : MeasurablePath (coneEqualizerIntegrableCone f g).toMeasurableCone X)
    (μ : Measure (Ctx.Carrier X)) [IsFiniteMeasure μ] :
    ((coneEqualizerIntegrableCone f g).coneIntegral β μ).val =
      C.coneIntegral
        ((coneEqualizerInclMeasurableHom f.toMeasurableConeHom g.toMeasurableConeHom).mapPath β)
        μ := by
  refine (C.coneIntegral_eq_of_hasConeIntegral ?_).symm
  rw [hasConeIntegral_iff]
  intro m hm
  exact (coneEqualizerIntegrableCone f g).test_coneIntegral β μ
    (m := coneEqualizerTest f.toMeasurableConeHom g.toMeasurableConeHom m) ⟨m, hm, rfl⟩

/-- The canonical equalizer inclusion morphism in `IntegrableCone Ctx`. -/
def coneEqualizerIncl {C D : IntegrableCone Ctx} (f g : IntegrableConeHom C D) :
    IntegrableConeHom (coneEqualizerIntegrableCone f g) C where
  toMeasurableConeHom := coneEqualizerInclMeasurableHom f.toMeasurableConeHom g.toMeasurableConeHom
  map_coneIntegral' _ β μ _ := coneEqualizerIntegrableCone_coneIntegral_val f g β μ

/-- Evaluating `coneEqualizerIncl` extracts `.val`. -/
theorem coneEqualizerIncl_apply {C D : IntegrableCone Ctx} (f g : IntegrableConeHom C D)
    (x : coneEqualizerIntegrableCone f g) : coneEqualizerIncl f g x = x.val := by
  rfl

/-- The canonical equalizer inclusion in `IntegrableCone Ctx` reflects the partial order. -/
theorem coneEqualizerIncl_reflects_le {C D : IntegrableCone Ctx} (f g : IntegrableConeHom C D)
    {x y : coneEqualizerIntegrableCone f g}
    (h : coneEqualizerIncl f g x ≤ coneEqualizerIncl f g y) : x ≤ y :=
  Order.ConeEqualizer.incl_reflects_le h

/-- Order comparison in `coneEqualizerIntegrableCone f g` is equivalent to comparison in `C`. -/
theorem coneEqualizerIncl_le_iff {C D : IntegrableCone Ctx} (f g : IntegrableConeHom C D)
    {x y : coneEqualizerIntegrableCone f g} :
    coneEqualizerIncl f g x ≤ coneEqualizerIncl f g y ↔ x ≤ y :=
  Order.ConeEqualizer.incl_le_iff

/-- The universal lift into `coneEqualizerIntegrableCone f g`. -/
def coneEqualizerLift {H C D : IntegrableCone Ctx} {f g : IntegrableConeHom C D}
    (h : IntegrableConeHom H C) (hh : f.comp h = g.comp h) :
    IntegrableConeHom H (coneEqualizerIntegrableCone f g) where
  toMeasurableConeHom :=
    coneEqualizerLiftMeasurableHom h.toMeasurableConeHom
      (congrArg IntegrableConeHom.toMeasurableConeHom hh)
  map_coneIntegral' _ β μ _ := by
    refine Order.ConeEqualizer.ext ?_
    change h (H.coneIntegral β μ) = ((coneEqualizerIntegrableCone f g).coneIntegral _ μ).val
    rw [coneEqualizerIntegrableCone_coneIntegral_val, h.map_coneIntegral β μ]
    congr 1

/-- Evaluating `coneEqualizerLift` yields `h z` as the underlying element. -/
theorem coneEqualizerLift_apply {H C D : IntegrableCone Ctx} {f g : IntegrableConeHom C D}
    (h : IntegrableConeHom H C) (hh : f.comp h = g.comp h) (z : H) :
    (coneEqualizerLift h hh z).val = h z := by
  rfl

/-- Equalizers exist in `IntegrableCone Ctx`. -/
instance instHasEqualizersIntegrableCone :
    HasEqualizers (IntegrableCone Ctx) :=
  @hasEqualizers_of_hasLimit_parallelPair (IntegrableCone Ctx) _ fun {C _} f g ↦
    HasLimit.mk
      ⟨Fork.ofι (P := coneEqualizerIntegrableCone f g) (coneEqualizerIncl f g)
        (IntegrableConeHom.ext fun x ↦ x.eq'),
      Fork.IsLimit.mk _
        (fun s ↦ coneEqualizerLift s.ι s.condition)
        (fun _ ↦ IntegrableConeHom.ext fun _ ↦ rfl)
        (fun s _ hm ↦ IntegrableConeHom.ext fun x ↦ Order.ConeEqualizer.ext
          (DFunLike.congr_fun (F := IntegrableConeHom s.pt C) hm x))⟩

/-- `IntegrableCone Ctx` has all small limits (completeness). -/
noncomputable instance instHasLimitsIntegrableCone :
    HasLimitsOfSize.{u, u} (IntegrableCone Ctx) :=
  has_limits_of_hasEqualizers_and_products

end ConeEqualizer

/-! ### 3. Transport of Integrable Cone Structure along Bijections -/

section Transport

private def equivSymmConeHom {P : Type u} [Order.PositiveCone P] {S : Type u} (e : P ≃ S) :
    @Order.ConeHom S P (Order.PositiveCone.ofEquiv e) _ :=
  let _ : Order.PositiveCone S := Order.PositiveCone.ofEquiv e
  { toFun := e.symm
    map_add' := fun s₁ s₂ ↦ by
      change e.symm (e (e.symm s₁ + e.symm s₂)) = e.symm s₁ + e.symm s₂
      exact e.symm_apply_apply _
    map_smul' := fun a s ↦ by
      change e.symm (e (a • e.symm s)) = a • e.symm s
      exact e.symm_apply_apply _
    omegaContinuous' := fun u x hu ↦ by
      rw [Order.monotoneTendsto_iff] at hu ⊢
      refine ⟨fun m n hmn ↦ hu.1 hmn, fun _ ⟨n, hn⟩ ↦ hn ▸ hu.2.1 ⟨n, rfl⟩, fun y hy ↦ ?_⟩
      have hy' : x ≤ e y := hu.2.2 fun _ ⟨n, hn⟩ ↦ by
        rw [← hn]
        change e.symm (u n) ≤ e.symm (e y)
        rw [e.symm_apply_apply]
        exact hy ⟨n, rfl⟩
      simpa [e.symm_apply_apply] using (show e.symm x ≤ e.symm (e y) from hy')
    coneNorm_le' := fun _ ↦ le_rfl }

private def equivFwdConeHom {P : Type u} [Order.PositiveCone P] {S : Type u} (e : P ≃ S) :
    @Order.ConeHom P S _ (Order.PositiveCone.ofEquiv e) :=
  let _ : Order.PositiveCone S := Order.PositiveCone.ofEquiv e
  { toFun := e
    map_add' := fun x y ↦ by change e (x + y) = e (e.symm (e x) + e.symm (e y)); simp
    map_smul' := fun a x ↦ by change e (a • x) = e (a • e.symm (e x)); simp
    omegaContinuous' := fun u x hu ↦ by
      rw [Order.monotoneTendsto_iff] at hu ⊢
      refine ⟨fun m n hmn ↦ ?_, fun _ ⟨n, hn⟩ ↦ ?_, fun y hy ↦ ?_⟩
      · change e.symm (e (u m)) ≤ e.symm (e (u n))
        simpa [e.symm_apply_apply] using hu.1 hmn
      · rw [← hn]
        change e.symm (e (u n)) ≤ e.symm (e x)
        simpa [e.symm_apply_apply] using hu.2.1 ⟨n, rfl⟩
      · change e.symm (e x) ≤ e.symm y
        rw [e.symm_apply_apply]
        refine hu.2.2 fun _ ⟨n, hn⟩ ↦ ?_
        rw [← hn]
        have hny : e (u n) ≤ y := hy ⟨n, rfl⟩
        simpa [e.symm_apply_apply] using (show e.symm (e (u n)) ≤ e.symm y from hny)
    coneNorm_le' := fun x ↦ by
      change coneNorm (e.symm (e x)) ≤ coneNorm x
      rw [e.symm_apply_apply] }

private def equivTest {B : MeasurableCone Ctx} {S : Type u} (e : B ≃ S) {X : Ctx.Obj}
    (m : Ctx.Carrier X → Order.ConeDual B) :
    Ctx.Carrier X → @Order.ConeDual S (Order.PositiveCone.ofEquiv e) :=
  let _ : Order.PositiveCone S := Order.PositiveCone.ofEquiv e
  fun r ↦ (m r).comp (equivSymmConeHom e).toConeLinearMap

private theorem coneDualNorm_equivTest {B : MeasurableCone Ctx} {S : Type u} (e : B ≃ S)
    {X : Ctx.Obj} (m : Ctx.Carrier X → Order.ConeDual B) (r : Ctx.Carrier X) :
    @Order.coneDualNorm S (Order.PositiveCone.ofEquiv e) (equivTest e m r) =
      Order.coneDualNorm (m r) := by
  let _ : Order.PositiveCone S := Order.PositiveCone.ofEquiv e
  rw [Order.coneDualNorm_def, Order.coneDualNorm_def]
  congr 1
  ext t
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨e.symm s, Order.mem_unitBall_iff.mpr <|
      (@Order.mem_unitBall_iff S (Order.PositiveCone.ofEquiv e) s).mp hs, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨e x, (@Order.mem_unitBall_iff S (Order.PositiveCone.ofEquiv e) (e x)).mpr ?_, ?_⟩
    · change coneNorm (e.symm (e x)) ≤ 1
      rw [e.symm_apply_apply]
      exact Order.mem_unitBall_iff.mp hx
    · change m r (e.symm (e x)) = m r x
      rw [e.symm_apply_apply]

/-- Transport a measurability structure from `B` to `S` along a bijection `e : B ≃ S`. -/
def measurabilityStructureOfEquiv (B : MeasurableCone Ctx) {S : Type u} (e : B ≃ S) :
    @MeasurabilityStructure Ctx S (Order.PositiveCone.ofEquiv e) :=
  let _ : Order.PositiveCone S := Order.PositiveCone.ofEquiv e
  { tests := fun X ↦ { p | ∃ m ∈ B.ms.tests X, p = equivTest e m }
    le_one_of_mem_unitBall := by
      rintro X p ⟨m, hm, rfl⟩ r s hs
      exact B.ms.le_one_of_mem_unitBall hm r (e.symm s) <|
        Order.mem_unitBall_iff.mpr <|
          (@Order.mem_unitBall_iff S (Order.PositiveCone.ofEquiv e) s).mp hs
    measurable_eval_of_mem_unitBall := by
      rintro X p ⟨m, hm, rfl⟩ s hs
      exact B.ms.measurable_eval_of_mem_unitBall hm (e.symm s) <|
        Order.mem_unitBall_iff.mpr <|
          (@Order.mem_unitBall_iff S (Order.PositiveCone.ofEquiv e) s).mp hs
    comp_mem := by
      rintro X Y p ⟨m, hm, rfl⟩ φ hφ
      exact ⟨fun t ↦ m (φ t), B.ms.comp_mem hm hφ, rfl⟩
    sep := fun s₁ s₂ h ↦ e.symm.injective <|
      B.ms.sep (e.symm s₁) (e.symm s₂) fun m hm ↦ h (equivTest e m) ⟨m, hm, rfl⟩
    norm_eq_sSup := fun s ↦ by
      change coneNorm (e.symm s) = _
      rw [B.ms.norm_eq_sSup (e.symm s)]
      congr 1
      ext t
      constructor
      · rintro ⟨m, hm, hm0, rfl⟩
        refine ⟨equivTest e m, ⟨m, hm, rfl⟩, ?_, ?_⟩
        · intro hp0
          apply hm0
          refine Order.ConeLinearMap.ext fun x ↦ ?_
          have hpx : equivTest e m default (e x) = 0 := by rw [hp0]; rfl
          change m default (e.symm (e x)) = 0 at hpx
          simpa [e.symm_apply_apply] using hpx
        · rw [coneDualNorm_equivTest]; rfl
      · rintro ⟨_, ⟨m, hm, rfl⟩, hp0, rfl⟩
        refine ⟨m, hm, ?_, ?_⟩
        · intro hm0
          apply hp0
          refine Order.ConeLinearMap.ext fun y ↦ ?_
          change m default (e.symm y) = 0
          rw [hm0]; rfl
        · rw [coneDualNorm_equivTest]; rfl }

/-- Transport a measurable cone structure along a bijection `e : B ≃ S`. -/
@[expose]
def measurableConeOfEquiv (B : MeasurableCone Ctx) {S : Type u} (e : B ≃ S) :
    MeasurableCone Ctx :=
  @MeasurableCone.of Ctx S (Order.PositiveCone.ofEquiv e) (measurabilityStructureOfEquiv B e)

/-- The underlying carrier of `measurableConeOfEquiv B e` is `S`. -/
@[simp]
theorem measurableConeOfEquiv_carrier (B : MeasurableCone Ctx) {S : Type u} (e : B ≃ S) :
    (measurableConeOfEquiv B e : Type u) = S :=
  rfl

private def measurableConeOfEquivFwd (B : MeasurableCone Ctx) {S : Type u} (e : B ≃ S) :
    MeasurableConeHom B (measurableConeOfEquiv B e) where
  toConeHom := equivFwdConeHom e
  map_measurablePath' X γ hγ := by
    let _ : Order.PositiveCone S := Order.PositiveCone.ofEquiv e
    rw [isMeasurablePath_iff]
    refine ⟨?_, fun Y p hp ↦ ?_⟩
    · rcases Order.isConeBounded_iff.mp hγ.isConeBounded with ⟨c, hc⟩
      exact Order.isConeBounded_iff.mpr ⟨c, by
        rintro _ ⟨r, rfl⟩
        exact ((equivFwdConeHom e).coneNorm_le (γ r)).trans (hc (γ r) ⟨r, rfl⟩)⟩
    · rcases hp with ⟨m, hm, rfl⟩
      change Measurable fun q : Ctx.Carrier Y × Ctx.Carrier X ↦ m q.1 (e.symm (e (γ q.2)))
      simp only [e.symm_apply_apply]
      exact hγ.measurable_pair hm

private def measurableConeOfEquivSymm (B : MeasurableCone Ctx) {S : Type u} (e : B ≃ S) :
    MeasurableConeHom (measurableConeOfEquiv B e) B where
  toConeHom := equivSymmConeHom e
  map_measurablePath' X γ hγ := by
    rw [isMeasurablePath_iff] at hγ ⊢
    refine ⟨?_, fun Y m hm ↦ hγ.2 Y (equivTest e m) ⟨m, hm, rfl⟩⟩
    rcases Order.isConeBounded_iff.mp hγ.1 with ⟨c, hc⟩
    exact Order.isConeBounded_iff.mpr ⟨c, by rintro _ ⟨r, rfl⟩; exact hc (γ r) ⟨r, rfl⟩⟩

/-- Transporting an integrable cone along a bijection preserves integrability. -/
theorem isIntegrableCone_ofEquiv (C : IntegrableCone Ctx) {S : Type u} (e : C ≃ S) :
    IsIntegrableCone (measurableConeOfEquiv C.toMeasurableCone e) := by
  rw [isIntegrableCone_iff]
  intro X β μ _
  let βC : MeasurablePath C.toMeasurableCone X :=
    (measurableConeOfEquivSymm C.toMeasurableCone e).mapPath β
  refine ⟨e (C.coneIntegral βC μ), hasConeIntegral_iff.mpr ?_⟩
  rintro p ⟨m, hm, rfl⟩
  change (m default (e.symm (e (C.coneIntegral βC μ))) : ℝ≥0∞) =
    ∫⁻ r, (m default (e.symm (β r)) : ℝ≥0∞) ∂μ
  rw [e.symm_apply_apply]
  exact C.test_coneIntegral βC μ hm

/-- Transport an integrable cone structure from `C` to `S` along a bijection `e : C ≃ S`. -/
@[expose]
def integrableConeOfEquiv (C : IntegrableCone Ctx) {S : Type u} (e : C ≃ S) :
    IntegrableCone Ctx :=
  IntegrableCone.of (measurableConeOfEquiv C.toMeasurableCone e) (isIntegrableCone_ofEquiv C e)

/-- The underlying carrier of `integrableConeOfEquiv C e` is `S`. -/
@[simp]
theorem integrableConeOfEquiv_carrier (C : IntegrableCone Ctx) {S : Type u} (e : C ≃ S) :
    (integrableConeOfEquiv C e : Type u) = S :=
  rfl

/-- The bijection `e : C ≃ S` promotes to an isomorphism `C ≅ integrableConeOfEquiv C e`. -/
def integrableConeOfEquivIso (C : IntegrableCone Ctx) {S : Type u} (e : C ≃ S) :
    C ≅ integrableConeOfEquiv C e where
  hom :=
    { toMeasurableConeHom := measurableConeOfEquivFwd C.toMeasurableCone e
      map_coneIntegral' := fun _ β μ _ ↦ by
        refine ((integrableConeOfEquiv C e).coneIntegral_eq_of_hasConeIntegral ?_).symm
        rw [hasConeIntegral_iff]
        rintro p ⟨m, hm, rfl⟩
        change (m default (e.symm (e (C.coneIntegral β μ))) : ℝ≥0∞) =
          ∫⁻ r, (m default (e.symm (e (β r))) : ℝ≥0∞) ∂μ
        simp only [e.symm_apply_apply]
        exact C.test_coneIntegral β μ hm }
  inv :=
    { toMeasurableConeHom := measurableConeOfEquivSymm C.toMeasurableCone e
      map_coneIntegral' := fun _ β μ _ ↦ by
        refine (C.coneIntegral_eq_of_hasConeIntegral ?_).symm
        rw [hasConeIntegral_iff]
        intro m hm
        exact (integrableConeOfEquiv C e).test_coneIntegral β μ
          (m := equivTest e m) ⟨m, hm, rfl⟩ }
  hom_inv_id := IntegrableConeHom.ext fun x ↦ e.symm_apply_apply x
  inv_hom_id := IntegrableConeHom.ext fun s ↦ e.apply_symm_apply s

/-- The forward morphism of `integrableConeOfEquivIso C e` is `e`. -/
theorem integrableConeOfEquivIso_hom_apply (C : IntegrableCone Ctx) {S : Type u} (e : C ≃ S)
    (x : C) :
    DFunLike.coe (F := IntegrableConeHom C (integrableConeOfEquiv C e))
      (integrableConeOfEquivIso C e).hom x = e x := by
  rfl

/-- The inverse morphism of `integrableConeOfEquivIso C e` is `e.symm`. -/
theorem integrableConeOfEquivIso_inv_apply (C : IntegrableCone Ctx) {S : Type u} (e : C ≃ S)
    (s : S) :
    DFunLike.coe (F := IntegrableConeHom (integrableConeOfEquiv C e) C)
      (integrableConeOfEquivIso C e).inv s = e.symm s := by
  rfl

end Transport

/-! ### 4. Separator, Coseparator, Well-Poweredness, SAFT, and Small Colimits -/

section SAFT

/-- An arity-zero measurability test `m ∈ C.ms.tests Ctx.zero` induces a morphism
`C ⟶ unitIntegrableCone Ctx`. -/
def coneUnitTestHom {C : IntegrableCone Ctx}
    (m : Ctx.Carrier Ctx.zero → Order.ConeDual C.toMeasurableCone) (hm : m ∈ C.ms.tests Ctx.zero) :
    IntegrableConeHom C (unitIntegrableCone Ctx) where
  toFun x := (Order.ULiftCone.up.{u} (m default x) : unitIntegrableCone Ctx)
  map_add' x y := Order.ULiftCone.ext ((m default).map_add x y)
  map_smul' a x := Order.ULiftCone.ext ((m default).map_smul a x)
  omegaContinuous' := fun u x hu ↦ by
    have hlub := (m default).omegaContinuous hu
    rw [Order.monotoneTendsto_iff] at hlub
    change Order.MonotoneTendsto (fun n ↦ Order.ULiftCone.up.{u} (m default (u n)))
      (Order.ULiftCone.up.{u} (m default x))
    rw [Order.monotoneTendsto_iff]
    refine ⟨fun a b hab ↦ (Order.ULiftCone.le_iff _ _).mpr (hlub.1 hab),
      fun _ ⟨n, hn⟩ ↦ hn ▸ (Order.ULiftCone.le_iff _ _).mpr (hlub.2.1 ⟨n, rfl⟩),
      fun y hy ↦ (Order.ULiftCone.le_iff _ _).mpr (hlub.2.2 fun _ ⟨n, hn⟩ ↦
        hn ▸ (Order.ULiftCone.le_iff _ _).mp (hy ⟨n, rfl⟩))⟩
  coneNorm_le' x := by
    change coneNorm (Order.ULiftCone.up.{u} (m default x)) ≤ coneNorm x
    rw [Order.ULiftCone.coneNorm_eq, Order.coneNorm_nnreal]
    exact C.ms.apply_le_coneNorm hm default x
  map_measurablePath' X γ hγ := by
    rw [isMeasurablePath_iff]
    refine ⟨?_, fun Y p hp ↦ ?_⟩
    · rcases Order.isConeBounded_iff.mp hγ.isConeBounded with ⟨c, hc⟩
      refine Order.isConeBounded_iff.mpr ⟨c, ?_⟩
      rintro _ ⟨r, rfl⟩
      change coneNorm (Order.ULiftCone.up.{u} (m default (γ r))) ≤ c
      rw [Order.ULiftCone.coneNorm_eq, Order.coneNorm_nnreal]
      exact (C.ms.apply_le_coneNorm hm default (γ r)).trans (hc (γ r) ⟨r, rfl⟩)
    · have hp' : p ∈ (unitMeasurabilityStructure Ctx).tests Y := hp
      rw [unitMeasurabilityStructure_tests] at hp'
      rcases hp' with rfl
      change Measurable fun q : Ctx.Carrier Y × Ctx.Carrier X ↦
        uliftNNRealEval.{u} (Order.ULiftCone.up.{u} (m default (γ q.2)))
      simp only [uliftNNRealEval_apply]
      exact (hγ.measurable_test_comp hm).comp measurable_snd
  map_coneIntegral' _ β μ _ := by
    refine ((unitIntegrableCone Ctx).coneIntegral_eq_of_hasConeIntegral ?_).symm
    refine hasConeIntegral_iff.mpr fun p hp ↦ ?_
    have hp' : p ∈ (unitMeasurabilityStructure Ctx).tests Ctx.zero := hp
    rw [unitMeasurabilityStructure_tests] at hp'
    rcases hp' with rfl
    change (uliftNNRealEval.{u} (Order.ULiftCone.up.{u} (m default (C.coneIntegral β μ))) : ℝ≥0∞) =
      ∫⁻ r, (uliftNNRealEval.{u} (Order.ULiftCone.up.{u} (m default (β r))) : ℝ≥0∞) ∂μ
    simp only [uliftNNRealEval_apply]
    exact C.test_coneIntegral β μ hm

/-- Evaluating `coneUnitTestHom m hm` at `x` returns `Order.ULiftCone.up (m default x)`. -/
theorem coneUnitTestHom_apply {C : IntegrableCone Ctx}
    (m : Ctx.Carrier Ctx.zero → Order.ConeDual C.toMeasurableCone) (hm : m ∈ C.ms.tests Ctx.zero)
    (x : C) : coneUnitTestHom m hm x = Order.ULiftCone.up.{u} (m default x) := by
  rfl

/-- An element `x : C` in the closed unit ball induces a point morphism
`unitIntegrableCone Ctx ⟶ C` sending `u ↦ u.down • x`. -/
def coneUnitPtHom {C : IntegrableCone Ctx} (x : C) (hx : coneNorm x ≤ 1) :
    IntegrableConeHom (unitIntegrableCone Ctx) C where
  toFun u := (u : Order.ULiftCone.{u} ℝ≥0).down • x
  map_add' u v := add_smul u.down v.down x
  map_smul' a u := mul_smul a u.down x
  omegaContinuous' := by
    have hdown : Order.IsOmegaContinuous
        (fun u : Order.ULiftCone.{u} ℝ≥0 ↦ u.down) := fun u s hs ↦ by
      rw [Order.monotoneTendsto_iff] at hs ⊢
      refine ⟨fun a b hab ↦ (Order.ULiftCone.le_iff _ _).mp (hs.1 hab),
        fun _ ⟨n, hn⟩ ↦ hn ▸ (Order.ULiftCone.le_iff _ _).mp (hs.2.1 ⟨n, rfl⟩),
        fun y hy ↦ (Order.ULiftCone.le_iff _ _).mp (hs.2.2 fun _ ⟨n, hn⟩ ↦
          hn ▸ (Order.ULiftCone.le_iff _ _).mpr (hy ⟨n, rfl⟩))⟩
    exact hdown.smul_of_isOmegaContinuous (Order.isOmegaContinuous_const x)
  coneNorm_le' u := by
    let u' : Order.ULiftCone.{u} ℝ≥0 := u
    change coneNorm (u'.down • x) ≤ coneNorm u'
    rw [coneNorm_smul, Order.ULiftCone.coneNorm_eq, Order.coneNorm_nnreal]
    simpa only [mul_one] using mul_le_mul_right hx u'.down
  map_measurablePath' X β hβ := by
    let β' : Ctx.Carrier X → Order.ULiftCone.{u} ℝ≥0 := β
    rw [isMeasurablePath_iff]
    refine ⟨?_, fun Y m hm ↦ ?_⟩
    · rcases Order.isConeBounded_iff.mp hβ.isConeBounded with ⟨c, hc⟩
      refine Order.isConeBounded_iff.mpr ⟨c, ?_⟩
      rintro _ ⟨r, rfl⟩
      have hbr : coneNorm (β' r) ≤ c := hc (β r) ⟨r, rfl⟩
      rw [Order.ULiftCone.coneNorm_eq, Order.coneNorm_nnreal] at hbr
      change coneNorm ((β' r).down • x) ≤ c
      rw [coneNorm_smul]
      have h1 : (β' r).down * coneNorm x ≤ (β' r).down := by
        simpa only [mul_one] using mul_le_mul_right hx (β' r).down
      exact h1.trans hbr
    · have hmem : (fun _ : Ctx.Carrier Ctx.zero ↦ uliftNNRealEval.{u}) ∈
          (unitIntegrableCone Ctx).ms.tests Ctx.zero := by
        change _ ∈ (unitMeasurabilityStructure Ctx).tests Ctx.zero
        rw [unitMeasurabilityStructure_tests]; rfl
      have hβ_meas : Measurable fun r : Ctx.Carrier X ↦ (β' r).down := by
        have h0 : Measurable fun r : Ctx.Carrier X ↦ uliftNNRealEval.{u} (β' r) :=
          hβ.measurable_test_comp hmem
        simpa only [uliftNNRealEval_apply] using h0
      change Measurable fun q : Ctx.Carrier Y × Ctx.Carrier X ↦ m q.1 ((β' q.2).down • x)
      have heq : (fun q : Ctx.Carrier Y × Ctx.Carrier X ↦ m q.1 ((β' q.2).down • x)) =
          fun q ↦ (β' q.2).down * m q.1 x := by
        funext q; exact (m q.1).map_smul _ x
      rw [heq]
      exact (hβ_meas.comp measurable_snd).mul ((C.ms.measurable_eval hm x).comp measurable_fst)
  map_coneIntegral' X β μ _ := by
    refine (C.coneIntegral_eq_of_hasConeIntegral ?_).symm
    rw [hasConeIntegral_iff]
    intro m hm
    have hmem : (fun _ : Ctx.Carrier Ctx.zero ↦ uliftNNRealEval.{u}) ∈
        (unitIntegrableCone Ctx).ms.tests Ctx.zero := by
      change _ ∈ (unitMeasurabilityStructure Ctx).tests Ctx.zero
      rw [unitMeasurabilityStructure_tests]; rfl
    let a : Order.ULiftCone.{u} ℝ≥0 := (unitIntegrableCone Ctx).coneIntegral β μ
    let β' : Ctx.Carrier X → Order.ULiftCone.{u} ℝ≥0 := β
    have hβ_int : (a.down : ℝ≥0∞) = ∫⁻ r, ((β' r).down : ℝ≥0∞) ∂μ := by
      have h0 : (uliftNNRealEval.{u} a : ℝ≥0∞) =
          ∫⁻ r, (uliftNNRealEval.{u} (β' r) : ℝ≥0∞) ∂μ :=
        (unitIntegrableCone Ctx).test_coneIntegral β μ hmem
      simpa only [uliftNNRealEval_apply] using h0
    have hβ_meas : Measurable fun r : Ctx.Carrier X ↦ ((β' r).down : ℝ≥0∞) := by
      have h0 : Measurable fun r : Ctx.Carrier X ↦ (uliftNNRealEval.{u} (β' r) : ℝ≥0∞) :=
        (β.measurable_test_comp hmem).coe_nnreal_ennreal
      simpa only [uliftNNRealEval_apply] using h0
    calc
      (m default (a.down • x) : ℝ≥0∞)
          = (a.down : ℝ≥0∞) * (m default x : ℝ≥0∞) := by
            rw [(m default).map_smul, smul_eq_mul, ENNReal.coe_mul]
      _ = (∫⁻ r, ((β' r).down : ℝ≥0∞) ∂μ) * (m default x : ℝ≥0∞) := by rw [hβ_int]
      _ = ∫⁻ r, ((β' r).down : ℝ≥0∞) * (m default x : ℝ≥0∞) ∂μ :=
            (lintegral_mul_const (m default x : ℝ≥0∞) hβ_meas).symm
      _ = ∫⁻ r, (m default ((β' r).down • x) : ℝ≥0∞) ∂μ := by
            congr 1; funext r; rw [(m default).map_smul, smul_eq_mul, ENNReal.coe_mul]

/-- Evaluating `coneUnitPtHom x hx` at `u` yields `u.down • x`. -/
theorem coneUnitPtHom_apply {C : IntegrableCone Ctx} (x : C) (hx : coneNorm x ≤ 1)
    (u : unitIntegrableCone Ctx) :
    coneUnitPtHom x hx u = (u : Order.ULiftCone.{u} ℝ≥0).down • x := by
  rfl

/-- The unit integrable cone `unitIntegrableCone Ctx` is a coseparator in `IntegrableCone Ctx`. -/
theorem isCoseparator_unitIntegrableCone (Ctx : MeasurabilityBase.{u}) :
    IsCoseparator (unitIntegrableCone Ctx) := by
  rw [isCoseparator_def]
  intro B C f g hfg
  let f' : IntegrableConeHom B C := f
  let g' : IntegrableConeHom B C := g
  refine IntegrableCone.hom_ext fun x ↦ C.ms.sep (f' x) (g' x) fun m hm ↦ ?_
  have h := DFunLike.congr_fun (F := IntegrableConeHom B (unitIntegrableCone Ctx))
    (hfg (coneUnitTestHom m hm)) x
  exact congrArg Order.ULiftCone.down h

/-- `IntegrableCone Ctx` has a coseparator, witnessed by `unitIntegrableCone Ctx`. -/
instance instHasCoseparatorIntegrableCone :
    HasCoseparator (IntegrableCone Ctx) :=
  ⟨unitIntegrableCone Ctx, isCoseparator_unitIntegrableCone Ctx⟩

/-- The unit integrable cone `unitIntegrableCone Ctx` is a separator in `IntegrableCone Ctx`. -/
theorem isSeparator_unitIntegrableCone (Ctx : MeasurabilityBase.{u}) :
    IsSeparator (unitIntegrableCone Ctx) := by
  rw [isSeparator_def]
  intro C D f g hfg
  let f' : IntegrableConeHom C D := f
  let g' : IntegrableConeHom C D := g
  refine IntegrableCone.hom_ext fun x ↦ ?_
  by_cases hx : x = 0
  · subst hx; rw [f'.map_zero, g'.map_zero]
  · let c : ℝ≥0 := coneNorm x
    have hc : c ≠ 0 := mt Order.coneNorm_eq_zero_iff.mp hx
    let y : C := c⁻¹ • x
    have hy : coneNorm y ≤ 1 := by simp [y, c, inv_mul_cancel₀ hc]
    have hxy : c • y = x := by simp [y, c, smul_smul, mul_inv_cancel₀ hc]
    have hfy : f' y = g' y := by
      let u1 : unitIntegrableCone Ctx := Order.ULiftCone.up.{u} (1 : ℝ≥0)
      have h := DFunLike.congr_fun (F := IntegrableConeHom (unitIntegrableCone Ctx) D)
        (hfg (coneUnitPtHom y hy)) u1
      change f' ((1 : ℝ≥0) • y) = g' ((1 : ℝ≥0) • y) at h
      simpa only [one_smul] using h
    calc
      f' x = f' (c • y) := by rw [hxy]
      _ = c • f' y := f'.map_smul c y
      _ = c • g' y := by rw [hfy]
      _ = g' (c • y) := (g'.map_smul c y).symm
      _ = g' x := by rw [hxy]

/-- `IntegrableCone Ctx` has a separator, witnessed by `unitIntegrableCone Ctx`. -/
instance instHasSeparatorIntegrableCone :
    HasSeparator (IntegrableCone Ctx) :=
  ⟨unitIntegrableCone Ctx, isSeparator_unitIntegrableCone Ctx⟩

/-- Every monomorphism in `IntegrableCone Ctx` is injective on underlying carriers. -/
theorem IntegrableCone.injective_of_mono {D C : IntegrableCone Ctx} (h : D ⟶ C) [Mono h] :
    Function.Injective (DFunLike.coe (F := IntegrableConeHom D C) h) := by
  let h' : IntegrableConeHom D C := h
  intro x y hxy
  let c : ℝ≥0 := coneNorm x + coneNorm y + 1
  have hc_pos : 0 < c := by positivity
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hx_le : coneNorm (c⁻¹ • x) ≤ 1 := by
    rw [coneNorm_smul, inv_mul_le_iff₀ hc_pos, mul_one]; exact le_add_right le_self_add
  have hy_le : coneNorm (c⁻¹ • y) ≤ 1 := by
    rw [coneNorm_smul, inv_mul_le_iff₀ hc_pos, mul_one]; exact le_add_right le_add_self
  have hcomp : coneUnitPtHom (c⁻¹ • x) hx_le ≫ h = coneUnitPtHom (c⁻¹ • y) hy_le ≫ h :=
    IntegrableCone.hom_ext fun u ↦ by
      change h' ((u : Order.ULiftCone.{u} ℝ≥0).down • (c⁻¹ • x)) =
        h' ((u : Order.ULiftCone.{u} ℝ≥0).down • (c⁻¹ • y))
      rw [h'.map_smul, h'.map_smul, h'.map_smul, h'.map_smul, hxy]
  have hpt : coneUnitPtHom (c⁻¹ • x) hx_le = coneUnitPtHom (c⁻¹ • y) hy_le :=
    (cancel_mono h).mp hcomp
  have hscaled : c⁻¹ • x = c⁻¹ • y := by
    let u1 : unitIntegrableCone Ctx := Order.ULiftCone.up.{u} (1 : ℝ≥0)
    have h1 := DFunLike.congr_fun hpt u1
    change (1 : ℝ≥0) • (c⁻¹ • x) = (1 : ℝ≥0) • (c⁻¹ • y) at h1
    simpa only [one_smul] using h1
  calc
    x = c • (c⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hc_ne, one_smul]
    _ = c • (c⁻¹ • y) := by rw [hscaled]
    _ = y := by rw [smul_smul, mul_inv_cancel₀ hc_ne, one_smul]

private abbrev SubobjectCode (C : IntegrableCone Ctx) : Type u :=
  Σ S : Set C,
    S × (S → S → S) × (ℝ≥0 → S → S) × (S → S → Prop) × (S → ℝ≥0) ×
      (∀ X : Ctx.Obj, Set (Ctx.Carrier X → S → ℝ≥0))

private def testFunctionsOf {S : Type u} (inst : Order.PositiveCone S)
    (ms : @MeasurabilityStructure Ctx S inst) (X : Ctx.Obj) : Set (Ctx.Carrier X → S → ℝ≥0) :=
  let _ : Order.PositiveCone S := inst
  { f | ∃ m ∈ ms.tests X, f = fun r y ↦ m r y }

private def subobjectCodeOf {C : IntegrableCone Ctx} (S : Set C) (inst : Order.PositiveCone S)
    (ms : @MeasurabilityStructure Ctx S inst) : SubobjectCode C :=
  ⟨S,
    (@Zero.zero S inst.toZero,
     @HAdd.hAdd S S S (@instHAdd S inst.toAdd),
     @HSMul.hSMul ℝ≥0 S S (@instHSMul ℝ≥0 S inst.toSMul),
     @LE.le S inst.toLE,
     @Order.PositiveCone.coneNorm S inst,
     testFunctionsOf inst ms)⟩

private lemma hom_of_subobjectCode_eq {C : IntegrableCone Ctx} {S : Set C}
    (iA iB : Order.PositiveCone S)
    (mA : @MeasurabilityStructure Ctx S iA) (mB : @MeasurabilityStructure Ctx S iB)
    (hA : IsIntegrableCone (@MeasurableCone.of Ctx S iA mA))
    (hB : IsIntegrableCone (@MeasurableCone.of Ctx S iB mB))
    (jA : IntegrableConeHom (IntegrableCone.of (@MeasurableCone.of Ctx S iA mA) hA) C)
    (jB : IntegrableConeHom (IntegrableCone.of (@MeasurableCone.of Ctx S iB mB) hB) C)
    (hjA : ∀ y : S, jA y = y.val) (hjB : ∀ y : S, jB y = y.val)
    (hAdd : @HAdd.hAdd S S S (@instHAdd S iA.toAdd) = @HAdd.hAdd S S S (@instHAdd S iB.toAdd))
    (hSmul : @HSMul.hSMul ℝ≥0 S S (@instHSMul ℝ≥0 S iA.toSMul) =
      @HSMul.hSMul ℝ≥0 S S (@instHSMul ℝ≥0 S iB.toSMul))
    (hLe : @LE.le S iA.toLE = @LE.le S iB.toLE)
    (hNorm : @Order.PositiveCone.coneNorm S iA = @Order.PositiveCone.coneNorm S iB)
    (hTests : testFunctionsOf iA mA = testFunctionsOf iB mB) :
    ∃ k : IntegrableConeHom (IntegrableCone.of (@MeasurableCone.of Ctx S iA mA) hA)
            (IntegrableCone.of (@MeasurableCone.of Ctx S iB mB) hB),
      ∀ y : S, k y = y := by
  let DA := IntegrableCone.of (@MeasurableCone.of Ctx S iA mA) hA
  let DB := IntegrableCone.of (@MeasurableCone.of Ctx S iB mB) hB
  let kM : MeasurableConeHom DA.toMeasurableCone DB.toMeasurableCone :=
    { toFun := fun y : S ↦ (y : S)
      map_add' := fun x y ↦ congrFun (congrFun hAdd x) y
      map_smul' := fun a x ↦ congrFun (congrFun hSmul a) x
      omegaContinuous' := fun u x hu ↦ by
        let u' : ℕ → S := u
        let x' : S := x
        have hu' : @Order.MonotoneTendsto S iA.toPreorder u' x' := hu
        rw [@Order.monotoneTendsto_iff S iA.toPreorder] at hu'
        change @Order.MonotoneTendsto S iB.toPreorder u' x'
        rw [@Order.monotoneTendsto_iff S iB.toPreorder]
        refine ⟨fun a b hab ↦ (congrFun (congrFun hLe (u' a)) (u' b)).mp (hu'.1 hab),
          fun _ ⟨n, hn⟩ ↦ hn ▸ (congrFun (congrFun hLe (u' n)) x').mp (hu'.2.1 ⟨n, rfl⟩),
          fun y hy ↦ ?_⟩
        have h2 : @LE.le S iA.toLE x' y := hu'.2.2 fun _ ⟨n, hn⟩ ↦
          hn ▸ (congrFun (congrFun hLe (u' n)) y).mpr (hy ⟨n, rfl⟩)
        exact (congrFun (congrFun hLe x') y).mp h2
      coneNorm_le' := fun x ↦ le_of_eq (congrFun hNorm x).symm
      map_measurablePath' := fun X γ hγ ↦ by
        rw [isMeasurablePath_iff]
        refine ⟨?_, fun Y mB' hmB' ↦ ?_⟩
        · rcases Order.isConeBounded_iff.mp hγ.isConeBounded with ⟨c, hc⟩
          exact Order.isConeBounded_iff.mpr ⟨c, by
            rintro _ ⟨r, rfl⟩
            have hr : @Order.PositiveCone.coneNorm S iA (γ r) ≤ c := hc (γ r) ⟨r, rfl⟩
            exact (congrFun hNorm (γ r)).symm ▸ hr⟩
        · have hmemB : (fun r (y : S) ↦ mB' r y) ∈ testFunctionsOf iB mB Y := ⟨mB', hmB', rfl⟩
          rw [← congrFun hTests Y] at hmemB
          rcases hmemB with ⟨mA', hmA', hmEq⟩
          change Measurable fun q : Ctx.Carrier Y × Ctx.Carrier X ↦ mB' q.1 (γ q.2)
          have hfun : (fun q : Ctx.Carrier Y × Ctx.Carrier X ↦ mB' q.1 (γ q.2)) =
              fun q ↦ mA' q.1 (γ q.2) := by
            funext q; exact congrFun (congrFun hmEq q.1) (γ q.2)
          rw [hfun]
          exact hγ.measurable_pair hmA' }
  refine ⟨⟨kM, fun X β μ _ ↦ ?_⟩, fun _ ↦ rfl⟩
  apply Subtype.ext
  have h1 : (DA.coneIntegral β μ).val = C.coneIntegral (jA.toMeasurableConeHom.mapPath β) μ := by
    rw [← hjA (DA.coneIntegral β μ), jA.map_coneIntegral β μ]
  have h2 : (DB.coneIntegral (kM.mapPath β) μ).val =
      C.coneIntegral (jB.toMeasurableConeHom.mapPath (kM.mapPath β)) μ := by
    rw [← hjB (DB.coneIntegral (kM.mapPath β) μ), jB.map_coneIntegral (kM.mapPath β) μ]
  have hp : jA.toMeasurableConeHom.mapPath β =
      jB.toMeasurableConeHom.mapPath (kM.mapPath β) :=
    MeasurablePath.ext fun r ↦ (hjA (β r)).trans (hjB (β r)).symm
  exact h1.trans (by rw [hp, ← h2])

private lemma iso_of_subobjectCode_eq {C : IntegrableCone Ctx}
    {S₁ S₂ : Set C}
    (inst₁ : Order.PositiveCone S₁) (ms₁ : @MeasurabilityStructure Ctx S₁ inst₁)
    (hint₁ : IsIntegrableCone (@MeasurableCone.of Ctx S₁ inst₁ ms₁))
    (inst₂ : Order.PositiveCone S₂) (ms₂ : @MeasurabilityStructure Ctx S₂ inst₂)
    (hint₂ : IsIntegrableCone (@MeasurableCone.of Ctx S₂ inst₂ ms₂))
    (incl₁ : IntegrableConeHom (IntegrableCone.of (@MeasurableCone.of Ctx S₁ inst₁ ms₁) hint₁) C)
    (incl₂ : IntegrableConeHom (IntegrableCone.of (@MeasurableCone.of Ctx S₂ inst₂ ms₂) hint₂) C)
    (hincl₁ : ∀ y : S₁, incl₁ y = y.val) (hincl₂ : ∀ y : S₂, incl₂ y = y.val)
    (hcode : subobjectCodeOf S₁ inst₁ ms₁ = subobjectCodeOf S₂ inst₂ ms₂) :
    ∃ e : IntegrableCone.of (@MeasurableCone.of Ctx S₁ inst₁ ms₁) hint₁ ≅
          IntegrableCone.of (@MeasurableCone.of Ctx S₂ inst₂ ms₂) hint₂,
      e.hom ≫ incl₂ = incl₁ := by
  have hS : S₁ = S₂ := congrArg Sigma.fst hcode
  subst hS
  have htuple := eq_of_heq (Sigma.mk.inj hcode).2
  rcases Prod.mk.inj htuple with ⟨_, htuple⟩
  rcases Prod.mk.inj htuple with ⟨hadd, htuple⟩
  rcases Prod.mk.inj htuple with ⟨hsmul, htuple⟩
  rcases Prod.mk.inj htuple with ⟨hle, htuple⟩
  rcases Prod.mk.inj htuple with ⟨hnorm, htests⟩
  rcases hom_of_subobjectCode_eq inst₁ inst₂ ms₁ ms₂ hint₁ hint₂ incl₁ incl₂ hincl₁ hincl₂
      hadd hsmul hle hnorm htests with ⟨hom, hhom⟩
  rcases hom_of_subobjectCode_eq inst₂ inst₁ ms₂ ms₁ hint₂ hint₁ incl₂ incl₁ hincl₂ hincl₁
      hadd.symm hsmul.symm hle.symm hnorm.symm htests.symm with ⟨inv, hinv⟩
  refine ⟨⟨hom, inv,
    IntegrableConeHom.ext fun (y : S₁) ↦ by
      change inv (hom y) = y; rw [hhom y, hinv y],
    IntegrableConeHom.ext fun (y : S₁) ↦ by
      change hom (inv y) = y; rw [hinv y, hhom y]⟩,
    IntegrableConeHom.ext fun (y : S₁) ↦ by
      change incl₂ (hom y) = incl₁ y; rw [hhom y, hincl₂ y, hincl₁ y]⟩

private noncomputable def encodeSubobject (C : IntegrableCone Ctx) (s : Subobject C) :
    SubobjectCode C :=
  let arr : IntegrableConeHom (s : IntegrableCone Ctx) C := s.arrow
  let e : (s : IntegrableCone Ctx) ≃ Set.range arr :=
    Equiv.ofInjective arr (IntegrableCone.injective_of_mono s.arrow)
  subobjectCodeOf (Set.range arr) (Order.PositiveCone.ofEquiv e)
    (measurabilityStructureOfEquiv (s : IntegrableCone Ctx).toMeasurableCone e)

private theorem encodeSubobject_injective (C : IntegrableCone Ctx) :
    Function.Injective (encodeSubobject C) := by
  intro s₁ s₂ hcode
  let arr₁ : IntegrableConeHom (s₁ : IntegrableCone Ctx) C := s₁.arrow
  let arr₂ : IntegrableConeHom (s₂ : IntegrableCone Ctx) C := s₂.arrow
  let e₁ : (s₁ : IntegrableCone Ctx) ≃ Set.range arr₁ :=
    Equiv.ofInjective arr₁ (IntegrableCone.injective_of_mono s₁.arrow)
  let e₂ : (s₂ : IntegrableCone Ctx) ≃ Set.range arr₂ :=
    Equiv.ofInjective arr₂ (IntegrableCone.injective_of_mono s₂.arrow)
  let iso₁ := integrableConeOfEquivIso (s₁ : IntegrableCone Ctx) e₁
  let iso₂ := integrableConeOfEquivIso (s₂ : IntegrableCone Ctx) e₂
  let incl₁ : IntegrableConeHom (integrableConeOfEquiv (s₁ : IntegrableCone Ctx) e₁) C :=
    iso₁.inv ≫ s₁.arrow
  let incl₂ : IntegrableConeHom (integrableConeOfEquiv (s₂ : IntegrableCone Ctx) e₂) C :=
    iso₂.inv ≫ s₂.arrow
  have hincl₁ : ∀ y : Set.range arr₁, incl₁ y = y.val := fun y ↦ by
    change arr₁ (e₁.symm y) = y.val
    exact congrArg Subtype.val (e₁.apply_symm_apply y)
  have hincl₂ : ∀ y : Set.range arr₂, incl₂ y = y.val := fun y ↦ by
    change arr₂ (e₂.symm y) = y.val
    exact congrArg Subtype.val (e₂.apply_symm_apply y)
  rcases iso_of_subobjectCode_eq
      (Order.PositiveCone.ofEquiv e₁)
      (measurabilityStructureOfEquiv (s₁ : IntegrableCone Ctx).toMeasurableCone e₁)
      (isIntegrableCone_ofEquiv (s₁ : IntegrableCone Ctx) e₁)
      (Order.PositiveCone.ofEquiv e₂)
      (measurabilityStructureOfEquiv (s₂ : IntegrableCone Ctx).toMeasurableCone e₂)
      (isIntegrableCone_ofEquiv (s₂ : IntegrableCone Ctx) e₂)
      incl₁ incl₂ hincl₁ hincl₂ hcode with ⟨eD, heD⟩
  let eD' : integrableConeOfEquiv (s₁ : IntegrableCone Ctx) e₁ ≅
      integrableConeOfEquiv (s₂ : IntegrableCone Ctx) e₂ := eD
  have heD' : eD'.hom ≫ incl₂ = incl₁ := heD
  let e : (s₁ : IntegrableCone Ctx) ≅ (s₂ : IntegrableCone Ctx) := iso₁ ≪≫ eD' ≪≫ iso₂.symm
  have hcomm : e.hom ≫ s₂.arrow = s₁.arrow := by
    calc
      e.hom ≫ s₂.arrow = iso₁.hom ≫ (eD'.hom ≫ (iso₂.inv ≫ s₂.arrow)) := by
        simp [e, Category.assoc]
      _ = iso₁.hom ≫ (eD'.hom ≫ incl₂) := rfl
      _ = iso₁.hom ≫ incl₁ := by rw [heD']
      _ = (iso₁.hom ≫ iso₁.inv) ≫ s₁.arrow := by simp [incl₁]
      _ = s₁.arrow := by simp
  have hcomm_inv : e.inv ≫ s₁.arrow = s₂.arrow := by
    rw [← hcomm, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  exact le_antisymm (Subobject.le_of_comm e.hom hcomm) (Subobject.le_of_comm e.inv hcomm_inv)

/-- The category `IntegrableCone Ctx` is `u`-well-powered. -/
instance instWellPoweredIntegrableCone (Ctx : MeasurabilityBase.{u}) :
    WellPowered.{u} (IntegrableCone Ctx) where
  subobject_small C := small_of_injective (encodeSubobject_injective C)

/-- Special Adjoint Functor Theorem for `IntegrableCone Ctx`: every small-limit-preserving
functor from `IntegrableCone Ctx` into a `u`-locally small category admits a left adjoint. -/
theorem isRightAdjoint_of_preservesLimits_integrableCone
    {𝒞 : Type v} [Category.{w} 𝒞] [LocallySmall.{u} 𝒞]
    (R : IntegrableCone Ctx ⥤ 𝒞) [PreservesLimitsOfSize.{u, u} R] :
    R.IsRightAdjoint :=
  isRightAdjoint_of_preservesLimits_of_isCoseparating.{u}
    (isCoseparator_unitIntegrableCone Ctx) R

/-- The category `IntegrableCone Ctx` has all small colimits (cocompleteness). -/
noncomputable instance instHasColimitsIntegrableCone (Ctx : MeasurabilityBase.{u}) :
    HasColimitsOfSize.{u, u} (IntegrableCone Ctx) :=
  hasColimits_of_hasLimits_of_hasCoseparator.{u}

end SAFT

/-! ### 5. Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness for products: the binary product of `unitIntegrableCone Ctx` with itself
contains the constant-`1` element of cone norm `1`. -/
theorem conePiIntegrableCone_bool_unit_witness (Ctx : MeasurabilityBase.{u}) :
    let P := conePiIntegrableCone (fun _ : ULift.{u} Bool ↦ unitIntegrableCone Ctx)
    let x : P := Order.ConePi.mk'
      (fun _ ↦ (Order.ULiftCone.up.{u} (1 : ℝ≥0) : unitIntegrableCone Ctx))
      ⟨1, fun _ ↦ le_of_eq Order.coneNorm_unitCone_one.{u}⟩
    x ≠ 0 ∧ coneNorm x = 1 ∧
      conePiProj (fun _ : ULift.{u} Bool ↦ unitIntegrableCone Ctx) (ULift.up true) x =
        Order.ULiftCone.up.{u} (1 : ℝ≥0) := by
  intro P x
  have hx_ne : x ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun y : P ↦ (y.toFun (ULift.up true) : Order.ULiftCone.{u} ℝ≥0).down) h0
    change (1 : ℝ≥0) = 0 at h1
    exact one_ne_zero h1
  let x' : Order.ConePi fun _ : ULift.{u} Bool ↦ (unitIntegrableCone Ctx : Type u) := x
  have hx_norm : coneNorm x' = 1 := by
    apply le_antisymm
    · rw [Order.ConePi.coneNorm_le_iff]
      intro _
      exact le_of_eq Order.coneNorm_unitCone_one.{u}
    · have h1 := Order.ConePi.coneNorm_apply_le x' (ULift.up true)
      have h2 : coneNorm (x'.toFun (ULift.up true)) = 1 := Order.coneNorm_unitCone_one.{u}
      exact h2.symm.trans_le h1
  exact ⟨hx_ne, hx_norm, rfl⟩

/-- Non-vacuity witness for equalizers: the equalizer of the two projections from the binary
product of `unitIntegrableCone Ctx` contains the nonzero diagonal element of cone norm `1`. -/
theorem coneEqualizerIntegrableCone_diag_witness (Ctx : MeasurabilityBase.{u}) :
    let F : ULift.{u} Bool → IntegrableCone Ctx := fun _ ↦ unitIntegrableCone Ctx
    let p₁ := conePiProj F (ULift.up true)
    let p₂ := conePiProj F (ULift.up false)
    let E := coneEqualizerIntegrableCone p₁ p₂
    let x : conePiIntegrableCone F := Order.ConePi.mk'
      (fun _ ↦ (Order.ULiftCone.up.{u} (1 : ℝ≥0) : unitIntegrableCone Ctx))
      ⟨1, fun _ ↦ le_of_eq Order.coneNorm_unitCone_one.{u}⟩
    let d : E := ⟨x, by change p₁ x = p₂ x; rw [conePiProj_apply, conePiProj_apply]; rfl⟩
    d ≠ 0 ∧ coneNorm d = 1 := by
  intro F p₁ p₂ E x d
  have hd_ne : d ≠ 0 := fun h0 ↦ by
    have h1 := congrArg
      (fun y : E ↦ (y.val.toFun (ULift.up true) : Order.ULiftCone.{u} ℝ≥0).down) h0
    change (1 : ℝ≥0) = 0 at h1
    exact one_ne_zero h1
  let d' : Order.ConeEqualizer p₁.toConeHom p₂.toConeHom := d
  have hd_norm : coneNorm d' = 1 := by
    rw [Order.ConeEqualizer.coneNorm_eq]
    exact (conePiIntegrableCone_bool_unit_witness Ctx).2.1
  exact ⟨hd_ne, hd_norm⟩

/-- Non-vacuity witness for transport along a bijection: transporting `unitIntegrableCone Ctx`
along `Equiv.refl _` yields an isomorphic integrable cone whose image of `1` is nonzero. -/
theorem integrableConeOfEquiv_unit_witness (Ctx : MeasurabilityBase.{u}) :
    let e : (unitIntegrableCone Ctx : Type u) ≃ Order.ULiftCone.{u} ℝ≥0 := Equiv.refl _
    let iso := integrableConeOfEquivIso (unitIntegrableCone Ctx) e
    DFunLike.coe (F := IntegrableConeHom (unitIntegrableCone Ctx)
      (integrableConeOfEquiv (unitIntegrableCone Ctx) e))
      iso.hom (Order.ULiftCone.up.{u} (1 : ℝ≥0)) ≠ 0 := by
  intro e iso h0
  have h1 : (1 : ℝ≥0) = 0 := congrArg Order.ULiftCone.down h0
  exact one_ne_zero h1

/-- Non-vacuity witness for colimits: `IntegrableCone Ctx` has an initial object and binary
coproducts, and the left coproduct injection into `unitIntegrableCone Ctx ⨿ unitIntegrableCone Ctx`
is nonzero. -/
theorem integrableCone_hasColimits_witness (Ctx : MeasurabilityBase.{u}) :
    HasInitial (IntegrableCone Ctx) ∧
      (coprod.inl : unitIntegrableCone Ctx ⟶
        unitIntegrableCone Ctx ⨿ unitIntegrableCone Ctx) ≠
      IntegrableConeHom.zero (unitIntegrableCone Ctx)
        (unitIntegrableCone Ctx ⨿ unitIntegrableCone Ctx) := by
  refine ⟨inferInstance, fun h0 ↦ ?_⟩
  let S : IntegrableCone Ctx := unitIntegrableCone Ctx ⨿ unitIntegrableCone Ctx
  let fold : S ⟶ unitIntegrableCone Ctx :=
    coprod.desc (𝟙 (unitIntegrableCone Ctx)) (𝟙 (unitIntegrableCone Ctx))
  have hid : (𝟙 (unitIntegrableCone Ctx) :
      unitIntegrableCone Ctx ⟶ unitIntegrableCone Ctx) =
      IntegrableConeHom.zero (unitIntegrableCone Ctx) (unitIntegrableCone Ctx) := by
    calc
      𝟙 (unitIntegrableCone Ctx) = coprod.inl ≫ fold := (coprod.inl_desc _ _).symm
      _ = IntegrableConeHom.zero (unitIntegrableCone Ctx) S ≫ fold := by rw [h0]
      _ = IntegrableConeHom.zero (unitIntegrableCone Ctx) (unitIntegrableCone Ctx) :=
            IntegrableConeHom.ext fun _ ↦ by
              let fold' : IntegrableConeHom S (unitIntegrableCone Ctx) := fold
              change fold' (0 : S) = 0
              exact fold'.map_zero
  let u1 : unitIntegrableCone Ctx := Order.ULiftCone.up.{u} (1 : ℝ≥0)
  have h1 := DFunLike.congr_fun
    (F := IntegrableConeHom (unitIntegrableCone Ctx) (unitIntegrableCone Ctx)) hid u1
  have h2 : (1 : ℝ≥0) = 0 := congrArg Order.ULiftCone.down h1
  exact one_ne_zero h2

end Witnesses

end MeasureTheory
