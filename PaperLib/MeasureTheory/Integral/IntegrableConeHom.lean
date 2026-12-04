module

public import PaperLib.MeasureTheory.Integral.IntegrableCone
public import PaperLib.MeasureTheory.Integral.ConeMeasurePath
public import PaperLib.MeasureTheory.Integral.IntegrableMeasureCone
public import PaperLib.MeasureTheory.Integral.IntegrableConeCategory

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Internal Linear Hom and Linear–Path Swapping for Integrable Cones

This module constructs the internal linear morphism cone `MeasureTheory.linHomIntegrableCone C D`
in the category `MeasureTheory.IntegrableCone Ctx` of integrable cones over an arbitrary
measurability context `MeasureTheory.MeasurabilityBase`, together with the unit-ball equivalence
with `MeasureTheory.IntegrableConeHom`, evaluation measurability tests, and the canonical
linear–path swapping isomorphism.

## Main declarations

- `MeasureTheory.IntegrableLinearMap`: $\omega$-continuous $\mathbb{R}_{\ge 0}$-linear maps
  between integrable cones that preserve measurable paths and commute with cone integration,
  equipped with their pointwise `Order.PositiveCone` structure, operator norm, and unit-ball
  equivalence with `MeasureTheory.IntegrableConeHom`
  (`MeasureTheory.exists_pos_smul_integrableConeHom_iff`,
  `MeasureTheory.integrableConeHomEquivUnitBall`).
- `MeasureTheory.linHomTest`, `MeasureTheory.linHomMeasurabilityStructure`,
  `MeasureTheory.linHomMeasurableCone`, `MeasureTheory.isMeasurablePath_linHom_iff`,
  `MeasureTheory.unbounded_linHomTest_fails_le_one_of_mem_unitBall`: evaluation measurability
  tests (showing the necessity of `γ.pathNorm ≤ 1` via concrete counterexample) and the
  measurable cone of integrable linear maps.
- `MeasureTheory.linHomEvalPath`, `MeasureTheory.linHomEvalPathFamily`,
  `MeasureTheory.linPathSwapMeasurableIso`: path evaluation and the argument-swapping isomorphism
  between linear maps into a path cone and paths into the linear hom cone in `MeasurableCone Ctx`.
- `MeasureTheory.isIntegrableCone_linHom`, `MeasureTheory.linHomIntegrableCone`,
  `MeasureTheory.linHomIntegrableCone_coneIntegral_apply`,
  `MeasureTheory.linHomIntegrableCone_coneIntegral_coe_apply`,
  `MeasureTheory.linPathSwapIntegrableIso`: integrability of the linear hom cone, pointwise
  computation of cone integrals, and the linear–path swapping isomorphism in `IntegrableCone Ctx`.

All definitions and results are universe-polymorphic and proved under standard Lean axioms.
-/

public section

open CategoryTheory
open Order.PositiveCone
open scoped ENNReal NNReal

namespace MeasureTheory

universe u

private noncomputable def unitScalePath {Ctx : MeasurabilityBase.{u}} {B : MeasurableCone Ctx}
    {X : Ctx.Obj} (γ : MeasurablePath B X) :
    { p : MeasurablePath B X × ℝ≥0 // p.1.pathNorm ≤ 1 ∧ 0 < p.2 ∧ p.2 • p.1 = γ } :=
  let c : ℝ≥0 := γ.pathNorm + 1
  have hc : 0 < c := add_pos_of_nonneg_of_pos zero_le one_pos
  let γ₀ : MeasurablePath B X := c⁻¹ • γ
  have hγ₀ : γ₀.pathNorm ≤ 1 := by
    refine MeasurablePath.pathNorm_le_of_forall fun s ↦ ?_
    rw [MeasurablePath.smul_apply, coneNorm_smul]
    exact (mul_le_mul_right (γ.coneNorm_apply_le_pathNorm s) c⁻¹).trans
      (inv_mul_le_one_of_le₀ le_self_add zero_le)
  have hmul : c • γ₀ = γ := by
    ext s
    rw [MeasurablePath.smul_apply, MeasurablePath.smul_apply, smul_smul,
      mul_inv_cancel₀ hc.ne', one_smul]
  ⟨(γ₀, c), hγ₀, hc, hmul⟩

private theorem measurable_pair_comp_prodEquiv_symm {Ctx : MeasurabilityBase.{u}}
    {D : MeasurableCone Ctx} {Y X : Ctx.Obj}
    (η_flat : MeasurablePath D (Ctx.prod Y X))
    {m : Ctx.Carrier Y → Order.ConeDual D} (hm : m ∈ D.ms.tests Y) :
    Measurable fun p : Ctx.Carrier Y × Ctx.Carrier X ↦
      m p.1 (η_flat ((Ctx.prodEquiv Y X).symm p)) :=
  (η_flat.isMeasurablePath.measurable_pair hm).comp
    (measurable_fst.prodMk (Ctx.prodEquiv Y X).symm.measurable)

private abbrev toIPath {Ctx : MeasurabilityBase.{u}} {B : IntegrableCone Ctx} {X : Ctx.Obj}
    (γ : pathIntegrableCone Ctx X B) : MeasurablePath B.toMeasurableCone X := γ

private abbrev toMHom {Ctx : MeasurabilityBase.{u}} {B C : MeasurableCone Ctx}
    (φ : B ⟶ C) : MeasurableConeHom B C := φ

/-! ### 1. Positive Cone of Integrable Linear Morphisms -/

/-- An $\omega$-continuous $\mathbb{R}_{\ge 0}$-linear map between integrable cones that preserves
measurable paths at every arity and commutes with cone integration against finite measures. -/
structure IntegrableLinearMap {Ctx : MeasurabilityBase.{u}} (C D : IntegrableCone Ctx)
    extends Order.ConeLinearMap C D where
  /-- Post-composition preserves measurable paths at every arity. -/
  map_measurablePath' :
    ∀ (X : Ctx.Obj) (γ : Ctx.Carrier X → C),
      IsMeasurablePath C.toMeasurableCone X γ →
        IsMeasurablePath D.toMeasurableCone X (toConeLinearMap ∘ γ)
  /-- Post-composition commutes with cone integration against finite measures. -/
  map_coneIntegral' :
    ∀ (X : Ctx.Obj) (β : MeasurablePath C.toMeasurableCone X) (μ : Measure (Ctx.Carrier X))
      [IsFiniteMeasure μ],
      toConeLinearMap (C.coneIntegral β μ) =
        D.coneIntegral ⟨toConeLinearMap ∘ β, map_measurablePath' X β β.isMeasurablePath⟩ μ

/-- `FunLike` instance for `MeasureTheory.IntegrableLinearMap`. -/
instance instFunLikeIntegrableLinearMap {Ctx : MeasurabilityBase.{u}}
    {C D : IntegrableCone Ctx} : FunLike (IntegrableLinearMap C D) C D where
  coe f := f.toConeLinearMap.toFun
  coe_injective f g h := by
    cases f; cases g; congr; exact DFunLike.coe_injective h

namespace IntegrableLinearMap

section Basic
variable {Ctx : MeasurabilityBase.{u}} {C D E : IntegrableCone Ctx}

/-- Extensionality for `MeasureTheory.IntegrableLinearMap`. -/
@[ext] theorem ext {f g : IntegrableLinearMap C D} (h : ∀ x : C, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Coercion through `toConeLinearMap` agrees with direct coercion. -/
@[simp] theorem coe_toConeLinearMap (f : IntegrableLinearMap C D) :
    (f.toConeLinearMap : C → D) = f := rfl

/-- Evaluation of a constructed `MeasureTheory.IntegrableLinearMap`. -/
@[simp] theorem coe_mk (f : Order.ConeLinearMap C D)
    (hpath : ∀ (X : Ctx.Obj) (γ : Ctx.Carrier X → C),
      IsMeasurablePath C.toMeasurableCone X γ → IsMeasurablePath D.toMeasurableCone X (f ∘ γ))
    (hint : ∀ (X : Ctx.Obj) (β : MeasurablePath C.toMeasurableCone X)
      (μ : Measure (Ctx.Carrier X)) [IsFiniteMeasure μ],
      f (C.coneIntegral β μ) = D.coneIntegral ⟨f ∘ β, hpath X β β.isMeasurablePath⟩ μ) :
    ((⟨f, hpath, hint⟩ : IntegrableLinearMap C D) : C → D) = f := rfl

/-- Coercion agrees with `toFun`. -/
@[simp] theorem toFun_eq_coe (f : IntegrableLinearMap C D) : f.toFun = f := rfl

/-- An integrable linear map preserves `0`. -/
@[simp] theorem map_zero (f : IntegrableLinearMap C D) : f 0 = 0 := f.toConeLinearMap.map_zero

/-- An integrable linear map preserves addition. -/
@[simp] theorem map_add (f : IntegrableLinearMap C D) (x y : C) : f (x + y) = f x + f y :=
  f.toConeLinearMap.map_add x y

/-- An integrable linear map preserves `ℝ≥0`-scalar multiplication. -/
@[simp] theorem map_smul (f : IntegrableLinearMap C D) (a : ℝ≥0) (x : C) : f (a • x) = a • f x :=
  f.toConeLinearMap.map_smul a x

/-- Every `MeasureTheory.IntegrableLinearMap` satisfies `Order.IsConeLinear`. -/
theorem isConeLinear (f : IntegrableLinearMap C D) : Order.IsConeLinear f :=
  f.toConeLinearMap.isConeLinear

/-- Every `MeasureTheory.IntegrableLinearMap` is $\omega$-continuous. -/
theorem omegaContinuous (f : IntegrableLinearMap C D) : Order.IsOmegaContinuous f :=
  f.toConeLinearMap.omegaContinuous

/-- Every `MeasureTheory.IntegrableLinearMap` is monotone. -/
theorem monotone (f : IntegrableLinearMap C D) : Monotone f := f.toConeLinearMap.monotone

/-- Every `MeasureTheory.IntegrableLinearMap` preserves measurable paths. -/
theorem map_isMeasurablePath (f : IntegrableLinearMap C D) {X : Ctx.Obj}
    {γ : Ctx.Carrier X → C} (hγ : IsMeasurablePath C.toMeasurableCone X γ) :
    IsMeasurablePath D.toMeasurableCone X (f ∘ γ) :=
  f.map_measurablePath' X γ hγ

/-- Post-composition of a bundled measurable path with an `IntegrableLinearMap`. -/
@[expose] def mapPath (f : IntegrableLinearMap C D) {X : Ctx.Obj}
    (γ : MeasurablePath C.toMeasurableCone X) : MeasurablePath D.toMeasurableCone X where
  toFun := f ∘ γ
  isMeasurablePath' := f.map_isMeasurablePath γ.isMeasurablePath

/-- Unfolding identity for `IntegrableLinearMap.mapPath`. -/
theorem mapPath_def (f : IntegrableLinearMap C D) {X : Ctx.Obj}
    (γ : MeasurablePath C.toMeasurableCone X) :
    f.mapPath γ = ⟨f ∘ γ, f.map_isMeasurablePath γ.isMeasurablePath⟩ := rfl

/-- Evaluation of `IntegrableLinearMap.mapPath`. -/
@[simp] theorem mapPath_apply (f : IntegrableLinearMap C D) {X : Ctx.Obj}
    (γ : MeasurablePath C.toMeasurableCone X) (r : Ctx.Carrier X) :
    f.mapPath γ r = f (γ r) := rfl

/-- Every `MeasureTheory.IntegrableLinearMap` commutes with `IntegrableCone.coneIntegral`. -/
theorem map_coneIntegral (f : IntegrableLinearMap C D) {X : Ctx.Obj}
    (β : MeasurablePath C.toMeasurableCone X) (μ : Measure (Ctx.Carrier X))
    [IsFiniteMeasure μ] :
    f (C.coneIntegral β μ) = D.coneIntegral (f.mapPath β) μ :=
  f.map_coneIntegral' X β μ

end Basic

/-- The identity integrable linear map on `C`. -/
@[expose] def id {Ctx : MeasurabilityBase.{u}} (C : IntegrableCone Ctx) :
    IntegrableLinearMap C C where
  toConeLinearMap := Order.ConeLinearMap.id C
  map_measurablePath' _ _ hγ := hγ
  map_coneIntegral' _ _ _ _ := by congr 1

/-- Unfolding identity for `IntegrableLinearMap.id`. -/
theorem id_def {Ctx : MeasurabilityBase.{u}} (C : IntegrableCone Ctx) :
    (IntegrableLinearMap.id C).toConeLinearMap = Order.ConeLinearMap.id C := rfl

section Comp
variable {Ctx : MeasurabilityBase.{u}} {B C D E : IntegrableCone Ctx}

/-- Evaluation of `IntegrableLinearMap.id`. -/
@[simp] theorem id_apply (x : C) : IntegrableLinearMap.id C x = x := rfl

/-- Composition of integrable linear maps. -/
@[expose] def comp (g : IntegrableLinearMap C D) (f : IntegrableLinearMap B C) :
    IntegrableLinearMap B D where
  toConeLinearMap := g.toConeLinearMap.comp f.toConeLinearMap
  map_measurablePath' _ _ hγ := g.map_isMeasurablePath (f.map_isMeasurablePath hγ)
  map_coneIntegral' _ β μ _ := by
    change g (f (B.coneIntegral β μ)) = D.coneIntegral _ μ
    rw [f.map_coneIntegral β μ, g.map_coneIntegral (f.mapPath β) μ]; congr 1

/-- Unfolding identity for `IntegrableLinearMap.comp`. -/
theorem comp_def (g : IntegrableLinearMap C D) (f : IntegrableLinearMap B C) :
    (g.comp f).toConeLinearMap = g.toConeLinearMap.comp f.toConeLinearMap := rfl

/-- Evaluation of `IntegrableLinearMap.comp`. -/
@[simp] theorem comp_apply (g : IntegrableLinearMap C D) (f : IntegrableLinearMap B C) (x : B) :
    g.comp f x = g (f x) := rfl

/-- Composing with `id` on the right is the identity. -/
@[simp] theorem comp_id (f : IntegrableLinearMap B C) :
    f.comp (IntegrableLinearMap.id B) = f := by ext x; rfl

/-- Composing with `id` on the left is the identity. -/
@[simp] theorem id_comp (f : IntegrableLinearMap B C) :
    (IntegrableLinearMap.id C).comp f = f := by ext x; rfl

/-- Composition of `MeasureTheory.IntegrableLinearMap`s is associative. -/
theorem comp_assoc (h : IntegrableLinearMap D E) (g : IntegrableLinearMap C D)
    (f : IntegrableLinearMap B C) : (h.comp g).comp f = h.comp (g.comp f) := by ext x; rfl

end Comp

/-- The zero integrable linear map between integrable cones. -/
@[expose] def zero {Ctx : MeasurabilityBase.{u}} (C D : IntegrableCone Ctx) :
    IntegrableLinearMap C D where
  toConeLinearMap := Order.ConeLinearMap.zero C D
  map_measurablePath' X _ _ := IsMeasurablePath.const D.toMeasurableCone X 0
  map_coneIntegral' X β μ _ := by
    change (0 : D) = D.coneIntegral _ μ
    have hp : (⟨(Order.ConeLinearMap.zero C D) ∘ β,
        IsMeasurablePath.const D.toMeasurableCone X 0⟩ : MeasurablePath D.toMeasurableCone X) =
        MeasurablePath.const D.toMeasurableCone X 0 := MeasurablePath.ext fun _ ↦ rfl
    rw [hp, D.coneIntegral_const, smul_zero]

/-- Unfolding identity for `IntegrableLinearMap.zero`. -/
theorem zero_def {Ctx : MeasurabilityBase.{u}} (C D : IntegrableCone Ctx) :
    (IntegrableLinearMap.zero C D).toConeLinearMap = Order.ConeLinearMap.zero C D := rfl

section ConeStructure
variable {Ctx : MeasurabilityBase.{u}} {C D : IntegrableCone Ctx}

/-- Evaluation of `IntegrableLinearMap.zero`. -/
@[simp] theorem zero_apply (x : C) : IntegrableLinearMap.zero C D x = 0 := rfl

/-- `Zero` instance on `MeasureTheory.IntegrableLinearMap`. -/
instance instZero : Zero (IntegrableLinearMap C D) := ⟨IntegrableLinearMap.zero C D⟩

/-- Evaluation of `0 : IntegrableLinearMap C D`. -/
@[simp] theorem zero_coe_apply (x : C) : (0 : IntegrableLinearMap C D) x = 0 := rfl

/-- Additive commutative monoid structure on `MeasureTheory.IntegrableLinearMap C D`. -/
noncomputable instance instAddCommMonoid : AddCommMonoid (IntegrableLinearMap C D) where
  zero := 0
  add f g :=
    { toConeLinearMap := f.toConeLinearMap + g.toConeLinearMap
      map_measurablePath' := fun _ _ hγ ↦
        (f.map_isMeasurablePath hγ).add (g.map_isMeasurablePath hγ)
      map_coneIntegral' := fun _ β μ _ ↦ by
        change f (C.coneIntegral β μ) + g (C.coneIntegral β μ) = D.coneIntegral _ μ
        rw [f.map_coneIntegral β μ, g.map_coneIntegral β μ,
          ← D.coneIntegral_add (f.mapPath β) (g.mapPath β) μ]
        congr 1 }
  add_assoc f g h := ext fun x ↦ add_assoc (f x) (g x) (h x)
  zero_add f := ext fun x ↦ zero_add (f x)
  add_zero f := ext fun x ↦ add_zero (f x)
  nsmul n f :=
    { toConeLinearMap := n • f.toConeLinearMap
      map_measurablePath' := fun _ γ hγ ↦ by
        have heq : ((n • f.toConeLinearMap) ∘ γ) = fun r ↦ (n : ℝ≥0) • f (γ r) :=
          funext fun r ↦ (Nat.cast_smul_eq_nsmul ℝ≥0 n (f (γ r))).symm
        rw [heq]; exact (f.map_isMeasurablePath hγ).smul (n : ℝ≥0)
      map_coneIntegral' := fun _ β μ _ ↦ by
        change n • f (C.coneIntegral β μ) = D.coneIntegral _ μ
        rw [← Nat.cast_smul_eq_nsmul ℝ≥0 n (f (C.coneIntegral β μ)), f.map_coneIntegral β μ,
          ← D.coneIntegral_smul (n : ℝ≥0) (f.mapPath β) μ]
        congr 1; exact MeasurablePath.ext fun r ↦
          Nat.cast_smul_eq_nsmul ℝ≥0 n (f (β r)) }
  nsmul_zero f := ext fun x ↦ zero_nsmul (f x)
  nsmul_succ n f := ext fun x ↦ succ_nsmul (f x) n
  add_comm f g := ext fun x ↦ add_comm (f x) (g x)

/-- Evaluation of the sum of two `IntegrableLinearMap`s. -/
@[simp] theorem add_apply (f g : IntegrableLinearMap C D) (x : C) : (f + g) x = f x + g x := rfl

/-- Evaluation of `ℕ`-scalar multiplication on `IntegrableLinearMap C D`. -/
@[simp] theorem nsmul_apply (n : ℕ) (f : IntegrableLinearMap C D) (x : C) :
    (n • f) x = n • f x := rfl

/-- `ℝ≥0`-semimodule structure on `MeasureTheory.IntegrableLinearMap C D`. -/
noncomputable instance instModule : Module ℝ≥0 (IntegrableLinearMap C D) where
  smul a f :=
    { toConeLinearMap := a • f.toConeLinearMap
      map_measurablePath' := fun _ _ hγ ↦ (f.map_isMeasurablePath hγ).smul a
      map_coneIntegral' := fun _ β μ _ ↦ by
        change a • f (C.coneIntegral β μ) = D.coneIntegral _ μ
        rw [f.map_coneIntegral β μ, ← D.coneIntegral_smul a (f.mapPath β) μ]
        congr 1 }
  one_smul f := ext fun x ↦ one_smul ℝ≥0 (f x)
  mul_smul a b f := ext fun x ↦ mul_smul a b (f x)
  smul_zero a := ext fun _ ↦ smul_zero a
  smul_add a f g := ext fun x ↦ smul_add a (f x) (g x)
  add_smul a b f := ext fun x ↦ add_smul a b (f x)
  zero_smul f := ext fun x ↦ zero_smul ℝ≥0 (f x)

/-- Evaluation of a scalar multiple of an `IntegrableLinearMap`. -/
@[simp] theorem smul_apply (a : ℝ≥0) (f : IntegrableLinearMap C D) (x : C) :
    (a • f) x = a • f x := rfl

/-- Pointwise partial order on `MeasureTheory.IntegrableLinearMap C D`. -/
instance instPartialOrder : PartialOrder (IntegrableLinearMap C D) where
  le f g := ∀ x : C, f x ≤ g x
  le_refl _ _ := le_rfl
  le_trans _ _ _ hfg hgh x := (hfg x).trans (hgh x)
  le_antisymm _ _ hfg hgf := ext fun x ↦ (hfg x).antisymm (hgf x)

/-- Order characterization on `MeasureTheory.IntegrableLinearMap C D`. -/
@[simp] theorem le_iff {f g : IntegrableLinearMap C D} : f ≤ g ↔ ∀ x : C, f x ≤ g x := Iff.rfl

/-- Precone structure on `MeasureTheory.IntegrableLinearMap C D`. -/
noncomputable instance instPrecone : Order.Precone (IntegrableLinearMap C D) where
  toPartialOrder := instPartialOrder
  add_left_cancel' _ _ _ h :=
    ext fun x ↦ Order.Precone.add_left_cancel (DFunLike.congr_fun h x)
  eq_zero_of_add_eq_zero _ _ h :=
    ext fun x ↦ Order.Precone.eq_zero_of_add_eq_zero _ _ (DFunLike.congr_fun h x)
  le_iff_exists_add f g := by
    constructor
    · intro hle
      rcases (Order.Precone.le_iff_exists_add f.toConeLinearMap g.toConeLinearMap).mp hle with
        ⟨dLin, hd⟩
      have hd_eq : ∀ x : C, g x = f x + dLin x := fun x ↦ DFunLike.congr_fun hd x
      have hd_path : ∀ (X : Ctx.Obj) (γ : Ctx.Carrier X → C),
          IsMeasurablePath C.toMeasurableCone X γ →
            IsMeasurablePath D.toMeasurableCone X (dLin ∘ γ) := by
        intro X γ hγ
        let γ' : MeasurablePath C.toMeasurableCone X := ⟨γ, hγ⟩
        rcases (Order.Precone.le_iff_exists_add (f.mapPath γ') (g.mapPath γ')).mp
          (fun r ↦ hle (γ r)) with ⟨δ, hδ⟩
        have hδ_eq : dLin ∘ γ = δ := funext fun r ↦ (Order.Precone.add_left_cancel
          ((DFunLike.congr_fun hδ r).symm.trans (hd_eq (γ r)))).symm
        rw [hδ_eq]; exact δ.isMeasurablePath
      refine ⟨⟨dLin, hd_path, fun X β μ _ ↦ ?_⟩, ext fun x ↦ hd_eq x⟩
      let δ : MeasurablePath D.toMeasurableCone X := ⟨dLin ∘ β, hd_path X β β.isMeasurablePath⟩
      have hsum : f (C.coneIntegral β μ) + dLin (C.coneIntegral β μ) =
          f (C.coneIntegral β μ) + D.coneIntegral δ μ := by
        calc f (C.coneIntegral β μ) + dLin (C.coneIntegral β μ)
            = g (C.coneIntegral β μ) := (hd_eq (C.coneIntegral β μ)).symm
          _ = D.coneIntegral (g.mapPath β) μ := g.map_coneIntegral β μ
          _ = D.coneIntegral ⟨fun r ↦ f.mapPath β r + δ r,
                (f.mapPath β).isMeasurablePath.add δ.isMeasurablePath⟩ μ := by
              congr 1; exact MeasurablePath.ext fun r ↦ hd_eq (β r)
          _ = D.coneIntegral (f.mapPath β) μ + D.coneIntegral δ μ :=
              D.coneIntegral_add (f.mapPath β) δ μ
          _ = f (C.coneIntegral β μ) + D.coneIntegral δ μ := by rw [f.map_coneIntegral β μ]
      exact Order.Precone.add_left_cancel hsum
    · rintro ⟨c, hc⟩ x
      exact (Order.Precone.le_iff_exists_add (f x) (g x)).mpr ⟨c x, DFunLike.congr_fun hc x⟩

private theorem coe_ennreal_eq_iSup_of_isLUB {a : ℕ → ℝ≥0} {L : ℝ≥0}
    (hlub : IsLUB (Set.range a) L) : (L : ℝ≥0∞) = ⨆ n, (a n : ℝ≥0∞) := by
  have hsup : (⨆ n, a n) = L := hlub.csSup_eq ⟨a 0, 0, rfl⟩
  rw [← hsup]; exact ENNReal.coe_iSup ⟨L, hlub.1⟩

private theorem exists_lub_of_monotone_bdd
    (u : ℕ → IntegrableLinearMap C D) (hu : ∀ ⦃m n⦄, m ≤ n → ∀ x : C, u m x ≤ u n x)
    (hbdd : Order.IsConeBounded (Set.range fun n ↦ (u n).toConeLinearMap)) :
    ∃ s : IntegrableLinearMap C D,
      (∀ x : C, IsLUB (Set.range fun n ↦ u n x) (s x)) ∧
      ∀ c : ℝ≥0, (∀ n, coneNorm (u n).toConeLinearMap ≤ c) →
        coneNorm s.toConeLinearMap ≤ c := by
  let uLin : ℕ → Order.ConeLinearMap C D := fun n ↦ (u n).toConeLinearMap
  have huLin : Monotone uLin := fun _ _ hmn x ↦ hu hmn x
  let sLin : Order.ConeLinearMap C D := Order.coneSup uLin huLin hbdd
  have hs_lub : ∀ x : C, IsLUB (Set.range fun n ↦ u n x) (sLin x) :=
    (Order.ConeLinearMap.isLUB_iff huLin).mp (Order.isLUB_coneSup uLin huLin hbdd)
  have hs_path : ∀ (X : Ctx.Obj) (γ : Ctx.Carrier X → C),
      IsMeasurablePath C.toMeasurableCone X γ →
        IsMeasurablePath D.toMeasurableCone X (sLin ∘ γ) := by
    intro X γ hγ
    let γ' : MeasurablePath C.toMeasurableCone X := ⟨γ, hγ⟩
    let v : ℕ → MeasurablePath D.toMeasurableCone X := fun n ↦ (u n).mapPath γ'
    have hv : Monotone v := fun _ _ hmn r ↦ hu hmn (γ r)
    rcases Order.isConeBounded_iff.mp hbdd with ⟨c, hc⟩
    have hv_bdd : ∀ n, coneNorm (v n) ≤ c * γ'.pathNorm := fun n ↦ by
      rw [MeasurablePath.coneNorm_eq]
      refine MeasurablePath.pathNorm_le_of_forall fun r ↦ ?_
      exact ((u n).toConeLinearMap.coneNorm_apply_le (γ r)).trans
        (mul_le_mul (hc _ ⟨n, rfl⟩) (γ'.coneNorm_apply_le_pathNorm r) zero_le zero_le)
    rcases Order.exists_isLUB_of_monotone_bdd hv hv_bdd with ⟨w, hw, _⟩
    have hweq : sLin ∘ γ = w :=
      funext fun r ↦ (hs_lub (γ r)).unique ((MeasurablePath.isLUB_iff hv).mp hw r)
    rw [hweq]; exact w.isMeasurablePath
  have hs_int : ∀ (X : Ctx.Obj) (β : MeasurablePath C.toMeasurableCone X)
      (μ : Measure (Ctx.Carrier X)) [IsFiniteMeasure μ],
      sLin (C.coneIntegral β μ) =
        D.coneIntegral ⟨sLin ∘ β, hs_path X β β.isMeasurablePath⟩ μ := by
    intro X β μ _
    let sPath : MeasurablePath D.toMeasurableCone X :=
      ⟨sLin ∘ β, hs_path X β β.isMeasurablePath⟩
    refine D.ms.sep _ _ fun m hm ↦ ENNReal.coe_inj.mp ?_
    have hm_int : IsLUB (Set.range fun n ↦ m default (u n (C.coneIntegral β μ)))
        (m default (sLin (C.coneIntegral β μ))) :=
      Order.isOmegaContinuous_iff_isLUB.mp (m default).omegaContinuous
        (fun _ _ hmn ↦ hu hmn (C.coneIntegral β μ)) (hs_lub (C.coneIntegral β μ))
    have hm_pt : ∀ r : Ctx.Carrier X,
        IsLUB (Set.range fun n ↦ m default (u n (β r))) (m default (sLin (β r))) :=
      fun r ↦ Order.isOmegaContinuous_iff_isLUB.mp (m default).omegaContinuous
        (fun _ _ hmn ↦ hu hmn (β r)) (hs_lub (β r))
    have hmeas : ∀ n : ℕ, Measurable fun r : Ctx.Carrier X ↦ (m default (u n (β r)) : ℝ≥0∞) :=
      fun n ↦ ((u n).mapPath β |>.measurable_test_comp hm).coe_nnreal_ennreal
    have hmono : Monotone fun (n : ℕ) (r : Ctx.Carrier X) ↦
        (m default (u n (β r)) : ℝ≥0∞) :=
      fun _ _ hmn r ↦ ENNReal.coe_le_coe.mpr ((m default).monotone (hu hmn (β r)))
    calc (m default (sLin (C.coneIntegral β μ)) : ℝ≥0∞)
        = ⨆ n, (m default (u n (C.coneIntegral β μ)) : ℝ≥0∞) :=
          coe_ennreal_eq_iSup_of_isLUB hm_int
      _ = ⨆ n, (m default (D.coneIntegral ((u n).mapPath β) μ) : ℝ≥0∞) :=
          iSup_congr fun n ↦ by rw [(u n).map_coneIntegral β μ]
      _ = ⨆ n, ∫⁻ r, (m default (u n (β r)) : ℝ≥0∞) ∂μ :=
          iSup_congr fun n ↦ D.test_coneIntegral ((u n).mapPath β) μ hm
      _ = ∫⁻ r, (⨆ n, (m default (u n (β r)) : ℝ≥0∞)) ∂μ :=
          (lintegral_iSup hmeas hmono).symm
      _ = ∫⁻ r, (m default (sLin (β r)) : ℝ≥0∞) ∂μ :=
          lintegral_congr fun r ↦ (coe_ennreal_eq_iSup_of_isLUB (hm_pt r)).symm
      _ = (m default (D.coneIntegral sPath μ) : ℝ≥0∞) :=
          (D.test_coneIntegral sPath μ hm).symm
  exact ⟨⟨sLin, hs_path, hs_int⟩, hs_lub,
    fun c hc ↦ Order.coneNorm_coneSup_le huLin hbdd c hc⟩

/-- Positive cone structure on `MeasureTheory.IntegrableLinearMap C D` with operator norm
`coneNorm f.toConeLinearMap`. -/
noncomputable instance instPositiveCone :
    Order.PositiveCone (IntegrableLinearMap C D) where
  toPrecone := instPrecone
  coneNorm f := coneNorm f.toConeLinearMap
  coneNorm_smul a f := coneNorm_smul a f.toConeLinearMap
  eq_zero_of_coneNorm_eq_zero f h := by
    have h0 : f.toConeLinearMap = 0 := eq_zero_of_coneNorm_eq_zero f.toConeLinearMap h
    exact ext fun x ↦ by simpa using DFunLike.congr_fun h0 x
  coneNorm_add_le f g := coneNorm_add_le f.toConeLinearMap g.toConeLinearMap
  coneNorm_le_add f g := coneNorm_le_add f.toConeLinearMap g.toConeLinearMap
  exists_isLUB_of_monotone_unitBall u hu h1 := by
    have hbdd : Order.IsConeBounded (Set.range fun n ↦ (u n).toConeLinearMap) :=
      Order.isConeBounded_iff.mpr ⟨1, by rintro _ ⟨n, rfl⟩; exact h1 n⟩
    rcases exists_lub_of_monotone_bdd u (fun _ _ hmn ↦ hu hmn) hbdd with
      ⟨s, hs_lub, hs_norm⟩
    exact ⟨s, ⟨by rintro _ ⟨n, rfl⟩ x; exact (hs_lub x).1 ⟨n, rfl⟩,
      fun g hg x ↦ (hs_lub x).2 (by rintro _ ⟨n, rfl⟩; exact hg ⟨n, rfl⟩ x)⟩,
      hs_norm 1 h1⟩

/-- `coneNorm f` on `MeasureTheory.IntegrableLinearMap C D` coincides with
`coneNorm f.toConeLinearMap`. -/
@[simp] theorem coneNorm_eq (f : IntegrableLinearMap C D) :
    coneNorm f = coneNorm f.toConeLinearMap := rfl

/-- Defining formula for `coneNorm` on `MeasureTheory.IntegrableLinearMap C D`. -/
theorem coneNorm_def (f : IntegrableLinearMap C D) :
    coneNorm f = sSup (coneNorm '' (f '' Order.unitBall C)) :=
  f.toConeLinearMap.coneNorm_def

/-- Operator norm bound: `coneNorm (f x) ≤ coneNorm f * coneNorm x`. -/
theorem coneNorm_apply_le (f : IntegrableLinearMap C D) (x : C) :
    coneNorm (f x) ≤ coneNorm f * coneNorm x :=
  f.toConeLinearMap.coneNorm_apply_le x

/-- Upper-bound criterion for `coneNorm` on `MeasureTheory.IntegrableLinearMap C D`. -/
theorem coneNorm_le_of_forall_unitBall {f : IntegrableLinearMap C D} {c : ℝ≥0}
    (h : ∀ x ∈ Order.unitBall C, coneNorm (f x) ≤ c) : coneNorm f ≤ c :=
  Order.ConeLinearMap.coneNorm_le_of_forall_unitBall h

/-- A monotone sequence in `MeasureTheory.IntegrableLinearMap C D` has least upper bound `f` if
and only if `(u n x)` has least upper bound `f x` for every `x : C`. -/
theorem isLUB_iff {u : ℕ → IntegrableLinearMap C D} (hu : Monotone u)
    {f : IntegrableLinearMap C D} :
    IsLUB (Set.range u) f ↔ ∀ x : C, IsLUB (Set.range fun n ↦ u n x) (f x) := by
  constructor
  · intro hf x
    have hbdd : Order.IsConeBounded (Set.range fun n ↦ (u n).toConeLinearMap) :=
      Order.isConeBounded_iff.mpr ⟨coneNorm f, by
        rintro _ ⟨n, rfl⟩
        exact Order.coneNorm_mono (P := Order.ConeLinearMap C D) (hf.1 ⟨n, rfl⟩)⟩
    rcases exists_lub_of_monotone_bdd u (fun _ _ hmn ↦ hu hmn) hbdd with ⟨s, hs_lub, _⟩
    have hs_map : IsLUB (Set.range u) s :=
      ⟨by rintro _ ⟨n, rfl⟩ y; exact (hs_lub y).1 ⟨n, rfl⟩,
        fun g hg y ↦ (hs_lub y).2 (by rintro _ ⟨n, rfl⟩; exact hg ⟨n, rfl⟩ y)⟩
    rw [DFunLike.congr_fun (hf.unique hs_map) x]
    exact hs_lub x
  · intro h
    exact ⟨by rintro _ ⟨n, rfl⟩ x; exact (h x).1 ⟨n, rfl⟩,
      fun g hg x ↦ (h x).2 (by rintro _ ⟨n, rfl⟩; exact hg ⟨n, rfl⟩ x)⟩

end ConeStructure

end IntegrableLinearMap

/-! ### 2. Unit-Ball Equivalence with `IntegrableConeHom` -/

section UnitBallEquiv
variable {Ctx : MeasurabilityBase.{u}} {C D : IntegrableCone Ctx}

/-- Forget the norm-contractivity bound of an `IntegrableConeHom` to obtain an element of
`IntegrableLinearMap C D`. -/
@[expose] def IntegrableConeHom.toIntegrableLinearMap (f : IntegrableConeHom C D) :
    IntegrableLinearMap C D where
  toConeLinearMap := f.toMeasurableConeHom.toConeHom.toConeLinearMap
  map_measurablePath' := f.map_measurablePath'
  map_coneIntegral' := f.map_coneIntegral'

/-- Coercion through `toIntegrableLinearMap` agrees with direct coercion. -/
@[simp] theorem IntegrableConeHom.coe_toIntegrableLinearMap (f : IntegrableConeHom C D) :
    (f.toIntegrableLinearMap : C → D) = f := rfl

/-- Every `IntegrableConeHom` has operator cone norm at most `1`. -/
theorem IntegrableConeHom.coneNorm_toIntegrableLinearMap_le (f : IntegrableConeHom C D) :
    coneNorm f.toIntegrableLinearMap ≤ 1 :=
  f.toMeasurableConeHom.toConeHom.coneNorm_toConeLinearMap_le

/-- Package an `IntegrableLinearMap` of operator norm at most `1` as an `IntegrableConeHom`. -/
@[expose] def IntegrableLinearMap.toIntegrableConeHom (f : IntegrableLinearMap C D)
    (hf : coneNorm f ≤ 1) : IntegrableConeHom C D where
  toMeasurableConeHom :=
    { toConeHom :=
        { toConeLinearMap := f.toConeLinearMap
          coneNorm_le' := fun x ↦ (f.coneNorm_apply_le x).trans
            ((mul_le_mul_of_nonneg_right hf zero_le).trans_eq (one_mul (coneNorm x))) }
      map_measurablePath' := f.map_measurablePath' }
  map_coneIntegral' := f.map_coneIntegral'

/-- Coercion through `toIntegrableConeHom` agrees with direct coercion. -/
@[simp] theorem IntegrableLinearMap.coe_toIntegrableConeHom (f : IntegrableLinearMap C D)
    (hf : coneNorm f ≤ 1) :
    (f.toIntegrableConeHom hf : C → D) = f := rfl

/-- Bijection between `IntegrableConeHom C D` and `Order.unitBall (IntegrableLinearMap C D)`. -/
@[expose] def integrableConeHomEquivUnitBall (C D : IntegrableCone Ctx) :
    IntegrableConeHom C D ≃ Order.unitBall (IntegrableLinearMap C D) where
  toFun f := ⟨f.toIntegrableLinearMap,
    Order.mem_unitBall_iff.mpr f.coneNorm_toIntegrableLinearMap_le⟩
  invFun f := f.1.toIntegrableConeHom (Order.mem_unitBall_iff.mp f.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Every `IntegrableLinearMap C D` admits a strictly positive scalar multiple belonging to
`IntegrableConeHom C D` (using boundedness of cone-linear maps on the unit ball). -/
theorem IntegrableLinearMap.exists_pos_smul_integrableConeHom (h : IntegrableLinearMap C D) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∃ g : IntegrableConeHom C D, ∀ x : C, ε • h x = g x := by
  rcases Order.isConeBounded_iff.mp h.isConeLinear.isConeBounded_unitBall with ⟨c, hc⟩
  let ε : ℝ≥0 := (c + 1)⁻¹
  have hε : 0 < ε := inv_pos.mpr (add_pos_of_nonneg_of_pos zero_le one_pos)
  have hnorm_le : coneNorm (ε • h) ≤ 1 := IntegrableLinearMap.coneNorm_le_of_forall_unitBall
    fun x hx ↦ by
      rw [IntegrableLinearMap.smul_apply, coneNorm_smul]
      exact (mul_le_mul_right (hc (h x) ⟨x, hx, rfl⟩) ε).trans
        (inv_mul_le_one_of_le₀ le_self_add zero_le)
  exact ⟨ε, hε, (ε • h).toIntegrableConeHom hnorm_le, fun _ ↦ rfl⟩

/-- A map `f : C → D` admits a strictly positive scalar multiple in `IntegrableConeHom C D` if
and only if `f` is the underlying function of an element of `IntegrableLinearMap C D`. -/
theorem exists_pos_smul_integrableConeHom_iff (f : C → D) :
    (∃ ε : ℝ≥0, 0 < ε ∧ ∃ g : IntegrableConeHom C D, (fun x : C ↦ ε • f x) = g) ↔
      ∃ h : IntegrableLinearMap C D, (h : C → D) = f := by
  constructor
  · rintro ⟨ε, hε, g, hfg⟩
    refine ⟨ε⁻¹ • g.toIntegrableLinearMap, funext fun x ↦ ?_⟩
    have hgx : g x = ε • f x := (congrFun hfg x).symm
    change ε⁻¹ • g x = f x; rw [hgx, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
  · rintro ⟨h, rfl⟩
    rcases h.exists_pos_smul_integrableConeHom with ⟨ε, hε, g, hhg⟩
    exact ⟨ε, hε, g, funext hhg⟩

end UnitBallEquiv

/-! ### 3. Measurability Structure on `IntegrableLinearMap C D` -/

section LinHomMeasurable
variable {Ctx : MeasurabilityBase.{u}}

private theorem test_apply_le_of_unitBall {C D : IntegrableCone Ctx} {X : Ctx.Obj}
    {m : Ctx.Carrier X → Order.ConeDual D.toMeasurableCone} (hm : m ∈ D.ms.tests X)
    (r : Ctx.Carrier X) {k : IntegrableLinearMap C D}
    (hk : k ∈ Order.unitBall (IntegrableLinearMap C D)) {x : C} (hx : coneNorm x ≤ 1) :
    m r (k x) ≤ 1 ∧ m r (k x) ≤ Order.coneDualNorm (m r) := by
  have hkx : k x ∈ Order.unitBall D := Order.mem_unitBall_iff.mpr <|
    (k.coneNorm_apply_le x).trans <|
      (mul_le_mul (Order.mem_unitBall_iff.mp hk) hx zero_le zero_le).trans_eq (mul_one 1)
  refine ⟨D.ms.le_one_of_mem_unitBall hm r (k x) hkx, ?_⟩
  rw [Order.coneDualNorm_def]
  exact le_csSup (D.ms.bddAbove_image_unitBall hm r) ⟨k x, hkx, rfl⟩

/-- Linear-hom evaluation test `(r, f) ↦ m r (f (γ r))` as an arity-`X` family of dual
cone functionals on `IntegrableLinearMap C D`. -/
def linHomTest {C D : IntegrableCone Ctx} {X : Ctx.Obj}
    (γ : MeasurablePath C.toMeasurableCone X)
    (m : Ctx.Carrier X → Order.ConeDual D.toMeasurableCone) (_hm : m ∈ D.ms.tests X) :
    Ctx.Carrier X → Order.ConeDual (IntegrableLinearMap C D) :=
  fun r ↦
    { toFun := fun f ↦ m r (f (γ r))
      map_add' := fun f₁ f₂ ↦ by rw [IntegrableLinearMap.add_apply, (m r).map_add]
      map_smul' := fun a f ↦ by rw [IntegrableLinearMap.smul_apply, (m r).map_smul]
      omegaContinuous' := by
        rw [Order.isOmegaContinuous_cone_iff]
        refine ⟨fun f₁ f₂ hf ↦ (m r).monotone (IntegrableLinearMap.le_iff.mp hf (γ r)),
          fun u hu _ f hs ↦ ?_⟩
        exact Order.isOmegaContinuous_iff_isLUB.mp (m r).omegaContinuous
          (fun _ _ hmn ↦ IntegrableLinearMap.le_iff.mp (hu hmn) (γ r))
          ((IntegrableLinearMap.isLUB_iff hu).mp hs (γ r)) }

/-- Unfolding identity for `MeasureTheory.linHomTest`. -/
theorem linHomTest_def {C D : IntegrableCone Ctx} {X : Ctx.Obj}
    (γ : MeasurablePath C.toMeasurableCone X)
    (m : Ctx.Carrier X → Order.ConeDual D.toMeasurableCone) (hm : m ∈ D.ms.tests X)
    (r : Ctx.Carrier X) :
    (linHomTest γ m hm r : IntegrableLinearMap C D → ℝ≥0) = fun f ↦ m r (f (γ r)) := by
  rfl

/-- Evaluation of `MeasureTheory.linHomTest`. -/
@[simp] theorem linHomTest_apply {C D : IntegrableCone Ctx} {X : Ctx.Obj}
    (γ : MeasurablePath C.toMeasurableCone X)
    (m : Ctx.Carrier X → Order.ConeDual D.toMeasurableCone) (hm : m ∈ D.ms.tests X)
    (r : Ctx.Carrier X) (f : IntegrableLinearMap C D) :
    linHomTest γ m hm r f = m r (f (γ r)) := by
  rfl

/-- Canonical measurability structure on `IntegrableLinearMap C D` generated by unit-ball-bounded
`linHomTest` families. -/
noncomputable def linHomMeasurabilityStructure (C D : IntegrableCone Ctx) :
    MeasurabilityStructure Ctx (IntegrableLinearMap C D) where
  tests X :=
    { linHomTest γ m hm |
      (γ : MeasurablePath C.toMeasurableCone X) (_hγ : γ.pathNorm ≤ 1)
      (m : Ctx.Carrier X → Order.ConeDual D.toMeasurableCone) (hm : m ∈ D.ms.tests X) }
  le_one_of_mem_unitBall ht r f hf := by
    rcases ht with ⟨γ, hγ, m, hm, rfl⟩
    exact (test_apply_le_of_unitBall hm r hf ((γ.coneNorm_apply_le_pathNorm r).trans hγ)).1
  measurable_eval_of_mem_unitBall ht f _ := by
    rcases ht with ⟨γ, _, m, hm, rfl⟩
    exact ((f.mapPath γ).isMeasurablePath.measurable_pair hm).comp
      (measurable_id.prodMk measurable_id)
  comp_mem := @fun _ _ _ ht ψ hψ ↦ by
    rcases ht with ⟨γ, hγ, m, hm, rfl⟩
    have hγψ : (γ.precomp ψ hψ).pathNorm ≤ 1 :=
      MeasurablePath.pathNorm_le_of_forall fun s ↦ (γ.coneNorm_apply_le_pathNorm (ψ s)).trans hγ
    exact ⟨γ.precomp ψ hψ, hγψ, fun s ↦ m (ψ s), D.ms.comp_mem hm hψ, rfl⟩
  sep f₁ f₂ h := by
    ext x
    by_cases hx : x = 0
    · subst hx; simp
    · have hc0 : coneNorm x ≠ 0 := mt Order.coneNorm_eq_zero_iff.mp hx
      let c : ℝ≥0 := coneNorm x
      let y : C := c⁻¹ • x
      have hy1 : coneNorm y ≤ 1 := by simp [y, c, inv_mul_cancel₀ hc0]
      have hxy : c • y = x := by simp [y, c, smul_smul, mul_inv_cancel₀ hc0]
      have hy_eq : f₁ y = f₂ y := by
        refine D.ms.sep (f₁ y) (f₂ y) fun m hm ↦ ?_
        let γ := MeasurablePath.const C.toMeasurableCone Ctx.zero y
        exact h (linHomTest γ m hm) ⟨γ, by simpa [γ] using hy1, m, hm, rfl⟩
      rw [← hxy, f₁.map_smul, f₂.map_smul, hy_eq]
  norm_eq_sSup f := by
    refine MeasurabilityStructure.norm_eq_sSup_of_forall_pos
      (fun t ht g hg ↦ by
        rcases ht with ⟨γ, hγ, m, hm, rfl⟩
        exact (test_apply_le_of_unitBall hm default hg
          ((γ.coneNorm_apply_le_pathNorm default).trans hγ)).1)
      (fun g hg ε hε ↦ ?_) f
    have hpos : 0 < coneNorm g := Order.coneNorm_pos_iff.mpr hg
    let δ : ℝ≥0 := min (ε / 2) (coneNorm g / 3)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (div_pos hpos (by norm_num))
    have hδ_le_half : δ ≤ ε / 2 := min_le_left _ _
    have hδ_le_third : δ ≤ coneNorm g / 3 := min_le_right _ _
    have hδ_lt_norm : δ < coneNorm g :=
      hδ_le_third.trans_lt
        ((div_lt_iff₀ (by norm_num)).mpr (lt_mul_of_one_lt_right hpos (by norm_num)))
    have hne : (coneNorm '' (g '' Order.unitBall C)).Nonempty :=
      ⟨coneNorm (g 0), g 0, ⟨0, Order.zero_mem_unitBall C, rfl⟩, rfl⟩
    have hlt : coneNorm g - δ < sSup (coneNorm '' (g '' Order.unitBall C)) := by
      rw [← g.coneNorm_def]; exact tsub_lt_self hpos hδ_pos
    rcases exists_lt_of_lt_csSup hne hlt with ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, hgx⟩
    have hδ_lt_gx : δ < coneNorm (g x) := by
      have hsub : δ < coneNorm g - δ := by
        rw [lt_tsub_iff_right]
        calc δ + δ ≤ coneNorm g / 3 + coneNorm g / 3 := add_le_add hδ_le_third hδ_le_third
          _ = 2 * (coneNorm g / 3) := (two_mul _).symm
          _ < coneNorm g := by
            rw [← mul_div_assoc, div_lt_iff₀ (zero_lt_three' ℝ≥0), mul_comm (coneNorm g) 3]
            exact mul_lt_mul_of_pos_right (show (2 : ℝ≥0) < 3 by norm_num) hpos
      exact hsub.trans hgx
    have hgx_ne : g x ≠ 0 := Order.coneNorm_pos_iff.mp (hδ_pos.trans hδ_lt_gx)
    have hg_le_gx : coneNorm g ≤ coneNorm (g x) + δ := by
      rw [← tsub_add_cancel_of_le hδ_lt_norm.le]; exact add_le_add_left hgx.le δ
    rcases D.ms.norm_le_div_add_of_pos hgx_ne hδ_pos with ⟨m, hm, _, hnorm⟩
    have hmgx_ne : m default (g x) ≠ 0 := fun h0 ↦ by
      rw [h0, zero_div, zero_add] at hnorm; exact not_lt_of_ge hnorm hδ_lt_gx
    let γ : MeasurablePath C.toMeasurableCone Ctx.zero :=
      MeasurablePath.const C.toMeasurableCone Ctx.zero x
    have hγ : γ.pathNorm ≤ 1 := by simpa [γ] using Order.mem_unitBall_iff.mp hx
    let t := linHomTest γ m hm
    have hdual_le : Order.coneDualNorm (t default) ≤ Order.coneDualNorm (m default) :=
      Order.coneDualNorm_le_of_forall_unitBall fun k hk ↦
        (test_apply_le_of_unitBall hm default hk (Order.mem_unitBall_iff.mp hx)).2
    have hb_t : BddAbove (t default '' Order.unitBall (IntegrableLinearMap C D)) :=
      ⟨Order.coneDualNorm (m default), by
        rintro _ ⟨k, hk, rfl⟩
        exact (test_apply_le_of_unitBall hm default hk (Order.mem_unitBall_iff.mp hx)).2⟩
    have ht0 : t default ≠ 0 := by
      intro h0
      have htk : t default ((coneNorm g)⁻¹ • g) = 0 := by rw [h0]; rfl
      change m default (((coneNorm g)⁻¹ • g) x) = 0 at htk
      rw [IntegrableLinearMap.smul_apply, (m default).map_smul, smul_eq_mul, mul_eq_zero] at htk
      exact htk.elim (inv_ne_zero hpos.ne') hmgx_ne
    have ht_pos : 0 < Order.coneDualNorm (t default) :=
      Order.coneDualNorm_pos_of_ne_zero hb_t ht0
    refine ⟨t, ⟨γ, hγ, m, hm, rfl⟩, ht0, ?_⟩
    have hdiv : m default (g x) / Order.coneDualNorm (m default) ≤
        t default g / Order.coneDualNorm (t default) := by
      change m default (g x) / Order.coneDualNorm (m default) ≤
        m default (g x) / Order.coneDualNorm (t default)
      exact div_le_div_of_nonneg_left zero_le ht_pos hdual_le
    calc coneNorm g ≤ coneNorm (g x) + δ := hg_le_gx
      _ ≤ (m default (g x) / Order.coneDualNorm (m default) + δ) + δ :=
        add_le_add_left hnorm δ
      _ ≤ (t default g / Order.coneDualNorm (t default) + δ) + δ :=
        add_le_add_left (add_le_add_left hdiv δ) δ
      _ = t default g / Order.coneDualNorm (t default) + (δ + δ) := add_assoc _ _ _
      _ ≤ t default g / Order.coneDualNorm (t default) + ε :=
        add_le_add_right ((add_le_add hδ_le_half hδ_le_half).trans_eq (add_halves ε)) _

/-- Unfolding identity for `MeasureTheory.linHomMeasurabilityStructure`. -/
theorem linHomMeasurabilityStructure_def (C D : IntegrableCone Ctx) (X : Ctx.Obj) :
    (linHomMeasurabilityStructure C D).tests X =
      { linHomTest γ m hm |
        (γ : MeasurablePath C.toMeasurableCone X) (_hγ : γ.pathNorm ≤ 1)
        (m : Ctx.Carrier X → Order.ConeDual D.toMeasurableCone) (hm : m ∈ D.ms.tests X) } := by
  rfl

/-- Characterization of the test families of `MeasureTheory.linHomMeasurabilityStructure`. -/
@[simp] theorem linHomMeasurabilityStructure_tests (C D : IntegrableCone Ctx) (X : Ctx.Obj) :
    (linHomMeasurabilityStructure C D).tests X =
      { linHomTest γ m hm |
        (γ : MeasurablePath C.toMeasurableCone X) (_hγ : γ.pathNorm ≤ 1)
        (m : Ctx.Carrier X → Order.ConeDual D.toMeasurableCone) (hm : m ∈ D.ms.tests X) } := by
  rfl

/-- The measurable cone of integrable linear morphisms between integrable cones `C` and `D`. -/
@[expose] noncomputable def linHomMeasurableCone (C D : IntegrableCone Ctx) : MeasurableCone Ctx :=
  MeasurableCone.of (IntegrableLinearMap C D) (linHomMeasurabilityStructure C D)

/-- Unfolding identity for `MeasureTheory.linHomMeasurableCone`. -/
theorem linHomMeasurableCone_def (C D : IntegrableCone Ctx) :
    linHomMeasurableCone C D =
      MeasurableCone.of (IntegrableLinearMap C D) (linHomMeasurabilityStructure C D) := by
  rfl

/-- The underlying type of `MeasureTheory.linHomMeasurableCone C D` is
`MeasureTheory.IntegrableLinearMap C D`. -/
@[simp] theorem linHomMeasurableCone_carrier (C D : IntegrableCone Ctx) :
    (linHomMeasurableCone C D : Type u) = IntegrableLinearMap C D := rfl

/-- Characterization of tests in `MeasureTheory.linHomMeasurableCone C D`. -/
@[simp] theorem linHomMeasurableCone_tests (C D : IntegrableCone Ctx) (X : Ctx.Obj) :
    (linHomMeasurableCone C D).ms.tests X =
      { linHomTest γ m hm |
        (γ : MeasurablePath C.toMeasurableCone X) (_hγ : γ.pathNorm ≤ 1)
        (m : Ctx.Carrier X → Order.ConeDual D.toMeasurableCone) (hm : m ∈ D.ms.tests X) } := by
  rfl

/-- Any unit-ball-bounded measurable path `γ` in `C` and test `m` in `D` induce a test
`linHomTest γ m hm` in `linHomMeasurableCone C D`. -/
theorem linHomTest_mem_tests {C D : IntegrableCone Ctx} {X : Ctx.Obj}
    (γ : MeasurablePath C.toMeasurableCone X) (hγ : γ.pathNorm ≤ 1)
    (m : Ctx.Carrier X → Order.ConeDual D.toMeasurableCone) (hm : m ∈ D.ms.tests X) :
    linHomTest γ m hm ∈ (linHomMeasurableCone C D).ms.tests X :=
  ⟨γ, hγ, m, hm, rfl⟩

/-- Concrete `γ ≡ up 2` counterexample on `C = D = unitIntegrableCone Ctx` showing that restricting
`linHomMeasurabilityStructure` to `γ.pathNorm ≤ 1` is necessary: `id` lies in the closed unit
ball, yet `linHomTest γ m hm default id = 2 > 1`. -/
theorem unbounded_linHomTest_fails_le_one_of_mem_unitBall (Ctx : MeasurabilityBase.{u}) :
    let U := unitIntegrableCone Ctx
    let γ : MeasurablePath U.toMeasurableCone Ctx.zero :=
      MeasurablePath.const U.toMeasurableCone Ctx.zero (Order.ULiftCone.up.{u} (2 : ℝ≥0))
    let m : Ctx.Carrier Ctx.zero → Order.ConeDual U.toMeasurableCone :=
      fun _ ↦ uliftNNRealEval.{u}
    have hm : m ∈ U.ms.tests Ctx.zero := by
      change m ∈ (unitMeasurabilityStructure Ctx).tests Ctx.zero
      rw [unitMeasurabilityStructure_tests]; rfl
    let idLin := IntegrableLinearMap.id U
    idLin ∈ Order.unitBall (IntegrableLinearMap U U) ∧ linHomTest γ m hm default idLin = 2 ∧
      ¬ (∀ g ∈ Order.unitBall (IntegrableLinearMap U U), linHomTest γ m hm default g ≤ 1) := by
  intro U γ m hm idLin
  have hid : idLin ∈ Order.unitBall (IntegrableLinearMap U U) := by
    rw [Order.mem_unitBall_iff]
    exact IntegrableLinearMap.coneNorm_le_of_forall_unitBall fun _ hx ↦
      Order.mem_unitBall_iff.mp hx
  have hev : linHomTest γ m hm default idLin = 2 := uliftNNRealEval_apply _
  refine ⟨hid, hev, fun h ↦ by have hle := h idLin hid; rw [hev] at hle; norm_num at hle⟩

/-- Characterization of measurable paths into `linHomMeasurableCone C D` via joint measurability
against arbitrary measurable paths `γ : MeasurablePath C.toMeasurableCone Y` and tests
`m ∈ D.ms.tests Y`. -/
theorem isMeasurablePath_linHom_iff {C D : IntegrableCone Ctx} {X : Ctx.Obj}
    {η : Ctx.Carrier X → linHomMeasurableCone C D} :
    IsMeasurablePath (linHomMeasurableCone C D) X η ↔
      Order.IsConeBounded (Set.range η) ∧
        ∀ (Y : Ctx.Obj) (γ : MeasurablePath C.toMeasurableCone Y)
          (m : Ctx.Carrier Y → Order.ConeDual D.toMeasurableCone), m ∈ D.ms.tests Y →
          Measurable fun p : Ctx.Carrier Y × Ctx.Carrier X ↦
            m p.1 (DFunLike.coe (F := IntegrableLinearMap C D) (η p.2) (γ p.1)) := by
  rw [isMeasurablePath_iff]
  refine and_congr Iff.rfl ⟨fun h Y γ m hm ↦ ?_, fun h Y t ht ↦ ?_⟩
  · rcases unitScalePath γ with ⟨⟨γ₀, c⟩, hγ₀, _, hmul⟩
    have hpair := h Y (linHomTest γ₀ m hm) (linHomTest_mem_tests γ₀ hγ₀ m hm)
    have heq : (fun p : Ctx.Carrier Y × Ctx.Carrier X ↦
        m p.1 (DFunLike.coe (F := IntegrableLinearMap C D) (η p.2) (γ p.1))) =
        fun p : Ctx.Carrier Y × Ctx.Carrier X ↦
          c * m p.1 (DFunLike.coe (F := IntegrableLinearMap C D) (η p.2) (γ₀ p.1)) := by
      funext p
      have hγ_eq : γ p.1 = c • γ₀ p.1 := (DFunLike.congr_fun hmul p.1).symm
      let ηp : IntegrableLinearMap C D := η p.2
      rw [hγ_eq, ηp.map_smul, (m p.1).map_smul]
      rfl
    rw [heq]; exact hpair.const_mul c
  · rw [linHomMeasurableCone_tests] at ht
    rcases ht with ⟨γ, _, m, hm, rfl⟩
    exact h Y γ m hm

end LinHomMeasurable

private abbrev toLin {Ctx : MeasurabilityBase.{u}} {C D : IntegrableCone Ctx}
    (f : linHomMeasurableCone C D) : IntegrableLinearMap C D := f

/-! ### 4. Argument Swapping Between Linear Maps and Paths -/

section LinPathSwap
variable {Ctx : MeasurabilityBase.{u}}

private theorem coneNorm_path_apply_le {C D : IntegrableCone Ctx} {X : Ctx.Obj}
    (f : IntegrableLinearMap C (pathIntegrableCone Ctx X D)) (x : C) (r : Ctx.Carrier X) :
    coneNorm (toIPath (f x) r) ≤ coneNorm f * coneNorm x :=
  ((toIPath (f x)).coneNorm_apply_le_pathNorm r).trans (f.coneNorm_apply_le x)

/-- Evaluation path `r ↦ η r x` in `D` induced by a measurable path `η` into
`linHomMeasurableCone C D` and an element `x : C`. -/
@[expose] noncomputable def linHomEvalPath {C D : IntegrableCone Ctx} {X : Ctx.Obj}
    (η : MeasurablePath (linHomMeasurableCone C D) X) (x : C) :
    MeasurablePath D.toMeasurableCone X where
  toFun r := DFunLike.coe (F := IntegrableLinearMap C D) (η r) x
  isMeasurablePath' := by
    refine isMeasurablePath_iff.mpr
      ⟨Order.isConeBounded_iff.mpr ⟨η.pathNorm * coneNorm x, ?_⟩, fun Y m hm ↦ ?_⟩
    · rintro _ ⟨r, rfl⟩
      exact ((toLin (η r)).coneNorm_apply_le x).trans
        (mul_le_mul_left (η.coneNorm_apply_le_pathNorm r) (coneNorm x))
    · exact (isMeasurablePath_linHom_iff.mp η.isMeasurablePath).2 Y
        (MeasurablePath.const C.toMeasurableCone Y x) m hm

/-- Unfolding identity for `MeasureTheory.linHomEvalPath`. -/
theorem linHomEvalPath_def {C D : IntegrableCone Ctx} {X : Ctx.Obj}
    (η : MeasurablePath (linHomMeasurableCone C D) X) (x : C) :
    (linHomEvalPath η x : Ctx.Carrier X → D) =
      fun r ↦ DFunLike.coe (F := IntegrableLinearMap C D) (η r) x := rfl

/-- Evaluation of `MeasureTheory.linHomEvalPath`. -/
@[simp] theorem linHomEvalPath_apply {C D : IntegrableCone Ctx} {X : Ctx.Obj}
    (η : MeasurablePath (linHomMeasurableCone C D) X) (x : C) (r : Ctx.Carrier X) :
    linHomEvalPath η x r =
      DFunLike.coe (F := IntegrableLinearMap C D) (η r) x := rfl

/-- Evaluation family `s ↦ linHomEvalPath η (γ s)` as a measurable path into
`pathMeasurableCone Ctx X D.toMeasurableCone`. -/
noncomputable def linHomEvalPathFamily {C D : IntegrableCone Ctx} {X Y : Ctx.Obj}
    (η : MeasurablePath (linHomMeasurableCone C D) X)
    (γ : MeasurablePath C.toMeasurableCone Y) :
    MeasurablePath (pathMeasurableCone Ctx X D.toMeasurableCone) Y where
  toFun s := linHomEvalPath η (γ s)
  isMeasurablePath' := by
    refine isMeasurablePath_iff.mpr
      ⟨Order.isConeBounded_iff.mpr ⟨η.pathNorm * γ.pathNorm, ?_⟩, fun Y' p hp ↦ ?_⟩
    · rintro _ ⟨s, rfl⟩
      change (linHomEvalPath η (γ s)).pathNorm ≤ η.pathNorm * γ.pathNorm
      refine MeasurablePath.pathNorm_le_of_forall fun r ↦ ?_
      exact ((toLin (η r)).coneNorm_apply_le (γ s)).trans
        (mul_le_mul (η.coneNorm_apply_le_pathNorm r) (γ.coneNorm_apply_le_pathNorm s)
          zero_le zero_le)
    · rw [pathMeasurableCone_tests] at hp
      rcases hp with ⟨φ, hφ, m, hm, rfl⟩
      let Z := Ctx.prod Y' Y
      let γZ : MeasurablePath C.toMeasurableCone Z :=
        γ.precomp (fun z ↦ (Ctx.prodEquiv Y' Y z).2)
          (measurable_snd.comp (Ctx.prodEquiv Y' Y).measurable)
      let mZ : Ctx.Carrier Z → Order.ConeDual D.toMeasurableCone :=
        fun z ↦ m (Ctx.prodEquiv Y' Y z).1
      have hmZ : mZ ∈ D.ms.tests Z :=
        D.ms.comp_mem hm (measurable_fst.comp (Ctx.prodEquiv Y' Y).measurable)
      have hpair := (isMeasurablePath_linHom_iff.mp η.isMeasurablePath).2 Z γZ mZ hmZ
      let g : Ctx.Carrier Y' × Ctx.Carrier Y → Ctx.Carrier Z × Ctx.Carrier X :=
        fun q ↦ ((Ctx.prodEquiv Y' Y).symm q, φ q.1)
      have hg : Measurable g :=
        (Ctx.prodEquiv Y' Y).symm.measurable.prodMk (hφ.comp measurable_fst)
      change Measurable fun q : Ctx.Carrier Y' × Ctx.Carrier Y ↦
        pathTest φ hφ m hm q.1 (linHomEvalPath η (γ q.2))
      have heq : (fun q : Ctx.Carrier Y' × Ctx.Carrier Y ↦
          pathTest φ hφ m hm q.1 (linHomEvalPath η (γ q.2))) =
          fun q ↦ mZ (g q).1 (toLin (η (g q).2) (γZ (g q).1)) := by
        funext q
        rw [pathTest_apply, linHomEvalPath_apply]
        dsimp only [g, mZ, γZ]
        rw [MeasurablePath.precomp_apply, (Ctx.prodEquiv Y' Y).apply_symm_apply]
      rw [heq]; exact hpair.comp hg

/-- Unfolding identity for `MeasureTheory.linHomEvalPathFamily`. -/
theorem linHomEvalPathFamily_def {C D : IntegrableCone Ctx} {X Y : Ctx.Obj}
    (η : MeasurablePath (linHomMeasurableCone C D) X)
    (γ : MeasurablePath C.toMeasurableCone Y) :
    (linHomEvalPathFamily η γ : Ctx.Carrier Y →
        pathMeasurableCone Ctx X D.toMeasurableCone) =
      fun s ↦ linHomEvalPath η (γ s) := by
  rfl

/-- Evaluation of `MeasureTheory.linHomEvalPathFamily`. -/
@[simp] theorem linHomEvalPathFamily_apply {C D : IntegrableCone Ctx} {X Y : Ctx.Obj}
    (η : MeasurablePath (linHomMeasurableCone C D) X)
    (γ : MeasurablePath C.toMeasurableCone Y) (s : Ctx.Carrier Y) :
    linHomEvalPathFamily η γ s = linHomEvalPath η (γ s) := by
  rfl

private noncomputable def linPathSwapToFun (C : IntegrableCone Ctx) (X : Ctx.Obj)
    (D : IntegrableCone Ctx) (f : IntegrableLinearMap C (pathIntegrableCone Ctx X D)) :
    MeasurablePath (linHomMeasurableCone C D) X where
  toFun r :=
    { toFun := fun x ↦ toIPath (f x) r
      map_add' := fun x y ↦
        congrArg (fun ξ : pathIntegrableCone Ctx X D ↦ toIPath ξ r) (f.map_add x y)
      map_smul' := fun a x ↦
        congrArg (fun ξ : pathIntegrableCone Ctx X D ↦ toIPath ξ r) (f.map_smul a x)
      omegaContinuous' := by
        rw [Order.isOmegaContinuous_iff_isLUB]
        intro u x hu hx
        have hf_mono : Monotone fun n ↦ toIPath (f (u n)) :=
          fun _ _ hmn ↦ f.monotone (hu hmn)
        have hflub : IsLUB (Set.range fun n ↦ toIPath (f (u n))) (toIPath (f x)) :=
          Order.isOmegaContinuous_iff_isLUB.mp f.omegaContinuous hu hx
        exact (MeasurablePath.isLUB_iff hf_mono).mp hflub r
      map_measurablePath' := fun Y γ hγ ↦ by
        let γ' : MeasurablePath C.toMeasurableCone Y := ⟨γ, hγ⟩
        have heq : (fun s ↦ toIPath (f (γ s)) r) = MeasurablePath.evalAt r (f.mapPath γ') :=
          funext fun s ↦ (MeasurablePath.evalAt_apply r (f.mapPath γ') s).symm
        change IsMeasurablePath D.toMeasurableCone Y fun s ↦ toIPath (f (γ s)) r
        rw [heq]; exact (MeasurablePath.evalAt r (f.mapPath γ')).isMeasurablePath
      map_coneIntegral' := fun Y β ν _ ↦ by
        have h1 : toIPath (f (C.coneIntegral β ν)) r =
            toIPath ((pathIntegrableCone Ctx X D).coneIntegral (f.mapPath β) ν) r :=
          congrArg (fun ξ : pathIntegrableCone Ctx X D ↦ toIPath ξ r) (f.map_coneIntegral β ν)
        have h2 := pathIntegrableCone_coneIntegral_apply Ctx X D
          ⟨f.mapPath β, (f.mapPath β).isMeasurablePath⟩ ν r
        refine h1.trans (h2.trans (congrArg (fun ξ ↦ D.coneIntegral ξ ν) ?_))
        exact MeasurablePath.ext fun s ↦ MeasurablePath.evalAt_apply r _ s }
  isMeasurablePath' := by
    refine isMeasurablePath_linHom_iff.mpr ?_
    refine ⟨Order.isConeBounded_iff.mpr ⟨coneNorm f, ?_⟩, fun Y γ m hm ↦ ?_⟩
    · rintro _ ⟨r, rfl⟩
      refine IntegrableLinearMap.coneNorm_le_of_forall_unitBall fun x hx ↦ ?_
      exact (coneNorm_path_apply_le f x r).trans
        ((mul_le_mul_of_nonneg_left (Order.mem_unitBall_iff.mp hx) zero_le).trans_eq (mul_one _))
    · let η_f : pathMeasurableCone Ctx Y (pathMeasurableCone Ctx X D.toMeasurableCone) :=
        ⟨f.mapPath γ, (f.mapPath γ).isMeasurablePath⟩
      have hmeas := measurable_pair_comp_prodEquiv_symm
        (pathFlattenHom D.toMeasurableCone Y X η_f) hm
      have heq : (fun p : Ctx.Carrier Y × Ctx.Carrier X ↦
          m p.1 (DFunLike.coe (F := MeasurablePath D.toMeasurableCone (Ctx.prod Y X))
            (pathFlattenHom D.toMeasurableCone Y X η_f) ((Ctx.prodEquiv Y X).symm p))) =
          fun p : Ctx.Carrier Y × Ctx.Carrier X ↦
            m p.1 (toIPath (f (γ p.1)) p.2) := by
        funext p
        rw [pathFlattenHom_apply D.toMeasurableCone Y X η_f ((Ctx.prodEquiv Y X).symm p),
          (Ctx.prodEquiv Y X).apply_symm_apply]
        rfl
      exact heq ▸ hmeas

private noncomputable def linPathSwapInvFun (C : IntegrableCone Ctx) (X : Ctx.Obj)
    (D : IntegrableCone Ctx) (η : MeasurablePath (linHomMeasurableCone C D) X) :
    IntegrableLinearMap C (pathIntegrableCone Ctx X D) where
  toFun x := linHomEvalPath η x
  map_add' x y := MeasurablePath.ext fun r ↦ by
    change toLin (η r) (x + y) = toLin (η r) x + toLin (η r) y
    exact (toLin (η r)).map_add x y
  map_smul' a x := MeasurablePath.ext fun r ↦ by
    change toLin (η r) (a • x) = a • toLin (η r) x
    exact (toLin (η r)).map_smul a x
  omegaContinuous' := by
    change Order.IsOmegaContinuous (linHomEvalPath η)
    rw [Order.isOmegaContinuous_iff_isLUB]
    intro u x hu hx
    have hu_mono : Monotone fun n ↦ linHomEvalPath η (u n) :=
      fun _ _ hmn r ↦ (toLin (η r)).monotone (hu hmn)
    refine (MeasurablePath.isLUB_iff hu_mono).mpr fun r ↦ ?_
    exact Order.isOmegaContinuous_iff_isLUB.mp (toLin (η r)).omegaContinuous hu hx
  map_measurablePath' Y γ hγ := by
    change IsMeasurablePath (pathMeasurableCone Ctx X D.toMeasurableCone) Y
      (fun s ↦ linHomEvalPath η (γ s))
    exact (linHomEvalPathFamily η ⟨γ, hγ⟩).isMeasurablePath
  map_coneIntegral' Y β ν _ := by
    refine MeasurablePath.ext fun r ↦ ?_
    have h1 : toLin (η r) (C.coneIntegral β ν) = D.coneIntegral ((toLin (η r)).mapPath β) ν :=
      (toLin (η r)).map_coneIntegral β ν
    have h2 := pathIntegrableCone_coneIntegral_apply Ctx X D (linHomEvalPathFamily η β) ν r
    refine h1.trans ((congrArg (fun ξ ↦ D.coneIntegral ξ ν) ?_).trans h2.symm)
    exact MeasurablePath.ext fun s ↦
      ((MeasurablePath.evalAt_apply r (linHomEvalPathFamily η β) s).trans
        (congrArg (fun ξ : MeasurablePath D.toMeasurableCone X ↦ ξ r)
          (linHomEvalPathFamily_apply η β s))).symm

private noncomputable def linPathSwapToHom (C : IntegrableCone Ctx) (X : Ctx.Obj)
    (D : IntegrableCone Ctx) :
    MeasurableConeHom (linHomMeasurableCone C (pathIntegrableCone Ctx X D))
      (pathMeasurableCone Ctx X (linHomMeasurableCone C D)) where
  toFun := linPathSwapToFun C X D
  map_add' _ _ := MeasurablePath.ext fun _ ↦ IntegrableLinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := MeasurablePath.ext fun _ ↦ IntegrableLinearMap.ext fun _ ↦ rfl
  omegaContinuous' := by
    change Order.IsOmegaContinuous (linPathSwapToFun C X D)
    rw [Order.isOmegaContinuous_iff_isLUB]
    intro u f hu hf
    have hu_mono : Monotone fun n ↦ linPathSwapToFun C X D (u n) :=
      fun _ _ hmn r x ↦ hu hmn x r
    refine (MeasurablePath.isLUB_iff hu_mono).mpr fun r ↦ ?_
    have hur_mono : Monotone fun n ↦ linPathSwapToFun C X D (u n) r :=
      fun _ _ hmn x ↦ hu hmn x r
    refine (IntegrableLinearMap.isLUB_iff hur_mono).mpr fun x ↦ ?_
    have hux_mono : Monotone fun n ↦ toIPath (toLin (u n) x) :=
      fun _ _ hmn ↦ hu hmn x
    exact (MeasurablePath.isLUB_iff hux_mono).mp
      ((IntegrableLinearMap.isLUB_iff hu).mp hf x) r
  coneNorm_le' f := by
    change (linPathSwapToFun C X D f).pathNorm ≤ coneNorm (toLin f)
    refine MeasurablePath.pathNorm_le_of_forall fun r ↦
      IntegrableLinearMap.coneNorm_le_of_forall_unitBall fun x hx ↦ ?_
    exact (coneNorm_path_apply_le (toLin f) x r).trans
      ((mul_le_mul_of_nonneg_left (Order.mem_unitBall_iff.mp hx) zero_le).trans_eq (mul_one _))
  map_measurablePath' Y Φ hΦ := by
    rw [isMeasurablePath_iff]
    refine ⟨Order.isConeBounded_iff.mpr ?_, fun Y' p hp ↦ ?_⟩
    · rcases Order.isConeBounded_iff.mp (isMeasurablePath_iff.mp hΦ).1 with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      rintro _ ⟨s, rfl⟩
      refine MeasurablePath.pathNorm_le_of_forall fun r ↦
        IntegrableLinearMap.coneNorm_le_of_forall_unitBall fun x hx ↦ ?_
      exact (coneNorm_path_apply_le (toLin (Φ s)) x r).trans
        ((mul_le_mul (hc _ ⟨s, rfl⟩) (Order.mem_unitBall_iff.mp hx) zero_le zero_le).trans_eq
          (mul_one c))
    · rw [pathMeasurableCone_tests] at hp
      rcases hp with ⟨φ, hφ, q, hq, rfl⟩
      rw [linHomMeasurableCone_tests] at hq
      rcases hq with ⟨γ, hγ, m, hm, rfl⟩
      let m' : Ctx.Carrier Y' → Order.ConeDual (pathIntegrableCone Ctx X D).toMeasurableCone :=
        pathTest φ hφ m hm
      have hm_test : m' ∈ (pathIntegrableCone Ctx X D).ms.tests Y' := by
        change pathTest φ hφ m hm ∈ (pathMeasurableCone Ctx X D.toMeasurableCone).ms.tests Y'
        rw [pathMeasurableCone_tests]; exact ⟨φ, hφ, m, hm, rfl⟩
      have hmeas := (isMeasurablePath_iff.mp hΦ).2 Y' (linHomTest γ m' hm_test)
        (linHomTest_mem_tests γ hγ m' hm_test)
      have heq : (fun p : Ctx.Carrier Y' × Ctx.Carrier Y ↦
          linHomTest γ m' hm_test p.1 (Φ p.2)) =
          fun p : Ctx.Carrier Y' × Ctx.Carrier Y ↦
            (pathTest φ hφ (linHomTest γ m hm) hq : Ctx.Carrier Y' →
              Order.ConeDual (pathMeasurableCone Ctx X (linHomMeasurableCone C D)))
              p.1 ((linPathSwapToFun C X D ∘ Φ) p.2) := by
        funext p
        have hL : linHomTest γ m' hm_test p.1 (Φ p.2) =
            m p.1 (toIPath (toLin (Φ p.2) (γ p.1)) (φ p.1)) :=
          (linHomTest_apply γ m' hm_test p.1 (Φ p.2)).trans
            (pathTest_apply φ hφ m hm p.1 (toIPath (toLin (Φ p.2) (γ p.1))))
        have hR : (pathTest φ hφ (linHomTest γ m hm) hq : Ctx.Carrier Y' →
            Order.ConeDual (pathMeasurableCone Ctx X (linHomMeasurableCone C D)))
            p.1 ((linPathSwapToFun C X D ∘ Φ) p.2) =
            m p.1 (toIPath (toLin (Φ p.2) (γ p.1)) (φ p.1)) :=
          (pathTest_apply φ hφ (linHomTest γ m hm) hq p.1 (linPathSwapToFun C X D (Φ p.2))).trans
            (linHomTest_apply γ m hm p.1 (linPathSwapToFun C X D (Φ p.2) (φ p.1)))
        exact hL.trans hR.symm
      exact heq ▸ hmeas

private noncomputable def linPathSwapInvHom (C : IntegrableCone Ctx) (X : Ctx.Obj)
    (D : IntegrableCone Ctx) :
    MeasurableConeHom (pathMeasurableCone Ctx X (linHomMeasurableCone C D))
      (linHomMeasurableCone C (pathIntegrableCone Ctx X D)) where
  toFun := linPathSwapInvFun C X D
  map_add' _ _ := IntegrableLinearMap.ext fun _ ↦ MeasurablePath.ext fun _ ↦ rfl
  map_smul' _ _ := IntegrableLinearMap.ext fun _ ↦ MeasurablePath.ext fun _ ↦ rfl
  omegaContinuous' := by
    change Order.IsOmegaContinuous (linPathSwapInvFun C X D)
    rw [Order.isOmegaContinuous_iff_isLUB]
    intro u η hu hη
    have hu_mono : Monotone fun n ↦ linPathSwapInvFun C X D (u n) :=
      fun _ _ hmn x r ↦ hu hmn r x
    refine (IntegrableLinearMap.isLUB_iff hu_mono).mpr fun x ↦ ?_
    have hux_mono : Monotone fun n ↦ toIPath (linPathSwapInvFun C X D (u n) x) :=
      fun _ _ hmn r ↦ hu hmn r x
    refine (MeasurablePath.isLUB_iff hux_mono).mpr fun r ↦ ?_
    have hur_mono : Monotone fun n ↦
        toLin ((u n : MeasurablePath (linHomMeasurableCone C D) X) r) :=
      fun _ _ hmn ↦ hu hmn r
    exact (IntegrableLinearMap.isLUB_iff hur_mono).mp
      ((MeasurablePath.isLUB_iff hu).mp hη r) x
  coneNorm_le' η := by
    let η' : MeasurablePath (linHomMeasurableCone C D) X := η
    change coneNorm (linPathSwapInvFun C X D η') ≤ η'.pathNorm
    refine IntegrableLinearMap.coneNorm_le_of_forall_unitBall fun x hx ↦ ?_
    change (linHomEvalPath η' x).pathNorm ≤ η'.pathNorm
    refine MeasurablePath.pathNorm_le_of_forall fun r ↦ ?_
    exact ((toLin (η' r)).coneNorm_apply_le x).trans
      ((mul_le_mul (η'.coneNorm_apply_le_pathNorm r)
        (Order.mem_unitBall_iff.mp hx) zero_le zero_le).trans_eq (mul_one _))
  map_measurablePath' Y Φ hΦ := by
    rw [isMeasurablePath_linHom_iff]
    refine ⟨Order.isConeBounded_iff.mpr ?_, fun Y' γ p hp ↦ ?_⟩
    · rcases Order.isConeBounded_iff.mp (isMeasurablePath_iff.mp hΦ).1 with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      rintro _ ⟨s, rfl⟩
      refine IntegrableLinearMap.coneNorm_le_of_forall_unitBall fun x hx ↦ ?_
      let Φs : MeasurablePath (linHomMeasurableCone C D) X := Φ s
      change (linHomEvalPath Φs x).pathNorm ≤ c
      refine MeasurablePath.pathNorm_le_of_forall fun r ↦ ?_
      exact ((toLin (Φs r)).coneNorm_apply_le x).trans
        (((mul_le_mul (Φs.coneNorm_apply_le_pathNorm r) (Order.mem_unitBall_iff.mp hx)
          zero_le zero_le).trans_eq (mul_one _)).trans (hc _ ⟨s, rfl⟩))
    · change p ∈ (pathMeasurableCone Ctx X D.toMeasurableCone).ms.tests Y' at hp
      rw [pathMeasurableCone_tests] at hp
      rcases hp with ⟨φ, hφ, m, hm, rfl⟩
      rcases unitScalePath γ with ⟨⟨γ₀, c⟩, hγ₀, _, hmul⟩
      let q := linHomTest γ₀ m hm
      have hq : q ∈ (linHomMeasurableCone C D).ms.tests Y' :=
        linHomTest_mem_tests γ₀ hγ₀ m hm
      have hpair := (isMeasurablePath_iff.mp hΦ).2 Y' (pathTest φ hφ q hq)
        (by rw [pathMeasurableCone_tests]; exact ⟨φ, hφ, q, hq, rfl⟩)
      have heq : (fun p' : Ctx.Carrier Y' × Ctx.Carrier Y ↦
          c * (pathTest φ hφ q hq : Ctx.Carrier Y' →
            Order.ConeDual (pathMeasurableCone Ctx X (linHomMeasurableCone C D)))
            p'.1 (Φ p'.2)) =
          fun p' : Ctx.Carrier Y' × Ctx.Carrier Y ↦
            (pathTest φ hφ m hm : Ctx.Carrier Y' →
              Order.ConeDual (pathIntegrableCone Ctx X D))
              p'.1 (linPathSwapInvFun C X D (Φ p'.2) (γ p'.1)) := by
        funext p'
        let Ψ : MeasurablePath (linHomMeasurableCone C D) X := Φ p'.2
        have hγ_eq : γ p'.1 = c • γ₀ p'.1 := (DFunLike.congr_fun hmul p'.1).symm
        have hL : pathTest φ hφ q hq p'.1 Ψ = m p'.1 (toLin (Ψ (φ p'.1)) (γ₀ p'.1)) :=
          (pathTest_apply φ hφ q hq p'.1 Ψ).trans (linHomTest_apply γ₀ m hm p'.1 (Ψ (φ p'.1)))
        have hR : pathTest φ hφ m hm p'.1 (linHomEvalPath Ψ (γ p'.1)) =
            m p'.1 (toLin (Ψ (φ p'.1)) (γ p'.1)) :=
          (pathTest_apply φ hφ m hm p'.1 (linHomEvalPath Ψ (γ p'.1))).trans
            (congrArg (m p'.1) (linHomEvalPath_apply Ψ (γ p'.1) (φ p'.1)))
        refine (congrArg (c * ·) hL).trans (Eq.trans ?_ hR.symm)
        rw [hγ_eq, IntegrableLinearMap.map_smul, (m p'.1).map_smul]
        rfl
      exact heq ▸ (hpair.const_mul c)

/-- Argument-swapping isomorphism
`linHomMeasurableCone C (pathIntegrableCone Ctx X D) ≅
pathMeasurableCone Ctx X (linHomMeasurableCone C D)` in `MeasurableCone Ctx`. -/
noncomputable def linPathSwapMeasurableIso (C : IntegrableCone Ctx) (X : Ctx.Obj)
    (D : IntegrableCone Ctx) :
    linHomMeasurableCone C (pathIntegrableCone Ctx X D) ≅
      pathMeasurableCone Ctx X (linHomMeasurableCone C D) where
  hom := linPathSwapToHom C X D
  inv := linPathSwapInvHom C X D
  hom_inv_id := MeasurableCone.hom_ext fun _ ↦ IntegrableLinearMap.ext fun _ ↦
    MeasurablePath.ext fun _ ↦ rfl
  inv_hom_id := MeasurableCone.hom_ext fun _ ↦ MeasurablePath.ext fun _ ↦
    IntegrableLinearMap.ext fun _ ↦ rfl

/-- Unfolding identity for `MeasureTheory.linPathSwapMeasurableIso`. -/
theorem linPathSwapMeasurableIso_def (C : IntegrableCone Ctx) (X : Ctx.Obj)
    (D : IntegrableCone Ctx) :
    (∀ (f : linHomMeasurableCone C (pathIntegrableCone Ctx X D))
        (r : Ctx.Carrier X) (x : C),
      DFunLike.coe (F := IntegrableLinearMap C D)
        (DFunLike.coe (F := MeasurablePath (linHomMeasurableCone C D) X)
          (DFunLike.coe (F := MeasurableConeHom
            (linHomMeasurableCone C (pathIntegrableCone Ctx X D))
            (pathMeasurableCone Ctx X (linHomMeasurableCone C D)))
            (linPathSwapMeasurableIso C X D).hom f) r) x =
        DFunLike.coe (F := MeasurablePath D.toMeasurableCone X)
          (DFunLike.coe (F := IntegrableLinearMap C (pathIntegrableCone Ctx X D)) f x) r) ∧
    (∀ (η : pathMeasurableCone Ctx X (linHomMeasurableCone C D))
        (x : C) (r : Ctx.Carrier X),
      DFunLike.coe (F := MeasurablePath D.toMeasurableCone X)
        (DFunLike.coe (F := IntegrableLinearMap C (pathIntegrableCone Ctx X D))
          (DFunLike.coe (F := MeasurableConeHom
            (pathMeasurableCone Ctx X (linHomMeasurableCone C D))
            (linHomMeasurableCone C (pathIntegrableCone Ctx X D)))
            (linPathSwapMeasurableIso C X D).inv η) x) r =
        DFunLike.coe (F := IntegrableLinearMap C D)
          (DFunLike.coe (F := MeasurablePath (linHomMeasurableCone C D) X) η r) x) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Evaluation of `(linPathSwapMeasurableIso C X D).hom`. -/
theorem linPathSwapMeasurableIso_hom_apply (C : IntegrableCone Ctx) (X : Ctx.Obj)
    (D : IntegrableCone Ctx)
    (f : linHomMeasurableCone C (pathIntegrableCone Ctx X D))
    (r : Ctx.Carrier X) (x : C) :
    DFunLike.coe (F := IntegrableLinearMap C D)
      (DFunLike.coe (F := MeasurablePath (linHomMeasurableCone C D) X)
        (DFunLike.coe (F := MeasurableConeHom
          (linHomMeasurableCone C (pathIntegrableCone Ctx X D))
          (pathMeasurableCone Ctx X (linHomMeasurableCone C D)))
          (linPathSwapMeasurableIso C X D).hom f) r) x =
      DFunLike.coe (F := MeasurablePath D.toMeasurableCone X)
        (DFunLike.coe (F := IntegrableLinearMap C (pathIntegrableCone Ctx X D)) f x) r := by
  rfl

/-- Evaluation of `(linPathSwapMeasurableIso C X D).inv`. -/
theorem linPathSwapMeasurableIso_inv_apply (C : IntegrableCone Ctx) (X : Ctx.Obj)
    (D : IntegrableCone Ctx)
    (η : pathMeasurableCone Ctx X (linHomMeasurableCone C D))
    (x : C) (r : Ctx.Carrier X) :
    DFunLike.coe (F := MeasurablePath D.toMeasurableCone X)
      (DFunLike.coe (F := IntegrableLinearMap C (pathIntegrableCone Ctx X D))
        (DFunLike.coe (F := MeasurableConeHom
          (pathMeasurableCone Ctx X (linHomMeasurableCone C D))
          (linHomMeasurableCone C (pathIntegrableCone Ctx X D)))
          (linPathSwapMeasurableIso C X D).inv η) x) r =
      DFunLike.coe (F := IntegrableLinearMap C D)
        (DFunLike.coe (F := MeasurablePath (linHomMeasurableCone C D) X) η r) x := by
  rfl

end LinPathSwap

/-! ### 5. Integrability of the Linear Hom Cone and `linPathSwapIntegrableIso` -/

section LinHomIntegrable
variable {Ctx : MeasurabilityBase.{u}}

private noncomputable def linHomIntegral {C D : IntegrableCone Ctx} {X : Ctx.Obj}
    (η : MeasurablePath (linHomMeasurableCone C D) X)
    (μ : Measure (Ctx.Carrier X)) [IsFiniteMeasure μ] :
    IntegrableLinearMap C D where
  toFun x := D.coneIntegral (linHomEvalPath η x) μ
  map_add' x y := by
    have hadd : linHomEvalPath η (x + y) =
        ⟨fun r ↦ linHomEvalPath η x r + linHomEvalPath η y r,
          (linHomEvalPath η x).isMeasurablePath.add (linHomEvalPath η y).isMeasurablePath⟩ :=
      MeasurablePath.ext fun r ↦ by
        change toLin (η r) (x + y) = toLin (η r) x + toLin (η r) y
        exact (toLin (η r)).map_add x y
    rw [hadd, D.coneIntegral_add]
  map_smul' a x := by
    have hsmul : linHomEvalPath η (a • x) =
        ⟨fun r ↦ a • linHomEvalPath η x r, (linHomEvalPath η x).isMeasurablePath.smul a⟩ :=
      MeasurablePath.ext fun r ↦ by
        change toLin (η r) (a • x) = a • toLin (η r) x
        exact (toLin (η r)).map_smul a x
    rw [hsmul, D.coneIntegral_smul]
  omegaContinuous' := by
    have hΦ : Order.IsOmegaContinuous (linHomEvalPath η) := by
      rw [Order.isOmegaContinuous_iff_isLUB]
      intro u x hu hx
      have hu_mono : Monotone fun n ↦ linHomEvalPath η (u n) :=
        fun _ _ hmn r ↦ (toLin (η r)).monotone (hu hmn)
      refine (MeasurablePath.isLUB_iff hu_mono).mpr fun r ↦ ?_
      exact Order.isOmegaContinuous_iff_isLUB.mp (toLin (η r)).omegaContinuous hu hx
    exact (isOmegaContinuous_coneIntegral_left D X μ).comp hΦ
  map_measurablePath' Y γ hγ := by
    let δ := linHomEvalPathFamily η ⟨γ, hγ⟩
    let κ := MeasurablePath.const (finiteMeasureMeasurableCone Ctx (Ctx.Carrier X)) Y
      (FiniteMeasureCone.of ⟨μ, inferInstance⟩)
    have heq : (fun s ↦ D.coneIntegral (linHomEvalPath η (γ s)) μ) =
        measurablePathConeIntegral D δ κ :=
      funext fun s ↦ (measurablePathConeIntegral_apply D δ κ s).symm
    change IsMeasurablePath D.toMeasurableCone Y fun s ↦
      D.coneIntegral (linHomEvalPath η (γ s)) μ
    rw [heq]; exact (measurablePathConeIntegral D δ κ).isMeasurablePath
  map_coneIntegral' Y β ν _ := by
    let η_path := linHomEvalPathFamily η β
    let κ := MeasurablePath.const (finiteMeasureMeasurableCone Ctx (Ctx.Carrier X)) Y
      (FiniteMeasureCone.of ⟨μ, inferInstance⟩)
    let η_swap : MeasurablePath (pathMeasurableCone Ctx Y D.toMeasurableCone) X :=
      toMHom (pathSwapIso D.toMeasurableCone Y X).hom η_path
    have hinner : (pathIntegrableCone Ctx Y D).coneIntegral η_swap μ =
        measurablePathConeIntegral D η_path κ := by
      refine MeasurablePath.ext fun s ↦ ?_
      rw [pathIntegrableCone_coneIntegral_apply Ctx Y D η_swap μ s,
        measurablePathConeIntegral_apply D η_path κ s]
      congr 1; refine MeasurablePath.ext fun r ↦ ?_
      rw [MeasurablePath.evalAt_apply, pathSwapIso_hom_apply D.toMeasurableCone Y X η_path r s]
    have hswap : (pathIntegrableCone Ctx X D).coneIntegral η_path ν =
        linHomEvalPath η (C.coneIntegral β ν) := by
      refine MeasurablePath.ext fun r ↦ ?_
      rw [pathIntegrableCone_coneIntegral_apply, linHomEvalPath_apply,
        (toLin (η r)).map_coneIntegral β ν]
      congr 1; refine MeasurablePath.ext fun s ↦ ?_
      exact (MeasurablePath.evalAt_apply r η_path s).trans
        (congrArg (fun ξ : MeasurablePath D.toMeasurableCone X ↦ ξ r)
          (linHomEvalPathFamily_apply η β s))
    change D.coneIntegral (linHomEvalPath η (C.coneIntegral β ν)) μ = D.coneIntegral _ ν
    rw [← hswap, coneIntegral_fubini_swap D Y X η_path ν μ, hinner]
    congr 1; exact MeasurablePath.ext fun s ↦ measurablePathConeIntegral_apply D η_path κ s

private theorem hasConeIntegral_linHom {C D : IntegrableCone Ctx} {X : Ctx.Obj}
    (η : MeasurablePath (linHomMeasurableCone C D) X)
    (μ : Measure (Ctx.Carrier X)) [IsFiniteMeasure μ] :
    HasConeIntegral (linHomMeasurableCone C D) η μ (linHomIntegral η μ) := by
  refine hasConeIntegral_iff.mpr fun p hp ↦ ?_
  change p ∈ (linHomMeasurableCone C D).ms.tests Ctx.zero at hp
  rw [linHomMeasurableCone_tests] at hp
  rcases hp with ⟨γ, _, m, hm, rfl⟩
  let fx := linHomEvalPath η (γ default)
  have h1 : (linHomTest γ m hm default (linHomIntegral η μ) : ℝ≥0∞) =
      (m default (D.coneIntegral fx μ) : ℝ≥0∞) := rfl
  exact h1.trans <| (D.test_coneIntegral fx μ hm).trans <|
    lintegral_congr fun r ↦ congrArg ((↑) : ℝ≥0 → ℝ≥0∞)
      ((congrArg (m default) (linHomEvalPath_apply η (γ default) r)).trans
        (linHomTest_apply γ m hm default (η r)).symm)

/-- For any two integrable cones `C` and `D`, `linHomMeasurableCone C D` is an integrable cone. -/
theorem isIntegrableCone_linHom (C D : IntegrableCone Ctx) :
    IsIntegrableCone (linHomMeasurableCone C D) :=
  isIntegrableCone_iff.mpr fun _ η μ _ ↦ ⟨linHomIntegral η μ, hasConeIntegral_linHom η μ⟩

/-- The integrable cone of linear morphisms between integrable cones `C` and `D` over `Ctx`. -/
@[expose] noncomputable def linHomIntegrableCone (C D : IntegrableCone Ctx) :
    IntegrableCone Ctx :=
  IntegrableCone.of (linHomMeasurableCone C D) (isIntegrableCone_linHom C D)

/-- Unfolding identity for `MeasureTheory.linHomIntegrableCone`. -/
theorem linHomIntegrableCone_def (C D : IntegrableCone Ctx) :
    linHomIntegrableCone C D =
      IntegrableCone.of (linHomMeasurableCone C D) (isIntegrableCone_linHom C D) := by
  rfl

/-- The underlying type of `MeasureTheory.linHomIntegrableCone C D` is
`MeasureTheory.IntegrableLinearMap C D`. -/
@[simp] theorem linHomIntegrableCone_carrier (C D : IntegrableCone Ctx) :
    (linHomIntegrableCone C D : Type u) = IntegrableLinearMap C D := rfl

/-- The underlying measurable cone of `MeasureTheory.linHomIntegrableCone C D` is
`MeasureTheory.linHomMeasurableCone C D`. -/
@[simp] theorem linHomIntegrableCone_toMeasurableCone (C D : IntegrableCone Ctx) :
    (linHomIntegrableCone C D).toMeasurableCone = linHomMeasurableCone C D := rfl

/-- Pointwise formula for cone integration in `MeasureTheory.linHomIntegrableCone C D`. -/
@[simp] theorem linHomIntegrableCone_coneIntegral_apply (C D : IntegrableCone Ctx) {X : Ctx.Obj}
    (η : MeasurablePath (linHomMeasurableCone C D) X)
    (μ : Measure (Ctx.Carrier X)) [IsFiniteMeasure μ] (x : C) :
    DFunLike.coe (F := IntegrableLinearMap C D)
        ((linHomIntegrableCone C D).coneIntegral η μ) x =
      D.coneIntegral (linHomEvalPath η x) μ := by
  rw [(linHomIntegrableCone C D).coneIntegral_eq_of_hasConeIntegral
    (hasConeIntegral_linHom η μ)]
  rfl

/-- Pointwise formula for cone integration in `MeasureTheory.linHomIntegrableCone C D`, stated
for a path typed on `(linHomIntegrableCone C D).toMeasurableCone`. -/
theorem linHomIntegrableCone_coneIntegral_coe_apply (C D : IntegrableCone Ctx) {X : Ctx.Obj}
    (η : MeasurablePath (linHomIntegrableCone C D).toMeasurableCone X)
    (μ : Measure (Ctx.Carrier X)) [IsFiniteMeasure μ] (x : C) :
    DFunLike.coe (F := IntegrableLinearMap C D)
        ((linHomIntegrableCone C D).coneIntegral η μ) x =
      D.coneIntegral (linHomEvalPath ⟨η, η.isMeasurablePath⟩ x) μ :=
  linHomIntegrableCone_coneIntegral_apply C D ⟨η, η.isMeasurablePath⟩ μ x

private theorem pathConeIntegral_coe (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj)
    (B : IntegrableCone Ctx) {Y : Ctx.Obj}
    (η : MeasurablePath (pathIntegrableCone Ctx X B).toMeasurableCone Y)
    (ν : Measure (Ctx.Carrier Y)) [IsFiniteMeasure ν] (r : Ctx.Carrier X) :
    toIPath ((pathIntegrableCone Ctx X B).coneIntegral η ν) r =
      B.coneIntegral (MeasurablePath.evalAt r ⟨η, η.isMeasurablePath⟩) ν :=
  pathIntegrableCone_coneIntegral_apply Ctx X B ⟨η, η.isMeasurablePath⟩ ν r

/-- Argument-swapping isomorphism
`linHomIntegrableCone C (pathIntegrableCone Ctx X D) ≅
pathIntegrableCone Ctx X (linHomIntegrableCone C D)` in `IntegrableCone Ctx`. -/
noncomputable def linPathSwapIntegrableIso (C : IntegrableCone Ctx) (X : Ctx.Obj)
    (D : IntegrableCone Ctx) :
    linHomIntegrableCone C (pathIntegrableCone Ctx X D) ≅
      pathIntegrableCone Ctx X (linHomIntegrableCone C D) where
  hom :=
    { toMeasurableConeHom := (linPathSwapMeasurableIso C X D).hom
      map_coneIntegral' := fun Y η μ _ ↦ by
        refine MeasurablePath.ext fun r ↦ IntegrableLinearMap.ext fun x ↦ ?_
        let c0 : linHomMeasurableCone C (pathIntegrableCone Ctx X D) :=
          (linHomIntegrableCone C (pathIntegrableCone Ctx X D)).coneIntegral η μ
        let η' : MeasurablePath
            (pathIntegrableCone Ctx X (linHomIntegrableCone C D)).toMeasurableCone Y :=
          (toMHom (linPathSwapMeasurableIso C X D).hom).mapPath η
        have hL := (linPathSwapMeasurableIso_hom_apply C X D c0 r x).trans <|
          (congrArg (fun γ : pathIntegrableCone Ctx X D ↦ toIPath γ r)
            (linHomIntegrableCone_coneIntegral_coe_apply C (pathIntegrableCone Ctx X D) η μ x)
          ).trans (pathConeIntegral_coe Ctx X D _ μ r)
        have hR := (congrArg (fun g : linHomIntegrableCone C D ↦
              DFunLike.coe (F := IntegrableLinearMap C D) g x)
            (pathConeIntegral_coe Ctx X (linHomIntegrableCone C D) η' μ r)
          ).trans (linHomIntegrableCone_coneIntegral_coe_apply C D _ μ x)
        refine hL.trans ((congrArg (fun γ ↦ D.coneIntegral γ μ) ?_).trans hR.symm)
        exact MeasurablePath.ext fun s ↦
          (MeasurablePath.evalAt_apply r _ s).trans <|
            (linPathSwapMeasurableIso_hom_apply C X D (η s) r x).symm.trans
              (congrArg (fun g : linHomMeasurableCone C D ↦
                DFunLike.coe (F := IntegrableLinearMap C D) g x)
                (MeasurablePath.evalAt_apply r ⟨η', η'.isMeasurablePath⟩ s).symm) }
  inv :=
    { toMeasurableConeHom := (linPathSwapMeasurableIso C X D).inv
      map_coneIntegral' := fun Y η μ _ ↦ by
        refine IntegrableLinearMap.ext fun x ↦ MeasurablePath.ext fun r ↦ ?_
        let c0 : pathMeasurableCone Ctx X (linHomMeasurableCone C D) :=
          (pathIntegrableCone Ctx X (linHomIntegrableCone C D)).coneIntegral η μ
        let η' : MeasurablePath
            (linHomIntegrableCone C (pathIntegrableCone Ctx X D)).toMeasurableCone Y :=
          (toMHom (linPathSwapMeasurableIso C X D).inv).mapPath η
        have hL := (linPathSwapMeasurableIso_inv_apply C X D c0 x r).trans <|
          (congrArg (fun g : linHomIntegrableCone C D ↦
              DFunLike.coe (F := IntegrableLinearMap C D) g x)
            (pathConeIntegral_coe Ctx X (linHomIntegrableCone C D) η μ r)
          ).trans (linHomIntegrableCone_coneIntegral_coe_apply C D _ μ x)
        have hR := (congrArg (fun γ : pathIntegrableCone Ctx X D ↦ toIPath γ r)
            (linHomIntegrableCone_coneIntegral_coe_apply C (pathIntegrableCone Ctx X D) η' μ x)
          ).trans (pathConeIntegral_coe Ctx X D _ μ r)
        refine hL.trans ((congrArg (fun γ ↦ D.coneIntegral γ μ) ?_).trans hR.symm)
        let ψ : MeasurablePath (pathMeasurableCone Ctx X D.toMeasurableCone) Y :=
          ⟨linHomEvalPath ⟨η', η'.isMeasurablePath⟩ x,
            (linHomEvalPath ⟨η', η'.isMeasurablePath⟩ x).isMeasurablePath⟩
        exact MeasurablePath.ext fun s ↦
          (congrArg (fun g : linHomMeasurableCone C D ↦
            DFunLike.coe (F := IntegrableLinearMap C D) g x)
            (MeasurablePath.evalAt_apply r ⟨η, η.isMeasurablePath⟩ s)).trans <|
            (linPathSwapMeasurableIso_inv_apply C X D (η s) x r).symm.trans
              (MeasurablePath.evalAt_apply r ψ s).symm }
  hom_inv_id := IntegrableCone.hom_ext fun f ↦ IntegrableLinearMap.ext fun x ↦
    MeasurablePath.ext fun r ↦
      (linPathSwapMeasurableIso_inv_apply C X D
        (toMHom (linPathSwapMeasurableIso C X D).hom f) x r).trans
        (linPathSwapMeasurableIso_hom_apply C X D f r x)
  inv_hom_id := IntegrableCone.hom_ext fun η ↦ MeasurablePath.ext fun r ↦
    IntegrableLinearMap.ext fun x ↦
      (linPathSwapMeasurableIso_hom_apply C X D
        (toMHom (linPathSwapMeasurableIso C X D).inv η) r x).trans
        (linPathSwapMeasurableIso_inv_apply C X D η x r)

/-- Unfolding identity for `MeasureTheory.linPathSwapIntegrableIso`. -/
theorem linPathSwapIntegrableIso_def (C : IntegrableCone Ctx) (X : Ctx.Obj)
    (D : IntegrableCone Ctx) :
    (linPathSwapIntegrableIso C X D).hom.toMeasurableConeHom =
        (linPathSwapMeasurableIso C X D).hom ∧
      (linPathSwapIntegrableIso C X D).inv.toMeasurableConeHom =
        (linPathSwapMeasurableIso C X D).inv := by
  exact ⟨rfl, rfl⟩

/-- Evaluation of `(linPathSwapIntegrableIso C X D).hom`. -/
theorem linPathSwapIntegrableIso_hom_apply (C : IntegrableCone Ctx) (X : Ctx.Obj)
    (D : IntegrableCone Ctx)
    (f : linHomIntegrableCone C (pathIntegrableCone Ctx X D))
    (r : Ctx.Carrier X) (x : C) :
    DFunLike.coe (F := IntegrableLinearMap C D)
      (DFunLike.coe (F := MeasurablePath (linHomMeasurableCone C D) X)
        (DFunLike.coe (F := IntegrableConeHom
          (linHomIntegrableCone C (pathIntegrableCone Ctx X D))
          (pathIntegrableCone Ctx X (linHomIntegrableCone C D)))
          (linPathSwapIntegrableIso C X D).hom f) r) x =
      DFunLike.coe (F := MeasurablePath D.toMeasurableCone X)
        (DFunLike.coe (F := IntegrableLinearMap C (pathIntegrableCone Ctx X D)) f x) r := by
  rfl

/-- Evaluation of `(linPathSwapIntegrableIso C X D).inv`. -/
theorem linPathSwapIntegrableIso_inv_apply (C : IntegrableCone Ctx) (X : Ctx.Obj)
    (D : IntegrableCone Ctx)
    (η : pathIntegrableCone Ctx X (linHomIntegrableCone C D))
    (x : C) (r : Ctx.Carrier X) :
    DFunLike.coe (F := MeasurablePath D.toMeasurableCone X)
      (DFunLike.coe (F := IntegrableLinearMap C (pathIntegrableCone Ctx X D))
        (DFunLike.coe (F := IntegrableConeHom
          (pathIntegrableCone Ctx X (linHomIntegrableCone C D))
          (linHomIntegrableCone C (pathIntegrableCone Ctx X D)))
          (linPathSwapIntegrableIso C X D).inv η) x) r =
      DFunLike.coe (F := IntegrableLinearMap C D)
        (DFunLike.coe (F := MeasurablePath (linHomMeasurableCone C D) X) η r) x := by
  rfl

end LinHomIntegrable

end MeasureTheory
