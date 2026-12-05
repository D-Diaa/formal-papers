module

public import PaperLib.Algebra.VectorLattice.Band
public import PaperLib.Analysis.Normed.BanachLattice.OrderedCone
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Order-Bounded Linear Operators, Riesz–Kantorovich Theorem, and Nakano Carrier Theorem

This module develops the order-theoretic structure of order-bounded and order-continuous linear
operators between real Riesz spaces:

1. **Order-bounded maps and operators**: `IsOrderBounded` (`∀ a b, BddBelow (f '' Icc a b) ∧
   BddAbove (f '' Icc a b)`), closure under monotonicity and vector-space operations, and
   `RealOrderBoundedLinearMap E F` (`E →ₗb[ℝ] F`) with its cone partial order and ordered vector
   space structure.
2. **Riesz–Kantorovich theorem**: for any real Riesz space `E` and Dedekind complete real Riesz
   space `F`, `RealOrderBoundedLinearMap.rkPosPart` constructs the positive part `T⁺` via
   `u ↦ sSup {T y | 0 ≤ y ≤ u}` on the positive cone and equips `E →ₗb[ℝ] F` with a complete
   vector-lattice (`Lattice`) structure with explicit `⊔`, `⊓`, and `|·|` formulas on `E_+`.
3. **Order-continuous linear operators**: `IsOrderContinuous` (preservation of downward-directed
   infima at `0`) and `RealOrderContinuousLinearMap E F` (`E →ₗn[ℝ] F`), closed under `0`, `+`, `-`,
   `c • ·`, `|·|`, `⊔`, `⊓`, and order domination, together with preservation of directed
   suprema/infima and order-limit convergence.
4. **Nakano carrier theorem**: for positive order-bounded functionals `T, S : E →ₗb[ℝ] ℝ`, the
   null ideal `nullIdeal T = {x | |T| |x| = 0}` is a Riesz ideal (and a band when `T` is
   order-continuous), its disjoint complement `carrier T = (nullIdeal T)^d` is a band, and
   `T ⊥ S ↔ carrier T ≤ nullIdeal S ↔ carrier S ≤ nullIdeal T ↔ Disjoint (carrier T) (carrier S)`.

## Main declarations

- `IsOrderBounded`, `isOrderBounded_def`, `isOrderBounded_iff`,
  `IsOrderBounded.image_Icc_subset_Icc_of_monotone`, `IsOrderBounded.of_monotone`,
  `IsOrderBounded.of_isPositiveLinearMap`, `IsOrderBounded.bddBelow_Icc_zero`,
  `IsOrderBounded.bddAbove_Icc_zero`, `IsOrderBounded.of_le_of_le`, `IsOrderBounded.zero`,
  `IsOrderBounded.add`, `IsOrderBounded.neg`, `IsOrderBounded.sub`, `IsOrderBounded.smul`
- `RealOrderBoundedLinearMap`, `RealOrderBoundedLinearMap.ext`,
  `RealOrderBoundedLinearMap.isOrderBounded`, `RealOrderBoundedLinearMap.instAddCommGroup`,
  `RealOrderBoundedLinearMap.instModule`, `RealOrderBoundedLinearMap.instPartialOrder`,
  `RealOrderBoundedLinearMap.le_def`, `RealOrderBoundedLinearMap.le_iff`,
  `RealOrderBoundedLinearMap.nonneg_iff`, `RealOrderBoundedLinearMap.instIsOrderedAddMonoid`,
  `RealOrderBoundedLinearMap.instPosSMulMono`
- `RealOrderBoundedLinearMap.rkPosSet`, `RealOrderBoundedLinearMap.rkPosCone`,
  `RealOrderBoundedLinearMap.rkPosPart`, `RealOrderBoundedLinearMap.rkPosPart_apply_of_nonneg`,
  `RealOrderBoundedLinearMap.rkPosPart_nonneg`, `RealOrderBoundedLinearMap.le_rkPosPart`,
  `RealOrderBoundedLinearMap.rkPosPart_le_iff`, `RealOrderBoundedLinearMap.instLattice`,
  `RealOrderBoundedLinearMap.sup_apply_of_nonneg`, `RealOrderBoundedLinearMap.inf_apply_of_nonneg`,
  `RealOrderBoundedLinearMap.abs_apply_of_nonneg`,
  `RealOrderBoundedLinearMap.abs_apply_eq_sSup_of_nonneg`
- `IsOrderContinuous`, `isOrderContinuous_def`, `isOrderContinuous_iff`,
  `IsOrderContinuous.of_nonneg_of_le`, `IsOrderContinuous.map_isGLB_of_directedOn`,
  `IsOrderContinuous.map_isLUB_of_directedOn`, `RealOrderContinuousLinearMap`,
  `RealOrderContinuousLinearMap.instAddCommGroup`, `RealOrderContinuousLinearMap.instModule`,
  `RealOrderContinuousLinearMap.instLattice`, `RealOrderContinuousLinearMap.exists_pos_decomp`,
  `RealOrderContinuousLinearMap.order_tendsto_of_isLUB`
- `RealOrderBoundedLinearMap.nullIdeal`, `RealOrderBoundedLinearMap.isOrderIdeal_nullIdeal`,
  `RealOrderBoundedLinearMap.isBand_nullIdeal`, `RealOrderBoundedLinearMap.carrier`,
  `RealOrderBoundedLinearMap.isBand_carrier`, `RealOrderBoundedLinearMap.nakano_carrier_tfae`,
  `RealOrderBoundedLinearMap.nakano_carrier_inf_eq_zero_tfae`
- `not_isOrderBounded_snd_realLexProd`, `RealOrderBoundedLinearMap.projFinTwo`,
  `RealOrderBoundedLinearMap.isOrderContinuous_projFinTwo`,
  `RealOrderBoundedLinearMap.disjoint_projFinTwo`,
  `RealOrderBoundedLinearMap.rkPosPart_projFinTwo_sub`
-/

@[expose] public section

open Set

/-! ### Section 1: Order-Bounded Maps and `RealOrderBoundedLinearMap` -/

section IsOrderBounded

/-- A map `f : E → F` between preordered types is *order-bounded* if it maps every order interval
`Set.Icc a b` to an order-bounded subset of `F`. -/
def IsOrderBounded {E F : Type*} [Preorder E] [Preorder F] (f : E → F) : Prop :=
  ∀ a b : E, BddBelow (f '' Set.Icc a b) ∧ BddAbove (f '' Set.Icc a b)

/-- Definitional expansion of `IsOrderBounded`. -/
theorem isOrderBounded_def {E F : Type*} [Preorder E] [Preorder F] (f : E → F) :
    IsOrderBounded f = ∀ a b : E, BddBelow (f '' Set.Icc a b) ∧ BddAbove (f '' Set.Icc a b) := rfl

/-- Characterization of `IsOrderBounded f`. -/
@[simp, grind =]
theorem isOrderBounded_iff {E F : Type*} [Preorder E] [Preorder F] {f : E → F} :
    IsOrderBounded f ↔ ∀ a b : E, BddBelow (f '' Set.Icc a b) ∧ BddAbove (f '' Set.Icc a b) :=
  Iff.rfl

theorem IsOrderBounded.bddBelow_Icc {E F : Type*} [Preorder E] [Preorder F] {f : E → F}
    (hf : IsOrderBounded f) (a b : E) : BddBelow (f '' Set.Icc a b) := (hf a b).1

theorem IsOrderBounded.bddAbove_Icc {E F : Type*} [Preorder E] [Preorder F] {f : E → F}
    (hf : IsOrderBounded f) (a b : E) : BddAbove (f '' Set.Icc a b) := (hf a b).2

theorem IsOrderBounded.bddBelow_Icc_zero {E F : Type*} [Preorder E] [Zero E] [Preorder F]
    {f : E → F} (hf : IsOrderBounded f) (u : E) : BddBelow (f '' Set.Icc 0 u) := (hf 0 u).1

theorem IsOrderBounded.bddAbove_Icc_zero {E F : Type*} [Preorder E] [Zero E] [Preorder F]
    {f : E → F} (hf : IsOrderBounded f) (u : E) : BddAbove (f '' Set.Icc 0 u) := (hf 0 u).2

/-- A monotone map sends `Set.Icc a b` into `Set.Icc (f a) (f b)`. -/
theorem IsOrderBounded.image_Icc_subset_Icc_of_monotone {E F : Type*} [Preorder E] [Preorder F]
    {f : E → F} (hf : Monotone f) (a b : E) : f '' Set.Icc a b ⊆ Set.Icc (f a) (f b) := by
  rintro _ ⟨x, hx, rfl⟩; exact ⟨hf hx.1, hf hx.2⟩

/-- Every monotone map between preordered types is order-bounded. -/
theorem IsOrderBounded.of_monotone {E F : Type*} [Preorder E] [Preorder F] {f : E → F}
    (hf : Monotone f) : IsOrderBounded f := fun a b ↦
  ⟨⟨f a, fun _ hx ↦ (IsOrderBounded.image_Icc_subset_Icc_of_monotone hf a b hx).1⟩,
    ⟨f b, fun _ hx ↦ (IsOrderBounded.image_Icc_subset_Icc_of_monotone hf a b hx).2⟩⟩

/-- Every positive linear map between ordered real vector spaces is order-bounded. -/
theorem IsOrderBounded.of_isPositiveLinearMap {E F : Type*} [AddCommGroup E] [Preorder E]
    [IsOrderedAddMonoid E] [Module ℝ E] [AddCommGroup F] [Preorder F] [IsOrderedAddMonoid F]
    [Module ℝ F] {T : E →ₗ[ℝ] F} (hT : IsPositiveLinearMap T) : IsOrderBounded T :=
  IsOrderBounded.of_monotone hT.monotone

/-- Order-boundedness is inherited by functions sandwiched between two order-bounded maps. -/
theorem IsOrderBounded.of_le_of_le {E F : Type*} [Preorder E] [Preorder F] {f g h : E → F}
    (hg : IsOrderBounded g) (hh : IsOrderBounded h) (hgf : ∀ x, g x ≤ f x)
    (hfh : ∀ x, f x ≤ h x) : IsOrderBounded f := fun a b ↦ by
  obtain ⟨lg, hlg⟩ := (hg a b).1
  obtain ⟨uh, huh⟩ := (hh a b).2
  exact ⟨⟨lg, by rintro _ ⟨x, hx, rfl⟩; exact (hlg ⟨x, hx, rfl⟩).trans (hgf x)⟩,
    ⟨uh, by rintro _ ⟨x, hx, rfl⟩; exact (hfh x).trans (huh ⟨x, hx, rfl⟩)⟩⟩

theorem IsOrderBounded.zero (E F : Type*) [Preorder E] [Zero F] [Preorder F] :
    IsOrderBounded (0 : E → F) := fun _ _ ↦
  ⟨⟨0, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩, ⟨0, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩⟩

theorem IsOrderBounded.add {E F : Type*} [Preorder E] [AddCommGroup F] [Preorder F]
    [IsOrderedAddMonoid F] {f g : E → F} (hf : IsOrderBounded f) (hg : IsOrderBounded g) :
    IsOrderBounded (f + g) := fun a b ↦ by
  obtain ⟨⟨lf, hlf⟩, ⟨uf, huf⟩⟩ := hf a b
  obtain ⟨⟨lg, hlg⟩, ⟨ug, hug⟩⟩ := hg a b
  exact ⟨⟨lf + lg, by
      rintro _ ⟨x, hx, rfl⟩
      exact add_le_add (hlf ⟨x, hx, rfl⟩) (hlg ⟨x, hx, rfl⟩)⟩,
    ⟨uf + ug, by
      rintro _ ⟨x, hx, rfl⟩
      exact add_le_add (huf ⟨x, hx, rfl⟩) (hug ⟨x, hx, rfl⟩)⟩⟩

theorem IsOrderBounded.neg {E F : Type*} [Preorder E] [AddCommGroup F] [PartialOrder F]
    [IsOrderedAddMonoid F] {f : E → F} (hf : IsOrderBounded f) : IsOrderBounded (-f) := fun a b ↦ by
  obtain ⟨⟨lf, hlf⟩, ⟨uf, huf⟩⟩ := hf a b
  exact ⟨⟨-uf, by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (huf ⟨x, hx, rfl⟩)⟩,
    ⟨-lf, by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (hlf ⟨x, hx, rfl⟩)⟩⟩

theorem IsOrderBounded.sub {E F : Type*} [Preorder E] [AddCommGroup F] [PartialOrder F]
    [IsOrderedAddMonoid F] {f g : E → F} (hf : IsOrderBounded f) (hg : IsOrderBounded g) :
    IsOrderBounded (f - g) := sub_eq_add_neg f g ▸ hf.add hg.neg

theorem IsOrderBounded.smul_of_nonneg {E F : Type*} [Preorder E] [AddCommGroup F]
    [Preorder F] [Module ℝ F] [PosSMulMono ℝ F] {c : ℝ} (hc : 0 ≤ c)
    {f : E → F} (hf : IsOrderBounded f) : IsOrderBounded (c • f) := fun a b ↦ by
  obtain ⟨⟨lf, hlf⟩, ⟨uf, huf⟩⟩ := hf a b
  exact ⟨⟨c • lf, by
      rintro _ ⟨x, hx, rfl⟩
      exact smul_le_smul_of_nonneg_left (hlf ⟨x, hx, rfl⟩) hc⟩,
    ⟨c • uf, by
      rintro _ ⟨x, hx, rfl⟩
      exact smul_le_smul_of_nonneg_left (huf ⟨x, hx, rfl⟩) hc⟩⟩

theorem IsOrderBounded.smul {E F : Type*} [Preorder E] [AddCommGroup F] [PartialOrder F]
    [IsOrderedAddMonoid F] [Module ℝ F] [PosSMulMono ℝ F] (c : ℝ) {f : E → F}
    (hf : IsOrderBounded f) : IsOrderBounded (c • f) := by
  rcases le_total 0 c with hc | hc
  · exact hf.smul_of_nonneg hc
  · have heq : c • f = -((-c) • f) := by ext x; simp [neg_smul]
    rw [heq]; exact (hf.smul_of_nonneg (neg_nonneg.mpr hc)).neg

end IsOrderBounded

/-- An order-bounded `ℝ`-linear map between partially ordered real vector spaces. -/
structure RealOrderBoundedLinearMap (E F : Type*) [AddCommGroup E] [PartialOrder E] [Module ℝ E]
    [AddCommGroup F] [PartialOrder F] [Module ℝ F] extends E →ₗ[ℝ] F where
  isOrderBounded' : IsOrderBounded toFun

/-- Scoped notation `E →ₗb[ℝ] F` for `RealOrderBoundedLinearMap E F`. -/
scoped[RealOrderBoundedLinearMap] notation:25 E " →ₗb[ℝ] " F => RealOrderBoundedLinearMap E F

open scoped RealOrderBoundedLinearMap

namespace RealOrderBoundedLinearMap

section Basic

variable {E F : Type*} [AddCommGroup E] [PartialOrder E] [Module ℝ E]
  [AddCommGroup F] [PartialOrder F] [Module ℝ F]

instance : FunLike (E →ₗb[ℝ] F) E F where
  coe T := T.toFun
  coe_injective T S h := by cases T; cases S; congr; exact DFunLike.coe_injective h

instance : LinearMapClass (E →ₗb[ℝ] F) ℝ E F where
  map_add T := T.map_add'
  map_smulₛₗ T := T.map_smul'

@[ext] theorem ext {T S : E →ₗb[ℝ] F} (h : ∀ x, T x = S x) : T = S := DFunLike.ext T S h

@[simp] theorem coe_mk (T : E →ₗ[ℝ] F) (hT : IsOrderBounded T) :
    ((⟨T, hT⟩ : E →ₗb[ℝ] F) : E → F) = T := rfl

@[simp] theorem toLinearMap_apply (T : E →ₗb[ℝ] F) (x : E) : T.toLinearMap x = T x := rfl

theorem toLinearMap_injective : Function.Injective (toLinearMap : (E →ₗb[ℝ] F) → E →ₗ[ℝ] F) :=
  fun _ _ h ↦ ext fun x ↦ LinearMap.congr_fun h x

/-- Every `T : E →ₗb[ℝ] F` is order-bounded as a map `E → F`. -/
theorem isOrderBounded (T : E →ₗb[ℝ] F) : IsOrderBounded T := T.isOrderBounded'

/-- Reinterpret a positive linear map as an order-bounded linear map. -/
def ofIsPositiveLinearMap {E' F' : Type*} [AddCommGroup E'] [PartialOrder E']
    [IsOrderedAddMonoid E'] [Module ℝ E'] [AddCommGroup F'] [PartialOrder F']
    [IsOrderedAddMonoid F'] [Module ℝ F']
    (T : E' →ₗ[ℝ] F') (hT : IsPositiveLinearMap T) : E' →ₗb[ℝ] F' :=
  ⟨T, IsOrderBounded.of_isPositiveLinearMap hT⟩

end Basic

section VectorSpace

variable {E F : Type*} [AddCommGroup E] [PartialOrder E] [Module ℝ E]
  [AddCommGroup F] [PartialOrder F] [IsOrderedAddMonoid F] [Module ℝ F] [PosSMulMono ℝ F]

instance instAddCommGroup : AddCommGroup (E →ₗb[ℝ] F) :=
  let _ : Zero (E →ₗb[ℝ] F) := ⟨⟨0, IsOrderBounded.zero E F⟩⟩
  let _ : Add (E →ₗb[ℝ] F) :=
    ⟨fun T S ↦ ⟨T.toLinearMap + S.toLinearMap, T.isOrderBounded.add S.isOrderBounded⟩⟩
  let _ : Neg (E →ₗb[ℝ] F) := ⟨fun T ↦ ⟨-T.toLinearMap, T.isOrderBounded.neg⟩⟩
  let _ : Sub (E →ₗb[ℝ] F) :=
    ⟨fun T S ↦ ⟨T.toLinearMap - S.toLinearMap, T.isOrderBounded.sub S.isOrderBounded⟩⟩
  let _ : SMul ℕ (E →ₗb[ℝ] F) := ⟨fun n T ↦ ⟨n • T.toLinearMap,
    by simpa [Nat.cast_smul_eq_nsmul ℝ n] using T.isOrderBounded.smul (n : ℝ)⟩⟩
  let _ : SMul ℤ (E →ₗb[ℝ] F) := ⟨fun z T ↦ ⟨z • T.toLinearMap,
    by simpa [Int.cast_smul_eq_zsmul ℝ z] using T.isOrderBounded.smul (z : ℝ)⟩⟩
  toLinearMap_injective.addCommGroup toLinearMap rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule : Module ℝ (E →ₗb[ℝ] F) :=
  let _ : SMul ℝ (E →ₗb[ℝ] F) := ⟨fun c T ↦ ⟨c • T.toLinearMap, T.isOrderBounded.smul c⟩⟩
  toLinearMap_injective.module ℝ
    { toFun := toLinearMap, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

@[simp] theorem zero_apply (x : E) : (0 : E →ₗb[ℝ] F) x = 0 := rfl

@[simp] theorem add_apply (T S : E →ₗb[ℝ] F) (x : E) : (T + S) x = T x + S x := rfl

@[simp] theorem neg_apply (T : E →ₗb[ℝ] F) (x : E) : (-T) x = -T x := rfl

@[simp] theorem sub_apply (T S : E →ₗb[ℝ] F) (x : E) : (T - S) x = T x - S x := rfl

@[simp] theorem smul_apply (c : ℝ) (T : E →ₗb[ℝ] F) (x : E) : (c • T) x = c • T x := rfl

end VectorSpace

section Order

variable {E F : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]
  [AddCommGroup F] [PartialOrder F] [IsOrderedAddMonoid F] [Module ℝ F] [PosSMulMono ℝ F]

instance instPartialOrder : PartialOrder (E →ₗb[ℝ] F) where
  le T S := ∀ ⦃x : E⦄, 0 ≤ x → T x ≤ S x
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ hTS hSU _ hx := (hTS hx).trans (hSU hx)
  le_antisymm T S hTS hST := ext fun x ↦ by
    have hp : T x⁺ = S x⁺ := le_antisymm (hTS (posPart_nonneg x)) (hST (posPart_nonneg x))
    have hn : T x⁻ = S x⁻ := le_antisymm (hTS (negPart_nonneg x)) (hST (negPart_nonneg x))
    rw [← posPart_sub_negPart x, map_sub, map_sub, hp, hn]

omit [IsOrderedAddMonoid F] [PosSMulMono ℝ F] in
theorem le_def (T S : E →ₗb[ℝ] F) : (T ≤ S) = ∀ ⦃x : E⦄, 0 ≤ x → T x ≤ S x := rfl

omit [IsOrderedAddMonoid F] [PosSMulMono ℝ F] in
@[grind =]
theorem le_iff {T S : E →ₗb[ℝ] F} : T ≤ S ↔ ∀ ⦃x : E⦄, 0 ≤ x → T x ≤ S x := Iff.rfl

@[simp, grind =]
theorem nonneg_iff {T : E →ₗb[ℝ] F} : 0 ≤ T ↔ IsPositiveLinearMap T :=
  ⟨fun h _ hx ↦ (zero_apply _).symm.trans_le (h hx),
   fun h _ hx ↦ (zero_apply _).trans_le (h hx)⟩

instance instIsOrderedAddMonoid : IsOrderedAddMonoid (E →ₗb[ℝ] F) where
  add_le_add_left _ _ hTS U x hx := add_le_add_left (hTS hx) (U x)

instance instPosSMulMono : PosSMulMono ℝ (E →ₗb[ℝ] F) where
  smul_le_smul_of_nonneg_left _ hc _ _ hTS _ hx := smul_le_smul_of_nonneg_left (hTS hx) hc

end Order

/-! ### Section 2: Riesz–Kantorovich Theorem for Dedekind Complete Codomain -/

section RieszKantorovich

/-- Extend a positively homogeneous additive cone map `σ : E → F` linearly via
`x ↦ σ x⁺ - σ x⁻`. -/
def extendConeLinear {E F : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] [AddCommGroup F] [Module ℝ F] (σ : E → F)
    (hadd : ∀ ⦃u v : E⦄, 0 ≤ u → 0 ≤ v → σ (u + v) = σ u + σ v)
    (hsmul : ∀ ⦃c : ℝ⦄, 0 ≤ c → ∀ ⦃u : E⦄, 0 ≤ u → σ (c • u) = c • σ u) : E →ₗ[ℝ] F where
  toFun x := σ x⁺ - σ x⁻
  map_add' x y := by
    have h : (x + y)⁺ + (x⁻ + y⁻) = (x⁺ + y⁺) + (x + y)⁻ :=
      sub_eq_sub_iff_add_eq_add.mp <| by
        rw [posPart_sub_negPart]
        conv_lhs => rw [← posPart_sub_negPart x, ← posPart_sub_negPart y]
        abel
    have hσ := congrArg σ h
    rw [hadd (posPart_nonneg _) (add_nonneg (negPart_nonneg x) (negPart_nonneg y)),
      hadd (negPart_nonneg x) (negPart_nonneg y),
      hadd (add_nonneg (posPart_nonneg x) (posPart_nonneg y)) (negPart_nonneg _),
      hadd (posPart_nonneg x) (posPart_nonneg y)] at hσ
    calc σ (x + y)⁺ - σ (x + y)⁻
        = (σ (x + y)⁺ + (σ x⁻ + σ y⁻)) - (σ x⁻ + σ y⁻) - σ (x + y)⁻ := by abel
      _ = ((σ x⁺ + σ y⁺) + σ (x + y)⁻) - (σ x⁻ + σ y⁻) - σ (x + y)⁻ := by rw [hσ]
      _ = (σ x⁺ - σ x⁻) + (σ y⁺ - σ y⁻) := by abel
  map_smul' c x := by
    have hpos {a : ℝ} (ha : 0 ≤ a) (z : E) : (a • z)⁺ = a • z⁺ := by
      rcases ha.eq_or_lt with rfl | hapos
      · simp
      · simpa only [posPart_def, OrderIso.smulRight_apply, smul_zero] using
          ((OrderIso.smulRight (β := E) hapos).map_sup z 0).symm
    have hneg {a : ℝ} (ha : 0 ≤ a) (z : E) : (a • z)⁻ = a • z⁻ := by
      rw [← posPart_neg, ← smul_neg, hpos ha, posPart_neg]
    simp only [RingHom.id_apply]
    rcases le_total 0 c with hc | hc
    · rw [hpos hc, hneg hc, hsmul hc (posPart_nonneg x), hsmul hc (negPart_nonneg x), smul_sub]
    · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
      rw [show c • x = (-c) • (-x) by simp, hpos hnc, hneg hnc, posPart_neg, negPart_neg,
        hsmul hnc (negPart_nonneg x), hsmul hnc (posPart_nonneg x), neg_smul, neg_smul,
        neg_sub_neg, smul_sub]

variable {E F : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]
  [PosSMulMono ℝ E] [AddCommGroup F] [ConditionallyCompleteLattice F] [IsOrderedAddMonoid F]
  [Module ℝ F] [PosSMulMono ℝ F]

/-- The Riesz–Kantorovich upper set `{T y | 0 ≤ y ≤ u}` used to construct `T⁺ u`. -/
def rkPosSet (T : E →ₗb[ℝ] F) (u : E) : Set F :=
  {r : F | ∃ y : E, 0 ≤ y ∧ y ≤ u ∧ r = T y}

omit [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] in
theorem rkPosSet_def (T : E →ₗb[ℝ] F) (u : E) :
    rkPosSet T u = {r : F | ∃ y : E, 0 ≤ y ∧ y ≤ u ∧ r = T y} := rfl

omit [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] in
@[grind =]
theorem mem_rkPosSet_iff {T : E →ₗb[ℝ] F} {u : E} {r : F} :
    r ∈ rkPosSet T u ↔ ∃ y : E, 0 ≤ y ∧ y ≤ u ∧ r = T y := Iff.rfl

omit [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] in
theorem rkPosSet_nonempty (T : E →ₗb[ℝ] F) {u : E} (hu : 0 ≤ u) :
    (rkPosSet T u).Nonempty :=
  ⟨0, 0, le_rfl, hu, (map_zero T).symm⟩

omit [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] in
theorem bddAbove_rkPosSet (T : E →ₗb[ℝ] F) (u : E) : BddAbove (rkPosSet T u) := by
  have heq : rkPosSet T u = T '' Set.Icc 0 u := by
    ext r
    simp [rkPosSet, and_assoc, eq_comm]
  rw [heq]
  exact T.isOrderBounded.bddAbove_Icc_zero u

omit [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] in
theorem bddBelow_rkPosSet (T : E →ₗb[ℝ] F) (u : E) : BddBelow (rkPosSet T u) := by
  have heq : rkPosSet T u = T '' Set.Icc 0 u := by
    ext r
    simp [rkPosSet, and_assoc, eq_comm]
  rw [heq]
  exact T.isOrderBounded.bddBelow_Icc_zero u

/-- Cone-level Riesz–Kantorovich positive part `sSup {T y | 0 ≤ y ≤ u}`. -/
noncomputable def rkPosCone (T : E →ₗb[ℝ] F) (u : E) : F :=
  sSup (rkPosSet T u)

omit [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] in
theorem rkPosCone_def (T : E →ₗb[ℝ] F) (u : E) : rkPosCone T u = sSup (rkPosSet T u) := rfl

omit [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] in
@[simp, grind =]
theorem rkPosCone_zero (T : E →ₗb[ℝ] F) : rkPosCone T 0 = 0 := by
  rw [rkPosCone_def]
  refine le_antisymm (csSup_le (rkPosSet_nonempty T le_rfl) ?_)
    (le_csSup (bddAbove_rkPosSet T 0) ⟨0, le_rfl, le_rfl, (map_zero T).symm⟩)
  rintro _ ⟨y, hy0, hyu, rfl⟩
  obtain rfl : y = 0 := le_antisymm hyu hy0
  exact (map_zero T).le

omit [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] in
theorem rkPosCone_nonneg (T : E →ₗb[ℝ] F) {u : E} (hu : 0 ≤ u) : 0 ≤ rkPosCone T u :=
  le_csSup (bddAbove_rkPosSet T u) ⟨0, le_rfl, hu, (map_zero T).symm⟩

omit [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] in
theorem apply_le_rkPosCone (T : E →ₗb[ℝ] F) {u : E} (hu : 0 ≤ u) : T u ≤ rkPosCone T u :=
  le_csSup (bddAbove_rkPosSet T u) ⟨u, hu, le_rfl, rfl⟩

omit [PosSMulMono ℝ E] [PosSMulMono ℝ F] in
theorem rkPosCone_add (T : E →ₗb[ℝ] F) {u₁ u₂ : E} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) :
    rkPosCone T (u₁ + u₂) = rkPosCone T u₁ + rkPosCone T u₂ := by
  rw [rkPosCone_def, rkPosCone_def, rkPosCone_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le (rkPosSet_nonempty T (add_nonneg hu₁ hu₂)) ?_
    rintro _ ⟨z, hz0, hzu, rfl⟩
    let y₁ := z ⊓ u₁
    let y₂ := z - y₁
    have hy₂u : y₂ ≤ u₂ := by
      dsimp [y₂, y₁]
      rw [sub_eq_add_neg, neg_inf, add_sup, add_neg_cancel, ← sub_eq_add_neg]
      exact sup_le hu₂ (sub_le_iff_le_add'.mpr hzu)
    have hz_eq : z = y₁ + y₂ := (add_sub_cancel y₁ z).symm
    rw [hz_eq, map_add]
    exact add_le_add (le_csSup (bddAbove_rkPosSet T u₁) ⟨y₁, le_inf hz0 hu₁, inf_le_right, rfl⟩)
      (le_csSup (bddAbove_rkPosSet T u₂) ⟨y₂, sub_nonneg.mpr inf_le_left, hy₂u, rfl⟩)
  · have h1 : ∀ y₂ : E, 0 ≤ y₂ → y₂ ≤ u₂ →
        sSup (rkPosSet T u₁) + T y₂ ≤ sSup (rkPosSet T (u₁ + u₂)) := fun y₂ hy₂0 hy₂u ↦ by
      rw [← le_sub_iff_add_le]
      refine csSup_le (rkPosSet_nonempty T hu₁) fun _ ⟨y₁, hy₁0, hy₁u, hr⟩ ↦ ?_
      subst hr
      rw [le_sub_iff_add_le, ← map_add]
      exact le_csSup (bddAbove_rkPosSet T (u₁ + u₂))
        ⟨y₁ + y₂, add_nonneg hy₁0 hy₂0, add_le_add hy₁u hy₂u, rfl⟩
    rw [add_comm, ← le_sub_iff_add_le]
    refine csSup_le (rkPosSet_nonempty T hu₂) fun _ ⟨y₂, hy₂0, hy₂u, hr⟩ ↦ ?_
    subst hr
    rw [le_sub_iff_add_le, add_comm]
    exact h1 y₂ hy₂0 hy₂u

omit [IsOrderedAddMonoid E] [IsOrderedAddMonoid F] in
theorem rkPosCone_smul_nonneg (T : E →ₗb[ℝ] F) {c : ℝ} (hc : 0 ≤ c) {u : E} (hu : 0 ≤ u) :
    rkPosCone T (c • u) = c • rkPosCone T u := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simp
  · rw [rkPosCone_def, rkPosCone_def]
    refine le_antisymm (csSup_le (rkPosSet_nonempty T (smul_nonneg hcpos.le hu))
      fun _ ⟨y, hy0, hycu, hr⟩ ↦ ?_) ?_
    · subst hr
      have hzu : c⁻¹ • y ≤ u := by
        simpa [hcpos.ne'] using smul_le_smul_of_nonneg_left hycu (inv_nonneg.mpr hcpos.le)
      have hle := le_csSup (bddAbove_rkPosSet T u)
        ⟨c⁻¹ • y, smul_nonneg (inv_nonneg.mpr hcpos.le) hy0, hzu, rfl⟩
      have hval : T y = c • T (c⁻¹ • y) := by
        rw [← map_smul, smul_inv_smul₀ hcpos.ne']
      exact hval ▸ smul_le_smul_of_nonneg_left hle hcpos.le
    · have hle_inv : sSup (rkPosSet T u) ≤ c⁻¹ • sSup (rkPosSet T (c • u)) := by
        refine csSup_le (rkPosSet_nonempty T hu) fun _ ⟨y, hy0, hyu, hr⟩ ↦ ?_
        subst hr
        have h1 := le_csSup (bddAbove_rkPosSet T (c • u))
          ⟨c • y, smul_nonneg hcpos.le hy0, smul_le_smul_of_nonneg_left hyu hcpos.le, rfl⟩
        rw [map_smul] at h1
        simpa [hcpos.ne'] using smul_le_smul_of_nonneg_left h1 (inv_nonneg.mpr hcpos.le)
      simpa [hcpos.ne'] using smul_le_smul_of_nonneg_left hle_inv hcpos.le

/-- The Riesz–Kantorovich positive part `T⁺ : E →ₗb[ℝ] F` of an order-bounded linear operator `T`
into a Dedekind complete real vector lattice `F`. -/
noncomputable def rkPosPart (T : E →ₗb[ℝ] F) : E →ₗb[ℝ] F :=
  ofIsPositiveLinearMap
    (extendConeLinear (rkPosCone T)
      (fun _ _ hu hv ↦ rkPosCone_add T hu hv)
      (fun _ hc _ hu ↦ rkPosCone_smul_nonneg T hc hu))
    fun u hu ↦ by
      dsimp only [extendConeLinear, LinearMap.coe_mk, AddHom.coe_mk]
      rw [posPart_eq_self.mpr hu, negPart_eq_zero.mpr hu, rkPosCone_zero, sub_zero]
      exact rkPosCone_nonneg T hu

@[simp, grind =]
theorem rkPosPart_apply (T : E →ₗb[ℝ] F) (x : E) :
    rkPosPart T x = rkPosCone T x⁺ - rkPosCone T x⁻ := by
  dsimp only [rkPosPart, ofIsPositiveLinearMap, extendConeLinear, LinearMap.coe_mk, AddHom.coe_mk]
  rfl

/-- On `0 ≤ u`, `rkPosPart T u = sSup {T y | 0 ≤ y ≤ u}`. -/
theorem rkPosPart_apply_of_nonneg (T : E →ₗb[ℝ] F) {u : E} (hu : 0 ≤ u) :
    rkPosPart T u = sSup {r : F | ∃ y : E, 0 ≤ y ∧ y ≤ u ∧ r = T y} := by
  rw [rkPosPart_apply, posPart_eq_self.mpr hu, negPart_eq_zero.mpr hu, rkPosCone_zero, sub_zero,
    rkPosCone_def, rkPosSet_def]

theorem rkPosPart_nonneg (T : E →ₗb[ℝ] F) : 0 ≤ rkPosPart T :=
  fun _ hu ↦ rkPosPart_apply_of_nonneg T hu ▸ (rkPosCone_def T _ ▸ rkPosCone_nonneg T hu)

theorem le_rkPosPart (T : E →ₗb[ℝ] F) : T ≤ rkPosPart T :=
  fun u hu ↦ rkPosPart_apply_of_nonneg T hu ▸ (rkPosCone_def T u ▸ apply_le_rkPosCone T hu)

/-- Universal property of the positive part `rkPosPart T = T ⊔ 0` in `E →ₗb[ℝ] F`. -/
@[simp, grind =]
theorem rkPosPart_le_iff {T S : E →ₗb[ℝ] F} : rkPosPart T ≤ S ↔ 0 ≤ S ∧ T ≤ S := by
  refine ⟨fun hS ↦ ⟨(rkPosPart_nonneg T).trans hS, (le_rkPosPart T).trans hS⟩,
    fun ⟨hS0, hTS⟩ u hu ↦ ?_⟩
  rw [rkPosPart_apply_of_nonneg T hu]
  refine csSup_le (rkPosSet_nonempty T hu) fun _ ⟨y, hy0, hyu, hr⟩ ↦ ?_
  subst hr
  exact (hTS hy0).trans ((nonneg_iff.mp hS0).monotone hyu)

/-- **Riesz–Kantorovich Theorem**: `E →ₗb[ℝ] F` is a vector lattice whenever `F` is Dedekind
complete. -/
noncomputable instance instLattice : Lattice (E →ₗb[ℝ] F) where
  __ := instPartialOrder
  sup T S := rkPosPart (T - S) + S
  le_sup_left T S := by
    have h := add_le_add_left (le_rkPosPart (T - S)) S
    rwa [sub_add_cancel] at h
  le_sup_right T S := by
    have h := add_le_add_left (rkPosPart_nonneg (T - S)) S
    rwa [zero_add] at h
  sup_le T S U hTU hSU := by
    have h1 : 0 ≤ U - S := sub_nonneg.mpr hSU
    have h2 : T - S ≤ U - S := sub_le_sub_right hTU S
    have h3 : rkPosPart (T - S) ≤ U - S := rkPosPart_le_iff.mpr ⟨h1, h2⟩
    have h4 := add_le_add_left h3 S
    rwa [sub_add_cancel] at h4
  inf T S := T - rkPosPart (T - S)
  inf_le_left T S := sub_le_self T (rkPosPart_nonneg (T - S))
  inf_le_right T S := by
    have h := sub_le_sub_left (le_rkPosPart (T - S)) T
    rwa [sub_sub_cancel] at h
  le_inf U T S hUT hUS := by
    have h1 : 0 ≤ T - U := sub_nonneg.mpr hUT
    have h2 : T - S ≤ T - U := sub_le_sub_left hUS T
    have h3 : rkPosPart (T - S) ≤ T - U := rkPosPart_le_iff.mpr ⟨h1, h2⟩
    have h4 := sub_le_sub_left h3 T
    rwa [sub_sub_cancel] at h4

theorem rkPosPart_eq_posPart (T : E →ₗb[ℝ] F) : rkPosPart T = T⁺ := by
  change rkPosPart T = rkPosPart (T - 0) + 0
  simp

/-- Riesz–Kantorovich supremum formula `(T ⊔ S) u = sSup {T y + S (u - y) | 0 ≤ y ≤ u}`. -/
theorem sup_apply_of_nonneg (T S : E →ₗb[ℝ] F) {u : E} (hu : 0 ≤ u) :
    (T ⊔ S) u = sSup {r : F | ∃ y : E, 0 ≤ y ∧ y ≤ u ∧ r = T y + S (u - y)} := by
  let A := {r : F | ∃ y : E, 0 ≤ y ∧ y ≤ u ∧ r = T y + S (u - y)}
  have hAne : A.Nonempty := ⟨S u, 0, le_rfl, hu, by simp⟩
  have hAbdd : BddAbove A := by
    obtain ⟨uT, huT⟩ := (T.isOrderBounded 0 u).2
    obtain ⟨uS, huS⟩ := (S.isOrderBounded 0 u).2
    refine ⟨uT + uS, ?_⟩
    rintro _ ⟨y, hy0, hyu, rfl⟩
    exact add_le_add (huT ⟨y, ⟨hy0, hyu⟩, rfl⟩)
      (huS ⟨u - y, ⟨sub_nonneg.mpr hyu, sub_le_self u hy0⟩, rfl⟩)
  change rkPosPart (T - S) u + S u = sSup A
  rw [rkPosPart_apply_of_nonneg (T - S) hu]
  refine le_antisymm ?_ ?_
  · rw [← le_sub_iff_add_le]
    refine csSup_le (rkPosSet_nonempty (T - S) hu) fun _ ⟨y, hy0, hyu, hr⟩ ↦ ?_
    subst hr
    rw [le_sub_iff_add_le]
    have hval : (T - S) y + S u = T y + S (u - y) := by simp [sub_eq_add_neg]; abel
    rw [hval]
    exact le_csSup hAbdd ⟨y, hy0, hyu, rfl⟩
  · refine csSup_le hAne fun _ ⟨y, hy0, hyu, hr⟩ ↦ ?_
    subst hr
    have hval : T y + S (u - y) = (T - S) y + S u := by simp [sub_eq_add_neg]; abel
    rw [hval]
    exact add_le_add_left (le_csSup (bddAbove_rkPosSet (T - S) u) ⟨y, hy0, hyu, rfl⟩) (S u)

/-- Riesz–Kantorovich infimum formula `(T ⊓ S) u = sInf {T y + S (u - y) | 0 ≤ y ≤ u}`. -/
theorem inf_apply_of_nonneg (T S : E →ₗb[ℝ] F) {u : E} (hu : 0 ≤ u) :
    (T ⊓ S) u = sInf {r : F | ∃ y : E, 0 ≤ y ∧ y ≤ u ∧ r = T y + S (u - y)} := by
  let A := {r : F | ∃ y : E, 0 ≤ y ∧ y ≤ u ∧ r = T y + S (u - y)}
  have hAne : A.Nonempty := ⟨S u, 0, le_rfl, hu, by simp⟩
  have hAbdd : BddBelow A := by
    obtain ⟨lT, hlT⟩ := (T.isOrderBounded 0 u).1
    obtain ⟨lS, hlS⟩ := (S.isOrderBounded 0 u).1
    refine ⟨lT + lS, ?_⟩
    rintro _ ⟨y, hy0, hyu, rfl⟩
    exact add_le_add (hlT ⟨y, ⟨hy0, hyu⟩, rfl⟩)
      (hlS ⟨u - y, ⟨sub_nonneg.mpr hyu, sub_le_self u hy0⟩, rfl⟩)
  change T u - rkPosPart (T - S) u = sInf A
  rw [rkPosPart_apply_of_nonneg (T - S) hu]
  refine le_antisymm ?_ ?_
  · refine le_csInf hAne fun _ ⟨y, hy0, hyu, hr⟩ ↦ ?_
    subst hr
    rw [sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add]
    have hval : T u - (T y + S (u - y)) = (T - S) (u - y) := by simp [sub_eq_add_neg]; abel
    rw [hval]
    exact le_csSup (bddAbove_rkPosSet (T - S) u)
      ⟨u - y, sub_nonneg.mpr hyu, sub_le_self u hy0, rfl⟩
  · rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
    refine csSup_le (rkPosSet_nonempty (T - S) hu) fun _ ⟨y, hy0, hyu, hr⟩ ↦ ?_
    subst hr
    rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
    have hval : T u - (T - S) y = T (u - y) + S y := by simp [sub_eq_add_neg]; abel
    rw [hval, show y = u - (u - y) by rw [sub_sub_cancel]]
    exact csInf_le hAbdd ⟨u - y, sub_nonneg.mpr hyu, sub_le_self u hy0, by rw [sub_sub_cancel]⟩

/-- On `0 ≤ u`, `|T| u = (rkPosPart T + rkPosPart (-T)) u`. -/
theorem abs_apply_of_nonneg (T : E →ₗb[ℝ] F) {u : E} (_hu : 0 ≤ u) :
    |T| u = (rkPosPart T + rkPosPart (-T)) u := by
  rw [← posPart_add_negPart T, rkPosPart_eq_posPart, rkPosPart_eq_posPart, posPart_neg]

/-- On `0 ≤ u`, `|T| u = sSup {T y | |y| ≤ u}`. -/
theorem abs_apply_eq_sSup_of_nonneg (T : E →ₗb[ℝ] F) {u : E} (hu : 0 ≤ u) :
    |T| u = sSup {r : F | ∃ y : E, |y| ≤ u ∧ r = T y} := by
  let A := {r : F | ∃ y : E, |y| ≤ u ∧ r = T y}
  have hAne : A.Nonempty := ⟨0, 0, by simpa using hu, (map_zero T).symm⟩
  have hAbdd : BddAbove A := by
    obtain ⟨uT, huT⟩ := (T.isOrderBounded (-u) u).2
    refine ⟨uT, ?_⟩
    rintro _ ⟨y, hyu, rfl⟩
    exact huT ⟨y, ⟨neg_le.mp ((neg_le_abs y).trans hyu), (le_abs_self y).trans hyu⟩, rfl⟩
  rw [abs_apply_of_nonneg T hu, add_apply, rkPosPart_apply_of_nonneg T hu,
    rkPosPart_apply_of_nonneg (-T) hu]
  refine le_antisymm ?_ ?_
  · have h1 : ∀ y₂ : E, 0 ≤ y₂ → y₂ ≤ u →
        sSup (rkPosSet T u) + (-T) y₂ ≤ sSup A := fun y₂ hy₂0 hy₂u ↦ by
      rw [← le_sub_iff_add_le]
      refine csSup_le (rkPosSet_nonempty T hu) fun _ ⟨y₁, hy₁0, hy₁u, hr⟩ ↦ ?_
      subst hr
      rw [le_sub_iff_add_le, neg_apply, ← sub_eq_add_neg, ← map_sub]
      have hlow : -u ≤ y₁ - y₂ := calc
        -u ≤ -y₂ := neg_le_neg hy₂u
        _ = 0 - y₂ := (zero_sub y₂).symm
        _ ≤ y₁ - y₂ := sub_le_sub_right hy₁0 y₂
      have habs_diff : |y₁ - y₂| ≤ u := by
        change (y₁ - y₂) ⊔ -(y₁ - y₂) ≤ u
        exact sup_le ((sub_le_self y₁ hy₂0).trans hy₁u) (neg_le.mp hlow)
      exact le_csSup hAbdd ⟨y₁ - y₂, habs_diff, rfl⟩
    rw [add_comm, ← le_sub_iff_add_le]
    refine csSup_le (rkPosSet_nonempty (-T) hu) fun _ ⟨y₂, hy₂0, hy₂u, hr⟩ ↦ ?_
    subst hr
    rw [le_sub_iff_add_le, add_comm]
    exact h1 y₂ hy₂0 hy₂u
  · refine csSup_le hAne fun _ ⟨y, hyu, hr⟩ ↦ ?_
    subst hr
    have hp : y⁺ ≤ u := (sup_le (le_abs_self y) (abs_nonneg y)).trans hyu
    have hn : y⁻ ≤ u := (sup_le (neg_le_abs y) (abs_nonneg y)).trans hyu
    have hval : T y = T y⁺ + (-T) y⁻ := by
      calc T y = T (y⁺ - y⁻) := by rw [posPart_sub_negPart]
        _ = T y⁺ - T y⁻ := map_sub T _ _
        _ = T y⁺ + (-T) y⁻ := sub_eq_add_neg _ _
    rw [hval]
    exact add_le_add (le_csSup (bddAbove_rkPosSet T u) ⟨y⁺, posPart_nonneg y, hp, rfl⟩)
      (le_csSup (bddAbove_rkPosSet (-T) u) ⟨y⁻, negPart_nonneg y, hn, rfl⟩)

end RieszKantorovich

end RealOrderBoundedLinearMap

/-! ### Section 3: Order-Continuous Operators and `RealOrderContinuousLinearMap` -/

section OrderContinuity

/-- A map `f : E → F` between preordered types with zero is *order-continuous at `0`* on the
positive cone if it sends every nonempty downward-directed subset `S ⊆ E_+` with `IsGLB S 0` to
`IsGLB (f '' S) 0`. -/
def IsOrderContinuous {E F : Type*} [Preorder E] [Zero E] [Preorder F] [Zero F]
    (f : E → F) : Prop :=
  ∀ ⦃S : Set E⦄, S.Nonempty → DirectedOn (· ≥ ·) S → (∀ s ∈ S, 0 ≤ s) → IsGLB S 0 →
    IsGLB (f '' S) 0

theorem isOrderContinuous_def {E F : Type*} [Preorder E] [Zero E] [Preorder F] [Zero F]
    (f : E → F) :
    IsOrderContinuous f =
      ∀ ⦃S : Set E⦄, S.Nonempty → DirectedOn (· ≥ ·) S → (∀ s ∈ S, 0 ≤ s) → IsGLB S 0 →
        IsGLB (f '' S) 0 := rfl

@[simp, grind =]
theorem isOrderContinuous_iff {E F : Type*} [Preorder E] [Zero E] [Preorder F] [Zero F]
    {f : E → F} :
    IsOrderContinuous f ↔
      ∀ ⦃S : Set E⦄, S.Nonempty → DirectedOn (· ≥ ·) S → (∀ s ∈ S, 0 ≤ s) → IsGLB S 0 →
        IsGLB (f '' S) 0 := Iff.rfl

/-- Order-domination preservation of `IsOrderContinuous` on the positive cone. -/
theorem IsOrderContinuous.of_nonneg_of_le {E F : Type*} [Preorder E] [Zero E] [Preorder F] [Zero F]
    {f g : E → F} (hg0 : ∀ x : E, 0 ≤ x → 0 ≤ g x) (hgf : ∀ x : E, 0 ≤ x → g x ≤ f x)
    (hf : IsOrderContinuous f) : IsOrderContinuous g := by
  intro S hSne hSdir hS0 hSglb
  refine ⟨by rintro _ ⟨s, hs, rfl⟩; exact hg0 s (hS0 s hs), fun l hl ↦ ?_⟩
  refine (hf hSne hSdir hS0 hSglb).2 ?_
  rintro _ ⟨s, hs, rfl⟩
  exact (hl ⟨s, hs, rfl⟩).trans (hgf s (hS0 s hs))

theorem IsOrderContinuous.zero (E F : Type*) [Preorder E] [Zero E] [Preorder F] [Zero F] :
    IsOrderContinuous (0 : E → F) := by
  intro S hSne _ _ _
  refine ⟨by rintro _ ⟨_, _, rfl⟩; exact le_rfl, fun l hl ↦ ?_⟩
  obtain ⟨s₀, hs₀⟩ := hSne
  exact hl ⟨s₀, hs₀, rfl⟩

theorem IsOrderContinuous.add_of_nonneg {E F : Type*} [Preorder E] [Zero E] [AddCommGroup F]
    [Preorder F] [IsOrderedAddMonoid F] {f g : E → F} (hf_mono : Monotone f)
    (hg_mono : Monotone g) (hf0 : ∀ x, 0 ≤ x → 0 ≤ f x) (hg0 : ∀ x, 0 ≤ x → 0 ≤ g x)
    (hf : IsOrderContinuous f) (hg : IsOrderContinuous g) : IsOrderContinuous (f + g) := by
  intro S hSne hSdir hS0 hSglb
  refine ⟨by rintro _ ⟨s, hs, rfl⟩; exact add_nonneg (hf0 s (hS0 s hs)) (hg0 s (hS0 s hs)),
    fun l hl ↦ ?_⟩
  have hlt : ∀ t ∈ S, l ≤ g t := fun t ht ↦ by
    have h1 : ∀ s ∈ S, l - g t ≤ f s := fun s hs ↦ by
      obtain ⟨w, hwS, hws, hwt⟩ := hSdir s hs t ht
      rw [sub_le_iff_le_add]
      exact (hl ⟨w, hwS, rfl⟩).trans (add_le_add (hf_mono hws) (hg_mono hwt))
    exact sub_nonpos.mp ((hf hSne hSdir hS0 hSglb).2 (by rintro _ ⟨s, hs, rfl⟩; exact h1 s hs))
  refine (hg hSne hSdir hS0 hSglb).2 ?_
  rintro _ ⟨t, ht, rfl⟩
  exact hlt t ht

theorem IsOrderContinuous.smul_of_nonneg {E F : Type*} [Preorder E] [Zero E] [AddCommGroup F]
    [Preorder F] [Module ℝ F] [PosSMulMono ℝ F] {c : ℝ} (hc : 0 ≤ c)
    {f : E → F} (hf0 : ∀ x, 0 ≤ x → 0 ≤ f x) (hf : IsOrderContinuous f) :
    IsOrderContinuous (c • f) := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simpa [zero_smul] using IsOrderContinuous.zero E F
  · intro S hSne hSdir hS0 hSglb
    refine ⟨by rintro _ ⟨s, hs, rfl⟩; exact smul_nonneg hcpos.le (hf0 s (hS0 s hs)),
      fun l hl ↦ ?_⟩
    have hinv : c⁻¹ • l ≤ 0 := by
      refine (hf hSne hSdir hS0 hSglb).2 ?_
      rintro _ ⟨s, hs, rfl⟩
      have h1 := hl ⟨s, hs, rfl⟩
      simpa [hcpos.ne'] using smul_le_smul_of_nonneg_left h1 (inv_nonneg.mpr hcpos.le)
    simpa [hcpos.ne'] using smul_le_smul_of_nonneg_left hinv hcpos.le

/-- Every positive order-continuous linear operator preserves downward-directed infima. -/
theorem IsOrderContinuous.map_isGLB_of_directedOn {E F : Type*} [AddCommGroup E] [Preorder E]
    [IsOrderedAddMonoid E] [Module ℝ E] [AddCommGroup F] [Preorder F] [IsOrderedAddMonoid F]
    [Module ℝ F] {T : E →ₗ[ℝ] F} (hT : IsPositiveLinearMap T) (hToc : IsOrderContinuous T)
    {D : Set E} (hDne : D.Nonempty) (hDdir : DirectedOn (· ≥ ·) D) {d : E} (hDglb : IsGLB D d) :
    IsGLB (T '' D) (T d) := by
  let S : Set E := (· - d) '' D
  have hSne : S.Nonempty := hDne.image _
  have hSdir : DirectedOn (· ≥ ·) S := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨w, hw, hwx, hwy⟩ := hDdir x hx y hy
    exact ⟨w - d, ⟨w, hw, rfl⟩, sub_le_sub_right hwx d, sub_le_sub_right hwy d⟩
  have hS0 : ∀ s ∈ S, 0 ≤ s := by
    rintro _ ⟨x, hx, rfl⟩
    exact sub_nonneg.mpr (hDglb.1 hx)
  have hSglb : IsGLB S 0 := by
    refine ⟨hS0, fun l hl ↦ ?_⟩
    have hld : l + d ≤ d := hDglb.2 fun x hx ↦ le_sub_iff_add_le.mp (hl ⟨x, hx, rfl⟩)
    exact le_of_add_le_add_right (hld.trans_eq (zero_add d).symm)
  have hTS := hToc hSne hSdir hS0 hSglb
  refine ⟨by rintro _ ⟨x, hx, rfl⟩; exact hT.monotone (hDglb.1 hx), fun l hl ↦ ?_⟩
  have h1 : l - T d ≤ 0 := by
    refine hTS.2 ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [map_sub]
    exact sub_le_sub_right (hl ⟨x, hx, rfl⟩) (T d)
  exact sub_nonpos.mp h1

/-- Every positive order-continuous linear operator preserves upward-directed suprema. -/
theorem IsOrderContinuous.map_isLUB_of_directedOn {E F : Type*} [AddCommGroup E] [Preorder E]
    [IsOrderedAddMonoid E] [Module ℝ E] [AddCommGroup F] [Preorder F] [IsOrderedAddMonoid F]
    [Module ℝ F] {T : E →ₗ[ℝ] F} (hT : IsPositiveLinearMap T) (hToc : IsOrderContinuous T)
    {U : Set E} (hUne : U.Nonempty) (hUdir : DirectedOn (· ≤ ·) U) {u : E} (hUlub : IsLUB U u) :
    IsLUB (T '' U) (T u) := by
  let S : Set E := (u - ·) '' U
  have hSne : S.Nonempty := hUne.image _
  have hSdir : DirectedOn (· ≥ ·) S := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨w, hw, hxw, hyw⟩ := hUdir x hx y hy
    exact ⟨u - w, ⟨w, hw, rfl⟩, sub_le_sub_left hxw u, sub_le_sub_left hyw u⟩
  have hS0 : ∀ s ∈ S, 0 ≤ s := by
    rintro _ ⟨x, hx, rfl⟩
    exact sub_nonneg.mpr (hUlub.1 hx)
  have hSglb : IsGLB S 0 := by
    refine ⟨hS0, fun l hl ↦ ?_⟩
    have hul : u ≤ u - l := hUlub.2 fun x hx ↦ le_sub_comm.mp (hl ⟨x, hx, rfl⟩)
    exact sub_nonneg.mp (by simpa using sub_le_sub_left hul u)
  have hTS := hToc hSne hSdir hS0 hSglb
  refine ⟨by rintro _ ⟨x, hx, rfl⟩; exact hT.monotone (hUlub.1 hx), fun b hb ↦ ?_⟩
  have h1 : T u - b ≤ 0 := by
    refine hTS.2 ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [map_sub]
    exact sub_le_sub_left (hb ⟨x, hx, rfl⟩) (T u)
  exact sub_nonpos.mp h1

end OrderContinuity

namespace RealOrderBoundedLinearMap

section OrderContinuousClosure

variable {E F : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]
  [PosSMulMono ℝ E] [AddCommGroup F] [ConditionallyCompleteLattice F] [IsOrderedAddMonoid F]
  [Module ℝ F] [PosSMulMono ℝ F]

omit [PosSMulMono ℝ E] in
theorem isOrderContinuous_of_nonneg_of_le {T S : E →ₗb[ℝ] F} (hS : 0 ≤ S) (hST : S ≤ T)
    (hToc : IsOrderContinuous (T : E → F)) : IsOrderContinuous (S : E → F) :=
  IsOrderContinuous.of_nonneg_of_le (fun _ hx ↦ (zero_apply _).symm.trans_le (hS hx))
    (fun _ hx ↦ hST hx) hToc

theorem isOrderContinuous_abs_zero :
    IsOrderContinuous ⇑(|(0 : E →ₗb[ℝ] F)|) := by
  simpa using IsOrderContinuous.zero E F

theorem isOrderContinuous_abs_add_abs {T S : E →ₗb[ℝ] F}
    (hT : IsOrderContinuous ⇑(|T|)) (hS : IsOrderContinuous ⇑(|S|)) :
    IsOrderContinuous ⇑(|T| + |S|) := by
  have hT0 : IsPositiveLinearMap |T| := abs_nonneg T
  have hS0 : IsPositiveLinearMap |S| := abs_nonneg S
  exact IsOrderContinuous.add_of_nonneg hT0.monotone hS0.monotone
    (fun _ hx ↦ hT0 hx) (fun _ hx ↦ hS0 hx) hT hS

theorem isOrderContinuous_abs_add {T S : E →ₗb[ℝ] F}
    (hT : IsOrderContinuous ⇑(|T|)) (hS : IsOrderContinuous ⇑(|S|)) :
    IsOrderContinuous ⇑(|T + S|) :=
  isOrderContinuous_of_nonneg_of_le (abs_nonneg (T + S)) (abs_add_le T S)
    (isOrderContinuous_abs_add_abs hT hS)

theorem isOrderContinuous_abs_neg {T : E →ₗb[ℝ] F} (hT : IsOrderContinuous ⇑(|T|)) :
    IsOrderContinuous ⇑(|-T|) := by
  simpa [abs_neg] using hT

theorem isOrderContinuous_abs_smul (c : ℝ) {T : E →ₗb[ℝ] F}
    (hT : IsOrderContinuous ⇑(|T|)) : IsOrderContinuous ⇑(|c • T|) := by
  have heq : ⇑(|c • T|) = |c| • ⇑(|T|) := by
    ext x; simp [VectorLattice.abs_smul]
  rw [heq]
  have hT0 : IsPositiveLinearMap |T| := abs_nonneg T
  exact IsOrderContinuous.smul_of_nonneg (abs_nonneg c) (fun _ hx ↦ hT0 hx) hT

theorem isOrderContinuous_rkPosPart {T : E →ₗb[ℝ] F}
    (hT : IsOrderContinuous ⇑(|T|)) : IsOrderContinuous ⇑(rkPosPart T) :=
  isOrderContinuous_of_nonneg_of_le (rkPosPart_nonneg T)
    (rkPosPart_le_iff.mpr ⟨abs_nonneg T, le_abs_self T⟩) hT

theorem isOrderContinuous_abs_sup {T S : E →ₗb[ℝ] F}
    (hT : IsOrderContinuous ⇑(|T|)) (hS : IsOrderContinuous ⇑(|S|)) :
    IsOrderContinuous ⇑(|T ⊔ S|) := by
  have hlow : -(|T| + |S|) ≤ T ⊔ S := calc
    -(|T| + |S|) ≤ -|T| := neg_le_neg (le_add_of_nonneg_right (abs_nonneg S))
    _ ≤ T := neg_le.mp (neg_le_abs T)
    _ ≤ T ⊔ S := le_sup_left
  have hle : |T ⊔ S| ≤ |T| + |S| := by
    change (T ⊔ S) ⊔ -(T ⊔ S) ≤ |T| + |S|
    exact sup_le
      (sup_le ((le_abs_self T).trans (le_add_of_nonneg_right (abs_nonneg S)))
        ((le_abs_self S).trans (le_add_of_nonneg_left (abs_nonneg T))))
      (neg_le.mp hlow)
  exact isOrderContinuous_of_nonneg_of_le (abs_nonneg (T ⊔ S)) hle
    (isOrderContinuous_abs_add_abs hT hS)

theorem isOrderContinuous_abs_inf {T S : E →ₗb[ℝ] F}
    (hT : IsOrderContinuous ⇑(|T|)) (hS : IsOrderContinuous ⇑(|S|)) :
    IsOrderContinuous ⇑(|T ⊓ S|) := by
  have hlow : -(|T| + |S|) ≤ T ⊓ S :=
    le_inf ((neg_le_neg (le_add_of_nonneg_right (abs_nonneg S))).trans (neg_le.mp (neg_le_abs T)))
      ((neg_le_neg (le_add_of_nonneg_left (abs_nonneg T))).trans (neg_le.mp (neg_le_abs S)))
  have hle : |T ⊓ S| ≤ |T| + |S| := by
    change (T ⊓ S) ⊔ -(T ⊓ S) ≤ |T| + |S|
    exact sup_le
      ((inf_le_left.trans (le_abs_self T)).trans (le_add_of_nonneg_right (abs_nonneg S)))
      (neg_le.mp hlow)
  exact isOrderContinuous_of_nonneg_of_le (abs_nonneg (T ⊓ S)) hle
    (isOrderContinuous_abs_add_abs hT hS)

end OrderContinuousClosure

end RealOrderBoundedLinearMap

/-- An order-continuous `ℝ`-linear operator `T : E →ₗn[ℝ] F` from a real Riesz space `E` into a
Dedekind complete real Riesz space `F`, characterized by order continuity of `|T|` at `0`. -/
structure RealOrderContinuousLinearMap (E F : Type*) [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] [AddCommGroup F]
    [ConditionallyCompleteLattice F] [IsOrderedAddMonoid F] [Module ℝ F] [PosSMulMono ℝ F]
    extends E →ₗb[ℝ] F where
  isOrderContinuous_abs' : IsOrderContinuous ⇑(|toRealOrderBoundedLinearMap|)

/-- Scoped notation `E →ₗn[ℝ] F` for `RealOrderContinuousLinearMap E F`. -/
scoped[RealOrderContinuousLinearMap] notation:25 E " →ₗn[ℝ] " F => RealOrderContinuousLinearMap E F

open scoped RealOrderContinuousLinearMap

namespace RealOrderContinuousLinearMap

section API

variable {E F : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]
  [PosSMulMono ℝ E] [AddCommGroup F] [ConditionallyCompleteLattice F] [IsOrderedAddMonoid F]
  [Module ℝ F] [PosSMulMono ℝ F]

instance : FunLike (E →ₗn[ℝ] F) E F where
  coe T := T.toFun
  coe_injective T S h := by cases T; cases S; congr; exact DFunLike.coe_injective h

instance : LinearMapClass (E →ₗn[ℝ] F) ℝ E F where
  map_add T := T.map_add'
  map_smulₛₗ T := T.map_smul'

@[ext] theorem ext {T S : E →ₗn[ℝ] F} (h : ∀ x, T x = S x) : T = S := DFunLike.ext T S h

theorem toRealOrderBoundedLinearMap_injective :
    Function.Injective (toRealOrderBoundedLinearMap : (E →ₗn[ℝ] F) → E →ₗb[ℝ] F) :=
  fun _ _ h ↦ ext fun x ↦ DFunLike.congr_fun h x

theorem isOrderContinuous_abs (T : E →ₗn[ℝ] F) :
    IsOrderContinuous ⇑(|T.toRealOrderBoundedLinearMap|) := T.isOrderContinuous_abs'

instance instAddCommGroup : AddCommGroup (E →ₗn[ℝ] F) :=
  let _ : Zero (E →ₗn[ℝ] F) := ⟨⟨0, RealOrderBoundedLinearMap.isOrderContinuous_abs_zero⟩⟩
  let _ : Add (E →ₗn[ℝ] F) :=
    ⟨fun T S ↦ ⟨T.toRealOrderBoundedLinearMap + S.toRealOrderBoundedLinearMap,
      RealOrderBoundedLinearMap.isOrderContinuous_abs_add
        T.isOrderContinuous_abs S.isOrderContinuous_abs⟩⟩
  let _ : Neg (E →ₗn[ℝ] F) := ⟨fun T ↦ ⟨-T.toRealOrderBoundedLinearMap,
    RealOrderBoundedLinearMap.isOrderContinuous_abs_neg T.isOrderContinuous_abs⟩⟩
  let _ : Sub (E →ₗn[ℝ] F) :=
    ⟨fun T S ↦ ⟨T.toRealOrderBoundedLinearMap - S.toRealOrderBoundedLinearMap, by
      rw [sub_eq_add_neg]
      exact RealOrderBoundedLinearMap.isOrderContinuous_abs_add T.isOrderContinuous_abs
        (RealOrderBoundedLinearMap.isOrderContinuous_abs_neg S.isOrderContinuous_abs)⟩⟩
  let _ : SMul ℕ (E →ₗn[ℝ] F) := ⟨fun n T ↦ ⟨n • T.toRealOrderBoundedLinearMap, by
    have hsmul : (n • T.toRealOrderBoundedLinearMap : E →ₗb[ℝ] F) =
        (n : ℝ) • T.toRealOrderBoundedLinearMap := (Nat.cast_smul_eq_nsmul ℝ n _).symm
    rw [hsmul]
    exact RealOrderBoundedLinearMap.isOrderContinuous_abs_smul (n : ℝ) T.isOrderContinuous_abs⟩⟩
  let _ : SMul ℤ (E →ₗn[ℝ] F) := ⟨fun z T ↦ ⟨z • T.toRealOrderBoundedLinearMap, by
    have hsmul : (z • T.toRealOrderBoundedLinearMap : E →ₗb[ℝ] F) =
        (z : ℝ) • T.toRealOrderBoundedLinearMap := (Int.cast_smul_eq_zsmul ℝ z _).symm
    rw [hsmul]
    exact RealOrderBoundedLinearMap.isOrderContinuous_abs_smul (z : ℝ) T.isOrderContinuous_abs⟩⟩
  toRealOrderBoundedLinearMap_injective.addCommGroup toRealOrderBoundedLinearMap rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule : Module ℝ (E →ₗn[ℝ] F) :=
  let _ : SMul ℝ (E →ₗn[ℝ] F) := ⟨fun c T ↦ ⟨c • T.toRealOrderBoundedLinearMap,
    RealOrderBoundedLinearMap.isOrderContinuous_abs_smul c T.isOrderContinuous_abs⟩⟩
  toRealOrderBoundedLinearMap_injective.module ℝ
    { toFun := toRealOrderBoundedLinearMap, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

@[simp] theorem zero_apply (x : E) : (0 : E →ₗn[ℝ] F) x = 0 := rfl

@[simp] theorem add_apply (T S : E →ₗn[ℝ] F) (x : E) : (T + S) x = T x + S x := rfl

@[simp] theorem neg_apply (T : E →ₗn[ℝ] F) (x : E) : (-T) x = -T x := rfl

@[simp] theorem sub_apply (T S : E →ₗn[ℝ] F) (x : E) : (T - S) x = T x - S x := rfl

@[simp] theorem smul_apply (c : ℝ) (T : E →ₗn[ℝ] F) (x : E) : (c • T) x = c • T x := rfl

instance instPartialOrder : PartialOrder (E →ₗn[ℝ] F) :=
  PartialOrder.lift toRealOrderBoundedLinearMap toRealOrderBoundedLinearMap_injective

instance instIsOrderedAddMonoid : IsOrderedAddMonoid (E →ₗn[ℝ] F) where
  add_le_add_left _ _ hTS U x hx := add_le_add_left (hTS hx) (U x)

instance instPosSMulMono : PosSMulMono ℝ (E →ₗn[ℝ] F) where
  smul_le_smul_of_nonneg_left _ hc _ _ hTS _ hx := smul_le_smul_of_nonneg_left (hTS hx) hc

noncomputable instance instLattice : Lattice (E →ₗn[ℝ] F) where
  __ := instPartialOrder
  sup T S := ⟨T.toRealOrderBoundedLinearMap ⊔ S.toRealOrderBoundedLinearMap,
    RealOrderBoundedLinearMap.isOrderContinuous_abs_sup
      T.isOrderContinuous_abs S.isOrderContinuous_abs⟩
  le_sup_left _ _ := le_sup_left (α := E →ₗb[ℝ] F)
  le_sup_right _ _ := le_sup_right (α := E →ₗb[ℝ] F)
  sup_le _ _ _ hTU hSU := sup_le (α := E →ₗb[ℝ] F) hTU hSU
  inf T S := ⟨T.toRealOrderBoundedLinearMap ⊓ S.toRealOrderBoundedLinearMap,
    RealOrderBoundedLinearMap.isOrderContinuous_abs_inf
      T.isOrderContinuous_abs S.isOrderContinuous_abs⟩
  inf_le_left _ _ := inf_le_left (α := E →ₗb[ℝ] F)
  inf_le_right _ _ := inf_le_right (α := E →ₗb[ℝ] F)
  le_inf _ _ _ hUT hUS := le_inf (α := E →ₗb[ℝ] F) hUT hUS

theorem isOrderContinuous_of_nonneg {T : E →ₗn[ℝ] F} (hT : 0 ≤ T) :
    IsOrderContinuous (T : E → F) := by
  have habs : |T.toRealOrderBoundedLinearMap| = T.toRealOrderBoundedLinearMap :=
    abs_of_nonneg (show (0 : E →ₗb[ℝ] F) ≤ T.toRealOrderBoundedLinearMap from hT)
  have h1 := T.isOrderContinuous_abs
  rwa [habs] at h1

/-- Every order-continuous linear operator decomposes as a difference `T₁ - T₂` of two positive
order-continuous linear operators. -/
theorem exists_pos_decomp (T : E →ₗn[ℝ] F) :
    ∃ T₁ T₂ : E →ₗn[ℝ] F, 0 ≤ T₁ ∧ 0 ≤ T₂ ∧ T = T₁ - T₂ := by
  let P₁ : E →ₗb[ℝ] F := RealOrderBoundedLinearMap.rkPosPart T.toRealOrderBoundedLinearMap
  let P₂ : E →ₗb[ℝ] F := RealOrderBoundedLinearMap.rkPosPart (-T.toRealOrderBoundedLinearMap)
  have hP₁0 : (0 : E →ₗb[ℝ] F) ≤ P₁ :=
    RealOrderBoundedLinearMap.rkPosPart_nonneg T.toRealOrderBoundedLinearMap
  have hP₂0 : (0 : E →ₗb[ℝ] F) ≤ P₂ :=
    RealOrderBoundedLinearMap.rkPosPart_nonneg (-T.toRealOrderBoundedLinearMap)
  have hP₁ : IsOrderContinuous ⇑(|P₁|) := by
    rw [abs_of_nonneg hP₁0]
    exact RealOrderBoundedLinearMap.isOrderContinuous_rkPosPart T.isOrderContinuous_abs
  have hP₂ : IsOrderContinuous ⇑(|P₂|) := by
    rw [abs_of_nonneg hP₂0]
    exact RealOrderBoundedLinearMap.isOrderContinuous_rkPosPart
      (RealOrderBoundedLinearMap.isOrderContinuous_abs_neg T.isOrderContinuous_abs)
  refine ⟨⟨P₁, hP₁⟩, ⟨P₂, hP₂⟩, hP₁0, hP₂0, toRealOrderBoundedLinearMap_injective ?_⟩
  change T.toRealOrderBoundedLinearMap = P₁ - P₂
  dsimp only [P₁, P₂]
  rw [RealOrderBoundedLinearMap.rkPosPart_eq_posPart,
    RealOrderBoundedLinearMap.rkPosPart_eq_posPart, posPart_neg, posPart_sub_negPart]

/-- Order-limit convergence of `T` along an upward-directed set `U` with `IsLUB U u`: both
`sSup_{a ∈ U} sInf_{x ∈ U, a ≤ x} T x` and `sInf_{a ∈ U} sSup_{x ∈ U, a ≤ x} T x` equal `T u`. -/
theorem order_tendsto_of_isLUB (T : E →ₗn[ℝ] F) {U : Set E} (hUne : U.Nonempty)
    (hUdir : DirectedOn (· ≤ ·) U) {u : E} (hUlub : IsLUB U u) :
    sSup {r : F | ∃ a ∈ U, r = sInf {y : F | ∃ x ∈ U, a ≤ x ∧ y = T x}} = T u ∧
      sInf {r : F | ∃ a ∈ U, r = sSup {y : F | ∃ x ∈ U, a ≤ x ∧ y = T x}} = T u := by
  obtain ⟨T₁, T₂, hT₁, hT₂, rfl⟩ := exists_pos_decomp T
  have hT₁b : IsPositiveLinearMap T₁.toRealOrderBoundedLinearMap := hT₁
  have hT₂b : IsPositiveLinearMap T₂.toRealOrderBoundedLinearMap := hT₂
  have hT₁m : Monotone T₁ := hT₁b.monotone
  have hT₂m : Monotone T₂ := hT₂b.monotone
  have hLUB₁ : IsLUB (T₁ '' U) (T₁ u) :=
    (isOrderContinuous_of_nonneg hT₁).map_isLUB_of_directedOn hT₁b hUne hUdir hUlub
  have hLUB₂ : IsLUB (T₂ '' U) (T₂ u) :=
    (isOrderContinuous_of_nonneg hT₂).map_isLUB_of_directedOn hT₂b hUne hUdir hUlub
  let tail : E → Set F := fun a ↦ {y : F | ∃ x ∈ U, a ≤ x ∧ y = T₁ x - T₂ x}
  have hTailNe : ∀ a ∈ U, (tail a).Nonempty := fun a ha ↦ ⟨T₁ a - T₂ a, a, ha, le_rfl, rfl⟩
  have hTailBdd : ∀ a ∈ U, BddBelow (tail a) ∧ BddAbove (tail a) := fun a _ ↦
    ⟨⟨T₁ a - T₂ u, by
        rintro _ ⟨x, hxU, hax, rfl⟩; exact sub_le_sub (hT₁m hax) (hT₂m (hUlub.1 hxU))⟩,
     ⟨T₁ u - T₂ a, by
        rintro _ ⟨x, hxU, hax, rfl⟩; exact sub_le_sub (hT₁m (hUlub.1 hxU)) (hT₂m hax)⟩⟩
  obtain ⟨a₀, ha₀⟩ := hUne
  have hInfNe : ({r : F | ∃ a ∈ U, r = sInf (tail a)}).Nonempty := ⟨_, a₀, ha₀, rfl⟩
  have hSupNe : ({r : F | ∃ a ∈ U, r = sSup (tail a)}).Nonempty := ⟨_, a₀, ha₀, rfl⟩
  simp only [sub_apply]
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
    refine hLUB₂.2 ?_
    rintro _ ⟨a, haU, rfl⟩
    rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
    refine csSup_le hInfNe ?_
    rintro _ ⟨b, hbU, rfl⟩
    obtain ⟨w, hwU, haw, hbw⟩ := hUdir a haU b hbU
    exact (csInf_le (s := tail b) (hTailBdd b hbU).1 ⟨w, hwU, hbw, rfl⟩).trans
      (sub_le_sub (hT₁m (hUlub.1 hwU)) (hT₂m haw))
  · rw [sub_le_iff_le_add]
    refine hLUB₁.2 ?_
    rintro _ ⟨a, haU, rfl⟩
    rw [← sub_le_iff_le_add]
    have hle : T₁ a - T₂ u ≤ sInf (tail a) :=
      le_csInf (hTailNe a haU) fun _ ⟨x, hxU, hax, hr⟩ ↦
        hr ▸ sub_le_sub (hT₁m hax) (hT₂m (hUlub.1 hxU))
    exact hle.trans (le_csSup (s := {r : F | ∃ b ∈ U, r = sInf (tail b)}) ⟨T₁ u - T₂ a₀, by
      rintro _ ⟨b, hbU, rfl⟩
      obtain ⟨w, hwU, ha₀w, hbw⟩ := hUdir a₀ ha₀ b hbU
      exact (csInf_le (s := tail b) (hTailBdd b hbU).1 ⟨w, hwU, hbw, rfl⟩).trans
        (sub_le_sub (hT₁m (hUlub.1 hwU)) (hT₂m ha₀w))⟩ ⟨a, haU, rfl⟩)
  · rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
    refine hLUB₂.2 ?_
    rintro _ ⟨a, haU, rfl⟩
    rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
    have hge : sSup (tail a) ≤ T₁ u - T₂ a :=
      csSup_le (hTailNe a haU) fun _ ⟨x, hxU, hax, hr⟩ ↦
        hr ▸ sub_le_sub (hT₁m (hUlub.1 hxU)) (hT₂m hax)
    exact (csInf_le (s := {r : F | ∃ b ∈ U, r = sSup (tail b)}) ⟨T₁ a₀ - T₂ u, by
      rintro _ ⟨b, hbU, rfl⟩
      obtain ⟨w, hwU, ha₀w, hbw⟩ := hUdir a₀ ha₀ b hbU
      exact (sub_le_sub (hT₁m ha₀w) (hT₂m (hUlub.1 hwU))).trans
        (le_csSup (s := tail b) (hTailBdd b hbU).2 ⟨w, hwU, hbw, rfl⟩)⟩ ⟨a, haU, rfl⟩).trans hge
  · rw [sub_le_iff_le_add]
    refine hLUB₁.2 ?_
    rintro _ ⟨a, haU, rfl⟩
    rw [← sub_le_iff_le_add]
    refine le_csInf hSupNe ?_
    rintro _ ⟨b, hbU, rfl⟩
    obtain ⟨w, hwU, haw, hbw⟩ := hUdir a haU b hbU
    exact (sub_le_sub (hT₁m haw) (hT₂m (hUlub.1 hwU))).trans
      (le_csSup (s := tail b) (hTailBdd b hbU).2 ⟨w, hwU, hbw, rfl⟩)

end API

end RealOrderContinuousLinearMap

/-! ### Section 4: Nakano Carrier Theorem for Order-Continuous Linear Functionals -/

namespace RealOrderBoundedLinearMap

section NakanoCarrier

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]
  [PosSMulMono ℝ E]

/-- The *null ideal* `N_T = {x ∈ E | |T| |x| = 0}` of an order-bounded linear functional
`T : E →ₗb[ℝ] ℝ`. -/
noncomputable def nullIdeal (T : E →ₗb[ℝ] ℝ) : Submodule ℝ E where
  carrier := {x : E | |T| |x| = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    have hTabs : IsPositiveLinearMap |T| := abs_nonneg T
    refine le_antisymm ?_ (hTabs (abs_nonneg (x + y)))
    calc |T| |x + y| ≤ |T| (|x| + |y|) := hTabs.monotone (abs_add_le x y)
      _ = |T| |x| + |T| |y| := map_add _ _ _
      _ = 0 := by rw [hx, hy, add_zero]
  smul_mem' c {x} hx := by
    simp only [Set.mem_ofPred_eq, VectorLattice.abs_smul, map_smul, smul_eq_mul, mul_eq_zero]
    exact Or.inr hx

theorem nullIdeal_def (T : E →ₗb[ℝ] ℝ) : (nullIdeal T : Set E) = {x : E | |T| |x| = 0} := rfl

@[simp, grind =]
theorem mem_nullIdeal_iff {T : E →ₗb[ℝ] ℝ} {x : E} : x ∈ nullIdeal T ↔ |T| |x| = 0 := Iff.rfl

/-- `nullIdeal T` is a Riesz order ideal in `E`. -/
theorem isOrderIdeal_nullIdeal (T : E →ₗb[ℝ] ℝ) : VectorLattice.IsOrderIdeal (nullIdeal T) := by
  have hTabs : IsPositiveLinearMap |T| := abs_nonneg T
  exact fun x y hxy hy ↦ le_antisymm ((hTabs.monotone hxy).trans_eq hy) (hTabs (abs_nonneg x))

/-- `nullIdeal T` is a lattice ideal (`IsLatticeIdeal`). -/
theorem isLatticeIdeal_nullIdeal (T : E →ₗb[ℝ] ℝ) : IsLatticeIdeal (nullIdeal T) :=
  VectorLattice.isOrderIdeal_iff_isSolid.mp (isOrderIdeal_nullIdeal T)

/-- When `|T|` is order-continuous, `nullIdeal T` is a band in `E`. -/
theorem isBand_nullIdeal {T : E →ₗb[ℝ] ℝ} (hToc : IsOrderContinuous ⇑(|T|)) :
    VectorLattice.IsBand (nullIdeal T) := by
  have hTabs : IsPositiveLinearMap |T| := abs_nonneg T
  refine ⟨isOrderIdeal_nullIdeal T, fun A x hA hAlub ↦ ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · have h1 : x ≤ x - |x| := hAlub.2 fun _ h ↦ h.elim
    have h2 : |x| = 0 := le_antisymm (by simpa using sub_le_sub_left h1 x) (abs_nonneg x)
    have hx0 : x = 0 := le_antisymm ((le_abs_self x).trans_eq h2)
      (neg_nonpos.mp ((neg_le_abs x).trans_eq h2))
    rw [hx0]; exact (nullIdeal T).zero_mem
  · rw [mem_nullIdeal_iff, ← posPart_add_negPart x, map_add]
    have hpos_zero : |T| x⁺ = 0 := by
      let U : Set E := {y : E | 0 ≤ y ∧ y ≤ x⁺ ∧ |T| y = 0}
      have h0U : (0 : E) ∈ U := ⟨le_rfl, posPart_nonneg x, map_zero _⟩
      have hUdir : DirectedOn (· ≤ ·) U := fun u₁ hu₁ u₂ hu₂ ↦ by
        refine ⟨u₁ ⊔ u₂, ⟨le_sup_of_le_left hu₁.1, sup_le hu₁.2.1 hu₂.2.1, ?_⟩,
          le_sup_left, le_sup_right⟩
        refine le_antisymm ?_ (hTabs (le_sup_of_le_left hu₁.1))
        calc |T| (u₁ ⊔ u₂) ≤ |T| (u₁ + u₂) :=
              hTabs.monotone (sup_le (le_add_of_nonneg_right hu₂.1) (le_add_of_nonneg_left hu₁.1))
          _ = |T| u₁ + |T| u₂ := map_add _ _ _
          _ = 0 := by rw [hu₁.2.2, hu₂.2.2, add_zero]
      have hUlub : IsLUB U x⁺ := by
        refine ⟨fun _ hu ↦ hu.2.1, fun b hb ↦ ?_⟩
        have hxb : x ≤ b := hAlub.2 fun a haA ↦ by
          have ha_pos : a⁺ ∈ U := by
            have hmem := (isOrderIdeal_nullIdeal T).mem_of_abs_le
              (by rw [abs_of_nonneg (posPart_nonneg a)]
                  exact sup_le (le_abs_self a) (abs_nonneg a))
              (hA a haA)
            refine ⟨posPart_nonneg a,
              sup_le ((hAlub.1 haA).trans (le_posPart x)) (posPart_nonneg x), ?_⟩
            simpa [mem_nullIdeal_iff, abs_of_nonneg (posPart_nonneg a)] using hmem
          exact (le_posPart a).trans (hb ha_pos)
        exact sup_le hxb (hb h0U)
      have hTU := IsOrderContinuous.map_isLUB_of_directedOn (T := (|T| : E →ₗb[ℝ] ℝ).toLinearMap)
        hTabs hToc ⟨0, h0U⟩ hUdir hUlub
      exact le_antisymm (hTU.2 (by rintro _ ⟨u, huU, rfl⟩; exact huU.2.2.le))
        (hTabs (posPart_nonneg x))
    have hneg_zero : |T| x⁻ = 0 := by
      obtain ⟨a₀, ha₀A⟩ := hAne
      have ha₀_neg : |T| a₀⁻ = 0 := by
        have hmem := (isOrderIdeal_nullIdeal T).mem_of_abs_le
          (by rw [abs_of_nonneg (negPart_nonneg a₀)]; exact sup_le (neg_le_abs a₀) (abs_nonneg a₀))
          (hA a₀ ha₀A)
        simpa [mem_nullIdeal_iff, abs_of_nonneg (negPart_nonneg a₀)] using hmem
      have hle : x⁻ ≤ a₀⁻ := sup_le_sup_right (neg_le_neg (hAlub.1 ha₀A)) 0
      exact le_antisymm ((hTabs.monotone hle).trans_eq ha₀_neg) (hTabs (negPart_nonneg x))
    rw [hpos_zero, hneg_zero, add_zero]

/-- For a positive functional `0 ≤ T`, order continuity of `T` makes `nullIdeal T` a band. -/
theorem isBand_nullIdeal_of_nonneg {T : E →ₗb[ℝ] ℝ} (hT : 0 ≤ T)
    (hToc : IsOrderContinuous (T : E → ℝ)) : VectorLattice.IsBand (nullIdeal T) := by
  have habs : (⇑(|T|) : E → ℝ) = T := by rw [abs_of_nonneg hT]
  exact isBand_nullIdeal (habs.symm ▸ hToc)

/-- The *carrier* `C_T = (N_T)^d` of an order-bounded linear functional `T : E →ₗb[ℝ] ℝ`, defined as
the disjoint complement (order polar) of its null ideal `nullIdeal T`. -/
noncomputable def carrier (T : E →ₗb[ℝ] ℝ) : Submodule ℝ E :=
  VectorLattice.disjointComplementSubmodule (nullIdeal T : Set E)

theorem carrier_def (T : E →ₗb[ℝ] ℝ) :
    carrier T = VectorLattice.disjointComplementSubmodule (nullIdeal T : Set E) := rfl

@[simp, grind =]
theorem mem_carrier_iff {T : E →ₗb[ℝ] ℝ} {x : E} :
    x ∈ carrier T ↔ ∀ y ∈ nullIdeal T, VectorLattice.Disjoint x y := Iff.rfl

/-- `carrier T` is always a band in `E`. -/
theorem isBand_carrier (T : E →ₗb[ℝ] ℝ) : VectorLattice.IsBand (carrier T) :=
  VectorLattice.isBand_disjointComplementSubmodule _

/-- `carrier T` is an order ideal in `E`. -/
theorem isOrderIdeal_carrier (T : E →ₗb[ℝ] ℝ) : VectorLattice.IsOrderIdeal (carrier T) :=
  (isBand_carrier T).isOrderIdeal

/-- `nullIdeal T` and `carrier T` are disjoint submodules of `E`. -/
theorem disjoint_nullIdeal_carrier (T : E →ₗb[ℝ] ℝ) : Disjoint (nullIdeal T) (carrier T) := by
  rw [Submodule.disjoint_def]
  exact fun x hxN hxC ↦ VectorLattice.disjoint_self_iff.mp (hxC x hxN)

end NakanoCarrier

section DedekindCompleteDomain

variable {E : Type*} [AddCommGroup E] [ConditionallyCompleteLattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E]

/-- **Nakano Carrier Inclusion Lemma**: if `0 ≤ T, S : E →ₗb[ℝ] ℝ` are order-continuous and
`T ⊓ S = 0`, then `carrier S ≤ nullIdeal T`. -/
theorem carrier_le_nullIdeal_of_inf_eq_zero {T S : E →ₗb[ℝ] ℝ} (hT : 0 ≤ T) (hS : 0 ≤ S)
    (hToc : IsOrderContinuous (T : E → ℝ)) (hSoc : IsOrderContinuous (S : E → ℝ))
    (hdisj : T ⊓ S = 0) : carrier S ≤ nullIdeal T := by
  have hTp : IsPositiveLinearMap T := hT
  have hSp : IsPositiveLinearMap S := hS
  intro x hxC
  have huC : |x| ∈ carrier S := (isOrderIdeal_carrier S).abs_mem hxC
  set u := |x|
  have hu0 : 0 ≤ u := abs_nonneg x
  rw [mem_nullIdeal_iff, abs_of_nonneg hT]
  change T u = 0
  have hinf0 : sInf {r : ℝ | ∃ y : E, 0 ≤ y ∧ y ≤ u ∧ r = T y + S (u - y)} = 0 := by
    have h1 : (T ⊓ S) u = 0 := by simp [hdisj]
    rwa [inf_apply_of_nonneg T S hu0] at h1
  have happrox : ∀ k : ℕ, ∃ y : E, 0 ≤ y ∧ y ≤ u ∧ T y + S (u - y) < (1 / 2 : ℝ) ^ (k + 1) := by
    intro k
    have hne : ({r : ℝ | ∃ y : E, 0 ≤ y ∧ y ≤ u ∧ r = T y + S (u - y)}).Nonempty :=
      ⟨S u, 0, le_rfl, hu0, by simp⟩
    obtain ⟨_, ⟨y, hy0, hyu, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt hne (hinf0.symm ▸ (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1)))
    exact ⟨y, hy0, hyu, hlt⟩
  choose y hy0 hyu hyε using happrox
  let z : ℕ → E := fun m ↦ ⨆ j : ℕ, y (m + j)
  have hz_bdd : ∀ m : ℕ, BddAbove (Set.range fun j : ℕ ↦ y (m + j)) := fun m ↦
    ⟨u, by rintro _ ⟨j, rfl⟩; exact hyu (m + j)⟩
  have hz0 : ∀ m : ℕ, 0 ≤ z m := fun m ↦ (hy0 (m + 0)).trans (le_ciSup (hz_bdd m) 0)
  have hzu : ∀ m : ℕ, z m ≤ u := fun m ↦ ciSup_le fun j ↦ hyu (m + j)
  have hy_le_z : ∀ m k : ℕ, m ≤ k → y k ≤ z m := fun m k hmk ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk; exact le_ciSup (hz_bdd m) d
  have hTz : ∀ m : ℕ, T (z m) ≤ (1 / 2 : ℝ) ^ m := fun m ↦ by
    let p : ℕ → E := fun N ↦ (Finset.range (N + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ (fun j ↦ y (m + j))
    have hp_mono : Monotone p := monotone_nat_of_le_succ fun N ↦
      Finset.sup'_mono _ (Finset.range_mono (Nat.le_succ (N + 1))) _
    have hp_lub : IsLUB (Set.range p) (z m) := by
      refine ⟨?_, fun b hb ↦ ciSup_le fun j ↦ ?_⟩
      · rintro _ ⟨N, rfl⟩; exact Finset.sup'_le _ _ fun j _ ↦ le_ciSup (hz_bdd m) j
      · have hmem : j ∈ Finset.range (j + 1) := Finset.mem_range.mpr (Nat.lt_succ_self j)
        exact (Finset.le_sup' (fun i ↦ y (m + i)) hmem).trans (hb ⟨j, rfl⟩)
    have hTp_lub := IsOrderContinuous.map_isLUB_of_directedOn hTp hToc (Set.range_nonempty p)
      (directedOn_range.mpr hp_mono.directed_le) hp_lub
    refine hTp_lub.2 ?_
    rintro _ ⟨_, ⟨N, rfl⟩, rfl⟩
    have hp_le_sum : p N ≤ ∑ j ∈ Finset.range (N + 1), y (m + j) :=
      Finset.sup'_le _ _ fun j hj ↦ Finset.single_le_sum (fun i _ ↦ hy0 (m + i)) hj
    have h1 : T (p N) ≤ ∑ j ∈ Finset.range (N + 1), T (y (m + j)) := by
      rw [← map_sum]; exact hTp.monotone hp_le_sum
    have h2 : ∑ j ∈ Finset.range (N + 1), T (y (m + j)) ≤
        ∑ j ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ (m + j + 1) :=
      Finset.sum_le_sum fun j _ ↦ by
        have hSnonneg : 0 ≤ S (u - y (m + j)) := hSp (sub_nonneg.mpr (hyu (m + j)))
        linarith [hyε (m + j)]
    have h3 : ∑ j ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ (m + j + 1) ≤ (1 / 2 : ℝ) ^ m := by
      have hfactor : ∑ j ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ (m + j + 1) =
          (1 / 2 : ℝ) ^ m * ∑ j ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ (j + 1) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [← pow_add, add_assoc]
      have hsum : ∑ j ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ (j + 1) ≤ 1 := by
        have hshift : ∑ j ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ (j + 1) =
            (1 / 2 : ℝ) * ∑ j ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hshift, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (N + 1) := by positivity
        linarith [show (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ (N + 1) - 1) / (1 / 2 - 1)) =
          1 - (1 / 2 : ℝ) ^ (N + 1) by ring]
      rw [hfactor]; exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (mul_one _)
    exact h1.trans (h2.trans h3)
  let w : ℕ → E := fun m ↦ (Finset.range (m + 1)).inf'
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩ z
  have hw_anti : Antitone w := antitone_nat_of_succ_le fun m ↦
    Finset.inf'_mono _ (Finset.range_mono (Nat.le_succ (m + 1))) _
  have hw_le_z : ∀ m : ℕ, w m ≤ z m := fun m ↦
    Finset.inf'_le z (Finset.mem_range.mpr (Nat.lt_succ_self m))
  have hw0 : ∀ m : ℕ, 0 ≤ w m := fun m ↦ Finset.le_inf' _ _ fun j _ ↦ hz0 j
  have hwu : ∀ m : ℕ, w m ≤ u := fun m ↦ (hw_le_z m).trans (hzu m)
  have hy_le_w : ∀ m : ℕ, y m ≤ w m := fun m ↦
    Finset.le_inf' _ _ fun j hj ↦ hy_le_z j m (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  let w₀ : E := ⨅ m : ℕ, w m
  have hw_glb : IsGLB (Set.range w) w₀ := isGLB_ciInf ⟨0, by rintro _ ⟨m, rfl⟩; exact hw0 m⟩
  have hw₀0 : 0 ≤ w₀ := hw_glb.2 (by rintro _ ⟨m, rfl⟩; exact hw0 m)
  have hw₀u : w₀ ≤ u := (hw_glb.1 ⟨0, rfl⟩).trans (hwu 0)
  have hTw₀ : T w₀ = 0 := by
    have hTw := IsOrderContinuous.map_isGLB_of_directedOn hTp hToc (Set.range_nonempty w)
      (directedOn_range.mpr hw_anti.directed_ge) hw_glb
    refine le_antisymm ?_ (hTp hw₀0)
    have hpow : ∀ ε : ℝ, 0 < ε → T w₀ ≤ ε := fun ε hε ↦ by
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      exact (hTw.1 ⟨w m, ⟨m, rfl⟩, rfl⟩).trans
        ((hTp.monotone (hw_le_z m)).trans ((hTz m).trans hm.le))
    by_contra hgt; push Not at hgt; linarith [hpow (T w₀ / 2) (half_pos hgt)]
  have hSuw₀ : S (u - w₀) = 0 := by
    let v : ℕ → E := fun m ↦ u - w m
    have hv_mono : Monotone v := fun _ _ hmn ↦ sub_le_sub_left (hw_anti hmn) u
    have hv_lub : IsLUB (Set.range v) (u - w₀) :=
      ⟨by rintro _ ⟨m, rfl⟩; exact sub_le_sub_left (hw_glb.1 ⟨m, rfl⟩) u,
        fun b hb ↦ sub_le_comm.mp
          (hw_glb.2 (by rintro _ ⟨m, rfl⟩; exact sub_le_comm.mp (hb ⟨m, rfl⟩)))⟩
    have hSv := IsOrderContinuous.map_isLUB_of_directedOn hSp hSoc (Set.range_nonempty v)
      (directedOn_range.mpr hv_mono.directed_le) hv_lub
    refine le_antisymm ?_ (hSp (sub_nonneg.mpr hw₀u))
    have hpow : ∀ ε : ℝ, 0 < ε → S (u - w₀) ≤ ε := fun ε hε ↦ by
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      have hbound : S (u - w₀) ≤ (1 / 2 : ℝ) ^ (m + 1) := by
        refine hSv.2 ?_
        rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
        change S (v k) ≤ _
        rcases le_total k m with hkm | hmk
        · have h1 : S (v k) ≤ S (v m) := hSp.monotone (hv_mono hkm)
          have h2 : S (v m) ≤ S (u - y m) := hSp.monotone (sub_le_sub_left (hy_le_w m) u)
          have hTnonneg : 0 ≤ T (y m) := hTp (hy0 m)
          linarith [hyε m]
        · have h1 : S (v k) ≤ S (u - y k) := hSp.monotone (sub_le_sub_left (hy_le_w k) u)
          have hTnonneg : 0 ≤ T (y k) := hTp (hy0 k)
          have hpowk : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ (m + 1) :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.add_le_add_right hmk 1)
          linarith [hyε k]
      exact hbound.trans ((pow_le_pow_of_le_one (by positivity) (by norm_num)
        (Nat.le_succ m)).trans hm.le)
    by_contra hgt; push Not at hgt; linarith [hpow (S (u - w₀) / 2) (half_pos hgt)]
  have huw₀_null : u - w₀ ∈ nullIdeal S := by
    rw [mem_nullIdeal_iff, abs_of_nonneg hS, abs_of_nonneg (sub_nonneg.mpr hw₀u)]; exact hSuw₀
  have hu_disj : VectorLattice.Disjoint u (u - w₀) := huC (u - w₀) huw₀_null
  have huw₀_zero : u - w₀ = 0 := by
    rw [VectorLattice.disjoint_iff_of_nonneg hu0 (sub_nonneg.mpr hw₀u),
      inf_eq_right.mpr (sub_le_self u hw₀0)] at hu_disj
    exact hu_disj
  rw [sub_eq_zero.mp huw₀_zero]; exact hTw₀

/-- **Nakano Carrier Theorem (4-way TFAE)**: for positive order-continuous linear functionals
`T, S : E →ₗb[ℝ] ℝ` on a Dedekind complete real Riesz space `E`, the following are equivalent:
1. `VectorLattice.Disjoint T S` (`T ⊓ S = 0`),
2. `carrier T ≤ nullIdeal S`,
3. `carrier S ≤ nullIdeal T`,
4. `Disjoint (carrier T) (carrier S)`. -/
theorem nakano_carrier_tfae {T S : E →ₗb[ℝ] ℝ} (hT : 0 ≤ T) (hS : 0 ≤ S)
    (hToc : IsOrderContinuous (T : E → ℝ)) (hSoc : IsOrderContinuous (S : E → ℝ)) :
    [VectorLattice.Disjoint T S, carrier T ≤ nullIdeal S,
      carrier S ≤ nullIdeal T, Disjoint (carrier T) (carrier S)].TFAE := by
  have h1_iff : VectorLattice.Disjoint T S ↔ T ⊓ S = 0 := by
    rw [VectorLattice.disjoint_iff, abs_of_nonneg hT, abs_of_nonneg hS]
  tfae_have 1 → 2 := fun hdisj ↦
    carrier_le_nullIdeal_of_inf_eq_zero hS hT hSoc hToc (by rw [inf_comm]; exact h1_iff.mp hdisj)
  tfae_have 2 → 4 := fun hle ↦ by
    rw [Submodule.disjoint_def]
    exact fun x hxT hxS ↦ VectorLattice.disjoint_self_iff.mp (hxS x (hle hxT))
  tfae_have 4 → 3 := fun hdisj ↦ by
    have hPB : VectorLattice.IsProjectionBand (nullIdeal T) :=
      VectorLattice.isProjectionBand_of_conditionallyCompleteLattice
        (isBand_nullIdeal_of_nonneg hT hToc)
    intro x hxS
    obtain ⟨b, hb, c, hc, rfl⟩ := hPB.2 x
    have hc_T : c ∈ carrier T := hc
    have hc_le : |c| ≤ |b + c| := by
      rw [VectorLattice.abs_add_eq_of_disjoint (hc_T b hb).symm]
      exact le_add_of_nonneg_left (abs_nonneg b)
    have hc_S : c ∈ carrier S := (isOrderIdeal_carrier S).mem_of_abs_le hc_le hxS
    have hc_zero : c = 0 := by rw [Submodule.disjoint_def] at hdisj; exact hdisj c hc_T hc_S
    simpa [hc_zero] using hb
  tfae_have 3 → 1 := fun hle ↦ by
    rw [h1_iff]
    let R : E →ₗb[ℝ] ℝ := T ⊓ S
    have hR0 : 0 ≤ R := le_inf hT hS
    have hRoc : IsOrderContinuous (R : E → ℝ) :=
      isOrderContinuous_of_nonneg_of_le hR0 inf_le_left hToc
    have hNT_R : nullIdeal T ≤ nullIdeal R := fun x hx ↦ by
      rw [mem_nullIdeal_iff, abs_of_nonneg hR0]
      rw [mem_nullIdeal_iff, abs_of_nonneg hT] at hx
      exact le_antisymm ((inf_le_left : R ≤ T) (abs_nonneg x) |>.trans_eq hx) (hR0 (abs_nonneg x))
    have hNS_R : nullIdeal S ≤ nullIdeal R := fun x hx ↦ by
      rw [mem_nullIdeal_iff, abs_of_nonneg hR0]
      rw [mem_nullIdeal_iff, abs_of_nonneg hS] at hx
      exact le_antisymm ((inf_le_right : R ≤ S) (abs_nonneg x) |>.trans_eq hx) (hR0 (abs_nonneg x))
    have hCR_NR : carrier R ≤ nullIdeal R :=
      ((VectorLattice.disjointComplement_anti hNS_R).trans hle).trans hNT_R
    have hCR_bot : carrier R = ⊥ := by
      have hdisjR := disjoint_nullIdeal_carrier R
      rw [Submodule.disjoint_def] at hdisjR
      exact (Submodule.eq_bot_iff _).mpr fun x hx ↦ hdisjR x (hCR_NR hx) hx
    have hPB : VectorLattice.IsProjectionBand (nullIdeal R) :=
      VectorLattice.isProjectionBand_of_conditionallyCompleteLattice
        (isBand_nullIdeal_of_nonneg hR0 hRoc)
    refine le_antisymm (fun u hu ↦ ?_) hR0
    obtain ⟨b, hb, c, hc, rfl⟩ := hPB.2 u
    have hc0 : c = 0 := (Submodule.mem_bot ℝ).mp (hCR_bot ▸ hc)
    rw [hc0, add_zero] at hu ⊢
    rw [mem_nullIdeal_iff, abs_of_nonneg hR0, abs_of_nonneg hu] at hb
    exact hb.le
  tfae_finish

/-- Meet-zero formulation of Nakano's carrier theorem (`T ⊓ S = 0` in place of
`VectorLattice.Disjoint T S`). -/
theorem nakano_carrier_inf_eq_zero_tfae {T S : E →ₗb[ℝ] ℝ} (hT : 0 ≤ T) (hS : 0 ≤ S)
    (hToc : IsOrderContinuous (T : E → ℝ)) (hSoc : IsOrderContinuous (S : E → ℝ)) :
    [T ⊓ S = 0, carrier T ≤ nullIdeal S,
      carrier S ≤ nullIdeal T, Disjoint (carrier T) (carrier S)].TFAE := by
  have h1_iff : VectorLattice.Disjoint T S ↔ T ⊓ S = 0 := by
    rw [VectorLattice.disjoint_iff, abs_of_nonneg hT, abs_of_nonneg hS]
  have h := nakano_carrier_tfae hT hS hToc hSoc
  have h12 : VectorLattice.Disjoint T S ↔ carrier T ≤ nullIdeal S := h.out 1 2
  have h23 : carrier T ≤ nullIdeal S ↔ carrier S ≤ nullIdeal T := h.out 2 3
  have h34 : carrier S ≤ nullIdeal T ↔ Disjoint (carrier T) (carrier S) := h.out 3 4
  tfae_have 1 ↔ 2 := h1_iff.symm.trans h12
  tfae_have 2 ↔ 3 := h23
  tfae_have 3 ↔ 4 := h34
  tfae_finish

end DedekindCompleteDomain

end RealOrderBoundedLinearMap

/-! ### Section 5: Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Separation witness: the second coordinate projection `(x, y) ↦ y` on the lexicographic plane
`ℝ ×ₗ ℝ` is `ℝ`-linear yet not order-bounded, because `[(0, 0), (1, 0)]` contains `(0, n)` for
every `n : ℕ`. -/
theorem not_isOrderBounded_snd_realLexProd : ∃ T : ℝ ×ₗ ℝ →ₗ[ℝ] ℝ, ¬ IsOrderBounded T := by
  refine ⟨{ toFun := fun x ↦ (ofLex x).2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl },
    fun hT ↦ ?_⟩
  obtain ⟨u, hu⟩ := (hT (toLex (0, 0)) (toLex (1, 0))).2
  obtain ⟨n, hn⟩ := exists_nat_gt u
  have hmem : toLex ((0 : ℝ), (n : ℝ)) ∈ Set.Icc (toLex (0, 0)) (toLex (1, 0)) :=
    ⟨Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl, Nat.cast_nonneg n⟩),
      Prod.Lex.toLex_le_toLex.mpr (Or.inl zero_lt_one)⟩
  have hle : (n : ℝ) ≤ u := hu ⟨toLex (0, (n : ℝ)), hmem, rfl⟩
  linarith

namespace RealOrderBoundedLinearMap

/-- Coordinate evaluation functional `f ↦ f i` on `Fin 2 → ℝ` as an order-bounded linear map. -/
def projFinTwo (i : Fin 2) : (Fin 2 → ℝ) →ₗb[ℝ] ℝ :=
  ofIsPositiveLinearMap
    { toFun := fun f ↦ f i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (fun _ hf ↦ hf i)

@[simp] theorem projFinTwo_apply (i : Fin 2) (f : Fin 2 → ℝ) : projFinTwo i f = f i := rfl

theorem projFinTwo_nonneg (i : Fin 2) : 0 ≤ projFinTwo i := fun _ hf ↦ hf i

/-- Coordinate evaluation on `Fin 2 → ℝ` is order-continuous. -/
theorem isOrderContinuous_projFinTwo (i : Fin 2) :
    IsOrderContinuous (projFinTwo i : (Fin 2 → ℝ) → ℝ) := by
  intro S _ _ hS0 hSglb
  refine ⟨by rintro _ ⟨f, hf, rfl⟩; exact hS0 f hf i, fun l hl ↦ ?_⟩
  let g : Fin 2 → ℝ := fun j ↦ if j = i then l else 0
  have hg_lb : g ∈ lowerBounds S := fun f hf j ↦ by
    dsimp [g]; split_ifs with hji
    · subst hji; exact hl ⟨f, hf, rfl⟩
    · exact hS0 f hf j
  simpa [g] using hSglb.2 hg_lb i

/-- The two coordinate functionals on `Fin 2 → ℝ` are lattice-disjoint. -/
theorem disjoint_projFinTwo : VectorLattice.Disjoint (projFinTwo 0) (projFinTwo 1) := by
  rw [VectorLattice.disjoint_iff, abs_of_nonneg (projFinTwo_nonneg 0),
    abs_of_nonneg (projFinTwo_nonneg 1)]
  refine le_antisymm (fun u hu ↦ ?_) (le_inf (projFinTwo_nonneg 0) (projFinTwo_nonneg 1))
  have hu0 : (0 : ℝ) ≤ u 0 := hu 0
  have hu1 : (0 : ℝ) ≤ u 1 := hu 1
  rw [inf_apply_of_nonneg _ _ hu]
  refine csInf_le ⟨0, by
      rintro _ ⟨y, hy0, hyu, rfl⟩; exact add_nonneg (hy0 0) (sub_nonneg.mpr (hyu 1))⟩
    ⟨![0, u 1], fun j ↦ by fin_cases j <;> simp [hu1],
      fun j ↦ by fin_cases j <;> simp [hu0], by dsimp [projFinTwo_apply]; ring⟩

/-- Positive witness for `rkPosPart`: the positive part of `projFinTwo 0 - projFinTwo 1` is
`projFinTwo 0`. -/
theorem rkPosPart_projFinTwo_sub : rkPosPart (projFinTwo 0 - projFinTwo 1) = projFinTwo 0 := by
  refine le_antisymm ?_ ?_
  · rw [rkPosPart_le_iff]
    refine ⟨projFinTwo_nonneg 0, fun u hu ↦ ?_⟩
    have hu1 : (0 : ℝ) ≤ u 1 := hu 1
    simp only [sub_apply, projFinTwo_apply]; linarith
  · intro u hu
    have hu0 : (0 : ℝ) ≤ u 0 := hu 0
    have hu1 : (0 : ℝ) ≤ u 1 := hu 1
    rw [rkPosPart_apply_of_nonneg _ hu]
    refine le_csSup (bddAbove_rkPosSet _ u)
      ⟨![u 0, 0], fun j ↦ by fin_cases j <;> simp [hu0],
        fun j ↦ by fin_cases j <;> simp [hu1], by dsimp [projFinTwo_apply]; ring⟩

end RealOrderBoundedLinearMap

end Witnesses
