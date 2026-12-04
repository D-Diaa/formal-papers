module

public import PaperLib.Algebra.VectorLattice.Archimedean
public import PaperLib.Algebra.VectorLattice.KreinKakutani
public import PaperLib.Analysis.ErgodicDualityPrinciple.OrderUnit
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Topology.Compactness.Compact

/-!
# Order-Unit State Spaces, Extreme Characters, and Kakutani–Krein–Yosida Representation

This module develops the compact convex order-unit state space of a real vector lattice `(Y, e)`
equipped with `IsOrderUnit e`, characterizes its extreme points as the lattice-preserving states in
the canonical `VectorLattice.OrderUnitSpectrum` of
`PaperLib.Algebra.VectorLattice.KreinKakutani`, and deduces the existential
Kakutani–Krein–Yosida dense continuous-function embedding:

1. **Normalized order-unit states (`VectorLattice.OrderUnitState`)**: positive `ℝ`-linear
   functionals `φ : Y →ₗ[ℝ] ℝ` normalized by `φ e = 1`, equipped with the weak-$^*$ topology of
   pointwise convergence, forming a compact convex set `VectorLattice.orderUnitStateSet Y e`.
2. **Extreme-point characterization (`VectorLattice.isLatticeHom_of_mem_extremePoints`,
   `VectorLattice.extremePoints_orderUnitStateSet_subset`)**: every extreme point of
   `orderUnitStateSet Y e` preserves binary suprema and therefore lies in the canonical
   `VectorLattice.OrderUnitSpectrum` (`VectorLattice.isStrongOrderUnit_of_isOrderUnit`).
3. **Kakutani–Krein–Yosida representation (`VectorLattice.exists_rieszHom_continuousMap_dense`)**:
   deduced directly from `VectorLattice.kreinKakutaniMap` on `OrderUnitSpectrum`.
4. **Separation witnesses**: explicit coordinate states `fstOrderUnitState`, `sndOrderUnitState`
   and their non-extremal midpoint `avgOrderUnitState` on `(ℝ × ℝ, (1, 1))`.

## Main declarations

- `VectorLattice.OrderUnitState`, `VectorLattice.orderUnitStateSet`,
  `VectorLattice.convex_orderUnitStateSet`, `VectorLattice.isClosed_orderUnitStateSet`,
  `VectorLattice.isCompact_orderUnitStateSet`, `VectorLattice.compactSpace_orderUnitState`,
  `VectorLattice.nonempty_orderUnitState`
- `VectorLattice.isStrongOrderUnit_of_isOrderUnit`,
  `VectorLattice.OrderUnitSpectrum.toOrderUnitState`,
  `VectorLattice.isLatticeHom_of_mem_extremePoints`,
  `VectorLattice.extremePoints_orderUnitStateSet_subset`,
  `VectorLattice.exists_rieszHom_continuousMap_dense`
- `VectorLattice.fstOrderUnitState`, `VectorLattice.sndOrderUnitState`,
  `VectorLattice.avgOrderUnitState`, `VectorLattice.avgOrderUnitState_not_spectrum_and_midpoint`,
  `VectorLattice.kakutaniKreinYosida_prod_real_witness`
-/

@[expose] public section

namespace VectorLattice

universe u

/-! ### Normalized Order-Unit States -/

section OrderUnitState

/-- A normalized positive `ℝ`-linear functional on `(Y, e)`: `φ : Y →ₗ[ℝ] ℝ` satisfying
`0 ≤ φ y` for all `0 ≤ y` and `φ e = 1`. -/
structure OrderUnitState (Y : Type u) [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y]
    (e : Y) where
  /-- The underlying `ℝ`-linear functional. -/
  toLinearMap : Y →ₗ[ℝ] ℝ
  /-- Positivity on nonnegative elements. -/
  map_nonneg' : ∀ ⦃y : Y⦄, 0 ≤ y → 0 ≤ toLinearMap y
  /-- Normalization at the distinguished element `e`. -/
  map_unit' : toLinearMap e = 1

variable {Y : Type u} [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y]

namespace OrderUnitState

instance {e : Y} : FunLike (OrderUnitState Y e) Y ℝ where
  coe φ := φ.toLinearMap
  coe_injective φ₁ φ₂ h := by
    cases φ₁
    cases φ₂
    congr
    exact DFunLike.coe_injective h

instance {e : Y} : LinearMapClass (OrderUnitState Y e) ℝ Y ℝ where
  map_add φ := map_add φ.toLinearMap
  map_smulₛₗ φ := φ.toLinearMap.map_smul'

/-- Extensionality for `OrderUnitState`. -/
@[ext]
theorem ext {e : Y} {φ₁ φ₂ : OrderUnitState Y e} (h : ∀ y : Y, φ₁ y = φ₂ y) : φ₁ = φ₂ :=
  DFunLike.ext φ₁ φ₂ h

/-- Evaluating the underlying linear map of an `OrderUnitState` agrees with coercion. -/
@[simp, grind =]
theorem coe_toLinearMap {e : Y} (φ : OrderUnitState Y e) (y : Y) :
    φ.toLinearMap y = φ y := rfl

/-- Every `OrderUnitState` evaluates to `1` at `e`. -/
@[simp, grind =]
theorem map_unit {e : Y} (φ : OrderUnitState Y e) : φ e = 1 := φ.map_unit'

/-- Every `OrderUnitState` maps nonnegative elements to nonnegative reals. -/
theorem map_nonneg {e : Y} (φ : OrderUnitState Y e) {y : Y} (hy : 0 ≤ y) : 0 ≤ φ y :=
  φ.map_nonneg' hy

/-- Construct an `OrderUnitState` from a `PositiveLinearMap` normalized at `e`. -/
def ofPositiveLinearMap {e : Y} (φ : Y →ₚ[ℝ] ℝ) (hφ : φ e = 1) : OrderUnitState Y e where
  toLinearMap := φ.toLinearMap
  map_nonneg' _ hy := by simpa using OrderHomClass.mono φ hy
  map_unit' := hφ

/-- Evaluation of `OrderUnitState.ofPositiveLinearMap`. -/
@[simp, grind =]
theorem ofPositiveLinearMap_apply {e : Y} (φ : Y →ₚ[ℝ] ℝ) (hφ : φ e = 1) (y : Y) :
    ofPositiveLinearMap φ hφ y = φ y := rfl

section OrderedAddMonoid

variable [IsOrderedAddMonoid Y]

instance {e : Y} : OrderHomClass (OrderUnitState Y e) Y ℝ :=
  OrderHomClass.of_addMonoidHom fun φ _ hy ↦ φ.map_nonneg hy

/-- View an `OrderUnitState` as a `PositiveLinearMap` into `ℝ`. -/
def toPositiveLinearMap {e : Y} (φ : OrderUnitState Y e) : Y →ₚ[ℝ] ℝ :=
  PositiveLinearMap.ofClass φ

/-- Evaluation of `OrderUnitState.toPositiveLinearMap`. -/
@[simp, grind =]
theorem toPositiveLinearMap_apply {e : Y} (φ : OrderUnitState Y e) (y : Y) :
    φ.toPositiveLinearMap y = φ y := rfl

/-- Two-sided order-unit bound: `-r • e ≤ y ≤ r • e` implies `|φ y| ≤ r`. -/
theorem abs_le_of_abs_le {e : Y} (φ : OrderUnitState Y e) {y : Y} {r : ℝ}
    (hlo : -r • e ≤ y) (hhi : y ≤ r • e) : |φ y| ≤ r := by
  have h1 : φ (-r • e) ≤ φ y := OrderHomClass.mono φ hlo
  have h2 : φ y ≤ φ (r • e) := OrderHomClass.mono φ hhi
  rw [map_smul, smul_eq_mul, map_unit, mul_one] at h1 h2
  exact abs_le.mpr ⟨h1, h2⟩

end OrderedAddMonoid

/-- Topology of pointwise convergence on `OrderUnitState Y e`, induced from `Y → ℝ`. -/
instance {e : Y} : TopologicalSpace (OrderUnitState Y e) :=
  TopologicalSpace.induced (fun φ : OrderUnitState Y e ↦ (φ : Y → ℝ)) inferInstance

/-- The coercion `OrderUnitState Y e → (Y → ℝ)` is topologically inducing. -/
theorem isInducing_coe {e : Y} :
    Topology.IsInducing (fun φ : OrderUnitState Y e ↦ (φ : Y → ℝ)) := ⟨rfl⟩

/-- The coercion `OrderUnitState Y e → (Y → ℝ)` is a topological embedding. -/
theorem isEmbedding_coe {e : Y} :
    Topology.IsEmbedding (fun φ : OrderUnitState Y e ↦ (φ : Y → ℝ)) :=
  ⟨isInducing_coe, DFunLike.coe_injective⟩

instance {e : Y} : T2Space (OrderUnitState Y e) := isEmbedding_coe.t2Space

/-- Pointwise evaluation `φ ↦ φ y` is continuous on `OrderUnitState Y e`. -/
theorem continuous_eval {e : Y} (y : Y) :
    Continuous (fun φ : OrderUnitState Y e ↦ φ y) :=
  (continuous_apply y).comp isInducing_coe.continuous

end OrderUnitState

end OrderUnitState

section OrderUnitStateSet

/-- The embedded image of `OrderUnitState Y e` inside `Y → ℝ`. -/
def orderUnitStateSet (Y : Type u) [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y]
    (e : Y) : Set (Y → ℝ) :=
  Set.range (fun φ : OrderUnitState Y e ↦ (φ : Y → ℝ))

variable {Y : Type u} [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y]

/-- Definitional unfolding of `VectorLattice.orderUnitStateSet`. -/
theorem orderUnitStateSet_def (e : Y) :
    orderUnitStateSet Y e = Set.range (fun φ : OrderUnitState Y e ↦ (φ : Y → ℝ)) := rfl

/-- Membership characterization for `VectorLattice.orderUnitStateSet`. -/
@[simp, grind =]
theorem mem_orderUnitStateSet_iff {e : Y} {f : Y → ℝ} :
    f ∈ orderUnitStateSet Y e ↔ ∃ φ : OrderUnitState Y e, (φ : Y → ℝ) = f := Iff.rfl

/-- Pointwise characterization of `VectorLattice.orderUnitStateSet` by additivity, real
homogeneity, positivity, and normalization at `e`. -/
theorem mem_orderUnitStateSet_iff_linear_nonneg_unit {e : Y} {f : Y → ℝ} :
    f ∈ orderUnitStateSet Y e ↔
      (∀ x y : Y, f (x + y) = f x + f y) ∧
      (∀ (c : ℝ) (x : Y), f (c • x) = c * f x) ∧
      (∀ y : Y, 0 ≤ y → 0 ≤ f y) ∧
      f e = 1 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨φ, rfl⟩
    exact ⟨fun x y ↦ map_add φ x y, fun c x ↦ by simp [smul_eq_mul],
      fun y hy ↦ φ.map_nonneg hy, φ.map_unit⟩
  · rintro ⟨hadd, hsmul, hpos, hunit⟩
    refine ⟨{
      toLinearMap := {
        toFun := f
        map_add' := hadd
        map_smul' := fun c x ↦ by simp [smul_eq_mul, hsmul c x]
      }
      map_nonneg' := fun _ hy ↦ hpos _ hy
      map_unit' := hunit
    }, rfl⟩

/-- `VectorLattice.orderUnitStateSet Y e` is convex in `Y → ℝ`. -/
theorem convex_orderUnitStateSet (e : Y) : Convex ℝ (orderUnitStateSet Y e) := by
  intro f₁ hf₁ f₂ hf₂ a b ha hb hab
  rw [mem_orderUnitStateSet_iff_linear_nonneg_unit] at hf₁ hf₂ ⊢
  refine ⟨fun x y ↦ ?_, fun c x ↦ ?_, fun y hy ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf₁.1 x y, hf₂.1 x y]
    ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf₁.2.1 c x, hf₂.2.1 c x]
    ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hf₁.2.2.1 y hy)) (mul_nonneg hb (hf₂.2.2.1 y hy))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf₁.2.2.2, hf₂.2.2.2]
    linarith

/-- `VectorLattice.orderUnitStateSet Y e` is closed in the product topology on `Y → ℝ`. -/
theorem isClosed_orderUnitStateSet (e : Y) : IsClosed (orderUnitStateSet Y e) := by
  have heq : orderUnitStateSet Y e =
      ((⋂ p : Y × Y, {f : Y → ℝ | f (p.1 + p.2) = f p.1 + f p.2}) ∩
        (⋂ p : ℝ × Y, {f : Y → ℝ | f (p.1 • p.2) = p.1 * f p.2})) ∩
        ((⋂ p : {y : Y // 0 ≤ y}, {f : Y → ℝ | 0 ≤ f p.1}) ∩
          {f : Y → ℝ | f e = 1}) := by
    ext f
    rw [mem_orderUnitStateSet_iff_linear_nonneg_unit]
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall, Prod.forall]
    tauto
  rw [heq]
  exact IsClosed.inter
    (IsClosed.inter
      (isClosed_iInter fun p ↦ isClosed_eq (continuous_apply (p.1 + p.2))
        ((continuous_apply p.1).add (continuous_apply p.2)))
      (isClosed_iInter fun p ↦ isClosed_eq (continuous_apply (p.1 • p.2))
        (continuous_const.mul (continuous_apply p.2))))
    (IsClosed.inter
      (isClosed_iInter fun p ↦ isClosed_le continuous_const (continuous_apply p.1))
      (isClosed_eq (continuous_apply e) continuous_const))

/-- On a subsingleton space `Y`, `OrderUnitState Y e` is empty because `φ e = φ 0 = 0 ≠ 1`. -/
theorem isEmpty_orderUnitState_of_subsingleton [Subsingleton Y] (e : Y) :
    IsEmpty (OrderUnitState Y e) := by
  refine ⟨fun φ ↦ ?_⟩
  have he0 : e = 0 := Subsingleton.elim e 0
  have h1 : φ e = 1 := φ.map_unit
  have h0 : φ e = 0 := (congrArg φ he0).trans (map_zero φ)
  exact zero_ne_one (h0.symm.trans h1)

section OrderUnitStateCompact

variable [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y]

/-- Tychonoff compactness: when `e` is an order unit, `VectorLattice.orderUnitStateSet Y e` is
compact in `Y → ℝ`. -/
theorem isCompact_orderUnitStateSet {e : Y} (he : IsOrderUnit e) :
    IsCompact (orderUnitStateSet Y e) := by
  classical
  let R : Y → ℝ := fun y ↦ (he.exists_abs_le y).choose
  have hR : ∀ y : Y, 0 ≤ R y ∧ -(R y) • e ≤ y ∧ y ≤ R y • e :=
    fun y ↦ (he.exists_abs_le y).choose_spec
  have hsub : orderUnitStateSet Y e ⊆ Set.pi Set.univ (fun y : Y ↦ Set.Icc (-(R y)) (R y)) := by
    rintro _ ⟨φ, rfl⟩ y -
    exact abs_le.mp (φ.abs_le_of_abs_le (hR y).2.1 (hR y).2.2)
  exact IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    (isClosed_orderUnitStateSet e) hsub

/-- When `e` is an order unit, `OrderUnitState Y e` is a compact topological space. -/
theorem compactSpace_orderUnitState {e : Y} (he : IsOrderUnit e) :
    CompactSpace (OrderUnitState Y e) := by
  refine ⟨OrderUnitState.isEmbedding_coe.isCompact_iff.mpr ?_⟩
  simpa [Set.image_univ, orderUnitStateSet_def] using isCompact_orderUnitStateSet he

/-- When `Y` is nontrivial and `e` is an order unit, `OrderUnitState Y e` is nonempty. -/
theorem nonempty_orderUnitState [Nontrivial Y] {e : Y} (he : IsOrderUnit e) :
    Nonempty (OrderUnitState Y e) := by
  obtain ⟨φ, hφ⟩ :=
    PositiveLinearMap.exists_isInvariantState (T := PositiveLinearMap.id ℝ Y) he rfl
  exact ⟨OrderUnitState.ofPositiveLinearMap φ hφ.map_unit⟩

/-- When `Y` is nontrivial and `e` is an order unit, `VectorLattice.orderUnitStateSet Y e` is
nonempty. -/
theorem nonempty_orderUnitStateSet [Nontrivial Y] {e : Y} (he : IsOrderUnit e) :
    (orderUnitStateSet Y e).Nonempty := by
  obtain ⟨φ⟩ := nonempty_orderUnitState he
  exact ⟨φ, φ, rfl⟩

end OrderUnitStateCompact

end OrderUnitStateSet

/-! ### Bridge to `Order.IsStrongOrderUnit` and `VectorLattice.OrderUnitSpectrum` -/

/-- Every real order unit `IsOrderUnit e` on a real vector lattice is a strong order unit in the
lattice-group sense `Order.IsStrongOrderUnit e`. -/
theorem isStrongOrderUnit_of_isOrderUnit {Y : Type u} [AddCommGroup Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y] {e : Y} (he : IsOrderUnit e) :
    Order.IsStrongOrderUnit e := by
  refine ⟨?_, fun y ↦ ?_⟩
  · obtain ⟨r, hr, hne⟩ := isOrderUnit_iff.mp he (-e)
    have hsum : (0 : Y) ≤ (1 + r) • e := by
      rw [add_smul, one_smul]
      exact neg_le_iff_add_nonneg'.mp hne
    have hpos : (0 : ℝ) < 1 + r := by linarith
    simpa [smul_smul, inv_mul_cancel₀ hpos.ne'] using
      smul_nonneg (inv_nonneg.mpr hpos.le) hsum
  · obtain ⟨r, hr, hy⟩ := isOrderUnit_iff.mp he |y|
    refine ⟨⌈r⌉₊, ?_⟩
    have hre : r • e ≤ (⌈r⌉₊ : ℝ) • e := by
      have h0e : (0 : Y) ≤ e := by
        obtain ⟨s, hs, hns⟩ := isOrderUnit_iff.mp he (-e)
        have hpos : (0 : ℝ) < 1 + s := by linarith
        have hsum : (0 : Y) ≤ (1 + s) • e := by
          rw [add_smul, one_smul]; exact neg_le_iff_add_nonneg'.mp hns
        simpa [smul_smul, inv_mul_cancel₀ hpos.ne'] using
          smul_nonneg (inv_nonneg.mpr hpos.le) hsum
      exact smul_le_smul_of_nonneg_right (Nat.le_ceil r) h0e
    simpa [Nat.cast_smul_eq_nsmul] using hy.trans hre

namespace OrderUnitSpectrum

/-- Every character `ω : OrderUnitSpectrum hu` defines a normalized positive `OrderUnitState`. -/
def toOrderUnitState {Y : Type u} [AddCommGroup Y] [Lattice Y]
    [Module ℝ Y] {e : Y} {hu : Order.IsStrongOrderUnit e} (ω : OrderUnitSpectrum hu) :
    OrderUnitState Y e where
  toLinearMap := ω.toRieszHom.toLinearMap
  map_nonneg' _ hy := by simpa [ω.map_zero] using ω.monotone hy
  map_unit' := ω.map_unit

/-- Coercion compatibility for `OrderUnitSpectrum.toOrderUnitState`. -/
@[simp, grind =]
theorem toOrderUnitState_apply {Y : Type u} [AddCommGroup Y] [Lattice Y]
    [Module ℝ Y] {e : Y} {hu : Order.IsStrongOrderUnit e} (ω : OrderUnitSpectrum hu) (y : Y) :
    ω.toOrderUnitState y = ω y := rfl

end OrderUnitSpectrum

/-! ### Extreme Points of the Order-Unit State Space -/

section ExtremePoints

variable {Y : Type u} [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y] [Module ℝ Y]
  [PosSMulMono ℝ Y]

omit [Module ℝ Y] [PosSMulMono ℝ Y] in
private lemma inf_add_le_add_inf {x y z : Y} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (x + y) ⊓ z ≤ (x ⊓ z) + (y ⊓ z) := by
  rw [add_inf, inf_add, inf_add]
  refine le_inf (le_inf inf_le_left ?_) (le_inf ?_ ?_)
  · exact inf_le_right.trans (le_add_of_nonneg_right hy)
  · exact inf_le_right.trans (le_add_of_nonneg_left hx)
  · exact inf_le_right.trans (le_add_of_nonneg_left hz)

omit [Module ℝ Y] [PosSMulMono ℝ Y] in
private lemma inf_nsmul_eq_zero {a b : Y} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ⊓ b = 0) :
    ∀ n : ℕ, b ⊓ (n • a) = 0
  | 0 => by simp [inf_of_le_right hb]
  | n + 1 => by
    have h0 : 0 ≤ b ⊓ ((n + 1) • a) := le_inf hb (nsmul_nonneg ha _)
    have h1 : b ⊓ ((n + 1) • a) ≤ (b ⊓ (n • a)) + (b ⊓ a) := by
      rw [succ_nsmul, inf_comm]
      exact (inf_add_le_add_inf (nsmul_nonneg ha n) ha hb).trans_eq
        (congrArg₂ (· + ·) (inf_comm _ _) (inf_comm _ _))
    have h2 : (b ⊓ (n • a)) + (b ⊓ a) = 0 := by
      rw [inf_nsmul_eq_zero ha hb hab n, inf_comm b a, hab, add_zero]
    exact le_antisymm (h1.trans_eq h2) h0

private lemma smul_real_of_addMonoidHom_nonneg (g : Y →+ ℝ) (hg : ∀ y : Y, 0 ≤ y → 0 ≤ g y)
    (c : ℝ) (y : Y) : g (c • y) = c * g y := by
  have hmono : Monotone g := fun u v huv ↦ by
    have hsub := hg (v - u) (sub_nonneg.mpr huv)
    rw [map_sub] at hsub
    linarith
  have hrat : ∀ (q : ℚ) (z : Y), g ((q : ℝ) • z) = (q : ℝ) * g z := fun q z ↦ by
    have hden_pos : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.den_pos
    have h1 : (q.den : ℕ) • ((q : ℝ) • z) = q.num • z := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Rat.cast_def,
        mul_div_cancel₀ _ hden_pos.ne', Int.cast_smul_eq_zsmul ℝ]
    have h2 := congrArg g h1
    rw [map_nsmul, map_zsmul, nsmul_eq_mul, zsmul_eq_mul, Rat.cast_def] at h2
    rw [Rat.cast_def, div_mul_eq_mul_div, eq_div_iff hden_pos.ne', mul_comm]
    exact h2
  have hnonneg : ∀ z : Y, 0 ≤ z → g (c • z) = c * g z := fun z hz ↦ by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    · have hδ : 0 < ε / (g z + 1) := div_pos hε (by linarith [hg z hz])
      obtain ⟨q, hcq, hqc⟩ := exists_rat_btwn (lt_add_of_pos_right c hδ)
      have hle : c • z ≤ (q : ℝ) • z := smul_le_smul_of_nonneg_right hcq.le hz
      have hgle := (hmono hle).trans_eq (hrat q z)
      have hmul : (q : ℝ) * g z < c * g z + ε := by
        have hmul1 : ((q : ℝ) - c) * g z < (ε / (g z + 1)) * (g z + 1) := by
          nlinarith [hg z hz]
        rw [div_mul_cancel₀ _ (by linarith [hg z hz])] at hmul1
        linarith
      linarith
    · have hδ : 0 < ε / (g z + 1) := div_pos hε (by linarith [hg z hz])
      obtain ⟨q, hcq, hqc⟩ := exists_rat_btwn (sub_lt_self c hδ)
      have hle : (q : ℝ) • z ≤ c • z := smul_le_smul_of_nonneg_right hqc.le hz
      have hgle := (hrat q z).symm.trans_le (hmono hle)
      have hmul : c * g z - ε < (q : ℝ) * g z := by
        have hmul1 : (c - (q : ℝ)) * g z < (ε / (g z + 1)) * (g z + 1) := by
          nlinarith [hg z hz]
        rw [div_mul_cancel₀ _ (by linarith [hg z hz])] at hmul1
        linarith
      linarith
  have hy_decomp : y = y⁺ - y⁻ := (posPart_sub_negPart y).symm
  calc
    g (c • y) = g (c • (y⁺ - y⁻)) := by rw [← hy_decomp]
    _ = g (c • y⁺ - c • y⁻) := by rw [smul_sub]
    _ = g (c • y⁺) - g (c • y⁻) := map_sub g _ _
    _ = c * g y⁺ - c * g y⁻ := by rw [hnonneg y⁺ (posPart_nonneg y), hnonneg y⁻ (negPart_nonneg y)]
    _ = c * (g y⁺ - g y⁻) := by ring
    _ = c * g (y⁺ - y⁻) := by rw [map_sub]
    _ = c * g y := by rw [← hy_decomp]

private lemma disjoint_vanish_of_mem_extremePoints {e : Y} (he : IsOrderUnit e)
    (φ : OrderUnitState Y e) (hφ : (φ : Y → ℝ) ∈ (orderUnitStateSet Y e).extremePoints ℝ)
    {a b : Y} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ⊓ b = 0) :
    φ a = 0 ∨ φ b = 0 := by
  by_contra hne
  push Not at hne
  have hφa_pos : 0 < φ a := lt_of_le_of_ne (φ.map_nonneg ha) (Ne.symm hne.1)
  have hφb_pos : 0 < φ b := lt_of_le_of_ne (φ.map_nonneg hb) (Ne.symm hne.2)
  let p : Y → ℝ := fun x ↦ sSup {r : ℝ | ∃ n : ℕ, r = φ (x ⊓ (n • a))}
  have hp_bdd : ∀ x : Y, 0 ≤ x → BddAbove {r : ℝ | ∃ n : ℕ, r = φ (x ⊓ (n • a))} := by
    intro x _
    refine ⟨φ x, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact OrderHomClass.mono φ inf_le_left
  have hp_ne : ∀ x : Y, {r : ℝ | ∃ n : ℕ, r = φ (x ⊓ (n • a))}.Nonempty :=
    fun x ↦ ⟨φ (x ⊓ (0 • a)), 0, rfl⟩
  have hp_nonneg : ∀ x : Y, 0 ≤ x → 0 ≤ p x := fun x hx ↦ by
    refine le_csSup (hp_bdd x hx) ⟨0, ?_⟩
    simp [inf_of_le_right hx]
  have hp_le : ∀ x : Y, 0 ≤ x → p x ≤ φ x := fun x hx ↦
    csSup_le (hp_ne x) fun _ ⟨n, hn⟩ ↦ hn ▸ OrderHomClass.mono φ inf_le_left
  have hp_add : ∀ x y : Y, 0 ≤ x → 0 ≤ y → p (x + y) = p x + p y := by
    intro x y hx hy
    refine le_antisymm ?_ ?_
    · refine csSup_le (hp_ne (x + y)) ?_
      rintro _ ⟨n, rfl⟩
      have hinf := inf_add_le_add_inf hx hy (nsmul_nonneg ha n)
      have hφ_le := OrderHomClass.mono φ hinf
      rw [map_add] at hφ_le
      have hx_le : φ (x ⊓ (n • a)) ≤ p x := le_csSup (hp_bdd x hx) ⟨n, rfl⟩
      have hy_le : φ (y ⊓ (n • a)) ≤ p y := le_csSup (hp_bdd y hy) ⟨n, rfl⟩
      linarith
    · rw [← le_sub_iff_add_le]
      refine csSup_le (hp_ne x) ?_
      rintro _ ⟨n, rfl⟩
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
      refine csSup_le (hp_ne y) ?_
      rintro _ ⟨m, rfl⟩
      have hinf_le : (x ⊓ (n • a)) + (y ⊓ (m • a)) ≤ (x + y) ⊓ ((n + m) • a) := by
        refine le_inf (add_le_add inf_le_left inf_le_left) ?_
        rw [add_nsmul]
        exact add_le_add inf_le_right inf_le_right
      have hφ_le := OrderHomClass.mono φ hinf_le
      rw [map_add] at hφ_le
      have hp_xy : φ ((x + y) ⊓ ((n + m) • a)) ≤ p (x + y) :=
        le_csSup (hp_bdd (x + y) (add_nonneg hx hy)) ⟨n + m, rfl⟩
      linarith
  let ψfun : Y → ℝ := fun y ↦ p y⁺ - p y⁻
  have hψ_diff : ∀ {y u v : Y}, 0 ≤ u → 0 ≤ v → y = u - v → ψfun y = p u - p v := by
    intro y u v hu hv hyuv
    have hpos_neg : y⁺ + v = y⁻ + u := by
      have h1 : y⁺ - y⁻ = u - v := (posPart_sub_negPart y).trans hyuv
      rw [sub_eq_sub_iff_add_eq_add] at h1
      exact h1.trans (add_comm u y⁻)
    have hadd1 := hp_add y⁺ v (posPart_nonneg y) hv
    have hadd2 := hp_add y⁻ u (negPart_nonneg y) hu
    rw [hpos_neg] at hadd1
    have hsum : p y⁺ + p v = p y⁻ + p u := hadd1.symm.trans hadd2
    dsimp [ψfun]
    linarith
  have hψ_add : ∀ x y : Y, ψfun (x + y) = ψfun x + ψfun y := fun x y ↦ by
    have hxy : x + y = (x⁺ + y⁺) - (x⁻ + y⁻) := by
      have hx' : x = x⁺ - x⁻ := (posPart_sub_negPart x).symm
      have hy' : y = y⁺ - y⁻ := (posPart_sub_negPart y).symm
      conv_lhs => rw [hx', hy']
      abel
    have h1 := hψ_diff (add_nonneg (posPart_nonneg x) (posPart_nonneg y))
      (add_nonneg (negPart_nonneg x) (negPart_nonneg y)) hxy
    rw [hp_add x⁺ y⁺ (posPart_nonneg x) (posPart_nonneg y),
      hp_add x⁻ y⁻ (negPart_nonneg x) (negPart_nonneg y)] at h1
    dsimp [ψfun] at *
    linarith
  have hψ_nonneg : ∀ y : Y, 0 ≤ y → 0 ≤ ψfun y := fun y hy ↦ by
    have hdiff := hψ_diff hy le_rfl (sub_zero y).symm
    have hp0 : p 0 = 0 := le_antisymm (hp_le 0 le_rfl |>.trans_eq (map_zero φ))
      (hp_nonneg 0 le_rfl)
    rw [hdiff, hp0, sub_zero]
    exact hp_nonneg y hy
  have hψ_le : ∀ y : Y, 0 ≤ y → ψfun y ≤ φ y := fun y hy ↦ by
    have hdiff := hψ_diff hy le_rfl (sub_zero y).symm
    have hp0 : p 0 = 0 := le_antisymm (hp_le 0 le_rfl |>.trans_eq (map_zero φ))
      (hp_nonneg 0 le_rfl)
    rw [hdiff, hp0, sub_zero]
    exact hp_le y hy
  let ψhom : Y →+ ℝ := AddMonoidHom.mk' ψfun hψ_add
  let ψlin : Y →ₗ[ℝ] ℝ := {
    toFun := ψfun
    map_add' := hψ_add
    map_smul' := fun c y ↦ by
      change ψhom (c • y) = c * ψhom y
      exact smul_real_of_addMonoidHom_nonneg ψhom hψ_nonneg c y
  }
  have hψa : ψlin a = φ a := by
    have hdiff := hψ_diff ha le_rfl (sub_zero a).symm
    have hp0 : p 0 = 0 := le_antisymm (hp_le 0 le_rfl |>.trans_eq (map_zero φ))
      (hp_nonneg 0 le_rfl)
    have hpa1 : φ a ≤ p a := le_csSup (hp_bdd a ha) ⟨1, by simp⟩
    have hpa2 : p a ≤ φ a := hp_le a ha
    change ψfun a = φ a
    rw [hdiff, hp0, sub_zero]
    exact le_antisymm hpa2 hpa1
  have hψb : ψlin b = 0 := by
    have hdiff := hψ_diff hb le_rfl (sub_zero b).symm
    have hp0 : p 0 = 0 := le_antisymm (hp_le 0 le_rfl |>.trans_eq (map_zero φ))
      (hp_nonneg 0 le_rfl)
    have hpb : p b = 0 := by
      refine le_antisymm (csSup_le (hp_ne b) ?_) (hp_nonneg b hb)
      rintro _ ⟨n, rfl⟩
      rw [inf_nsmul_eq_zero ha hb hab n, map_zero]
    change ψfun b = 0
    rw [hdiff, hp0, sub_zero, hpb]
  have hψe_nonneg : 0 ≤ ψlin e := hψ_nonneg e he.nonneg
  have hψe_le : ψlin e ≤ 1 := (hψ_le e he.nonneg).trans_eq φ.map_unit
  have hψe_pos : 0 < ψlin e := by
    obtain ⟨r, -, har⟩ := isOrderUnit_iff.mp he a
    have hr_le : ψlin a ≤ r * ψlin e := by
      have h1 : ψlin a ≤ ψlin (r • e) := by
        have hsub := hψ_nonneg (r • e - a) (sub_nonneg.mpr har)
        change 0 ≤ ψfun (r • e - a) at hsub
        have hsub' : ψlin (r • e) - ψlin a = ψfun (r • e - a) := by
          change ψlin (r • e) - ψlin a = ψlin (r • e - a); rw [map_sub]
        linarith
      simpa [map_smul, smul_eq_mul] using h1
    by_contra hle
    have h0 : ψlin e = 0 := le_antisymm (not_lt.mp hle) hψe_nonneg
    rw [h0, mul_zero, hψa] at hr_le
    linarith
  have hψe_lt : ψlin e < 1 := by
    obtain ⟨r, -, hbr⟩ := isOrderUnit_iff.mp he b
    have hsub_pos : ∀ y : Y, 0 ≤ y → 0 ≤ φ y - ψlin y := fun y hy ↦ sub_nonneg.mpr (hψ_le y hy)
    have hr_le : φ b - ψlin b ≤ r * (φ e - ψlin e) := by
      have h1 := hsub_pos (r • e - b) (sub_nonneg.mpr hbr)
      rw [map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1
      linarith
    rw [φ.map_unit, hψb, sub_zero] at hr_le
    by_contra hge
    have h1 : ψlin e = 1 := le_antisymm hψe_le (not_lt.mp hge)
    rw [h1, sub_self, mul_zero] at hr_le
    linarith
  set t : ℝ := ψlin e
  have ht0 : 0 < t := hψe_pos
  have ht1 : 0 < 1 - t := sub_pos.mpr hψe_lt
  let φ₁ : OrderUnitState Y e := {
    toLinearMap := t⁻¹ • ψlin
    map_nonneg' := fun y hy ↦ by
      change 0 ≤ t⁻¹ * ψfun y
      exact mul_nonneg (inv_nonneg.mpr ht0.le) (hψ_nonneg y hy)
    map_unit' := by simp [t, inv_mul_cancel₀ ht0.ne']
  }
  let φ₂ : OrderUnitState Y e := {
    toLinearMap := (1 - t)⁻¹ • (φ.toLinearMap - ψlin)
    map_nonneg' := fun y hy ↦ by
      have hsub : 0 ≤ φ y - ψlin y := sub_nonneg.mpr (hψ_le y hy)
      simpa [smul_eq_mul] using mul_nonneg (inv_nonneg.mpr ht1.le) hsub
    map_unit' := by
      simp only [LinearMap.smul_apply, LinearMap.sub_apply, OrderUnitState.coe_toLinearMap,
        OrderUnitState.map_unit, smul_eq_mul]
      exact inv_mul_cancel₀ ht1.ne'
  }
  have hseg : (φ : Y → ℝ) ∈ openSegment ℝ (φ₁ : Y → ℝ) (φ₂ : Y → ℝ) := by
    refine ⟨t, 1 - t, ht0, ht1, by ring, ?_⟩
    ext y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hφ₁y : φ₁ y = t⁻¹ * ψlin y := rfl
    have hφ₂y : φ₂ y = (1 - t)⁻¹ * (φ y - ψlin y) := rfl
    rw [hφ₁y, hφ₂y]
    have h1 : t * (t⁻¹ * ψlin y) = ψlin y := by
      rw [← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul]
    have h2 : (1 - t) * ((1 - t)⁻¹ * (φ y - ψlin y)) = φ y - ψlin y := by
      rw [← mul_assoc, mul_inv_cancel₀ ht1.ne', one_mul]
    linarith
  have hφ₁ : (φ₁ : Y → ℝ) = (φ : Y → ℝ) :=
    hφ.2 ⟨φ₁, rfl⟩ ⟨φ₂, rfl⟩ hseg
  have hbot : φ₁ b = φ b := congrFun hφ₁ b
  have hφ₁b : φ₁ b = 0 := by
    change t⁻¹ * ψlin b = 0
    rw [hψb, mul_zero]
  rw [hφ₁b] at hbot
  exact hφb_pos.ne hbot

/-- Every extreme point of `VectorLattice.orderUnitStateSet Y e` preserves binary suprema and hence
defines a point of `VectorLattice.OrderUnitSpectrum`. -/
theorem isLatticeHom_of_mem_extremePoints {e : Y} (he : IsOrderUnit e)
    (φ : OrderUnitState Y e) (hφ : (φ : Y → ℝ) ∈ (orderUnitStateSet Y e).extremePoints ℝ)
    (x y : Y) : φ (x ⊔ y) = φ x ⊔ φ y := by
  have hposPart : ∀ w : Y, φ w⁺ = (φ w)⁺ := fun w ↦ by
    rcases disjoint_vanish_of_mem_extremePoints he φ hφ (posPart_nonneg w) (negPart_nonneg w)
        (posPart_inf_negPart_eq_zero w) with hw1 | hw2
    · have hw_nonpos : φ w ≤ 0 := by
        have hdecomp : w = w⁺ - w⁻ := (posPart_sub_negPart w).symm
        calc
          φ w = φ (w⁺ - w⁻) := by rw [← hdecomp]
          _ = φ w⁺ - φ w⁻ := map_sub φ _ _
          _ = -φ w⁻ := by rw [hw1, zero_sub]
          _ ≤ 0 := neg_nonpos.mpr (φ.map_nonneg (negPart_nonneg w))
      rw [hw1, posPart_eq_zero.mpr hw_nonpos]
    · have hw_nonneg : 0 ≤ φ w := by
        have hdecomp : w = w⁺ - w⁻ := (posPart_sub_negPart w).symm
        calc
          0 ≤ φ w⁺ := φ.map_nonneg (posPart_nonneg w)
          _ = φ w⁺ - φ w⁻ := by rw [hw2, sub_zero]
          _ = φ (w⁺ - w⁻) := (map_sub φ _ _).symm
          _ = φ w := by rw [← hdecomp]
      rw [posPart_eq_self.mpr hw_nonneg]
      have hdecomp : w = w⁺ - w⁻ := (posPart_sub_negPart w).symm
      calc
        φ w⁺ = φ w⁺ - φ w⁻ := by rw [hw2, sub_zero]
        _ = φ (w⁺ - w⁻) := (map_sub φ _ _).symm
        _ = φ w := by rw [← hdecomp]
  have hsup : x ⊔ y = x + (y - x)⁺ := by
    rw [posPart_def, add_sup, add_zero, add_sub_cancel, sup_comm]
  rw [hsup, map_add, hposPart (y - x), map_sub]
  exact (sup_eq_add_posPart_sub (φ y) (φ x)).symm.trans (sup_comm (φ y) (φ x))


/-- The extreme points of `VectorLattice.orderUnitStateSet Y e` are contained in the image of the
canonical `VectorLattice.OrderUnitSpectrum (isStrongOrderUnit_of_isOrderUnit he)`. -/
theorem extremePoints_orderUnitStateSet_subset {e : Y} (he : IsOrderUnit e) :
    (orderUnitStateSet Y e).extremePoints ℝ ⊆
      Set.range (fun ω : OrderUnitSpectrum (isStrongOrderUnit_of_isOrderUnit he) ↦ (ω : Y → ℝ)) :=
  fun _ hf ↦ by
    obtain ⟨φ, rfl⟩ := extremePoints_subset hf
    exact ⟨{ toLinearMap := φ.toLinearMap
             map_sup' := isLatticeHom_of_mem_extremePoints he φ hf
             map_unit' := φ.map_unit }, rfl⟩

end ExtremePoints

/-! ### The Kakutani–Krein–Yosida Representation Theorem -/

/-- **Kakutani–Krein–Yosida Representation Theorem**: every Archimedean real vector lattice `Y`
with strong order unit `e` (`IsOrderUnit e`) admits a compact Hausdorff space `Ω` (namely
`OrderUnitSpectrum (isStrongOrderUnit_of_isOrderUnit he)`) and a unit-preserving, bipositive,
injective Riesz homomorphism `J : Y →ₗ[ℝ] C(Ω, ℝ)` with uniformly dense range. -/
theorem exists_rieszHom_continuousMap_dense {Y : Type u} [AddCommGroup Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y] [IsArchimedeanLatticeGroup Y]
    (e : Y) (he : IsOrderUnit e) :
    ∃ (Ω : Type u) (_ : TopologicalSpace Ω) (_ : CompactSpace Ω) (_ : T2Space Ω)
      (J : Y →ₗ[ℝ] C(Ω, ℝ)),
      (∀ x y, J (x ⊔ y) = J x ⊔ J y) ∧
      (∀ x y, J (x ⊓ y) = J x ⊓ J y) ∧
      J e = 1 ∧
      (∀ y, 0 ≤ J y ↔ 0 ≤ y) ∧
      Function.Injective J ∧
      DenseRange J := by
  let hu : Order.IsStrongOrderUnit e := isStrongOrderUnit_of_isOrderUnit he
  refine ⟨OrderUnitSpectrum hu, inferInstance, inferInstance, inferInstance,
    (kreinKakutaniMap hu).toLinearMap,
    fun x y ↦ map_sup (kreinKakutaniMap hu) x y,
    fun x y ↦ map_inf (kreinKakutaniMap hu) x y,
    kreinKakutaniMap_unit hu,
    fun y ↦ ?_,
    kreinKakutaniMap_injective hu,
    denseRange_kreinKakutaniMap hu⟩
  simpa only [PaperLib.RieszHom.coe_toLinearMap, map_zero] using
    kreinKakutaniMap_le_iff hu (x := 0) (y := y)

/-! ### Non-Vacuity and Separation Witnesses on `ℝ × ℝ` -/

section Witnesses

/-- First coordinate projection `(x, y) ↦ x` as an `OrderUnitState` on `(ℝ × ℝ, (1, 1))`. -/
def fstOrderUnitState : OrderUnitState (ℝ × ℝ) (1, 1) where
  toLinearMap := LinearMap.fst ℝ ℝ ℝ
  map_nonneg' _ hp := hp.1
  map_unit' := rfl

/-- Second coordinate projection `(x, y) ↦ y` as an `OrderUnitState` on `(ℝ × ℝ, (1, 1))`. -/
def sndOrderUnitState : OrderUnitState (ℝ × ℝ) (1, 1) where
  toLinearMap := LinearMap.snd ℝ ℝ ℝ
  map_nonneg' _ hp := hp.2
  map_unit' := rfl

/-- Symmetric coordinate average `(x, y) ↦ (x + y) / 2` as an `OrderUnitState` on
`(ℝ × ℝ, (1, 1))`. -/
noncomputable def avgOrderUnitState : OrderUnitState (ℝ × ℝ) (1, 1) where
  toLinearMap := (2⁻¹ : ℝ) • (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ)
  map_nonneg' p hp := by
    have hp1 : 0 ≤ p.1 := hp.1
    have hp2 : 0 ≤ p.2 := hp.2
    change (2⁻¹ : ℝ) * (p.1 + p.2) ≥ 0
    linarith
  map_unit' := by norm_num

/-- Evaluation of `VectorLattice.fstOrderUnitState`. -/
@[simp, grind =]
theorem fstOrderUnitState_apply (p : ℝ × ℝ) : fstOrderUnitState p = p.1 := rfl

/-- Evaluation of `VectorLattice.sndOrderUnitState`. -/
@[simp, grind =]
theorem sndOrderUnitState_apply (p : ℝ × ℝ) : sndOrderUnitState p = p.2 := rfl

/-- Evaluation of `VectorLattice.avgOrderUnitState`. -/
@[simp, grind =]
theorem avgOrderUnitState_apply (p : ℝ × ℝ) : avgOrderUnitState p = (2⁻¹ : ℝ) * (p.1 + p.2) := rfl


/-- `avgOrderUnitState` does not preserve `⊔` and is a strict midpoint of `fstOrderUnitState` and
`sndOrderUnitState` (hence not an extreme point). -/
theorem avgOrderUnitState_not_spectrum_and_midpoint :
    avgOrderUnitState ((1, 0) ⊔ (0, 1)) ≠
      avgOrderUnitState (1, 0) ⊔ avgOrderUnitState (0, 1) ∧
    (avgOrderUnitState : (ℝ × ℝ) → ℝ) =
      (2⁻¹ : ℝ) • (fstOrderUnitState : (ℝ × ℝ) → ℝ) +
        (2⁻¹ : ℝ) • (sndOrderUnitState : (ℝ × ℝ) → ℝ) := by
  refine ⟨?_, ?_⟩
  · have hsup : ((1, 0) : ℝ × ℝ) ⊔ (0, 1) = (1, 1) := by ext <;> norm_num
    rw [hsup]
    simp only [avgOrderUnitState_apply]
    norm_num
  · ext p
    simp [avgOrderUnitState_apply]
    ring


/-- Concrete non-vacuity witness pairing `fstOrderUnitState` and `sndOrderUnitState` with the
canonical two-point spectrum `fstOrderUnitSpectrum ≠ sndOrderUnitSpectrum` and `kreinKakutaniMap`
on `(ℝ × ℝ, (1, 1))`. -/
theorem kakutaniKreinYosida_prod_real_witness :
    fstOrderUnitSpectrum.toOrderUnitState = fstOrderUnitState ∧
    sndOrderUnitSpectrum.toOrderUnitState = sndOrderUnitState ∧
    Function.Injective (kreinKakutaniMap isStrongOrderUnit_one_one_realProd) ∧
    DenseRange (kreinKakutaniMap isStrongOrderUnit_one_one_realProd) :=
  ⟨OrderUnitState.ext fun _ ↦ rfl,
    OrderUnitState.ext fun _ ↦ rfl,
    kreinKakutaniMap_injective isStrongOrderUnit_one_one_realProd,
    denseRange_kreinKakutaniMap isStrongOrderUnit_one_one_realProd⟩

end Witnesses

end VectorLattice
