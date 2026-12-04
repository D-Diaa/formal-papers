module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.Basic

import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Lattice

/-!
# Closed-Interval Clamping and Unit-Interval Projection

This module develops a reusable, universe-polymorphic API for the closed-interval clamping map
`LinearOrder.clampIcc a b x = max a (min b x)` on an arbitrary linear order, together with its
real-valued specialization `Real.clampIcc` and unit-interval clamping map `Real.clampUnit`.

In contrast to `Set.projIcc`, which returns a subtype element in `Set.Icc a b` and requires a
proof `a ≤ b` at every call site, `clampIcc a b x` is ambient-valued and unconditionally defined.
Whenever `a ≤ b`, it agrees identically with `(Set.projIcc a b h x : α)` and provides the
metric/order-theoretic projection onto `[a, b]`.

## Main declarations

* `LinearOrder.clampIcc`, `LinearOrder.clampIcc_def`, `LinearOrder.clampIcc_eq_min_max`,
  `LinearOrder.coe_projIcc_eq_clampIcc`, `LinearOrder.clampIcc_eq_coe_projIcc`:
  definition of ambient-valued clamping, commutativity of `max`/`min` for `a ≤ b`, and
  identification with `Set.projIcc`.
* `LinearOrder.le_clampIcc`, `LinearOrder.clampIcc_le`, `LinearOrder.clampIcc_mem_Icc`,
  `LinearOrder.clampIcc_of_le_left`, `LinearOrder.clampIcc_of_right_le`,
  `LinearOrder.clampIcc_of_mem_Icc`, `LinearOrder.clampIcc_left`, `LinearOrder.clampIcc_right`,
  `LinearOrder.clampIcc_self`, `LinearOrder.clampIcc_clampIcc`,
  `LinearOrder.clampIcc_eq_self_iff`, `LinearOrder.clampIcc_eq_left_iff`,
  `LinearOrder.clampIcc_eq_right_iff`:
  range bounds, idempotence, endpoint evaluations, and fixed-point / saturation characterizations.
* `LinearOrder.monotone_clampIcc`, `LinearOrder.clampIcc_le_clampIcc`,
  `LinearOrder.clampIcc_le_clampIcc_of_le`, `LinearOrder.strictMonoOn_clampIcc`,
  `LinearOrder.range_clampIcc`, `LinearOrder.mapsTo_clampIcc`:
  monotonicity, joint monotonicity in endpoints and argument, strict monotonicity on `[a, b]`,
  and exact range.
* `LinearOrder.clampIcc_add_const`, `LinearOrder.clampIcc_sub_const`, `LinearOrder.clampIcc_neg`,
  `LinearOrder.abs_clampIcc_sub_clampIcc_le`, `LinearOrder.abs_sub_clampIcc_le`,
  `LinearOrder.clampIcc_mul_of_nonneg`, `LinearOrder.clampIcc_mul_of_nonpos`:
  translation, negation, 1-Lipschitz contraction, distance reduction to points in `[a, b]`, and
  positive/negative scaling in ordered additive groups and ordered rings.
* `LinearOrder.continuous_clampIcc`, `LinearOrder.measurable_clampIcc`:
  global continuity in order topologies and measurability under measurable lattice operations.
* `Real.clampIcc`, `Real.clampIcc_def`, `Real.clampIcc_eq_linearOrder`,
  `Real.lipschitzWith_clampIcc`, `Real.sq_sub_clampIcc_le`, `Real.clampIcc_affine_of_nonneg`,
  `Real.clampIcc_symm_abs`, `Real.clampIcc_symm_neg`, `Real.clampIcc_eq_affine_clampUnit`:
  real-valued clamping API including `1`-Lipschitzness, squared-distance contraction, affine
  equivariance, symmetric clamping, and affine reduction to `[0, 1]`.
* `Real.clampUnit`, `Real.clampUnit_def`, `Real.clampUnit_one_sub`,
  `Real.lipschitzWith_clampUnit`:
  specialized unit-interval clamping API.
-/

public section

namespace LinearOrder

section Order

variable {α : Type*} [LinearOrder α]

/-- Ambient-valued clamping of `x` to the closed interval `[a, b]`, defined by
`max a (min b x)`. -/
def clampIcc (a b x : α) : α :=
  max a (min b x)

/-- Definitional formula for `LinearOrder.clampIcc`. -/
theorem clampIcc_def (a b x : α) : clampIcc a b x = max a (min b x) := by
  rfl

/-- When `a ≤ b`, clamping commutes `max` and `min`: `max a (min b x) = min b (max a x)`. -/
theorem clampIcc_eq_min_max {a b : α} (h : a ≤ b) (x : α) :
    clampIcc a b x = min b (max a x) := by
  rw [clampIcc_def, max_min_distrib_left, max_eq_right h]

/-- Coercion of `Set.projIcc a b h x` to the ambient linear order equals `clampIcc a b x`. -/
theorem coe_projIcc_eq_clampIcc {a b : α} (h : a ≤ b) (x : α) :
    (Set.projIcc a b h x : α) = clampIcc a b x := by
  rfl

/-- `clampIcc a b x` agrees with the coercion of `Set.projIcc a b h x` whenever `a ≤ b`. -/
theorem clampIcc_eq_coe_projIcc {a b : α} (h : a ≤ b) (x : α) :
    clampIcc a b x = (Set.projIcc a b h x : α) := by
  rfl

/-- Clamping is bounded below by the left endpoint `a`. -/
theorem le_clampIcc (a b x : α) : a ≤ clampIcc a b x :=
  le_max_left a (min b x)

/-- When `a ≤ b`, clamping is bounded above by the right endpoint `b`. -/
theorem clampIcc_le {a b : α} (h : a ≤ b) (x : α) : clampIcc a b x ≤ b := by
  rw [clampIcc_def]
  exact max_le h (min_le_left b x)

/-- When `a ≤ b`, `clampIcc a b x` belongs to `Set.Icc a b`. -/
theorem clampIcc_mem_Icc {a b : α} (h : a ≤ b) (x : α) : clampIcc a b x ∈ Set.Icc a b :=
  ⟨le_clampIcc a b x, clampIcc_le h x⟩

/-- Clamping any `x ≤ a` yields the left endpoint `a` (for `a ≤ b`). -/
theorem clampIcc_of_le_left {a b x : α} (h : a ≤ b) (hx : x ≤ a) : clampIcc a b x = a := by
  rw [clampIcc_eq_coe_projIcc h, Set.projIcc_of_le_left h hx]

/-- Clamping any `x ≥ b` yields the right endpoint `b` (for `a ≤ b`). -/
theorem clampIcc_of_right_le {a b x : α} (h : a ≤ b) (hx : b ≤ x) : clampIcc a b x = b := by
  rw [clampIcc_eq_coe_projIcc h, Set.projIcc_of_right_le h hx]

/-- Clamping leaves every element of `Set.Icc a b` fixed. -/
theorem clampIcc_of_mem_Icc {a b x : α} (hx : x ∈ Set.Icc a b) : clampIcc a b x = x := by
  rw [clampIcc_def, min_eq_right hx.2, max_eq_right hx.1]

/-- Evaluation of `clampIcc a b` at the left endpoint `a` (for `a ≤ b`). -/
@[simp, grind =]
theorem clampIcc_left {a b : α} (h : a ≤ b) : clampIcc a b a = a :=
  clampIcc_of_le_left h le_rfl

/-- Evaluation of `clampIcc a b` at the right endpoint `b` (for `a ≤ b`). -/
@[simp, grind =]
theorem clampIcc_right {a b : α} (h : a ≤ b) : clampIcc a b b = b :=
  clampIcc_of_right_le h le_rfl

/-- Clamping to a degenerate singleton interval `[a, a]` is constantly `a`. -/
@[simp, grind =]
theorem clampIcc_self (a x : α) : clampIcc a a x = a := by
  rw [clampIcc_def]
  exact max_eq_left (min_le_left a x)

/-- Idempotence of `clampIcc a b` for `a ≤ b`. -/
@[simp, grind =]
theorem clampIcc_clampIcc {a b : α} (h : a ≤ b) (x : α) :
    clampIcc a b (clampIcc a b x) = clampIcc a b x :=
  clampIcc_of_mem_Icc (clampIcc_mem_Icc h x)

/-- Fixed-point characterization: for `a ≤ b`, `clampIcc a b x = x` iff `x ∈ Set.Icc a b`. -/
theorem clampIcc_eq_self_iff {a b x : α} (h : a ≤ b) :
    clampIcc a b x = x ↔ x ∈ Set.Icc a b :=
  ⟨fun hx ↦ hx ▸ clampIcc_mem_Icc h x, clampIcc_of_mem_Icc⟩

/-- Left-saturation characterization: for `a < b`, `clampIcc a b x = a` iff `x ≤ a`. -/
theorem clampIcc_eq_left_iff {a b x : α} (h : a < b) : clampIcc a b x = a ↔ x ≤ a := by
  constructor
  · intro hx
    rw [clampIcc_def] at hx
    have hmin : min b x ≤ a := le_of_max_le_right hx.le
    rcases min_le_iff.mp hmin with hba | hxa
    · exact absurd hba (not_le.mpr h)
    · exact hxa
  · exact clampIcc_of_le_left h.le

/-- Right-saturation characterization: for `a < b`, `clampIcc a b x = b` iff `b ≤ x`. -/
theorem clampIcc_eq_right_iff {a b x : α} (h : a < b) : clampIcc a b x = b ↔ b ≤ x := by
  constructor
  · intro hx
    rw [clampIcc_eq_min_max h.le] at hx
    have hmax : b ≤ max a x := by
      rw [← hx]
      exact min_le_right b (max a x)
    rcases le_max_iff.mp hmax with hba | hbx
    · exact absurd hba (not_le.mpr h)
    · exact hbx
  · exact clampIcc_of_right_le h.le

/-- `clampIcc a b` is monotone in its argument. -/
theorem monotone_clampIcc (a b : α) : Monotone (clampIcc a b) := by
  intro x y hxy
  rw [clampIcc_def, clampIcc_def]
  exact max_le_max_left a (min_le_min_left b hxy)

/-- Pointwise monotonicity of `clampIcc a b`. -/
theorem clampIcc_le_clampIcc {a b x y : α} (hxy : x ≤ y) :
    clampIcc a b x ≤ clampIcc a b y :=
  monotone_clampIcc a b hxy

/-- Joint monotonicity of `clampIcc` in the left endpoint, right endpoint, and argument. -/
theorem clampIcc_le_clampIcc_of_le {a₁ a₂ b₁ b₂ x₁ x₂ : α}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hx : x₁ ≤ x₂) :
    clampIcc a₁ b₁ x₁ ≤ clampIcc a₂ b₂ x₂ := by
  rw [clampIcc_def, clampIcc_def]
  exact max_le_max ha (min_le_min hb hx)

/-- `clampIcc a b` is strictly increasing on `Set.Icc a b`. -/
theorem strictMonoOn_clampIcc (a b : α) : StrictMonoOn (clampIcc a b) (Set.Icc a b) := by
  intro x hx y hy hxy
  rwa [clampIcc_of_mem_Icc hx, clampIcc_of_mem_Icc hy]

/-- For `a ≤ b`, the range of `clampIcc a b` is precisely `Set.Icc a b`. -/
theorem range_clampIcc {a b : α} (h : a ≤ b) : Set.range (clampIcc a b) = Set.Icc a b := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact clampIcc_mem_Icc h x
  · intro hy
    exact ⟨y, clampIcc_of_mem_Icc hy⟩

/-- For `a ≤ b`, `clampIcc a b` maps `Set.univ` into `Set.Icc a b`. -/
theorem mapsTo_clampIcc {a b : α} (h : a ≤ b) :
    Set.MapsTo (clampIcc a b) Set.univ (Set.Icc a b) :=
  fun x _ ↦ clampIcc_mem_Icc h x

end Order

section OrderedAddCommGroup

variable {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]

/-- Translation equivariance of `clampIcc` under addition of a constant. -/
theorem clampIcc_add_const (a b c x : α) :
    clampIcc (a + c) (b + c) (x + c) = clampIcc a b x + c := by
  rw [clampIcc_def, clampIcc_def, min_add_add_right, max_add_add_right]

/-- Translation equivariance of `clampIcc` under subtraction of a constant. -/
theorem clampIcc_sub_const (a b c x : α) :
    clampIcc (a - c) (b - c) (x - c) = clampIcc a b x - c := by
  simpa only [sub_eq_add_neg] using clampIcc_add_const a b (-c) x

/-- Negation equivariance of `clampIcc` for `a ≤ b`. -/
theorem clampIcc_neg {a b : α} (h : a ≤ b) (x : α) :
    clampIcc (-b) (-a) (-x) = -clampIcc a b x := by
  have hneg : -b ≤ -a := neg_le_neg h
  rcases le_total x a with hxa | hax
  · rw [clampIcc_of_le_left h hxa, clampIcc_of_right_le hneg (neg_le_neg hxa)]
  · rcases le_total b x with hbx | hxb
    · rw [clampIcc_of_right_le h hbx, clampIcc_of_le_left hneg (neg_le_neg hbx)]
    · rw [clampIcc_of_mem_Icc ⟨hax, hxb⟩,
        clampIcc_of_mem_Icc ⟨neg_le_neg hxb, neg_le_neg hax⟩]

private lemma clampIcc_sub_clampIcc_le_of_le (a b : α) {x y : α} (hxy : x ≤ y) :
    clampIcc a b y - clampIcc a b x ≤ y - x := by
  rw [sub_le_iff_le_add', ← clampIcc_add_const]
  have hd : 0 ≤ y - x := sub_nonneg.mpr hxy
  have h1 : a ≤ a + (y - x) := le_add_of_nonneg_right hd
  have h2 : b ≤ b + (y - x) := le_add_of_nonneg_right hd
  have h3 : y ≤ x + (y - x) := by rw [add_sub_cancel]
  exact clampIcc_le_clampIcc_of_le h1 h2 h3

/-- `clampIcc a b` is `1`-Lipschitz with respect to the absolute value on any ordered additive
abelian group. -/
theorem abs_clampIcc_sub_clampIcc_le (a b x y : α) :
    |clampIcc a b x - clampIcc a b y| ≤ |x - y| := by
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm (clampIcc a b x), abs_sub_comm x,
      abs_of_nonneg (sub_nonneg.mpr (clampIcc_le_clampIcc hxy)),
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact clampIcc_sub_clampIcc_le_of_le a b hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr (clampIcc_le_clampIcc hyx)),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact clampIcc_sub_clampIcc_le_of_le a b hyx

/-- Clamping never increases the distance to any point `y ∈ Set.Icc a b`. -/
theorem abs_sub_clampIcc_le {a b x y : α} (hy : y ∈ Set.Icc a b) :
    |y - clampIcc a b x| ≤ |y - x| := by
  simpa only [clampIcc_of_mem_Icc hy] using abs_clampIcc_sub_clampIcc_le a b y x

end OrderedAddCommGroup

section OrderedRing

variable {α : Type*} [Ring α] [LinearOrder α] [IsOrderedRing α]

/-- Nonnegative left-scaling equivariance of `clampIcc`. -/
theorem clampIcc_mul_of_nonneg {a b c : α} (hc : 0 ≤ c) (x : α) :
    clampIcc (c * a) (c * b) (c * x) = c * clampIcc a b x := by
  rw [clampIcc_def, clampIcc_def, mul_max_of_nonneg _ _ hc, mul_min_of_nonneg _ _ hc]

/-- Nonpositive left-scaling reverses the endpoints of `clampIcc` when `a ≤ b`. -/
theorem clampIcc_mul_of_nonpos {a b c : α} (h : a ≤ b) (hc : c ≤ 0) (x : α) :
    clampIcc (c * b) (c * a) (c * x) = c * clampIcc a b x := by
  have hcb : c * b ≤ c * a := mul_le_mul_of_nonpos_left h hc
  rcases le_total x a with hxa | hax
  · rw [clampIcc_of_le_left h hxa,
      clampIcc_of_right_le hcb (mul_le_mul_of_nonpos_left hxa hc)]
  · rcases le_total b x with hbx | hxb
    · rw [clampIcc_of_right_le h hbx,
        clampIcc_of_le_left hcb (mul_le_mul_of_nonpos_left hbx hc)]
    · rw [clampIcc_of_mem_Icc ⟨hax, hxb⟩,
        clampIcc_of_mem_Icc
          ⟨mul_le_mul_of_nonpos_left hxb hc, mul_le_mul_of_nonpos_left hax hc⟩]

end OrderedRing

section Regularity

/-- `clampIcc a b` is globally continuous in any order topology. -/
@[continuity, fun_prop]
theorem continuous_clampIcc {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
    (a b : α) : Continuous (clampIcc a b) := by
  have h : clampIcc a b = fun x ↦ max a (min b x) := funext (clampIcc_def a b)
  rw [h]
  exact continuous_const.max (continuous_const.min continuous_id)

/-- `clampIcc a b` is measurable whenever binary `sup` and `inf` are measurable. -/
@[fun_prop]
theorem measurable_clampIcc {α : Type*} [LinearOrder α] [MeasurableSpace α]
    [MeasurableSup₂ α] [MeasurableInf₂ α] (a b : α) : Measurable (clampIcc a b) := by
  have h : clampIcc a b = (fun _ ↦ a) ⊔ ((fun _ ↦ b) ⊓ id) := funext (clampIcc_def a b)
  rw [h]
  exact measurable_const.sup (measurable_const.inf measurable_id)

end Regularity

end LinearOrder

namespace Real

/-- Clamping of a real number `x` to the closed interval `[a, b]`, defined by
`max a (min b x)`. -/
noncomputable def clampIcc (a b x : ℝ) : ℝ :=
  LinearOrder.clampIcc a b x

/-- Definitional formula for `Real.clampIcc`. -/
theorem clampIcc_def (a b x : ℝ) : clampIcc a b x = max a (min b x) := by
  rfl

/-- Identification of `Real.clampIcc` with the polymorphic `LinearOrder.clampIcc`. -/
theorem clampIcc_eq_linearOrder (a b x : ℝ) : clampIcc a b x = LinearOrder.clampIcc a b x := by
  rfl

/-- For `a ≤ b`, `Real.clampIcc a b x = min b (max a x)`. -/
theorem clampIcc_eq_min_max {a b : ℝ} (h : a ≤ b) (x : ℝ) :
    clampIcc a b x = min b (max a x) :=
  LinearOrder.clampIcc_eq_min_max h x

/-- Coercion of `Set.projIcc a b h x` to `ℝ` equals `Real.clampIcc a b x`. -/
theorem coe_projIcc_eq_clampIcc {a b : ℝ} (h : a ≤ b) (x : ℝ) :
    (Set.projIcc a b h x : ℝ) = clampIcc a b x := by
  rfl

/-- `Real.clampIcc a b x` agrees with `(Set.projIcc a b h x : ℝ)` whenever `a ≤ b`. -/
theorem clampIcc_eq_coe_projIcc {a b : ℝ} (h : a ≤ b) (x : ℝ) :
    clampIcc a b x = (Set.projIcc a b h x : ℝ) := by
  rfl

/-- `Real.clampIcc a b x` is bounded below by `a`. -/
theorem le_clampIcc (a b x : ℝ) : a ≤ clampIcc a b x :=
  LinearOrder.le_clampIcc a b x

/-- For `a ≤ b`, `Real.clampIcc a b x` is bounded above by `b`. -/
theorem clampIcc_le {a b : ℝ} (h : a ≤ b) (x : ℝ) : clampIcc a b x ≤ b :=
  LinearOrder.clampIcc_le h x

/-- For `a ≤ b`, `Real.clampIcc a b x` lies in `Set.Icc a b`. -/
theorem clampIcc_mem_Icc {a b : ℝ} (h : a ≤ b) (x : ℝ) : clampIcc a b x ∈ Set.Icc a b :=
  LinearOrder.clampIcc_mem_Icc h x

/-- Clamping any real number `x ≤ a` yields `a` (for `a ≤ b`). -/
theorem clampIcc_of_le_left {a b x : ℝ} (h : a ≤ b) (hx : x ≤ a) : clampIcc a b x = a :=
  LinearOrder.clampIcc_of_le_left h hx

/-- Clamping any real number `x ≥ b` yields `b` (for `a ≤ b`). -/
theorem clampIcc_of_right_le {a b x : ℝ} (h : a ≤ b) (hx : b ≤ x) : clampIcc a b x = b :=
  LinearOrder.clampIcc_of_right_le h hx

/-- Clamping leaves every element of `Set.Icc a b` fixed. -/
theorem clampIcc_of_mem_Icc {a b x : ℝ} (hx : x ∈ Set.Icc a b) : clampIcc a b x = x :=
  LinearOrder.clampIcc_of_mem_Icc hx

/-- Evaluation of `Real.clampIcc a b` at `a` (for `a ≤ b`). -/
@[simp, grind =]
theorem clampIcc_left {a b : ℝ} (h : a ≤ b) : clampIcc a b a = a :=
  LinearOrder.clampIcc_left h

/-- Evaluation of `Real.clampIcc a b` at `b` (for `a ≤ b`). -/
@[simp, grind =]
theorem clampIcc_right {a b : ℝ} (h : a ≤ b) : clampIcc a b b = b :=
  LinearOrder.clampIcc_right h

/-- Clamping to `[a, a]` is constantly `a`. -/
@[simp, grind =]
theorem clampIcc_self (a x : ℝ) : clampIcc a a x = a :=
  LinearOrder.clampIcc_self a x

/-- Idempotence of `Real.clampIcc a b` for `a ≤ b`. -/
@[simp, grind =]
theorem clampIcc_clampIcc {a b : ℝ} (h : a ≤ b) (x : ℝ) :
    clampIcc a b (clampIcc a b x) = clampIcc a b x :=
  LinearOrder.clampIcc_clampIcc h x

/-- Fixed-point characterization for `Real.clampIcc` when `a ≤ b`. -/
theorem clampIcc_eq_self_iff {a b x : ℝ} (h : a ≤ b) :
    clampIcc a b x = x ↔ x ∈ Set.Icc a b :=
  LinearOrder.clampIcc_eq_self_iff h

/-- Left-saturation characterization for `Real.clampIcc` when `a < b`. -/
theorem clampIcc_eq_left_iff {a b x : ℝ} (h : a < b) : clampIcc a b x = a ↔ x ≤ a :=
  LinearOrder.clampIcc_eq_left_iff h

/-- Right-saturation characterization for `Real.clampIcc` when `a < b`. -/
theorem clampIcc_eq_right_iff {a b x : ℝ} (h : a < b) : clampIcc a b x = b ↔ b ≤ x :=
  LinearOrder.clampIcc_eq_right_iff h

/-- `Real.clampIcc a b` is globally monotone. -/
theorem monotone_clampIcc (a b : ℝ) : Monotone (clampIcc a b) :=
  LinearOrder.monotone_clampIcc a b

/-- `Real.clampIcc a b` is strictly increasing on `Set.Icc a b`. -/
theorem strictMonoOn_clampIcc (a b : ℝ) : StrictMonoOn (clampIcc a b) (Set.Icc a b) :=
  LinearOrder.strictMonoOn_clampIcc a b

/-- For `a ≤ b`, the range of `Real.clampIcc a b` is `Set.Icc a b`. -/
theorem range_clampIcc {a b : ℝ} (h : a ≤ b) : Set.range (clampIcc a b) = Set.Icc a b :=
  LinearOrder.range_clampIcc h

/-- `Real.clampIcc a b` is `1`-Lipschitz in absolute value. -/
theorem abs_clampIcc_sub_clampIcc_le (a b x y : ℝ) :
    |clampIcc a b x - clampIcc a b y| ≤ |x - y| :=
  LinearOrder.abs_clampIcc_sub_clampIcc_le a b x y

/-- `Real.clampIcc a b` is globally `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_clampIcc (a b : ℝ) : LipschitzWith 1 (clampIcc a b) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using
    abs_clampIcc_sub_clampIcc_le a b x y

/-- Clamping does not increase distance to any point `y ∈ Set.Icc a b`. -/
theorem abs_sub_clampIcc_le {a b x y : ℝ} (hy : y ∈ Set.Icc a b) :
    |y - clampIcc a b x| ≤ |y - x| :=
  LinearOrder.abs_sub_clampIcc_le hy

/-- Clamping does not increase squared distance to any point `y ∈ Set.Icc a b`. -/
theorem sq_sub_clampIcc_le {a b x y : ℝ} (hy : y ∈ Set.Icc a b) :
    (y - clampIcc a b x) ^ 2 ≤ (y - x) ^ 2 :=
  sq_le_sq.mpr (abs_sub_clampIcc_le hy)

/-- `Real.clampIcc a b` is globally continuous. -/
@[continuity, fun_prop]
theorem continuous_clampIcc (a b : ℝ) : Continuous (clampIcc a b) :=
  LinearOrder.continuous_clampIcc a b

/-- `Real.clampIcc a b` is Borel measurable. -/
@[fun_prop]
theorem measurable_clampIcc (a b : ℝ) : Measurable (clampIcc a b) :=
  LinearOrder.measurable_clampIcc a b

/-- Translation equivariance of `Real.clampIcc` under addition of a constant. -/
theorem clampIcc_add_const (a b c x : ℝ) :
    clampIcc (a + c) (b + c) (x + c) = clampIcc a b x + c :=
  LinearOrder.clampIcc_add_const a b c x

/-- Translation equivariance of `Real.clampIcc` under subtraction of a constant. -/
theorem clampIcc_sub_const (a b c x : ℝ) :
    clampIcc (a - c) (b - c) (x - c) = clampIcc a b x - c :=
  LinearOrder.clampIcc_sub_const a b c x

/-- Negation equivariance of `Real.clampIcc` for `a ≤ b`. -/
theorem clampIcc_neg {a b : ℝ} (h : a ≤ b) (x : ℝ) :
    clampIcc (-b) (-a) (-x) = -clampIcc a b x :=
  LinearOrder.clampIcc_neg h x

/-- Nonnegative scaling equivariance of `Real.clampIcc`. -/
theorem clampIcc_mul_of_nonneg {a b c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    clampIcc (c * a) (c * b) (c * x) = c * clampIcc a b x :=
  LinearOrder.clampIcc_mul_of_nonneg hc x

/-- Nonpositive scaling reverses the endpoints of `Real.clampIcc` when `a ≤ b`. -/
theorem clampIcc_mul_of_nonpos {a b c : ℝ} (h : a ≤ b) (hc : c ≤ 0) (x : ℝ) :
    clampIcc (c * b) (c * a) (c * x) = c * clampIcc a b x :=
  LinearOrder.clampIcc_mul_of_nonpos h hc x

/-- Affine equivariance of `Real.clampIcc` for any slope `c ≥ 0` and shift `d`. -/
theorem clampIcc_affine_of_nonneg {a b c d : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    clampIcc (c * a + d) (c * b + d) (c * x + d) = c * clampIcc a b x + d := by
  rw [clampIcc_add_const, clampIcc_mul_of_nonneg hc]

/-- Symmetric clamping to `[-M, M]` for `M ≥ 0` is an odd function of `x`. -/
theorem clampIcc_symm_neg {M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    clampIcc (-M) M (-x) = -clampIcc (-M) M x := by
  have h : -M ≤ M := by linarith
  simpa only [neg_neg] using clampIcc_neg h x

/-- For `M ≥ 0`, the absolute value of `clampIcc (-M) M x` equals `min M |x|`. -/
theorem clampIcc_symm_abs {M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    |clampIcc (-M) M x| = min M |x| := by
  have h : -M ≤ M := by linarith
  rcases le_total x (-M) with hx1 | hx1
  · rw [clampIcc_of_le_left h hx1, abs_neg, abs_of_nonneg hM,
      abs_of_nonpos (le_trans hx1 (by linarith)), min_eq_left (by linarith)]
  · rcases le_total M x with hx2 | hx2
    · rw [clampIcc_of_right_le h hx2, abs_of_nonneg hM,
        abs_of_nonneg (le_trans hM hx2), min_eq_left hx2]
    · rw [clampIcc_of_mem_Icc ⟨hx1, hx2⟩, min_eq_right (abs_le.mpr ⟨hx1, hx2⟩)]

/-- Clamping of a real number `x` to the closed unit interval `[0, 1]`. -/
noncomputable def clampUnit (x : ℝ) : ℝ :=
  clampIcc 0 1 x

/-- Definitional formula for `Real.clampUnit` in terms of `Real.clampIcc`. -/
theorem clampUnit_def (x : ℝ) : clampUnit x = clampIcc 0 1 x := by
  rfl

/-- Explicit `max`/`min` formula for `Real.clampUnit`. -/
theorem clampUnit_eq_max_min (x : ℝ) : clampUnit x = max 0 (min 1 x) := by
  rfl

/-- Explicit `min`/`max` formula for `Real.clampUnit`. -/
theorem clampUnit_eq_min_max (x : ℝ) : clampUnit x = min 1 (max 0 x) :=
  clampIcc_eq_min_max zero_le_one x

/-- Coercion of `Set.projIcc (0 : ℝ) 1 zero_le_one x` to `ℝ` equals `Real.clampUnit x`. -/
theorem coe_projIcc_zero_one_eq_clampUnit (x : ℝ) :
    (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) = clampUnit x := by
  rfl

/-- `Real.clampUnit x` agrees with `(Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ)`. -/
theorem clampUnit_eq_coe_projIcc (x : ℝ) :
    clampUnit x = (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) := by
  rfl

/-- Affine reduction of `Real.clampIcc a b` (for `a < b`) to `Real.clampUnit`. -/
theorem clampIcc_eq_affine_clampUnit {a b : ℝ} (h : a < b) (x : ℝ) :
    clampIcc a b x = a + (b - a) * clampUnit ((x - a) / (b - a)) := by
  have hba : 0 < b - a := sub_pos.mpr h
  rw [clampUnit_def, add_comm, ← clampIcc_affine_of_nonneg hba.le]
  have h1 : (b - a) * 0 + a = a := by ring
  have h2 : (b - a) * 1 + a = b := by ring
  have h3 : (b - a) * ((x - a) / (b - a)) + a = x := by
    rw [mul_div_cancel₀ _ hba.ne']
    ring
  rw [h1, h2, h3]

/-- Evaluation `clampUnit 0 = 0`. -/
@[simp, grind =]
theorem clampUnit_zero : clampUnit 0 = 0 :=
  clampIcc_left zero_le_one

/-- Evaluation `clampUnit 1 = 1`. -/
@[simp, grind =]
theorem clampUnit_one : clampUnit 1 = 1 :=
  clampIcc_right zero_le_one

/-- Idempotence of `Real.clampUnit`. -/
@[simp, grind =]
theorem clampUnit_clampUnit (x : ℝ) : clampUnit (clampUnit x) = clampUnit x :=
  clampIcc_clampIcc zero_le_one x

/-- `Real.clampUnit x = 0` for every `x ≤ 0`. -/
@[grind =]
theorem clampUnit_of_nonpos {x : ℝ} (hx : x ≤ 0) : clampUnit x = 0 :=
  clampIcc_of_le_left zero_le_one hx

/-- `Real.clampUnit x = 1` for every `1 ≤ x`. -/
@[grind =]
theorem clampUnit_of_one_le {x : ℝ} (hx : 1 ≤ x) : clampUnit x = 1 :=
  clampIcc_of_right_le zero_le_one hx

/-- `Real.clampUnit` fixes every point in `[0, 1]`. -/
@[grind =]
theorem clampUnit_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : clampUnit x = x :=
  clampIcc_of_mem_Icc hx

/-- `Real.clampUnit x` is always nonnegative. -/
theorem clampUnit_nonneg (x : ℝ) : 0 ≤ clampUnit x :=
  le_clampIcc 0 1 x

/-- `Real.clampUnit x` is always at most `1`. -/
theorem clampUnit_le_one (x : ℝ) : clampUnit x ≤ 1 :=
  clampIcc_le zero_le_one x

/-- `Real.clampUnit x` always lies in `Set.Icc (0 : ℝ) 1`. -/
theorem clampUnit_mem_Icc (x : ℝ) : clampUnit x ∈ Set.Icc (0 : ℝ) 1 :=
  clampIcc_mem_Icc zero_le_one x

/-- Fixed-point characterization: `clampUnit x = x` iff `x ∈ Set.Icc (0 : ℝ) 1`. -/
theorem clampUnit_eq_self_iff (x : ℝ) : clampUnit x = x ↔ x ∈ Set.Icc (0 : ℝ) 1 :=
  clampIcc_eq_self_iff zero_le_one

/-- Left-saturation characterization: `clampUnit x = 0` iff `x ≤ 0`. -/
theorem clampUnit_eq_zero_iff (x : ℝ) : clampUnit x = 0 ↔ x ≤ 0 :=
  clampIcc_eq_left_iff zero_lt_one

/-- Right-saturation characterization: `clampUnit x = 1` iff `1 ≤ x`. -/
theorem clampUnit_eq_one_iff (x : ℝ) : clampUnit x = 1 ↔ 1 ≤ x :=
  clampIcc_eq_right_iff zero_lt_one

/-- Reflection symmetry `clampUnit (1 - x) = 1 - clampUnit x`. -/
@[simp, grind =]
theorem clampUnit_one_sub (x : ℝ) : clampUnit (1 - x) = 1 - clampUnit x := by
  have h1 := clampIcc_add_const (-1 : ℝ) 0 1 (-x)
  have h2 : clampIcc (-1 : ℝ) 0 (-x) = -clampUnit x := by
    simpa only [neg_zero, clampUnit_def] using clampIcc_neg (a := (0 : ℝ)) (b := 1) zero_le_one x
  have hl : clampUnit (1 - x) = clampIcc (-1 + 1) (0 + 1) (-x + 1) := by
    rw [clampUnit_def]
    congr 1 <;> ring
  rw [hl, h1, h2]
  ring

/-- `Real.clampUnit` is globally monotone. -/
theorem monotone_clampUnit : Monotone clampUnit :=
  monotone_clampIcc 0 1

/-- `Real.clampUnit` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_clampUnit : StrictMonoOn clampUnit (Set.Icc 0 1) :=
  strictMonoOn_clampIcc 0 1

/-- The range of `Real.clampUnit` is `Set.Icc (0 : ℝ) 1`. -/
theorem range_clampUnit : Set.range clampUnit = Set.Icc (0 : ℝ) 1 :=
  range_clampIcc zero_le_one

/-- `Real.clampUnit` is globally `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_clampUnit : LipschitzWith 1 clampUnit :=
  lipschitzWith_clampIcc 0 1

/-- `Real.clampUnit` is `1`-Lipschitz in absolute value. -/
theorem abs_clampUnit_sub_clampUnit_le (x y : ℝ) : |clampUnit x - clampUnit y| ≤ |x - y| :=
  abs_clampIcc_sub_clampIcc_le 0 1 x y

/-- `Real.clampUnit` does not increase distance to any point `y ∈ Set.Icc (0 : ℝ) 1`. -/
theorem abs_sub_clampUnit_le {x y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |y - clampUnit x| ≤ |y - x| :=
  abs_sub_clampIcc_le hy

/-- `Real.clampUnit` is globally continuous. -/
@[continuity, fun_prop]
theorem continuous_clampUnit : Continuous clampUnit :=
  continuous_clampIcc 0 1

/-- `Real.clampUnit` is Borel measurable. -/
@[fun_prop]
theorem measurable_clampUnit : Measurable clampUnit :=
  measurable_clampIcc 0 1

end Real
