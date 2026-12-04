module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.Order.Monotone

/-!
# S-Shaped Functions

This module develops the structural, topological, order-theoretic, and measure-theoretic theory
of real-valued S-shaped functions on compact intervals $[a, b] \subseteq \mathbb{R}$, with special
attention to $[0, 1]$. A function $f : \mathbb{R} \to \mathbb{R}$ is S-shaped on $[a, b]$ with
inflection point $m \in [a, b]$ if $f$ is nondecreasing on $[a, b]$, convex on $[a, m]$, and
concave on $[m, b]$.

## Main declarations

- Core predicates, classes, and inflection-point extrema: `ProbabilityTheory.IsSShapedOn`,
  `ProbabilityTheory.sShapedClassOn`, `ProbabilityTheory.IsSShapedAt`,
  `ProbabilityTheory.sShapedClassAt`, `ProbabilityTheory.IsSShaped`,
  `ProbabilityTheory.sShapedClass`, `ProbabilityTheory.inflectionPointsOn`,
  `ProbabilityTheory.inflectionPoints`, `ProbabilityTheory.smallestInflectionPoint`,
  `ProbabilityTheory.largestInflectionPoint`.
- Cone, boundary, and union structure: `ProbabilityTheory.isSShapedOn_const`,
  `ProbabilityTheory.isSShapedOn_affine_of_nonneg`, `ProbabilityTheory.IsSShapedOn.add`,
  `ProbabilityTheory.IsSShapedOn.smul`, `ProbabilityTheory.IsSShapedOn.add_const`,
  `ProbabilityTheory.convex_sShapedClassOn`, `ProbabilityTheory.convex_sShapedClassAt`,
  `ProbabilityTheory.nonempty_sShapedClassOn`, `ProbabilityTheory.isSShapedOn_left_iff`,
  `ProbabilityTheory.isSShapedOn_right_iff`, `ProbabilityTheory.sShapedClass_eq_iUnion`.
- Endpoint and secant bounds: `ProbabilityTheory.IsSShapedOn.le_of_mem_Icc`,
  `ProbabilityTheory.IsSShapedOn.abs_le_max`,
  `ProbabilityTheory.IsSShapedOn.left_endpoint_secant_bound`,
  `ProbabilityTheory.IsSShapedOn.left_endpoint_secant_bound_of_mem_Icc`,
  `ProbabilityTheory.IsSShapedOn.right_endpoint_secant_bound`,
  `ProbabilityTheory.IsSShapedOn.right_endpoint_secant_bound_of_mem_Icc`.
- Continuity and inflection-point structure:
  `ProbabilityTheory.IsSShapedOn.continuousOn_diff_singleton`,
  `ProbabilityTheory.IsSShapedOn.continuousOn_iff_continuousWithinAt`,
  `ProbabilityTheory.IsSShapedOn.continuousOn_of_ne`,
  `ProbabilityTheory.IsSShapedOn.affine_on_inflectionPoints`,
  `ProbabilityTheory.convex_inflectionPointsOn`, `ProbabilityTheory.isClosed_inflectionPointsOn`,
  `ProbabilityTheory.isCompact_inflectionPointsOn`,
  `ProbabilityTheory.smallestInflectionPoint_mem`,
  `ProbabilityTheory.largestInflectionPoint_mem`, `ProbabilityTheory.inflectionPoints_eq_Icc`.
- Measurability, $L^p$ membership, and examples:
  `ProbabilityTheory.IsSShapedOn.aestronglyMeasurable_of_measure_compl_zero`,
  `ProbabilityTheory.IsSShapedOn.memLp_of_measure_compl_zero`,
  `ProbabilityTheory.isSShapedAt_step`, `ProbabilityTheory.not_continuousWithinAt_step`,
  `ProbabilityTheory.isSShapedAt_logistic`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Core definitions and unfolding API -/

/-- A function $f : \mathbb{R} \to \mathbb{R}$ is S-shaped on $[a, b]$ with inflection point
$m \in [a, b]$ if it is nondecreasing on $[a, b]$, convex on $[a, m]$, and concave on $[m, b]$. -/
def IsSShapedOn (a b m : ℝ) (f : ℝ → ℝ) : Prop :=
  m ∈ Set.Icc a b ∧ MonotoneOn f (Set.Icc a b) ∧
    ConvexOn ℝ (Set.Icc a m) f ∧ ConcaveOn ℝ (Set.Icc m b) f

/-- Definitional expansion of `ProbabilityTheory.IsSShapedOn`. -/
theorem isSShapedOn_def (a b m : ℝ) (f : ℝ → ℝ) :
    IsSShapedOn a b m f ↔
      m ∈ Set.Icc a b ∧ MonotoneOn f (Set.Icc a b) ∧
        ConvexOn ℝ (Set.Icc a m) f ∧ ConcaveOn ℝ (Set.Icc m b) f := Iff.rfl

/-- An S-shaped function on $[a, b]$ with inflection point $m$ satisfies $m \in [a, b]$. -/
theorem IsSShapedOn.mem_Icc {a b m : ℝ} {f : ℝ → ℝ} (hf : IsSShapedOn a b m f) :
    m ∈ Set.Icc a b := hf.1

/-- An S-shaped function on $[a, b]$ with inflection point $m$ satisfies $a \le b$. -/
theorem IsSShapedOn.le_end {a b m : ℝ} {f : ℝ → ℝ} (hf : IsSShapedOn a b m f) : a ≤ b :=
  hf.1.1.trans hf.1.2

/-- An S-shaped function on $[a, b]$ is monotone on $[a, b]$. -/
theorem IsSShapedOn.monotoneOn {a b m : ℝ} {f : ℝ → ℝ} (hf : IsSShapedOn a b m f) :
    MonotoneOn f (Set.Icc a b) := hf.2.1

/-- An S-shaped function on $[a, b]$ with inflection point $m$ is convex on $[a, m]$. -/
theorem IsSShapedOn.convexOn {a b m : ℝ} {f : ℝ → ℝ} (hf : IsSShapedOn a b m f) :
    ConvexOn ℝ (Set.Icc a m) f := hf.2.2.1

/-- An S-shaped function on $[a, b]$ with inflection point $m$ is concave on $[m, b]$. -/
theorem IsSShapedOn.concaveOn {a b m : ℝ} {f : ℝ → ℝ} (hf : IsSShapedOn a b m f) :
    ConcaveOn ℝ (Set.Icc m b) f := hf.2.2.2

/-- The class of all functions S-shaped on $[a, b]$ with inflection point $m$. -/
def sShapedClassOn (a b m : ℝ) : Set (ℝ → ℝ) := {f | IsSShapedOn a b m f}

/-- Definitional expansion of `ProbabilityTheory.sShapedClassOn`. -/
theorem sShapedClassOn_def (a b m : ℝ) : sShapedClassOn a b m = {f | IsSShapedOn a b m f} := by rfl

/-- Membership characterization for `ProbabilityTheory.sShapedClassOn`. -/
@[simp, grind =]
theorem mem_sShapedClassOn_iff (a b m : ℝ) (f : ℝ → ℝ) :
    f ∈ sShapedClassOn a b m ↔ IsSShapedOn a b m f := Iff.rfl

/-- A function $f : \mathbb{R} \to \mathbb{R}$ is S-shaped at $m \in [0, 1]$ on $[0, 1]$. -/
def IsSShapedAt (m : ℝ) (f : ℝ → ℝ) : Prop := IsSShapedOn 0 1 m f

/-- Definitional expansion of `ProbabilityTheory.IsSShapedAt`. -/
theorem isSShapedAt_def (m : ℝ) (f : ℝ → ℝ) : IsSShapedAt m f ↔ IsSShapedOn 0 1 m f := Iff.rfl

/-- The class of functions S-shaped on $[0, 1]$ with inflection point $m$. -/
def sShapedClassAt (m : ℝ) : Set (ℝ → ℝ) := {f | IsSShapedAt m f}

/-- Definitional expansion of `ProbabilityTheory.sShapedClassAt`. -/
theorem sShapedClassAt_def (m : ℝ) : sShapedClassAt m = {f | IsSShapedAt m f} := by rfl

/-- Membership characterization for `ProbabilityTheory.sShapedClassAt`. -/
@[simp, grind =]
theorem mem_sShapedClassAt_iff (m : ℝ) (f : ℝ → ℝ) :
    f ∈ sShapedClassAt m ↔ IsSShapedAt m f := Iff.rfl

/-- A function $f : \mathbb{R} \to \mathbb{R}$ is S-shaped on $[0, 1]$ if it has an inflection
point $m \in [0, 1]$. -/
def IsSShaped (f : ℝ → ℝ) : Prop := ∃ m, IsSShapedAt m f

/-- Definitional expansion of `ProbabilityTheory.IsSShaped`. -/
theorem isSShaped_def (f : ℝ → ℝ) : IsSShaped f ↔ ∃ m, IsSShapedAt m f := Iff.rfl

/-- The class of all S-shaped functions on $[0, 1]$. -/
def sShapedClass : Set (ℝ → ℝ) := {f | IsSShaped f}

/-- Definitional expansion of `ProbabilityTheory.sShapedClass`. -/
theorem sShapedClass_def : sShapedClass = {f | IsSShaped f} := by rfl

/-- Membership characterization for `ProbabilityTheory.sShapedClass`. -/
@[simp, grind =]
theorem mem_sShapedClass_iff (f : ℝ → ℝ) : f ∈ sShapedClass ↔ IsSShaped f := Iff.rfl

/-- The set of all valid inflection points of $f$ on $[a, b]$. -/
def inflectionPointsOn (a b : ℝ) (f : ℝ → ℝ) : Set ℝ := {m | IsSShapedOn a b m f}

/-- Definitional expansion of `ProbabilityTheory.inflectionPointsOn`. -/
theorem inflectionPointsOn_def (a b : ℝ) (f : ℝ → ℝ) :
    inflectionPointsOn a b f = {m | IsSShapedOn a b m f} := by rfl

/-- Membership characterization for `ProbabilityTheory.inflectionPointsOn`. -/
@[simp, grind =]
theorem mem_inflectionPointsOn_iff (a b m : ℝ) (f : ℝ → ℝ) :
    m ∈ inflectionPointsOn a b f ↔ IsSShapedOn a b m f := Iff.rfl

/-- The set of all valid inflection points of $f$ on $[0, 1]$. -/
def inflectionPoints (f : ℝ → ℝ) : Set ℝ := inflectionPointsOn 0 1 f

/-- Definitional expansion of `ProbabilityTheory.inflectionPoints`. -/
theorem inflectionPoints_def (f : ℝ → ℝ) : inflectionPoints f = inflectionPointsOn 0 1 f := by rfl

/-- Membership characterization for `ProbabilityTheory.inflectionPoints`. -/
@[simp, grind =]
theorem mem_inflectionPoints_iff (m : ℝ) (f : ℝ → ℝ) :
    m ∈ inflectionPoints f ↔ IsSShapedAt m f := Iff.rfl

/-- The smallest inflection point of $f$ on $[0, 1]$. -/
noncomputable def smallestInflectionPoint (f : ℝ → ℝ) : ℝ := sInf (inflectionPoints f)

/-- Definitional expansion of `ProbabilityTheory.smallestInflectionPoint`. -/
theorem smallestInflectionPoint_def (f : ℝ → ℝ) :
    smallestInflectionPoint f = sInf (inflectionPoints f) := by rfl

/-- The largest inflection point of $f$ on $[0, 1]$. -/
noncomputable def largestInflectionPoint (f : ℝ → ℝ) : ℝ := sSup (inflectionPoints f)

/-- Definitional expansion of `ProbabilityTheory.largestInflectionPoint`. -/
theorem largestInflectionPoint_def (f : ℝ → ℝ) :
    largestInflectionPoint f = sSup (inflectionPoints f) := by rfl

/-! ### Private algebraic helpers -/

private theorem convexOn_Icc_self (a : ℝ) (f : ℝ → ℝ) : ConvexOn ℝ (Set.Icc a a) f := by
  refine ⟨convex_Icc a a, fun x hx y hy u v _ _ huv ↦ ?_⟩
  rw [le_antisymm hx.2 hx.1, le_antisymm hy.2 hy.1]
  simp [smul_eq_mul, ← add_mul, huv]

private theorem concaveOn_Icc_self (a : ℝ) (f : ℝ → ℝ) : ConcaveOn ℝ (Set.Icc a a) f := by
  refine ⟨convex_Icc a a, fun x hx y hy u v _ _ huv ↦ ?_⟩
  rw [le_antisymm hx.2 hx.1, le_antisymm hy.2 hy.1]
  simp [smul_eq_mul, ← add_mul, huv]

private theorem convexOn_secant_le {a m x : ℝ} {f : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Icc a m) f) (ham : a < m) (hx : x ∈ Set.Icc a m) :
    f x ≤ (m - x) / (m - a) * f a + (x - a) / (m - a) * f m := by
  have hma : 0 < m - a := sub_pos.mpr ham
  have huv : (m - x) / (m - a) + (x - a) / (m - a) = 1 := by field_simp; ring
  have hcomb : ((m - x) / (m - a)) • a + ((x - a) / (m - a)) • m = x := by
    simp only [smul_eq_mul]; field_simp; ring
  have h := hconv.2 ⟨le_rfl, ham.le⟩ ⟨ham.le, le_rfl⟩
    (div_nonneg (by linarith [hx.2]) hma.le) (div_nonneg (by linarith [hx.1]) hma.le) huv
  rw [hcomb] at h
  simpa only [smul_eq_mul] using h

private theorem concaveOn_secant_ge {m b y : ℝ} {f : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Set.Icc m b) f) (hmb : m < b) (hy : y ∈ Set.Icc m b) :
    (b - y) / (b - m) * f m + (y - m) / (b - m) * f b ≤ f y := by
  have hbm : 0 < b - m := sub_pos.mpr hmb
  have huv : (b - y) / (b - m) + (y - m) / (b - m) = 1 := by field_simp; ring
  have hcomb : ((b - y) / (b - m)) • m + ((y - m) / (b - m)) • b = y := by
    simp only [smul_eq_mul]; field_simp; ring
  have h := hconc.2 ⟨le_rfl, hmb.le⟩ ⟨hmb.le, le_rfl⟩
    (div_nonneg (by linarith [hy.2]) hbm.le) (div_nonneg (by linarith [hy.1]) hbm.le) huv
  rw [hcomb] at h
  simpa only [smul_eq_mul] using h

/-! ### Cone and algebraic structure -/

/-- Every constant function is S-shaped on $[a, b]$ at any $m \in [a, b]$. -/
theorem isSShapedOn_const {a b m : ℝ} (hm : m ∈ Set.Icc a b) (c : ℝ) :
    IsSShapedOn a b m (fun _ ↦ c) :=
  ⟨hm, monotoneOn_const, convexOn_const c (convex_Icc a m), concaveOn_const c (convex_Icc m b)⟩

/-- Every affine function $x \mapsto c x + d$ with $c \ge 0$ is S-shaped on $[a, b]$ at any
$m \in [a, b]$. -/
theorem isSShapedOn_affine_of_nonneg {a b m : ℝ} (hm : m ∈ Set.Icc a b) {c : ℝ}
    (hc : 0 ≤ c) (d : ℝ) :
    IsSShapedOn a b m (fun x ↦ c * x + d) := by
  refine ⟨hm, fun _ _ _ _ hxy ↦ add_le_add_left (mul_le_mul_of_nonneg_left hxy hc) d,
    ⟨convex_Icc a m, fun x _ y _ u v _ _ huv ↦ ?_⟩,
    ⟨convex_Icc m b, fun x _ y _ u v _ _ huv ↦ ?_⟩⟩
  · simp only [smul_eq_mul]; exact le_of_eq (by linear_combination d * huv.symm)
  · simp only [smul_eq_mul]; exact le_of_eq (by linear_combination d * huv)

/-- The sum of two S-shaped functions with the same inflection point is S-shaped at that point. -/
theorem IsSShapedOn.add {a b m : ℝ} {f g : ℝ → ℝ}
    (hf : IsSShapedOn a b m f) (hg : IsSShapedOn a b m g) : IsSShapedOn a b m (f + g) :=
  ⟨hf.mem_Icc, hf.monotoneOn.add hg.monotoneOn, hf.convexOn.add hg.convexOn,
    hf.concaveOn.add hg.concaveOn⟩

/-- Scaling an S-shaped function by a nonnegative scalar preserves S-shapedness. -/
theorem IsSShapedOn.smul {a b m c : ℝ} {f : ℝ → ℝ}
    (hf : IsSShapedOn a b m f) (hc : 0 ≤ c) : IsSShapedOn a b m (c • f) :=
  ⟨hf.mem_Icc, fun _ hx _ hy hxy ↦ mul_le_mul_of_nonneg_left (hf.monotoneOn hx hy hxy) hc,
    hf.convexOn.smul hc, hf.concaveOn.smul hc⟩

/-- Adding a constant to an S-shaped function preserves S-shapedness. -/
theorem IsSShapedOn.add_const {a b m : ℝ} {f : ℝ → ℝ}
    (hf : IsSShapedOn a b m f) (c : ℝ) : IsSShapedOn a b m (fun x ↦ f x + c) :=
  hf.add (isSShapedOn_const hf.mem_Icc c)

/-- For fixed endpoints $a, b$ and inflection point $m$, the S-shaped class is convex. -/
theorem convex_sShapedClassOn (a b m : ℝ) : Convex ℝ (sShapedClassOn a b m) :=
  fun _ hf _ hg _ _ hu hv _ ↦ (hf.smul hu).add (hg.smul hv)

/-- For fixed inflection point $m$, the unit-interval S-shaped class is convex. -/
theorem convex_sShapedClassAt (m : ℝ) : Convex ℝ (sShapedClassAt m) :=
  convex_sShapedClassOn 0 1 m

/-- Whenever $m \in [a, b]$, `ProbabilityTheory.sShapedClassOn` is nonempty. -/
theorem nonempty_sShapedClassOn {a b m : ℝ} (hm : m ∈ Set.Icc a b) :
    (sShapedClassOn a b m).Nonempty :=
  ⟨fun _ ↦ 0, isSShapedOn_const hm 0⟩

/-- At the left endpoint $m = a$ ($a \le b$), S-shapedness is monotone concavity on $[a, b]$. -/
theorem isSShapedOn_left_iff {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    IsSShapedOn a b a f ↔ MonotoneOn f (Set.Icc a b) ∧ ConcaveOn ℝ (Set.Icc a b) f :=
  ⟨fun hf ↦ ⟨hf.monotoneOn, hf.concaveOn⟩,
    fun ⟨hmono, hconc⟩ ↦ ⟨⟨le_rfl, hab⟩, hmono, convexOn_Icc_self a f, hconc⟩⟩

/-- At the right endpoint $m = b$ ($a \le b$), S-shapedness is monotone convexity on $[a, b]$. -/
theorem isSShapedOn_right_iff {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    IsSShapedOn a b b f ↔ MonotoneOn f (Set.Icc a b) ∧ ConvexOn ℝ (Set.Icc a b) f :=
  ⟨fun hf ↦ ⟨hf.monotoneOn, hf.convexOn⟩,
    fun ⟨hmono, hconv⟩ ↦ ⟨⟨hab, le_rfl⟩, hmono, hconv, concaveOn_Icc_self b f⟩⟩

/-- The unit-interval S-shaped class is the union over $m \in [0, 1]$ of the fixed-$m$ classes. -/
theorem sShapedClass_eq_iUnion :
    sShapedClass = ⋃ m ∈ Set.Icc (0 : ℝ) 1, sShapedClassAt m := by
  ext f
  simp only [mem_sShapedClass_iff, isSShaped_def, Set.mem_iUnion, mem_sShapedClassAt_iff]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, hm.mem_Icc, hm⟩, fun ⟨m, _, hm⟩ ↦ ⟨m, hm⟩⟩

/-! ### Boundedness and endpoint secant bounds -/

/-- Every S-shaped function on $[a, b]$ satisfies $f(a) \le f(x) \le f(b)$ for $x \in [a, b]$. -/
theorem IsSShapedOn.le_of_mem_Icc {a b m x : ℝ} {f : ℝ → ℝ}
    (hf : IsSShapedOn a b m f) (hx : x ∈ Set.Icc a b) : f a ≤ f x ∧ f x ≤ f b :=
  ⟨hf.monotoneOn ⟨le_rfl, hf.le_end⟩ hx hx.1, hf.monotoneOn hx ⟨hf.le_end, le_rfl⟩ hx.2⟩

/-- Every S-shaped function on $[a, b]$ satisfies $|f(x)| \le \max(|f(a)|, |f(b)|)$ on $[a, b]$. -/
theorem IsSShapedOn.abs_le_max {a b m x : ℝ} {f : ℝ → ℝ}
    (hf : IsSShapedOn a b m f) (hx : x ∈ Set.Icc a b) : |f x| ≤ max |f a| |f b| := by
  have ⟨hax, hxb⟩ := hf.le_of_mem_Icc hx
  rw [abs_le]
  exact ⟨by linarith [neg_abs_le (f a), le_max_left |f a| |f b|],
    by linarith [le_abs_self (f b), le_max_right |f a| |f b|]⟩

/-- Left-endpoint secant bound: for $a \le x < m$,
$\frac{(m - a) f(x) - (x - a) f(m)}{m - x} \le f(a)$. -/
theorem IsSShapedOn.left_endpoint_secant_bound {a b m x : ℝ} {f : ℝ → ℝ}
    (hf : IsSShapedOn a b m f) (hax : a ≤ x) (hxm : x < m) :
    ((m - a) * f x - (x - a) * f m) / (m - x) ≤ f a := by
  have hma : 0 < m - a := by linarith
  have hconv := convexOn_secant_le hf.convexOn (by linarith) ⟨hax, hxm.le⟩
  rw [div_le_iff₀ (by linarith)]
  have hmul := mul_le_mul_of_nonneg_left hconv hma.le
  have hsimp : (m - a) * ((m - x) / (m - a) * f a + (x - a) / (m - a) * f m) =
      (m - x) * f a + (x - a) * f m := by field_simp
  linarith

/-- Strengthened left-endpoint secant bound using monotonicity at any $y \in [m, b]$. -/
theorem IsSShapedOn.left_endpoint_secant_bound_of_mem_Icc {a b m x y : ℝ} {f : ℝ → ℝ}
    (hf : IsSShapedOn a b m f) (hax : a ≤ x) (hxm : x < m) (hy : y ∈ Set.Icc m b) :
    ((m - a) * f x - (x - a) * f y) / (m - x) ≤ f a := by
  have hfy : f m ≤ f y := hf.monotoneOn hf.mem_Icc ⟨hf.mem_Icc.1.trans hy.1, hy.2⟩ hy.1
  exact (div_le_div_of_nonneg_right (by nlinarith :
    (m - a) * f x - (x - a) * f y ≤ (m - a) * f x - (x - a) * f m) (by linarith)).trans
    (hf.left_endpoint_secant_bound hax hxm)

/-- Right-endpoint secant bound: for $m < y \le b$,
$f(b) \le \frac{(b - m) f(y) - (b - y) f(m)}{y - m}$. -/
theorem IsSShapedOn.right_endpoint_secant_bound {a b m y : ℝ} {f : ℝ → ℝ}
    (hf : IsSShapedOn a b m f) (hmy : m < y) (hyb : y ≤ b) :
    f b ≤ ((b - m) * f y - (b - y) * f m) / (y - m) := by
  have hbm : 0 < b - m := by linarith
  have hconc := concaveOn_secant_ge hf.concaveOn (by linarith) ⟨hmy.le, hyb⟩
  rw [le_div_iff₀ (by linarith)]
  have hmul := mul_le_mul_of_nonneg_left hconc hbm.le
  have hsimp : (b - m) * ((b - y) / (b - m) * f m + (y - m) / (b - m) * f b) =
      (b - y) * f m + (y - m) * f b := by field_simp
  linarith

/-- Strengthened right-endpoint secant bound using monotonicity at any $x \in [a, m]$. -/
theorem IsSShapedOn.right_endpoint_secant_bound_of_mem_Icc {a b m x y : ℝ} {f : ℝ → ℝ}
    (hf : IsSShapedOn a b m f) (hx : x ∈ Set.Icc a m) (hmy : m < y) (hyb : y ≤ b) :
    f b ≤ ((b - m) * f y - (b - y) * f x) / (y - m) := by
  have hfx : f x ≤ f m := hf.monotoneOn ⟨hx.1, hx.2.trans hf.mem_Icc.2⟩ hf.mem_Icc hx.2
  exact (hf.right_endpoint_secant_bound hmy hyb).trans
    (div_le_div_of_nonneg_right (by nlinarith :
      (b - m) * f y - (b - y) * f m ≤ (b - m) * f y - (b - y) * f x) (by linarith))

/-! ### Automatic continuity off the inflection point -/

private theorem nhdsWithin_diff_singleton_eq {s : Set ℝ} {x m : ℝ} (hxm : x ≠ m) :
    𝓝[s \ {m}] x = 𝓝[s] x := by
  rw [Set.sdiff_eq, nhdsWithin_inter_of_mem']
  exact nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hxm)

private theorem IsSShapedOn.continuousWithinAt_left_end {a b m : ℝ} {f : ℝ → ℝ}
    (hf : IsSShapedOn a b m f) (ham : a < m) :
    ContinuousWithinAt f (Set.Icc a b \ {m}) a := by
  have hma : m - a ≠ 0 := (sub_pos.mpr ham).ne'
  set g : ℝ → ℝ := fun y ↦ (m - y) / (m - a) * f a + (y - a) / (m - a) * f m
  have hg_cont : Continuous g := by fun_prop
  have hga : g a = f a := by simp only [g]; field_simp; ring
  have hg_t : Tendsto g (𝓝[Set.Icc a b \ {m}] a) (𝓝 (f a)) := by
    simpa only [ContinuousWithinAt, hga] using
      (hg_cont.continuousAt (x := a)).continuousWithinAt (s := Set.Icc a b \ {m})
  have hL : ∀ᶠ y in 𝓝[Set.Icc a b \ {m}] a, f a ≤ f y := by
    filter_upwards [self_mem_nhdsWithin] with y hy using (hf.le_of_mem_Icc hy.1).1
  have hR : ∀ᶠ y in 𝓝[Set.Icc a b \ {m}] a, f y ≤ g y := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds ham), self_mem_nhdsWithin] with y h1 h2
    exact convexOn_secant_le hf.convexOn ham ⟨h2.1.1, h1.le⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg_t hL hR

private theorem IsSShapedOn.continuousWithinAt_right_end {a b m : ℝ} {f : ℝ → ℝ}
    (hf : IsSShapedOn a b m f) (hmb : m < b) :
    ContinuousWithinAt f (Set.Icc a b \ {m}) b := by
  have hbm : b - m ≠ 0 := (sub_pos.mpr hmb).ne'
  set g : ℝ → ℝ := fun y ↦ (b - y) / (b - m) * f m + (y - m) / (b - m) * f b
  have hg_cont : Continuous g := by fun_prop
  have hgb : g b = f b := by simp only [g]; field_simp; ring
  have hg_t : Tendsto g (𝓝[Set.Icc a b \ {m}] b) (𝓝 (f b)) := by
    simpa only [ContinuousWithinAt, hgb] using
      (hg_cont.continuousAt (x := b)).continuousWithinAt (s := Set.Icc a b \ {m})
  have hL : ∀ᶠ y in 𝓝[Set.Icc a b \ {m}] b, g y ≤ f y := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hmb), self_mem_nhdsWithin] with y h1 h2
    exact concaveOn_secant_ge hf.concaveOn hmb ⟨h1.le, h2.1.2⟩
  have hR : ∀ᶠ y in 𝓝[Set.Icc a b \ {m}] b, f y ≤ f b := by
    filter_upwards [self_mem_nhdsWithin] with y hy using (hf.le_of_mem_Icc hy.1).2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hg_t tendsto_const_nhds hL hR

/-- Every S-shaped function on $[a, b]$ with inflection point $m$ is automatically continuous on
$[a, b] \setminus \{m\}$. -/
theorem IsSShapedOn.continuousOn_diff_singleton {a b m : ℝ} {f : ℝ → ℝ}
    (hf : IsSShapedOn a b m f) : ContinuousOn f (Set.Icc a b \ {m}) := by
  intro x hx
  rcases lt_or_gt_of_ne hx.2 with hxm | hmx
  · rcases eq_or_lt_of_le hx.1.1 with rfl | hax
    · exact hf.continuousWithinAt_left_end hxm
    · have hx_int : x ∈ interior (Set.Icc a m) := by rw [interior_Icc]; exact ⟨hax, hxm⟩
      exact ((hf.convexOn.continuousOn_interior x hx_int).continuousAt
        (isOpen_interior.mem_nhds hx_int)).continuousWithinAt
  · rcases eq_or_lt_of_le hx.1.2 with rfl | hxb
    · exact hf.continuousWithinAt_right_end hmx
    · have hx_int : x ∈ interior (Set.Icc m b) := by rw [interior_Icc]; exact ⟨hmx, hxb⟩
      exact ((hf.concaveOn.continuousOn_interior x hx_int).continuousAt
        (isOpen_interior.mem_nhds hx_int)).continuousWithinAt

/-- An S-shaped function on $[a, b]$ with inflection point $m$ is continuous on $[a, b]$ if and
only if it is continuous within $[a, b]$ at $m$. -/
theorem IsSShapedOn.continuousOn_iff_continuousWithinAt {a b m : ℝ} {f : ℝ → ℝ}
    (hf : IsSShapedOn a b m f) :
    ContinuousOn f (Set.Icc a b) ↔ ContinuousWithinAt f (Set.Icc a b) m := by
  refine ⟨fun hcont ↦ hcont m hf.mem_Icc, fun hm_cont x hx ↦ ?_⟩
  by_cases hxm : x = m
  · rwa [hxm]
  · simpa only [ContinuousWithinAt, nhdsWithin_diff_singleton_eq hxm] using
      hf.continuousOn_diff_singleton x ⟨hx, hxm⟩

/-- If an S-shaped function on $[a, b]$ admits two distinct inflection points, it is continuous on
the entire interval $[a, b]$. -/
theorem IsSShapedOn.continuousOn_of_ne {a b m₁ m₂ : ℝ} {f : ℝ → ℝ}
    (hm₁ : IsSShapedOn a b m₁ f) (hm₂ : IsSShapedOn a b m₂ f) (hne : m₁ ≠ m₂) :
    ContinuousOn f (Set.Icc a b) := by
  rw [hm₁.continuousOn_iff_continuousWithinAt]
  simpa only [ContinuousWithinAt, nhdsWithin_diff_singleton_eq hne] using
    hm₂.continuousOn_diff_singleton m₁ ⟨hm₁.mem_Icc, hne⟩

/-! ### Inflection point set structure -/

/-- Between any two inflection points $m_1 \le m_2$ of $f$ on $[a, b]$, $f$ is affine. -/
theorem IsSShapedOn.affine_on_inflectionPoints {a b m₁ m₂ t : ℝ} {f : ℝ → ℝ}
    (hm₁ : IsSShapedOn a b m₁ f) (hm₂ : IsSShapedOn a b m₂ f) (hle : m₁ ≤ m₂)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    f ((1 - t) * m₁ + t * m₂) = (1 - t) * f m₁ + t * f m₂ := by
  have hu : 0 ≤ 1 - t := by linarith [ht.2]
  have huv : (1 - t) + t = 1 := by ring
  have hconv := hm₂.convexOn.2 ⟨hm₁.mem_Icc.1, hle⟩ ⟨hm₂.mem_Icc.1, le_rfl⟩ hu ht.1 huv
  have hconc := hm₁.concaveOn.2 ⟨le_rfl, hm₁.mem_Icc.2⟩ ⟨hle, hm₂.mem_Icc.2⟩ hu ht.1 huv
  simp only [smul_eq_mul] at hconv hconc
  exact le_antisymm hconv hconc

/-- The set of inflection points of $f$ on $[a, b]$ is convex. -/
theorem convex_inflectionPointsOn (a b : ℝ) (f : ℝ → ℝ) :
    Convex ℝ (inflectionPointsOn a b f) := by
  intro m₁ hm₁ m₂ hm₂ u v hu hv huv
  change IsSShapedOn a b (u • m₁ + v • m₂) f
  simp only [smul_eq_mul]
  have hstep : ∀ {p q r s : ℝ}, IsSShapedOn a b p f → IsSShapedOn a b q f →
      p ≤ q → 0 ≤ r → 0 ≤ s → r + s = 1 → IsSShapedOn a b (r * p + s * q) f := by
    intro p q r s hp hq hpq hr hs hrs
    have hpm : p ≤ r * p + s * q := by
      have : r * p + s * q - p = s * (q - p) := by linear_combination p * hrs
      nlinarith
    have hmq : r * p + s * q ≤ q := by
      have : q - (r * p + s * q) = r * (q - p) := by linear_combination -q * hrs
      nlinarith
    exact ⟨⟨hp.mem_Icc.1.trans hpm, hmq.trans hq.mem_Icc.2⟩, hp.monotoneOn,
      hq.convexOn.subset (Set.Icc_subset_Icc_right hmq) (convex_Icc a _),
      hp.concaveOn.subset (Set.Icc_subset_Icc_left hpm) (convex_Icc _ b)⟩
  rcases le_total m₁ m₂ with hle | hle
  · exact hstep hm₁ hm₂ hle hu hv huv
  · rw [add_comm]; exact hstep hm₂ hm₁ hle hv hu (by linarith)

private theorem tendsto_comp_Icc {a b x : ℝ} {f : ℝ → ℝ} {seq : ℕ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a b)) (hx : x ∈ Set.Icc a b)
    (hseq_mem : ∀ n, seq n ∈ Set.Icc a b) (hseq : Tendsto seq atTop (𝓝 x)) :
    Tendsto (fun n ↦ f (seq n)) atTop (𝓝 (f x)) :=
  (hf_cont x hx).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq (Eventually.of_forall hseq_mem))

private theorem tendsto_convex_comb_Icc {a b x y u v : ℝ} {f : ℝ → ℝ} {xn yn : ℕ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a b)) (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1)
    (hxn_ab : ∀ n, xn n ∈ Set.Icc a b) (hyn_ab : ∀ n, yn n ∈ Set.Icc a b)
    (hxn_t : Tendsto xn atTop (𝓝 x)) (hyn_t : Tendsto yn atTop (𝓝 y)) :
    Tendsto (fun n ↦ u * f (xn n) + v * f (yn n)) atTop (𝓝 (u * f x + v * f y)) ∧
      Tendsto (fun n ↦ f (u * xn n + v * yn n)) atTop (𝓝 (f (u * x + v * y))) := by
  have hfx := tendsto_comp_Icc hf_cont hx hxn_ab hxn_t
  have hfy := tendsto_comp_Icc hf_cont hy hyn_ab hyn_t
  have hfz := tendsto_comp_Icc hf_cont ((convex_Icc a b) hx hy hu hv huv)
    (fun n ↦ (convex_Icc a b) (hxn_ab n) (hyn_ab n) hu hv huv)
    (((tendsto_const_nhds (x := u)).mul hxn_t).add ((tendsto_const_nhds (x := v)).mul hyn_t))
  exact ⟨((tendsto_const_nhds (x := u)).mul hfx).add ((tendsto_const_nhds (x := v)).mul hfy), hfz⟩

/-- The set of inflection points of $f$ on $[a, b]$ is closed. -/
theorem isClosed_inflectionPointsOn (a b : ℝ) (f : ℝ → ℝ) :
    IsClosed (inflectionPointsOn a b f) := by
  rw [← closure_subset_iff_isClosed]
  intro m hm_cl
  by_cases hm_mem : m ∈ inflectionPointsOn a b f
  · exact hm_mem
  have hne : (inflectionPointsOn a b f).Nonempty := by
    by_contra hemp; simp [Set.not_nonempty_iff_eq_empty.mp hemp] at hm_cl
  obtain ⟨m₀, hm₀⟩ := hne
  have hm_Icc : m ∈ Set.Icc a b := isClosed_Icc.closure_subset_iff.mpr
    (show inflectionPointsOn a b f ⊆ Set.Icc a b from fun _ hx ↦ hx.mem_Icc) hm_cl
  have hne_pair : ∃ m₁ ∈ inflectionPointsOn a b f, ∃ m₂ ∈ inflectionPointsOn a b f, m₁ ≠ m₂ := by
    by_contra h; push Not at h
    exact hm_mem ((Set.mem_singleton_iff.mp (isClosed_singleton.closure_subset_iff.mpr
      (fun x hx ↦ h x hx m₀ hm₀) hm_cl)) ▸ hm₀)
  obtain ⟨m₁, hm₁, m₂, hm₂, h₁₂⟩ := hne_pair
  have hf_cont : ContinuousOn f (Set.Icc a b) := hm₁.continuousOn_of_ne hm₂ h₁₂
  have hacc : (∀ ε > 0, ∃ m' ∈ inflectionPointsOn a b f, m < m' ∧ m' < m + ε) ∨
      (∀ ε > 0, ∃ m' ∈ inflectionPointsOn a b f, m - ε < m' ∧ m' < m) := by
    by_contra h; push Not at h
    obtain ⟨⟨ε₁, hε₁, hR⟩, ⟨ε₂, hε₂, hL⟩⟩ := h
    obtain ⟨m', hm'_S, hm'_dist⟩ := Metric.mem_closure_iff.mp hm_cl (min ε₁ ε₂) (lt_min hε₁ hε₂)
    rw [Real.dist_eq] at hm'_dist
    have ⟨h1, h2⟩ := abs_lt.mp hm'_dist
    rcases lt_trichotomy m' m with hlt | rfl | hgt
    · exact not_lt_of_ge (hL m' hm'_S (by linarith [min_le_right ε₁ ε₂])) hlt
    · exact hm_mem hm'_S
    · exact not_lt_of_ge (hR m' hm'_S hgt) (by linarith [min_le_left ε₁ ε₂])
  rcases hacc with hRight | hLeft
  · choose seq hseq_mem hseq_gt hseq_lt using fun n : ℕ ↦ hRight (1 / ((n : ℝ) + 1)) (by positivity)
    have hseq_t : Tendsto seq atTop (𝓝 m) := tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (by simpa only [add_zero, one_div] using
        (tendsto_const_nhds (x := m)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      (fun n ↦ (hseq_gt n).le) (fun n ↦ (hseq_lt n).le)
    refine ⟨hm_Icc, hm₀.monotoneOn,
      (hseq_mem 0).convexOn.subset (Set.Icc_subset_Icc_right (hseq_gt 0).le) (convex_Icc a m),
      ⟨convex_Icc m b, fun x hx y hy u v hu hv huv ↦ ?_⟩⟩
    simp only [smul_eq_mul]
    have hxn_Icc : ∀ n, max x (seq n) ∈ Set.Icc (seq n) b := fun n ↦
      ⟨le_max_right _ _, max_le hx.2 (hseq_mem n).mem_Icc.2⟩
    have hyn_Icc : ∀ n, max y (seq n) ∈ Set.Icc (seq n) b := fun n ↦
      ⟨le_max_right _ _, max_le hy.2 (hseq_mem n).mem_Icc.2⟩
    have ⟨hL_t, hR_t⟩ := tendsto_convex_comb_Icc hf_cont ⟨hm_Icc.1.trans hx.1, hx.2⟩
      ⟨hm_Icc.1.trans hy.1, hy.2⟩ hu hv huv
      (fun n ↦ ⟨(hseq_mem n).mem_Icc.1.trans (hxn_Icc n).1, (hxn_Icc n).2⟩)
      (fun n ↦ ⟨(hseq_mem n).mem_Icc.1.trans (hyn_Icc n).1, (hyn_Icc n).2⟩)
      (by simpa only [max_eq_left hx.1] using (tendsto_const_nhds (x := x)).max hseq_t)
      (by simpa only [max_eq_left hy.1] using (tendsto_const_nhds (x := y)).max hseq_t)
    exact le_of_tendsto_of_tendsto hL_t hR_t (Eventually.of_forall fun n ↦ by
      simpa only [smul_eq_mul] using (hseq_mem n).concaveOn.2 (hxn_Icc n) (hyn_Icc n) hu hv huv)
  · choose seq hseq_mem hseq_gt hseq_lt using fun n : ℕ ↦ hLeft (1 / ((n : ℝ) + 1)) (by positivity)
    have hseq_t : Tendsto seq atTop (𝓝 m) := tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa only [sub_zero, one_div] using
        (tendsto_const_nhds (x := m)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      tendsto_const_nhds (fun n ↦ (hseq_gt n).le) (fun n ↦ (hseq_lt n).le)
    refine ⟨hm_Icc, hm₀.monotoneOn, ⟨convex_Icc a m, fun x hx y hy u v hu hv huv ↦ ?_⟩,
      (hseq_mem 0).concaveOn.subset (Set.Icc_subset_Icc_left (hseq_lt 0).le) (convex_Icc m b)⟩
    simp only [smul_eq_mul]
    have hxn_Icc : ∀ n, min x (seq n) ∈ Set.Icc a (seq n) := fun n ↦
      ⟨le_min hx.1 (hseq_mem n).mem_Icc.1, min_le_right _ _⟩
    have hyn_Icc : ∀ n, min y (seq n) ∈ Set.Icc a (seq n) := fun n ↦
      ⟨le_min hy.1 (hseq_mem n).mem_Icc.1, min_le_right _ _⟩
    have ⟨hR_t, hL_t⟩ := tendsto_convex_comb_Icc hf_cont ⟨hx.1, hx.2.trans hm_Icc.2⟩
      ⟨hy.1, hy.2.trans hm_Icc.2⟩ hu hv huv
      (fun n ↦ ⟨(hxn_Icc n).1, (hxn_Icc n).2.trans (hseq_mem n).mem_Icc.2⟩)
      (fun n ↦ ⟨(hyn_Icc n).1, (hyn_Icc n).2.trans (hseq_mem n).mem_Icc.2⟩)
      (by simpa only [min_eq_left hx.2] using (tendsto_const_nhds (x := x)).min hseq_t)
      (by simpa only [min_eq_left hy.2] using (tendsto_const_nhds (x := y)).min hseq_t)
    exact le_of_tendsto_of_tendsto hL_t hR_t (Eventually.of_forall fun n ↦ by
      simpa only [smul_eq_mul] using (hseq_mem n).convexOn.2 (hxn_Icc n) (hyn_Icc n) hu hv huv)

/-- The set of inflection points of $f$ on $[a, b]$ is compact. -/
theorem isCompact_inflectionPointsOn (a b : ℝ) (f : ℝ → ℝ) :
    IsCompact (inflectionPointsOn a b f) :=
  isCompact_Icc.of_isClosed_subset (isClosed_inflectionPointsOn a b f)
    (fun _ (hm : IsSShapedOn a b _ f) ↦ hm.mem_Icc)

/-- For any S-shaped function on $[0, 1]$, its smallest inflection point is an inflection point. -/
theorem smallestInflectionPoint_mem {f : ℝ → ℝ} (hf : IsSShaped f) :
    smallestInflectionPoint f ∈ inflectionPoints f :=
  (isClosed_inflectionPointsOn 0 1 f).csInf_mem hf ⟨0, fun _ (hm : IsSShapedAt _ f) ↦ hm.mem_Icc.1⟩

/-- For any S-shaped function on $[0, 1]$, its largest inflection point is an inflection point. -/
theorem largestInflectionPoint_mem {f : ℝ → ℝ} (hf : IsSShaped f) :
    largestInflectionPoint f ∈ inflectionPoints f :=
  (isClosed_inflectionPointsOn 0 1 f).csSup_mem hf ⟨1, fun _ (hm : IsSShapedAt _ f) ↦ hm.mem_Icc.2⟩

/-- For any S-shaped function on $[0, 1]$, its inflection-point set equals the closed interval
$[\underline{m}(f), \overline{m}(f)]$. -/
theorem inflectionPoints_eq_Icc {f : ℝ → ℝ} (hf : IsSShaped f) :
    inflectionPoints f = Set.Icc (smallestInflectionPoint f) (largestInflectionPoint f) := by
  have hbddL : BddBelow (inflectionPoints f) := ⟨0, fun _ (hm : IsSShapedAt _ f) ↦ hm.mem_Icc.1⟩
  have hbddU : BddAbove (inflectionPoints f) := ⟨1, fun _ (hm : IsSShapedAt _ f) ↦ hm.mem_Icc.2⟩
  exact Set.Subset.antisymm (fun _ hm ↦ ⟨csInf_le hbddL hm, le_csSup hbddU hm⟩)
    ((convex_inflectionPointsOn 0 1 f).ordConnected.out
      (smallestInflectionPoint_mem hf) (largestInflectionPoint_mem hf))

/-! ### Measurability and $L^p$ membership -/

/-- Any S-shaped function on $[a, b]$ is almost everywhere strongly measurable with respect to
any measure assigning zero mass to $[a, b]^c$. -/
theorem IsSShapedOn.aestronglyMeasurable_of_measure_compl_zero {a b m : ℝ} {f : ℝ → ℝ}
    {ν : Measure ℝ} (hf : IsSShapedOn a b m f) (hν : ν (Set.Icc a b)ᶜ = 0) :
    AEStronglyMeasurable f ν := by
  have hrest : ν.restrict (Set.Icc a b) = ν :=
    Measure.restrict_eq_self_of_ae_mem (by rwa [ae_iff])
  rw [← hrest, ← Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hf.mem_Icc),
    aestronglyMeasurable_union_iff]
  exact ⟨hf.continuousOn_diff_singleton.aestronglyMeasurable
      (measurableSet_Icc.diff (measurableSet_singleton m)),
    (continuousOn_singleton f m).aestronglyMeasurable (measurableSet_singleton m)⟩

/-- Any S-shaped function on $[a, b]$ lies in $L^p(\nu)$ for every $p \in [0, \infty]$ and every
finite measure $\nu$ assigning zero mass to $[a, b]^c$. -/
theorem IsSShapedOn.memLp_of_measure_compl_zero {a b m : ℝ} {f : ℝ → ℝ}
    {ν : Measure ℝ} [IsFiniteMeasure ν] (hf : IsSShapedOn a b m f)
    (hν : ν (Set.Icc a b)ᶜ = 0) (p : ℝ≥0∞) : MemLp f p ν := by
  refine MemLp.of_bound (hf.aestronglyMeasurable_of_measure_compl_zero hν) (max |f a| |f b|) ?_
  filter_upwards [show ∀ᵐ x ∂ν, x ∈ Set.Icc a b by rwa [ae_iff]] with x hx
  simpa [Real.norm_eq_abs] using hf.abs_le_max hx

/-! ### Examples -/

/-- For every $m \in [0, 1]$, the step function $\mathbf{1}_{[m, \infty)}$ is S-shaped on $[0, 1]$
with inflection point $m$. -/
theorem isSShapedAt_step {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    IsSShapedAt m (fun x ↦ if x < m then (0 : ℝ) else 1) := by
  refine ⟨hm, fun _ _ _ _ hxy ↦ by dsimp only; split_ifs <;> linarith,
    ⟨convex_Icc 0 m, fun x hx y hy u v hu hv huv ↦ ?_⟩,
    ⟨convex_Icc m 1, fun x hx y hy u v hu hv huv ↦ ?_⟩⟩
  · simp only [smul_eq_mul]
    by_cases hlt : u * x + v * y < m
    · simp only [hlt, ↓reduceIte]
      have h1 : 0 ≤ (if x < m then (0 : ℝ) else 1) := by split_ifs <;> norm_num
      have h2 : 0 ≤ (if y < m then (0 : ℝ) else 1) := by split_ifs <;> norm_num
      positivity
    · simp only [hlt, ↓reduceIte]
      have hdiff : u * (m - x) + v * (m - y) ≤ 0 := by
        have : u * (m - x) + v * (m - y) = m - (u * x + v * y) := by linear_combination m * huv
        linarith [not_lt.mp hlt]
      have h1 : u * (if x < m then (0 : ℝ) else 1) = u := by
        by_cases hxm : x < m
        · simp [show u = 0 by nlinarith [hx.2, hy.2]]
        · simp [hxm]
      have h2 : v * (if y < m then (0 : ℝ) else 1) = v := by
        by_cases hym : y < m
        · simp [show v = 0 by nlinarith [hx.2, hy.2]]
        · simp [hym]
      linarith
  · have hxm : ¬ x < m := not_lt.mpr hx.1
    have hym : ¬ y < m := not_lt.mpr hy.1
    have hzm : ¬ u * x + v * y < m := not_lt.mpr (by
      have : u * x + v * y - m = u * (x - m) + v * (y - m) := by linear_combination m * huv
      nlinarith [hx.1, hy.1])
    simp [smul_eq_mul, hxm, hym, hzm, huv]

/-- For $m \in (0, 1]$, the step function $\mathbf{1}_{[m, \infty)}$ is discontinuous within
$[0, 1]$ at $m$, showing that continuity at the inflection point is not automatic. -/
theorem not_continuousWithinAt_step {m : ℝ} (hm : m ∈ Set.Ioc (0 : ℝ) 1) :
    ¬ ContinuousWithinAt (fun x ↦ if x < m then (0 : ℝ) else 1) (Set.Icc 0 1) m := by
  intro hcont
  set f : ℝ → ℝ := fun x ↦ if x < m then (0 : ℝ) else 1
  set seq : ℕ → ℝ := fun n ↦ m * (1 - 1 / ((n : ℝ) + 2))
  have hseq_lt : ∀ n, seq n < m := fun n ↦ by
    have : seq n = m - m / ((n : ℝ) + 2) := by simp only [seq]; ring
    linarith [div_pos hm.1 (show (0 : ℝ) < (n : ℝ) + 2 by positivity)]
  have hseq_mem : ∀ n, seq n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by
    have hle : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith)
    exact ⟨mul_nonneg hm.1.le (by linarith), (hseq_lt n).le.trans hm.2⟩
  have hseq_t : Tendsto seq atTop (𝓝 m) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      convert (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        using 1
      ext n; simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
    simpa [seq] using
      (tendsto_const_nhds (x := m)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv)
  have hf_t : Tendsto (fun n ↦ f (seq n)) atTop (𝓝 (f m)) :=
    hcont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hseq_t (Eventually.of_forall hseq_mem))
  rw [show (fun n ↦ f (seq n)) = fun _ ↦ (0 : ℝ) by funext n; simp [f, hseq_lt n],
    show f m = 1 by simp [f]] at hf_t
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hf_t)

private theorem hasDerivAt_logistic {A a : ℝ} (b x : ℝ) :
    HasDerivAt (fun t ↦ A / (1 + Real.exp (-a * t + b)))
      (A * a * Real.exp (-a * x + b) / (1 + Real.exp (-a * x + b)) ^ 2) x := by
  have hpos : 1 + Real.exp (-a * x + b) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t ↦ -a * t + b) (-a) x := by
    simpa using ((hasDerivAt_id x).const_mul (-a)).add_const b
  have h2 : HasDerivAt (fun t ↦ 1 + Real.exp (-a * t + b)) (Real.exp (-a * x + b) * (-a)) x := by
    simpa using (h1.exp).const_add 1
  convert (hasDerivAt_const x A).div h2 hpos using 1; ring

private theorem hasDerivAt_deriv_logistic {A a : ℝ} (b x : ℝ) :
    HasDerivAt (fun t ↦ A * a * Real.exp (-a * t + b) / (1 + Real.exp (-a * t + b)) ^ 2)
      (A * a ^ 2 * Real.exp (-a * x + b) * (Real.exp (-a * x + b) - 1) /
        (1 + Real.exp (-a * x + b)) ^ 3) x := by
  have hpos : 1 + Real.exp (-a * x + b) ≠ 0 := by positivity
  have hpos2 : (1 + Real.exp (-a * x + b)) ^ 2 ≠ 0 := pow_ne_zero 2 hpos
  have hlin : HasDerivAt (fun t ↦ -a * t + b) (-a) x := by
    simpa using ((hasDerivAt_id x).const_mul (-a)).add_const b
  have hexp : HasDerivAt (fun t ↦ Real.exp (-a * t + b)) (Real.exp (-a * x + b) * (-a)) x :=
    hlin.exp
  have hbase : HasDerivAt (fun t ↦ 1 + Real.exp (-a * t + b)) (Real.exp (-a * x + b) * (-a)) x := by
    simpa using hexp.const_add 1
  convert (hexp.const_mul (A * a)).div (hbase.pow 2) hpos2 using 1
  simp only [Pi.pow_apply]; field_simp; ring

/-- Every logistic curve $x \mapsto A / (1 + e^{-a x + b})$ with $A > 0$ and $a > 0$ is S-shaped
on $[0, 1]$ with clamped inflection point $\max(0, \min(1, b / a))$. -/
theorem isSShapedAt_logistic {A a : ℝ} (hA : 0 < A) (ha : 0 < a) (b : ℝ) :
    IsSShapedAt (max 0 (min 1 (b / a))) (fun x ↦ A / (1 + Real.exp (-a * x + b))) := by
  set g : ℝ → ℝ := fun x ↦ A / (1 + Real.exp (-a * x + b))
  set m : ℝ := max 0 (min 1 (b / a))
  have hderiv : deriv g = fun x ↦
      A * a * Real.exp (-a * x + b) / (1 + Real.exp (-a * x + b)) ^ 2 := by
    funext x; exact (hasDerivAt_logistic b x).deriv
  have hderiv2 : deriv (deriv g) = fun x ↦
      A * a ^ 2 * Real.exp (-a * x + b) * (Real.exp (-a * x + b) - 1) /
        (1 + Real.exp (-a * x + b)) ^ 3 := by
    rw [hderiv]; funext x; exact (hasDerivAt_deriv_logistic b x).deriv
  have hg_diff : Differentiable ℝ g := fun x ↦ (hasDerivAt_logistic b x).differentiableAt
  have hg'_diff : Differentiable ℝ (deriv g) := by
    rw [hderiv]; exact fun x ↦ (hasDerivAt_deriv_logistic b x).differentiableAt
  refine ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, fun x _ y _ hxy ↦ ?_, ?_, ?_⟩
  · have h2 : Real.exp (-a * y + b) ≤ Real.exp (-a * x + b) := Real.exp_le_exp.mpr (by nlinarith)
    exact div_le_div_of_nonneg_left hA.le (by positivity) (by linarith)
  · by_cases hba : b / a < 0
    · rw [show m = 0 by simp only [m]; rw [min_eq_right (by linarith), max_eq_left hba.le]]
      exact convexOn_Icc_self 0 g
    · push Not at hba
      have hm_le : m ≤ b / a := by simp only [m]; exact max_le hba (min_le_right _ _)
      refine convexOn_of_deriv2_nonneg' (convex_Icc 0 m) hg_diff.differentiableOn
        hg'_diff.differentiableOn (fun x hx ↦ ?_)
      change 0 ≤ deriv (deriv g) x
      rw [hderiv2]
      have harg : 0 ≤ -a * x + b := by linarith [(le_div_iff₀ ha).mp (hx.2.trans hm_le)]
      have hsub : 0 ≤ Real.exp (-a * x + b) - 1 := sub_nonneg.mpr (Real.one_le_exp harg)
      positivity
  · by_cases hba : 1 < b / a
    · rw [show m = 1 by simp only [m]; rw [min_eq_left hba.le, max_eq_right zero_le_one]]
      exact concaveOn_Icc_self 1 g
    · push Not at hba
      have hba_le : b / a ≤ m := by simp only [m]; rw [min_eq_right hba]; exact le_max_right _ _
      refine concaveOn_of_deriv2_nonpos' (convex_Icc m 1) hg_diff.differentiableOn
        hg'_diff.differentiableOn (fun x hx ↦ ?_)
      change deriv (deriv g) x ≤ 0
      rw [hderiv2]
      have harg : -a * x + b ≤ 0 := by linarith [(div_le_iff₀ ha).mp (hba_le.trans hx.1)]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr (Real.exp_le_one_iff.mpr harg))) (by positivity)

end ProbabilityTheory
