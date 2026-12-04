module

public import PaperLib.Topology.EMetricSpace.ExtendedPseudometricCat
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.UniformSpace.Equiv
public import Mathlib.Topology.UnitInterval

import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.UniformSpace.CompleteSeparated

/-!
# Combinators for 1-Bounded Metric Spaces

Develops 1-bounded pseudometric and metric spaces (`Metric.IsOneBoundedMetric`) together with
their standard completeness-preserving combinators: discrete 1-bounded metric spaces
(`Metric.BoundedDiscrete`), truncated $\ell^1$ tensor products (`Metric.BoundedTensor`),
$1$-separated coproducts (`Metric.BoundedCoprod`), and extended-real rescalings
(`Metric.BoundedScaled`). All results are proved under standard Lean axioms.

## Main declarations

- `Metric.IsOneBoundedMetric`: predicate class stating `dist x y ≤ 1` for all points, with
  `Metric.IsOneBoundedMetric.edist_le_one`, `Metric.IsOneBoundedMetric.dist_le_of_nonExpansive`,
  and real-distance helpers `Metric.NonExpansiveMap.dist_le` and `Metric.NonExpansiveMap.ofDistLe`.
- `Metric.BoundedDiscrete`: discrete 1-bounded complete metric space on any type, with universal
  non-expansive lift `Metric.BoundedDiscrete.nonExpansiveMap`.
- `Metric.BoundedTensor`: truncated $\ell^1$ tensor product with distance
  `min (dist p.fst q.fst + dist p.snd q.snd) 1`, completeness via `uniformEquivProd`, functorial
  action `Metric.BoundedTensor.map`, and coordinatewise non-expansiveness criterion
  `Metric.lipschitzWith_one_boundedTensor_iff`.
- `Metric.BoundedCoprod`: 1-separated disjoint union of 1-bounded complete metric spaces, with
  injections and universal copairing `Metric.BoundedCoprod.elimMap`.
- `Metric.scaleSetoid`, `Metric.BoundedScaled`: quotient rescaling by `r : ℝ≥0∞`, completeness,
  functorial action `Metric.BoundedScaled.map`, and `r`-Lipschitz characterization
  `Metric.BoundedScaled.lipschitzWith_one_iff`.
-/

public section

open Filter
open scoped ENNReal NNReal Topology

universe u v w

namespace Metric

/-! ### Auxiliary Inequality for Truncated Sums -/

private theorem min_one_triangle {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a ≤ b + c) :
    min a 1 ≤ min b 1 + min c 1 := by
  by_cases hb1 : 1 ≤ b
  · have h1 : min b 1 = 1 := min_eq_right hb1
    have h2 : 0 ≤ min c 1 := le_min hc zero_le_one
    linarith [min_le_right a 1]
  · by_cases hc1 : 1 ≤ c
    · have h1 : min c 1 = 1 := min_eq_right hc1
      have h2 : 0 ≤ min b 1 := le_min hb zero_le_one
      linarith [min_le_right a 1]
    · rw [min_eq_left (le_of_not_ge hb1), min_eq_left (le_of_not_ge hc1)]
      exact (min_le_left a 1).trans h

/-! ### 1-Bounded Metric Spaces -/

section IsOneBoundedMetric

/-- A pseudometric space is 1-bounded if all pairwise distances are at most `1`. -/
class IsOneBoundedMetric (X : Type u) [PseudoMetricSpace X] : Prop where
  /-- Every pairwise distance is at most `1`. -/
  dist_le_one : ∀ x y : X, dist x y ≤ 1

/-- Non-expansiveness in terms of real distances for pseudometric spaces. -/
theorem NonExpansiveMap.dist_le {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (f : NonExpansiveMap X Y) (x y : X) :
    dist (f x) (f y) ≤ dist x y := by
  simpa only [NNReal.coe_one, one_mul] using f.lipschitzWith.dist_le_mul x y

/-- Construct a `NonExpansiveMap` between pseudometric spaces from a real-distance bound. -/
@[expose]
def NonExpansiveMap.ofDistLe {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (f : X → Y)
    (hf : ∀ x y : X, dist (f x) (f y) ≤ dist x y) : NonExpansiveMap X Y where
  toFun := f
  lipschitzWith_one' := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [NNReal.coe_one, one_mul] using hf x y

@[simp, grind =]
theorem NonExpansiveMap.ofDistLe_apply {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (f : X → Y)
    (hf : ∀ x y : X, dist (f x) (f y) ≤ dist x y) (x : X) :
    NonExpansiveMap.ofDistLe f hf x = f x := by rfl

/-- In a 1-bounded pseudometric space, all extended distances are at most `1`. -/
theorem IsOneBoundedMetric.edist_le_one {X : Type u} [PseudoMetricSpace X]
    [IsOneBoundedMetric X] (x y : X) : edist x y ≤ 1 := by
  rw [edist_dist, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (IsOneBoundedMetric.dist_le_one x y)

/-- A non-expansive map out of a 1-bounded pseudometric space has image of diameter at most
`1`. -/
theorem IsOneBoundedMetric.dist_le_of_nonExpansive {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [IsOneBoundedMetric X]
    (f : NonExpansiveMap X Y) (x y : X) : dist (f x) (f y) ≤ 1 :=
  (f.dist_le x y).trans (IsOneBoundedMetric.dist_le_one x y)

instance instIsOneBoundedMetricPUnit : IsOneBoundedMetric PUnit.{u + 1} where
  dist_le_one _ _ := by simp

instance instIsOneBoundedMetricProd {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [IsOneBoundedMetric X] [IsOneBoundedMetric Y] : IsOneBoundedMetric (X × Y) where
  dist_le_one p q := by
    rw [Prod.dist_eq]
    exact max_le (IsOneBoundedMetric.dist_le_one p.1 q.1)
      (IsOneBoundedMetric.dist_le_one p.2 q.2)

instance instIsOneBoundedMetricUnitInterval : IsOneBoundedMetric unitInterval where
  dist_le_one x y := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    have hx0 : (0 : ℝ) ≤ x := x.2.1
    have hx1 : (x : ℝ) ≤ 1 := x.2.2
    have hy0 : (0 : ℝ) ≤ y := y.2.1
    have hy1 : (y : ℝ) ≤ 1 := y.2.2
    constructor <;> linarith

end IsOneBoundedMetric

/-! ### Discrete 1-Bounded Metric Space -/

section BoundedDiscrete

/-- Wrapper equipping any type `X` with the discrete 1-bounded metric (`0` on equal points, `1`
on distinct points). -/
@[ext]
structure BoundedDiscrete (X : Type u) : Type u where
  /-- The underlying element of `X`. -/
  val : X

namespace BoundedDiscrete

/-- Equivalence between `BoundedDiscrete X` and `X`. -/
def equiv (X : Type u) : BoundedDiscrete X ≃ X where
  toFun := BoundedDiscrete.val
  invFun := BoundedDiscrete.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem equiv_apply {X : Type u} (x : BoundedDiscrete X) : equiv X x = x.val := by rfl

@[simp, grind =]
theorem equiv_symm_apply {X : Type u} (x : X) : (equiv X).symm x = ⟨x⟩ := by rfl

instance instNonempty {X : Type u} [Nonempty X] : Nonempty (BoundedDiscrete X) :=
  Nonempty.map BoundedDiscrete.mk inferInstance

noncomputable instance instMetricSpace (X : Type u) : MetricSpace (BoundedDiscrete X) where
  dist x y := let _ := Classical.propDecidable; if x = y then 0 else 1
  dist_self x := by classical simp
  dist_comm x y := by
    classical
    by_cases h : x = y <;> simp [h, eq_comm]
  dist_triangle x y z := by
    classical
    by_cases hxz : x = z
    · subst hxz; by_cases hxy : x = y <;> simp [hxy, eq_comm]
    · by_cases hxy : x = y
      · subst hxy; simp [hxz]
      · by_cases hyz : y = z <;> simp [hxz, hxy, hyz]
  eq_of_dist_eq_zero {x y} h := by
    classical
    by_contra hne
    simp [hne] at h

/-- Distance formula for `BoundedDiscrete X` on equal points. -/
theorem dist_of_eq {X : Type u} {x y : BoundedDiscrete X} (h : x = y) : dist x y = 0 := by
  subst h; simp

/-- Distinct points in `BoundedDiscrete X` have distance `1`. -/
theorem dist_of_ne {X : Type u} {x y : BoundedDiscrete X} (h : x ≠ y) : dist x y = 1 := by
  change (let _ := Classical.propDecidable; if x = y then 0 else 1) = 1
  simp [h]

/-- Distance formula for `BoundedDiscrete X` under any `Decidable (x = y)`. -/
@[simp]
theorem dist_eq {X : Type u} (x y : BoundedDiscrete X) [Decidable (x = y)] :
    dist x y = if x = y then 0 else 1 := by
  split_ifs with h
  · exact dist_of_eq h
  · exact dist_of_ne h

instance instIsOneBoundedMetric (X : Type u) : IsOneBoundedMetric (BoundedDiscrete X) where
  dist_le_one x y := by
    classical
    rw [dist_eq]
    split_ifs <;> norm_num

instance instCompleteSpace (X : Type u) : CompleteSpace (BoundedDiscrete X) := by
  classical
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  rcases Metric.cauchySeq_iff.mp hu (1 / 2) (by norm_num) with ⟨N, hN⟩
  refine ⟨u N, Metric.tendsto_atTop.mpr fun ε hε ↦ ⟨N, fun n hn ↦ ?_⟩⟩
  have hlt : dist (u n) (u N) < 1 / 2 := hN n hn N le_rfl
  have heq : u n = u N := by
    by_contra hne
    rw [dist_of_ne hne] at hlt
    linarith
  simpa [heq] using hε

/-- Every function from `X` into a 1-bounded pseudometric space induces a non-expansive map out of
`BoundedDiscrete X`. -/
@[expose]
noncomputable def nonExpansiveMap {X : Type u} {Y : Type v} [PseudoMetricSpace Y]
    [IsOneBoundedMetric Y] (f : X → Y) : NonExpansiveMap (BoundedDiscrete X) Y :=
  NonExpansiveMap.ofDistLe (fun x ↦ f x.val) fun x y ↦ by
    classical
    by_cases h : x = y
    · subst h; simp
    · rw [dist_of_ne h]
      exact IsOneBoundedMetric.dist_le_one (f x.val) (f y.val)

@[simp, grind =]
theorem nonExpansiveMap_apply {X : Type u} {Y : Type v} [PseudoMetricSpace Y]
    [IsOneBoundedMetric Y] (f : X → Y) (x : BoundedDiscrete X) :
    nonExpansiveMap f x = f x.val := by rfl

end BoundedDiscrete

end BoundedDiscrete

/-! ### Truncated $\ell^1$ Tensor Product -/

section BoundedTensor

/-- Wrapper equipping `X × Y` with the truncated $\ell^1$ metric
`dist p q = min (dist p.fst q.fst + dist p.snd q.snd) 1`. -/
@[ext]
structure BoundedTensor (X : Type u) (Y : Type v) : Type (max u v) where
  /-- First coordinate. -/
  fst : X
  /-- Second coordinate. -/
  snd : Y

namespace BoundedTensor

/-- Underlying bijection between `BoundedTensor X Y` and `X × Y`. -/
def equivProd (X : Type u) (Y : Type v) : BoundedTensor X Y ≃ X × Y where
  toFun p := (p.fst, p.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem equivProd_apply {X : Type u} {Y : Type v} (p : BoundedTensor X Y) :
    equivProd X Y p = (p.fst, p.snd) := by rfl

@[simp, grind =]
theorem equivProd_symm_apply {X : Type u} {Y : Type v} (p : X × Y) :
    (equivProd X Y).symm p = ⟨p.1, p.2⟩ := by rfl

instance instNonempty {X : Type u} {Y : Type v} [Nonempty X] [Nonempty Y] :
    Nonempty (BoundedTensor X Y) :=
  ⟨⟨Classical.arbitrary X, Classical.arbitrary Y⟩⟩

instance instMetricSpace {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] :
    MetricSpace (BoundedTensor X Y) where
  dist p q := min (dist p.fst q.fst + dist p.snd q.snd) 1
  dist_self p := by simp
  dist_comm p q := by simp [dist_comm]
  dist_triangle p q r := by
    exact min_one_triangle
      (add_nonneg dist_nonneg dist_nonneg)
      (add_nonneg dist_nonneg dist_nonneg)
      (by linarith [dist_triangle p.fst q.fst r.fst, dist_triangle p.snd q.snd r.snd])
  eq_of_dist_eq_zero {p q} h := by
    have hsum : dist p.fst q.fst + dist p.snd q.snd = 0 := by
      have h0 : min (dist p.fst q.fst + dist p.snd q.snd) 1 = 0 := h
      have hne : dist p.fst q.fst + dist p.snd q.snd < 1 := by
        by_contra hge
        rw [min_eq_right (not_lt.mp hge)] at h0
        norm_num at h0
      rwa [min_eq_left hne.le] at h0
    have h1 : dist p.fst q.fst = 0 := by
      linarith [dist_nonneg (x := p.fst) (y := q.fst), dist_nonneg (x := p.snd) (y := q.snd)]
    have h2 : dist p.snd q.snd = 0 := by linarith
    exact BoundedTensor.ext (eq_of_dist_eq_zero h1) (eq_of_dist_eq_zero h2)

/-- Distance formula for `BoundedTensor X Y`. -/
@[simp]
theorem dist_eq {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (p q : BoundedTensor X Y) :
    dist p q = min (dist p.fst q.fst + dist p.snd q.snd) 1 := by rfl

instance instIsOneBoundedMetric {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] :
    IsOneBoundedMetric (BoundedTensor X Y) where
  dist_le_one _ _ := min_le_right _ _

/-- `BoundedTensor X Y` is uniformly equivalent to the product metric space `X × Y`. -/
def uniformEquivProd (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] :
    BoundedTensor X Y ≃ᵤ X × Y where
  toEquiv := equivProd X Y
  uniformContinuous_toFun := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    refine ⟨min ε 1, lt_min hε zero_lt_one, fun {p q} hpq ↦ ?_⟩
    rw [dist_eq] at hpq
    have hlt1 : min (dist p.fst q.fst + dist p.snd q.snd) 1 < 1 :=
      lt_of_lt_of_le hpq (min_le_right ε 1)
    have hsum : dist p.fst q.fst + dist p.snd q.snd < ε := by
      have hle : dist p.fst q.fst + dist p.snd q.snd < 1 := by
        by_contra hge
        rw [min_eq_right (not_lt.mp hge)] at hlt1
        exact lt_irrefl 1 hlt1
      rw [min_eq_left hle.le] at hpq
      exact lt_of_lt_of_le hpq (min_le_left ε 1)
    rw [Prod.dist_eq]
    simp only [Equiv.toFun_as_coe, equivProd_apply]
    exact max_lt (by linarith [dist_nonneg (x := p.snd) (y := q.snd)])
      (by linarith [dist_nonneg (x := p.fst) (y := q.fst)])
  uniformContinuous_invFun := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    refine ⟨ε / 2, half_pos hε, fun {p q} hpq ↦ ?_⟩
    rw [Prod.dist_eq] at hpq
    have h1 : dist p.1 q.1 < ε / 2 := lt_of_le_of_lt (le_max_left _ _) hpq
    have h2 : dist p.2 q.2 < ε / 2 := lt_of_le_of_lt (le_max_right _ _) hpq
    simp only [Equiv.invFun_as_coe, equivProd_symm_apply, dist_eq]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)

@[simp, grind =]
theorem uniformEquivProd_apply {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (p : BoundedTensor X Y) : uniformEquivProd X Y p = (p.fst, p.snd) := by rfl

@[simp, grind =]
theorem uniformEquivProd_symm_apply {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (p : X × Y) : (uniformEquivProd X Y).symm p = ⟨p.1, p.2⟩ := by rfl

instance instCompleteSpace {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    [CompleteSpace X] [CompleteSpace Y] : CompleteSpace (BoundedTensor X Y) :=
  (uniformEquivProd X Y).completeSpace_iff.mpr inferInstance

/-- First projection from `BoundedTensor X Y` as a non-expansive map. -/
@[expose]
def fstMap (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] [IsOneBoundedMetric X] :
    NonExpansiveMap (BoundedTensor X Y) X :=
  NonExpansiveMap.ofDistLe BoundedTensor.fst fun p q ↦ by
    rw [dist_eq]
    exact le_min (le_add_of_nonneg_right dist_nonneg) (IsOneBoundedMetric.dist_le_one p.fst q.fst)

@[simp, grind =]
theorem fstMap_apply {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    [IsOneBoundedMetric X] (p : BoundedTensor X Y) : fstMap X Y p = p.fst := by rfl

/-- Second projection from `BoundedTensor X Y` as a non-expansive map. -/
@[expose]
def sndMap (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] [IsOneBoundedMetric Y] :
    NonExpansiveMap (BoundedTensor X Y) Y :=
  NonExpansiveMap.ofDistLe BoundedTensor.snd fun p q ↦ by
    rw [dist_eq]
    exact le_min (le_add_of_nonneg_left dist_nonneg) (IsOneBoundedMetric.dist_le_one p.snd q.snd)

@[simp, grind =]
theorem sndMap_apply {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    [IsOneBoundedMetric Y] (p : BoundedTensor X Y) : sndMap X Y p = p.snd := by rfl

/-- Functorial action of `BoundedTensor` on non-expansive maps. -/
@[expose]
def map {X : Type u} {Y : Type v} {X' : Type*} {Y' : Type*}
    [MetricSpace X] [MetricSpace Y] [MetricSpace X'] [MetricSpace Y']
    (f : NonExpansiveMap X X') (g : NonExpansiveMap Y Y') :
    NonExpansiveMap (BoundedTensor X Y) (BoundedTensor X' Y') :=
  NonExpansiveMap.ofDistLe (fun p ↦ ⟨f p.fst, g p.snd⟩) fun p q ↦ by
    rw [dist_eq, dist_eq]
    exact min_le_min_right 1 (add_le_add (f.dist_le p.fst q.fst) (g.dist_le p.snd q.snd))

@[simp, grind =]
theorem map_apply {X : Type u} {Y : Type v} {X' : Type*} {Y' : Type*}
    [MetricSpace X] [MetricSpace Y] [MetricSpace X'] [MetricSpace Y']
    (f : NonExpansiveMap X X') (g : NonExpansiveMap Y Y') (p : BoundedTensor X Y) :
    map f g p = ⟨f p.fst, g p.snd⟩ := by rfl

end BoundedTensor

/-- A map out of `BoundedTensor X Y` into a 1-bounded pseudometric space is non-expansive if and
only if it is non-expansive in each coordinate separately. -/
theorem lipschitzWith_one_boundedTensor_iff {X : Type u} {Y : Type v} {Z : Type w}
    [MetricSpace X] [MetricSpace Y] [PseudoMetricSpace Z] [IsOneBoundedMetric Z]
    (f : BoundedTensor X Y → Z) :
    LipschitzWith 1 f ↔
      (∀ y : Y, LipschitzWith 1 (fun x : X ↦ f ⟨x, y⟩)) ∧
      (∀ x : X, LipschitzWith 1 (fun y : Y ↦ f ⟨x, y⟩)) := by
  constructor
  · intro hf
    refine ⟨fun y ↦ LipschitzWith.of_dist_le_mul fun x x' ↦ ?_,
      fun x ↦ LipschitzWith.of_dist_le_mul fun y y' ↦ ?_⟩
    · simpa only [NNReal.coe_one, one_mul] using
        (by simpa [BoundedTensor.dist_eq] using hf.dist_le_mul ⟨x, y⟩ ⟨x', y⟩ :
          dist (f ⟨x, y⟩) (f ⟨x', y⟩) ≤ min (dist x x') 1).trans (min_le_left _ _)
    · simpa only [NNReal.coe_one, one_mul] using
        (by simpa [BoundedTensor.dist_eq] using hf.dist_le_mul ⟨x, y⟩ ⟨x, y'⟩ :
          dist (f ⟨x, y⟩) (f ⟨x, y'⟩) ≤ min (dist y y') 1).trans (min_le_left _ _)
  · rintro ⟨h1, h2⟩
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    simp only [NNReal.coe_one, one_mul, BoundedTensor.dist_eq]
    refine le_min ?_ (IsOneBoundedMetric.dist_le_one _ _)
    have hx : dist (f ⟨p.fst, p.snd⟩) (f ⟨q.fst, p.snd⟩) ≤ dist p.fst q.fst := by
      simpa only [NNReal.coe_one, one_mul] using (h1 p.snd).dist_le_mul p.fst q.fst
    have hy : dist (f ⟨q.fst, p.snd⟩) (f ⟨q.fst, q.snd⟩) ≤ dist p.snd q.snd := by
      simpa only [NNReal.coe_one, one_mul] using (h2 q.fst).dist_le_mul p.snd q.snd
    exact (dist_triangle (f ⟨p.fst, p.snd⟩) (f ⟨q.fst, p.snd⟩) (f ⟨q.fst, q.snd⟩)).trans
      (add_le_add hx hy)

end BoundedTensor

/-! ### 1-Separated Coproduct of 1-Bounded Metric Spaces -/

section BoundedCoprod

/-- Wrapper around `X ⊕ Y` equipped with the 1-separated coproduct metric assigning distance `1`
between distinct summands. -/
@[ext]
structure BoundedCoprod (X : Type u) (Y : Type v) : Type (max u v) where
  /-- The underlying sum element. -/
  val : X ⊕ Y

namespace BoundedCoprod

/-- Left injection into `BoundedCoprod X Y`. -/
@[expose]
def inl {X : Type u} {Y : Type v} (x : X) : BoundedCoprod X Y := ⟨Sum.inl x⟩

/-- Right injection into `BoundedCoprod X Y`. -/
@[expose]
def inr {X : Type u} {Y : Type v} (y : Y) : BoundedCoprod X Y := ⟨Sum.inr y⟩

@[simp, grind =]
theorem val_inl {X : Type u} {Y : Type v} (x : X) :
    (inl x : BoundedCoprod X Y).val = Sum.inl x := by rfl

@[simp, grind =]
theorem val_inr {X : Type u} {Y : Type v} (y : Y) :
    (inr y : BoundedCoprod X Y).val = Sum.inr y := by rfl

/-- Eliminator out of `BoundedCoprod X Y`. -/
@[expose]
def elim {X : Type u} {Y : Type v} {Z : Type w} (f : X → Z) (g : Y → Z)
    (p : BoundedCoprod X Y) : Z :=
  Sum.elim f g p.val

theorem elim_def {X : Type u} {Y : Type v} {Z : Type w} (f : X → Z) (g : Y → Z) :
    elim f g = fun p : BoundedCoprod X Y ↦ Sum.elim f g p.val := by rfl

@[simp, grind =]
theorem elim_inl {X : Type u} {Y : Type v} {Z : Type w} (f : X → Z) (g : Y → Z) (x : X) :
    elim f g (inl x) = f x := by rfl

@[simp, grind =]
theorem elim_inr {X : Type u} {Y : Type v} {Z : Type w} (f : X → Z) (g : Y → Z) (y : Y) :
    elim f g (inr y) = g y := by rfl

/-- Induction principle for `BoundedCoprod X Y`. -/
@[elab_as_elim]
theorem ind {X : Type u} {Y : Type v} {motive : BoundedCoprod X Y → Prop}
    (hl : ∀ x, motive (inl x)) (hr : ∀ y, motive (inr y)) (p : BoundedCoprod X Y) :
    motive p := by
  rcases p with ⟨x | y⟩
  · exact hl x
  · exact hr y

theorem inl_injective {X : Type u} {Y : Type v} : Function.Injective (@inl X Y) :=
  fun _ _ h ↦ Sum.inl.inj (congrArg BoundedCoprod.val h)

theorem inr_injective {X : Type u} {Y : Type v} : Function.Injective (@inr X Y) :=
  fun _ _ h ↦ Sum.inr.inj (congrArg BoundedCoprod.val h)

@[simp]
theorem inl_inj {X : Type u} {Y : Type v} {x x' : X} :
    (inl x : BoundedCoprod X Y) = inl x' ↔ x = x' :=
  inl_injective.eq_iff

@[simp]
theorem inr_inj {X : Type u} {Y : Type v} {y y' : Y} :
    (inr y : BoundedCoprod X Y) = inr y' ↔ y = y' :=
  inr_injective.eq_iff

@[simp]
theorem inl_ne_inr {X : Type u} {Y : Type v} (x : X) (y : Y) :
    (inl x : BoundedCoprod X Y) ≠ inr y := by
  intro h
  have hv := congrArg BoundedCoprod.val h
  simp only [val_inl, val_inr] at hv
  cases hv

@[simp]
theorem inr_ne_inl {X : Type u} {Y : Type v} (y : Y) (x : X) :
    (inr y : BoundedCoprod X Y) ≠ inl x :=
  (inl_ne_inr x y).symm

instance instNonemptyLeft {X : Type u} {Y : Type v} [Nonempty X] :
    Nonempty (BoundedCoprod X Y) :=
  Nonempty.map inl inferInstance

instance instNonemptyRight {X : Type u} {Y : Type v} [Nonempty Y] :
    Nonempty (BoundedCoprod X Y) :=
  Nonempty.map inr inferInstance

instance instMetricSpace {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    [IsOneBoundedMetric X] [IsOneBoundedMetric Y] : MetricSpace (BoundedCoprod X Y) where
  dist p q :=
    match p.val, q.val with
    | Sum.inl x, Sum.inl x' => dist x x'
    | Sum.inr y, Sum.inr y' => dist y y'
    | Sum.inl _, Sum.inr _ => 1
    | Sum.inr _, Sum.inl _ => 1
  dist_self p := by rcases p with ⟨x | y⟩ <;> simp
  dist_comm p q := by
    rcases p with ⟨x | y⟩ <;> rcases q with ⟨x' | y'⟩ <;> simp [dist_comm]
  dist_triangle p q r := by
    rcases p with ⟨x | y⟩ <;> rcases q with ⟨x' | y'⟩ <;> rcases r with ⟨x'' | y''⟩ <;>
      dsimp only
    · exact dist_triangle x x' x''
    · linarith [dist_nonneg (x := x) (y := x')]
    · linarith [IsOneBoundedMetric.dist_le_one x x'']
    · linarith [dist_nonneg (x := y') (y := y'')]
    · linarith [dist_nonneg (x := x') (y := x'')]
    · linarith [IsOneBoundedMetric.dist_le_one y y'']
    · linarith [dist_nonneg (x := y) (y := y')]
    · exact dist_triangle y y' y''
  eq_of_dist_eq_zero {p q} h := by
    rcases p with ⟨x | y⟩ <;> rcases q with ⟨x' | y'⟩ <;> dsimp only at h
    · exact congrArg inl (eq_of_dist_eq_zero h)
    · norm_num at h
    · norm_num at h
    · exact congrArg inr (eq_of_dist_eq_zero h)

@[simp, grind =]
theorem dist_inl_inl {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    [IsOneBoundedMetric X] [IsOneBoundedMetric Y] (x x' : X) :
    dist (inl x : BoundedCoprod X Y) (inl x') = dist x x' := by rfl

@[simp, grind =]
theorem dist_inr_inr {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    [IsOneBoundedMetric X] [IsOneBoundedMetric Y] (y y' : Y) :
    dist (inr y : BoundedCoprod X Y) (inr y') = dist y y' := by rfl

@[simp, grind =]
theorem dist_inl_inr {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    [IsOneBoundedMetric X] [IsOneBoundedMetric Y] (x : X) (y : Y) :
    dist (inl x : BoundedCoprod X Y) (inr y) = 1 := by rfl

@[simp, grind =]
theorem dist_inr_inl {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    [IsOneBoundedMetric X] [IsOneBoundedMetric Y] (y : Y) (x : X) :
    dist (inr y : BoundedCoprod X Y) (inl x) = 1 := by rfl

instance instIsOneBoundedMetric {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    [IsOneBoundedMetric X] [IsOneBoundedMetric Y] : IsOneBoundedMetric (BoundedCoprod X Y) where
  dist_le_one p q := by
    rcases p with ⟨x | y⟩ <;> rcases q with ⟨x' | y'⟩
    · exact IsOneBoundedMetric.dist_le_one x x'
    · exact le_rfl
    · exact le_rfl
    · exact IsOneBoundedMetric.dist_le_one y y'

instance instCompleteSpace {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    [IsOneBoundedMetric X] [IsOneBoundedMetric Y] [CompleteSpace X] [CompleteSpace Y] :
    CompleteSpace (BoundedCoprod X Y) := by
  classical
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  rcases Metric.cauchySeq_iff.mp hu (1 / 2) (by norm_num) with ⟨N, hN⟩
  cases hval : (u N).val with
  | inl x₀ =>
    have htail : ∀ n ≥ N, ∃ x : X, u n = inl x := fun n hn ↦ by
      cases h : (u n).val with
      | inl x => exact ⟨x, BoundedCoprod.ext h⟩
      | inr y =>
        have hlt : dist (u n) (u N) < 1 / 2 := hN n hn N le_rfl
        have h1 : dist (u n) (u N) = 1 := by
          rw [BoundedCoprod.ext h, BoundedCoprod.ext hval]; rfl
        linarith
    let v : ℕ → X := fun n ↦ if h : N ≤ n then (htail n h).choose else x₀
    have hv_eq : ∀ n ≥ N, u n = inl (v n) := fun n hn ↦ by
      simp only [v, hn, ↓reduceDIte]; exact (htail n hn).choose_spec
    have hv_cauchy : CauchySeq v := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      rcases Metric.cauchySeq_iff.mp hu ε hε with ⟨M, hM⟩
      refine ⟨max M N, fun m hm n hn ↦ ?_⟩
      have hmN : N ≤ m := (le_max_right M N).trans hm
      have hnN : N ≤ n := (le_max_right M N).trans hn
      have hdist := hM m ((le_max_left M N).trans hm) n ((le_max_left M N).trans hn)
      rwa [hv_eq m hmN, hv_eq n hnN, dist_inl_inl] at hdist
    rcases cauchySeq_tendsto_of_complete hv_cauchy with ⟨x, hx⟩
    refine ⟨inl x, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    rcases Metric.tendsto_atTop.mp hx ε hε with ⟨M, hM⟩
    refine ⟨max M N, fun n hn ↦ ?_⟩
    rw [hv_eq n ((le_max_right M N).trans hn), dist_inl_inl]
    exact hM n ((le_max_left M N).trans hn)
  | inr y₀ =>
    have htail : ∀ n ≥ N, ∃ y : Y, u n = inr y := fun n hn ↦ by
      cases h : (u n).val with
      | inr y => exact ⟨y, BoundedCoprod.ext h⟩
      | inl x =>
        have hlt : dist (u n) (u N) < 1 / 2 := hN n hn N le_rfl
        have h1 : dist (u n) (u N) = 1 := by
          rw [BoundedCoprod.ext h, BoundedCoprod.ext hval]; rfl
        linarith
    let v : ℕ → Y := fun n ↦ if h : N ≤ n then (htail n h).choose else y₀
    have hv_eq : ∀ n ≥ N, u n = inr (v n) := fun n hn ↦ by
      simp only [v, hn, ↓reduceDIte]; exact (htail n hn).choose_spec
    have hv_cauchy : CauchySeq v := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      rcases Metric.cauchySeq_iff.mp hu ε hε with ⟨M, hM⟩
      refine ⟨max M N, fun m hm n hn ↦ ?_⟩
      have hmN : N ≤ m := (le_max_right M N).trans hm
      have hnN : N ≤ n := (le_max_right M N).trans hn
      have hdist := hM m ((le_max_left M N).trans hm) n ((le_max_left M N).trans hn)
      rwa [hv_eq m hmN, hv_eq n hnN, dist_inr_inr] at hdist
    rcases cauchySeq_tendsto_of_complete hv_cauchy with ⟨y, hy⟩
    refine ⟨inr y, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    rcases Metric.tendsto_atTop.mp hy ε hε with ⟨M, hM⟩
    refine ⟨max M N, fun n hn ↦ ?_⟩
    rw [hv_eq n ((le_max_right M N).trans hn), dist_inr_inr]
    exact hM n ((le_max_left M N).trans hn)

/-- Left injection as a non-expansive map. -/
@[expose]
def inlMap (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y]
    [IsOneBoundedMetric X] [IsOneBoundedMetric Y] :
    NonExpansiveMap X (BoundedCoprod X Y) :=
  NonExpansiveMap.ofDistLe inl fun _ _ ↦ le_rfl

@[simp, grind =]
theorem inlMap_apply {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    [IsOneBoundedMetric X] [IsOneBoundedMetric Y] (x : X) :
    inlMap X Y x = inl x := by rfl

/-- Right injection as a non-expansive map. -/
@[expose]
def inrMap (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y]
    [IsOneBoundedMetric X] [IsOneBoundedMetric Y] :
    NonExpansiveMap Y (BoundedCoprod X Y) :=
  NonExpansiveMap.ofDistLe inr fun _ _ ↦ le_rfl

@[simp, grind =]
theorem inrMap_apply {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    [IsOneBoundedMetric X] [IsOneBoundedMetric Y] (y : Y) :
    inrMap X Y y = inr y := by rfl

/-- Universal copairing of non-expansive maps into a 1-bounded pseudometric space. -/
@[expose]
def elimMap {X : Type u} {Y : Type v} {Z : Type w}
    [MetricSpace X] [MetricSpace Y] [PseudoMetricSpace Z]
    [IsOneBoundedMetric X] [IsOneBoundedMetric Y] [IsOneBoundedMetric Z]
    (f : NonExpansiveMap X Z) (g : NonExpansiveMap Y Z) :
    NonExpansiveMap (BoundedCoprod X Y) Z :=
  NonExpansiveMap.ofDistLe (elim f g) fun p q ↦ by
    rcases p with ⟨x | y⟩ <;> rcases q with ⟨x' | y'⟩
    · exact f.dist_le x x'
    · exact IsOneBoundedMetric.dist_le_one (f x) (g y')
    · exact IsOneBoundedMetric.dist_le_one (g y) (f x')
    · exact g.dist_le y y'

@[simp, grind =]
theorem elimMap_inl {X : Type u} {Y : Type v} {Z : Type w}
    [MetricSpace X] [MetricSpace Y] [PseudoMetricSpace Z]
    [IsOneBoundedMetric X] [IsOneBoundedMetric Y] [IsOneBoundedMetric Z]
    (f : NonExpansiveMap X Z) (g : NonExpansiveMap Y Z) (x : X) :
    elimMap f g (inl x) = f x := by rfl

@[simp, grind =]
theorem elimMap_inr {X : Type u} {Y : Type v} {Z : Type w}
    [MetricSpace X] [MetricSpace Y] [PseudoMetricSpace Z]
    [IsOneBoundedMetric X] [IsOneBoundedMetric Y] [IsOneBoundedMetric Z]
    (f : NonExpansiveMap X Z) (g : NonExpansiveMap Y Z) (y : Y) :
    elimMap f g (inr y) = g y := by rfl

end BoundedCoprod

end BoundedCoprod

/-! ### Extended-Real Rescaling of 1-Bounded Metric Spaces -/

section BoundedScaled

/-- Equivalence relation collapsing `X` to a point when `r = 0` and leaving `X` unchanged
otherwise. -/
@[expose]
def scaleSetoid (r : ℝ≥0∞) (X : Type u) : Setoid X where
  r x y := r = 0 ∨ x = y
  iseqv :=
    ⟨fun _ ↦ Or.inr rfl,
     fun h ↦ h.imp id Eq.symm,
     fun h1 h2 ↦ h1.elim Or.inl fun hxy ↦ h2.elim Or.inl fun hyz ↦ Or.inr (hxy.trans hyz)⟩

@[simp]
theorem scaleSetoid_r (r : ℝ≥0∞) {X : Type u} (x y : X) :
    (scaleSetoid r X).r x y ↔ r = 0 ∨ x = y := by rfl

/-- Quotient rescaling of `X` by an extended nonnegative real `r : ℝ≥0∞`. -/
@[expose]
def BoundedScaled (r : ℝ≥0∞) (X : Type u) : Type u :=
  Quotient (scaleSetoid r X)

namespace BoundedScaled

/-- Canonical quotient map `X → BoundedScaled r X`. -/
def mk (r : ℝ≥0∞) {X : Type u} (x : X) : BoundedScaled r X :=
  Quotient.mk (scaleSetoid r X) x

/-- Induction principle for `BoundedScaled r X`. -/
@[elab_as_elim]
theorem ind {r : ℝ≥0∞} {X : Type u} {motive : BoundedScaled r X → Prop}
    (h : ∀ x : X, motive (mk r x)) (q : BoundedScaled r X) : motive q :=
  Quotient.ind h q

/-- Quotient equality criterion in `BoundedScaled r X`. -/
theorem mk_eq_mk_iff {r : ℝ≥0∞} {X : Type u} {x y : X} :
    mk r x = mk r y ↔ r = 0 ∨ x = y :=
  Quotient.eq (r := scaleSetoid r X)

/-- Lift a function invariant under `scaleSetoid r X` to `BoundedScaled r X`. -/
def lift {r : ℝ≥0∞} {X : Type u} {β : Type v} (f : X → β)
    (hf : ∀ x y : X, r = 0 ∨ x = y → f x = f y) : BoundedScaled r X → β :=
  Quotient.lift f hf

@[simp, grind =]
theorem lift_mk {r : ℝ≥0∞} {X : Type u} {β : Type v} (f : X → β)
    (hf : ∀ x y : X, r = 0 ∨ x = y → f x = f y) (x : X) :
    lift f hf (mk r x) = f x := by rfl

/-- Inverse of `mk r` when `r ≠ 0`. -/
def unmk {r : ℝ≥0∞} {X : Type u} (hr : r ≠ 0) : BoundedScaled r X → X :=
  lift id fun _ _ h ↦ h.resolve_left hr

@[simp, grind =]
theorem unmk_mk {r : ℝ≥0∞} {X : Type u} (hr : r ≠ 0) (x : X) :
    unmk hr (mk r x) = x := by rfl

@[simp, grind =]
theorem mk_unmk {r : ℝ≥0∞} {X : Type u} (hr : r ≠ 0) (q : BoundedScaled r X) :
    mk r (unmk hr q) = q :=
  ind (fun _ ↦ by rfl) q

/-- At scale `0`, `BoundedScaled 0 X` is a subsingleton. -/
instance subsingleton_zero (X : Type u) : Subsingleton (BoundedScaled 0 X) :=
  ⟨fun a b ↦ ind (fun _ ↦ ind (fun _ ↦ mk_eq_mk_iff.mpr (Or.inl rfl)) b) a⟩

/-- Equivalence `BoundedScaled r X ≃ X` whenever `r ≠ 0`. -/
def equivOfNeZero {r : ℝ≥0∞} {X : Type u} (hr : r ≠ 0) : BoundedScaled r X ≃ X where
  toFun := unmk hr
  invFun := mk r
  left_inv := mk_unmk hr
  right_inv := unmk_mk hr

@[simp, grind =]
theorem equivOfNeZero_apply {r : ℝ≥0∞} {X : Type u} (hr : r ≠ 0) (q : BoundedScaled r X) :
    equivOfNeZero hr q = unmk hr q := by rfl

@[simp, grind =]
theorem equivOfNeZero_symm_apply {r : ℝ≥0∞} {X : Type u} (hr : r ≠ 0) (x : X) :
    (equivOfNeZero hr).symm x = mk r x := by rfl

instance instNonempty {r : ℝ≥0∞} {X : Type u} [Nonempty X] : Nonempty (BoundedScaled r X) :=
  Nonempty.map (mk r) inferInstance

noncomputable instance instMetricSpace (r : ℝ≥0∞) {X : Type u} [MetricSpace X] :
    MetricSpace (BoundedScaled r X) where
  dist :=
    Quotient.lift₂
      (fun x y : X ↦ let _ := Classical.propDecidable;
        if r = 0 then 0 else if r = ⊤ then (if x = y then 0 else 1) else
          min (r.toReal * dist x y) 1)
      (fun _ _ _ _ hx hy ↦ by
        classical
        by_cases hr : r = 0
        · simp [hr]
        · rw [hx.resolve_left hr, hy.resolve_left hr])
  dist_self q := ind (fun x ↦ by
    classical
    dsimp only [mk, Quotient.lift₂_mk]
    by_cases hr0 : r = 0
    · simp [hr0]
    · by_cases hrtop : r = ⊤ <;> simp [hr0, hrtop]) q
  dist_comm p q := ind (fun x ↦ ind (fun y ↦ by
    classical
    dsimp only [mk, Quotient.lift₂_mk]
    by_cases hr0 : r = 0
    · simp [hr0]
    · by_cases hrtop : r = ⊤
      · simp only [hrtop, ENNReal.top_ne_zero, ↓reduceIte]
        by_cases hxy : x = y <;> simp [hxy, eq_comm]
      · simp only [hr0, hrtop, ↓reduceIte, dist_comm]) q) p
  dist_triangle p q s := ind (fun x ↦ ind (fun y ↦ ind (fun z ↦ by
    classical
    dsimp only [mk, Quotient.lift₂_mk]
    by_cases hr0 : r = 0
    · simp [hr0]
    · by_cases hrtop : r = ⊤
      · simp only [hrtop, ENNReal.top_ne_zero, ↓reduceIte]
        by_cases hxz : x = z
        · subst hxz; by_cases hxy : x = y <;> simp [hxy, eq_comm]
        · by_cases hxy : x = y
          · subst hxy; simp [hxz]
          · by_cases hyz : y = z <;> simp [hxz, hxy, hyz]
      · simp only [hr0, hrtop, ↓reduceIte]
        have hr_nn : 0 ≤ r.toReal := ENNReal.toReal_nonneg
        exact min_one_triangle (mul_nonneg hr_nn dist_nonneg) (mul_nonneg hr_nn dist_nonneg)
          (by nlinarith [dist_triangle x y z])) s) q) p
  eq_of_dist_eq_zero {p q} := ind (fun x ↦ ind (fun y h ↦ by
    classical
    dsimp only [mk, Quotient.lift₂_mk] at h
    rw [mk_eq_mk_iff]
    by_cases hr0 : r = 0
    · exact Or.inl hr0
    · right
      by_cases hrtop : r = ⊤
      · simp only [hrtop, ENNReal.top_ne_zero, ↓reduceIte] at h
        by_contra hne
        simp [hne] at h
      · simp only [hr0, hrtop, ↓reduceIte] at h
        have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
        have hlt1 : r.toReal * dist x y < 1 := by
          by_contra hge
          rw [min_eq_right (not_lt.mp hge)] at h
          norm_num at h
        rw [min_eq_left hlt1.le] at h
        have hd : dist x y = 0 := (mul_eq_zero.mp h).resolve_left hrpos.ne'
        exact eq_of_dist_eq_zero hd) q) p

/-- Full distance formula on `BoundedScaled r X`. -/
theorem dist_mk (r : ℝ≥0∞) {X : Type u} [MetricSpace X] (x y : X) [Decidable (x = y)] :
    dist (mk r x) (mk r y) =
      if r = 0 then 0 else if r = ⊤ then (if x = y then 0 else 1) else
        min (r.toReal * dist x y) 1 := by
  dsimp only [dist, mk, Quotient.lift₂_mk]
  by_cases hr0 : r = 0
  · simp [hr0]
  · by_cases hrtop : r = ⊤
    · by_cases hxy : x = y <;> simp [hrtop, hxy]
    · simp [hr0, hrtop]

@[simp]
theorem dist_mk_zero {X : Type u} [MetricSpace X] (x y : X) :
    dist (mk 0 x) (mk 0 y) = 0 := by
  classical simp [dist_mk]

@[simp]
theorem dist_mk_top {X : Type u} [MetricSpace X] (x y : X) [Decidable (x = y)] :
    dist (mk ⊤ x) (mk ⊤ y) = if x = y then 0 else 1 := by
  simp [dist_mk]

@[simp]
theorem dist_mk_of_ne_zero_ne_top {r : ℝ≥0∞} (hr0 : r ≠ 0) (hrtop : r ≠ ⊤)
    {X : Type u} [MetricSpace X] (x y : X) :
    dist (mk r x) (mk r y) = min (r.toReal * dist x y) 1 := by
  classical simp [dist_mk, hr0, hrtop]

instance instIsOneBoundedMetric (r : ℝ≥0∞) {X : Type u} [MetricSpace X] :
    IsOneBoundedMetric (BoundedScaled r X) where
  dist_le_one p q := ind (fun x ↦ ind (fun y ↦ by
    classical
    rw [dist_mk]
    split_ifs
    · exact zero_le_one
    · exact zero_le_one
    · exact le_rfl
    · exact min_le_right _ _) q) p

instance instCompleteSpace (r : ℝ≥0∞) {X : Type u} [MetricSpace X] [CompleteSpace X] :
    CompleteSpace (BoundedScaled r X) := by
  classical
  by_cases hr0 : r = 0
  · subst hr0; infer_instance
  · by_cases hrtop : r = ⊤
    · subst hrtop
      refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
      rcases Metric.cauchySeq_iff.mp hu (1 / 2) (by norm_num) with ⟨N, hN⟩
      refine ⟨u N, Metric.tendsto_atTop.mpr fun ε hε ↦ ⟨N, fun n hn ↦ ?_⟩⟩
      have hlt : dist (u n) (u N) < 1 / 2 := hN n hn N le_rfl
      have heq : u n = u N := by
        rw [← mk_unmk ENNReal.top_ne_zero (u n), ← mk_unmk ENNReal.top_ne_zero (u N)] at hlt ⊢
        rw [dist_mk_top] at hlt
        by_contra hne
        have hne' : unmk ENNReal.top_ne_zero (u n) ≠ unmk ENNReal.top_ne_zero (u N) :=
          fun h ↦ hne (congrArg (mk ⊤) h)
        simp [hne'] at hlt
        linarith
      simpa [heq] using hε
    · have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
      have heq : UniformEquiv (BoundedScaled r X) X :=
        { toEquiv := equivOfNeZero hr0
          uniformContinuous_toFun := by
            rw [Metric.uniformContinuous_iff]
            intro ε hε
            refine ⟨min (r.toReal * ε) 1, lt_min (mul_pos hrpos hε) zero_lt_one,
              fun {p q} hpq ↦ ?_⟩
            rw [← mk_unmk hr0 p, ← mk_unmk hr0 q, dist_mk_of_ne_zero_ne_top hr0 hrtop] at hpq
            have hlt1 : min (r.toReal * dist (unmk hr0 p) (unmk hr0 q)) 1 < 1 :=
              lt_of_lt_of_le hpq (min_le_right _ _)
            have hmul : r.toReal * dist (unmk hr0 p) (unmk hr0 q) < r.toReal * ε := by
              have hle : r.toReal * dist (unmk hr0 p) (unmk hr0 q) < 1 := by
                by_contra hge
                rw [min_eq_right (not_lt.mp hge)] at hlt1
                exact lt_irrefl 1 hlt1
              rw [min_eq_left hle.le] at hpq
              exact lt_of_lt_of_le hpq (min_le_left _ _)
            simp only [Equiv.toFun_as_coe, equivOfNeZero_apply]
            exact lt_of_mul_lt_mul_left hmul hrpos.le
          uniformContinuous_invFun := by
            rw [Metric.uniformContinuous_iff]
            intro ε hε
            refine ⟨ε / r.toReal, div_pos hε hrpos, fun {x y} hxy ↦ ?_⟩
            simp only [Equiv.invFun_as_coe, equivOfNeZero_symm_apply]
            rw [dist_mk_of_ne_zero_ne_top hr0 hrtop]
            exact lt_of_le_of_lt (min_le_left _ _) ((lt_div_iff₀' hrpos).mp hxy) }
      exact heq.completeSpace_iff.mpr inferInstance

/-- Functorial action of `BoundedScaled r` on non-expansive maps. -/
noncomputable def map (r : ℝ≥0∞) {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (f : NonExpansiveMap X Y) : NonExpansiveMap (BoundedScaled r X) (BoundedScaled r Y) :=
  NonExpansiveMap.ofDistLe
    (lift (fun x ↦ mk r (f x)) fun x y h ↦ mk_eq_mk_iff.mpr (h.imp id (congrArg f)))
    fun p q ↦ ind (fun x ↦ ind (fun y ↦ by
      classical
      simp only [lift_mk, dist_mk]
      by_cases hr0 : r = 0
      · simp [hr0]
      · by_cases hrtop : r = ⊤
        · simp only [hrtop, ENNReal.top_ne_zero, ↓reduceIte]
          by_cases hxy : x = y
          · subst hxy; simp
          · by_cases hfx : f x = f y <;> simp [hxy, hfx]
        · simp only [hr0, hrtop, ↓reduceIte]
          exact min_le_min_right 1
            (mul_le_mul_of_nonneg_left (f.dist_le x y) ENNReal.toReal_nonneg)) q) p

@[simp, grind =]
theorem map_mk (r : ℝ≥0∞) {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (f : NonExpansiveMap X Y) (x : X) :
    map r f (mk r x) = mk r (f x) := by rfl

/-- For finite positive `r`, a map `BoundedScaled r X → Y` into a 1-bounded space is non-expansive
if and only if `f ∘ mk r` is `r.toNNReal`-Lipschitz. -/
theorem lipschitzWith_one_iff {r : ℝ≥0∞} (hr0 : r ≠ 0) (hrtop : r ≠ ⊤)
    {X : Type u} {Y : Type v} [MetricSpace X] [PseudoMetricSpace Y] [IsOneBoundedMetric Y]
    (f : BoundedScaled r X → Y) :
    LipschitzWith 1 f ↔ LipschitzWith r.toNNReal (f ∘ mk r) := by
  constructor
  · intro hf
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have h := hf.dist_le_mul (mk r x) (mk r y)
    simp only [NNReal.coe_one, one_mul, dist_mk_of_ne_zero_ne_top hr0 hrtop] at h
    exact h.trans (min_le_left _ _)
  · intro hf
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ind (fun x ↦ ind (fun y ↦ ?_) q) p
    simp only [NNReal.coe_one, one_mul, dist_mk_of_ne_zero_ne_top hr0 hrtop]
    refine le_min ?_ (IsOneBoundedMetric.dist_le_one _ _)
    exact hf.dist_le_mul x y

end BoundedScaled

end BoundedScaled

end Metric
