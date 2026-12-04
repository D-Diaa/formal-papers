module

public import PaperLib.Algebra.Universal.BarycentricAlgebra.Basic
public import PaperLib.Algebra.Universal.BarycentricAlgebra.ConvexSpace
public import PaperLib.Algebra.Quantale.UnitIntervalMetric
public import PaperLib.Topology.MetricSpace.BoundedCompleteCat

/-!
# Interpolative Barycentric Algebras and Coupling Distance Bounds

Develops the theory of interpolative barycentric algebras (metric barycentric algebras on
1-bounded metric spaces in the sense of Mardare--Panangaden--Plotkin), their non-expansive
homomorphisms, closure under standard metric combinators, finite-coupling distance inequalities,
and negative separation witnesses. All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.BarycentricAlgebra.mulParam`, `PaperLib.BarycentricAlgebra.assocRightParam`,
  `PaperLib.BarycentricAlgebra.oplus`: left-weighted binary convex combination `p x + (1 - p) y`.
- `PaperLib.BarycentricAlgebra.IsInterpolativeBarycentric`,
  `PaperLib.BarycentricAlgebra.oplusNonExpansive`: interpolative barycentric algebra typeclass and
  non-expansive binary combination on scaled tensor products.
- `PaperLib.BarycentricAlgebra.IBAlgebraHom`, `PaperLib.BarycentricAlgebra.IsIBHom`,
  `PaperLib.BarycentricAlgebra.IsScaledIBHom`: bundled non-expansive barycentric homomorphisms and
  unbundled/scaled homomorphism predicates.
- `PaperLib.BarycentricAlgebra.instBarycentricAlgebraPUnit`,
  `PaperLib.BarycentricAlgebra.instIsInterpolativeBarycentricPUnit`,
  `PaperLib.BarycentricAlgebra.instIsInterpolativeBarycentricUnitInterval`,
  `PaperLib.BarycentricAlgebra.instIsInterpolativeBarycentricProd`,
  `PaperLib.BarycentricAlgebra.instBarycentricAlgebraBoundedTensor`,
  `PaperLib.BarycentricAlgebra.instBarycentricAlgebraBoundedNonExpansiveMap`,
  `PaperLib.BarycentricAlgebra.instIsInterpolativeBarycentricBoundedNonExpansiveMap`,
  `PaperLib.BarycentricAlgebra.barycentricAlgebraBoundedScaled`: closure constructions.

## Main results

- `PaperLib.BarycentricAlgebra.oplus_idem`, `PaperLib.BarycentricAlgebra.oplus_comm`,
  `PaperLib.BarycentricAlgebra.oplus_assoc`,
  `PaperLib.BarycentricAlgebra.isInterpolativeBarycentric_iff_dist_oplus_le`,
  `PaperLib.BarycentricAlgebra.isInterpolativeBarycentric_iff_nonExpansive_oplus`,
  `PaperLib.BarycentricAlgebra.oplus_unitInterval_eq_qAdd_qScale`: algebraic and metric
  characterizations of interpolative barycentric algebras.
- `PaperLib.BarycentricAlgebra.isInterpolativeBarycentric_boundedScaled`,
  `PaperLib.BarycentricAlgebra.isInterpolativeBarycentric_boundedTensor_scaled`,
  `PaperLib.BarycentricAlgebra.dist_iterOp_le`,
  `PaperLib.BarycentricAlgebra.dist_simplexComb_le_sum`,
  `PaperLib.BarycentricAlgebra.dist_simplexComb_le_of_coupling`,
  `PaperLib.BarycentricAlgebra.dist_simplexComb_map_le_of_coupling`: scaling closure and
  finite-coupling distance bounds.
- `PaperLib.BarycentricAlgebra.not_isInterpolativeBarycentric_boundedDiscrete_bool`,
  `PaperLib.BarycentricAlgebra.not_isInterpolativeBarycentric_boundedTensor_unitInterval`:
  negative separation witnesses.

## References

- R. Mardare, P. Panangaden, and G. Plotkin, *Quantitative Algebraic Reasoning*, in Proc. 31st
  Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2016), 700–709.
  DOI: 10.1145/2933575.2934518.
-/

public section

namespace PaperLib

open scoped ENNReal NNReal

universe u v w

namespace BarycentricAlgebra

/-! ### 1. Left-Weighted Binary Convex Combination `oplus` -/

section Oplus

/-- Product parameter `p * q` in `Set.Ioo (0 : ℝ) 1`. -/
def mulParam (p q : Set.Ioo (0 : ℝ) 1) : Set.Ioo (0 : ℝ) 1 :=
  p * q

/-- Definitional unfolding of `BarycentricAlgebra.mulParam`. -/
theorem mulParam_def (p q : Set.Ioo (0 : ℝ) 1) : mulParam p q = p * q := by rfl

/-- Real value of `BarycentricAlgebra.mulParam p q`. -/
@[simp, norm_cast, grind =]
theorem coe_mulParam (p q : Set.Ioo (0 : ℝ) 1) :
    (mulParam p q : ℝ) = (p : ℝ) * (q : ℝ) := by rfl

/-- Right reweighting parameter `(q - p * q) / (1 - p * q)` in `Set.Ioo (0 : ℝ) 1` for
left-weighted skew-associativity. -/
noncomputable def assocRightParam (p q : Set.Ioo (0 : ℝ) 1) : Set.Ioo (0 : ℝ) 1 :=
  ⟨((q : ℝ) - (p : ℝ) * (q : ℝ)) / (1 - (p : ℝ) * (q : ℝ)), by
    have hnum : 0 < (q : ℝ) - (p : ℝ) * (q : ℝ) := by nlinarith [p.2.1, p.2.2, q.2.1, q.2.2]
    have hden : 0 < 1 - (p : ℝ) * (q : ℝ) := by nlinarith [p.2.1, p.2.2, q.2.1, q.2.2]
    exact ⟨div_pos hnum hden, (div_lt_one hden).2 (by linarith [q.2.2])⟩⟩

/-- Definitional unfolding of `BarycentricAlgebra.assocRightParam`. -/
theorem assocRightParam_def (p q : Set.Ioo (0 : ℝ) 1) :
    (assocRightParam p q : ℝ) = ((q : ℝ) - (p : ℝ) * (q : ℝ)) / (1 - (p : ℝ) * (q : ℝ)) := by rfl

/-- Real value of `BarycentricAlgebra.assocRightParam p q`. -/
@[simp, norm_cast, grind =]
theorem coe_assocRightParam (p q : Set.Ioo (0 : ℝ) 1) :
    (assocRightParam p q : ℝ) = ((q : ℝ) - (p : ℝ) * (q : ℝ)) / (1 - (p : ℝ) * (q : ℝ)) := by rfl

/-- Left-weighted binary convex combination `oplus p x y`, modeling `p * x + (1 - p) * y` for
`p ∈ Set.Ioo (0 : ℝ) 1`, defined as `op (compl p) x y`. -/
def oplus {X : Type u} [BarycentricAlgebra X] (p : Set.Ioo (0 : ℝ) 1) (x y : X) : X :=
  op (compl p) x y

/-- Definitional unfolding of `BarycentricAlgebra.oplus`. -/
theorem oplus_def {X : Type u} [BarycentricAlgebra X] (p : Set.Ioo (0 : ℝ) 1) (x y : X) :
    oplus p x y = op (compl p) x y := by rfl

/-- Recovering `op` from `oplus` by complementing the parameter. -/
theorem op_eq_oplus {X : Type u} [BarycentricAlgebra X] (p : Set.Ioo (0 : ℝ) 1) (x y : X) :
    op p x y = oplus (compl p) x y := by
  rw [oplus_def, compl_compl]

/-- Idempotence of `oplus`: `oplus p x x = x`. -/
@[simp, grind =]
theorem oplus_idem {X : Type u} [BarycentricAlgebra X] (p : Set.Ioo (0 : ℝ) 1) (x : X) :
    oplus p x x = x :=
  op_self (compl p) x

/-- Skew-commutativity of `oplus`: `oplus p x y = oplus (compl p) y x`. -/
theorem oplus_comm {X : Type u} [BarycentricAlgebra X] (p : Set.Ioo (0 : ℝ) 1) (x y : X) :
    oplus p x y = oplus (compl p) y x := by
  rw [oplus_def, oplus_def, op_symm (compl p) x y]

/-- Left-weighted skew-associativity of `oplus`:
`(x ⊕_p y) ⊕_q z = x ⊕_{p q} (y ⊕_{(q - p q) / (1 - p q)} z)`. -/
theorem oplus_assoc {X : Type u} [BarycentricAlgebra X] (p q : Set.Ioo (0 : ℝ) 1) (x y z : X) :
    oplus q (oplus p x y) z = oplus (mulParam p q) x (oplus (assocRightParam p q) y z) := by
  rw [oplus_def, oplus_def, oplus_def, oplus_def, op_assoc]
  have h1 : dualMul (compl q) (compl p) = compl (mulParam p q) := by
    apply Subtype.ext
    simp only [coe_dualMul, coe_compl, coe_mulParam]
    ring
  have h2 : divDualMul (compl q) (compl p) = compl (assocRightParam p q) := by
    apply Subtype.ext
    have hden : 1 - (p : ℝ) * (q : ℝ) ≠ 0 := by nlinarith [p.2.1, p.2.2, q.2.1, q.2.2]
    simp only [coe_divDualMul, coe_compl, coe_assocRightParam]
    have hsimp : (1 - (p : ℝ)) + (1 - (q : ℝ)) - (1 - (p : ℝ)) * (1 - (q : ℝ)) =
        1 - (p : ℝ) * (q : ℝ) := by ring
    rw [hsimp, eq_sub_iff_add_eq, ← add_div]
    have hnum : (1 - (q : ℝ)) + ((q : ℝ) - (p : ℝ) * (q : ℝ)) = 1 - (p : ℝ) * (q : ℝ) := by ring
    rw [hnum, div_self hden]
  rw [h1, h2]

end Oplus

/-! ### 2. Interpolative Barycentric Algebras -/

/-- A 1-bounded metric space equipped with a barycentric algebra structure is **interpolative**
if its binary convex combination satisfies the quantitative interpolation inequality
`dist (op p x y) (op p x' y') ≤ (1 - p) * dist x x' + p * dist y y'`. -/
class IsInterpolativeBarycentric (X : Type u) [MetricSpace X] [Metric.IsOneBoundedMetric X]
    [BarycentricAlgebra X] : Prop where
  /-- Interpolative distance bound for `BarycentricAlgebra.op`. -/
  dist_op_le : ∀ (p : Set.Ioo (0 : ℝ) 1) (x y x' y' : X),
    dist (op p x y) (op p x' y') ≤ (1 - (p : ℝ)) * dist x x' + (p : ℝ) * dist y y'

/-- Exact distance formula on the scaled tensor product
`BoundedTensor (BoundedScaled (ENNReal.ofReal p) X) (BoundedScaled (ENNReal.ofReal (1 - p)) X)`
for a 1-bounded metric space `X` and `p ∈ (0, 1)`. -/
theorem dist_boundedTensor_scaled_eq {X : Type u} [MetricSpace X] [Metric.IsOneBoundedMetric X]
    (p : Set.Ioo (0 : ℝ) 1) (x y x' y' : X) :
    dist
      (Metric.BoundedTensor.mk
        (Metric.BoundedScaled.mk (ENNReal.ofReal (p : ℝ)) x)
        (Metric.BoundedScaled.mk (ENNReal.ofReal (1 - (p : ℝ))) y))
      (Metric.BoundedTensor.mk
        (Metric.BoundedScaled.mk (ENNReal.ofReal (p : ℝ)) x')
        (Metric.BoundedScaled.mk (ENNReal.ofReal (1 - (p : ℝ))) y')) =
      (p : ℝ) * dist x x' + (1 - (p : ℝ)) * dist y y' := by
  have hp0 : ENNReal.ofReal (p : ℝ) ≠ 0 := (ENNReal.ofReal_pos.2 p.2.1).ne'
  have hq0 : ENNReal.ofReal (1 - (p : ℝ)) ≠ 0 := (ENNReal.ofReal_pos.2 (sub_pos.2 p.2.2)).ne'
  have hx1 : dist x x' ≤ 1 := Metric.IsOneBoundedMetric.dist_le_one x x'
  have hy1 : dist y y' ≤ 1 := Metric.IsOneBoundedMetric.dist_le_one y y'
  have hpx : (p : ℝ) * dist x x' ≤ 1 := by nlinarith [p.2.1, p.2.2, dist_nonneg (x := x) (y := x')]
  have hqy : (1 - (p : ℝ)) * dist y y' ≤ 1 := by
    nlinarith [p.2.1, p.2.2, dist_nonneg (x := y) (y := y')]
  have hsum : (p : ℝ) * dist x x' + (1 - (p : ℝ)) * dist y y' ≤ 1 := by nlinarith [p.2.1, p.2.2]
  rw [Metric.BoundedTensor.dist_eq,
    Metric.BoundedScaled.dist_mk_of_ne_zero_ne_top hp0 ENNReal.ofReal_ne_top,
    Metric.BoundedScaled.dist_mk_of_ne_zero_ne_top hq0 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal p.2.1.le, ENNReal.toReal_ofReal (sub_nonneg.2 p.2.2.le),
    min_eq_left hpx, min_eq_left hqy, min_eq_left hsum]

/-- Unbundled operation `oplus p` viewed as a function on the scaled tensor product
`BoundedTensor (BoundedScaled (ENNReal.ofReal p) X) (BoundedScaled (ENNReal.ofReal (1 - p)) X)`. -/
noncomputable def oplusScaledFun {X : Type u} [BarycentricAlgebra X] (p : Set.Ioo (0 : ℝ) 1) :
    Metric.BoundedTensor
      (Metric.BoundedScaled (ENNReal.ofReal (p : ℝ)) X)
      (Metric.BoundedScaled (ENNReal.ofReal (1 - (p : ℝ))) X) → X :=
  fun t ↦ oplus p
    (Metric.BoundedScaled.unmk (ENNReal.ofReal_pos.2 p.2.1).ne' t.fst)
    (Metric.BoundedScaled.unmk (ENNReal.ofReal_pos.2 (sub_pos.2 p.2.2)).ne' t.snd)

/-- Definitional unfolding of `BarycentricAlgebra.oplusScaledFun`. -/
theorem oplusScaledFun_def {X : Type u} [BarycentricAlgebra X] (p : Set.Ioo (0 : ℝ) 1) :
    oplusScaledFun (X := X) p =
      fun t ↦ oplus p
        (Metric.BoundedScaled.unmk (ENNReal.ofReal_pos.2 p.2.1).ne' t.fst)
        (Metric.BoundedScaled.unmk (ENNReal.ofReal_pos.2 (sub_pos.2 p.2.2)).ne' t.snd) := by rfl

@[simp, grind =]
theorem oplusScaledFun_mk {X : Type u} [BarycentricAlgebra X]
    (p : Set.Ioo (0 : ℝ) 1) (x y : X) :
    oplusScaledFun (X := X) p
      ⟨Metric.BoundedScaled.mk (ENNReal.ofReal (p : ℝ)) x,
       Metric.BoundedScaled.mk (ENNReal.ofReal (1 - (p : ℝ))) y⟩ =
      oplus p x y := by
  simp only [oplusScaledFun_def, Metric.BoundedScaled.unmk_mk]

section Interpolative

variable {X : Type u} [MetricSpace X] [Metric.IsOneBoundedMetric X] [BarycentricAlgebra X]

/-- Interpolative distance bound for the left-weighted operation `oplus`. -/
theorem dist_oplus_le [IsInterpolativeBarycentric X] (p : Set.Ioo (0 : ℝ) 1) (x y x' y' : X) :
    dist (oplus p x y) (oplus p x' y') ≤ (p : ℝ) * dist x x' + (1 - (p : ℝ)) * dist y y' := by
  have h := IsInterpolativeBarycentric.dist_op_le (compl p) x y x' y'
  simpa only [oplus_def, coe_compl, sub_sub_cancel] using h

/-- Characterization of `IsInterpolativeBarycentric` in terms of `oplus`. -/
theorem isInterpolativeBarycentric_iff_dist_oplus_le :
    IsInterpolativeBarycentric X ↔
      ∀ (p : Set.Ioo (0 : ℝ) 1) (x y x' y' : X),
        dist (oplus p x y) (oplus p x' y') ≤ (p : ℝ) * dist x x' + (1 - (p : ℝ)) * dist y y' := by
  constructor
  · intro _ p x y x' y'
    exact dist_oplus_le p x y x' y'
  · intro h
    refine ⟨fun p x y x' y' ↦ ?_⟩
    have h' := h (compl p) x y x' y'
    simpa only [oplus_def, compl_compl, coe_compl, sub_sub_cancel] using h'

/-- `IsInterpolativeBarycentric X` holds if and only if for every `p ∈ (0, 1)`, `oplus p` is
non-expansive from `(p · X) ⊗ ((1 - p) · X)` into `X`. -/
theorem isInterpolativeBarycentric_iff_nonExpansive_oplus :
    IsInterpolativeBarycentric X ↔
      ∀ (p : Set.Ioo (0 : ℝ) 1), LipschitzWith 1 (oplusScaledFun (X := X) p) := by
  rw [isInterpolativeBarycentric_iff_dist_oplus_le]
  constructor
  · intro h p
    refine LipschitzWith.of_dist_le_mul fun t t' ↦ ?_
    rcases t with ⟨a, b⟩
    rcases t' with ⟨a', b'⟩
    refine Metric.BoundedScaled.ind (fun x ↦ Metric.BoundedScaled.ind (fun y ↦
      Metric.BoundedScaled.ind (fun x' ↦ Metric.BoundedScaled.ind (fun y' ↦ ?_) b') a') b) a
    simp only [NNReal.coe_one, one_mul, oplusScaledFun_mk]
    rw [dist_boundedTensor_scaled_eq]
    exact h p x y x' y'
  · intro h p x y x' y'
    have hlip := (h p).dist_le_mul
      ⟨Metric.BoundedScaled.mk (ENNReal.ofReal (p : ℝ)) x,
       Metric.BoundedScaled.mk (ENNReal.ofReal (1 - (p : ℝ))) y⟩
      ⟨Metric.BoundedScaled.mk (ENNReal.ofReal (p : ℝ)) x',
       Metric.BoundedScaled.mk (ENNReal.ofReal (1 - (p : ℝ))) y'⟩
    simp only [NNReal.coe_one, one_mul, oplusScaledFun_mk] at hlip
    rwa [dist_boundedTensor_scaled_eq] at hlip

/-- Bundled non-expansive map `(p · X) ⊗ ((1 - p) · X) → X` realizing `oplus p` in any
interpolative barycentric algebra `X`. -/
noncomputable def oplusNonExpansive [IsInterpolativeBarycentric X] (p : Set.Ioo (0 : ℝ) 1) :
    Metric.NonExpansiveMap
      (Metric.BoundedTensor
        (Metric.BoundedScaled (ENNReal.ofReal (p : ℝ)) X)
        (Metric.BoundedScaled (ENNReal.ofReal (1 - (p : ℝ))) X)) X where
  toFun := oplusScaledFun (X := X) p
  lipschitzWith_one' := (isInterpolativeBarycentric_iff_nonExpansive_oplus.1 inferInstance) p

/-- Definitional unfolding of `BarycentricAlgebra.oplusNonExpansive`. -/
theorem oplusNonExpansive_def [IsInterpolativeBarycentric X] (p : Set.Ioo (0 : ℝ) 1) :
    oplusNonExpansive (X := X) p =
      ⟨oplusScaledFun (X := X) p,
        (isInterpolativeBarycentric_iff_nonExpansive_oplus.1 inferInstance) p⟩ := by rfl

@[simp, grind =]
theorem oplusNonExpansive_apply [IsInterpolativeBarycentric X] (p : Set.Ioo (0 : ℝ) 1)
    (t : Metric.BoundedTensor
      (Metric.BoundedScaled (ENNReal.ofReal (p : ℝ)) X)
      (Metric.BoundedScaled (ENNReal.ofReal (1 - (p : ℝ))) X)) :
    oplusNonExpansive (X := X) p t = oplusScaledFun (X := X) p t := by rfl

@[grind =]
theorem oplusNonExpansive_mk [IsInterpolativeBarycentric X] (p : Set.Ioo (0 : ℝ) 1) (x y : X) :
    oplusNonExpansive (X := X) p
      ⟨Metric.BoundedScaled.mk (ENNReal.ofReal (p : ℝ)) x,
       Metric.BoundedScaled.mk (ENNReal.ofReal (1 - (p : ℝ))) y⟩ =
      oplus p x y :=
  oplusScaledFun_mk p x y

end Interpolative

/-! ### 3. Homomorphisms and Scaled Homomorphisms -/

/-- A bundled **homomorphism of interpolative barycentric algebras** is a non-expansive map
preserving the binary barycentric operations `op p` for all `p ∈ (0, 1)`. -/
structure IBAlgebraHom (X : Type u) (Y : Type v)
    [MetricSpace X] [Metric.IsOneBoundedMetric X]
    [BarycentricAlgebra X] [IsInterpolativeBarycentric X]
    [MetricSpace Y] [Metric.IsOneBoundedMetric Y]
    [BarycentricAlgebra Y] [IsInterpolativeBarycentric Y]
    extends Metric.NonExpansiveMap X Y where
  /-- Preservation of `BarycentricAlgebra.op p` for all `p ∈ (0, 1)`. -/
  map_op' : ∀ (p : Set.Ioo (0 : ℝ) 1) (x y : X),
    toFun (op p x y) = op p (toFun x) (toFun y)

namespace IBAlgebraHom

variable {X : Type u} {Y : Type v} {Z : Type w}
  [MetricSpace X] [Metric.IsOneBoundedMetric X]
  [BarycentricAlgebra X] [IsInterpolativeBarycentric X]
  [MetricSpace Y] [Metric.IsOneBoundedMetric Y]
  [BarycentricAlgebra Y] [IsInterpolativeBarycentric Y]
  [MetricSpace Z] [Metric.IsOneBoundedMetric Z]
  [BarycentricAlgebra Z] [IsInterpolativeBarycentric Z]

instance instFunLike : FunLike (IBAlgebraHom X Y) X Y where
  coe f := f.toFun
  coe_injective f g h := by
    rcases f with ⟨⟨f, hf1⟩, hf2⟩
    rcases g with ⟨⟨g, hg1⟩, hg2⟩
    cases h
    rfl

/-- Two homomorphisms of interpolative barycentric algebras are equal iff they agree pointwise. -/
@[ext]
theorem ext {f g : IBAlgebraHom X Y} (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp]
theorem coe_toNonExpansiveMap (f : IBAlgebraHom X Y) (x : X) :
    f.toNonExpansiveMap x = f x := by rfl

/-- Underlying function of an `IBAlgebraHom` is `1`-Lipschitz. -/
theorem lipschitzWith (f : IBAlgebraHom X Y) : LipschitzWith 1 f :=
  f.lipschitzWith_one'

/-- Every `IBAlgebraHom` is non-expansive. -/
theorem dist_le (f : IBAlgebraHom X Y) (x y : X) : dist (f x) (f y) ≤ dist x y :=
  f.toNonExpansiveMap.dist_le x y

/-- Every `IBAlgebraHom` preserves `BarycentricAlgebra.op`. -/
@[simp, grind =]
theorem map_op (f : IBAlgebraHom X Y) (p : Set.Ioo (0 : ℝ) 1) (x y : X) :
    f (op p x y) = op p (f x) (f y) :=
  f.map_op' p x y

/-- Every `IBAlgebraHom` preserves `BarycentricAlgebra.oplus`. -/
@[simp, grind =]
theorem map_oplus (f : IBAlgebraHom X Y) (p : Set.Ioo (0 : ℝ) 1) (x y : X) :
    f (oplus p x y) = oplus p (f x) (f y) :=
  f.map_op (compl p) x y

/-- Forget the metric structure of an `IBAlgebraHom` to obtain a `BarycentricHom`. -/
def toBarycentricHom (f : IBAlgebraHom X Y) : BarycentricHom X Y where
  toFun := f
  map_op' := f.map_op

/-- Definitional unfolding of `IBAlgebraHom.toBarycentricHom`. -/
theorem toBarycentricHom_def (f : IBAlgebraHom X Y) :
    f.toBarycentricHom = ⟨f, f.map_op⟩ := by rfl

@[simp, grind =]
theorem toBarycentricHom_apply (f : IBAlgebraHom X Y) (x : X) :
    f.toBarycentricHom x = f x := by rfl

variable (X) in
/-- Identity homomorphism on an interpolative barycentric algebra `X`. -/
def id : IBAlgebraHom X X where
  toNonExpansiveMap := Metric.NonExpansiveMap.id X
  map_op' _ _ _ := rfl

variable (X) in
/-- Definitional unfolding of `IBAlgebraHom.id`. -/
theorem id_def :
    IBAlgebraHom.id X = ⟨Metric.NonExpansiveMap.id X, fun _ _ _ ↦ rfl⟩ := by rfl

@[simp, grind =]
theorem id_apply (x : X) : IBAlgebraHom.id X x = x := by rfl

/-- Composition of interpolative barycentric algebra homomorphisms. -/
def comp (g : IBAlgebraHom Y Z) (f : IBAlgebraHom X Y) : IBAlgebraHom X Z where
  toNonExpansiveMap := g.toNonExpansiveMap.comp f.toNonExpansiveMap
  map_op' p x y := by
    change g (f (op p x y)) = op p (g (f x)) (g (f y))
    rw [f.map_op, g.map_op]

/-- Definitional unfolding of `IBAlgebraHom.comp`. -/
theorem comp_def (g : IBAlgebraHom Y Z) (f : IBAlgebraHom X Y) :
    g.comp f = ⟨g.toNonExpansiveMap.comp f.toNonExpansiveMap, fun p x y ↦ by
      change g (f (op p x y)) = op p (g (f x)) (g (f y))
      rw [f.map_op, g.map_op]⟩ := by rfl

@[simp, grind =]
theorem comp_apply (g : IBAlgebraHom Y Z) (f : IBAlgebraHom X Y) (x : X) :
    (g.comp f) x = g (f x) := by rfl

@[simp, grind =]
theorem comp_id (f : IBAlgebraHom X Y) : f.comp (IBAlgebraHom.id X) = f :=
  ext fun _ ↦ rfl

@[simp, grind =]
theorem id_comp (f : IBAlgebraHom X Y) : (IBAlgebraHom.id Y).comp f = f :=
  ext fun _ ↦ rfl

/-- Associativity of composition of `IBAlgebraHom`s. -/
theorem comp_assoc {W : Type*} [MetricSpace W] [Metric.IsOneBoundedMetric W]
    [BarycentricAlgebra W] [IsInterpolativeBarycentric W]
    (h : IBAlgebraHom Z W) (g : IBAlgebraHom Y Z) (f : IBAlgebraHom X Y) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  ext fun _ ↦ rfl

variable (X) in
/-- Constant homomorphism into an interpolative barycentric algebra. -/
def const (y : Y) : IBAlgebraHom X Y where
  toNonExpansiveMap := Metric.NonExpansiveMap.const X y
  map_op' p _ _ := (op_self p y).symm

variable (X) in
/-- Definitional unfolding of `IBAlgebraHom.const`. -/
theorem const_def (y : Y) :
    const X y = ⟨Metric.NonExpansiveMap.const X y, fun p _ _ ↦ (op_self p y).symm⟩ := by rfl

@[simp, grind =]
theorem const_apply (y : Y) (x : X) : const X y x = y := by rfl

end IBAlgebraHom

section HomPredicates

variable {X : Type u} {Y : Type v} [BarycentricAlgebra X] [BarycentricAlgebra Y]

/-- Predicate asserting that a function `f : X → Y` preserves the left-weighted barycentric
operations `oplus p` for all `p ∈ (0, 1)`. -/
def IsIBHom (f : X → Y) : Prop :=
  ∀ (p : Set.Ioo (0 : ℝ) 1) (x y : X), f (oplus p x y) = oplus p (f x) (f y)

/-- Unfolding characterization of `BarycentricAlgebra.IsIBHom`. -/
theorem isIBHom_iff (f : X → Y) :
    IsIBHom f ↔ ∀ (p : Set.Ioo (0 : ℝ) 1) (x y : X), f (oplus p x y) = oplus p (f x) (f y) :=
  Iff.rfl

/-- `IsIBHom f` is equivalent to preservation of `BarycentricAlgebra.op p` for all `p ∈ (0, 1)`. -/
theorem isIBHom_iff_map_op (f : X → Y) :
    IsIBHom f ↔ ∀ (p : Set.Ioo (0 : ℝ) 1) (x y : X), f (op p x y) = op p (f x) (f y) := by
  constructor
  · intro hf p x y
    rw [op_eq_oplus, op_eq_oplus]
    exact hf (compl p) x y
  · intro hf p x y
    exact hf (compl p) x y

/-- Predicate asserting that a map `f : Metric.BoundedScaled r X → Y` respects the barycentric
operation `oplus` on representatives in `X`. -/
def IsScaledIBHom {r : ℝ≥0∞} (f : Metric.BoundedScaled r X → Y) : Prop :=
  ∀ (p : Set.Ioo (0 : ℝ) 1) (x y : X),
    f (Metric.BoundedScaled.mk r (oplus p x y)) =
      oplus p (f (Metric.BoundedScaled.mk r x)) (f (Metric.BoundedScaled.mk r y))

/-- Unfolding characterization of `BarycentricAlgebra.IsScaledIBHom`. -/
theorem isScaledIBHom_iff {r : ℝ≥0∞} (f : Metric.BoundedScaled r X → Y) :
    IsScaledIBHom f ↔
      ∀ (p : Set.Ioo (0 : ℝ) 1) (x y : X),
        f (Metric.BoundedScaled.mk r (oplus p x y)) =
          oplus p (f (Metric.BoundedScaled.mk r x)) (f (Metric.BoundedScaled.mk r y)) :=
  Iff.rfl

/-- `IsScaledIBHom f` is equivalent to preserving `op` on representatives in `X`. -/
theorem isScaledIBHom_iff_map_op {r : ℝ≥0∞} (f : Metric.BoundedScaled r X → Y) :
    IsScaledIBHom f ↔
      ∀ (p : Set.Ioo (0 : ℝ) 1) (x y : X),
        f (Metric.BoundedScaled.mk r (op p x y)) =
          op p (f (Metric.BoundedScaled.mk r x)) (f (Metric.BoundedScaled.mk r y)) := by
  constructor
  · intro hf p x y
    rw [op_eq_oplus, op_eq_oplus]
    exact hf (compl p) x y
  · intro hf p x y
    exact hf (compl p) x y

/-- At scale `0`, every function `Metric.BoundedScaled 0 X → Y` automatically satisfies
`IsScaledIBHom`, because `BoundedScaled 0 X` is a subsingleton and `oplus` is idempotent. -/
theorem isScaledIBHom_zero (f : Metric.BoundedScaled 0 X → Y) : IsScaledIBHom f := by
  intro p x y
  have hx : Metric.BoundedScaled.mk 0 (oplus p x y) = Metric.BoundedScaled.mk 0 x :=
    Subsingleton.elim _ _
  have hy : Metric.BoundedScaled.mk 0 y = Metric.BoundedScaled.mk 0 x :=
    Subsingleton.elim _ _
  rw [hx, hy, oplus_idem]

end HomPredicates

/-! ### 4. Closure Constructions -/

section Closures

/-- Canonical barycentric algebra structure on `PUnit`. -/
instance instBarycentricAlgebraPUnit : BarycentricAlgebra PUnit.{u + 1} where
  op _ _ _ := PUnit.unit
  op_self _ _ := rfl
  op_symm _ _ _ := rfl
  op_assoc _ _ _ _ _ := rfl

/-- `PUnit` is an interpolative barycentric algebra. -/
instance instIsInterpolativeBarycentricPUnit : IsInterpolativeBarycentric PUnit.{u + 1} where
  dist_op_le p x y x' y' := by
    simp only [Subsingleton.elim x x', Subsingleton.elim y y', dist_self, mul_zero, add_zero,
      le_rfl]

/-- The closed unit interval `unitInterval` is an interpolative barycentric algebra under
`BarycentricAlgebra.instBarycentricAlgebraUnitInterval`. -/
instance instIsInterpolativeBarycentricUnitInterval :
    IsInterpolativeBarycentric unitInterval where
  dist_op_le p x y x' y' := by
    rw [Subtype.dist_eq, Subtype.dist_eq, Subtype.dist_eq,
      Real.dist_eq, Real.dist_eq, Real.dist_eq, coe_op_unitInterval, coe_op_unitInterval]
    have hsub :
        ((1 - (p : ℝ)) * (x : ℝ) + (p : ℝ) * (y : ℝ)) -
          ((1 - (p : ℝ)) * (x' : ℝ) + (p : ℝ) * (y' : ℝ)) =
          (1 - (p : ℝ)) * ((x : ℝ) - (x' : ℝ)) + (p : ℝ) * ((y : ℝ) - (y' : ℝ)) := by ring
    rw [hsub]
    calc
      |(1 - (p : ℝ)) * ((x : ℝ) - (x' : ℝ)) + (p : ℝ) * ((y : ℝ) - (y' : ℝ))|
          ≤ |(1 - (p : ℝ)) * ((x : ℝ) - (x' : ℝ))| + |(p : ℝ) * ((y : ℝ) - (y' : ℝ))| :=
            abs_add_le _ _
      _ = (1 - (p : ℝ)) * |(x : ℝ) - (x' : ℝ)| + (p : ℝ) * |(y : ℝ) - (y' : ℝ)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 p.2.2.le),
              abs_of_nonneg p.2.1.le]

/-- On `unitInterval`, the left-weighted convex combination `oplus p x y` agrees with the
Lawvere quantale operations `qAdd (qScale (ofReal p) x) (qScale (ofReal (1 - p)) y)`. -/
theorem oplus_unitInterval_eq_qAdd_qScale (p : Set.Ioo (0 : ℝ) 1) (x y : unitInterval) :
    oplus p x y =
      Quantale.qAdd
        (Quantale.qScale (ENNReal.ofReal (p : ℝ)) x)
        (Quantale.qScale (ENNReal.ofReal (1 - (p : ℝ))) y) := by
  apply Subtype.ext
  have hpx : (p : ℝ) * (x : ℝ) ≤ 1 := by nlinarith [p.2.1, p.2.2, x.2.1, x.2.2]
  have hqy : (1 - (p : ℝ)) * (y : ℝ) ≤ 1 := by nlinarith [p.2.1, p.2.2, y.2.1, y.2.2]
  have hsum : (p : ℝ) * (x : ℝ) + (1 - (p : ℝ)) * (y : ℝ) ≤ 1 := by
    nlinarith [p.2.1, p.2.2, x.2.2, y.2.2]
  rw [oplus_def, coe_op_unitInterval, coe_compl, sub_sub_cancel,
    Quantale.coe_qAdd,
    Quantale.coe_qScale_of_ne_top ENNReal.ofReal_ne_top,
    Quantale.coe_qScale_of_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal p.2.1.le, ENNReal.toReal_ofReal (sub_nonneg.2 p.2.2.le),
    min_eq_left hpx, min_eq_left hqy, min_eq_left hsum]

/-- Binary product `X × Y` (with the supremum metric) of interpolative barycentric algebras is
again an interpolative barycentric algebra. -/
instance instIsInterpolativeBarycentricProd {X : Type u} {Y : Type v}
    [MetricSpace X] [Metric.IsOneBoundedMetric X]
    [BarycentricAlgebra X] [IsInterpolativeBarycentric X]
    [MetricSpace Y] [Metric.IsOneBoundedMetric Y]
    [BarycentricAlgebra Y] [IsInterpolativeBarycentric Y] :
    IsInterpolativeBarycentric (X × Y) where
  dist_op_le p a b a' b' := by
    rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, Prod.fst_op, Prod.fst_op,
      Prod.snd_op, Prod.snd_op]
    have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.2 p.2.2.le
    have hp2 : 0 ≤ (p : ℝ) := p.2.1.le
    refine max_le ?_ ?_
    · calc dist (op p a.1 b.1) (op p a'.1 b'.1)
          ≤ (1 - (p : ℝ)) * dist a.1 a'.1 + (p : ℝ) * dist b.1 b'.1 :=
            IsInterpolativeBarycentric.dist_op_le p a.1 b.1 a'.1 b'.1
        _ ≤ (1 - (p : ℝ)) * max (dist a.1 a'.1) (dist a.2 a'.2) +
              (p : ℝ) * max (dist b.1 b'.1) (dist b.2 b'.2) :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hp1)
              (mul_le_mul_of_nonneg_left (le_max_left _ _) hp2)
    · calc dist (op p a.2 b.2) (op p a'.2 b'.2)
          ≤ (1 - (p : ℝ)) * dist a.2 a'.2 + (p : ℝ) * dist b.2 b'.2 :=
            IsInterpolativeBarycentric.dist_op_le p a.2 b.2 a'.2 b'.2
        _ ≤ (1 - (p : ℝ)) * max (dist a.1 a'.1) (dist a.2 a'.2) +
              (p : ℝ) * max (dist b.1 b'.1) (dist b.2 b'.2) :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hp1)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hp2)

/-- Coordinatewise barycentric algebra structure on `Metric.BoundedTensor X Y`. Unlike the
supremum product `X × Y`, the truncated `ℓ₁` tensor metric does not preserve
`IsInterpolativeBarycentric` in general (see
`not_isInterpolativeBarycentric_boundedTensor_unitInterval`). -/
instance instBarycentricAlgebraBoundedTensor {X : Type u} {Y : Type v}
    [BarycentricAlgebra X] [BarycentricAlgebra Y] :
    BarycentricAlgebra (Metric.BoundedTensor X Y) where
  op p a b := ⟨op p a.fst b.fst, op p a.snd b.snd⟩
  op_self p a := by
    rcases a with ⟨x, y⟩
    simp only [op_self]
  op_symm p a b := by
    rcases a with ⟨x₁, y₁⟩
    rcases b with ⟨x₂, y₂⟩
    simp only [op_symm p x₁ x₂, op_symm p y₁ y₂]
  op_assoc p r a b c := by
    rcases a with ⟨x₁, y₁⟩
    rcases b with ⟨x₂, y₂⟩
    rcases c with ⟨x₃, y₃⟩
    simp only [op_assoc]

@[simp, grind =]
theorem fst_op_boundedTensor {X : Type u} {Y : Type v}
    [BarycentricAlgebra X] [BarycentricAlgebra Y]
    (p : Set.Ioo (0 : ℝ) 1) (a b : Metric.BoundedTensor X Y) :
    (op p a b).fst = op p a.fst b.fst := by rfl

@[simp, grind =]
theorem snd_op_boundedTensor {X : Type u} {Y : Type v}
    [BarycentricAlgebra X] [BarycentricAlgebra Y]
    (p : Set.Ioo (0 : ℝ) 1) (a b : Metric.BoundedTensor X Y) :
    (op p a b).snd = op p a.snd b.snd := by rfl

@[simp, grind =]
theorem fst_oplus_boundedTensor {X : Type u} {Y : Type v}
    [BarycentricAlgebra X] [BarycentricAlgebra Y]
    (p : Set.Ioo (0 : ℝ) 1) (a b : Metric.BoundedTensor X Y) :
    (oplus p a b).fst = oplus p a.fst b.fst := by rfl

@[simp, grind =]
theorem snd_oplus_boundedTensor {X : Type u} {Y : Type v}
    [BarycentricAlgebra X] [BarycentricAlgebra Y]
    (p : Set.Ioo (0 : ℝ) 1) (a b : Metric.BoundedTensor X Y) :
    (oplus p a b).snd = oplus p a.snd b.snd := by rfl

section BoundedNonExpansiveMapClosure

variable {Y : Type v} {X : Type u}
  [MetricSpace Y] [Metric.IsOneBoundedMetric Y]
  [MetricSpace X] [Metric.IsOneBoundedMetric X]
  [BarycentricAlgebra X] [IsInterpolativeBarycentric X]

/-- Pointwise barycentric algebra structure on `Metric.BoundedNonExpansiveMap Y X` when `X` is an
interpolative barycentric algebra. -/
instance instBarycentricAlgebraBoundedNonExpansiveMap :
    BarycentricAlgebra (Metric.BoundedNonExpansiveMap Y X) where
  op p f g :=
    ⟨Metric.NonExpansiveMap.ofDistLe (fun y ↦ op p (f y) (g y)) fun y₁ y₂ ↦ by
      calc dist (op p (f y₁) (g y₁)) (op p (f y₂) (g y₂))
          ≤ (1 - (p : ℝ)) * dist (f y₁) (f y₂) + (p : ℝ) * dist (g y₁) (g y₂) :=
            IsInterpolativeBarycentric.dist_op_le p (f y₁) (g y₁) (f y₂) (g y₂)
        _ ≤ (1 - (p : ℝ)) * dist y₁ y₂ + (p : ℝ) * dist y₁ y₂ :=
            add_le_add
              (mul_le_mul_of_nonneg_left (f.dist_le y₁ y₂) (sub_nonneg.2 p.2.2.le))
              (mul_le_mul_of_nonneg_left (g.dist_le y₁ y₂) p.2.1.le)
        _ = dist y₁ y₂ := by ring⟩
  op_self p f := Metric.BoundedNonExpansiveMap.ext fun y ↦ op_self p (f y)
  op_symm p f g := Metric.BoundedNonExpansiveMap.ext fun y ↦ op_symm p (f y) (g y)
  op_assoc p r f g h := Metric.BoundedNonExpansiveMap.ext fun y ↦ op_assoc p r (f y) (g y) (h y)

@[simp, grind =]
theorem op_boundedNonExpansiveMap_apply (p : Set.Ioo (0 : ℝ) 1)
    (f g : Metric.BoundedNonExpansiveMap Y X) (y : Y) :
    op p f g y = op p (f y) (g y) := by rfl

@[simp, grind =]
theorem oplus_boundedNonExpansiveMap_apply (p : Set.Ioo (0 : ℝ) 1)
    (f g : Metric.BoundedNonExpansiveMap Y X) (y : Y) :
    oplus p f g y = oplus p (f y) (g y) := by rfl

/-- The supremum-metric function space `Metric.BoundedNonExpansiveMap Y X` inherits
`IsInterpolativeBarycentric` from `X`. -/
instance instIsInterpolativeBarycentricBoundedNonExpansiveMap :
    IsInterpolativeBarycentric (Metric.BoundedNonExpansiveMap Y X) where
  dist_op_le p f g f' g' := by
    have hr : 0 ≤ (1 - (p : ℝ)) * dist f f' + (p : ℝ) * dist g g' :=
      add_nonneg (mul_nonneg (sub_nonneg.2 p.2.2.le) dist_nonneg)
        (mul_nonneg p.2.1.le dist_nonneg)
    rw [Metric.BoundedNonExpansiveMap.dist_le_iff hr]
    intro y
    simp only [op_boundedNonExpansiveMap_apply]
    calc dist (op p (f y) (g y)) (op p (f' y) (g' y))
        ≤ (1 - (p : ℝ)) * dist (f y) (f' y) + (p : ℝ) * dist (g y) (g' y) :=
          IsInterpolativeBarycentric.dist_op_le p (f y) (g y) (f' y) (g' y)
      _ ≤ (1 - (p : ℝ)) * dist f f' + (p : ℝ) * dist g g' :=
          add_le_add
            (mul_le_mul_of_nonneg_left
              (Metric.BoundedNonExpansiveMap.dist_apply_le_dist f f' y)
              (sub_nonneg.2 p.2.2.le))
            (mul_le_mul_of_nonneg_left
              (Metric.BoundedNonExpansiveMap.dist_apply_le_dist g g' y)
              p.2.1.le)

end BoundedNonExpansiveMapClosure

/-- Induced barycentric algebra structure on the rescaled quotient `Metric.BoundedScaled q X`. -/
@[instance_reducible]
def barycentricAlgebraBoundedScaled (q : ℝ≥0∞) (X : Type u) [BarycentricAlgebra X] :
    BarycentricAlgebra (Metric.BoundedScaled q X) where
  op p :=
    Metric.BoundedScaled.lift
      (fun x ↦ Metric.BoundedScaled.lift (fun y ↦ Metric.BoundedScaled.mk q (op p x y))
        fun _ _ hy ↦ Metric.BoundedScaled.mk_eq_mk_iff.2
          (hy.imp id fun h ↦ congrArg (op p x) h))
      fun _ _ hx ↦ funext fun b ↦ Metric.BoundedScaled.ind (fun y ↦ by
        simp only [Metric.BoundedScaled.lift_mk]
        exact Metric.BoundedScaled.mk_eq_mk_iff.2
          (hx.imp id fun h ↦ congrArg (fun x ↦ op p x y) h)) b
  op_self p a := Metric.BoundedScaled.ind (fun x ↦ by
    simp only [Metric.BoundedScaled.lift_mk, op_self]) a
  op_symm p a b := Metric.BoundedScaled.ind (fun x ↦ Metric.BoundedScaled.ind (fun y ↦ by
    simp only [Metric.BoundedScaled.lift_mk]
    exact congrArg (Metric.BoundedScaled.mk q) (op_symm p x y)) b) a
  op_assoc p r a b c := Metric.BoundedScaled.ind (fun x ↦ Metric.BoundedScaled.ind (fun y ↦
    Metric.BoundedScaled.ind (fun z ↦ by
      simp only [Metric.BoundedScaled.lift_mk]
      exact congrArg (Metric.BoundedScaled.mk q) (op_assoc p r x y z)) c) b) a

@[simp, grind =]
theorem barycentricAlgebraBoundedScaled_op_mk (q : ℝ≥0∞) {X : Type u} [BarycentricAlgebra X]
    (p : Set.Ioo (0 : ℝ) 1) (x y : X) :
    @op (Metric.BoundedScaled q X) (barycentricAlgebraBoundedScaled q X) p
      (Metric.BoundedScaled.mk q x) (Metric.BoundedScaled.mk q y) =
      Metric.BoundedScaled.mk q (op p x y) := by
  change Metric.BoundedScaled.lift
    (fun a ↦ Metric.BoundedScaled.lift (fun b ↦ Metric.BoundedScaled.mk q (op p a b)) _) _
    (Metric.BoundedScaled.mk q x) (Metric.BoundedScaled.mk q y) = _
  simp only [Metric.BoundedScaled.lift_mk]

@[simp, grind =]
theorem barycentricAlgebraBoundedScaled_oplus_mk (q : ℝ≥0∞) {X : Type u} [BarycentricAlgebra X]
    (p : Set.Ioo (0 : ℝ) 1) (x y : X) :
    @oplus (Metric.BoundedScaled q X) (barycentricAlgebraBoundedScaled q X) p
      (Metric.BoundedScaled.mk q x) (Metric.BoundedScaled.mk q y) =
      Metric.BoundedScaled.mk q (oplus p x y) := by
  let _ := barycentricAlgebraBoundedScaled q X
  rw [oplus_def, oplus_def, barycentricAlgebraBoundedScaled_op_mk]

/-- Rescaling an interpolative barycentric algebra `X` by a factor `q ≤ 1` preserves
`IsInterpolativeBarycentric`. -/
theorem isInterpolativeBarycentric_boundedScaled {q : ℝ≥0∞} (hq : q ≤ 1) (X : Type u)
    [MetricSpace X] [Metric.IsOneBoundedMetric X]
    [BarycentricAlgebra X] [IsInterpolativeBarycentric X] :
    @IsInterpolativeBarycentric (Metric.BoundedScaled q X) _ _
      (barycentricAlgebraBoundedScaled q X) := by
  let _ := barycentricAlgebraBoundedScaled q X
  refine ⟨fun p a b a' b' ↦ ?_⟩
  refine Metric.BoundedScaled.ind (fun x ↦ Metric.BoundedScaled.ind (fun y ↦
    Metric.BoundedScaled.ind (fun x' ↦ Metric.BoundedScaled.ind (fun y' ↦ ?_) b') a') b) a
  rw [barycentricAlgebraBoundedScaled_op_mk, barycentricAlgebraBoundedScaled_op_mk]
  by_cases hq0 : q = 0
  · subst hq0
    simp only [Metric.BoundedScaled.dist_mk_zero, mul_zero, add_zero, le_rfl]
  · have hqtop : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hq
    have hq_le : q.toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hq
    have hq_nn : 0 ≤ q.toReal := ENNReal.toReal_nonneg
    have hx_le : q.toReal * dist x x' ≤ 1 := by
      nlinarith [Metric.IsOneBoundedMetric.dist_le_one x x', dist_nonneg (x := x) (y := x')]
    have hy_le : q.toReal * dist y y' ≤ 1 := by
      nlinarith [Metric.IsOneBoundedMetric.dist_le_one y y', dist_nonneg (x := y) (y := y')]
    have hop_le : q.toReal * dist (op p x y) (op p x' y') ≤ 1 := by
      nlinarith [Metric.IsOneBoundedMetric.dist_le_one (op p x y) (op p x' y'),
        dist_nonneg (x := op p x y) (y := op p x' y')]
    rw [Metric.BoundedScaled.dist_mk_of_ne_zero_ne_top hq0 hqtop,
      Metric.BoundedScaled.dist_mk_of_ne_zero_ne_top hq0 hqtop,
      Metric.BoundedScaled.dist_mk_of_ne_zero_ne_top hq0 hqtop,
      min_eq_left hop_le, min_eq_left hx_le, min_eq_left hy_le]
    have hstep := mul_le_mul_of_nonneg_left
      (IsInterpolativeBarycentric.dist_op_le p x y x' y') hq_nn
    linarith

private lemma dist_boundedScaled_mk_of_le_one {r : ℝ≥0∞} (hr : r ≤ 1) {X : Type u}
    [MetricSpace X] [Metric.IsOneBoundedMetric X] (x y : X) :
    dist (Metric.BoundedScaled.mk r x) (Metric.BoundedScaled.mk r y) = r.toReal * dist x y := by
  by_cases hr0 : r = 0
  · subst hr0
    simp only [Metric.BoundedScaled.dist_mk_zero, ENNReal.toReal_zero, zero_mul]
  · have hrtop : r ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hr
    have hr_le : r.toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hr
    have hle : r.toReal * dist x y ≤ 1 := by
      nlinarith [Metric.IsOneBoundedMetric.dist_le_one x y, dist_nonneg (x := x) (y := y),
        ENNReal.toReal_nonneg (a := r)]
    rw [Metric.BoundedScaled.dist_mk_of_ne_zero_ne_top hr0 hrtop, min_eq_left hle]

/-- The truncated `ℓ₁` tensor product `(p · X) ⊗ (q · Y)` of rescaled interpolative barycentric
algebras is an interpolative barycentric algebra whenever `p + q ≤ 1`. Under `p + q ≤ 1`, neither
the rescaling nor the tensor truncation at `1` is active. -/
theorem isInterpolativeBarycentric_boundedTensor_scaled {p q : ℝ≥0∞} (hpq : p + q ≤ 1)
    (X : Type u) (Y : Type v)
    [MetricSpace X] [Metric.IsOneBoundedMetric X]
    [BarycentricAlgebra X] [IsInterpolativeBarycentric X]
    [MetricSpace Y] [Metric.IsOneBoundedMetric Y]
    [BarycentricAlgebra Y] [IsInterpolativeBarycentric Y] :
    @IsInterpolativeBarycentric
      (Metric.BoundedTensor (Metric.BoundedScaled p X) (Metric.BoundedScaled q Y)) _ _
      (@instBarycentricAlgebraBoundedTensor _ _
        (barycentricAlgebraBoundedScaled p X) (barycentricAlgebraBoundedScaled q Y)) := by
  let _ := barycentricAlgebraBoundedScaled p X
  let _ := barycentricAlgebraBoundedScaled q Y
  have hp : p ≤ 1 := le_trans le_self_add hpq
  have hq : q ≤ 1 := le_trans le_add_self hpq
  have hptop : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp
  have hqtop : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hq
  have hpq_real : p.toReal + q.toReal ≤ 1 := by
    rw [← ENNReal.toReal_add hptop hqtop]
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hpq
  have hdist_mk : ∀ (x₁ x₂ : X) (y₁ y₂ : Y),
      dist (Metric.BoundedTensor.mk (Metric.BoundedScaled.mk p x₁) (Metric.BoundedScaled.mk q y₁))
           (Metric.BoundedTensor.mk (Metric.BoundedScaled.mk p x₂) (Metric.BoundedScaled.mk q y₂)) =
        p.toReal * dist x₁ x₂ + q.toReal * dist y₁ y₂ := fun x₁ x₂ y₁ y₂ ↦ by
    rw [Metric.BoundedTensor.dist_eq,
      dist_boundedScaled_mk_of_le_one hp x₁ x₂,
      dist_boundedScaled_mk_of_le_one hq y₁ y₂]
    have hsum : p.toReal * dist x₁ x₂ + q.toReal * dist y₁ y₂ ≤ 1 := by
      have hx := Metric.IsOneBoundedMetric.dist_le_one x₁ x₂
      have hy := Metric.IsOneBoundedMetric.dist_le_one y₁ y₂
      have hpnn : 0 ≤ p.toReal := ENNReal.toReal_nonneg
      have hqnn : 0 ≤ q.toReal := ENNReal.toReal_nonneg
      nlinarith
    exact min_eq_left hsum
  refine ⟨fun r a b a' b' ↦ ?_⟩
  rcases a with ⟨ax, ay⟩
  rcases b with ⟨bx, by'⟩
  rcases a' with ⟨ax', ay'⟩
  rcases b' with ⟨bx', by''⟩
  refine Metric.BoundedScaled.ind (fun x₁ ↦ Metric.BoundedScaled.ind (fun y₁ ↦
    Metric.BoundedScaled.ind (fun x₂ ↦ Metric.BoundedScaled.ind (fun y₂ ↦
    Metric.BoundedScaled.ind (fun x₁' ↦ Metric.BoundedScaled.ind (fun y₁' ↦
    Metric.BoundedScaled.ind (fun x₂' ↦ Metric.BoundedScaled.ind (fun y₂' ↦ ?_)
      by'') bx') ay') ax') by') bx) ay) ax
  have hop_eq : ∀ (u₁ u₂ : X) (v₁ v₂ : Y),
      op r (Metric.BoundedTensor.mk (Metric.BoundedScaled.mk p u₁) (Metric.BoundedScaled.mk q v₁))
           (Metric.BoundedTensor.mk (Metric.BoundedScaled.mk p u₂) (Metric.BoundedScaled.mk q v₂)) =
      Metric.BoundedTensor.mk (Metric.BoundedScaled.mk p (op r u₁ u₂))
        (Metric.BoundedScaled.mk q (op r v₁ v₂)) := fun u₁ u₂ v₁ v₂ ↦ by
    apply Metric.BoundedTensor.ext
    · rw [fst_op_boundedTensor]
      exact barycentricAlgebraBoundedScaled_op_mk p r u₁ u₂
    · rw [snd_op_boundedTensor]
      exact barycentricAlgebraBoundedScaled_op_mk q r v₁ v₂
  rw [hop_eq x₁ x₂ y₁ y₂, hop_eq x₁' x₂' y₁' y₂', hdist_mk, hdist_mk, hdist_mk]
  have hx := mul_le_mul_of_nonneg_left
    (IsInterpolativeBarycentric.dist_op_le r x₁ x₂ x₁' x₂') (ENNReal.toReal_nonneg (a := p))
  have hy := mul_le_mul_of_nonneg_left
    (IsInterpolativeBarycentric.dist_op_le r y₁ y₂ y₁' y₂') (ENNReal.toReal_nonneg (a := q))
  linarith

end Closures

/-! ### 5. Finite-Coupling Distance Bounds -/

section CouplingBounds

open _root_.Convexity

variable {X : Type u} [MetricSpace X] [Metric.IsOneBoundedMetric X]
  [BarycentricAlgebra X] [IsInterpolativeBarycentric X]

/-- Interpolative distance bound for the left-nested iterated operation `iterOp`. -/
theorem dist_iterOp_le (r : ℕ) (p : Fin r → Set.Ioo (0 : ℝ) 1) (v w : Fin (r + 1) → X) :
    dist (iterOp r p v) (iterOp r p w) ≤
      ∑ i : Fin (r + 1), iterWeightsLeft r p i * dist (v i) (w i) := by
  induction r with
  | zero =>
    rw [iterOp_zero, iterOp_zero, Fin.sum_univ_one, iterWeightsLeft_zero_length, one_mul]
  | succ r ih =>
    rw [iterOp_succ, iterOp_succ]
    have h1 := IsInterpolativeBarycentric.dist_op_le (p (Fin.last r))
      (iterOp r (p ∘ Fin.castSucc) (v ∘ Fin.castSucc)) (v (Fin.last (r + 1)))
      (iterOp r (p ∘ Fin.castSucc) (w ∘ Fin.castSucc)) (w (Fin.last (r + 1)))
    have h2 := ih (p ∘ Fin.castSucc) (v ∘ Fin.castSucc) (w ∘ Fin.castSucc)
    have hp1 : 0 ≤ 1 - (p (Fin.last r) : ℝ) := sub_nonneg.2 (p (Fin.last r)).2.2.le
    calc dist (op (p (Fin.last r))
              (iterOp r (p ∘ Fin.castSucc) (v ∘ Fin.castSucc)) (v (Fin.last (r + 1))))
            (op (p (Fin.last r))
              (iterOp r (p ∘ Fin.castSucc) (w ∘ Fin.castSucc)) (w (Fin.last (r + 1))))
        ≤ (1 - (p (Fin.last r) : ℝ)) *
            dist (iterOp r (p ∘ Fin.castSucc) (v ∘ Fin.castSucc))
              (iterOp r (p ∘ Fin.castSucc) (w ∘ Fin.castSucc)) +
          (p (Fin.last r) : ℝ) * dist (v (Fin.last (r + 1))) (w (Fin.last (r + 1))) := h1
      _ ≤ (1 - (p (Fin.last r) : ℝ)) *
            (∑ j : Fin (r + 1),
              iterWeightsLeft r (p ∘ Fin.castSucc) j * dist (v j.castSucc) (w j.castSucc)) +
          (p (Fin.last r) : ℝ) * dist (v (Fin.last (r + 1))) (w (Fin.last (r + 1))) :=
          add_le_add (mul_le_mul_of_nonneg_left h2 hp1) le_rfl
      _ = ∑ i : Fin (r + 2), iterWeightsLeft (r + 1) p i * dist (v i) (w i) := by
          conv_rhs => rw [Fin.sum_univ_castSucc, iterWeightsLeft_last]
          rw [Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [iterWeightsLeft_castSucc, mul_assoc]

private lemma filter_singleton_sum' {ι : Type*} (w : StdSimplex ℝ ι) (i : ι)
    [DecidablePred (· ∈ ({i} : Set ι))] :
    (w.weights.filter (· ∈ ({i} : Set ι))).sum (fun _ k ↦ k) = w.weights i := by
  classical
  have hfx : w.weights.filter (· ∈ ({i} : Set ι)) = Finsupp.single i (w.weights i) := by
    ext z
    by_cases hz : z = i <;> simp [hz]
  rw [hfx, Finsupp.sum_single_index rfl]

private lemma filter_compl_singleton_sum' {ι : Type*} (w : StdSimplex ℝ ι) (i : ι)
    [DecidablePred (· ∈ ({i} : Set ι))] :
    (w.weights.filter (· ∉ ({i} : Set ι))).sum (fun _ k ↦ k) = 1 - w.weights i := by
  classical
  have hsum : (w.weights.filter (· ∈ ({i} : Set ι))).sum (fun _ k ↦ k) +
      (w.weights.filter (· ∉ ({i} : Set ι))).sum (fun _ k ↦ k) =
      (w.weights.filter (· ∈ ({i} : Set ι)) +
        w.weights.filter (· ∉ ({i} : Set ι))).sum (fun _ k ↦ k) :=
    (Finsupp.sum_add_index (by simp) (by simp)).symm
  rw [Finsupp.filter_add_filter_not, w.total] at hsum
  linarith [filter_singleton_sum' w i]

private lemma stdSimplex_induction_pair {ι : Type*} {P : StdSimplex ℝ ι → Prop}
    (hsingle : ∀ i : ι, P (StdSimplex.single i))
    (hcomb : ∀ (p : Set.Ioo (0 : ℝ) 1) (i : ι) (w' : StdSimplex ℝ ι),
      P w' → P (convexCombPair (1 - (p : ℝ)) (p : ℝ) (sub_nonneg.2 p.2.2.le) p.2.1.le
        (sub_add_cancel 1 (p : ℝ)) (StdSimplex.single i) w'))
    (w : StdSimplex ℝ ι) : P w := by
  classical
  set t := w.weights.support with hsw
  have ht : t.Nonempty := w.support_weights_nonempty
  clear_value t
  induction ht using Finset.Nonempty.cons_induction generalizing w with
  | singleton i => exact (StdSimplex.support_weights_eq_singleton.1 hsw.symm) ▸ hsingle i
  | cons i t hi ht ih =>
    have hwi : w.weights i ≠ 0 := by
      have : i ∈ w.weights.support := hsw ▸ Finset.mem_cons_self i t
      simpa using this
    obtain ⟨j, hj⟩ := ht
    have hji : j ≠ i := ne_of_mem_of_not_mem hj hi
    have hwj : w.weights j ≠ 0 := by
      have : j ∈ w.weights.support := hsw ▸ Finset.mem_cons_of_mem hj
      simpa using this
    have hs' : ∃ z ∉ ({i} : Set ι), w.weights z ≠ 0 := ⟨j, hji, hwj⟩
    have hsum_ij : w.weights i + w.weights j ≤ 1 := by
      rw [← Finset.sum_pair hji.symm, ← w.total, Finsupp.sum]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ w.weights_nonneg _
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz'
      · exact Finsupp.mem_support_iff.2 hwi
      · exact Finset.mem_singleton.1 hz' ▸ Finsupp.mem_support_iff.2 hwj
    have hp_mem : 1 - w.weights i ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by linarith [(w.weights_nonneg j).lt_of_ne' hwj, hsum_ij],
        sub_lt_self 1 ((w.weights_nonneg i).lt_of_ne' hwi)⟩
    let p : Set.Ioo (0 : ℝ) 1 := ⟨1 - w.weights i, hp_mem⟩
    let w' : StdSimplex ℝ ι := w.restrict ({i} : Set ι)ᶜ hs'
    have hw'_supp : w'.weights.support = t := by
      change (w.restrict ({i} : Set ι)ᶜ hs').weights.support = t
      rw [StdSimplex.support_weights_restrict, ← hsw]
      ext z
      simp only [Finset.mem_filter, Set.mem_compl_iff, Set.mem_singleton_iff, Finset.mem_cons]
      exact ⟨fun ⟨hz, hne⟩ ↦ hz.resolve_left hne, fun hz ↦ ⟨Or.inr hz, ne_of_mem_of_not_mem hz hi⟩⟩
    have hdecomp := StdSimplex.convexCombPair_restrict_restrict_compl w {i} ⟨i, rfl, hwi⟩ hs'
    rw [StdSimplex.restrict_singleton] at hdecomp
    have hpair_eq :
        convexCombPair (1 - (p : ℝ)) (p : ℝ) (sub_nonneg.2 p.2.2.le) p.2.1.le
          (sub_add_cancel 1 (p : ℝ)) (StdSimplex.single i) w' = w := by
      ext z
      simp only [StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hdecomp_z := congrArg (fun μ : StdSimplex ℝ ι ↦ μ.weights z) hdecomp
      simp only [StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hdecomp_z
      rw [← hdecomp_z]
      have h1 : 1 - (p : ℝ) = (w.weights.filter (· ∈ ({i} : Set ι))).sum (fun _ k ↦ k) := by
        dsimp [p]; rw [filter_singleton_sum']; ring
      have h2 : (p : ℝ) = (w.weights.filter (· ∉ ({i} : Set ι))).sum (fun _ k ↦ k) := by
        dsimp [p]; exact (filter_compl_singleton_sum' w i).symm
      rw [h1, h2]
    exact hpair_eq ▸ hcomb p i w' (ih w' hw'_supp.symm)

/-- Interpolative distance bound for `simplexComb` applied to pushforwards of a finite
distribution `w : StdSimplex ℝ ι` along two maps `f, g : ι → X`. -/
theorem dist_simplexComb_le_sum {ι : Type*} (w : StdSimplex ℝ ι) (f g : ι → X) :
    dist (simplexComb (w.map f)) (simplexComb (w.map g)) ≤
      w.weights.sum fun i r ↦ r * dist (f i) (g i) := by
  refine stdSimplex_induction_pair
    (P := fun v ↦ dist (simplexComb (v.map f)) (simplexComb (v.map g)) ≤
      v.weights.sum fun i r ↦ r * dist (f i) (g i))
    (fun i ↦ ?_) (fun p i w' ih ↦ ?_) w
  · rw [StdSimplex.map_single, StdSimplex.map_single]
    have hsf : simplexComb (StdSimplex.single (f i)) = f i := by
      have h := sConvexCombHom_single (f i); rw [sConvexCombHom_apply] at h; exact h
    have hsg : simplexComb (StdSimplex.single (g i)) = g i := by
      have h := sConvexCombHom_single (g i); rw [sConvexCombHom_apply] at h; exact h
    rw [hsf, hsg, StdSimplex.weights_single, Finsupp.sum_single_index (zero_mul _), one_mul]
  · have hmapf :
        (convexCombPair (1 - (p : ℝ)) (p : ℝ) (sub_nonneg.2 p.2.2.le) p.2.1.le
          (sub_add_cancel 1 (p : ℝ)) (StdSimplex.single i) w').map f =
        convexCombPair (1 - (p : ℝ)) (p : ℝ) (sub_nonneg.2 p.2.2.le) p.2.1.le
          (sub_add_cancel 1 (p : ℝ)) (StdSimplex.single (f i)) (w'.map f) := by
      rw [(StdSimplex.isAffineMap_map ℝ f).map_convexCombPair, StdSimplex.map_single]
    have hmapg :
        (convexCombPair (1 - (p : ℝ)) (p : ℝ) (sub_nonneg.2 p.2.2.le) p.2.1.le
          (sub_add_cancel 1 (p : ℝ)) (StdSimplex.single i) w').map g =
        convexCombPair (1 - (p : ℝ)) (p : ℝ) (sub_nonneg.2 p.2.2.le) p.2.1.le
          (sub_add_cancel 1 (p : ℝ)) (StdSimplex.single (g i)) (w'.map g) := by
      rw [(StdSimplex.isAffineMap_map ℝ g).map_convexCombPair, StdSimplex.map_single]
    have hsf : simplexComb (StdSimplex.single (f i)) = f i := by
      have h := sConvexCombHom_single (f i); rw [sConvexCombHom_apply] at h; exact h
    have hsg : simplexComb (StdSimplex.single (g i)) = g i := by
      have h := sConvexCombHom_single (g i); rw [sConvexCombHom_apply] at h; exact h
    rw [hmapf, hmapg]
    have hcf :
        simplexComb (convexCombPair (1 - (p : ℝ)) (p : ℝ) (sub_nonneg.2 p.2.2.le) p.2.1.le
          (sub_add_cancel 1 (p : ℝ)) (StdSimplex.single (f i)) (w'.map f)) =
        op p (f i) (simplexComb (w'.map f)) := by
      have h := toConvexSpace_sConvexComb_convexCombPair p (StdSimplex.single (f i)) (w'.map f)
      change simplexComb _ = op p (simplexComb _) (simplexComb _) at h
      rwa [hsf] at h
    have hcg :
        simplexComb (convexCombPair (1 - (p : ℝ)) (p : ℝ) (sub_nonneg.2 p.2.2.le) p.2.1.le
          (sub_add_cancel 1 (p : ℝ)) (StdSimplex.single (g i)) (w'.map g)) =
        op p (g i) (simplexComb (w'.map g)) := by
      have h := toConvexSpace_sConvexComb_convexCombPair p (StdSimplex.single (g i)) (w'.map g)
      change simplexComb _ = op p (simplexComb _) (simplexComb _) at h
      rwa [hsg] at h
    rw [hcf, hcg]
    have hrhs :
        (convexCombPair (1 - (p : ℝ)) (p : ℝ) (sub_nonneg.2 p.2.2.le) p.2.1.le
          (sub_add_cancel 1 (p : ℝ)) (StdSimplex.single i) w').weights.sum
            (fun j r ↦ r * dist (f j) (g j)) =
        (1 - (p : ℝ)) * dist (f i) (g i) +
          (p : ℝ) * (w'.weights.sum fun j r ↦ r * dist (f j) (g j)) := by
      classical
      rw [StdSimplex.weights_convexCombPair,
        Finsupp.sum_add_index (fun _ _ ↦ zero_mul _) (fun _ _ _ _ ↦ add_mul _ _ _),
        StdSimplex.weights_single, Finsupp.smul_single, smul_eq_mul, mul_one,
        Finsupp.sum_single_index (zero_mul _), Finsupp.sum_smul_index (fun _ ↦ zero_mul _)]
      congr 1
      rw [Finsupp.mul_sum]
      refine Finsupp.sum_congr fun j _ ↦ ?_
      rw [mul_assoc]
    rw [hrhs]
    calc dist (op p (f i) (simplexComb (w'.map f))) (op p (g i) (simplexComb (w'.map g)))
        ≤ (1 - (p : ℝ)) * dist (f i) (g i) +
            (p : ℝ) * dist (simplexComb (w'.map f)) (simplexComb (w'.map g)) :=
          IsInterpolativeBarycentric.dist_op_le p _ _ _ _
      _ ≤ (1 - (p : ℝ)) * dist (f i) (g i) +
            (p : ℝ) * (w'.weights.sum fun j r ↦ r * dist (f j) (g j)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left ih p.2.1.le)

/-- Finite-coupling distance bound for `simplexComb`: if `c : StdSimplex ℝ (X × X)` is a coupling
of `μ` and `ν`, then `dist (simplexComb μ) (simplexComb ν) ≤ ∑_{(x, y)} c(x, y) * dist x y`. -/
theorem dist_simplexComb_le_of_coupling {μ ν : StdSimplex ℝ X} (c : StdSimplex ℝ (X × X))
    (hμ : c.map Prod.fst = μ) (hν : c.map Prod.snd = ν) :
    dist (simplexComb μ) (simplexComb ν) ≤ c.weights.sum fun p r ↦ r * dist p.1 p.2 := by
  rw [← hμ, ← hν]
  exact dist_simplexComb_le_sum c Prod.fst Prod.snd

/-- Mapped finite-coupling distance bound for `simplexComb`: for any coupling `c` of `μ, ν` on
`A` and any map `f : A → X`,
`dist (simplexComb (μ.map f)) (simplexComb (ν.map f)) ≤ ∑_{(a, b)} c(a, b) * dist (f a) (f b)`. -/
theorem dist_simplexComb_map_le_of_coupling {A : Type*} {μ ν : StdSimplex ℝ A}
    (c : StdSimplex ℝ (A × A)) (hμ : c.map Prod.fst = μ) (hν : c.map Prod.snd = ν) (f : A → X) :
    dist (simplexComb (μ.map f)) (simplexComb (ν.map f)) ≤
      c.weights.sum fun p r ↦ r * dist (f p.1) (f p.2) := by
  rw [← hμ, ← hν, StdSimplex.map_map, StdSimplex.map_map]
  exact dist_simplexComb_le_sum c (f ∘ Prod.fst) (f ∘ Prod.snd)

end CouplingBounds

/-! ### 6. Negative Separation Witnesses -/

section Counterexamples

/-- No barycentric algebra structure on the 1-bounded discrete metric space `BoundedDiscrete Bool`
can be interpolative. -/
theorem not_isInterpolativeBarycentric_boundedDiscrete_bool
    (inst : BarycentricAlgebra (Metric.BoundedDiscrete Bool)) :
    ¬ @IsInterpolativeBarycentric (Metric.BoundedDiscrete Bool) _ _ inst := by
  intro h
  let _ := inst
  let _ := h
  let half : Set.Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  let t : Metric.BoundedDiscrete Bool := ⟨true⟩
  let f : Metric.BoundedDiscrete Bool := ⟨false⟩
  let b : Metric.BoundedDiscrete Bool := oplus half t f
  have hbt_le : dist b t ≤ 1 / 2 := by
    have h1 := dist_oplus_le half t f t t
    rw [oplus_idem, dist_self] at h1
    have hft : dist f t ≤ 1 := Metric.IsOneBoundedMetric.dist_le_one f t
    have hhalf : (half : ℝ) = 1 / 2 := rfl
    rw [hhalf] at h1
    linarith
  have hbf_le : dist b f ≤ 1 / 2 := by
    have h1 := dist_oplus_le half t f f f
    rw [oplus_idem, dist_self] at h1
    have htf : dist t f ≤ 1 := Metric.IsOneBoundedMetric.dist_le_one t f
    have hhalf : (half : ℝ) = 1 / 2 := rfl
    rw [hhalf] at h1
    linarith
  have hbt : b = t := by
    by_contra hne
    rw [Metric.BoundedDiscrete.dist_of_ne hne] at hbt_le
    norm_num at hbt_le
  have hbf : b = f := by
    by_contra hne
    rw [Metric.BoundedDiscrete.dist_of_ne hne] at hbf_le
    norm_num at hbf_le
  have htf_eq : t = f := hbt.symm.trans hbf
  have hbool : true = false := congrArg Metric.BoundedDiscrete.val htf_eq
  cases hbool

/-- The coordinatewise barycentric algebra structure on `Metric.BoundedTensor unitInterval
unitInterval` is not interpolative, separating the truncated `ℓ₁` tensor product from the
supremum product `unitInterval × unitInterval`. -/
theorem not_isInterpolativeBarycentric_boundedTensor_unitInterval :
    ¬ IsInterpolativeBarycentric (Metric.BoundedTensor unitInterval unitInterval) := by
  intro h
  let half : Set.Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  let a : Metric.BoundedTensor unitInterval unitInterval := ⟨1, 1⟩
  let z : Metric.BoundedTensor unitInterval unitInterval := ⟨0, 0⟩
  have hle := h.dist_op_le half a z z z
  have hda : dist a z = 1 := by
    rw [Metric.BoundedTensor.dist_eq]
    have h10 : dist (1 : unitInterval) (0 : unitInterval) = 1 := by
      rw [Subtype.dist_eq, Real.dist_eq]
      norm_num
    change min (dist (1 : unitInterval) 0 + dist (1 : unitInterval) 0) 1 = 1
    rw [h10]
    norm_num
  have hop : dist (op half a z) (op half z z) = 1 := by
    rw [Metric.BoundedTensor.dist_eq, fst_op_boundedTensor, snd_op_boundedTensor,
      fst_op_boundedTensor, snd_op_boundedTensor, op_self]
    have hmid :
        dist (op half (1 : unitInterval) (0 : unitInterval)) (0 : unitInterval) = 1 / 2 := by
      rw [Subtype.dist_eq, Real.dist_eq, coe_op_unitInterval]
      change |(1 - (1 / 2 : ℝ)) * 1 + (1 / 2 : ℝ) * 0 - 0| = 1 / 2
      norm_num
    change min (dist (op half (1 : unitInterval) 0) 0 +
      dist (op half (1 : unitInterval) 0) 0) 1 = 1
    rw [hmid]
    norm_num
  rw [hop, hda, dist_self] at hle
  have hhalf : (half : ℝ) = 1 / 2 := rfl
  rw [hhalf] at hle
  norm_num at hle

end Counterexamples

end BarycentricAlgebra

end PaperLib
