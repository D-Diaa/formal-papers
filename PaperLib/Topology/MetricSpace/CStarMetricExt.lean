/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.MetricSpace.Defs

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# $C^*$-Algebra Valued Metric Spaces and Operator-Valued Circles

This module develops $C^*$-algebra valued metric spaces $(X, \mathcal{A}, d)$ in the sense of Ma,
Jiang, and Sun (2014), the induced real-valued metric $D(x, y) = \|d(x, y)\|$ of Kadelburg and
Radenović (2016), operator-valued circles $C_{x_0, r}^{C^*} = \{x \in X \mid d(x, x_0) = r\}$ and
fixed circles $C_{x_0, r}^{C^*} \subseteq \mathrm{Fix}(T)$, and the discrete positive-element
$C^*$-algebra valued metric construction of Banerjee and Paul (2018). All results are proved
under standard Lean axioms.

## Main definitions

- `CStarMetric.CStarValuedMetricSpace`: structure encoding a $C^*$-algebra valued metric
  $d : X \times X \to \mathcal{A}$ over a unital $C^*$-algebra $\mathcal{A}$ equipped with its
  canonical spectral partial order (`CStarAlgebra`, `PartialOrder`, `StarOrderedRing`).
- `CStarMetric.CStarValuedMetricSpace.inducedMetricSpace`: the Kadelburg–Radenović real-valued
  metric $D(x, y) = \|d(x, y)\|$ on $X$.
- `CStarMetric.CStarValuedMetricSpace.circle`: operator-valued circles $C_{x_0, r}^{C^*}$ in
  $(X, \mathcal{A}, d)$.
- `CStarMetric.IsFixedCircle`: fixed-circle predicate $C_{x_0, r}^{C^*} \subseteq \mathrm{Fix}(T)$
  for self-mappings $T : X \to X$.
- `CStarMetric.discreteMetric`: discrete $C^*$-algebra valued metric taking the value
  $c \in \mathcal{A}_+ \setminus \{0\}$ on distinct points.

## Main results

- `CStarMetric.CStarValuedMetricSpace.dist_self`,
  `CStarMetric.CStarValuedMetricSpace.dist_eq_zero`,
  `CStarMetric.CStarValuedMetricSpace.isSelfAdjoint_dist`,
  `CStarMetric.CStarValuedMetricSpace.norm_dist_sub_dist_le`: elementary order, self-adjointness,
  and reverse-triangle operator-norm identities.
- `CStarMetric.CStarValuedMetricSpace.induced_dist_eq`,
  `CStarMetric.CStarValuedMetricSpace.mem_circle_iff`,
  `CStarMetric.CStarValuedMetricSpace.circle_zero`,
  `CStarMetric.CStarValuedMetricSpace.isClosed_circle`: induced distance formula and closedness
  of operator-valued circles in the induced metric topology.
- `CStarMetric.isFixedCircle_iff`, `CStarMetric.isFixedCircle_id`,
  `CStarMetric.isFixedCircle_zero`: fixed-circle characterizations and zero-radius reduction.
- `CStarMetric.discreteMetric_dist`: distance formula for the discrete $C^*$-metric.

## References

- Z. Ma, L. Jiang, and H. Sun, *$C^*$-algebra-valued metric spaces and related fixed point
  theorems*, Fixed Point Theory Appl. **2014**, 206, `doi:10.1186/1687-1812-2014-206`.
- Z. Kadelburg and S. Radenović, *Fixed point results in $C^*$-algebra-valued metric spaces are
  direct consequences of their standard metric counterparts*, Fixed Point Theory Appl. **2016**,
  53, `doi:10.1186/s13663-016-0544-1`.
- P. Banerjee and P. Paul (2018), discrete $C^*$-algebra valued metric spaces and fixed circles.
-/

public section

universe u v

namespace CStarMetric

/-- A $C^*$-algebra valued metric space $(X, \mathcal{A}, d)$ over a unital $C^*$-algebra
$\mathcal{A}$ equipped with its canonical positive-cone partial order. -/
@[ext]
structure CStarValuedMetricSpace (X : Type u) (A : Type v)
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] where
  /-- The $C^*$-algebra valued distance function $d : X \times X \to \mathcal{A}$. -/
  dist : X → X → A
  /-- Nonnegativity: $0 \preceq d(x, y)$ in $\mathcal{A}_+$ for all $x, y \in X$. -/
  dist_nonneg : ∀ x y : X, 0 ≤ dist x y
  /-- Self-distance vanishes: $d(x, x) = 0$ for all $x \in X$. -/
  dist_self : ∀ x : X, dist x x = 0
  /-- Definiteness: $d(x, y) = 0$ implies $x = y$. -/
  eq_of_dist_eq_zero : ∀ {x y : X}, dist x y = 0 → x = y
  /-- Symmetry: $d(x, y) = d(y, x)$ for all $x, y \in X$. -/
  dist_symm : ∀ x y : X, dist x y = dist y x
  /-- Triangle inequality in the positive cone order: $d(x, y) \preceq d(x, z) + d(z, y)$. -/
  dist_triangle : ∀ x y z : X, dist x y ≤ dist x z + dist z y

attribute [simp] CStarValuedMetricSpace.dist_self

namespace CStarValuedMetricSpace

section Basic

variable {X : Type u} {A : Type v} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (d : CStarValuedMetricSpace X A)

/-- Distance vanishes if and only if the two points coincide: $d(x, y) = 0 \iff x = y$. -/
@[simp, grind =]
theorem dist_eq_zero {x y : X} : d.dist x y = 0 ↔ x = y :=
  ⟨d.eq_of_dist_eq_zero, fun h ↦ h ▸ d.dist_self x⟩

/-- Every $C^*$-algebra valued distance $d(x, y)$ is self-adjoint in $\mathcal{A}$. -/
theorem isSelfAdjoint_dist (x y : X) : IsSelfAdjoint (d.dist x y) :=
  (d.dist_nonneg x y).isSelfAdjoint

/-- Reverse-triangle operator-norm bound: $\|d(x, y_1) - d(x, y_2)\| \le \|d(y_1, y_2)\|$. -/
theorem norm_dist_sub_dist_le (x y₁ y₂ : X) :
    ‖d.dist x y₁ - d.dist x y₂‖ ≤ ‖d.dist y₁ y₂‖ := by
  have h₁ : d.dist x y₁ - d.dist x y₂ ≤ d.dist y₁ y₂ := by
    have htri := d.dist_triangle x y₁ y₂
    rw [d.dist_symm y₂ y₁] at htri
    exact sub_le_iff_le_add'.mpr htri
  have h₂ : -(d.dist y₁ y₂) ≤ d.dist x y₁ - d.dist x y₂ := by
    have htri := d.dist_triangle x y₂ y₁
    have hsub : d.dist x y₂ - d.dist x y₁ ≤ d.dist y₁ y₂ := sub_le_iff_le_add'.mpr htri
    simpa [neg_sub] using neg_le_neg hsub
  have hsa : IsSelfAdjoint (d.dist x y₁ - d.dist x y₂) :=
    (d.isSelfAdjoint_dist x y₁).sub (d.isSelfAdjoint_dist x y₂)
  exact hsa.norm_le_max_of_le_of_le h₂ h₁ |>.trans (by simp)

/-- The Kadelburg–Radenović induced real-valued metric $D(x, y) = \|d(x, y)\|$ on $X$. -/
@[expose, instance_reducible]
def inducedMetricSpace : MetricSpace X where
  dist x y := ‖d.dist x y‖
  dist_self x := by simp
  dist_comm x y := by rw [d.dist_symm]
  dist_triangle x y z := by
    have hle : ‖d.dist x z‖ ≤ ‖d.dist x y + d.dist y z‖ :=
      CStarAlgebra.norm_le_norm_of_le_of_nonneg (d.dist_triangle x z y) (d.dist_nonneg x z)
    exact hle.trans (norm_add_le _ _)
  edist_dist x y := by
    exact_mod_cast (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg (d.dist x y))).symm
  eq_of_dist_eq_zero {x y} h := d.eq_of_dist_eq_zero (norm_eq_zero.mp h)

/-- Formula for the induced real distance: $D(x, y) = \|d(x, y)\|$. -/
theorem induced_dist_eq (x y : X) :
    @Dist.dist X d.inducedMetricSpace.toDist x y = ‖d.dist x y‖ := rfl

/-- The $C^*$-algebra valued circle $C_{x_0, r}^{C^*} = \{x \in X \mid d(x, x_0) = r\}$ centered
at $x_0 \in X$ of radius $r \in \mathcal{A}$. -/
@[expose]
def circle (x₀ : X) (r : A) : Set X :=
  {x : X | d.dist x x₀ = r}

/-- Definition unfolding of `CStarValuedMetricSpace.circle`. -/
theorem circle_def (x₀ : X) (r : A) :
    d.circle x₀ r = {x : X | d.dist x x₀ = r} := rfl

/-- Membership characterization for an operator-valued circle. -/
@[simp, grind =]
theorem mem_circle_iff {x₀ x : X} {r : A} :
    x ∈ d.circle x₀ r ↔ d.dist x x₀ = r := Iff.rfl

/-- The circle of zero radius around $x_0$ reduces to the singleton $\{x_0\}$. -/
@[simp]
theorem circle_zero (x₀ : X) : d.circle x₀ 0 = {x₀} := by
  ext x
  simp

/-- Every operator-valued circle $C_{x_0, r}^{C^*}$ is closed in the topology induced by
$D(x, y) = \|d(x, y)\|$. -/
theorem isClosed_circle (x₀ : X) (r : A) :
    @IsClosed X d.inducedMetricSpace.toUniformSpace.toTopologicalSpace (d.circle x₀ r) := by
  let _ : MetricSpace X := d.inducedMetricSpace
  have hcont : Continuous fun x : X ↦ d.dist x x₀ := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε, hε, fun y hy ↦ ?_⟩
    rw [dist_eq_norm]
    calc
      ‖d.dist y x₀ - d.dist x x₀‖ = ‖d.dist x₀ y - d.dist x₀ x‖ := by
        rw [d.dist_symm y x₀, d.dist_symm x x₀]
      _ ≤ ‖d.dist y x‖ := d.norm_dist_sub_dist_le x₀ y x
      _ = @Dist.dist X d.inducedMetricSpace.toDist y x := rfl
      _ < ε := hy
  exact isClosed_singleton.preimage hcont

end Basic

end CStarValuedMetricSpace

section FixedCircle

variable {X : Type u} {A : Type v} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- A circle $C_{x_0, r}^{C^*}$ is a *fixed circle* of a self-mapping $T : X \to X$ if
$Tx = x$ for every $x \in C_{x_0, r}^{C^*}$. -/
@[expose]
def IsFixedCircle (d : CStarValuedMetricSpace X A) (T : X → X) (x₀ : X) (r : A) : Prop :=
  ∀ x ∈ d.circle x₀ r, T x = x

/-- Definition unfolding of `IsFixedCircle`. -/
theorem isFixedCircle_def (d : CStarValuedMetricSpace X A) (T : X → X) (x₀ : X) (r : A) :
    IsFixedCircle d T x₀ r = (∀ x ∈ d.circle x₀ r, T x = x) := rfl

/-- Characterization of `IsFixedCircle` in terms of pointwise equality on the circle. -/
@[simp, grind =]
theorem isFixedCircle_iff {d : CStarValuedMetricSpace X A} {T : X → X} {x₀ : X} {r : A} :
    IsFixedCircle d T x₀ r ↔ ∀ x ∈ d.circle x₀ r, T x = x := Iff.rfl

/-- The identity mapping fixes every circle in $(X, \mathcal{A}, d)$. -/
theorem isFixedCircle_id (d : CStarValuedMetricSpace X A) (x₀ : X) (r : A) :
    IsFixedCircle d id x₀ r := fun _ _ ↦ rfl

/-- Fixing the zero-radius circle $C_{x_0, 0}^{C^*}$ is equivalent to $Tx_0 = x_0$. -/
theorem isFixedCircle_zero (d : CStarValuedMetricSpace X A) (T : X → X) (x₀ : X) :
    IsFixedCircle d T x₀ 0 ↔ T x₀ = x₀ := by
  simp [IsFixedCircle]

end FixedCircle

section Discrete

variable (X : Type u) {A : Type v} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The discrete $C^*$-algebra valued metric on a type $X$ associated to any nonzero positive
element $c \in \mathcal{A}_+ \setminus \{0\}$, given by $d_c(x, y) = 0$ if $x = y$ and
$d_c(x, y) = c$ if $x \neq y$. -/
@[expose]
def discreteMetric [DecidableEq X] (c : A) (hc₀ : 0 ≤ c) (hc : c ≠ 0) :
    CStarValuedMetricSpace X A where
  dist x y := if x = y then 0 else c
  dist_nonneg x y := by
    split_ifs
    · exact le_rfl
    · exact hc₀
  dist_self x := by simp
  eq_of_dist_eq_zero {x y} h := by
    by_contra hne
    simp [hne, hc] at h
  dist_symm x y := by
    by_cases h : x = y
    · subst h; simp
    · simp [h, Ne.symm h]
  dist_triangle x y z := by
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte]
      split_ifs <;> simp [hc₀, add_nonneg]
    · simp only [hxy, ↓reduceIte]
      by_cases hxz : x = z
      · subst hxz
        simp [hxy]
      · simp only [hxz, ↓reduceIte]
        split_ifs
        · simp
        · exact le_add_of_nonneg_right hc₀

/-- Evaluation formula for `discreteMetric`. -/
@[simp]
theorem discreteMetric_dist [DecidableEq X] (c : A) (hc₀ : 0 ≤ c) (hc : c ≠ 0) (x y : X) :
    (discreteMetric X c hc₀ hc).dist x y = if x = y then 0 else c := rfl

end Discrete

end CStarMetric
