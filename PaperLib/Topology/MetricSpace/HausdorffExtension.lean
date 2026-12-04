module

public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.Metrizable.Basic

import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Metrizable.Uniformity
import TauCeti.Topology.MetricSpace.Kuratowski

/-!
# Hausdorff's Metric Extension Theorem

This module proves Hausdorff's metric extension theorem (Hausdorff 1930) following Toruńczyk's
short proof (1972) via the Fréchet–Kuratowski isometric embedding and Dugundji's extension
theorem: every compatible metric on a closed subset $A$ of a metrizable topological space $X$
extends to a compatible metric on $X$.

The argument splits into two reusable steps:

1. **Dominating metric extension (`Metric.metricExtensionDist`,
   `Metric.metricSpaceExtendOfLe`)**: given a metric space $(X, d)$, a nonempty closed subset
   $A \subseteq X$, and a compatible metric $d_A$ on $A$ dominated by $d|_A$, the formula
   $$\overline{d}(x, y) = \min\Bigl(d(x, y),\;
     \inf_{a, b \in A} \bigl(d(x, a) + d_A(a, b) + d(b, y)\bigr)\Bigr)$$
   defines a compatible metric on $X$ that restricts to $d_A$ on $A$ and satisfies
   $\overline{d} \le d$.
2. **Full extension via Kuratowski and Dugundji
   (`Metric.exists_compatible_metricSpace_extend_of_isClosed`)**: for any closed subset $A$ of a
   metrizable space $X$ and any compatible metric $d_A$ on $A$, when $A$ is nonempty we embed
   $(A, d_A)$ isometrically into the Banach space $A \to_b \mathbb{R}$ via
   `TauCeti.kuratowskiEmbedding`, extend this map continuously to $\Phi : C(X, A \to_b \mathbb{R})$
   by `TopologicalSpace.dugundji_extension_space`, form the dominating compatible metric
   $D(x, y) = d_0(x, y) + \mathrm{dist}(\Phi(x), \Phi(y))$, and apply Step 1.

All results are proved under standard Lean axioms and accompanied by a positive extension witness
on $[0, 1] \subseteq \mathbb{R}$ and a sharpness counterexample on $(0, 1) \subseteq \mathbb{R}$
showing that closedness of $A$ cannot be dropped.

## Main declarations

- `Metric.metricExtensionDist`: the Hausdorff–Toruńczyk infimal extension distance
  $\overline{d}$ associated with a dominated metric on a subset.
- `Metric.metricSpaceExtendOfLe`: the compatible `MetricSpace X` induced by
  `Metric.metricExtensionDist` on a nonempty closed subset.
- `Metric.exists_compatible_metricSpace_extend_of_isClosed`: Hausdorff's metric extension theorem
  for closed subsets of metrizable spaces.
- `Metric.exists_compatible_metricSpace_extend_Icc_real`: positive witness extending the scaled
  metric $2\,\mathrm{dist}$ from $[0, 1]$ to $\mathbb{R}$.
- `Metric.not_exists_compatible_metricSpace_extend_Ioo_real`: sharpness counterexample showing that
  the compatible metric $|1/a - 1/b|$ on $(0, 1)$ admits no compatible extension to $\mathbb{R}$.
-/

public section

open Filter Set Topology
open scoped BoundedContinuousFunction

namespace Metric

universe u

section DominatedExtension

variable {X : Type u} [mX : MetricSpace X] {A : Set X}

/-- The Hausdorff–Toruńczyk extension distance $\overline{d}(x, y)$ associated with a metric `mA`
on a subset `A ⊆ X`, defined as the minimum of `dist x y` and the infimum over `a, b ∈ A` of
`dist x a + d_A(a, b) + dist b y`. -/
noncomputable def metricExtensionDist (mA : MetricSpace A) (x y : X) : ℝ :=
  min (dist x y)
    (⨅ p : A × A, dist x (p.1 : X) + @dist A mA.toDist p.1 p.2 + dist (p.2 : X) y)

/-- Definitional unfolding of `Metric.metricExtensionDist`. -/
theorem metricExtensionDist_def (mA : MetricSpace A) (x y : X) :
    metricExtensionDist mA x y =
      min (dist x y)
        (⨅ p : A × A, dist x (p.1 : X) + @dist A mA.toDist p.1 p.2 + dist (p.2 : X) y) := by
  rfl

private theorem metricExtensionTerm_nonneg (mA : MetricSpace A) (x y : X) (p : A × A) :
    0 ≤ dist x (p.1 : X) + @dist A mA.toDist p.1 p.2 + dist (p.2 : X) y :=
  add_nonneg (add_nonneg dist_nonneg (@dist_nonneg A mA.toPseudoMetricSpace p.1 p.2)) dist_nonneg

private theorem bddBelow_metricExtensionTerm (mA : MetricSpace A) (x y : X) :
    BddBelow (range fun p : A × A ↦
      dist x (p.1 : X) + @dist A mA.toDist p.1 p.2 + dist (p.2 : X) y) :=
  ⟨0, by rintro _ ⟨p, rfl⟩; exact metricExtensionTerm_nonneg mA x y p⟩

private theorem iInf_metricExtensionTerm_nonneg (mA : MetricSpace A) (x y : X) :
    0 ≤ ⨅ p : A × A, dist x (p.1 : X) + @dist A mA.toDist p.1 p.2 + dist (p.2 : X) y :=
  Real.sInf_nonneg <| by rintro _ ⟨p, rfl⟩; exact metricExtensionTerm_nonneg mA x y p

/-- The extension distance `metricExtensionDist` is always nonnegative. -/
theorem metricExtensionDist_nonneg (mA : MetricSpace A) (x y : X) :
    0 ≤ metricExtensionDist mA x y :=
  le_min dist_nonneg (iInf_metricExtensionTerm_nonneg mA x y)

/-- The extension distance from any point to itself is zero. -/
@[simp]
theorem metricExtensionDist_self (mA : MetricSpace A) (x : X) :
    metricExtensionDist mA x x = 0 := by
  rw [metricExtensionDist_def, dist_self]
  exact min_eq_left (iInf_metricExtensionTerm_nonneg mA x x)

/-- The extension distance is symmetric. -/
theorem metricExtensionDist_comm (mA : MetricSpace A) (x y : X) :
    metricExtensionDist mA x y = metricExtensionDist mA y x := by
  rw [metricExtensionDist_def, metricExtensionDist_def, dist_comm x y]
  congr 1
  refine Equiv.iInf_congr (Equiv.prodComm A A) fun p ↦ ?_
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  rw [dist_comm x (p.1 : X), @dist_comm A mA.toPseudoMetricSpace p.1 p.2, dist_comm (p.2 : X) y]
  ring

/-- The extension distance is bounded above by the ambient metric `dist`. -/
theorem metricExtensionDist_le_dist (mA : MetricSpace A) (x y : X) :
    metricExtensionDist mA x y ≤ dist x y :=
  min_le_left _ _

/-- The extension distance is bounded above by every path sum `dist x a + d_A(a, b) + dist b y`
passing through two points `a, b ∈ A`. -/
theorem metricExtensionDist_le_add (mA : MetricSpace A) (x y : X) (a b : A) :
    metricExtensionDist mA x y ≤
      dist x (a : X) + @dist A mA.toDist a b + dist (b : X) y :=
  min_le_of_right_le (ciInf_le (bddBelow_metricExtensionTerm mA x y) (a, b))

/-- When `mA` is dominated by the ambient metric on `A`, `metricExtensionDist` satisfies the
triangle inequality. -/
theorem metricExtensionDist_triangle (mA : MetricSpace A)
    (hle : ∀ a b : A, @dist A mA.toDist a b ≤ dist (a : X) (b : X)) (x y z : X) :
    metricExtensionDist mA x z ≤
      metricExtensionDist mA x y + metricExtensionDist mA y z := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · have hzero : ∀ u v : X, metricExtensionDist mA u v = 0 := fun u v ↦ by
      rw [metricExtensionDist_def]
      have : IsEmpty ((∅ : Set X) × (∅ : Set X)) := ⟨fun p ↦ p.1.2⟩
      rw [Real.iInf_of_isEmpty]
      exact min_eq_right dist_nonneg
    simp [hzero]
  · have : Nonempty (A × A) := ⟨(⟨a₀, ha₀⟩, ⟨a₀, ha₀⟩)⟩
    set I : X → X → ℝ := fun u v ↦
      ⨅ p : A × A, dist u (p.1 : X) + @dist A mA.toDist p.1 p.2 + dist (p.2 : X) v
    change metricExtensionDist mA x z ≤ min (dist x y) (I x y) + min (dist y z) (I y z)
    rcases min_choice (dist x y) (I x y) with hxy | hxy <;>
      rcases min_choice (dist y z) (I y z) with hyz | hyz <;> rw [hxy, hyz]
    · exact (metricExtensionDist_le_dist mA x z).trans (dist_triangle x y z)
    · rw [← sub_le_iff_le_add']
      refine le_ciInf fun p ↦ sub_le_iff_le_add'.2 ?_
      linarith [metricExtensionDist_le_add mA x z p.1 p.2, dist_triangle x y (p.1 : X)]
    · rw [← sub_le_iff_le_add]
      refine le_ciInf fun p ↦ sub_le_iff_le_add.2 ?_
      linarith [metricExtensionDist_le_add mA x z p.1 p.2, dist_triangle (p.2 : X) y z]
    · rw [← sub_le_iff_le_add]
      refine le_ciInf fun p ↦ sub_le_iff_le_add.2 <| sub_le_iff_le_add'.1 <|
        le_ciInf fun q ↦ sub_le_iff_le_add'.2 ?_
      linarith [metricExtensionDist_le_add mA x z p.1 q.2,
        @dist_triangle4 A mA.toPseudoMetricSpace p.1 p.2 q.1 q.2,
        hle p.2 q.1, dist_triangle (p.2 : X) y (q.1 : X)]

/-- On points of `A`, `metricExtensionDist` agrees with the given dominated metric `mA`. -/
theorem metricExtensionDist_coe (mA : MetricSpace A)
    (hle : ∀ a b : A, @dist A mA.toDist a b ≤ dist (a : X) (b : X)) (a b : A) :
    metricExtensionDist mA (a : X) (b : X) = @dist A mA.toDist a b := by
  have : Nonempty (A × A) := ⟨(a, b)⟩
  refine le_antisymm
    (by simpa [dist_self] using metricExtensionDist_le_add mA (a : X) (b : X) a b) ?_
  rw [metricExtensionDist_def]
  refine le_min (hle a b) (le_ciInf fun p ↦ ?_)
  linarith [@dist_triangle4 A mA.toPseudoMetricSpace a p.1 p.2 b, hle a p.1, hle p.2 b]

private theorem exists_lt_dist_of_metricExtensionDist_lt (hA : IsClosed A)
    (hAne : A.Nonempty) (mA : MetricSpace A)
    (hcompat : mA.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace A))
    (hle : ∀ a b : A, @dist A mA.toDist a b ≤ dist (a : X) (b : X))
    (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y : X, metricExtensionDist mA x y < δ → dist x y < ε := by
  obtain ⟨a₀, ha₀⟩ := hAne
  have : Nonempty (A × A) := ⟨(⟨a₀, ha₀⟩, ⟨a₀, ha₀⟩)⟩
  by_cases hx : x ∈ A
  · let xA : A := ⟨x, hx⟩
    have hU : @IsOpen A mA.toUniformSpace.toTopologicalSpace (Subtype.val ⁻¹' ball x (ε / 2)) := by
      rw [hcompat]; exact isOpen_ball.preimage continuous_subtype_val
    obtain ⟨r, hr_pos, hr_sub⟩ := (@Metric.isOpen_iff A mA.toPseudoMetricSpace _).1 hU xA
      (by simp [xA, mem_ball, dist_self, half_pos hε])
    refine ⟨min r (ε / 2), lt_min hr_pos (half_pos hε), fun y hy ↦ ?_⟩
    rw [metricExtensionDist_def, min_lt_iff] at hy
    rcases hy with hy | hy
    · exact hy.trans_le ((min_le_right _ _).trans (by linarith))
    · have hex : ∃ p : A × A,
          dist x (p.1 : X) + @dist A mA.toDist p.1 p.2 + dist (p.2 : X) y < min r (ε / 2) := by
        by_contra h; push Not at h; exact not_le_of_gt hy (le_ciInf h)
      obtain ⟨⟨a, b⟩, hab⟩ := hex
      have hdist_b_xA : @dist A mA.toDist b xA < r := by
        linarith [@dist_triangle A mA.toPseudoMetricSpace xA a b, hle xA a,
          dist_nonneg (x := (b : X)) (y := y), @dist_comm A mA.toPseudoMetricSpace b xA,
          min_le_left r (ε / 2)]
      have hxb : dist (b : X) x < ε / 2 := hr_sub hdist_b_xA
      have hby : dist (b : X) y < ε / 2 := by
        linarith [dist_nonneg (x := x) (y := (a : X)),
          @dist_nonneg A mA.toPseudoMetricSpace a b, min_le_right r (ε / 2)]
      have htri := dist_triangle x (b : X) y
      rw [dist_comm x (b : X)] at htri
      linarith
  · have hpos : 0 < infDist x A := (hA.notMem_iff_infDist_pos ⟨a₀, ha₀⟩).1 hx
    refine ⟨min (infDist x A) ε, lt_min hpos hε, fun y hy ↦ ?_⟩
    rw [metricExtensionDist_def, min_lt_iff] at hy
    rcases hy with hy | hy
    · exact hy.trans_le (min_le_right _ _)
    · exfalso
      have hle_inf : infDist x A ≤
          ⨅ p : A × A, dist x (p.1 : X) + @dist A mA.toDist p.1 p.2 + dist (p.2 : X) y :=
        le_ciInf fun p ↦ by
          linarith [infDist_le_dist_of_mem (x := x) p.1.2,
            @dist_nonneg A mA.toPseudoMetricSpace p.1 p.2,
            dist_nonneg (x := (p.2 : X)) (y := y)]
      exact not_le_of_gt (hy.trans_le (min_le_left _ _)) hle_inf

/-- The extension distance `metricExtensionDist` induces the original topology on `X`
whenever `A` is closed and nonempty and `mA` is compatible and dominated by `dist`. -/
theorem isOpen_iff_metricExtensionDist (hA : IsClosed A) (hAne : A.Nonempty)
    (mA : MetricSpace A)
    (hcompat : mA.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace A))
    (hle : ∀ a b : A, @dist A mA.toDist a b ≤ dist (a : X) (b : X)) (s : Set X) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, metricExtensionDist mA x y < ε → y ∈ s := by
  rw [Metric.isOpen_iff]
  constructor
  · intro hs x hx
    obtain ⟨ε, hε, hball⟩ := hs x hx
    obtain ⟨δ, hδ, hδ_imp⟩ :=
      exists_lt_dist_of_metricExtensionDist_lt hA hAne mA hcompat hle x hε
    refine ⟨δ, hδ, fun y hy ↦ hball ?_⟩
    rw [mem_ball, dist_comm]
    exact hδ_imp y hy
  · intro hs x hx
    obtain ⟨ε, hε, hsub⟩ := hs x hx
    refine ⟨ε, hε, fun y hy ↦ hsub y ?_⟩
    rw [mem_ball, dist_comm] at hy
    exact (metricExtensionDist_le_dist mA x y).trans_lt hy

/-- Points at zero `metricExtensionDist`-distance coincide. -/
theorem eq_of_metricExtensionDist_eq_zero (hA : IsClosed A) (hAne : A.Nonempty)
    (mA : MetricSpace A)
    (hcompat : mA.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace A))
    (hle : ∀ a b : A, @dist A mA.toDist a b ≤ dist (a : X) (b : X)) {x y : X}
    (hxy : metricExtensionDist mA x y = 0) : x = y := by
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hδ_imp⟩ :=
    exists_lt_dist_of_metricExtensionDist_lt hA hAne mA hcompat hle x hε
  exact (hδ_imp y (by rwa [hxy])).le

/-- Given a nonempty closed subset `A` of a metric space `X` and a compatible metric `mA` on `A`
dominated by `dist` on `A`, construct a compatible `MetricSpace X` whose distance is
`metricExtensionDist mA` and hence extends `mA`. -/
@[instance_reducible]
noncomputable def metricSpaceExtendOfLe (hA : IsClosed A) (hAne : A.Nonempty)
    (mA : MetricSpace A)
    (hcompat : mA.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace A))
    (hle : ∀ a b : A, @dist A mA.toDist a b ≤ dist (a : X) (b : X)) : MetricSpace X :=
  MetricSpace.ofDistTopology (metricExtensionDist mA)
    (metricExtensionDist_self mA)
    (metricExtensionDist_comm mA)
    (metricExtensionDist_triangle mA hle)
    (isOpen_iff_metricExtensionDist hA hAne mA hcompat hle)
    (fun _ _ h ↦ eq_of_metricExtensionDist_eq_zero hA hAne mA hcompat hle h)

/-- The topology of `metricSpaceExtendOfLe` agrees with the original topology of `X`. -/
@[simp]
theorem metricSpaceExtendOfLe_toTopologicalSpace (hA : IsClosed A) (hAne : A.Nonempty)
    (mA : MetricSpace A)
    (hcompat : mA.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace A))
    (hle : ∀ a b : A, @dist A mA.toDist a b ≤ dist (a : X) (b : X)) :
    (metricSpaceExtendOfLe hA hAne mA hcompat hle).toUniformSpace.toTopologicalSpace =
      mX.toUniformSpace.toTopologicalSpace := by
  rfl

/-- The distance function of `metricSpaceExtendOfLe` is `metricExtensionDist`. -/
@[simp]
theorem metricSpaceExtendOfLe_dist (hA : IsClosed A) (hAne : A.Nonempty)
    (mA : MetricSpace A)
    (hcompat : mA.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace A))
    (hle : ∀ a b : A, @dist A mA.toDist a b ≤ dist (a : X) (b : X)) (x y : X) :
    @dist X (metricSpaceExtendOfLe hA hAne mA hcompat hle).toDist x y =
      metricExtensionDist mA x y := by
  rfl

/-- The metric `metricSpaceExtendOfLe` restricts on `A` to `mA`. -/
theorem metricSpaceExtendOfLe_dist_coe (hA : IsClosed A) (hAne : A.Nonempty)
    (mA : MetricSpace A)
    (hcompat : mA.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace A))
    (hle : ∀ a b : A, @dist A mA.toDist a b ≤ dist (a : X) (b : X)) (a b : A) :
    @dist X (metricSpaceExtendOfLe hA hAne mA hcompat hle).toDist (a : X) (b : X) =
      @dist A mA.toDist a b := by
  rw [metricSpaceExtendOfLe_dist]
  exact metricExtensionDist_coe mA hle a b

/-- The metric `metricSpaceExtendOfLe` is bounded above by the ambient metric on `X`. -/
theorem metricSpaceExtendOfLe_dist_le (hA : IsClosed A) (hAne : A.Nonempty)
    (mA : MetricSpace A)
    (hcompat : mA.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace A))
    (hle : ∀ a b : A, @dist A mA.toDist a b ≤ dist (a : X) (b : X)) (x y : X) :
    @dist X (metricSpaceExtendOfLe hA hAne mA hcompat hle).toDist x y ≤ dist x y := by
  rw [metricSpaceExtendOfLe_dist]
  exact metricExtensionDist_le_dist mA x y

end DominatedExtension

section HausdorffExtensionTheorem

private theorem isOpen_iff_dist_of_eq {Y : Type u} [tY : TopologicalSpace Y] (mY : MetricSpace Y)
    (hmY : mY.toUniformSpace.toTopologicalSpace = tY) (s : Set Y) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, @dist Y mY.toDist x y < ε → y ∈ s := by
  have h := @Metric.isOpen_iff Y mY.toPseudoMetricSpace s
  rw [hmY] at h
  rw [h]
  refine forall₂_congr fun x _ ↦ exists_congr fun ε ↦ and_congr_right fun _ ↦ ?_
  constructor <;> intro h' y hy
  · exact h' (by rwa [mem_ball, @dist_comm Y mY.toPseudoMetricSpace])
  · exact h' y (by rwa [mem_ball, @dist_comm Y mY.toPseudoMetricSpace] at hy)

/-- Construct a compatible metric on `X` obtained by adding `dist (Φ x) (Φ y)` to a compatible
metric `m₀` on `X`, where `Φ` is a continuous map into a metric space `E`. -/
@[instance_reducible]
private noncomputable def addContinuousPullbackMetric {X : Type u} [tX : TopologicalSpace X]
    (m₀ : MetricSpace X) (hm₀ : m₀.toUniformSpace.toTopologicalSpace = tX)
    {E : Type*} [MetricSpace E] (Φ : C(X, E)) : MetricSpace X :=
  MetricSpace.ofDistTopology
    (fun x y ↦ @dist X m₀.toDist x y + dist (Φ x) (Φ y))
    (fun x ↦ by rw [@dist_self X m₀.toPseudoMetricSpace x, dist_self, add_zero])
    (fun x y ↦ by rw [@dist_comm X m₀.toPseudoMetricSpace x y, dist_comm (Φ x) (Φ y)])
    (fun x y z ↦ by
      have h1 := @dist_triangle X m₀.toPseudoMetricSpace x y z
      have h2 := dist_triangle (Φ x) (Φ y) (Φ z)
      linarith)
    (fun s ↦ by
      rw [isOpen_iff_dist_of_eq m₀ hm₀ s]
      constructor
      · intro hs x hx
        obtain ⟨ε, hε, hball⟩ := hs x hx
        exact ⟨ε, hε, fun y hy ↦ hball y (by linarith [dist_nonneg (x := Φ x) (y := Φ y)])⟩
      · intro hs x hx
        obtain ⟨ε, hε, hball⟩ := hs x hx
        have hnhds : @nhds X m₀.toUniformSpace.toTopologicalSpace x = @nhds X tX x := by rw [hm₀]
        have hmem : Φ ⁻¹' ball (Φ x) (ε / 2) ∈ @nhds X m₀.toUniformSpace.toTopologicalSpace x := by
          rw [hnhds]
          exact Φ.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds (Φ x) (half_pos hε))
        obtain ⟨δ₁, hδ₁, hsub⟩ := (@Metric.mem_nhds_iff X m₀.toPseudoMetricSpace _ _).1 hmem
        refine ⟨min δ₁ (ε / 2), lt_min hδ₁ (half_pos hε), fun y hy ↦ hball y ?_⟩
        have hy1 : @dist X m₀.toDist y x < δ₁ := by
          rw [@dist_comm X m₀.toPseudoMetricSpace]
          exact hy.trans_le (min_le_left _ _)
        have hΦy : dist (Φ x) (Φ y) < ε / 2 := by
          rw [dist_comm]
          exact hsub hy1
        have hy2 : @dist X m₀.toDist x y < ε / 2 := hy.trans_le (min_le_right _ _)
        linarith)
    (fun x y h ↦ @eq_of_dist_eq_zero X m₀ x y <| by
      linarith [@dist_nonneg X m₀.toPseudoMetricSpace x y, dist_nonneg (x := Φ x) (y := Φ y)])

/-- **Hausdorff's metric extension theorem** (Hausdorff 1930; Toruńczyk 1972): every compatible
metric on a closed subset `A` of a metrizable topological space `X` extends to a compatible metric
on `X`. -/
theorem exists_compatible_metricSpace_extend_of_isClosed {X : Type u} [tX : TopologicalSpace X]
    [TopologicalSpace.MetrizableSpace X] {A : Set X} (hA : IsClosed A)
    (mA : MetricSpace A)
    (hmA : mA.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace A)) :
    ∃ mX : MetricSpace X,
      mX.toUniformSpace.toTopologicalSpace = tX ∧
      ∀ a b : A, @dist X mX.toDist a b = @dist A mA.toDist a b := by
  let m₀ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have hm₀ : m₀.toUniformSpace.toTopologicalSpace = tX := rfl
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact ⟨m₀, hm₀, fun a _ ↦ a.2.elim⟩
  · let a₀ : A := ⟨hAne.choose, hAne.choose_spec⟩
    let mA' : MetricSpace A :=
      MetricSpace.ofDistTopology (@dist A mA.toDist)
        (@dist_self A mA.toPseudoMetricSpace)
        (@dist_comm A mA.toPseudoMetricSpace)
        (@dist_triangle A mA.toPseudoMetricSpace)
        (isOpen_iff_dist_of_eq mA hmA)
        (fun _ _ h ↦ @eq_of_dist_eq_zero A mA _ _ h)
    let kFun : A → (A →ᵇ ℝ) := @TauCeti.kuratowskiEmbedding A mA'.toPseudoMetricSpace a₀
    have hk_iso : @Isometry A (A →ᵇ ℝ) mA'.toPseudoMetricSpace.toPseudoEMetricSpace
        inferInstance kFun :=
      @TauCeti.isometry_kuratowskiEmbedding A mA'.toPseudoMetricSpace a₀
    let k : C(A, A →ᵇ ℝ) := ⟨kFun,
      @Isometry.continuous A (A →ᵇ ℝ) mA'.toPseudoMetricSpace.toPseudoEMetricSpace
        inferInstance kFun hk_iso⟩
    obtain ⟨Φ, hΦ_res, _⟩ := TopologicalSpace.dugundji_extension_space hA k
    let mD : MetricSpace X := addContinuousPullbackMetric m₀ hm₀ Φ
    have hdom : ∀ a b : A, @dist A mA.toDist a b ≤ @dist X mD.toDist (a : X) (b : X) := by
      intro a b
      have hΦa : Φ (a : X) = kFun a := congr($(hΦ_res) a)
      have hΦb : Φ (b : X) = kFun b := congr($(hΦ_res) b)
      have hkd : dist (kFun a) (kFun b) = @dist A mA.toDist a b :=
        @Isometry.dist_eq A (A →ᵇ ℝ) mA'.toPseudoMetricSpace inferInstance kFun hk_iso a b
      change @dist A mA.toDist a b ≤ @dist X m₀.toDist (a : X) (b : X) + dist (Φ a) (Φ b)
      rw [hΦa, hΦb, hkd]
      linarith [@dist_nonneg X m₀.toPseudoMetricSpace (a : X) (b : X)]
    exact ⟨@metricSpaceExtendOfLe X mD A hA hAne mA hmA hdom,
      @metricSpaceExtendOfLe_toTopologicalSpace X mD A hA hAne mA hmA hdom,
      fun a b ↦ @metricSpaceExtendOfLe_dist_coe X mD A hA hAne mA hmA hdom a b⟩

end HausdorffExtensionTheorem

section Witnesses

/-- Positive non-vacuity witness for Hausdorff's metric extension theorem: the scaled metric
`(a, b) ↦ 2 * dist (a : ℝ) (b : ℝ)` on the closed unit interval `[0, 1] ⊆ ℝ` extends to a
compatible metric on `ℝ`. -/
theorem exists_compatible_metricSpace_extend_Icc_real :
    ∃ m : MetricSpace ℝ,
      m.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace ℝ) ∧
      ∀ a b : Set.Icc (0 : ℝ) 1, @dist ℝ m.toDist a b = 2 * dist (a : ℝ) (b : ℝ) := by
  let g : Set.Icc (0 : ℝ) 1 → ℝ := fun x ↦ 2 * (x : ℝ)
  have hg : IsEmbedding g :=
    (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).isEmbedding.comp IsEmbedding.subtypeVal
  let mA : MetricSpace (Set.Icc (0 : ℝ) 1) := MetricSpace.induced g hg.injective inferInstance
  have hmA : mA.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (Set.Icc (0 : ℝ) 1)) := hg.eq_induced.symm
  obtain ⟨m, hm_top, hm_ext⟩ :=
    exists_compatible_metricSpace_extend_of_isClosed (isClosed_Icc (a := (0 : ℝ)) (b := 1)) mA hmA
  refine ⟨m, hm_top, fun a b ↦ ?_⟩
  rw [hm_ext a b]
  change dist (2 * (a : ℝ)) (2 * (b : ℝ)) = 2 * dist (a : ℝ) (b : ℝ)
  rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Sharpness counterexample showing that the closedness hypothesis `IsClosed A` in
`exists_compatible_metricSpace_extend_of_isClosed` cannot be dropped: on the open interval
`A = (0, 1) ⊆ ℝ`, the compatible metric `(a, b) ↦ |1 / a - 1 / b|` admits no compatible extension
to `ℝ`. -/
theorem not_exists_compatible_metricSpace_extend_Ioo_real :
    ∃ mA : MetricSpace (Set.Ioo (0 : ℝ) 1),
      mA.toUniformSpace.toTopologicalSpace =
        (inferInstance : TopologicalSpace (Set.Ioo (0 : ℝ) 1)) ∧
      (∀ a b : Set.Ioo (0 : ℝ) 1,
        @dist (Set.Ioo (0 : ℝ) 1) mA.toDist a b = |1 / (a : ℝ) - 1 / (b : ℝ)|) ∧
      ¬ ∃ m : MetricSpace ℝ,
          m.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace ℝ) ∧
          ∀ a b : Set.Ioo (0 : ℝ) 1,
            @dist ℝ m.toDist a b = @dist (Set.Ioo (0 : ℝ) 1) mA.toDist a b := by
  let e : Set.Ioo (0 : ℝ) 1 ≃ₜ Set.Ioi (1 : ℝ) :=
    { toFun := fun x ↦ ⟨1 / (x : ℝ), one_lt_one_div x.2.1 x.2.2⟩
      invFun := fun y ↦ ⟨1 / (y : ℝ),
        ⟨one_div_pos.2 (zero_lt_one.trans y.2), (div_lt_one (zero_lt_one.trans y.2)).2 y.2⟩⟩
      left_inv := fun x ↦ Subtype.ext (one_div_one_div (x : ℝ))
      right_inv := fun y ↦ Subtype.ext (one_div_one_div (y : ℝ))
      continuous_toFun :=
        (continuous_const.div continuous_subtype_val fun x ↦ x.2.1.ne').subtype_mk _
      continuous_invFun :=
        (continuous_const.div continuous_subtype_val
          fun y ↦ (zero_lt_one.trans y.2).ne').subtype_mk _ }
  let f : Set.Ioo (0 : ℝ) 1 → ℝ := fun x ↦ 1 / (x : ℝ)
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp e.isEmbedding
  let mA : MetricSpace (Set.Ioo (0 : ℝ) 1) := MetricSpace.induced f hf.injective inferInstance
  have hmA : mA.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (Set.Ioo (0 : ℝ) 1)) := hf.eq_induced.symm
  have hmA_dist : ∀ a b : Set.Ioo (0 : ℝ) 1,
      @dist (Set.Ioo (0 : ℝ) 1) mA.toDist a b = |1 / (a : ℝ) - 1 / (b : ℝ)| := fun a b ↦ by
    change dist (1 / (a : ℝ)) (1 / (b : ℝ)) = |1 / (a : ℝ) - 1 / (b : ℝ)|
    exact Real.dist_eq _ _
  refine ⟨mA, hmA, hmA_dist, ?_⟩
  rintro ⟨m, hm_top, hm_ext⟩
  let u : ℕ → ℝ := fun n ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1)
  have hu_mem : ∀ n : ℕ, u n ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦ by
    have hgt : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
    exact ⟨one_div_pos.2 (zero_lt_one.trans hgt), (div_lt_one (zero_lt_one.trans hgt)).2 hgt⟩
  have hu_tendsto : Tendsto u atTop (𝓝 (0 : ℝ)) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hnhds : @nhds ℝ m.toUniformSpace.toTopologicalSpace 0 = 𝓝 (0 : ℝ) := by rw [hm_top]
  have hball_nhds : {x : ℝ | @dist ℝ m.toDist x 0 < 1} ∈ 𝓝 (0 : ℝ) := by
    rw [← hnhds]
    exact @Metric.ball_mem_nhds ℝ m.toPseudoMetricSpace 0 1 zero_lt_one
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu_tendsto.eventually hball_nhds)
  have h1 : @dist ℝ m.toDist (u N) 0 < 1 := hN N le_rfl
  have h2 : @dist ℝ m.toDist (u (N + 3)) 0 < 1 := hN (N + 3) (Nat.le_add_right N 3)
  have htri : @dist ℝ m.toDist (u N) (u (N + 3)) < 2 := by
    have h3 := @dist_triangle ℝ m.toPseudoMetricSpace (u N) 0 (u (N + 3))
    rw [@dist_comm ℝ m.toPseudoMetricSpace 0 (u (N + 3))] at h3
    linarith
  have heq : @dist ℝ m.toDist (u N) (u (N + 3)) = 3 := by
    have h := hm_ext ⟨u N, hu_mem N⟩ ⟨u (N + 3), hu_mem (N + 3)⟩
    rw [hmA_dist] at h
    change @dist ℝ m.toDist (u N) (u (N + 3)) = |1 / u N - 1 / u (N + 3)| at h
    rw [h]
    simp only [u, one_div_one_div]
    have hsub : (((N + 1 : ℕ) : ℝ) + 1) - (((N + 3 + 1 : ℕ) : ℝ) + 1) = -3 := by
      push_cast; ring
    rw [hsub]
    norm_num
  linarith

end Witnesses

end Metric
