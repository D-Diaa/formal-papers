module

public import Mathlib.MeasureTheory.Constructions.SimpleGraph
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Combinatorics.SimpleGraph.Finite
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Inhomogeneous Random Intersection Graphs: Foundations

This module establishes the finite-dimensional foundations for the inhomogeneous random
intersection graph $G(P_1, P_2, n, m)$ via bipartite threshold coupling on independent vertex and
feature weights together with independent $\mathrm{Unif}(0, 1)$ edge uniforms:

1. **Deterministic bipartite-to-intersection projection** (`SimpleGraph` namespace):
   `SimpleGraph.inhomogeneousBipartiteToSimpleGraph` maps a bipartite incidence matrix
   `H : Fin m → Fin n → Bool` on `m` features and `n` vertices to the `SimpleGraph (Fin n)`
   connecting distinct vertices that share a feature, with measurability, `DecidableRel`,
   monotonicity, and permutation equivariance.
2. **Threshold probabilities and bipartite coupling**: `ProbabilityTheory.inhomogeneousEdgeProb`
   defines $\min(1, x y / \sqrt{n m})$ (returning `0` when `n = 0` or `m = 0` via totalized
   division `/ 0 = 0`), and `ProbabilityTheory.inhomogeneousThresholdBipartite` couples `X`, `Y`,
   and `U` by `U i j < inhomogeneousEdgeProb (X i) (Y j) n m`.
3. **Canonical product laws**: `ProbabilityTheory.inhomogeneousThresholdProdMeasure`,
   `ProbabilityTheory.inhomogeneousRIGBipartiteMeasure`,
   `ProbabilityTheory.inhomogeneousRIGMeasure`, and `ProbabilityTheory.inhomogeneousRIGDegreeLaw`,
   with `uniformMeasure_zero_one_real_Iio`, probability-measure instances, and vertex-symmetry
   `inhomogeneousRIGDegreeLaw_eq`.
4. **Threshold sampling predicate and edge bounds**: `ProbabilityTheory.IsInhomogeneousRIGThreshold`
   (as a plain `Prop` predicate with dot-notation projections), `HasLaw` bridges to the canonical
   product laws, vertex-degree `IdentDistrib`, Fubini edge probability formulas, and the Markov
   upper bound `probReal_bipartiteEdge_le`.
5. **Coupled upper-weight truncations**: `ProbabilityTheory.truncUpperX` and
   `ProbabilityTheory.tailUpperX` with integrability, square-integrability under finite measures,
   `IsInhomogeneousRIGThreshold` stability, bipartite OR decomposition, neighbor set union
   inclusion, and the pointwise degree sandwich $\hat d \le d \le \hat d + \check d$.
6. **Canonical infinite-product realization and witnesses**: `inhomogeneousRIGProductMeasure`
   realizing any nonnegative distributions `P₁`, `P₂`, a nontrivial `Fin 2` random-edge witness at
   `Measure.dirac 1`, and the negative witness `not_isInhomogeneousRIGThreshold_neg`.

## Main declarations

- `SimpleGraph.inhomogeneousBipartiteToSimpleGraph`,
  `SimpleGraph.inhomogeneousBipartiteToSimpleGraph_def`,
  `SimpleGraph.inhomogeneousBipartiteToSimpleGraph_adj`,
  `SimpleGraph.measurable_inhomogeneousBipartiteToSimpleGraph`,
  `SimpleGraph.inhomogeneousBipartiteToSimpleGraph_mono`.
- `ProbabilityTheory.inhomogeneousEdgeProb`, `ProbabilityTheory.inhomogeneousEdgeProb_def`,
  `ProbabilityTheory.inhomogeneousThresholdBipartite`,
  `ProbabilityTheory.inhomogeneousThresholdBipartite_def`,
  `ProbabilityTheory.uniformMeasure_zero_one_real_Iio`.
- `ProbabilityTheory.inhomogeneousThresholdProdMeasure`,
  `ProbabilityTheory.inhomogeneousRIGBipartiteMeasure`,
  `ProbabilityTheory.inhomogeneousRIGMeasure`, `ProbabilityTheory.inhomogeneousRIGDegreeLaw`,
  `ProbabilityTheory.inhomogeneousRIGDegreeLaw_eq`.
- `ProbabilityTheory.IsInhomogeneousRIGThreshold`,
  `ProbabilityTheory.isInhomogeneousRIGThreshold_def`,
  `ProbabilityTheory.inhomogeneousBipartiteGraph`, `ProbabilityTheory.inhomogeneousRIGGraph`,
  `ProbabilityTheory.inhomogeneousRIGDegree`,
  `ProbabilityTheory.identDistrib_inhomogeneousRIGVertexDegree`,
  `ProbabilityTheory.probReal_inhomogeneousThreshold_edge_eq`,
  `ProbabilityTheory.probReal_bipartiteEdge_eq_integral`,
  `ProbabilityTheory.probReal_bipartiteEdge_le`.
- `ProbabilityTheory.truncUpperX`, `ProbabilityTheory.tailUpperX`,
  `ProbabilityTheory.integrable_truncUpperX`, `ProbabilityTheory.integrable_sq_truncUpperX`,
  `ProbabilityTheory.IsInhomogeneousRIGThreshold.ae_mem_Ioc_U`,
  `ProbabilityTheory.IsInhomogeneousRIGThreshold.truncUpper`,
  `ProbabilityTheory.IsInhomogeneousRIGThreshold.tailUpper`,
  `ProbabilityTheory.inhomogeneousBipartiteGraph_tailUpper_eq_true_iff`,
  `ProbabilityTheory.IsInhomogeneousRIGThreshold.degree_sandwich`.
- `ProbabilityTheory.inhomogeneousRIGProductMeasure`,
  `ProbabilityTheory.exists_isInhomogeneousRIGThreshold`,
  `ProbabilityTheory.inhomogeneousRIGMeasure_dirac_one_real_adj_zero_one`,
  `ProbabilityTheory.not_isInhomogeneousRIGThreshold_neg`.
-/

@[expose] public section

open MeasureTheory Measure

open scoped ENNReal Finset

/-! ### 1. Deterministic bipartite-to-intersection graph projection -/

namespace SimpleGraph

/-- Intersection graph on `Fin n` induced by a bipartite incidence matrix
`H : Fin m → Fin n → Bool`: distinct vertices `u ≠ v` are adjacent when there exists a feature
`i : Fin m` incident to both (`H i u = true ∧ H i v = true`). -/
def inhomogeneousBipartiteToSimpleGraph {n m : ℕ} (H : Fin m → Fin n → Bool) :
    SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ∃ i : Fin m, H i u = true ∧ H i v = true
  symm := ⟨fun _ _ ⟨hne, i, hu, hv⟩ ↦ ⟨hne.symm, i, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding of `SimpleGraph.inhomogeneousBipartiteToSimpleGraph`. -/
theorem inhomogeneousBipartiteToSimpleGraph_def {n m : ℕ} (H : Fin m → Fin n → Bool) :
    inhomogeneousBipartiteToSimpleGraph H =
      { Adj := fun u v ↦ u ≠ v ∧ ∃ i : Fin m, H i u = true ∧ H i v = true
        symm := ⟨fun _ _ ⟨hne, i, hu, hv⟩ ↦ ⟨hne.symm, i, hv, hu⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := rfl

/-- Adjacency characterization for `SimpleGraph.inhomogeneousBipartiteToSimpleGraph`. -/
@[simp, grind =]
theorem inhomogeneousBipartiteToSimpleGraph_adj {n m : ℕ} (H : Fin m → Fin n → Bool)
    (u v : Fin n) :
    (inhomogeneousBipartiteToSimpleGraph H).Adj u v ↔
      u ≠ v ∧ ∃ i : Fin m, H i u = true ∧ H i v = true := Iff.rfl

/-- Decidable adjacency for `SimpleGraph.inhomogeneousBipartiteToSimpleGraph`. -/
instance instDecidableRelInhomogeneousBipartiteToSimpleGraphAdj {n m : ℕ}
    (H : Fin m → Fin n → Bool) :
    DecidableRel (inhomogeneousBipartiteToSimpleGraph H).Adj :=
  fun u v ↦ decidable_of_iff' (u ≠ v ∧ ∃ i : Fin m, H i u = true ∧ H i v = true)
    (inhomogeneousBipartiteToSimpleGraph_adj H u v)

/-- `SimpleGraph.inhomogeneousBipartiteToSimpleGraph` is measurable from the finite product
σ-algebra on `Fin m → Fin n → Bool` to `SimpleGraph (Fin n)`. -/
@[fun_prop]
theorem measurable_inhomogeneousBipartiteToSimpleGraph {n m : ℕ} :
    Measurable (inhomogeneousBipartiteToSimpleGraph (n := n) (m := m)) :=
  Measurable.of_discrete

/-- Entrywise inclusion of bipartite incidence matrices preserves the induced intersection
graph. -/
@[gcongr, mono]
theorem inhomogeneousBipartiteToSimpleGraph_mono {n m : ℕ} {H₁ H₂ : Fin m → Fin n → Bool}
    (hH : H₁ ≤ H₂) :
    inhomogeneousBipartiteToSimpleGraph H₁ ≤ inhomogeneousBipartiteToSimpleGraph H₂ := by
  intro u v ⟨hne, i, hu, hv⟩
  refine ⟨hne, i, ?_, ?_⟩
  · exact Bool.eq_true_of_true_le (hu ▸ hH i u)
  · exact Bool.eq_true_of_true_le (hv ▸ hH i v)

/-- Relabelling vertices of `inhomogeneousBipartiteToSimpleGraph H` along a permutation `σ` agrees
with permuting columns of `H`. -/
theorem inhomogeneousBipartiteToSimpleGraph_comap_equiv {n m : ℕ}
    (H : Fin m → Fin n → Bool) (σ : Equiv.Perm (Fin n)) :
    (inhomogeneousBipartiteToSimpleGraph H).comap σ.symm =
      inhomogeneousBipartiteToSimpleGraph (fun i j ↦ H i (σ.symm j)) := by
  ext u v
  simp [comap_adj, σ.symm.injective.ne_iff]

end SimpleGraph

namespace ProbabilityTheory

open SimpleGraph

/-! ### 2. Connection probabilities and bipartite threshold coupling -/

/-- Bipartite connection probability $\min(1, x y / \sqrt{n m})$ between a feature of weight `x`
and a vertex of weight `y` in $G(P_1, P_2, n, m)$. When `n = 0` or `m = 0`, Lean's totalized
division `_ / 0 = 0` returns `0` (`inhomogeneousEdgeProb_zero_verts`,
`inhomogeneousEdgeProb_zero_features`). -/
noncomputable def inhomogeneousEdgeProb (x y : ℝ) (n m : ℕ) : ℝ :=
  min 1 (x * y / Real.sqrt ((n : ℝ) * (m : ℝ)))

/-- Definitional unfolding of `ProbabilityTheory.inhomogeneousEdgeProb`. -/
theorem inhomogeneousEdgeProb_def (x y : ℝ) (n m : ℕ) :
    inhomogeneousEdgeProb x y n m = min 1 (x * y / Real.sqrt ((n : ℝ) * (m : ℝ))) := rfl

@[simp]
theorem inhomogeneousEdgeProb_zero_left (y : ℝ) (n m : ℕ) :
    inhomogeneousEdgeProb 0 y n m = 0 := by
  simp [inhomogeneousEdgeProb_def]

@[simp]
theorem inhomogeneousEdgeProb_zero_right (x : ℝ) (n m : ℕ) :
    inhomogeneousEdgeProb x 0 n m = 0 := by
  simp [inhomogeneousEdgeProb_def]

@[simp]
theorem inhomogeneousEdgeProb_zero_verts (x y : ℝ) (m : ℕ) :
    inhomogeneousEdgeProb x y 0 m = 0 := by
  simp [inhomogeneousEdgeProb_def]

@[simp]
theorem inhomogeneousEdgeProb_zero_features (x y : ℝ) (n : ℕ) :
    inhomogeneousEdgeProb x y n 0 = 0 := by
  simp [inhomogeneousEdgeProb_def]

/-- `inhomogeneousEdgeProb x y n m` is nonnegative whenever `0 ≤ x` and `0 ≤ y`. -/
theorem inhomogeneousEdgeProb_nonneg {x y : ℝ} {n m : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ inhomogeneousEdgeProb x y n m := by
  rw [inhomogeneousEdgeProb_def]
  exact le_min zero_le_one (div_nonneg (mul_nonneg hx hy) (Real.sqrt_nonneg _))

/-- `inhomogeneousEdgeProb x y n m` is always at most `1`. -/
theorem inhomogeneousEdgeProb_le_one (x y : ℝ) (n m : ℕ) :
    inhomogeneousEdgeProb x y n m ≤ 1 :=
  min_le_left _ _

/-- `inhomogeneousEdgeProb x y n m` is always at most `x * y / Real.sqrt ((n : ℝ) * m)`. -/
theorem inhomogeneousEdgeProb_le_mul_div_sqrt (x y : ℝ) (n m : ℕ) :
    inhomogeneousEdgeProb x y n m ≤ x * y / Real.sqrt ((n : ℝ) * (m : ℝ)) :=
  min_le_right _ _

/-- Left monotonicity of `inhomogeneousEdgeProb` for nonnegative vertex weight `y`. -/
theorem inhomogeneousEdgeProb_mono_left {x₁ x₂ y : ℝ} {n m : ℕ} (hx : x₁ ≤ x₂) (hy : 0 ≤ y) :
    inhomogeneousEdgeProb x₁ y n m ≤ inhomogeneousEdgeProb x₂ y n m := by
  simp only [inhomogeneousEdgeProb_def]
  gcongr

/-- Right monotonicity of `inhomogeneousEdgeProb` for nonnegative feature weight `x`. -/
theorem inhomogeneousEdgeProb_mono_right {x y₁ y₂ : ℝ} {n m : ℕ} (hy : y₁ ≤ y₂) (hx : 0 ≤ x) :
    inhomogeneousEdgeProb x y₁ n m ≤ inhomogeneousEdgeProb x y₂ n m := by
  simp only [inhomogeneousEdgeProb_def]
  gcongr

/-- Joint monotonicity of `inhomogeneousEdgeProb` on nonnegative weights. -/
theorem inhomogeneousEdgeProb_mono {x₁ x₂ y₁ y₂ : ℝ} {n m : ℕ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂)
    (hx₁ : 0 ≤ x₁) (hy₁ : 0 ≤ y₁) :
    inhomogeneousEdgeProb x₁ y₁ n m ≤ inhomogeneousEdgeProb x₂ y₂ n m :=
  (inhomogeneousEdgeProb_mono_left hx hy₁).trans
    (inhomogeneousEdgeProb_mono_right hy (hx₁.trans hx))

/-- `inhomogeneousEdgeProb` is measurable as a binary map on `ℝ × ℝ`. -/
@[fun_prop]
theorem measurable_inhomogeneousEdgeProb (n m : ℕ) :
    Measurable fun p : ℝ × ℝ ↦ inhomogeneousEdgeProb p.1 p.2 n m := by
  rw [show (fun p : ℝ × ℝ ↦ inhomogeneousEdgeProb p.1 p.2 n m) =
      fun p : ℝ × ℝ ↦ min 1 (p.1 * p.2 / Real.sqrt ((n : ℝ) * (m : ℝ))) from
    funext fun p ↦ inhomogeneousEdgeProb_def p.1 p.2 n m]
  fun_prop

/-- Bipartite incidence matrix obtained by thresholding
`U i j < inhomogeneousEdgeProb (X i) (Y j) n m`. -/
noncomputable def inhomogeneousThresholdBipartite {n m : ℕ}
    (X : Fin m → ℝ) (Y : Fin n → ℝ) (U : Fin m → Fin n → ℝ) : Fin m → Fin n → Bool :=
  fun i j ↦ decide (U i j < inhomogeneousEdgeProb (X i) (Y j) n m)

/-- Definitional unfolding of `ProbabilityTheory.inhomogeneousThresholdBipartite`. -/
theorem inhomogeneousThresholdBipartite_def {n m : ℕ}
    (X : Fin m → ℝ) (Y : Fin n → ℝ) (U : Fin m → Fin n → ℝ) :
    inhomogeneousThresholdBipartite X Y U =
      fun i j ↦ decide (U i j < inhomogeneousEdgeProb (X i) (Y j) n m) := rfl

/-- Entry evaluation of `ProbabilityTheory.inhomogeneousThresholdBipartite`. -/
@[simp, grind =]
theorem inhomogeneousThresholdBipartite_apply {n m : ℕ}
    (X : Fin m → ℝ) (Y : Fin n → ℝ) (U : Fin m → Fin n → ℝ) (i : Fin m) (j : Fin n) :
    inhomogeneousThresholdBipartite X Y U i j =
      decide (U i j < inhomogeneousEdgeProb (X i) (Y j) n m) := rfl

/-- Boolean truth characterization for `ProbabilityTheory.inhomogeneousThresholdBipartite`. -/
theorem inhomogeneousThresholdBipartite_eq_true_iff {n m : ℕ}
    (X : Fin m → ℝ) (Y : Fin n → ℝ) (U : Fin m → Fin n → ℝ) (i : Fin m) (j : Fin n) :
    inhomogeneousThresholdBipartite X Y U i j = true ↔
      U i j < inhomogeneousEdgeProb (X i) (Y j) n m := by
  simp

/-- Measurability of `inhomogeneousThresholdBipartite` on finite-dimensional tuples. -/
@[fun_prop]
theorem measurable_inhomogeneousThresholdBipartite (n m : ℕ) :
    Measurable fun z : (Fin m → ℝ) × (Fin n → ℝ) × (Fin m × Fin n → ℝ) ↦
      inhomogeneousThresholdBipartite z.1 z.2.1 (Function.curry z.2.2) := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  have hset : MeasurableSet
      {z : (Fin m → ℝ) × (Fin n → ℝ) × (Fin m × Fin n → ℝ) |
        z.2.2 (i, j) < inhomogeneousEdgeProb (z.1 i) (z.2.1 j) n m} := by
    have h1 : Measurable fun z : (Fin m → ℝ) × (Fin n → ℝ) × (Fin m × Fin n → ℝ) ↦
        z.2.2 (i, j) := by fun_prop
    have h2 : Measurable fun z : (Fin m → ℝ) × (Fin n → ℝ) × (Fin m × Fin n → ℝ) ↦
        inhomogeneousEdgeProb (z.1 i) (z.2.1 j) n m :=
      (measurable_inhomogeneousEdgeProb n m).comp
        (show Measurable fun z : (Fin m → ℝ) × (Fin n → ℝ) × (Fin m × Fin n → ℝ) ↦
          (z.1 i, z.2.1 j) by fun_prop)
    exact measurableSet_lt h1 h2
  have hite :
      (fun z : (Fin m → ℝ) × (Fin n → ℝ) × (Fin m × Fin n → ℝ) ↦
        inhomogeneousThresholdBipartite z.1 z.2.1 (Function.curry z.2.2) i j) =
      fun z ↦ if z.2.2 (i, j) < inhomogeneousEdgeProb (z.1 i) (z.2.1 j) n m then true
        else false := by
    ext z
    by_cases hp : z.2.2 (i, j) < inhomogeneousEdgeProb (z.1 i) (z.2.1 j) n m
    · simp [inhomogeneousThresholdBipartite_apply, Function.curry_apply, hp]
    · simp [inhomogeneousThresholdBipartite_apply, Function.curry_apply, hp]
  rw [hite]
  exact Measurable.ite hset measurable_const measurable_const

/-- Left monotonicity of `inhomogeneousThresholdBipartite` in `X` when `0 ≤ Y j`. -/
theorem inhomogeneousThresholdBipartite_mono_left {n m : ℕ}
    {X₁ X₂ : Fin m → ℝ} {Y : Fin n → ℝ} (U : Fin m → Fin n → ℝ)
    (hX : X₁ ≤ X₂) (hY : ∀ j, 0 ≤ Y j) :
    inhomogeneousThresholdBipartite X₁ Y U ≤ inhomogeneousThresholdBipartite X₂ Y U := by
  intro i j
  simp only [inhomogeneousThresholdBipartite_apply]
  refine Bool.le_iff_imp.2 fun hlt ↦ decide_eq_true ?_
  exact lt_of_lt_of_le (of_decide_eq_true hlt)
    (inhomogeneousEdgeProb_mono_left (hX i) (hY j))

/-! ### 3. Canonical product measure realizations on `Fin n` -/

/-- Canonical finite product probability measure on
`(Fin m → ℝ) × (Fin n → ℝ) × (Fin m × Fin n → ℝ)` sampling `m` i.i.d. feature weights from `P₁`,
`n` i.i.d. vertex weights from `P₂`, and `m * n` i.i.d. standard uniform edge thresholds. -/
noncomputable def inhomogeneousThresholdProdMeasure (P₁ P₂ : Measure ℝ) (n m : ℕ) :
    Measure ((Fin m → ℝ) × (Fin n → ℝ) × (Fin m × Fin n → ℝ)) :=
  (Measure.pi fun _ : Fin m ↦ P₁).prod
    ((Measure.pi fun _ : Fin n ↦ P₂).prod
      (Measure.pi fun _ : Fin m × Fin n ↦ TauCeti.Probability.uniformMeasure 0 1))

/-- Definitional unfolding of `ProbabilityTheory.inhomogeneousThresholdProdMeasure`. -/
theorem inhomogeneousThresholdProdMeasure_def (P₁ P₂ : Measure ℝ) (n m : ℕ) :
    inhomogeneousThresholdProdMeasure P₁ P₂ n m =
      (Measure.pi fun _ : Fin m ↦ P₁).prod
        ((Measure.pi fun _ : Fin n ↦ P₂).prod
          (Measure.pi fun _ : Fin m × Fin n ↦ TauCeti.Probability.uniformMeasure 0 1)) := rfl

/-- `inhomogeneousThresholdProdMeasure P₁ P₂ n m` is a probability measure. -/
instance instIsProbabilityMeasureInhomogeneousThresholdProdMeasure
    (P₁ P₂ : Measure ℝ) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] (n m : ℕ) :
    IsProbabilityMeasure (inhomogeneousThresholdProdMeasure P₁ P₂ n m) := by
  rw [inhomogeneousThresholdProdMeasure_def]
  infer_instance

/-- Real-valued probability of a lower threshold `Set.Iio p` under the standard uniform law on
`[0, 1]` for `p ∈ [0, 1]`. -/
theorem uniformMeasure_zero_one_real_Iio {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (TauCeti.Probability.uniformMeasure 0 1).real (Set.Iio p) = p := by
  rw [measureReal_def, TauCeti.Probability.uniformMeasure_Iio zero_lt_one hp1]
  simp [ENNReal.toReal_ofReal hp0]

/-- Canonical bipartite incidence law of $G(P_1, P_2, n, m)$ on `Fin m → Fin n → Bool`. -/
noncomputable def inhomogeneousRIGBipartiteMeasure (P₁ P₂ : Measure ℝ) (n m : ℕ) :
    Measure (Fin m → Fin n → Bool) :=
  (inhomogeneousThresholdProdMeasure P₁ P₂ n m).map
    fun z ↦ inhomogeneousThresholdBipartite z.1 z.2.1 (Function.curry z.2.2)

/-- Definitional unfolding of `ProbabilityTheory.inhomogeneousRIGBipartiteMeasure`. -/
theorem inhomogeneousRIGBipartiteMeasure_def (P₁ P₂ : Measure ℝ) (n m : ℕ) :
    inhomogeneousRIGBipartiteMeasure P₁ P₂ n m =
      (inhomogeneousThresholdProdMeasure P₁ P₂ n m).map
        fun z ↦ inhomogeneousThresholdBipartite z.1 z.2.1 (Function.curry z.2.2) := rfl

/-- `inhomogeneousRIGBipartiteMeasure P₁ P₂ n m` is a probability measure. -/
instance instIsProbabilityMeasureInhomogeneousRIGBipartiteMeasure
    (P₁ P₂ : Measure ℝ) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] (n m : ℕ) :
    IsProbabilityMeasure (inhomogeneousRIGBipartiteMeasure P₁ P₂ n m) := by
  rw [inhomogeneousRIGBipartiteMeasure_def]
  infer_instance

/-- Canonical law of the inhomogeneous random intersection graph $G(P_1, P_2, n, m)$ on
`SimpleGraph (Fin n)`. -/
noncomputable def inhomogeneousRIGMeasure (P₁ P₂ : Measure ℝ) (n m : ℕ) :
    Measure (SimpleGraph (Fin n)) :=
  (inhomogeneousRIGBipartiteMeasure P₁ P₂ n m).map
    SimpleGraph.inhomogeneousBipartiteToSimpleGraph

/-- Definitional unfolding of `ProbabilityTheory.inhomogeneousRIGMeasure`. -/
theorem inhomogeneousRIGMeasure_def (P₁ P₂ : Measure ℝ) (n m : ℕ) :
    inhomogeneousRIGMeasure P₁ P₂ n m =
      (inhomogeneousRIGBipartiteMeasure P₁ P₂ n m).map
        SimpleGraph.inhomogeneousBipartiteToSimpleGraph := rfl

/-- `inhomogeneousRIGMeasure P₁ P₂ n m` is a probability measure. -/
instance instIsProbabilityMeasureInhomogeneousRIGMeasure
    (P₁ P₂ : Measure ℝ) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] (n m : ℕ) :
    IsProbabilityMeasure (inhomogeneousRIGMeasure P₁ P₂ n m) := by
  rw [inhomogeneousRIGMeasure_def]
  infer_instance

/-- Canonical law of the degree of vertex `v : Fin n` in $G(P_1, P_2, n, m)$. -/
noncomputable def inhomogeneousRIGDegreeLaw (P₁ P₂ : Measure ℝ) (n m : ℕ) (v : Fin n) :
    Measure ℕ :=
  (inhomogeneousRIGMeasure P₁ P₂ n m).map
    fun G ↦ let _ := SimpleGraph.neighborSetFintypeOfFinite G v; G.degree v

/-- Definitional unfolding of `ProbabilityTheory.inhomogeneousRIGDegreeLaw`. -/
theorem inhomogeneousRIGDegreeLaw_def (P₁ P₂ : Measure ℝ) (n m : ℕ) (v : Fin n) :
    inhomogeneousRIGDegreeLaw P₁ P₂ n m v =
      (inhomogeneousRIGMeasure P₁ P₂ n m).map
        fun G ↦ let _ := SimpleGraph.neighborSetFintypeOfFinite G v; G.degree v := rfl

/-- `inhomogeneousRIGDegreeLaw` agrees with the pushforward along `ncard` of `G.neighborSet v`,
independent of any `Fintype` instance choice. -/
theorem inhomogeneousRIGDegreeLaw_eq_map_ncard (P₁ P₂ : Measure ℝ) (n m : ℕ) (v : Fin n) :
    inhomogeneousRIGDegreeLaw P₁ P₂ n m v =
      (inhomogeneousRIGMeasure P₁ P₂ n m).map fun G ↦ (G.neighborSet v).ncard := by
  rw [inhomogeneousRIGDegreeLaw_def]
  congr 1 with G
  let _ := SimpleGraph.neighborSetFintypeOfFinite G v
  exact (SimpleGraph.ncard_neighborSet G v).symm

/-- `inhomogeneousRIGDegreeLaw` agrees with the pushforward along `G.degree v` for any `Fintype`
family on `G.neighborSet v`. -/
theorem inhomogeneousRIGDegreeLaw_eq_map_degree (P₁ P₂ : Measure ℝ) (n m : ℕ) (v : Fin n)
    [∀ G : SimpleGraph (Fin n), Fintype (G.neighborSet v)] :
    inhomogeneousRIGDegreeLaw P₁ P₂ n m v =
      (inhomogeneousRIGMeasure P₁ P₂ n m).map fun G ↦ G.degree v := by
  rw [inhomogeneousRIGDegreeLaw_eq_map_ncard]
  congr 1 with G
  exact SimpleGraph.ncard_neighborSet G v

/-- `inhomogeneousRIGDegreeLaw P₁ P₂ n m v` is a probability measure. -/
instance instIsProbabilityMeasureInhomogeneousRIGDegreeLaw
    (P₁ P₂ : Measure ℝ) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] (n m : ℕ)
    (v : Fin n) :
    IsProbabilityMeasure (inhomogeneousRIGDegreeLaw P₁ P₂ n m v) := by
  rw [inhomogeneousRIGDegreeLaw_def]
  infer_instance

/-- `inhomogeneousRIGMeasure` is invariant under arbitrary vertex permutations. -/
theorem inhomogeneousRIGMeasure_map_comap (P₁ P₂ : Measure ℝ)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] {n m : ℕ} (σ : Equiv.Perm (Fin n)) :
    (inhomogeneousRIGMeasure P₁ P₂ n m).map (SimpleGraph.comap σ.symm) =
      inhomogeneousRIGMeasure P₁ P₂ n m := by
  let φY : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) σ
  let eU : Fin m × Fin n ≃ Fin m × Fin n := Equiv.prodCongr (Equiv.refl (Fin m)) σ
  let φU : (Fin m × Fin n → ℝ) ≃ᵐ (Fin m × Fin n → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eU
  let φ : ((Fin m → ℝ) × (Fin n → ℝ) × (Fin m × Fin n → ℝ)) ≃ᵐ
      ((Fin m → ℝ) × (Fin n → ℝ) × (Fin m × Fin n → ℝ)) :=
    (MeasurableEquiv.refl _).prodCongr (φY.prodCongr φU)
  have hmp : MeasurePreserving φ
      (inhomogeneousThresholdProdMeasure P₁ P₂ n m)
      (inhomogeneousThresholdProdMeasure P₁ P₂ n m) := by
    rw [inhomogeneousThresholdProdMeasure_def]
    refine (MeasurePreserving.id _).prod ?_
    refine (measurePreserving_piCongrLeft (fun _ : Fin n ↦ P₂) σ).prod ?_
    exact measurePreserving_piCongrLeft
      (fun _ : Fin m × Fin n ↦ TauCeti.Probability.uniformMeasure 0 1) eU
  have hcomm :
      SimpleGraph.comap σ.symm ∘ SimpleGraph.inhomogeneousBipartiteToSimpleGraph ∘
          (fun z ↦ inhomogeneousThresholdBipartite z.1 z.2.1 (Function.curry z.2.2)) =
        SimpleGraph.inhomogeneousBipartiteToSimpleGraph ∘
          (fun z ↦ inhomogeneousThresholdBipartite z.1 z.2.1 (Function.curry z.2.2)) ∘ φ := by
    ext z u v
    simp only [Function.comp_apply, SimpleGraph.comap_adj,
      SimpleGraph.inhomogeneousBipartiteToSimpleGraph_adj, σ.symm.injective.ne_iff]
    refine and_congr_right fun _ ↦ exists_congr fun i ↦ ?_
    have hY_apply (j : Fin n) : φY z.2.1 j = z.2.1 (σ.symm j) := by
      have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ ℝ) σ z.2.1 (σ.symm j)
      simpa [φY] using h
    have hU_apply (i' : Fin m) (j : Fin n) :
        φU z.2.2 (i', j) = z.2.2 (i', σ.symm j) := by
      have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ ℝ) eU z.2.2 (eU.symm (i', j))
      simpa [φU, eU] using h
    have hφ1 : (φ z).1 = z.1 := rfl
    have hφY : (φ z).2.1 = φY z.2.1 := rfl
    have hφU : (φ z).2.2 = φU z.2.2 := rfl
    rw [hφ1, hφY, hφU]
    simp only [inhomogeneousThresholdBipartite_apply, Function.curry_apply, hY_apply, hU_apply]
    exact Iff.rfl
  rw [inhomogeneousRIGMeasure_def, inhomogeneousRIGBipartiteMeasure_def]
  rw [Measure.map_map (SimpleGraph.measurable_comap σ.symm)
    SimpleGraph.measurable_inhomogeneousBipartiteToSimpleGraph]
  rw [Measure.map_map
    ((SimpleGraph.measurable_comap σ.symm).comp
      SimpleGraph.measurable_inhomogeneousBipartiteToSimpleGraph)
    (measurable_inhomogeneousThresholdBipartite n m)]
  rw [Function.comp_assoc (SimpleGraph.comap σ.symm), hcomm,
    ← Function.comp_assoc SimpleGraph.inhomogeneousBipartiteToSimpleGraph,
    ← Measure.map_map
      (SimpleGraph.measurable_inhomogeneousBipartiteToSimpleGraph.comp
        (measurable_inhomogeneousThresholdBipartite n m))
      φ.measurable,
    hmp.map_eq]
  rw [Measure.map_map SimpleGraph.measurable_inhomogeneousBipartiteToSimpleGraph
    (measurable_inhomogeneousThresholdBipartite n m)]

/-- Vertex symmetry: every vertex `v : Fin n` has the same degree distribution under
`inhomogeneousRIGMeasure P₁ P₂ n m`. -/
theorem inhomogeneousRIGDegreeLaw_eq (P₁ P₂ : Measure ℝ)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] {n m : ℕ} (v₁ v₂ : Fin n) :
    inhomogeneousRIGDegreeLaw P₁ P₂ n m v₁ = inhomogeneousRIGDegreeLaw P₁ P₂ n m v₂ := by
  let σ : Equiv.Perm (Fin n) := Equiv.swap v₁ v₂
  rw [inhomogeneousRIGDegreeLaw_eq_map_ncard, inhomogeneousRIGDegreeLaw_eq_map_ncard]
  nth_rw 2 [← inhomogeneousRIGMeasure_map_comap P₁ P₂ σ]
  rw [Measure.map_map (measurable_of_finite _) (SimpleGraph.measurable_comap σ.symm)]
  congr 1 with G
  dsimp only [Function.comp_apply]
  have hset : (G.comap σ.symm).neighborSet v₂ = σ '' G.neighborSet v₁ := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, SimpleGraph.comap_adj, Set.mem_image]
    constructor
    · intro hadj
      refine ⟨σ.symm w, ?_, σ.apply_symm_apply w⟩
      simpa [σ, Equiv.swap_apply_right] using hadj
    · rintro ⟨x, hx, rfl⟩
      simpa [σ, Equiv.swap_apply_right] using hx
  rw [hset, Set.ncard_image_of_injective _ σ.injective]

/-! ### 4. Threshold sampling predicate `IsInhomogeneousRIGThreshold` and edge bounds -/

/-- A probability space `(Ω, P)` supporting i.i.d. nonnegative feature weights `X : ℕ → Ω → ℝ`,
i.i.d. nonnegative vertex weights `Y : ℕ → Ω → ℝ`, and i.i.d. standard uniform edge thresholds
`U : ℕ × ℕ → Ω → ℝ`, jointly mutually independent. -/
def IsInhomogeneousRIGThreshold {Ω : Type*} [MeasurableSpace Ω]
    (X Y : ℕ → Ω → ℝ) (U : ℕ × ℕ → Ω → ℝ) (P : Measure Ω) : Prop :=
  IsProbabilityMeasure P ∧
    (∀ i, Measurable (X i)) ∧
    (∀ j, Measurable (Y j)) ∧
    (∀ e, Measurable (U e)) ∧
    (∀ i ω, 0 ≤ X i ω) ∧
    (∀ j ω, 0 ≤ Y j ω) ∧
    (∀ i, IdentDistrib (X i) (X 0) P P) ∧
    (∀ j, IdentDistrib (Y j) (Y 0) P P) ∧
    (∀ e, HasLaw (U e) (TauCeti.Probability.uniformMeasure 0 1) P) ∧
    iIndepFun (Sum.elim (Sum.elim X Y) U) P

/-- Definitional unfolding of `ProbabilityTheory.IsInhomogeneousRIGThreshold`. -/
theorem isInhomogeneousRIGThreshold_def {Ω : Type*} [MeasurableSpace Ω]
    (X Y : ℕ → Ω → ℝ) (U : ℕ × ℕ → Ω → ℝ) (P : Measure Ω) :
    IsInhomogeneousRIGThreshold X Y U P =
      (IsProbabilityMeasure P ∧
        (∀ i, Measurable (X i)) ∧
        (∀ j, Measurable (Y j)) ∧
        (∀ e, Measurable (U e)) ∧
        (∀ i ω, 0 ≤ X i ω) ∧
        (∀ j ω, 0 ≤ Y j ω) ∧
        (∀ i, IdentDistrib (X i) (X 0) P P) ∧
        (∀ j, IdentDistrib (Y j) (Y 0) P P) ∧
        (∀ e, HasLaw (U e) (TauCeti.Probability.uniformMeasure 0 1) P) ∧
        iIndepFun (Sum.elim (Sum.elim X Y) U) P) := rfl

/-- Characterization of `ProbabilityTheory.IsInhomogeneousRIGThreshold`. -/
theorem isInhomogeneousRIGThreshold_iff {Ω : Type*} [MeasurableSpace Ω]
    (X Y : ℕ → Ω → ℝ) (U : ℕ × ℕ → Ω → ℝ) (P : Measure Ω) :
    IsInhomogeneousRIGThreshold X Y U P ↔
      (IsProbabilityMeasure P ∧
        (∀ i, Measurable (X i)) ∧
        (∀ j, Measurable (Y j)) ∧
        (∀ e, Measurable (U e)) ∧
        (∀ i ω, 0 ≤ X i ω) ∧
        (∀ j ω, 0 ≤ Y j ω) ∧
        (∀ i, IdentDistrib (X i) (X 0) P P) ∧
        (∀ j, IdentDistrib (Y j) (Y 0) P P) ∧
        (∀ e, HasLaw (U e) (TauCeti.Probability.uniformMeasure 0 1) P) ∧
        iIndepFun (Sum.elim (Sum.elim X Y) U) P) := Iff.rfl

namespace IsInhomogeneousRIGThreshold

variable {Ω : Type*} [MeasurableSpace Ω] {X Y : ℕ → Ω → ℝ} {U : ℕ × ℕ → Ω → ℝ} {P : Measure Ω}

theorem isProbabilityMeasure (h : IsInhomogeneousRIGThreshold X Y U P) :
    IsProbabilityMeasure P := h.1

theorem measurable_X (h : IsInhomogeneousRIGThreshold X Y U P) (i : ℕ) :
    Measurable (X i) := h.2.1 i

theorem measurable_Y (h : IsInhomogeneousRIGThreshold X Y U P) (j : ℕ) :
    Measurable (Y j) := h.2.2.1 j

theorem measurable_U (h : IsInhomogeneousRIGThreshold X Y U P) (e : ℕ × ℕ) :
    Measurable (U e) := h.2.2.2.1 e

theorem nonneg_X (h : IsInhomogeneousRIGThreshold X Y U P) (i : ℕ) (ω : Ω) :
    0 ≤ X i ω := h.2.2.2.2.1 i ω

theorem nonneg_Y (h : IsInhomogeneousRIGThreshold X Y U P) (j : ℕ) (ω : Ω) :
    0 ≤ Y j ω := h.2.2.2.2.2.1 j ω

theorem identDistrib_X (h : IsInhomogeneousRIGThreshold X Y U P) (i : ℕ) :
    IdentDistrib (X i) (X 0) P P := h.2.2.2.2.2.2.1 i

theorem identDistrib_Y (h : IsInhomogeneousRIGThreshold X Y U P) (j : ℕ) :
    IdentDistrib (Y j) (Y 0) P P := h.2.2.2.2.2.2.2.1 j

theorem hasLaw_U (h : IsInhomogeneousRIGThreshold X Y U P) (e : ℕ × ℕ) :
    HasLaw (U e) (TauCeti.Probability.uniformMeasure 0 1) P := h.2.2.2.2.2.2.2.2.1 e

/-- Almost surely `U e ω ∈ Set.Ioc 0 1`. -/
theorem ae_mem_Ioc_U (h : IsInhomogeneousRIGThreshold X Y U P) (e : ℕ × ℕ) :
    ∀ᵐ ω ∂P, U e ω ∈ Set.Ioc (0 : ℝ) 1 := by
  have hae : ∀ᵐ x ∂P.map (U e), x ∈ Set.Ioc (0 : ℝ) 1 := by
    rw [(h.hasLaw_U e).map_eq]
    exact TauCeti.Probability.ae_mem_Ioc_uniformMeasure
  exact (ae_map_iff (h.measurable_U e).aemeasurable measurableSet_Ioc).mp hae

/-- Almost surely `0 < U e ω`. -/
theorem ae_pos_U (h : IsInhomogeneousRIGThreshold X Y U P) (e : ℕ × ℕ) :
    ∀ᵐ ω ∂P, 0 < U e ω :=
  (h.ae_mem_Ioc_U e).mono fun _ hω ↦ hω.1

/-- Almost surely `0 ≤ U e ω`. -/
theorem ae_nonneg_U (h : IsInhomogeneousRIGThreshold X Y U P) (e : ℕ × ℕ) :
    ∀ᵐ ω ∂P, 0 ≤ U e ω :=
  (h.ae_pos_U e).mono fun _ hω ↦ hω.le

theorem iIndepFun (h : IsInhomogeneousRIGThreshold X Y U P) :
    ProbabilityTheory.iIndepFun (Sum.elim (Sum.elim X Y) U) P := h.2.2.2.2.2.2.2.2.2

theorem hasLaw_X (h : IsInhomogeneousRIGThreshold X Y U P) (i : ℕ) :
    HasLaw (X i) (P.map (X 0)) P :=
  ⟨(h.measurable_X i).aemeasurable, (h.identDistrib_X i).map_eq⟩

theorem hasLaw_Y (h : IsInhomogeneousRIGThreshold X Y U P) (j : ℕ) :
    HasLaw (Y j) (P.map (Y 0)) P :=
  ⟨(h.measurable_Y j).aemeasurable, (h.identDistrib_Y j).map_eq⟩

theorem isProbabilityMeasure_map_X0 (h : IsInhomogeneousRIGThreshold X Y U P) :
    IsProbabilityMeasure (P.map (X 0)) := by
  have hP := h.isProbabilityMeasure
  infer_instance

theorem isProbabilityMeasure_map_Y0 (h : IsInhomogeneousRIGThreshold X Y U P) :
    IsProbabilityMeasure (P.map (Y 0)) := by
  have hP := h.isProbabilityMeasure
  infer_instance

theorem indepFun_X_Y (h : IsInhomogeneousRIGThreshold X Y U P) (i j : ℕ) :
    X i ⟂ᵢ[P] Y j :=
  h.iIndepFun.indepFun (i := Sum.inl (Sum.inl i)) (j := Sum.inl (Sum.inr j)) (by simp)

/-- Joint finite-dimensional product law of
`(X_0..X_{m-1}, (Y_0..Y_{n-1}, U_{(0,0)}..U_{(m-1,n-1)}))` under `IsInhomogeneousRIGThreshold`. -/
theorem hasLaw_prod (h : IsInhomogeneousRIGThreshold X Y U P) (n m : ℕ) :
    HasLaw
      (fun ω ↦ (fun i : Fin m ↦ X i ω, fun j : Fin n ↦ Y j ω,
        fun p : Fin m × Fin n ↦ U (p.1, p.2) ω))
      (inhomogeneousThresholdProdMeasure (P.map (X 0)) (P.map (Y 0)) n m) P := by
  have hP := h.isProbabilityMeasure
  have hind_X : ProbabilityTheory.iIndepFun (fun i : Fin m ↦ fun ω ↦ X i ω) P :=
    h.iIndepFun.precomp (g := fun i : Fin m ↦ Sum.inl (Sum.inl i.1))
      fun _ _ hEq ↦ Fin.ext (Sum.inl.inj (Sum.inl.inj hEq))
  have hind_Y : ProbabilityTheory.iIndepFun (fun j : Fin n ↦ fun ω ↦ Y j ω) P :=
    h.iIndepFun.precomp (g := fun j : Fin n ↦ Sum.inl (Sum.inr j.1))
      fun _ _ hEq ↦ Fin.ext (Sum.inr.inj (Sum.inl.inj hEq))
  have hind_U : ProbabilityTheory.iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ U (p.1, p.2) ω) P :=
    h.iIndepFun.precomp (g := fun p : Fin m × Fin n ↦ Sum.inr (p.1.1, p.2.1))
      fun _ _ hEq ↦ Prod.ext (Fin.ext (Prod.mk.inj (Sum.inr.inj hEq)).1)
        (Fin.ext (Prod.mk.inj (Sum.inr.inj hEq)).2)
  have hlaw_X : HasLaw (fun ω (i : Fin m) ↦ X i ω) (Measure.pi fun _ : Fin m ↦ P.map (X 0)) P :=
    hind_X.hasLaw_pi fun i ↦ h.hasLaw_X i
  have hlaw_Y : HasLaw (fun ω (j : Fin n) ↦ Y j ω) (Measure.pi fun _ : Fin n ↦ P.map (Y 0)) P :=
    hind_Y.hasLaw_pi fun j ↦ h.hasLaw_Y j
  have hlaw_U : HasLaw (fun ω (p : Fin m × Fin n) ↦ U (p.1, p.2) ω)
      (Measure.pi fun _ : Fin m × Fin n ↦ TauCeti.Probability.uniformMeasure 0 1) P :=
    hind_U.hasLaw_pi fun p ↦ h.hasLaw_U (p.1, p.2)
  have hsplit_all : IndepFun (fun ω (z : ℕ ⊕ ℕ) ↦ Sum.elim X Y z ω)
      (fun ω (e : ℕ × ℕ) ↦ U e ω) P :=
    h.iIndepFun.indepFun_fun_sumElim (Sum.rec h.measurable_X h.measurable_Y) h.measurable_U
  have hind_finYU : IndepFun (fun ω (j : Fin n) ↦ Y j ω)
      (fun ω (p : Fin m × Fin n) ↦ U (p.1, p.2) ω) P :=
    hsplit_all.comp (Measurable.of_eval fun (j : Fin n) ↦ measurable_pi_apply (Sum.inr j.1))
      (Measurable.of_eval fun (p : Fin m × Fin n) ↦ measurable_pi_apply (p.1.1, p.2.1))
  have hlaw_YU : HasLaw (fun ω ↦ (fun j : Fin n ↦ Y j ω, fun p : Fin m × Fin n ↦ U (p.1, p.2) ω))
      ((Measure.pi fun _ : Fin n ↦ P.map (Y 0)).prod
        (Measure.pi fun _ : Fin m × Fin n ↦ TauCeti.Probability.uniformMeasure 0 1)) P :=
    hind_finYU.hasLaw_prod hlaw_Y hlaw_U
  have hsplit_X_YU : IndepFun (fun ω (i : ℕ) ↦ X i ω)
      (fun ω (z : ℕ ⊕ (ℕ × ℕ)) ↦ Sum.elim Y U z ω) P := by
    let e : ℕ ⊕ (ℕ ⊕ (ℕ × ℕ)) → (ℕ ⊕ ℕ) ⊕ (ℕ × ℕ) :=
      Sum.elim (fun i ↦ Sum.inl (Sum.inl i))
        (Sum.elim (fun j ↦ Sum.inl (Sum.inr j)) Sum.inr)
    have he : Function.Injective e := by
      rintro (i₁ | (j₁ | e₁)) (i₂ | (j₂ | e₂)) hEq
      · exact congrArg Sum.inl (Sum.inl.inj (Sum.inl.inj hEq))
      · exact (Sum.inl_ne_inr (Sum.inl.inj hEq)).elim
      · exact (Sum.inl_ne_inr hEq).elim
      · exact (Sum.inr_ne_inl (Sum.inl.inj hEq)).elim
      · exact congrArg (Sum.inr ∘ Sum.inl) (Sum.inr.inj (Sum.inl.inj hEq))
      · exact (Sum.inl_ne_inr hEq).elim
      · exact (Sum.inr_ne_inl hEq).elim
      · exact (Sum.inr_ne_inl hEq).elim
      · exact congrArg (Sum.inr ∘ Sum.inr) (Sum.inr.inj hEq)
    have hind_assoc : ProbabilityTheory.iIndepFun (Sum.elim X (Sum.elim Y U)) P := by
      have hpre := h.iIndepFun.precomp he
      convert hpre using 1
      ext k ω
      rcases k with i | (j | p) <;> rfl
    exact hind_assoc.indepFun_fun_sumElim h.measurable_X (Sum.rec h.measurable_Y h.measurable_U)
  have hind_finX_YU : IndepFun (fun ω (i : Fin m) ↦ X i ω)
      (fun ω ↦ (fun j : Fin n ↦ Y j ω, fun p : Fin m × Fin n ↦ U (p.1, p.2) ω)) P :=
    hsplit_X_YU.comp (Measurable.of_eval fun (i : Fin m) ↦ measurable_pi_apply i.1)
      ((Measurable.of_eval fun (j : Fin n) ↦ measurable_pi_apply (Sum.inl j.1)).prodMk
        (Measurable.of_eval fun (p : Fin m × Fin n) ↦ measurable_pi_apply (Sum.inr (p.1.1, p.2.1))))
  have hres := hind_finX_YU.hasLaw_prod hlaw_X hlaw_YU
  rwa [← inhomogeneousThresholdProdMeasure_def] at hres

end IsInhomogeneousRIGThreshold

/-- Induced bipartite threshold matrix on `Fin m × Fin n` at sample `ω`. -/
noncomputable def inhomogeneousBipartiteGraph {Ω : Type*} (X Y : ℕ → Ω → ℝ)
    (U : ℕ × ℕ → Ω → ℝ) (n m : ℕ) (ω : Ω) : Fin m → Fin n → Bool :=
  inhomogeneousThresholdBipartite (fun i : Fin m ↦ X i ω) (fun j : Fin n ↦ Y j ω)
    (fun i j ↦ U (i, j) ω)

/-- Definitional unfolding of `ProbabilityTheory.inhomogeneousBipartiteGraph`. -/
theorem inhomogeneousBipartiteGraph_def {Ω : Type*} (X Y : ℕ → Ω → ℝ)
    (U : ℕ × ℕ → Ω → ℝ) (n m : ℕ) (ω : Ω) :
    inhomogeneousBipartiteGraph X Y U n m ω =
      inhomogeneousThresholdBipartite (fun i : Fin m ↦ X i ω) (fun j : Fin n ↦ Y j ω)
        (fun i j ↦ U (i, j) ω) := rfl

/-- Measurability of the induced bipartite graph map. -/
@[fun_prop]
theorem measurable_inhomogeneousBipartiteGraph {Ω : Type*} [MeasurableSpace Ω]
    {X Y : ℕ → Ω → ℝ} {U : ℕ × ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ j, Measurable (Y j))
    (hU : ∀ e, Measurable (U e)) (n m : ℕ) :
    Measurable (inhomogeneousBipartiteGraph X Y U n m) := by
  have hcomp : inhomogeneousBipartiteGraph X Y U n m =
      (fun z : (Fin m → ℝ) × (Fin n → ℝ) × (Fin m × Fin n → ℝ) ↦
        inhomogeneousThresholdBipartite z.1 z.2.1 (Function.curry z.2.2)) ∘
      (fun ω ↦ (fun i : Fin m ↦ X i ω, fun j : Fin n ↦ Y j ω,
        fun p : Fin m × Fin n ↦ U (p.1, p.2) ω)) := rfl
  rw [hcomp]
  exact (measurable_inhomogeneousThresholdBipartite n m).comp
    ((Measurable.of_eval fun (i : Fin m) ↦ hX i.1).prodMk
      ((Measurable.of_eval fun (j : Fin n) ↦ hY j.1).prodMk
        (Measurable.of_eval fun (p : Fin m × Fin n) ↦ hU (p.1.1, p.2.1))))

/-- Induced inhomogeneous random intersection graph on `SimpleGraph (Fin n)` at sample `ω`. -/
noncomputable def inhomogeneousRIGGraph {Ω : Type*} (X Y : ℕ → Ω → ℝ)
    (U : ℕ × ℕ → Ω → ℝ) (n m : ℕ) (ω : Ω) : SimpleGraph (Fin n) :=
  SimpleGraph.inhomogeneousBipartiteToSimpleGraph (inhomogeneousBipartiteGraph X Y U n m ω)

/-- Definitional unfolding of `ProbabilityTheory.inhomogeneousRIGGraph`. -/
theorem inhomogeneousRIGGraph_def {Ω : Type*} (X Y : ℕ → Ω → ℝ)
    (U : ℕ × ℕ → Ω → ℝ) (n m : ℕ) (ω : Ω) :
    inhomogeneousRIGGraph X Y U n m ω =
      SimpleGraph.inhomogeneousBipartiteToSimpleGraph
        (inhomogeneousBipartiteGraph X Y U n m ω) := rfl

/-- Measurability of the induced random intersection graph map. -/
@[fun_prop]
theorem measurable_inhomogeneousRIGGraph {Ω : Type*} [MeasurableSpace Ω]
    {X Y : ℕ → Ω → ℝ} {U : ℕ × ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ j, Measurable (Y j))
    (hU : ∀ e, Measurable (U e)) (n m : ℕ) :
    Measurable (inhomogeneousRIGGraph X Y U n m) :=
  SimpleGraph.measurable_inhomogeneousBipartiteToSimpleGraph.comp
    (measurable_inhomogeneousBipartiteGraph hX hY hU n m)

/-- Degree of vertex `v : Fin n` in the induced random intersection graph
`inhomogeneousRIGGraph X Y U n m ω`. -/
noncomputable def inhomogeneousRIGDegree {Ω : Type*} (X Y : ℕ → Ω → ℝ)
    (U : ℕ × ℕ → Ω → ℝ) (n m : ℕ) (v : Fin n) (ω : Ω) : ℕ :=
  ((inhomogeneousRIGGraph X Y U n m ω).neighborSet v).ncard

/-- Definitional unfolding of `ProbabilityTheory.inhomogeneousRIGDegree`. -/
theorem inhomogeneousRIGDegree_def {Ω : Type*} (X Y : ℕ → Ω → ℝ)
    (U : ℕ × ℕ → Ω → ℝ) (n m : ℕ) (v : Fin n) (ω : Ω) :
    inhomogeneousRIGDegree X Y U n m v ω =
      ((inhomogeneousRIGGraph X Y U n m ω).neighborSet v).ncard := rfl

/-- `inhomogeneousRIGDegree` equals `(inhomogeneousRIGGraph X Y U n m ω).degree v` for any
`Fintype` structure on its neighbor set. -/
theorem inhomogeneousRIGDegree_eq_degree {Ω : Type*} (X Y : ℕ → Ω → ℝ)
    (U : ℕ × ℕ → Ω → ℝ) (n m : ℕ) (v : Fin n) (ω : Ω)
    [Fintype ((inhomogeneousRIGGraph X Y U n m ω).neighborSet v)] :
    inhomogeneousRIGDegree X Y U n m v ω =
      (inhomogeneousRIGGraph X Y U n m ω).degree v :=
  SimpleGraph.ncard_neighborSet _ v

/-- `inhomogeneousRIGDegree` equals `#((inhomogeneousRIGGraph X Y U n m ω).neighborFinset v)` for
any `Fintype` structure on its neighbor set. -/
theorem inhomogeneousRIGDegree_eq_card_neighborFinset {Ω : Type*} (X Y : ℕ → Ω → ℝ)
    (U : ℕ × ℕ → Ω → ℝ) (n m : ℕ) (v : Fin n) (ω : Ω)
    [Fintype ((inhomogeneousRIGGraph X Y U n m ω).neighborSet v)] :
    inhomogeneousRIGDegree X Y U n m v ω =
      #((inhomogeneousRIGGraph X Y U n m ω).neighborFinset v) :=
  SimpleGraph.ncard_neighborSet _ v

/-- Measurability of the induced vertex degree map. -/
@[fun_prop]
theorem measurable_inhomogeneousRIGDegree {Ω : Type*} [MeasurableSpace Ω]
    {X Y : ℕ → Ω → ℝ} {U : ℕ × ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ j, Measurable (Y j))
    (hU : ∀ e, Measurable (U e)) (n m : ℕ) (v : Fin n) :
    Measurable (inhomogeneousRIGDegree X Y U n m v) := by
  have hcomp : inhomogeneousRIGDegree X Y U n m v =
      (fun G : SimpleGraph (Fin n) ↦ (G.neighborSet v).ncard) ∘
        inhomogeneousRIGGraph X Y U n m := rfl
  rw [hcomp]
  exact (measurable_of_finite _).comp (measurable_inhomogeneousRIGGraph hX hY hU n m)

namespace IsInhomogeneousRIGThreshold

variable {Ω : Type*} [MeasurableSpace Ω] {X Y : ℕ → Ω → ℝ} {U : ℕ × ℕ → Ω → ℝ} {P : Measure Ω}

/-- Any threshold realization induces the canonical bipartite law
`inhomogeneousRIGBipartiteMeasure (P.map (X 0)) (P.map (Y 0)) n m`. -/
theorem hasLaw_inhomogeneousBipartiteGraph (h : IsInhomogeneousRIGThreshold X Y U P)
    (n m : ℕ) :
    HasLaw (inhomogeneousBipartiteGraph X Y U n m)
      (inhomogeneousRIGBipartiteMeasure (P.map (X 0)) (P.map (Y 0)) n m) P := by
  have hfun : HasLaw
      (fun z : (Fin m → ℝ) × (Fin n → ℝ) × (Fin m × Fin n → ℝ) ↦
        inhomogeneousThresholdBipartite z.1 z.2.1 (Function.curry z.2.2))
      (inhomogeneousRIGBipartiteMeasure (P.map (X 0)) (P.map (Y 0)) n m)
      (inhomogeneousThresholdProdMeasure (P.map (X 0)) (P.map (Y 0)) n m) :=
    ⟨(measurable_inhomogeneousThresholdBipartite n m).aemeasurable, rfl⟩
  exact hfun.comp (h.hasLaw_prod n m)

/-- Any threshold realization induces the canonical random intersection graph law
`inhomogeneousRIGMeasure (P.map (X 0)) (P.map (Y 0)) n m`. -/
theorem hasLaw_inhomogeneousRIGGraph (h : IsInhomogeneousRIGThreshold X Y U P) (n m : ℕ) :
    HasLaw (inhomogeneousRIGGraph X Y U n m)
      (inhomogeneousRIGMeasure (P.map (X 0)) (P.map (Y 0)) n m) P := by
  have hfun : HasLaw (SimpleGraph.inhomogeneousBipartiteToSimpleGraph (n := n) (m := m))
      (inhomogeneousRIGMeasure (P.map (X 0)) (P.map (Y 0)) n m)
      (inhomogeneousRIGBipartiteMeasure (P.map (X 0)) (P.map (Y 0)) n m) :=
    ⟨SimpleGraph.measurable_inhomogeneousBipartiteToSimpleGraph.aemeasurable, rfl⟩
  exact hfun.comp (h.hasLaw_inhomogeneousBipartiteGraph n m)

/-- Any threshold realization induces the canonical vertex degree law
`inhomogeneousRIGDegreeLaw (P.map (X 0)) (P.map (Y 0)) n m v`. -/
theorem hasLaw_inhomogeneousRIGDegree (h : IsInhomogeneousRIGThreshold X Y U P)
    (n m : ℕ) (v : Fin n) :
    HasLaw (inhomogeneousRIGDegree X Y U n m v)
      (inhomogeneousRIGDegreeLaw (P.map (X 0)) (P.map (Y 0)) n m v) P := by
  have hP := h.isProbabilityMeasure
  have hlawG := h.hasLaw_inhomogeneousRIGGraph n m
  have hmap : P.map (inhomogeneousRIGDegree X Y U n m v) =
      inhomogeneousRIGDegreeLaw (P.map (X 0)) (P.map (Y 0)) n m v := by
    have hcomp : inhomogeneousRIGDegree X Y U n m v =
        (fun G : SimpleGraph (Fin n) ↦ (G.neighborSet v).ncard) ∘
          inhomogeneousRIGGraph X Y U n m := rfl
    rw [hcomp, ← Measure.map_map (measurable_of_finite _)
        (measurable_inhomogeneousRIGGraph h.measurable_X h.measurable_Y h.measurable_U n m),
      hlawG.map_eq, inhomogeneousRIGDegreeLaw_eq_map_ncard]
  exact ⟨(measurable_inhomogeneousRIGDegree h.measurable_X h.measurable_Y
    h.measurable_U n m v).aemeasurable, hmap⟩

end IsInhomogeneousRIGThreshold

/-- All vertices `u, v : Fin n` have identically distributed degrees in
`inhomogeneousRIGGraph X Y U n m`. -/
theorem identDistrib_inhomogeneousRIGVertexDegree {Ω : Type*} [MeasurableSpace Ω]
    {X Y : ℕ → Ω → ℝ} {U : ℕ × ℕ → Ω → ℝ} {P : Measure Ω}
    (h : IsInhomogeneousRIGThreshold X Y U P) (n m : ℕ) (u v : Fin n) :
    IdentDistrib (inhomogeneousRIGDegree X Y U n m u)
      (inhomogeneousRIGDegree X Y U n m v) P P := by
  have hX0P := h.isProbabilityMeasure_map_X0
  have hY0P := h.isProbabilityMeasure_map_Y0
  refine (h.hasLaw_inhomogeneousRIGDegree n m u).identDistrib ?_
  rw [inhomogeneousRIGDegreeLaw_eq (P.map (X 0)) (P.map (Y 0)) u v]
  exact h.hasLaw_inhomogeneousRIGDegree n m v

/-- Single-edge probability for a standard uniform threshold against deterministic nonnegative
weights `x, y`. -/
theorem probReal_inhomogeneousThreshold_edge_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U₀ : Ω → ℝ} (hU : HasLaw U₀ (TauCeti.Probability.uniformMeasure 0 1) P)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (n m : ℕ) :
    P.real {ω | U₀ ω < inhomogeneousEdgeProb x y n m} = inhomogeneousEdgeProb x y n m := by
  rw [hU.measureReal_eq measurableSet_Iio]
  exact uniformMeasure_zero_one_real_Iio
    (inhomogeneousEdgeProb_nonneg hx hy) (inhomogeneousEdgeProb_le_one x y n m)

/-- Exact bipartite edge probability expressed as the expectation of `inhomogeneousEdgeProb`. -/
theorem probReal_bipartiteEdge_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    {X Y : ℕ → Ω → ℝ} {U : ℕ × ℕ → Ω → ℝ} {P : Measure Ω}
    (h : IsInhomogeneousRIGThreshold X Y U P) {n m : ℕ} (i : Fin m) (j : Fin n) :
    P.real {ω | inhomogeneousBipartiteGraph X Y U n m ω i j = true} =
      ∫ ω, inhomogeneousEdgeProb (X i ω) (Y j ω) n m ∂P := by
  have hP := h.isProbabilityMeasure
  let Z : Ω → (ℝ × ℝ) × ℝ := fun ω ↦ ((X i ω, Y j ω), U (i, j) ω)
  have hZ_meas : Measurable Z :=
    ((h.measurable_X i).prodMk (h.measurable_Y j)).prodMk (h.measurable_U (i, j))
  have hind : (fun ω ↦ (X i ω, Y j ω)) ⟂ᵢ[P] U (i, j) :=
    h.iIndepFun.indepFun_prodMk (Sum.rec (Sum.rec h.measurable_X h.measurable_Y) h.measurable_U)
      (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr j)) (Sum.inr (i, j))
      (by simp) (by simp)
  let μXY : Measure (ℝ × ℝ) := P.map (fun ω ↦ (X i ω, Y j ω))
  let μU : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  have hμXY : IsProbabilityMeasure μXY := inferInstance
  have hZ_map : P.map Z = μXY.prod μU := by
    rw [hind.map_prod_eq_prod_map_map
      ((h.measurable_X i).prodMk (h.measurable_Y j)).aemeasurable
      (h.measurable_U (i, j)).aemeasurable,
      (h.hasLaw_U (i, j)).map_eq]
  let S : Set ((ℝ × ℝ) × ℝ) := {z | z.2 < inhomogeneousEdgeProb z.1.1 z.1.2 n m}
  have hS : MeasurableSet S :=
    measurableSet_lt measurable_snd ((measurable_inhomogeneousEdgeProb n m).comp measurable_fst)
  have hpre : {ω | inhomogeneousBipartiteGraph X Y U n m ω i j = true} = Z ⁻¹' S := by
    ext ω
    simp [S, Z, inhomogeneousBipartiteGraph_def, inhomogeneousThresholdBipartite_apply]
  have hint_S : Integrable (S.indicator (1 : (ℝ × ℝ) × ℝ → ℝ)) (μXY.prod μU) :=
    (integrable_const (1 : ℝ)).indicator hS
  have h_ae : ∀ᵐ p ∂μXY, 0 ≤ p.1 ∧ 0 ≤ p.2 := by
    have hset_nonneg : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} :=
      (measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le measurable_const measurable_snd)
    exact (ae_map_iff ((h.measurable_X i).prodMk (h.measurable_Y j)).aemeasurable hset_nonneg).2
      (Filter.Eventually.of_forall fun ω ↦ ⟨h.nonneg_X i ω, h.nonneg_Y j ω⟩)
  calc
    P.real {ω | inhomogeneousBipartiteGraph X Y U n m ω i j = true}
        = P.real (Z ⁻¹' S) := by rw [hpre]
    _ = (μXY.prod μU).real S := by
        rw [← map_measureReal_apply hZ_meas hS, hZ_map]
    _ = ∫ z, S.indicator (1 : (ℝ × ℝ) × ℝ → ℝ) z ∂(μXY.prod μU) := by
        rw [integral_indicator_one hS]
    _ = ∫ p : ℝ × ℝ, (∫ u : ℝ, S.indicator (1 : (ℝ × ℝ) × ℝ → ℝ) (p, u) ∂μU) ∂μXY :=
        integral_prod _ hint_S
    _ = ∫ p : ℝ × ℝ, inhomogeneousEdgeProb p.1 p.2 n m ∂μXY := by
        refine integral_congr_ae (h_ae.mono fun p ⟨hp1, hp2⟩ ↦ ?_)
        dsimp only
        have hind_p : (fun u : ℝ ↦ S.indicator (1 : (ℝ × ℝ) × ℝ → ℝ) (p, u)) =
            (Set.Iio (inhomogeneousEdgeProb p.1 p.2 n m)).indicator (1 : ℝ → ℝ) := by
          ext u
          simp [S, Set.indicator_apply]
        rw [hind_p, integral_indicator_one measurableSet_Iio]
        exact uniformMeasure_zero_one_real_Iio
          (inhomogeneousEdgeProb_nonneg hp1 hp2) (inhomogeneousEdgeProb_le_one p.1 p.2 n m)
    _ = ∫ ω, inhomogeneousEdgeProb (X i ω) (Y j ω) n m ∂P := by
        rw [← integral_map ((h.measurable_X i).prodMk (h.measurable_Y j)).aemeasurable
          (measurable_inhomogeneousEdgeProb n m).aestronglyMeasurable]

/-- Product-measure form of `probReal_bipartiteEdge_eq_integral` depending only on the marginal
laws of `X 0` and `Y 0`. -/
theorem probReal_bipartiteEdge_eq_integral_prod {Ω : Type*} [MeasurableSpace Ω]
    {X Y : ℕ → Ω → ℝ} {U : ℕ × ℕ → Ω → ℝ} {P : Measure Ω}
    (h : IsInhomogeneousRIGThreshold X Y U P) {n m : ℕ} (i : Fin m) (j : Fin n) :
    P.real {ω | inhomogeneousBipartiteGraph X Y U n m ω i j = true} =
      ∫ p : ℝ × ℝ, inhomogeneousEdgeProb p.1 p.2 n m ∂((P.map (X 0)).prod (P.map (Y 0))) := by
  have hP := h.isProbabilityMeasure
  rw [probReal_bipartiteEdge_eq_integral h i j]
  have hind : X i ⟂ᵢ[P] Y j := h.indepFun_X_Y i j
  have hmap : P.map (fun ω ↦ (X i ω, Y j ω)) = (P.map (X 0)).prod (P.map (Y 0)) := by
    rw [hind.map_prod_eq_prod_map_map (h.measurable_X i).aemeasurable
      (h.measurable_Y j).aemeasurable, (h.hasLaw_X i).map_eq, (h.hasLaw_Y j).map_eq]
  rw [← hmap, integral_map ((h.measurable_X i).prodMk (h.measurable_Y j)).aemeasurable
    (measurable_inhomogeneousEdgeProb n m).aestronglyMeasurable]

/-- Markov / product-moment upper bound on the bipartite edge probability when `X 0` and `Y 0`
are integrable. -/
theorem probReal_bipartiteEdge_le {Ω : Type*} [MeasurableSpace Ω]
    {X Y : ℕ → Ω → ℝ} {U : ℕ × ℕ → Ω → ℝ} {P : Measure Ω}
    (h : IsInhomogeneousRIGThreshold X Y U P) (hX : Integrable (X 0) P)
    (hY : Integrable (Y 0) P) {n m : ℕ} (i : Fin m) (j : Fin n) :
    P.real {ω | inhomogeneousBipartiteGraph X Y U n m ω i j = true} ≤
      (∫ ω, X 0 ω ∂P) * (∫ ω, Y 0 ω ∂P) / Real.sqrt ((n : ℝ) * (m : ℝ)) := by
  have hP := h.isProbabilityMeasure
  have hXi : Integrable (X i) P := (h.identDistrib_X i).symm.integrable_snd hX
  have hYj : Integrable (Y j) P := (h.identDistrib_Y j).symm.integrable_snd hY
  have hint_edge : Integrable (fun ω ↦ inhomogeneousEdgeProb (X i ω) (Y j ω) n m) P := by
    refine Integrable.of_mem_Icc 0 1 ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)
    · exact ((measurable_inhomogeneousEdgeProb n m).comp
        ((h.measurable_X i).prodMk (h.measurable_Y j))).aemeasurable
    · exact ⟨inhomogeneousEdgeProb_nonneg (h.nonneg_X i ω) (h.nonneg_Y j ω),
        inhomogeneousEdgeProb_le_one (X i ω) (Y j ω) n m⟩
  have hint_prod : Integrable (fun ω ↦ X i ω * Y j ω / Real.sqrt ((n : ℝ) * (m : ℝ))) P :=
    ((h.indepFun_X_Y i j).integrable_mul hXi hYj).div_const _
  rw [probReal_bipartiteEdge_eq_integral h i j]
  refine (integral_mono hint_edge hint_prod fun ω ↦
    inhomogeneousEdgeProb_le_mul_div_sqrt (X i ω) (Y j ω) n m).trans_eq ?_
  rw [integral_div, (h.indepFun_X_Y i j).integral_fun_mul_eq_mul_integral
      hXi.aestronglyMeasurable hYj.aestronglyMeasurable,
    (h.identDistrib_X i).integral_eq, (h.identDistrib_Y j).integral_eq]

/-! ### 5. Coupled upper-weight truncations -/

/-- Upper-truncated feature weight `X i ω` keeping values `≤ M` and zeroing larger values. -/
noncomputable def truncUpperX {Ω : Type*} (X : ℕ → Ω → ℝ) (M : ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  if X i ω ≤ M then X i ω else 0

/-- Upper tail of feature weight `X i ω` keeping values `> M` and zeroing values `≤ M`. -/
noncomputable def tailUpperX {Ω : Type*} (X : ℕ → Ω → ℝ) (M : ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  if M < X i ω then X i ω else 0

/-- Definitional unfolding of `ProbabilityTheory.truncUpperX`. -/
theorem truncUpperX_def {Ω : Type*} (X : ℕ → Ω → ℝ) (M : ℝ) (i : ℕ) (ω : Ω) :
    truncUpperX X M i ω = if X i ω ≤ M then X i ω else 0 := rfl

/-- Definitional unfolding of `ProbabilityTheory.tailUpperX`. -/
theorem tailUpperX_def {Ω : Type*} (X : ℕ → Ω → ℝ) (M : ℝ) (i : ℕ) (ω : Ω) :
    tailUpperX X M i ω = if M < X i ω then X i ω else 0 := rfl

@[simp]
theorem truncUpperX_of_le {Ω : Type*} {X : ℕ → Ω → ℝ} {M : ℝ} {i : ℕ} {ω : Ω}
    (h : X i ω ≤ M) : truncUpperX X M i ω = X i ω := by
  simp [truncUpperX_def, h]

@[simp]
theorem truncUpperX_of_lt {Ω : Type*} {X : ℕ → Ω → ℝ} {M : ℝ} {i : ℕ} {ω : Ω}
    (h : M < X i ω) : truncUpperX X M i ω = 0 := by
  simp [truncUpperX_def, h.not_ge]

@[simp]
theorem tailUpperX_of_lt {Ω : Type*} {X : ℕ → Ω → ℝ} {M : ℝ} {i : ℕ} {ω : Ω}
    (h : M < X i ω) : tailUpperX X M i ω = X i ω := by
  simp [tailUpperX_def, h]

@[simp]
theorem tailUpperX_of_le {Ω : Type*} {X : ℕ → Ω → ℝ} {M : ℝ} {i : ℕ} {ω : Ω}
    (h : X i ω ≤ M) : tailUpperX X M i ω = 0 := by
  simp [tailUpperX_def, h.not_gt]

/-- Pointwise decomposition `X_i = \hat X_i + \check X_i`. -/
@[simp]
theorem truncUpperX_add_tailUpperX {Ω : Type*} (X : ℕ → Ω → ℝ) (M : ℝ) (i : ℕ) (ω : Ω) :
    truncUpperX X M i ω + tailUpperX X M i ω = X i ω := by
  rcases le_or_gt (X i ω) M with h | h <;> simp [h]

theorem truncUpperX_nonneg {Ω : Type*} {X : ℕ → Ω → ℝ} {M : ℝ} {i : ℕ} {ω : Ω}
    (hX : 0 ≤ X i ω) : 0 ≤ truncUpperX X M i ω := by
  rcases le_or_gt (X i ω) M with h | h <;> simp [h, hX]

theorem tailUpperX_nonneg {Ω : Type*} {X : ℕ → Ω → ℝ} {M : ℝ} {i : ℕ} {ω : Ω}
    (hX : 0 ≤ X i ω) : 0 ≤ tailUpperX X M i ω := by
  rcases le_or_gt (X i ω) M with h | h <;> simp [h, hX]

theorem truncUpperX_le {Ω : Type*} (X : ℕ → Ω → ℝ) {M : ℝ} (hM : 0 ≤ M) (i : ℕ) (ω : Ω) :
    truncUpperX X M i ω ≤ M := by
  rcases le_or_gt (X i ω) M with h | h <;> simp [h, hM]

theorem truncUpperX_le_self {Ω : Type*} {X : ℕ → Ω → ℝ} (M : ℝ) {i : ℕ} {ω : Ω}
    (hX : 0 ≤ X i ω) : truncUpperX X M i ω ≤ X i ω := by
  rcases le_or_gt (X i ω) M with h | h <;> simp [h, hX]

theorem tailUpperX_le_self {Ω : Type*} {X : ℕ → Ω → ℝ} (M : ℝ) {i : ℕ} {ω : Ω}
    (hX : 0 ≤ X i ω) : tailUpperX X M i ω ≤ X i ω := by
  rcases le_or_gt (X i ω) M with h | h <;> simp [h, hX]

theorem norm_truncUpperX_le_max {Ω : Type*} {X : ℕ → Ω → ℝ} (M : ℝ) {i : ℕ} {ω : Ω}
    (hX : 0 ≤ X i ω) : ‖truncUpperX X M i ω‖ ≤ max M 0 := by
  rw [Real.norm_of_nonneg (truncUpperX_nonneg hX)]
  rcases le_or_gt (X i ω) M with h | h <;> simp [h]

theorem norm_truncUpperX_le {Ω : Type*} {X : ℕ → Ω → ℝ} {M : ℝ} (hM : 0 ≤ M) {i : ℕ} {ω : Ω}
    (hX : 0 ≤ X i ω) : ‖truncUpperX X M i ω‖ ≤ M := by
  simpa [max_eq_left hM] using norm_truncUpperX_le_max M hX

@[fun_prop]
theorem measurable_truncUpperX {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {i : ℕ}
    (hX : Measurable (X i)) (M : ℝ) : Measurable (truncUpperX X M i) :=
  hX.ite (hX measurableSet_Iic) measurable_const

@[fun_prop]
theorem measurable_tailUpperX {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {i : ℕ}
    (hX : Measurable (X i)) (M : ℝ) : Measurable (tailUpperX X M i) :=
  hX.ite (hX measurableSet_Ioi) measurable_const

/-- Under any finite measure, `truncUpperX X M i` is integrable whenever `X i` is measurable
and nonnegative. -/
theorem integrable_truncUpperX {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} {i : ℕ} (hXm : Measurable (X i))
    (hX0 : ∀ ω, 0 ≤ X i ω) (M : ℝ) :
    Integrable (truncUpperX X M i) P :=
  Integrable.of_bound (measurable_truncUpperX hXm M).aestronglyMeasurable (max M 0)
    (Filter.Eventually.of_forall fun ω ↦ norm_truncUpperX_le_max M (hX0 ω))

/-- Under any finite measure, `truncUpperX X M i ^ 2` is always integrable whenever `X i` is
measurable and nonnegative. -/
theorem integrable_sq_truncUpperX {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} {i : ℕ} (hXm : Measurable (X i))
    (hX0 : ∀ ω, 0 ≤ X i ω) (M : ℝ) :
    Integrable (fun ω ↦ truncUpperX X M i ω ^ 2) P :=
  (MemLp.of_bound (measurable_truncUpperX hXm M).aestronglyMeasurable (max M 0)
    (Filter.Eventually.of_forall fun ω ↦ norm_truncUpperX_le_max M (hX0 ω))).integrable_sq

/-- Indicator representation of `truncUpperX`. -/
theorem truncUpperX_eq_indicator {Ω : Type*} (X : ℕ → Ω → ℝ) (M : ℝ) (i : ℕ) :
    truncUpperX X M i = {ω | X i ω ≤ M}.indicator (X i) := by
  ext ω
  simp [truncUpperX_def, Set.indicator_apply]

/-- Indicator representation of `tailUpperX`. -/
theorem tailUpperX_eq_indicator {Ω : Type*} (X : ℕ → Ω → ℝ) (M : ℝ) (i : ℕ) :
    tailUpperX X M i = {ω | M < X i ω}.indicator (X i) := by
  ext ω
  simp [tailUpperX_def, Set.indicator_apply]

/-- `IsInhomogeneousRIGThreshold` is preserved under replacing `X` by `truncUpperX X M`. -/
theorem IsInhomogeneousRIGThreshold.truncUpper {Ω : Type*} [MeasurableSpace Ω]
    {X Y : ℕ → Ω → ℝ} {U : ℕ × ℕ → Ω → ℝ} {P : Measure Ω}
    (h : IsInhomogeneousRIGThreshold X Y U P) (M : ℝ) :
    IsInhomogeneousRIGThreshold (truncUpperX X M) Y U P := by
  let f : ℝ → ℝ := fun x ↦ if x ≤ M then x else 0
  have hf : Measurable f := measurable_id.ite measurableSet_Iic measurable_const
  refine ⟨h.isProbabilityMeasure, fun i ↦ measurable_truncUpperX (h.measurable_X i) M,
    h.measurable_Y, h.measurable_U, fun i ω ↦ truncUpperX_nonneg (h.nonneg_X i ω),
    h.nonneg_Y, fun i ↦ (h.identDistrib_X i).comp hf, h.identDistrib_Y, h.hasLaw_U, ?_⟩
  let g : (ℕ ⊕ ℕ) ⊕ (ℕ × ℕ) → ℝ → ℝ := Sum.elim (Sum.elim (fun _ ↦ f) (fun _ ↦ id)) (fun _ ↦ id)
  have hg : ∀ k, Measurable (g k) := Sum.rec (Sum.rec (fun _ ↦ hf) (fun _ ↦ measurable_id))
    (fun _ ↦ measurable_id)
  have hcomp : Sum.elim (Sum.elim (truncUpperX X M) Y) U =
      fun k ↦ g k ∘ Sum.elim (Sum.elim X Y) U k := by
    ext k ω
    rcases k with (i | j) | e <;> rfl
  rw [hcomp]
  exact h.iIndepFun.comp g hg

/-- `IsInhomogeneousRIGThreshold` is preserved under replacing `X` by `tailUpperX X M`. -/
theorem IsInhomogeneousRIGThreshold.tailUpper {Ω : Type*} [MeasurableSpace Ω]
    {X Y : ℕ → Ω → ℝ} {U : ℕ × ℕ → Ω → ℝ} {P : Measure Ω}
    (h : IsInhomogeneousRIGThreshold X Y U P) (M : ℝ) :
    IsInhomogeneousRIGThreshold (tailUpperX X M) Y U P := by
  let f : ℝ → ℝ := fun x ↦ if M < x then x else 0
  have hf : Measurable f := measurable_id.ite measurableSet_Ioi measurable_const
  refine ⟨h.isProbabilityMeasure, fun i ↦ measurable_tailUpperX (h.measurable_X i) M,
    h.measurable_Y, h.measurable_U, fun i ω ↦ tailUpperX_nonneg (h.nonneg_X i ω),
    h.nonneg_Y, fun i ↦ (h.identDistrib_X i).comp hf, h.identDistrib_Y, h.hasLaw_U, ?_⟩
  let g : (ℕ ⊕ ℕ) ⊕ (ℕ × ℕ) → ℝ → ℝ := Sum.elim (Sum.elim (fun _ ↦ f) (fun _ ↦ id)) (fun _ ↦ id)
  have hg : ∀ k, Measurable (g k) := Sum.rec (Sum.rec (fun _ ↦ hf) (fun _ ↦ measurable_id))
    (fun _ ↦ measurable_id)
  have hcomp : Sum.elim (Sum.elim (tailUpperX X M) Y) U =
      fun k ↦ g k ∘ Sum.elim (Sum.elim X Y) U k := by
    ext k ω
    rcases k with (i | j) | e <;> rfl
  rw [hcomp]
  exact h.iIndepFun.comp g hg

/-- Entrywise bipartite inclusion for the upper-truncated feature weights. -/
theorem inhomogeneousBipartiteGraph_truncUpper_le {Ω : Type*} (X Y : ℕ → Ω → ℝ)
    (U : ℕ × ℕ → Ω → ℝ) (M : ℝ) {n m : ℕ} {ω : Ω}
    (hX : ∀ i : Fin m, 0 ≤ X i ω) (hY : ∀ j : Fin n, 0 ≤ Y j ω) :
    inhomogeneousBipartiteGraph (truncUpperX X M) Y U n m ω ≤
      inhomogeneousBipartiteGraph X Y U n m ω :=
  inhomogeneousThresholdBipartite_mono_left _ (fun i ↦ truncUpperX_le_self M (hX i)) hY

/-- Entrywise bipartite inclusion for the upper-tail feature weights. -/
theorem inhomogeneousBipartiteGraph_tailUpper_le {Ω : Type*} (X Y : ℕ → Ω → ℝ)
    (U : ℕ × ℕ → Ω → ℝ) (M : ℝ) {n m : ℕ} {ω : Ω}
    (hX : ∀ i : Fin m, 0 ≤ X i ω) (hY : ∀ j : Fin n, 0 ≤ Y j ω) :
    inhomogeneousBipartiteGraph (tailUpperX X M) Y U n m ω ≤
      inhomogeneousBipartiteGraph X Y U n m ω :=
  inhomogeneousThresholdBipartite_mono_left _ (fun i ↦ tailUpperX_le_self M (hX i)) hY

/-- Bipartite OR decomposition: at every feature-vertex pair `(i, j)`, the original bipartite
incidence equals the Boolean `or` of the truncated and tail incidences. -/
theorem inhomogeneousBipartiteGraph_eq_or_truncUpper_tailUpper {Ω : Type*} (X Y : ℕ → Ω → ℝ)
    (U : ℕ × ℕ → Ω → ℝ) (M : ℝ) {n m : ℕ} {ω : Ω}
    (hX : ∀ i : Fin m, 0 ≤ X i ω) (hY : ∀ j : Fin n, 0 ≤ Y j ω) (i : Fin m) (j : Fin n) :
    inhomogeneousBipartiteGraph X Y U n m ω i j =
      (inhomogeneousBipartiteGraph (truncUpperX X M) Y U n m ω i j ||
        inhomogeneousBipartiteGraph (tailUpperX X M) Y U n m ω i j) := by
  have hp0 : 0 ≤ inhomogeneousEdgeProb (X i ω) (Y j ω) n m :=
    inhomogeneousEdgeProb_nonneg (hX i) (hY j)
  rcases le_or_gt (X i ω) M with hle | hlt
  · simp only [inhomogeneousBipartiteGraph_def, inhomogeneousThresholdBipartite_apply,
      truncUpperX_of_le hle, tailUpperX_of_le hle, inhomogeneousEdgeProb_zero_left]
    by_cases hu : U (i, j) ω < 0
    · simp [hu, lt_of_lt_of_le hu hp0]
    · simp [hu]
  · simp only [inhomogeneousBipartiteGraph_def, inhomogeneousThresholdBipartite_apply,
      truncUpperX_of_lt hlt, tailUpperX_of_lt hlt, inhomogeneousEdgeProb_zero_left]
    by_cases hu : U (i, j) ω < 0
    · simp [hu, lt_of_lt_of_le hu hp0]
    · simp [hu]

/-- Upper-tail bipartite incidence equivalence under `0 ≤ U (i, j) ω`: an edge appears in
`H_{check X, Y}` iff it appears in `H_{X, Y}` and `M < X_i`. -/
theorem inhomogeneousBipartiteGraph_tailUpper_eq_true_iff {Ω : Type*} (X Y : ℕ → Ω → ℝ)
    (U : ℕ × ℕ → Ω → ℝ) (M : ℝ) {n m : ℕ} {ω : Ω} {i : Fin m} {j : Fin n}
    (hU : 0 ≤ U (i, j) ω) :
    inhomogeneousBipartiteGraph (tailUpperX X M) Y U n m ω i j = true ↔
      inhomogeneousBipartiteGraph X Y U n m ω i j = true ∧ M < X i ω := by
  simp only [inhomogeneousBipartiteGraph_def, inhomogeneousThresholdBipartite_apply,
    decide_eq_true_eq]
  rcases le_or_gt (X i ω) M with hle | hlt
  · simp [tailUpperX_of_le hle, hle.not_gt, hU.not_gt]
  · simp [hlt]

/-- Subgraph inclusion `G_hat ≤ G`. -/
theorem inhomogeneousRIGGraph_truncUpper_le {Ω : Type*} (X Y : ℕ → Ω → ℝ)
    (U : ℕ × ℕ → Ω → ℝ) (M : ℝ) {n m : ℕ} {ω : Ω}
    (hX : ∀ i : Fin m, 0 ≤ X i ω) (hY : ∀ j : Fin n, 0 ≤ Y j ω) :
    inhomogeneousRIGGraph (truncUpperX X M) Y U n m ω ≤
      inhomogeneousRIGGraph X Y U n m ω :=
  SimpleGraph.inhomogeneousBipartiteToSimpleGraph_mono
    (inhomogeneousBipartiteGraph_truncUpper_le X Y U M hX hY)

/-- Subgraph inclusion `G_check ≤ G`. -/
theorem inhomogeneousRIGGraph_tailUpper_le {Ω : Type*} (X Y : ℕ → Ω → ℝ)
    (U : ℕ × ℕ → Ω → ℝ) (M : ℝ) {n m : ℕ} {ω : Ω}
    (hX : ∀ i : Fin m, 0 ≤ X i ω) (hY : ∀ j : Fin n, 0 ≤ Y j ω) :
    inhomogeneousRIGGraph (tailUpperX X M) Y U n m ω ≤
      inhomogeneousRIGGraph X Y U n m ω :=
  SimpleGraph.inhomogeneousBipartiteToSimpleGraph_mono
    (inhomogeneousBipartiteGraph_tailUpper_le X Y U M hX hY)

/-- Upper union bound `G ≤ G_hat ⊔ G_check` holding unconditionally because each feature row `i`
lies wholly in `truncUpperX` or wholly in `tailUpperX`. -/
theorem inhomogeneousRIGGraph_le_sup_truncUpper_tailUpper {Ω : Type*} (X Y : ℕ → Ω → ℝ)
    (U : ℕ × ℕ → Ω → ℝ) (M : ℝ) (n m : ℕ) (ω : Ω) :
    inhomogeneousRIGGraph X Y U n m ω ≤
      inhomogeneousRIGGraph (truncUpperX X M) Y U n m ω ⊔
        inhomogeneousRIGGraph (tailUpperX X M) Y U n m ω := by
  intro u v hadj
  rw [inhomogeneousRIGGraph_def, SimpleGraph.inhomogeneousBipartiteToSimpleGraph_adj] at hadj
  rcases hadj with ⟨hne, i, hu, hv⟩
  rcases le_or_gt (X i ω) M with hle | hlt
  · left
    rw [inhomogeneousRIGGraph_def, SimpleGraph.inhomogeneousBipartiteToSimpleGraph_adj]
    refine ⟨hne, i, ?_, ?_⟩
    · simpa [inhomogeneousBipartiteGraph_def, inhomogeneousThresholdBipartite_apply,
        truncUpperX_of_le hle] using hu
    · simpa [inhomogeneousBipartiteGraph_def, inhomogeneousThresholdBipartite_apply,
        truncUpperX_of_le hle] using hv
  · right
    rw [inhomogeneousRIGGraph_def, SimpleGraph.inhomogeneousBipartiteToSimpleGraph_adj]
    refine ⟨hne, i, ?_, ?_⟩
    · simpa [inhomogeneousBipartiteGraph_def, inhomogeneousThresholdBipartite_apply,
        tailUpperX_of_lt hlt] using hu
    · simpa [inhomogeneousBipartiteGraph_def, inhomogeneousThresholdBipartite_apply,
        tailUpperX_of_lt hlt] using hv

/-- Exact join decomposition `G = G_hat ⊔ G_check` for nonnegative weights. -/
theorem inhomogeneousRIGGraph_eq_sup_truncUpper_tailUpper {Ω : Type*} (X Y : ℕ → Ω → ℝ)
    (U : ℕ × ℕ → Ω → ℝ) (M : ℝ) {n m : ℕ} {ω : Ω}
    (hX : ∀ i : Fin m, 0 ≤ X i ω) (hY : ∀ j : Fin n, 0 ≤ Y j ω) :
    inhomogeneousRIGGraph X Y U n m ω =
      inhomogeneousRIGGraph (truncUpperX X M) Y U n m ω ⊔
        inhomogeneousRIGGraph (tailUpperX X M) Y U n m ω :=
  le_antisymm (inhomogeneousRIGGraph_le_sup_truncUpper_tailUpper X Y U M n m ω)
    (sup_le (inhomogeneousRIGGraph_truncUpper_le X Y U M hX hY)
      (inhomogeneousRIGGraph_tailUpper_le X Y U M hX hY))

/-- Neighbor set inclusion for the upper-truncated intersection graph. -/
theorem neighborSet_inhomogeneousRIGGraph_truncUpper_subset {Ω : Type*} (X Y : ℕ → Ω → ℝ)
    (U : ℕ × ℕ → Ω → ℝ) (M : ℝ) {n m : ℕ} (v : Fin n) {ω : Ω}
    (hX : ∀ i : Fin m, 0 ≤ X i ω) (hY : ∀ j : Fin n, 0 ≤ Y j ω) :
    (inhomogeneousRIGGraph (truncUpperX X M) Y U n m ω).neighborSet v ⊆
      (inhomogeneousRIGGraph X Y U n m ω).neighborSet v :=
  SimpleGraph.neighborSet_mono (inhomogeneousRIGGraph_truncUpper_le X Y U M hX hY) v

/-- Neighbor set inclusion for the upper-tail intersection graph. -/
theorem neighborSet_inhomogeneousRIGGraph_tailUpper_subset {Ω : Type*} (X Y : ℕ → Ω → ℝ)
    (U : ℕ × ℕ → Ω → ℝ) (M : ℝ) {n m : ℕ} (v : Fin n) {ω : Ω}
    (hX : ∀ i : Fin m, 0 ≤ X i ω) (hY : ∀ j : Fin n, 0 ≤ Y j ω) :
    (inhomogeneousRIGGraph (tailUpperX X M) Y U n m ω).neighborSet v ⊆
      (inhomogeneousRIGGraph X Y U n m ω).neighborSet v :=
  SimpleGraph.neighborSet_mono (inhomogeneousRIGGraph_tailUpper_le X Y U M hX hY) v

/-- Neighbor set union containment for `inhomogeneousRIGGraph`. -/
theorem neighborSet_inhomogeneousRIGGraph_subset_union {Ω : Type*} (X Y : ℕ → Ω → ℝ)
    (U : ℕ × ℕ → Ω → ℝ) (M : ℝ) {n m : ℕ} (v : Fin n) (ω : Ω) :
    (inhomogeneousRIGGraph X Y U n m ω).neighborSet v ⊆
      (inhomogeneousRIGGraph (truncUpperX X M) Y U n m ω).neighborSet v ∪
        (inhomogeneousRIGGraph (tailUpperX X M) Y U n m ω).neighborSet v := by
  calc
    (inhomogeneousRIGGraph X Y U n m ω).neighborSet v
        ⊆ (inhomogeneousRIGGraph (truncUpperX X M) Y U n m ω ⊔
            inhomogeneousRIGGraph (tailUpperX X M) Y U n m ω).neighborSet v :=
          SimpleGraph.neighborSet_mono
            (inhomogeneousRIGGraph_le_sup_truncUpper_tailUpper X Y U M n m ω) v
    _ = (inhomogeneousRIGGraph (truncUpperX X M) Y U n m ω).neighborSet v ∪
          (inhomogeneousRIGGraph (tailUpperX X M) Y U n m ω).neighborSet v :=
        SimpleGraph.neighborSet_sup v

/-- Lower degree inequality `\hat d ≤ d` for nonnegative weights. -/
theorem inhomogeneousRIGDegree_truncUpper_le {Ω : Type*} (X Y : ℕ → Ω → ℝ)
    (U : ℕ × ℕ → Ω → ℝ) (M : ℝ) {n m : ℕ} (v : Fin n) {ω : Ω}
    (hX : ∀ i : Fin m, 0 ≤ X i ω) (hY : ∀ j : Fin n, 0 ≤ Y j ω) :
    inhomogeneousRIGDegree (truncUpperX X M) Y U n m v ω ≤
      inhomogeneousRIGDegree X Y U n m v ω := by
  simp only [inhomogeneousRIGDegree_def]
  exact Set.ncard_le_ncard
    (neighborSet_inhomogeneousRIGGraph_truncUpper_subset X Y U M v hX hY) (Set.toFinite _)

/-- Upper degree inequality `d ≤ \hat d + \check d`. -/
theorem inhomogeneousRIGDegree_le_add_tailUpper {Ω : Type*} (X Y : ℕ → Ω → ℝ)
    (U : ℕ × ℕ → Ω → ℝ) (M : ℝ) {n m : ℕ} (v : Fin n) (ω : Ω) :
    inhomogeneousRIGDegree X Y U n m v ω ≤
      inhomogeneousRIGDegree (truncUpperX X M) Y U n m v ω +
        inhomogeneousRIGDegree (tailUpperX X M) Y U n m v ω := by
  simp only [inhomogeneousRIGDegree_def]
  exact (Set.ncard_le_ncard
    (neighborSet_inhomogeneousRIGGraph_subset_union X Y U M v ω) (Set.toFinite _)).trans
    (Set.ncard_union_le _ _)

/-- Pointwise degree sandwich `\hat d ≤ d ≤ \hat d + \check d` under
`IsInhomogeneousRIGThreshold`. -/
theorem IsInhomogeneousRIGThreshold.degree_sandwich {Ω : Type*} [MeasurableSpace Ω]
    {X Y : ℕ → Ω → ℝ} {U : ℕ × ℕ → Ω → ℝ} {P : Measure Ω}
    (h : IsInhomogeneousRIGThreshold X Y U P) (M : ℝ) {n m : ℕ} (v : Fin n) (ω : Ω) :
    inhomogeneousRIGDegree (truncUpperX X M) Y U n m v ω ≤
        inhomogeneousRIGDegree X Y U n m v ω ∧
      inhomogeneousRIGDegree X Y U n m v ω ≤
        inhomogeneousRIGDegree (truncUpperX X M) Y U n m v ω +
          inhomogeneousRIGDegree (tailUpperX X M) Y U n m v ω :=
  ⟨inhomogeneousRIGDegree_truncUpper_le X Y U M v (fun i ↦ h.nonneg_X i ω)
      (fun j ↦ h.nonneg_Y j ω),
    inhomogeneousRIGDegree_le_add_tailUpper X Y U M v ω⟩

/-! ### 6. Canonical infinite-product realization and witnesses -/

/-- Canonical infinite-product probability measure on `((ℕ ⊕ ℕ) ⊕ (ℕ × ℕ)) → ℝ` supplying i.i.d.
feature weights from `P₁`, i.i.d. vertex weights from `P₂`, and i.i.d. standard uniform edge
thresholds. -/
noncomputable def inhomogeneousRIGProductMeasure (P₁ P₂ : Measure ℝ) :
    Measure (((ℕ ⊕ ℕ) ⊕ (ℕ × ℕ)) → ℝ) :=
  Measure.infinitePi
    (Sum.elim (Sum.elim (fun _ ↦ P₁) (fun _ ↦ P₂))
      (fun _ ↦ TauCeti.Probability.uniformMeasure 0 1))

/-- Definitional unfolding of `ProbabilityTheory.inhomogeneousRIGProductMeasure`. -/
theorem inhomogeneousRIGProductMeasure_def (P₁ P₂ : Measure ℝ) :
    inhomogeneousRIGProductMeasure P₁ P₂ =
      Measure.infinitePi
        (Sum.elim (Sum.elim (fun _ ↦ P₁) (fun _ ↦ P₂))
          (fun _ ↦ TauCeti.Probability.uniformMeasure 0 1)) := rfl

/-- `inhomogeneousRIGProductMeasure P₁ P₂` is a probability measure. -/
instance instIsProbabilityMeasureInhomogeneousRIGProductMeasure
    (P₁ P₂ : Measure ℝ) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] :
    IsProbabilityMeasure (inhomogeneousRIGProductMeasure P₁ P₂) := by
  rw [inhomogeneousRIGProductMeasure_def]
  have hμ : ∀ k : (ℕ ⊕ ℕ) ⊕ (ℕ × ℕ),
      IsProbabilityMeasure (Sum.elim (Sum.elim (fun _ ↦ P₁) (fun _ ↦ P₂))
        (fun _ ↦ TauCeti.Probability.uniformMeasure 0 1) k) := by
    rintro ((i | j) | e) <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  infer_instance

private lemma hasLaw_max_zero_of_measure_Iio_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} {μ : Measure ℝ} (hZ : HasLaw Z μ P) (hμ : μ (Set.Iio 0) = 0) :
    HasLaw (fun ω ↦ max (0 : ℝ) (Z ω)) μ P := by
  have hae : (fun x : ℝ ↦ max (0 : ℝ) x) =ᵐ[μ] id := by
    rw [Filter.EventuallyEq, ae_iff]
    convert hμ using 2
    ext x
    simp
  have hmax : HasLaw (fun x : ℝ ↦ max (0 : ℝ) x) μ μ :=
    HasLaw.id.congr hae
  exact hmax.comp hZ

/-- Explicit threshold realization on `inhomogeneousRIGProductMeasure P₁ P₂` for any probability
measures `P₁`, `P₂` supported on `[0, ∞)`. -/
theorem isInhomogeneousRIGThreshold_productMeasure (P₁ P₂ : Measure ℝ)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hP₁ : P₁ (Set.Iio 0) = 0) (hP₂ : P₂ (Set.Iio 0) = 0) :
    let P := inhomogeneousRIGProductMeasure P₁ P₂
    let X : ℕ → (((ℕ ⊕ ℕ) ⊕ (ℕ × ℕ)) → ℝ) → ℝ := fun i ω ↦ max 0 (ω (Sum.inl (Sum.inl i)))
    let Y : ℕ → (((ℕ ⊕ ℕ) ⊕ (ℕ × ℕ)) → ℝ) → ℝ := fun j ω ↦ max 0 (ω (Sum.inl (Sum.inr j)))
    let U : ℕ × ℕ → (((ℕ ⊕ ℕ) ⊕ (ℕ × ℕ)) → ℝ) → ℝ := fun e ω ↦ ω (Sum.inr e)
    IsInhomogeneousRIGThreshold X Y U P ∧
      (∀ i, HasLaw (X i) P₁ P) ∧ (∀ j, HasLaw (Y j) P₂ P) := by
  let P := inhomogeneousRIGProductMeasure P₁ P₂
  let μ : ((ℕ ⊕ ℕ) ⊕ (ℕ × ℕ)) → Measure ℝ :=
    Sum.elim (Sum.elim (fun _ ↦ P₁) (fun _ ↦ P₂))
      (fun _ ↦ TauCeti.Probability.uniformMeasure 0 1)
  have hμ : ∀ k, IsProbabilityMeasure (μ k) := by
    rintro ((i | j) | e) <;> dsimp only [μ, Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  let X : ℕ → (((ℕ ⊕ ℕ) ⊕ (ℕ × ℕ)) → ℝ) → ℝ := fun i ω ↦ max 0 (ω (Sum.inl (Sum.inl i)))
  let Y : ℕ → (((ℕ ⊕ ℕ) ⊕ (ℕ × ℕ)) → ℝ) → ℝ := fun j ω ↦ max 0 (ω (Sum.inl (Sum.inr j)))
  let U : ℕ × ℕ → (((ℕ ⊕ ℕ) ⊕ (ℕ × ℕ)) → ℝ) → ℝ := fun e ω ↦ ω (Sum.inr e)
  have hlaw_coord (k : (ℕ ⊕ ℕ) ⊕ (ℕ × ℕ)) :
      HasLaw (fun ω : ((ℕ ⊕ ℕ) ⊕ (ℕ × ℕ)) → ℝ ↦ ω k) (μ k) P :=
    ⟨(measurable_pi_apply k).aemeasurable, by
      dsimp only [P]
      rw [inhomogeneousRIGProductMeasure_def]
      exact Measure.infinitePi_map_eval μ k⟩
  have hlaw_X (i : ℕ) : HasLaw (X i) P₁ P :=
    hasLaw_max_zero_of_measure_Iio_zero (hlaw_coord (Sum.inl (Sum.inl i))) hP₁
  have hlaw_Y (j : ℕ) : HasLaw (Y j) P₂ P :=
    hasLaw_max_zero_of_measure_Iio_zero (hlaw_coord (Sum.inl (Sum.inr j))) hP₂
  have hlaw_U (e : ℕ × ℕ) : HasLaw (U e) (TauCeti.Probability.uniformMeasure 0 1) P :=
    hlaw_coord (Sum.inr e)
  have hind : iIndepFun (Sum.elim (Sum.elim X Y) U) P := by
    have hbase : iIndepFun (fun k (ω : ((ℕ ⊕ ℕ) ⊕ (ℕ × ℕ)) → ℝ) ↦ ω k) P := by
      dsimp only [P]
      rw [inhomogeneousRIGProductMeasure_def]
      exact iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
    let g : (ℕ ⊕ ℕ) ⊕ (ℕ × ℕ) → ℝ → ℝ :=
      Sum.elim (Sum.elim (fun _ ↦ max 0) (fun _ ↦ max 0)) (fun _ ↦ id)
    have hg : ∀ k, Measurable (g k) :=
      Sum.rec (Sum.rec (fun _ ↦ measurable_const.max measurable_id)
        (fun _ ↦ measurable_const.max measurable_id)) (fun _ ↦ measurable_id)
    have hcomp : Sum.elim (Sum.elim X Y) U =
        fun k ↦ g k ∘ (fun ω : ((ℕ ⊕ ℕ) ⊕ (ℕ × ℕ)) → ℝ ↦ ω k) := by
      ext k ω
      rcases k with (i | j) | e <;> rfl
    rw [hcomp]
    exact hbase.comp g hg
  have hP : IsProbabilityMeasure P := by
    dsimp only [P]
    infer_instance
  refine ⟨⟨hP,
    fun i ↦ measurable_const.max (measurable_pi_apply _),
    fun j ↦ measurable_const.max (measurable_pi_apply _),
    fun e ↦ measurable_pi_apply _,
    fun i ω ↦ le_max_left 0 _,
    fun j ω ↦ le_max_left 0 _,
    fun i ↦ (hlaw_X i).identDistrib (hlaw_X 0),
    fun j ↦ (hlaw_Y j).identDistrib (hlaw_Y 0),
    hlaw_U, hind⟩, hlaw_X, hlaw_Y⟩

/-- Existence of a threshold realization `(X, Y, U, P)` satisfying `IsInhomogeneousRIGThreshold`
with prescribed nonnegative marginal laws `P₁`, `P₂`. -/
theorem exists_isInhomogeneousRIGThreshold (P₁ P₂ : Measure ℝ)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hP₁ : P₁ (Set.Iio 0) = 0) (hP₂ : P₂ (Set.Iio 0) = 0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (X Y : ℕ → Ω → ℝ) (U : ℕ × ℕ → Ω → ℝ)
      (P : Measure Ω),
      IsInhomogeneousRIGThreshold X Y U P ∧ HasLaw (X 0) P₁ P ∧ HasLaw (Y 0) P₂ P := by
  obtain ⟨hth, hX, hY⟩ := isInhomogeneousRIGThreshold_productMeasure P₁ P₂ hP₁ hP₂
  exact ⟨_, _, _, _, _, _, hth, hX 0, hY 0⟩

/-- Nontriviality witness: for `P₁ = P₂ = Measure.dirac 1`, `n = 2`, `m = 1`, the edge `(0, 1)`
occurs in `inhomogeneousRIGMeasure` with probability `1 / 2`. -/
theorem inhomogeneousRIGMeasure_dirac_one_real_adj_zero_one :
    (inhomogeneousRIGMeasure (Measure.dirac (1 : ℝ)) (Measure.dirac (1 : ℝ)) 2 1).real
      {G : SimpleGraph (Fin 2) | G.Adj 0 1} = 1 / 2 := by
  have hIio : (Measure.dirac (1 : ℝ)) (Set.Iio 0) = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Iio]
    simp
  obtain ⟨Ω, _, X, Y, U, P, hth, hX0, hY0⟩ :=
    exists_isInhomogeneousRIGThreshold (Measure.dirac 1) (Measure.dirac 1) hIio hIio
  have hP := hth.isProbabilityMeasure
  have hX_ae : X 0 =ᵐ[P] fun _ ↦ (1 : ℝ) := hX0.ae_eq_of_dirac
  have hY0_ae : Y 0 =ᵐ[P] fun _ ↦ (1 : ℝ) :=
    ((hth.identDistrib_Y 0).hasLaw hY0).ae_eq_of_dirac
  have hY1_ae : Y 1 =ᵐ[P] fun _ ↦ (1 : ℝ) :=
    ((hth.identDistrib_Y 1).symm.hasLaw hY0).ae_eq_of_dirac
  let p : ℝ := inhomogeneousEdgeProb 1 1 2 1
  have hp_val : p = 1 / Real.sqrt 2 := by
    have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hsqrt_pos : 0 < Real.sqrt 2 := by positivity
    have hle : 1 / Real.sqrt 2 ≤ 1 := (div_le_one hsqrt_pos).mpr hsqrt
    rw [one_div] at hle
    simp [p, inhomogeneousEdgeProb_def, min_eq_right hle]
  have hG_law : HasLaw (inhomogeneousRIGGraph X Y U 2 1)
      (inhomogeneousRIGMeasure (Measure.dirac 1) (Measure.dirac 1) 2 1) P := by
    simpa [hX0.map_eq, hY0.map_eq] using hth.hasLaw_inhomogeneousRIGGraph 2 1
  have hadj_meas : MeasurableSet {G : SimpleGraph (Fin 2) | G.Adj 0 1} := by
    simpa using (SimpleGraph.measurable_iff_adj.1 measurable_id 0 1) (measurableSet_singleton True)
  have hpre_ae : {ω | (inhomogeneousRIGGraph X Y U 2 1 ω).Adj 0 1} =ᵐ[P]
      ({ω | U (0, 0) ω < p} ∩ {ω | U (0, 1) ω < p} : Set Ω) := by
    filter_upwards [hX_ae, hY0_ae, hY1_ae] with ω hx hy0 hy1
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, inhomogeneousRIGGraph_def,
      SimpleGraph.inhomogeneousBipartiteToSimpleGraph_adj, inhomogeneousBipartiteGraph_def,
      inhomogeneousThresholdBipartite_apply, decide_eq_true_eq, Fin.exists_fin_one,
      Fin.val_zero, Fin.val_one]
    rw [hx, hy0, hy1]
    simp [p]
  have hindU : U (0, 0) ⟂ᵢ[P] U (0, 1) :=
    hth.iIndepFun.indepFun (i := Sum.inr (0, 0)) (j := Sum.inr (0, 1)) (by simp)
  have hind_eq :
      P.real (U (0, 0) ⁻¹' Set.Iio p ∩ U (0, 1) ⁻¹' Set.Iio p) =
        P.real (U (0, 0) ⁻¹' Set.Iio p) * P.real (U (0, 1) ⁻¹' Set.Iio p) := by
    simp only [measureReal_def,
      hindU.measure_inter_preimage_eq_mul _ _ measurableSet_Iio measurableSet_Iio,
      ENNReal.toReal_mul]
  have hpre_eq : P.real {ω | (inhomogeneousRIGGraph X Y U 2 1 ω).Adj 0 1} =
      P.real ({ω | U (0, 0) ω < p} ∩ {ω | U (0, 1) ω < p}) := by
    simp only [measureReal_def]
    congr 1
    exact measure_congr hpre_ae
  rw [← hG_law.measureReal_eq hadj_meas, hpre_eq]
  change P.real (U (0, 0) ⁻¹' Set.Iio p ∩ U (0, 1) ⁻¹' Set.Iio p) = 1 / 2
  rw [hind_eq]
  change P.real {ω | U (0, 0) ω < p} * P.real {ω | U (0, 1) ω < p} = 1 / 2
  rw [show p = inhomogeneousEdgeProb 1 1 2 1 from rfl,
    probReal_inhomogeneousThreshold_edge_eq (hth.hasLaw_U (0, 0)) zero_le_one zero_le_one 2 1,
    probReal_inhomogeneousThreshold_edge_eq (hth.hasLaw_U (0, 1)) zero_le_one zero_le_one 2 1,
    show inhomogeneousEdgeProb 1 1 2 1 = p from rfl, hp_val, div_mul_div_comm, one_mul,
    Real.mul_self_sqrt (by norm_num)]

/-- Negative witness: constant `-1` feature weights never satisfy `IsInhomogeneousRIGThreshold`,
even when `U` is uniform and independent. -/
theorem not_isInhomogeneousRIGThreshold_neg {Ω : Type*} [MeasurableSpace Ω]
    (Y : ℕ → Ω → ℝ) (U : ℕ × ℕ → Ω → ℝ) (P : Measure Ω) :
    ¬ IsInhomogeneousRIGThreshold (fun _ _ ↦ (-1 : ℝ)) Y U P := by
  intro h
  have hP := h.isProbabilityMeasure
  rcases Set.eq_empty_or_nonempty (Set.univ : Set Ω) with hempty | ⟨ω₀, _⟩
  · have := measure_univ (μ := P)
    rw [hempty, measure_empty] at this
    exact zero_ne_one this
  · have hnonneg := h.nonneg_X 0 ω₀
    norm_num at hnonneg

end ProbabilityTheory
