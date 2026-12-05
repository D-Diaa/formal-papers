module

public import PaperLib.Combinatorics.ElectricalNetwork.Platonic
public import PaperLib.Geometry.Metric.CATKappa
public import PaperLib.Topology.MetricSpace.GraphComparison.Alexandrov

/-!
# Octahedron Graph Comparison and the Octahedron Comparison Conjecture

This module formulates the open octahedron comparison conjecture for complete $\mathrm{CAT}(0)$
spaces, proves its equivalence with `Metric.IsCATKappaSpace 0` and with $C_4$-comparison on
complete length spaces, derives $C_4$-comparison and $\mathrm{CAT}(0)$ from octahedron
comparison, and exhibits a six-point metric space meeting $C_4$-comparison while failing
octahedron comparison.

## Main declarations

* `SimpleGraph.octahedronMap`, `SimpleGraph.isComparisonModel_octahedronMap_iff`:
  six-point indexing of `octahedronGraph` and the $3$ diagonal plus $12$ edge inequalities
  characterizing an $O_3$-comparison model.
* `SimpleGraph.cycleGraphFourToOctahedron`, `SimpleGraph.cycleGraphFourToOctahedron_adj`,
  `SimpleGraph.cycleGraphFourIsoOctahedronInduce`: induced embedding of `cycleGraph 4` into
  `octahedronGraph`.
* `SimpleGraph.meetsComparison_cycleGraph_four_of_octahedron`,
  `SimpleGraph.isCATZeroSpace_of_meetsComparison_octahedronGraph`,
  `SimpleGraph.isCATZeroSpace_of_complete_length_meetsComparison_octahedronGraph`:
  $O_3$-comparison implies $C_4$-comparison and $\mathrm{CAT}(0)$ on geodesic and complete
  length spaces.
* `SimpleGraph.OctahedronComparisonConjecture`,
  `SimpleGraph.octahedronComparisonConjecture_def`,
  `SimpleGraph.octahedronComparisonConjecture_iff`,
  `SimpleGraph.octahedronComparisonConjecture_iff_isCATKappaSpace_zero`,
  `SimpleGraph.octahedronComparisonConjecture_iff_complete_length_meetsComparison_cycleGraph_four`:
  the open octahedron comparison conjecture and its equivalent formulations.
* `SimpleGraph.meetsComparison_octahedronGraph_of_innerProductSpace`,
  `SimpleGraph.not_meetsComparison_octahedronGraph_real_prod`,
  `SimpleGraph.exists_meetsComparison_cycleGraph_four_not_octahedronGraph`:
  Euclidean witnesses, failure on $(\mathbb{R} \times \mathbb{R}, \ell_\infty)$, and a finite
  six-point separation of $C_4$-comparison from $O_3$-comparison.
-/

public section

open Set
open scoped InnerProductSpace

namespace SimpleGraph

universe u

/-! ### Octahedron Vertex Map and Comparison Model Characterization -/

/-- Six-point vertex map on `Fin 6` indexed by the three antipodal pairs `(x, x')`, `(y, y')`,
and `(z, z')` of `octahedronGraph`, with `0 ↦ x`, `1 ↦ y`, `2 ↦ z`, `3 ↦ z'`, `4 ↦ y'`, and
`5 ↦ x'`. -/
def octahedronMap {α : Type*} (x x' y y' z z' : α) : Fin 6 → α
  | 0 => x | 1 => y | 2 => z | 3 => z' | 4 => y' | 5 => x'

@[simp, grind =] theorem octahedronMap_zero {α : Type*} (x x' y y' z z' : α) :
    octahedronMap x x' y y' z z' 0 = x := by rfl

@[simp, grind =] theorem octahedronMap_one {α : Type*} (x x' y y' z z' : α) :
    octahedronMap x x' y y' z z' 1 = y := by rfl

@[simp, grind =] theorem octahedronMap_two {α : Type*} (x x' y y' z z' : α) :
    octahedronMap x x' y y' z z' 2 = z := by rfl

@[simp, grind =] theorem octahedronMap_three {α : Type*} (x x' y y' z z' : α) :
    octahedronMap x x' y y' z z' 3 = z' := by rfl

@[simp, grind =] theorem octahedronMap_four {α : Type*} (x x' y y' z z' : α) :
    octahedronMap x x' y y' z z' 4 = y' := by rfl

@[simp, grind =] theorem octahedronMap_five {α : Type*} (x x' y y' z z' : α) :
    octahedronMap x x' y y' z z' 5 = x' := by rfl

/-- Characterization of an `octahedronGraph`-comparison model on six points given by
`octahedronMap`: the three antipodal diagonal distances do not decrease and the twelve edge
distances do not increase. -/
private lemma mdcomm {α : Type*} [PseudoMetricSpace α] (a b : α) :
    Dist.dist a b = Dist.dist b a :=
  PseudoMetricSpace.dist_comm a b

theorem isComparisonModel_octahedronMap_iff {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (x x' y y' z z' : X) (xTil x'Til yTil y'Til zTil z'Til : Y) :
    octahedronGraph.IsComparisonModel
        (octahedronMap x x' y y' z z') (octahedronMap xTil x'Til yTil y'Til zTil z'Til) ↔
      (Dist.dist x x' ≤ Dist.dist xTil x'Til ∧ Dist.dist y y' ≤ Dist.dist yTil y'Til ∧
        Dist.dist z z' ≤ Dist.dist zTil z'Til) ∧
      (Dist.dist xTil yTil ≤ Dist.dist x y ∧ Dist.dist xTil y'Til ≤ Dist.dist x y' ∧
        Dist.dist xTil zTil ≤ Dist.dist x z ∧ Dist.dist xTil z'Til ≤ Dist.dist x z' ∧
        Dist.dist x'Til yTil ≤ Dist.dist x' y ∧ Dist.dist x'Til y'Til ≤ Dist.dist x' y' ∧
        Dist.dist x'Til zTil ≤ Dist.dist x' z ∧ Dist.dist x'Til z'Til ≤ Dist.dist x' z' ∧
        Dist.dist yTil zTil ≤ Dist.dist y z ∧ Dist.dist yTil z'Til ≤ Dist.dist y z' ∧
        Dist.dist y'Til zTil ≤ Dist.dist y' z ∧ Dist.dist y'Til z'Til ≤ Dist.dist y' z') := by
  rw [isComparisonModel_iff_ne]
  constructor
  · rintro ⟨hadj, hnadj⟩
    exact ⟨⟨hnadj 0 5 (by decide) (by decide), hnadj 1 4 (by decide) (by decide),
        hnadj 2 3 (by decide) (by decide)⟩,
      ⟨hadj 0 1 (by decide), hadj 0 4 (by decide), hadj 0 2 (by decide), hadj 0 3 (by decide),
        hadj 5 1 (by decide), hadj 5 4 (by decide), hadj 5 2 (by decide), hadj 5 3 (by decide),
        hadj 1 2 (by decide), hadj 1 3 (by decide), hadj 4 2 (by decide), hadj 4 3 (by decide)⟩⟩
  · rintro ⟨⟨h05, h14, h23⟩,
      ⟨h01, h04, h02, h03, h51, h54, h52, h53, h12, h13, h42, h43⟩⟩
    refine ⟨fun u v huv ↦ ?_, fun u v hne hnadj ↦ ?_⟩
    · fin_cases u <;> fin_cases v <;> simp only [octahedronMap] at *
      all_goals
        first
        | assumption
        | rwa [mdcomm _ _, mdcomm (α := X) _ _]
        | exact absurd huv (by decide)
    · fin_cases u <;> fin_cases v <;> simp only [octahedronMap] at *
      all_goals
        first
        | exact absurd rfl hne
        | assumption
        | rwa [mdcomm _ _, mdcomm (α := Y) _ _]
        | exact absurd (by decide) hnadj

/-! ### Induced Four-Cycle Embedding and $\mathrm{CAT}(0)$ Implications -/

/-- Canonical embedding of `Fin 4` into `Fin 6` sending `0 ↦ 0`, `1 ↦ 1`, `2 ↦ 5`, `3 ↦ 4`. -/
def cycleGraphFourToOctahedron : Fin 4 ↪ Fin 6 where
  toFun | 0 => 0 | 1 => 1 | 2 => 5 | 3 => 4
  inj' a b h := by fin_cases a <;> fin_cases b <;> simp_all

/-- `cycleGraphFourToOctahedron` preserves and reflects adjacency between `cycleGraph 4` and
`octahedronGraph`. -/
theorem cycleGraphFourToOctahedron_adj (u v : Fin 4) :
    octahedronGraph.Adj (cycleGraphFourToOctahedron u) (cycleGraphFourToOctahedron v) ↔
      (cycleGraph 4).Adj u v := by
  fin_cases u <;> fin_cases v <;> decide

/-- Canonical graph isomorphism between `cycleGraph 4` and the induced subgraph of
`octahedronGraph` on the range of `cycleGraphFourToOctahedron`. -/
noncomputable def cycleGraphFourIsoOctahedronInduce :
    cycleGraph 4 ≃g octahedronGraph.induce (Set.range cycleGraphFourToOctahedron) where
  toEquiv := Equiv.ofInjective cycleGraphFourToOctahedron cycleGraphFourToOctahedron.injective
  map_rel_iff' {u v} := cycleGraphFourToOctahedron_adj u v

/-- Any pseudometric space meeting `octahedronGraph`-comparison also meets
`(cycleGraph 4)`-comparison. -/
theorem meetsComparison_cycleGraph_four_of_octahedron {X : Type*} [PseudoMetricSpace X]
    (h : octahedronGraph.MeetsComparison X) : (cycleGraph 4).MeetsComparison X :=
  (h.induce (Set.range cycleGraphFourToOctahedron)).of_iso cycleGraphFourIsoOctahedronInduce

/-- Every geodesic pseudometric space meeting `octahedronGraph`-comparison is $\mathrm{CAT}(0)$. -/
theorem isCATZeroSpace_of_meetsComparison_octahedronGraph {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] (h : octahedronGraph.MeetsComparison X) :
    TauCeti.IsCATZeroSpace X :=
  isCATZeroSpace_of_meetsComparison_cycleGraph_four
    (meetsComparison_cycleGraph_four_of_octahedron h)

/-- Every complete length metric space meeting `octahedronGraph`-comparison is
$\mathrm{CAT}(0)$. -/
theorem isCATZeroSpace_of_complete_length_meetsComparison_octahedronGraph {X : Type*}
    [MetricSpace X] [CompleteSpace X] [TauCeti.IsLengthSpace X]
    (h : octahedronGraph.MeetsComparison X) : TauCeti.IsCATZeroSpace X :=
  isCATZeroSpace_of_complete_length_meetsComparison_cycleGraph_four
    (meetsComparison_cycleGraph_four_of_octahedron h)

/-! ### The Octahedron Comparison Conjecture and Equivalent Formulations -/

private def mkEuc2 (u v : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![u, v]

private lemma mkEuc2_0 (u v : ℝ) : mkEuc2 u v 0 = u := rfl

private lemma mkEuc2_1 (u v : ℝ) : mkEuc2 u v 1 = v := rfl

private lemma dist_euc2_sq (a b : EuclideanSpace ℝ (Fin 2)) :
    Dist.dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
  simp [Real.dist_eq]

private lemma c4_model_euc2 {X : Type*} [PseudoMetricSpace X] (x : Fin 4 → X)
    (p₀ p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2))
    (h01 : (p₀ 0 - p₁ 0) ^ 2 + (p₀ 1 - p₁ 1) ^ 2 ≤ Dist.dist (x 0) (x 1) ^ 2)
    (h12 : (p₁ 0 - p₂ 0) ^ 2 + (p₁ 1 - p₂ 1) ^ 2 ≤ Dist.dist (x 1) (x 2) ^ 2)
    (h23 : (p₂ 0 - p₃ 0) ^ 2 + (p₂ 1 - p₃ 1) ^ 2 ≤ Dist.dist (x 2) (x 3) ^ 2)
    (h30 : (p₃ 0 - p₀ 0) ^ 2 + (p₃ 1 - p₀ 1) ^ 2 ≤ Dist.dist (x 3) (x 0) ^ 2)
    (h02 : Dist.dist (x 0) (x 2) ^ 2 ≤ (p₀ 0 - p₂ 0) ^ 2 + (p₀ 1 - p₂ 1) ^ 2)
    (h13 : Dist.dist (x 1) (x 3) ^ 2 ≤ (p₁ 0 - p₃ 0) ^ 2 + (p₁ 1 - p₃ 1) ^ 2) :
    (cycleGraph 4).IsComparisonModel x ![p₀, p₁, p₂, p₃] := by
  have toLe : ∀ (a b : EuclideanSpace ℝ (Fin 2)) (c d : X),
      (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 ≤ Dist.dist c d ^ 2 → Dist.dist a b ≤ Dist.dist c d :=
    fun a b c d h ↦ by
      nlinarith [dist_euc2_sq a b, dist_nonneg (x := a) (y := b), dist_nonneg (x := c) (y := d)]
  have toGe : ∀ (a b : EuclideanSpace ℝ (Fin 2)) (c d : X),
      Dist.dist c d ^ 2 ≤ (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 → Dist.dist c d ≤ Dist.dist a b :=
    fun a b c d h ↦ by
      nlinarith [dist_euc2_sq a b, dist_nonneg (x := a) (y := b), dist_nonneg (x := c) (y := d)]
  have e01 := toLe p₀ p₁ (x 0) (x 1) h01; have e12 := toLe p₁ p₂ (x 1) (x 2) h12
  have e23 := toLe p₂ p₃ (x 2) (x 3) h23; have e30 := toLe p₃ p₀ (x 3) (x 0) h30
  have d02 := toGe p₀ p₂ (x 0) (x 2) h02; have d13 := toGe p₁ p₃ (x 1) (x 3) h13
  have e10 : Dist.dist p₁ p₀ ≤ Dist.dist (x 1) (x 0) := by
    rw [mdcomm p₁ p₀, mdcomm (x 1) (x 0)]; exact e01
  have e21 : Dist.dist p₂ p₁ ≤ Dist.dist (x 2) (x 1) := by
    rw [mdcomm p₂ p₁, mdcomm (x 2) (x 1)]; exact e12
  have e32 : Dist.dist p₃ p₂ ≤ Dist.dist (x 3) (x 2) := by
    rw [mdcomm p₃ p₂, mdcomm (x 3) (x 2)]; exact e23
  have e03 : Dist.dist p₀ p₃ ≤ Dist.dist (x 0) (x 3) := by
    rw [mdcomm p₀ p₃, mdcomm (x 0) (x 3)]; exact e30
  have d20 : Dist.dist (x 2) (x 0) ≤ Dist.dist p₂ p₀ := by
    rw [mdcomm (x 2) (x 0), mdcomm p₂ p₀]; exact d02
  have d31 : Dist.dist (x 3) (x 1) ≤ Dist.dist p₃ p₁ := by
    rw [mdcomm (x 3) (x 1), mdcomm p₃ p₁]; exact d13
  rw [isComparisonModel_iff_ne]
  refine ⟨fun u v huv ↦ ?_, fun u v hne hnadj ↦ ?_⟩
  · fin_cases u <;> fin_cases v
    all_goals
      first
      | exact e01 | exact e12 | exact e23 | exact e30
      | exact e10 | exact e21 | exact e32 | exact e03
      | exact absurd huv (by decide)
  · fin_cases u <;> fin_cases v
    all_goals
      first
      | exact absurd rfl hne
      | exact d02 | exact d13 | exact d20 | exact d31
      | exact absurd (by decide) hnadj

private lemma sq_sub_proj_nonneg {L d₁ d₂ : ℝ} (hL : 0 < L)
    (h₁ : d₂ ≤ L + d₁) (h₂ : d₁ ≤ d₂ + L) (h₃ : L ≤ d₁ + d₂) :
    0 ≤ d₁ ^ 2 - ((L ^ 2 + d₁ ^ 2 - d₂ ^ 2) / (2 * L)) ^ 2 := by
  have hmul : 0 ≤ (L + d₁ + d₂) * (L + d₁ - d₂) * (d₂ + L - d₁) * (d₁ + d₂ - L) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith)
  have heq : 4 * L ^ 2 * (d₁ ^ 2 - ((L ^ 2 + d₁ ^ 2 - d₂ ^ 2) / (2 * L)) ^ 2) =
      (L + d₁ + d₂) * (L + d₁ - d₂) * (d₂ + L - d₁) * (d₁ + d₂ - L) := by
    field_simp [hL.ne']; ring
  nlinarith [sq_pos_of_pos hL]

private lemma cross_nonpos_of_b_cross_nonpos {a₁ b₁ d₁ a₃ b₃ d₃ : ℝ}
    (hb₁ : 0 ≤ b₁) (hb₃ : 0 ≤ b₃) (hd₁ : 0 ≤ d₁) (hd₃ : 0 ≤ d₃)
    (hsq₁ : a₁ ^ 2 + b₁ ^ 2 = d₁ ^ 2) (hsq₃ : a₃ ^ 2 + b₃ ^ 2 = d₃ ^ 2)
    (h : b₃ * a₁ + b₁ * a₃ ≤ 0) (hne : 0 < b₁ + b₃) :
    d₃ * a₁ + d₁ * a₃ ≤ 0 := by
  by_cases ha₁ : a₁ ≤ 0
  · by_cases ha₃ : a₃ ≤ 0
    · nlinarith
    · push Not at ha₃
      have hsq : (b₁ * a₃) ^ 2 ≤ (b₃ * (-a₁)) ^ 2 := by nlinarith [mul_nonneg hb₁ ha₃.le]
      have h3 : d₁ ^ 2 * a₃ ^ 2 ≤ d₃ ^ 2 * a₁ ^ 2 := by nlinarith
      nlinarith [mul_nonneg hd₁ ha₃.le, mul_nonneg hd₃ (neg_nonneg.mpr ha₁)]
  · push Not at ha₁
    by_cases ha₃ : a₃ < 0
    · have hsq : (b₃ * a₁) ^ 2 ≤ (b₁ * (-a₃)) ^ 2 := by nlinarith [mul_nonneg hb₃ ha₁.le]
      have h3 : d₃ ^ 2 * a₁ ^ 2 ≤ d₁ ^ 2 * a₃ ^ 2 := by nlinarith
      nlinarith [mul_nonneg hd₃ ha₁.le, mul_nonneg hd₁ (neg_nonneg.mpr ha₃.le)]
    · push Not at ha₃
      rcases mul_eq_zero.mp (by nlinarith : b₃ * a₁ = 0) with rfl | h0
      · have : a₃ = 0 := by nlinarith
        have : d₃ = 0 := by nlinarith
        nlinarith
      · linarith

private lemma c4_model_of_corner_nonpos {X : Type*} [PseudoMetricSpace X] (x : Fin 4 → X)
    {L a₁ b₁ a₃ b₃ : ℝ} (hL : 0 < L)
    (hsq₁ : a₁ ^ 2 + b₁ ^ 2 = Dist.dist (x 0) (x 1) ^ 2)
    (hsq₁' : (a₁ - L) ^ 2 + b₁ ^ 2 = Dist.dist (x 1) (x 2) ^ 2)
    (hsq₃ : a₃ ^ 2 + b₃ ^ 2 = Dist.dist (x 3) (x 0) ^ 2)
    (hsq₃' : (a₃ - L) ^ 2 + b₃ ^ 2 = Dist.dist (x 2) (x 3) ^ 2)
    (hLdef : L = Dist.dist (x 0) (x 2))
    (hcross : Dist.dist (x 3) (x 0) * a₁ + Dist.dist (x 0) (x 1) * a₃ ≤ 0) :
    ∃ y : Fin 4 → EuclideanSpace ℝ (Fin 2), (cycleGraph 4).IsComparisonModel x y := by
  have htri : Dist.dist (x 1) (x 3) ≤ Dist.dist (x 0) (x 1) + Dist.dist (x 3) (x 0) := by
    rw [mdcomm (x 0) (x 1), mdcomm (x 3) (x 0)]; exact dist_triangle (x 1) (x 0) (x 3)
  by_cases hd₃₀ : Dist.dist (x 3) (x 0) = 0
  · refine ⟨![mkEuc2 0 0, mkEuc2 a₁ b₁, mkEuc2 L 0, mkEuc2 a₃ (-b₃)],
      c4_model_euc2 x _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    all_goals simp only [mkEuc2_0, mkEuc2_1]
    · linarith
    · linarith
    · linarith
    · linarith
    · rw [← hLdef]; ring_nf; rfl
    · have ha₃ : a₃ = 0 := by nlinarith
      have hb₃ : b₃ = 0 := by nlinarith
      rw [ha₃, hb₃]; nlinarith [dist_nonneg (x := x 1) (y := x 3)]
  · have hdpos : 0 < Dist.dist (x 3) (x 0) := lt_of_le_of_ne dist_nonneg (Ne.symm hd₃₀)
    let r := Dist.dist (x 0) (x 1) / Dist.dist (x 3) (x 0)
    have hr2 : r ^ 2 * Dist.dist (x 3) (x 0) ^ 2 = Dist.dist (x 0) (x 1) ^ 2 := by
      dsimp only [r]; field_simp [hdpos.ne']
    have hra : r * a₃ ≤ -a₁ := by
      dsimp only [r]; rw [div_mul_eq_mul_div, div_le_iff₀ hdpos]; linarith
    have hr1 : (1 + r) ^ 2 * Dist.dist (x 3) (x 0) ^ 2 =
        (Dist.dist (x 0) (x 1) + Dist.dist (x 3) (x 0)) ^ 2 := by
      dsimp only [r]; field_simp [hdpos.ne']; ring
    refine ⟨![mkEuc2 0 0, mkEuc2 (-(r * a₃)) (r * b₃), mkEuc2 L 0, mkEuc2 a₃ (-b₃)],
      c4_model_euc2 x _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    all_goals simp only [mkEuc2_0, mkEuc2_1]
    · nlinarith
    · nlinarith
    · linarith
    · linarith
    · rw [← hLdef]; ring_nf; rfl
    · nlinarith [dist_nonneg (x := x 1) (y := x 3)]

/-- Every $\mathrm{CAT}(0)$ pseudometric space meets `(cycleGraph 4)`-comparison (Reshetnyak's
quadrilateral comparison). -/
theorem meetsComparison_cycleGraph_four_of_isCATZeroSpace {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsCATZeroSpace X] : (cycleGraph 4).MeetsComparison X := by
  refine meetsComparison_of_innerProductSpace_models (H := EuclideanSpace ℝ (Fin 2)) fun x ↦ ?_
  let d₀₁ := Dist.dist (x 0) (x 1); let d₁₂ := Dist.dist (x 1) (x 2)
  let d₂₃ := Dist.dist (x 2) (x 3); let d₃₀ := Dist.dist (x 3) (x 0)
  let L := Dist.dist (x 0) (x 2)
  by_cases hL : L = 0
  · have heq₁ : d₀₁ = d₁₂ := le_antisymm
      (by have := dist_triangle (x 0) (x 2) (x 1); rw [mdcomm (x 2) (x 1)] at this; linarith)
      (by have := dist_triangle (x 1) (x 0) (x 2); rw [mdcomm (x 1) (x 0)] at this; linarith)
    have heq₃ : d₃₀ = d₂₃ := le_antisymm
      (by have := dist_triangle (x 3) (x 2) (x 0)
          rw [mdcomm (x 3) (x 2), mdcomm (x 2) (x 0)] at this; linarith)
      (by have := dist_triangle (x 2) (x 0) (x 3)
          rw [mdcomm (x 2) (x 0), mdcomm (x 0) (x 3)] at this; linarith)
    have htri : Dist.dist (x 1) (x 3) ≤ d₀₁ + d₃₀ := by
      have := dist_triangle (x 1) (x 0) (x 3)
      rw [mdcomm (x 1) (x 0), mdcomm (x 0) (x 3)] at this; exact this
    refine ⟨![mkEuc2 0 0, mkEuc2 d₀₁ 0, mkEuc2 0 0, mkEuc2 (-d₃₀) 0],
      c4_model_euc2 x _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    all_goals simp only [mkEuc2_0, mkEuc2_1]
    · change (0 - d₀₁) ^ 2 + (0 - 0) ^ 2 ≤ d₀₁ ^ 2; linarith
    · change (d₀₁ - 0) ^ 2 + (0 - 0) ^ 2 ≤ d₁₂ ^ 2; rw [heq₁]; linarith
    · change (0 - -d₃₀) ^ 2 + (0 - 0) ^ 2 ≤ d₂₃ ^ 2; rw [heq₃]; linarith
    · change (-d₃₀ - 0) ^ 2 + (0 - 0) ^ 2 ≤ d₃₀ ^ 2; linarith
    · change L ^ 2 ≤ (0 - 0) ^ 2 + (0 - 0) ^ 2; rw [hL]; norm_num
    · nlinarith [dist_nonneg (x := x 1) (y := x 3)]
  · have hLpos : 0 < L := lt_of_le_of_ne dist_nonneg (Ne.symm hL)
    let a₁ := (L ^ 2 + d₀₁ ^ 2 - d₁₂ ^ 2) / (2 * L); let b₁ := Real.sqrt (d₀₁ ^ 2 - a₁ ^ 2)
    let a₃ := (L ^ 2 + d₃₀ ^ 2 - d₂₃ ^ 2) / (2 * L); let b₃ := Real.sqrt (d₃₀ ^ 2 - a₃ ^ 2)
    have hb₁ : 0 ≤ b₁ := Real.sqrt_nonneg _; have hb₃ : 0 ≤ b₃ := Real.sqrt_nonneg _
    have hrad₁ : 0 ≤ d₀₁ ^ 2 - a₁ ^ 2 := sq_sub_proj_nonneg hLpos
      (by have := dist_triangle (x 1) (x 0) (x 2); rw [mdcomm (x 1) (x 0)] at this; linarith)
      (by have := dist_triangle (x 0) (x 2) (x 1); rw [mdcomm (x 2) (x 1)] at this; linarith)
      (dist_triangle (x 0) (x 1) (x 2))
    have hrad₃ : 0 ≤ d₃₀ ^ 2 - a₃ ^ 2 := sq_sub_proj_nonneg hLpos
      (by have := dist_triangle (x 2) (x 0) (x 3)
          rw [mdcomm (x 2) (x 0), mdcomm (x 0) (x 3)] at this; linarith)
      (by have := dist_triangle (x 3) (x 2) (x 0)
          rw [mdcomm (x 3) (x 2), mdcomm (x 2) (x 0)] at this; linarith)
      (by have := dist_triangle (x 0) (x 3) (x 2)
          rw [mdcomm (x 0) (x 3), mdcomm (x 3) (x 2)] at this; linarith)
    have hsq₁ : a₁ ^ 2 + b₁ ^ 2 = d₀₁ ^ 2 := by dsimp only [b₁]; rw [Real.sq_sqrt hrad₁]; ring
    have hsq₃ : a₃ ^ 2 + b₃ ^ 2 = d₃₀ ^ 2 := by dsimp only [b₃]; rw [Real.sq_sqrt hrad₃]; ring
    have ha₁2 : 2 * L * a₁ = L ^ 2 + d₀₁ ^ 2 - d₁₂ ^ 2 := by dsimp only [a₁]; field_simp [hLpos.ne']
    have ha₃2 : 2 * L * a₃ = L ^ 2 + d₃₀ ^ 2 - d₂₃ ^ 2 := by dsimp only [a₃]; field_simp [hLpos.ne']
    have hsq₁' : (a₁ - L) ^ 2 + b₁ ^ 2 = d₁₂ ^ 2 := by nlinarith
    have hsq₃' : (a₃ - L) ^ 2 + b₃ ^ 2 = d₂₃ ^ 2 := by nlinarith
    by_cases hcase₀ : d₃₀ * a₁ + d₀₁ * a₃ ≤ 0
    · exact c4_model_of_corner_nonpos x hLpos hsq₁ hsq₁' hsq₃ hsq₃' rfl hcase₀
    · by_cases hcase₂ : d₂₃ * (L - a₁) + d₁₂ * (L - a₃) ≤ 0
      · let x' : Fin 4 → X := ![x 2, x 1, x 0, x 3]
        have h01' : Dist.dist (x' 0) (x' 1) = d₁₂ := mdcomm (x 2) (x 1)
        have h12' : Dist.dist (x' 1) (x' 2) = d₀₁ := mdcomm (x 1) (x 0)
        have h30' : Dist.dist (x' 3) (x' 0) = d₂₃ := mdcomm (x 3) (x 2)
        have h23' : Dist.dist (x' 2) (x' 3) = d₃₀ := mdcomm (x 0) (x 3)
        have h02' : L = Dist.dist (x' 0) (x' 2) := mdcomm (x 0) (x 2)
        have hx' : ∃ y : Fin 4 → EuclideanSpace ℝ (Fin 2), (cycleGraph 4).IsComparisonModel x' y :=
          c4_model_of_corner_nonpos x' hLpos (L := L) (a₁ := L - a₁) (b₁ := b₁)
            (a₃ := L - a₃) (b₃ := b₃) (by rw [h01']; linarith) (by rw [h12']; linarith)
            (by rw [h30']; linarith) (by rw [h23']; linarith) h02'
            (by rw [h30', h01']; exact hcase₂)
        obtain ⟨y', hy'⟩ := hx'
        let e : cycleGraph 4 ≃g cycleGraph 4 :=
          { toFun := ![2, 1, 0, 3], invFun := ![2, 1, 0, 3],
            left_inv := fun i ↦ by fin_cases i <;> rfl,
            right_inv := fun i ↦ by fin_cases i <;> rfl,
            map_rel_iff' := fun {a b} ↦ by fin_cases a <;> fin_cases b <;> decide }
        have hcomp : x' ∘ e = x := by funext i; fin_cases i <;> rfl
        exact ⟨y' ∘ e, by simpa [hcomp] using hy'.of_iso e⟩
      · push Not at hcase₀ hcase₂
        refine ⟨![mkEuc2 0 0, mkEuc2 a₁ b₁, mkEuc2 L 0, mkEuc2 a₃ (-b₃)],
          c4_model_euc2 x _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_⟩
        · simp only [mkEuc2_0, mkEuc2_1]; linarith
        · simp only [mkEuc2_0, mkEuc2_1]; linarith
        · simp only [mkEuc2_0, mkEuc2_1]; linarith
        · simp only [mkEuc2_0, mkEuc2_1]; linarith
        · simp only [mkEuc2_0, mkEuc2_1]; change L ^ 2 ≤ _; linarith
        · obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment (x 0) (x 2)
          have hseg : ∃ s ∈ Icc (0 : ℝ) 1,
              Dist.dist (mkEuc2 a₁ b₁) (mkEuc2 (s * L) 0) +
                Dist.dist (mkEuc2 a₃ (-b₃)) (mkEuc2 (s * L) 0) =
              Dist.dist (mkEuc2 a₁ b₁) (mkEuc2 a₃ (-b₃)) := by
            by_cases hb : b₁ + b₃ = 0
            · have hb₁0 : b₁ = 0 := by linarith
              have hb₃0 : b₃ = 0 := by linarith
              let t := max 0 (min a₁ a₃)
              have hgt0 : 0 < max a₁ a₃ := by
                by_contra h; push Not at h
                have := le_trans (le_max_left a₁ a₃) h; have := le_trans (le_max_right a₁ a₃) h
                nlinarith [dist_nonneg (x := x 0) (y := x 1), dist_nonneg (x := x 3) (y := x 0)]
              have hltL : min a₁ a₃ < L := by
                by_contra h; push Not at h
                have := le_trans h (min_le_left a₁ a₃); have := le_trans h (min_le_right a₁ a₃)
                nlinarith [dist_nonneg (x := x 1) (y := x 2), dist_nonneg (x := x 2) (y := x 3)]
              have htmin : min a₁ a₃ ≤ t := le_max_right _ _
              have htmax : t ≤ max a₁ a₃ := max_le hgt0.le min_le_max
              refine ⟨t / L, ⟨div_nonneg (le_max_left _ _) hLpos.le,
                (div_le_one hLpos).mpr (max_le hLpos.le hltL.le)⟩, ?_⟩
              rw [div_mul_cancel₀ t hLpos.ne']
              have hflat : ∀ u v : ℝ, Dist.dist (mkEuc2 u 0) (mkEuc2 v 0) = |u - v| := fun u v ↦ by
                have hq := dist_euc2_sq (mkEuc2 u 0) (mkEuc2 v 0)
                simp only [mkEuc2_0, mkEuc2_1, sub_zero] at hq
                nlinarith [sq_abs (u - v), abs_nonneg (u - v),
                  dist_nonneg (x := mkEuc2 u 0) (y := mkEuc2 v 0)]
              rw [hb₁0, hb₃0, neg_zero, hflat, hflat, hflat]
              rcases le_total a₁ a₃ with h13 | h31
              · rw [min_eq_left h13] at htmin; rw [max_eq_right h13] at htmax
                rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith),
                  abs_of_nonpos (by linarith)]; ring
              · rw [min_eq_right h31] at htmin; rw [max_eq_left h31] at htmax
                rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith),
                  abs_of_nonneg (by linarith)]; ring
            · have hbpos : 0 < b₁ + b₃ := lt_of_le_of_ne (by linarith) (Ne.symm hb)
              have hnum0 : 0 ≤ b₃ * a₁ + b₁ * a₃ := by
                by_contra h; push Not at h
                linarith [cross_nonpos_of_b_cross_nonpos hb₁ hb₃ dist_nonneg dist_nonneg
                  hsq₁ hsq₃ h.le hbpos]
              have hnumL : b₃ * a₁ + b₁ * a₃ ≤ (b₁ + b₃) * L := by
                by_contra h; push Not at h
                linarith [cross_nonpos_of_b_cross_nonpos hb₁ hb₃ dist_nonneg dist_nonneg
                  (by linarith : (L - a₁) ^ 2 + b₁ ^ 2 = d₁₂ ^ 2)
                  (by linarith : (L - a₃) ^ 2 + b₃ ^ 2 = d₂₃ ^ 2) (by linarith) hbpos]
              have hden : 0 < (b₁ + b₃) * L := mul_pos hbpos hLpos
              let s := (b₃ * a₁ + b₁ * a₃) / ((b₁ + b₃) * L); let lam := b₃ / (b₁ + b₃)
              have hlam0 : 0 ≤ lam := div_nonneg hb₃ hbpos.le
              have hlam1 : lam ≤ 1 := (div_le_one hbpos).mpr (by linarith)
              have hsL : s * L = lam * a₁ + (1 - lam) * a₃ := by
                dsimp only [s, lam]; field_simp [hbpos.ne', hLpos.ne']; ring
              have hb1eq : b₁ = (1 - lam) * (b₁ + b₃) := by
                dsimp only [lam]; field_simp [hbpos.ne']; ring
              have hb3eq : b₃ = lam * (b₁ + b₃) := by dsimp only [lam]; field_simp [hbpos.ne']
              refine ⟨s, ⟨div_nonneg hnum0 hden.le, (div_le_one hden).mpr hnumL⟩, ?_⟩
              have hB := dist_euc2_sq (mkEuc2 a₁ b₁) (mkEuc2 a₃ (-b₃))
              simp only [mkEuc2_0, mkEuc2_1] at hB
              have hq1 : Dist.dist (mkEuc2 a₁ b₁) (mkEuc2 (s * L) 0) =
                  (1 - lam) * Dist.dist (mkEuc2 a₁ b₁) (mkEuc2 a₃ (-b₃)) := by
                have hdiff : a₁ - s * L = (1 - lam) * (a₁ - a₃) := by rw [hsL]; ring
                have hbdiff : b₁ - 0 = (1 - lam) * (b₁ - -b₃) := by linarith
                have hsq : Dist.dist (mkEuc2 a₁ b₁) (mkEuc2 (s * L) 0) ^ 2 =
                    ((1 - lam) * Dist.dist (mkEuc2 a₁ b₁) (mkEuc2 a₃ (-b₃))) ^ 2 := by
                  rw [dist_euc2_sq, mul_pow, hB]
                  simp only [mkEuc2_0, mkEuc2_1]
                  rw [hdiff, hbdiff]; ring
                exact (sq_eq_sq₀ dist_nonneg (mul_nonneg (sub_nonneg.mpr hlam1) dist_nonneg)).mp hsq
              have hq3 : Dist.dist (mkEuc2 a₃ (-b₃)) (mkEuc2 (s * L) 0) =
                  lam * Dist.dist (mkEuc2 a₁ b₁) (mkEuc2 a₃ (-b₃)) := by
                have hdiff : a₃ - s * L = -(lam * (a₁ - a₃)) := by rw [hsL]; ring
                have hbdiff : -b₃ - 0 = -(lam * (b₁ - -b₃)) := by linarith
                have hsq : Dist.dist (mkEuc2 a₃ (-b₃)) (mkEuc2 (s * L) 0) ^ 2 =
                    (lam * Dist.dist (mkEuc2 a₁ b₁) (mkEuc2 a₃ (-b₃))) ^ 2 := by
                  rw [dist_euc2_sq, mul_pow, hB]
                  simp only [mkEuc2_0, mkEuc2_1]
                  rw [hdiff, hbdiff]; ring
                exact (sq_eq_sq₀ dist_nonneg (mul_nonneg hlam0 dist_nonneg)).mp hsq
              linarith
          obtain ⟨s, hs, hsum⟩ := hseg
          have hcat₁ : Dist.dist (x 1) (γ s) ≤ Dist.dist (mkEuc2 a₁ b₁) (mkEuc2 (s * L) 0) := by
            have h1 := hγ.dist_sq_le (x 1) hs
            rw [mdcomm (x 1) (x 0)] at h1
            have h3 := dist_euc2_sq (mkEuc2 a₁ b₁) (mkEuc2 (s * L) 0)
            simp only [mkEuc2_0, mkEuc2_1] at h3
            have hsq : Dist.dist (x 1) (γ s) ^ 2 ≤
                Dist.dist (mkEuc2 a₁ b₁) (mkEuc2 (s * L) 0) ^ 2 := by
              rw [h3]
              dsimp only [d₀₁, d₁₂, L] at hsq₁ hsq₁'
              calc Dist.dist (x 1) (γ s) ^ 2
                _ ≤ (1 - s) * Dist.dist (x 0) (x 1) ^ 2 + s * Dist.dist (x 1) (x 2) ^ 2 -
                      s * (1 - s) * Dist.dist (x 0) (x 2) ^ 2 := h1
                _ = (1 - s) * (a₁ ^ 2 + b₁ ^ 2) + s * ((a₁ - L) ^ 2 + b₁ ^ 2) -
                      s * (1 - s) * L ^ 2 := by rw [hsq₁, hsq₁']
                _ = (a₁ - s * L) ^ 2 + (b₁ - 0) ^ 2 := by ring
            exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp hsq
          have hcat₃ : Dist.dist (x 3) (γ s) ≤ Dist.dist (mkEuc2 a₃ (-b₃)) (mkEuc2 (s * L) 0) := by
            have h1 := hγ.dist_sq_le (x 3) hs
            rw [mdcomm (x 3) (x 2)] at h1
            have h3 := dist_euc2_sq (mkEuc2 a₃ (-b₃)) (mkEuc2 (s * L) 0)
            simp only [mkEuc2_0, mkEuc2_1] at h3
            have hsq : Dist.dist (x 3) (γ s) ^ 2 ≤
                Dist.dist (mkEuc2 a₃ (-b₃)) (mkEuc2 (s * L) 0) ^ 2 := by
              rw [h3]
              dsimp only [d₃₀, d₂₃, L] at hsq₃ hsq₃'
              calc Dist.dist (x 3) (γ s) ^ 2
                _ ≤ (1 - s) * Dist.dist (x 3) (x 0) ^ 2 + s * Dist.dist (x 2) (x 3) ^ 2 -
                      s * (1 - s) * Dist.dist (x 0) (x 2) ^ 2 := h1
                _ = (1 - s) * (a₃ ^ 2 + b₃ ^ 2) + s * ((a₃ - L) ^ 2 + b₃ ^ 2) -
                      s * (1 - s) * L ^ 2 := by rw [hsq₃, hsq₃']
                _ = (a₃ - s * L) ^ 2 + (-b₃ - 0) ^ 2 := by ring
            exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp hsq
          have hDle : Dist.dist (x 1) (x 3) ≤ Dist.dist (mkEuc2 a₁ b₁) (mkEuc2 a₃ (-b₃)) :=
            calc Dist.dist (x 1) (x 3)
              _ ≤ Dist.dist (x 1) (γ s) + Dist.dist (γ s) (x 3) := dist_triangle _ _ _
              _ = Dist.dist (x 1) (γ s) + Dist.dist (x 3) (γ s) := by rw [mdcomm (γ s) (x 3)]
              _ ≤ _ := add_le_add hcat₁ hcat₃
              _ = _ := hsum
          have hB := dist_euc2_sq (mkEuc2 a₁ b₁) (mkEuc2 a₃ (-b₃))
          simp only [mkEuc2_0, mkEuc2_1] at hB
          have hDsq : Dist.dist (x 1) (x 3) ^ 2 ≤ Dist.dist (mkEuc2 a₁ b₁) (mkEuc2 a₃ (-b₃)) ^ 2 :=
            pow_le_pow_left₀ dist_nonneg hDle 2
          simp only [mkEuc2_0, mkEuc2_1]; linarith

/-- A geodesic pseudometric space meets `(cycleGraph 4)`-comparison if and only if it is
$\mathrm{CAT}(0)$. -/
theorem meetsComparison_cycleGraph_four_iff_isCATZeroSpace {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] :
    (cycleGraph 4).MeetsComparison X ↔ TauCeti.IsCATZeroSpace X :=
  ⟨isCATZeroSpace_of_meetsComparison_cycleGraph_four,
    fun _ ↦ meetsComparison_cycleGraph_four_of_isCATZeroSpace⟩

/-- A complete length metric space meets `(cycleGraph 4)`-comparison if and only if it is
$\mathrm{CAT}(0)$. -/
theorem meetsComparison_cycleGraph_four_iff_isCATZeroSpace_of_complete_length {X : Type*}
    [MetricSpace X] [CompleteSpace X] [TauCeti.IsLengthSpace X] :
    (cycleGraph 4).MeetsComparison X ↔ TauCeti.IsCATZeroSpace X :=
  ⟨isCATZeroSpace_of_complete_length_meetsComparison_cycleGraph_four,
    fun _ ↦ meetsComparison_cycleGraph_four_of_isCATZeroSpace⟩

/-- **Octahedron Comparison Conjecture**: every complete $\mathrm{CAT}(0)$ metric space meets
`octahedronGraph`-comparison. -/
def OctahedronComparisonConjecture : Prop :=
  ∀ (X : Type u) [MetricSpace X] [CompleteSpace X] [TauCeti.IsCATZeroSpace X],
    octahedronGraph.MeetsComparison X

/-- Definitional expansion of `OctahedronComparisonConjecture`. -/
theorem octahedronComparisonConjecture_def :
    OctahedronComparisonConjecture.{u} =
      ∀ (X : Type u) [MetricSpace X] [CompleteSpace X] [TauCeti.IsCATZeroSpace X],
        octahedronGraph.MeetsComparison X := by
  rfl

/-- Logical equivalence expanding `OctahedronComparisonConjecture`. -/
@[simp, grind =]
theorem octahedronComparisonConjecture_iff :
    OctahedronComparisonConjecture.{u} ↔
      ∀ (X : Type u) [MetricSpace X] [CompleteSpace X] [TauCeti.IsCATZeroSpace X],
        octahedronGraph.MeetsComparison X := by
  rfl

/-- `OctahedronComparisonConjecture` is equivalent to the assertion that every metric space
satisfying `Metric.IsCATKappaSpace 0 X` meets `octahedronGraph`-comparison. -/
theorem octahedronComparisonConjecture_iff_isCATKappaSpace_zero :
    OctahedronComparisonConjecture.{u} ↔
      ∀ (X : Type u) [MetricSpace X],
        Metric.IsCATKappaSpace 0 X → octahedronGraph.MeetsComparison X := by
  rw [octahedronComparisonConjecture_iff]
  constructor
  · intro h X _ hcat
    obtain ⟨hcomp, hcat0⟩ := (@Metric.isCATKappaSpace_zero_iff X _).mp hcat
    exact h X
  · intro h X _ _ _
    exact h X ((@Metric.isCATKappaSpace_zero_iff X _).mpr ⟨inferInstance, inferInstance⟩)

/-- `OctahedronComparisonConjecture` is equivalent to the assertion that every complete length
metric space meeting `(cycleGraph 4)`-comparison also meets `octahedronGraph`-comparison. -/
theorem octahedronComparisonConjecture_iff_complete_length_meetsComparison_cycleGraph_four :
    OctahedronComparisonConjecture.{u} ↔
      ∀ (X : Type u) [MetricSpace X] [CompleteSpace X] [TauCeti.IsLengthSpace X],
        (cycleGraph 4).MeetsComparison X → octahedronGraph.MeetsComparison X := by
  rw [octahedronComparisonConjecture_iff]
  constructor
  · intro h X _ _ _ hC4
    have : TauCeti.IsCATZeroSpace X :=
      isCATZeroSpace_of_complete_length_meetsComparison_cycleGraph_four hC4
    exact h X
  · intro h X _ _ hcat
    have : TauCeti.IsGeodesicSpace X := hcat.toIsGeodesicSpace
    have : TauCeti.IsLengthSpace X := TauCeti.IsGeodesicSpace.toIsLengthSpace
    exact h X meetsComparison_cycleGraph_four_of_isCATZeroSpace

/-- `OctahedronComparisonConjecture` is equivalent to the assertion that every complete length
$\mathrm{CAT}(0)$ metric space meets `octahedronGraph`-comparison. -/
theorem octahedronComparisonConjecture_iff_complete_length_catZero :
    OctahedronComparisonConjecture.{u} ↔
      ∀ (X : Type u) [MetricSpace X] [CompleteSpace X] [TauCeti.IsLengthSpace X]
        [TauCeti.IsCATZeroSpace X], octahedronGraph.MeetsComparison X := by
  rw [octahedronComparisonConjecture_iff]
  constructor
  · intro h X _ _ _ _
    exact h X
  · intro h X _ _ hcat
    have : TauCeti.IsGeodesicSpace X := hcat.toIsGeodesicSpace
    have : TauCeti.IsLengthSpace X := TauCeti.IsGeodesicSpace.toIsLengthSpace
    exact h X

/-! ### Witnesses and Counterexamples -/

/-- Every real inner product space meets `octahedronGraph`-comparison. -/
theorem meetsComparison_octahedronGraph_of_innerProductSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : octahedronGraph.MeetsComparison E :=
  meetsComparison_of_innerProductSpace

/-- The supremum-norm plane `ℝ × ℝ` fails `octahedronGraph`-comparison. -/
theorem not_meetsComparison_octahedronGraph_real_prod :
    ¬ octahedronGraph.MeetsComparison (ℝ × ℝ) :=
  fun h ↦ not_meetsComparison_cycleGraph_four_real_prod
    (meetsComparison_cycleGraph_four_of_octahedron h)

/-! #### Six-Point Metric Space Separating $C_4$-Comparison from $O_3$-Comparison -/

private def octExDistNat (i j : Fin 6) : ℕ :=
  if i = j then 0
  else if i.val + j.val = 5 then 11
  else if (i = 0 ∧ (j = 1 ∨ j = 4)) ∨ (j = 0 ∧ (i = 1 ∨ i = 4)) ∨
      (i = 5 ∧ (j = 2 ∨ j = 3)) ∨ (j = 5 ∧ (i = 2 ∨ i = 3)) then 7
  else if ((i = 1 ∨ i = 4) ∧ (j = 2 ∨ j = 3)) ∨ ((j = 1 ∨ j = 4) ∧ (i = 2 ∨ i = 3)) then 8
  else 9

private lemma octExDistNat_eq_zero_iff (i j : Fin 6) : octExDistNat i j = 0 ↔ i = j := by
  revert i j; decide

private lemma octExDistNat_comm (i j : Fin 6) : octExDistNat i j = octExDistNat j i := by
  revert i j; decide

@[instance_reducible]
private def octExMetricSpace : MetricSpace (Fin 6) where
  dist i j := (octExDistNat i j : ℝ)
  dist_self i := by simp [(octExDistNat_eq_zero_iff i i).mpr rfl]
  dist_comm i j := by simp [octExDistNat_comm i j]
  dist_triangle i j k := by
    have : octExDistNat i k ≤ octExDistNat i j + octExDistNat j k := by revert i j k; decide
    exact_mod_cast this
  eq_of_dist_eq_zero {i j} h := (octExDistNat_eq_zero_iff i j).mp (by exact_mod_cast h)

private def mkEuc3 (u v w : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![u, v, w]

private lemma mkEuc3_0 (u v w : ℝ) : mkEuc3 u v w 0 = u := rfl

private lemma mkEuc3_1 (u v w : ℝ) : mkEuc3 u v w 1 = v := rfl

private lemma mkEuc3_2 (u v w : ℝ) : mkEuc3 u v w 2 = w := rfl

private lemma dist_euc3_eq (a b : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 ≤ r)
    (h : (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 + (a 2 - b 2) ^ 2 = r ^ 2) : Dist.dist a b = r := by
  have hsq : Dist.dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 + (a 2 - b 2) ^ 2 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.sq_sqrt (by positivity)]
    simp [Real.dist_eq]
  nlinarith [dist_nonneg (x := a) (y := b)]

private lemma exists_euc3_isosceles_four {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hu_gt : (11 / 2 : ℝ) ^ 2 < u ^ 2)
    (hdisc : (u ^ 2 + v ^ 2 - 2 * (11 / 2 : ℝ) ^ 2 - w ^ 2) ^ 2 ≤
      4 * (u ^ 2 - (11 / 2 : ℝ) ^ 2) * (v ^ 2 - (11 / 2 : ℝ) ^ 2)) :
    ∃ p q r s : EuclideanSpace ℝ (Fin 3),
      Dist.dist p q = 11 ∧ Dist.dist p r = u ∧ Dist.dist q r = u ∧
      Dist.dist p s = v ∧ Dist.dist q s = v ∧ Dist.dist r s = w := by
  have hu2 : 0 < u ^ 2 - (11 / 2 : ℝ) ^ 2 := by linarith
  let a : ℝ := Real.sqrt (u ^ 2 - (11 / 2 : ℝ) ^ 2)
  have hapos : 0 < a := Real.sqrt_pos.mpr hu2
  have ha2 : a ^ 2 = u ^ 2 - (11 / 2 : ℝ) ^ 2 := Real.sq_sqrt hu2.le
  let b : ℝ := (u ^ 2 + v ^ 2 - 2 * (11 / 2 : ℝ) ^ 2 - w ^ 2) / (2 * a)
  have hc2 : 0 ≤ v ^ 2 - (11 / 2 : ℝ) ^ 2 - b ^ 2 := by
    have heq : 4 * a ^ 2 * (v ^ 2 - (11 / 2 : ℝ) ^ 2 - b ^ 2) =
        4 * (u ^ 2 - (11 / 2 : ℝ) ^ 2) * (v ^ 2 - (11 / 2 : ℝ) ^ 2) -
          (u ^ 2 + v ^ 2 - 2 * (11 / 2 : ℝ) ^ 2 - w ^ 2) ^ 2 := by
      dsimp only [b]; field_simp [hapos.ne']; rw [ha2]; ring
    nlinarith [sq_pos_of_pos hapos]
  let c : ℝ := Real.sqrt (v ^ 2 - (11 / 2 : ℝ) ^ 2 - b ^ 2)
  have hc2eq : c ^ 2 = v ^ 2 - (11 / 2 : ℝ) ^ 2 - b ^ 2 := Real.sq_sqrt hc2
  have h2ab : 2 * a * b = u ^ 2 + v ^ 2 - 2 * (11 / 2 : ℝ) ^ 2 - w ^ 2 := by
    dsimp only [b]; field_simp [hapos.ne']
  refine ⟨mkEuc3 0 (11 / 2) 0, mkEuc3 0 (-(11 / 2)) 0, mkEuc3 a 0 0, mkEuc3 b 0 c,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact dist_euc3_eq _ _ (by norm_num) (by simp only [mkEuc3_0, mkEuc3_1, mkEuc3_2]; norm_num)
  · exact dist_euc3_eq _ _ hu (by simp only [mkEuc3_0, mkEuc3_1, mkEuc3_2]; linarith)
  · exact dist_euc3_eq _ _ hu (by simp only [mkEuc3_0, mkEuc3_1, mkEuc3_2]; linarith)
  · exact dist_euc3_eq _ _ hv (by simp only [mkEuc3_0, mkEuc3_1, mkEuc3_2]; linarith)
  · exact dist_euc3_eq _ _ hv (by simp only [mkEuc3_0, mkEuc3_1, mkEuc3_2]; linarith)
  · exact dist_euc3_eq _ _ hw (by simp only [mkEuc3_0, mkEuc3_1, mkEuc3_2]; nlinarith)

private lemma exists_euc3_orbit_12 :
    ∃ p₀ p₃ p₄ p₅ : EuclideanSpace ℝ (Fin 3),
      Dist.dist p₀ p₃ = 9 ∧ Dist.dist p₀ p₄ = 7 ∧ Dist.dist p₀ p₅ = 11 ∧
      Dist.dist p₃ p₄ = 8 ∧ Dist.dist p₃ p₅ = 7 ∧ Dist.dist p₄ p₅ = 9 := by
  let y : ℝ := Real.sqrt 1680 / 11; let z : ℝ := Real.sqrt 75 / 2
  have hy2 : y ^ 2 = 1680 / 121 := by
    dsimp only [y]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hz2 : z ^ 2 = 75 / 4 := by
    dsimp only [z]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨mkEuc3 (11 / 2) 0 0, mkEuc3 (-(16 / 11)) y z, mkEuc3 (16 / 11) (-y) z,
    mkEuc3 (-(11 / 2)) 0 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals exact dist_euc3_eq _ _ (by norm_num) (by
    simp only [mkEuc3_0, mkEuc3_1, mkEuc3_2]; nlinarith)

private def octSym1 : Fin 6 → Fin 6 | 0 => 0 | 1 => 4 | 2 => 2 | 3 => 3 | 4 => 1 | 5 => 5

private def octSym2 : Fin 6 → Fin 6 | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 4 | 5 => 5

private def octSym3 : Fin 6 → Fin 6 | 0 => 5 | 1 => 2 | 2 => 1 | 3 => 4 | 4 => 3 | 5 => 0

private lemma octExDistNat_sym1 (i j : Fin 6) :
    octExDistNat (octSym1 i) (octSym1 j) = octExDistNat i j := by revert i j; decide

private lemma octExDistNat_sym2 (i j : Fin 6) :
    octExDistNat (octSym2 i) (octSym2 j) = octExDistNat i j := by revert i j; decide

private lemma octExDistNat_sym3 (i j : Fin 6) :
    octExDistNat (octSym3 i) (octSym3 j) = octExDistNat i j := by revert i j; decide

private lemma embed_of_lt {u v : Fin 6} {f : Fin 6 → EuclideanSpace ℝ (Fin 3)}
    (hlt : ∀ i j : Fin 6, i < j → i ≠ u → i ≠ v → j ≠ u → j ≠ v →
      Dist.dist (f i) (f j) = (octExDistNat i j : ℝ)) :
    ∀ i j : Fin 6, i ≠ u → i ≠ v → j ≠ u → j ≠ v →
      Dist.dist (f i) (f j) = (octExDistNat i j : ℝ) := fun i j hi1 hi2 hj1 hj2 ↦ by
  rcases lt_trichotomy i j with h | rfl | h
  · exact hlt i j h hi1 hi2 hj1 hj2
  · simp [(octExDistNat_eq_zero_iff i i).mpr rfl]
  · rw [mdcomm, octExDistNat_comm i j]; exact hlt j i h hj1 hj2 hi1 hi2

private lemma exists_embed_avoiding_pair (u v : Fin 6) (huv : u < v) :
    ∃ f : Fin 6 → EuclideanSpace ℝ (Fin 3),
      ∀ i j : Fin 6, i ≠ u → i ≠ v → j ≠ u → j ≠ v →
        Dist.dist (f i) (f j) = (octExDistNat i j : ℝ) := by
  have h01 : ∃ f : Fin 6 → EuclideanSpace ℝ (Fin 3),
      ∀ i j, i ≠ 0 → i ≠ 1 → j ≠ 0 → j ≠ 1 → Dist.dist (f i) (f j) = (octExDistNat i j : ℝ) := by
    obtain ⟨p2, p3, p4, p5, h23, h24, h34, h25, h35, h45⟩ :=
      exists_euc3_isosceles_four (u := 8) (v := 7) (w := 9)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨![0, 0, p2, p3, p4, p5], embed_of_lt fun i j hij hi0 hi1 hj0 hj1 ↦ ?_⟩
    fin_cases i <;> fin_cases j
    all_goals
      first
      | exact absurd rfl hi0 | exact absurd rfl hi1
      | exact absurd rfl hj0 | exact absurd rfl hj1
      | exact absurd hij (by decide)
      | (simpa [octExDistNat] using h23) | (simpa [octExDistNat] using h24)
      | (simpa [octExDistNat] using h34) | (simpa [octExDistNat] using h25)
      | (simpa [octExDistNat] using h35) | (simpa [octExDistNat] using h45)
  have h02 : ∃ f : Fin 6 → EuclideanSpace ℝ (Fin 3),
      ∀ i j, i ≠ 0 → i ≠ 2 → j ≠ 0 → j ≠ 2 → Dist.dist (f i) (f j) = (octExDistNat i j : ℝ) := by
    obtain ⟨p1, p4, p3, p5, h14, h13, h43, h15, h45, h35⟩ :=
      exists_euc3_isosceles_four (u := 8) (v := 9) (w := 7)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨![0, p1, 0, p3, p4, p5], embed_of_lt fun i j hij hi0 hi2 hj0 hj2 ↦ ?_⟩
    fin_cases i <;> fin_cases j
    all_goals
      first
      | exact absurd rfl hi0 | exact absurd rfl hi2
      | exact absurd rfl hj0 | exact absurd rfl hj2
      | exact absurd hij (by decide)
      | (simpa [octExDistNat] using h14) | (simpa [octExDistNat] using h13)
      | (rw [mdcomm]; simpa [octExDistNat] using h43) | (simpa [octExDistNat] using h15)
      | (simpa [octExDistNat] using h45) | (simpa [octExDistNat] using h35)
  have h05 : ∃ f : Fin 6 → EuclideanSpace ℝ (Fin 3),
      ∀ i j, i ≠ 0 → i ≠ 5 → j ≠ 0 → j ≠ 5 → Dist.dist (f i) (f j) = (octExDistNat i j : ℝ) := by
    obtain ⟨p1, p4, p2, p3, h14, h12, h42, h13, h43, h23⟩ :=
      exists_euc3_isosceles_four (u := 8) (v := 8) (w := 11)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨![0, p1, p2, p3, p4, 0], embed_of_lt fun i j hij hi0 hi5 hj0 hj5 ↦ ?_⟩
    fin_cases i <;> fin_cases j
    all_goals
      first
      | exact absurd rfl hi0 | exact absurd rfl hi5
      | exact absurd rfl hj0 | exact absurd rfl hj5
      | exact absurd hij (by decide)
      | (simpa [octExDistNat] using h14) | (simpa [octExDistNat] using h12)
      | (rw [mdcomm]; simpa [octExDistNat] using h42) | (simpa [octExDistNat] using h13)
      | (rw [mdcomm]; simpa [octExDistNat] using h43) | (simpa [octExDistNat] using h23)
  have h12 : ∃ f : Fin 6 → EuclideanSpace ℝ (Fin 3),
      ∀ i j, i ≠ 1 → i ≠ 2 → j ≠ 1 → j ≠ 2 → Dist.dist (f i) (f j) = (octExDistNat i j : ℝ) := by
    obtain ⟨p0, p3, p4, p5, h03, h04, h05', h34, h35, h45⟩ := exists_euc3_orbit_12
    refine ⟨![p0, 0, 0, p3, p4, p5], embed_of_lt fun i j hij hi1 hi2 hj1 hj2 ↦ ?_⟩
    fin_cases i <;> fin_cases j
    all_goals
      first
      | exact absurd rfl hi1 | exact absurd rfl hi2
      | exact absurd rfl hj1 | exact absurd rfl hj2
      | exact absurd hij (by decide)
      | (simpa [octExDistNat] using h03) | (simpa [octExDistNat] using h04)
      | (simpa [octExDistNat] using h05') | (simpa [octExDistNat] using h34)
      | (simpa [octExDistNat] using h35) | (simpa [octExDistNat] using h45)
  have h14 : ∃ f : Fin 6 → EuclideanSpace ℝ (Fin 3),
      ∀ i j, i ≠ 1 → i ≠ 4 → j ≠ 1 → j ≠ 4 → Dist.dist (f i) (f j) = (octExDistNat i j : ℝ) := by
    obtain ⟨p2, p3, p5, p0, h23, h25, h35, h20, h30, h50⟩ :=
      exists_euc3_isosceles_four (u := 7) (v := 9) (w := 11)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨![p0, 0, p2, p3, 0, p5], embed_of_lt fun i j hij hi1 hi4 hj1 hj4 ↦ ?_⟩
    fin_cases i <;> fin_cases j
    all_goals
      first
      | exact absurd rfl hi1 | exact absurd rfl hi4
      | exact absurd rfl hj1 | exact absurd rfl hj4
      | exact absurd hij (by decide)
      | (simpa [octExDistNat] using h23) | (simpa [octExDistNat] using h25)
      | (simpa [octExDistNat] using h35) | (rw [mdcomm]; simpa [octExDistNat] using h20)
      | (rw [mdcomm]; simpa [octExDistNat] using h30)
      | (rw [mdcomm]; simpa [octExDistNat] using h50)
  have pull : ∀ (g : Fin 6 → Fin 6) (a b a' b' : Fin 6),
      (∀ i j, octExDistNat (g i) (g j) = octExDistNat i j) →
      (∀ i, i ≠ a → i ≠ b → g i ≠ a' ∧ g i ≠ b') →
      (∃ f : Fin 6 → EuclideanSpace ℝ (Fin 3),
        ∀ i j, i ≠ a' → i ≠ b' → j ≠ a' → j ≠ b' →
          Dist.dist (f i) (f j) = (octExDistNat i j : ℝ)) →
      ∃ f : Fin 6 → EuclideanSpace ℝ (Fin 3),
        ∀ i j, i ≠ a → i ≠ b → j ≠ a → j ≠ b →
          Dist.dist (f i) (f j) = (octExDistNat i j : ℝ) := by
    intro g a b a' b' hg hmap ⟨f, hf⟩
    exact ⟨f ∘ g, fun i j hi1 hi2 hj1 hj2 ↦ by
      have hi' := hmap i hi1 hi2; have hj' := hmap j hj1 hj2
      rw [Function.comp_apply, Function.comp_apply, hf _ _ hi'.1 hi'.2 hj'.1 hj'.2, hg]⟩
  fin_cases u <;> fin_cases v
  all_goals try exact absurd huv (by decide)
  · exact h01
  · exact h02
  · exact pull octSym2 0 3 0 2 octExDistNat_sym2 (by decide) h02
  · exact pull octSym1 0 4 0 1 octExDistNat_sym1 (by decide) h01
  · exact h05
  · exact h12
  · exact pull octSym2 1 3 1 2 octExDistNat_sym2 (by decide) h12
  · exact h14
  · exact pull octSym3 1 5 0 2 octExDistNat_sym3 (by decide) h02
  · exact pull octSym3 2 3 1 4 octExDistNat_sym3 (by decide) h14
  · exact pull octSym1 2 4 1 2 octExDistNat_sym1 (by decide) h12
  · exact pull octSym3 2 5 0 1 octExDistNat_sym3 (by decide) h01
  · exact pull (octSym1 ∘ octSym2) 3 4 1 2
      (fun i j ↦ by simp [octExDistNat_sym1, octExDistNat_sym2]) (by decide) h12
  · exact pull (octSym1 ∘ octSym3) 3 5 0 1
      (fun i j ↦ by simp [octExDistNat_sym1, octExDistNat_sym3]) (by decide) h01
  · exact pull (octSym2 ∘ octSym3) 4 5 0 2
      (fun i j ↦ by simp [octExDistNat_sym2, octExDistNat_sym3]) (by decide) h02

private lemma norm_sum_smul_sq {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y : Fin 6 → E) (c : Fin 6 → ℝ) (hc : ∑ i, c i = 0) :
    ‖∑ i, c i • y i‖ ^ 2 = -(1 / 2 : ℝ) * ∑ i, ∑ j, c i * c j * ‖y i - y j‖ ^ 2 := by
  have hsum : ∑ i, ∑ j, c i * c j * ‖y i - y j‖ ^ 2 = -2 * ‖∑ i, c i • y i‖ ^ 2 := by
    have hexp : ∀ i j, c i * c j * ‖y i - y j‖ ^ 2 =
        c i * ‖y i‖ ^ 2 * c j - 2 * ⟪c i • y i, c j • y j⟫_ℝ + c i * (c j * ‖y j‖ ^ 2) := by
      intro i j; rw [norm_sub_sq_real, inner_smul_left, inner_smul_right]
      simp only [conj_trivial]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hc, mul_zero, zero_mul, zero_sub, add_zero]
    rw [← real_inner_self_eq_norm_sq, sum_inner]; simp_rw [inner_sum]; ring
  linarith

private lemma octahedron_rank2_quadratic_ineq {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (y : Fin 6 → E) :
    16 * ‖y 0 - y 5‖ ^ 2 + 45 * ‖y 1 - y 4‖ ^ 2 + 45 * ‖y 2 - y 3‖ ^ 2 ≤
      18 * (‖y 0 - y 1‖ ^ 2 + ‖y 0 - y 4‖ ^ 2 + ‖y 2 - y 5‖ ^ 2 + ‖y 3 - y 5‖ ^ 2) +
        36 * (‖y 1 - y 2‖ ^ 2 + ‖y 1 - y 3‖ ^ 2 + ‖y 2 - y 4‖ ^ 2 + ‖y 3 - y 4‖ ^ 2) := by
  let c₁ : Fin 6 → ℝ := ![4, -6, 3, 3, -6, 2]
  let c₂ : Fin 6 → ℝ := ![2, 3, -6, -6, 3, 4]
  have h1 := norm_sum_smul_sq y c₁ (by simp [c₁, Fin.sum_univ_six]; norm_num)
  have h2 := norm_sum_smul_sq y c₂ (by simp [c₂, Fin.sum_univ_six]; norm_num)
  have hnn : 0 ≤ ‖∑ i, c₁ i • y i‖ ^ 2 + ‖∑ i, c₂ i • y i‖ ^ 2 := by positivity
  rw [h1, h2] at hnn
  simp only [Fin.sum_univ_six, c₁, c₂, Matrix.cons_val, sub_self, norm_zero] at hnn
  rw [norm_sub_rev (y 1) (y 0), norm_sub_rev (y 2) (y 0), norm_sub_rev (y 3) (y 0),
    norm_sub_rev (y 4) (y 0), norm_sub_rev (y 5) (y 0), norm_sub_rev (y 2) (y 1),
    norm_sub_rev (y 3) (y 1), norm_sub_rev (y 4) (y 1), norm_sub_rev (y 5) (y 1),
    norm_sub_rev (y 3) (y 2), norm_sub_rev (y 4) (y 2), norm_sub_rev (y 5) (y 2),
    norm_sub_rev (y 4) (y 3), norm_sub_rev (y 5) (y 3), norm_sub_rev (y 5) (y 4)] at hnn
  linarith

private structure OctExPt : Type u where
  val : Fin 6

@[instance_reducible]
private def octExPtMetricSpace : MetricSpace OctExPt.{u} :=
  MetricSpace.induced OctExPt.val (fun ⟨a⟩ ⟨b⟩ h ↦ by cases h; rfl) octExMetricSpace

private lemma meetsComparison_cycleGraph_four_octEx :
    @SimpleGraph.MeetsComparison (Fin 4) (cycleGraph 4) OctExPt.{u}
      octExPtMetricSpace.{u}.toPseudoMetricSpace := by
  let _ := octExPtMetricSpace.{u}
  refine meetsComparison_of_innerProductSpace_models (H := EuclideanSpace ℝ (Fin 3)) fun x ↦ ?_
  have hcard : 2 ≤ (Finset.univ \ Finset.univ.image (fun i ↦ (x i).val)).card := by
    have himg : (Finset.univ.image (fun i ↦ (x i).val)).card ≤ 4 :=
      Finset.card_image_le.trans (by simp)
    have hsub : (Finset.univ.image (fun i ↦ (x i).val) : Finset (Fin 6)) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hsdiff := Finset.card_sdiff_add_card_eq_card hsub
    have huniv : (Finset.univ : Finset (Fin 6)).card = 6 := Fintype.card_fin 6
    omega
  have h1lt : 1 < (Finset.univ \ Finset.univ.image (fun i ↦ (x i).val)).card := by omega
  obtain ⟨u, hu, v, hv, hne⟩ := Finset.one_lt_card.mp h1lt
  have hu' : ∀ k, (x k).val ≠ u := fun k hk ↦ (Finset.mem_sdiff.mp hu).2
    (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
  have hv' : ∀ k, (x k).val ≠ v := fun k hk ↦ (Finset.mem_sdiff.mp hv).2
    (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
  obtain ⟨a, b, hab, ha, hb⟩ :
      ∃ a b : Fin 6, a < b ∧ (∀ k, (x k).val ≠ a) ∧ (∀ k, (x k).val ≠ b) := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨u, v, h, hu', hv'⟩
    · exact ⟨v, u, h, hv', hu'⟩
  obtain ⟨f, hf⟩ := exists_embed_avoiding_pair a b hab
  refine ⟨fun i ↦ f (x i).val, ?_⟩
  rw [isComparisonModel_iff]
  exact ⟨fun i j _ ↦ le_of_eq (hf (x i).val (x j).val (ha i) (hb i) (ha j) (hb j)),
    fun i j _ ↦ le_of_eq (hf (x i).val (x j).val (ha i) (hb i) (ha j) (hb j)).symm⟩

private lemma not_meetsComparison_octahedronGraph_octEx :
    ¬ @SimpleGraph.MeetsComparison (Fin 6) octahedronGraph OctExPt.{u}
      octExPtMetricSpace.{u}.toPseudoMetricSpace := by
  let _ := octExPtMetricSpace.{u}
  intro h
  obtain ⟨y, hy⟩ := meetsComparison_iff.mp h OctExPt.mk
  have hle : ∀ i j : Fin 6, octahedronGraph.Adj i j →
      ‖y i - y j‖ ^ 2 ≤ (octExDistNat i j : ℝ) ^ 2 := fun i j hadj ↦ by
    have h1 : Dist.dist (y i) (y j) ≤ (octExDistNat i j : ℝ) := hy.dist_le_of_adj hadj
    rw [dist_eq_norm] at h1
    nlinarith [norm_nonneg (y i - y j)]
  have hge : ∀ i j : Fin 6, ¬ octahedronGraph.Adj i j →
      (octExDistNat i j : ℝ) ^ 2 ≤ ‖y i - y j‖ ^ 2 := fun i j hnadj ↦ by
    have h1 : (octExDistNat i j : ℝ) ≤ Dist.dist (y i) (y j) := hy.dist_le_of_not_adj hnadj
    rw [dist_eq_norm] at h1
    nlinarith [Nat.cast_nonneg (α := ℝ) (octExDistNat i j)]
  have hq := octahedron_rank2_quadratic_ineq y
  have h05 : (11 : ℝ) ^ 2 ≤ ‖y 0 - y 5‖ ^ 2 := by simpa [octExDistNat] using hge 0 5 (by decide)
  have h14 : (11 : ℝ) ^ 2 ≤ ‖y 1 - y 4‖ ^ 2 := by simpa [octExDistNat] using hge 1 4 (by decide)
  have h23 : (11 : ℝ) ^ 2 ≤ ‖y 2 - y 3‖ ^ 2 := by simpa [octExDistNat] using hge 2 3 (by decide)
  have h01 : ‖y 0 - y 1‖ ^ 2 ≤ (7 : ℝ) ^ 2 := by simpa [octExDistNat] using hle 0 1 (by decide)
  have h04 : ‖y 0 - y 4‖ ^ 2 ≤ (7 : ℝ) ^ 2 := by simpa [octExDistNat] using hle 0 4 (by decide)
  have h25 : ‖y 2 - y 5‖ ^ 2 ≤ (7 : ℝ) ^ 2 := by simpa [octExDistNat] using hle 2 5 (by decide)
  have h35 : ‖y 3 - y 5‖ ^ 2 ≤ (7 : ℝ) ^ 2 := by simpa [octExDistNat] using hle 3 5 (by decide)
  have h12 : ‖y 1 - y 2‖ ^ 2 ≤ (8 : ℝ) ^ 2 := by simpa [octExDistNat] using hle 1 2 (by decide)
  have h13 : ‖y 1 - y 3‖ ^ 2 ≤ (8 : ℝ) ^ 2 := by simpa [octExDistNat] using hle 1 3 (by decide)
  have h24 : ‖y 2 - y 4‖ ^ 2 ≤ (8 : ℝ) ^ 2 := by simpa [octExDistNat] using hle 2 4 (by decide)
  have h34 : ‖y 3 - y 4‖ ^ 2 ≤ (8 : ℝ) ^ 2 := by simpa [octExDistNat] using hle 3 4 (by decide)
  linarith

/-- In every universe `u`, there exists a six-point metric space meeting
`(cycleGraph 4)`-comparison while failing `octahedronGraph`-comparison. Thus $C_4$-comparison does
not imply $O_3$-comparison on general metric spaces without geodesic or length-space
hypotheses. -/
theorem exists_meetsComparison_cycleGraph_four_not_octahedronGraph :
    ∃ (X : Type u) (_ : MetricSpace X),
      (cycleGraph 4).MeetsComparison X ∧ ¬ octahedronGraph.MeetsComparison X :=
  ⟨OctExPt.{u}, octExPtMetricSpace.{u},
    meetsComparison_cycleGraph_four_octEx.{u}, not_meetsComparison_octahedronGraph_octEx.{u}⟩

/-- In every universe `u`, not all metric spaces meeting `(cycleGraph 4)`-comparison also meet
`octahedronGraph`-comparison. -/
theorem not_forall_meetsComparison_cycleGraph_four_imp_octahedronGraph :
    ¬ (∀ (X : Type u) [MetricSpace X],
      (cycleGraph 4).MeetsComparison X → octahedronGraph.MeetsComparison X) := by
  intro h
  obtain ⟨X, _, hC4, hnotO3⟩ := exists_meetsComparison_cycleGraph_four_not_octahedronGraph.{u}
  exact hnotO3 (h X hC4)

end SimpleGraph
