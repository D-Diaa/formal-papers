module

public import PaperLib.AlgebraicTopology.PersistentHomology.MagnitudeHomology.SmallScaleLimit
public import PaperLib.Geometry.MetricMagnitude.Compact
public import PaperLib.GroupTheory.GeometricGroupTheory.MilnorSchwarz
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

/-!
# $\ell_1$-Products, Finite Subsets of $\ell_1^d$, Trees, and Schoenberg's Criterion

This module develops foundational results connecting $\ell_1$-metrics, Euclidean embeddability, and
the small-scale magnitude limit (the one-point property) under standard Lean axioms:

1. **$\ell_1$-products and $\ell_1$-powers (`Metric.L1Prod`, `Metric.L1Pow`)**:
   multiplicativity of Leinster's similarity matrix, weightings, invertibility, metric magnitude
   `Metric.metricMagnitude_l1Prod`, and small-scale magnitude limits
   `Metric.hasSmallScaleMagnitudeLimit_l1Prod`, `Metric.hasSmallScaleMagnitudeLimit_l1Pow`.
2. **One-point property for finite subsets of $\ell_1^d$**:
   `Metric.hasOnePointProperty_finset_piLp_one` and
   `Metric.hasSmallScaleMagnitudeLimit_one_of_isometry_piLp_one`, proved via coordinate boxes and
   $\ell_1$-product multiplicativity from the 1-dimensional $\tanh$ theorem.
3. **Spaces with at most 4 points**: Meckes' 4-point $\ell_1^2$-embedding theorem
   `Metric.exists_isometry_piLp_one_fin_two_of_card_le_four` and the corollary
   `Metric.hasSmallScaleMagnitudeLimit_one_of_card_le_four`.
4. **Finite trees**: isometric embedding of every finite tree into $\ell_1^n$
   (`Metric.exists_isometry_withGraphDist_piLp_one_of_isTree`) via edge-bridge cuts and the
   one-point property `Metric.hasSmallScaleMagnitudeLimit_one_of_isTree`.
5. **Schoenberg's Euclidean embedding criterion (1935, Theorem 1)**:
   `Metric.schoenberg_euclidean_embedding_iff`, characterizing finite metric spaces that embed
   isometrically into `EuclideanSpace ℝ (Fin d)` by conditional negative definiteness of `dist²`,
   with positive (`MagnitudeHomology.TwoPointInt`) and separating negative (`SimpleGraph.starGraph`
   on `Fin 4`, $K_{1, 3}$) witnesses.

## Main declarations

* `Metric.L1Prod`, `Metric.L1Prod.toProdEquiv`, `Metric.L1Prod.dist_eq`,
  `Metric.similarityMatrix_l1Prod`, `Metric.isWeightingVector_l1Prod`,
  `Metric.isUnit_similarityMatrix_l1Prod`, `Metric.metricMagnitude_l1Prod`,
  `Metric.hasSmallScaleMagnitudeLimit_l1Prod`.
* `Metric.L1Pow`, `Metric.L1Pow.toPiEquiv`, `Metric.L1Pow.dist_eq`,
  `Metric.L1Pow.succIsometryEquiv`, `Metric.hasSmallScaleMagnitudeLimit_l1Pow`.
* `Metric.hasSmallScaleMagnitudeLimit_finset_piLp_one`,
  `Metric.hasOnePointProperty_finset_piLp_one`,
  `Metric.hasSmallScaleMagnitudeLimit_one_of_isometry_piLp_one`.
* `Metric.exists_isometry_piLp_one_fin_two_of_card_le_four`,
  `Metric.hasSmallScaleMagnitudeLimit_one_of_card_le_four`.
* `Metric.exists_isometry_withGraphDist_piLp_one_of_isTree`,
  `Metric.hasSmallScaleMagnitudeLimit_one_of_isTree`.
* `Metric.schoenberg_euclidean_embedding_iff`,
  `Metric.exists_isometry_euclideanSpace_twoPointInt`,
  `Metric.isConditionallyNegDef_dist_sq_twoPointInt`,
  `Metric.not_isConditionallyNegDef_dist_sq_starGraph_fin_four`,
  `Metric.not_exists_isometry_euclideanSpace_starGraph_fin_four`,
  `Metric.exists_isometry_piLp_one_fin_three_starGraph_fin_four`,
  `Metric.hasSmallScaleMagnitudeLimit_starGraph_fin_four`.
-/

@[expose] public section

open Filter Matrix Set PaperLib
open scoped Topology RealInnerProductSpace

namespace Metric

/-! ### 1. $\ell_1$-products, $\ell_1$-powers, and multiplicativity of magnitude -/

section L1Product

/-- The $\ell_1$-product of two types `X` and `Y`, carrying the sum metric
`dist p q = dist p.fst q.fst + dist p.snd q.snd`. -/
@[ext]
structure L1Prod (X Y : Type*) where
  /-- First coordinate in `X`. -/
  fst : X
  /-- Second coordinate in `Y`. -/
  snd : Y
  deriving DecidableEq

namespace L1Prod

/-- Bundled equivalence `L1Prod X Y ≃ X × Y`. -/
def toProdEquiv (X Y : Type*) : L1Prod X Y ≃ X × Y where
  toFun p := (p.fst, p.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
lemma toProdEquiv_apply {X Y : Type*} (p : L1Prod X Y) :
    toProdEquiv X Y p = (p.fst, p.snd) := rfl

@[simp, grind =]
lemma toProdEquiv_symm_apply {X Y : Type*} (p : X × Y) :
    (toProdEquiv X Y).symm p = ⟨p.1, p.2⟩ := rfl

/-- `Fintype` instance on `Metric.L1Prod X Y` transported from `X × Y`. -/
instance instFintype {X Y : Type*} [Fintype X] [Fintype Y] : Fintype (L1Prod X Y) :=
  Fintype.ofEquiv (X × Y) (toProdEquiv X Y).symm

/-- `Nonempty` instance on `Metric.L1Prod X Y` when both factors are nonempty. -/
instance instNonempty {X Y : Type*} [hX : Nonempty X] [hY : Nonempty Y] :
    Nonempty (L1Prod X Y) :=
  ⟨⟨hX.some, hY.some⟩⟩

/-- Cardinality of `Metric.L1Prod X Y` equals `Fintype.card X * Fintype.card Y`. -/
@[simp]
theorem card {X Y : Type*} [Fintype X] [Fintype Y] :
    Fintype.card (L1Prod X Y) = Fintype.card X * Fintype.card Y := by
  rw [Fintype.card_congr (toProdEquiv X Y), Fintype.card_prod]

/-- Explicit `PseudoMetricSpace` instance on `Metric.L1Prod X Y` with $\ell_1$-sum distance. -/
noncomputable instance instPseudoMetricSpace {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] : PseudoMetricSpace (L1Prod X Y) where
  dist p q := dist p.fst q.fst + dist p.snd q.snd
  dist_self p := by simp
  dist_comm p q := by simp only [dist_comm]
  dist_triangle p q r :=
    (add_le_add (dist_triangle p.fst q.fst r.fst) (dist_triangle p.snd q.snd r.snd)).trans_eq
      (add_add_add_comm _ _ _ _)

/-- Definitional evaluation of `dist` on `Metric.L1Prod X Y`. -/
@[simp, grind =]
lemma dist_eq {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (p q : L1Prod X Y) :
    dist p q = dist p.fst q.fst + dist p.snd q.snd := rfl

lemma dist_def {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (p q : L1Prod X Y) :
    dist p q = dist p.fst q.fst + dist p.snd q.snd := rfl

/-- Explicit `MetricSpace` instance on `Metric.L1Prod X Y` with $\ell_1$-sum distance. -/
noncomputable instance instMetricSpace {X Y : Type*} [MetricSpace X] [MetricSpace Y] :
    MetricSpace (L1Prod X Y) where
  eq_of_dist_eq_zero {p q} h := by
    rw [dist_eq] at h
    have h1 : 0 ≤ dist p.fst q.fst := dist_nonneg
    have h2 : 0 ≤ dist p.snd q.snd := dist_nonneg
    exact L1Prod.ext (dist_eq_zero.mp (by linarith)) (dist_eq_zero.mp (by linarith))

end L1Prod

private lemma sum_l1Prod {X Y : Type*} [Fintype X] [Fintype Y] (f : L1Prod X Y → ℝ) :
    (∑ p : L1Prod X Y, f p) = ∑ x : X, ∑ y : Y, f ⟨x, y⟩ := by
  have h1 : (∑ p : L1Prod X Y, f p) = ∑ p : X × Y, f ⟨p.1, p.2⟩ :=
    Fintype.sum_equiv (L1Prod.toProdEquiv X Y) f (fun p ↦ f ⟨p.1, p.2⟩) fun _ ↦ rfl
  rw [h1, Fintype.sum_prod_type]

/-- For `0 < q`, Leinster's similarity matrix on `Metric.L1Prod X Y` factors entrywise as the
product of the similarity matrices of `X` and `Y`. -/
theorem similarityMatrix_l1Prod {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {q : ℝ} (hq : 0 < q) (p₁ p₂ : L1Prod X Y) :
    MagnitudeHomology.similarityMatrix (L1Prod X Y) q p₁ p₂ =
      MagnitudeHomology.similarityMatrix X q p₁.fst p₂.fst *
        MagnitudeHomology.similarityMatrix Y q p₁.snd p₂.snd := by
  simp only [MagnitudeHomology.similarityMatrix_apply, L1Prod.dist_eq, Real.rpow_add hq]

/-- For `0 < q`, the entrywise product of weightings on `X` and `Y` is a weighting on
`Metric.L1Prod X Y`. -/
theorem isWeightingVector_l1Prod {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [Fintype X] [Fintype Y] {q : ℝ} (hq : 0 < q) {wX : X → ℝ} {wY : Y → ℝ}
    (hwX : MagnitudeHomology.IsWeightingVector q wX)
    (hwY : MagnitudeHomology.IsWeightingVector q wY) :
    MagnitudeHomology.IsWeightingVector (X := L1Prod X Y) q (fun p ↦ wX p.fst * wY p.snd) := by
  rw [MagnitudeHomology.isWeightingVector_iff_sum] at hwX hwY ⊢
  intro p
  rw [sum_l1Prod]
  have hterm : ∀ x : X, ∀ y : Y,
      q ^ dist p ⟨x, y⟩ * (wX x * wY y) = (q ^ dist p.fst x * wX x) * (q ^ dist p.snd y * wY y) :=
    fun x y ↦ by rw [L1Prod.dist_eq, Real.rpow_add hq]; ring
  simp_rw [hterm, ← Finset.mul_sum, hwY p.snd, mul_one, hwX p.fst]

/-- For `0 < q`, if the similarity matrices of `X` and `Y` at scale `q` are invertible, then so is
the similarity matrix of `Metric.L1Prod X Y`. -/
theorem isUnit_similarityMatrix_l1Prod {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] {q : ℝ} (hq : 0 < q)
    (huX : IsUnit (MagnitudeHomology.similarityMatrix X q))
    (huY : IsUnit (MagnitudeHomology.similarityMatrix Y q)) :
    IsUnit (MagnitudeHomology.similarityMatrix (L1Prod X Y) q) := by
  let ZX := MagnitudeHomology.similarityMatrix X q
  let ZY := MagnitudeHomology.similarityMatrix Y q
  let Z := MagnitudeHomology.similarityMatrix (L1Prod X Y) q
  let B : Matrix (L1Prod X Y) (L1Prod X Y) ℝ :=
    Matrix.of fun p₁ p₂ ↦ ZX⁻¹ p₁.fst p₂.fst * ZY⁻¹ p₁.snd p₂.snd
  have hZX : ZX * ZX⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp huX)
  have hZY : ZY * ZY⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp huY)
  have hmul : Z * B = 1 := by
    ext p₁ p₂
    rw [Matrix.mul_apply, sum_l1Prod]
    have hsum : (∑ x : X, ∑ y : Y, Z p₁ ⟨x, y⟩ * B ⟨x, y⟩ p₂) =
        (∑ x : X, ZX p₁.fst x * ZX⁻¹ x p₂.fst) * (∑ y : Y, ZY p₁.snd y * ZY⁻¹ y p₂.snd) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp only [Z, B, Matrix.of_apply]
      rw [similarityMatrix_l1Prod hq]
      ring
    rw [hsum, ← Matrix.mul_apply, ← Matrix.mul_apply, hZX, hZY]
    by_cases hp : p₁ = p₂
    · subst hp; simp
    · simp only [Matrix.one_apply, hp, ↓reduceIte]
      by_cases h1 : p₁.fst = p₂.fst
      · have h2 : p₁.snd ≠ p₂.snd := fun h ↦ hp (L1Prod.ext h1 h)
        simp [h1, h2]
      · simp [h1]
  exact ⟨⟨Z, B, hmul, mul_eq_one_comm.mp hmul⟩, rfl⟩

/-- Multiplicativity of `MagnitudeHomology.metricMagnitude` under $\ell_1$-products: for `0 < q`,
if `Z_{X, q}` and `Z_{Y, q}` are invertible, then
`metricMagnitude (L1Prod X Y) q = metricMagnitude X q * metricMagnitude Y q`. -/
theorem metricMagnitude_l1Prod {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] {q : ℝ} (hq : 0 < q)
    (huX : IsUnit (MagnitudeHomology.similarityMatrix X q))
    (huY : IsUnit (MagnitudeHomology.similarityMatrix Y q)) :
    MagnitudeHomology.metricMagnitude (L1Prod X Y) q =
      MagnitudeHomology.metricMagnitude X q * MagnitudeHomology.metricMagnitude Y q := by
  let wX := (MagnitudeHomology.similarityMatrix X q)⁻¹.mulVec 1
  let wY := (MagnitudeHomology.similarityMatrix Y q)⁻¹.mulVec 1
  have hwX := MagnitudeHomology.isWeightingVector_inv_mulVec_one huX
  have hwY := MagnitudeHomology.isWeightingVector_inv_mulVec_one huY
  have huXY := isUnit_similarityMatrix_l1Prod hq huX huY
  have hwXY := isWeightingVector_l1Prod hq hwX hwY
  rw [MagnitudeHomology.metricMagnitude_eq_sum_of_isWeightingVector huXY hwXY,
    MagnitudeHomology.metricMagnitude_eq_sum_of_isWeightingVector huX hwX,
    MagnitudeHomology.metricMagnitude_eq_sum_of_isWeightingVector huY hwY,
    sum_l1Prod, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hmul : (∑ y : Y, wX x * wY y) = wX x * ∑ y : Y, wY y := (Finset.mul_sum _ _ _).symm
  exact hmul

/-- Multiplicativity of small-scale magnitude limits under $\ell_1$-products of finite metric
spaces. -/
theorem hasSmallScaleMagnitudeLimit_l1Prod {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] {L₁ L₂ : ℝ}
    (hX : MagnitudeHomology.HasSmallScaleMagnitudeLimit X L₁)
    (hY : MagnitudeHomology.HasSmallScaleMagnitudeLimit Y L₂) :
    MagnitudeHomology.HasSmallScaleMagnitudeLimit (L1Prod X Y) (L₁ * L₂) := by
  rw [MagnitudeHomology.hasSmallScaleMagnitudeLimit_iff] at hX hY ⊢
  obtain ⟨tX, htX, huX⟩ := MagnitudeHomology.exists_pos_isUnit_similarityMatrix_exp X
  obtain ⟨tY, htY, huY⟩ := MagnitudeHomology.exists_pos_isUnit_similarityMatrix_exp Y
  refine (hX.mul hY).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min htX htY)] with t ht
  exact (metricMagnitude_l1Prod (Real.exp_pos (-t))
    (huX t ht.1 (ht.2.trans_le (min_le_left _ _)))
    (huY t ht.1 (ht.2.trans_le (min_le_right _ _)))).symm

/-- Iterated $\ell_1$-power `L1Pow X n`, wrapping `Fin n → X` with the sum metric
`dist u v = ∑ i, dist (u.toFun i) (v.toFun i)`. -/
@[ext]
structure L1Pow (X : Type*) (n : ℕ) where
  /-- Coordinate tuple in `Fin n → X`. -/
  toFun : Fin n → X
  deriving DecidableEq

namespace L1Pow

/-- Bundled equivalence `L1Pow X n ≃ (Fin n → X)`. -/
def toPiEquiv (X : Type*) (n : ℕ) : L1Pow X n ≃ (Fin n → X) where
  toFun u := u.toFun
  invFun u := ⟨u⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
lemma toPiEquiv_apply {X : Type*} {n : ℕ} (u : L1Pow X n) :
    toPiEquiv X n u = u.toFun := rfl

@[simp, grind =]
lemma toPiEquiv_symm_apply {X : Type*} {n : ℕ} (u : Fin n → X) :
    (toPiEquiv X n).symm u = ⟨u⟩ := rfl

/-- `Fintype` instance on `Metric.L1Pow X n` transported from `Fin n → X`. -/
instance instFintype {X : Type*} [Fintype X] (n : ℕ) : Fintype (L1Pow X n) :=
  Fintype.ofEquiv (Fin n → X) (toPiEquiv X n).symm

/-- `Nonempty` instance on `Metric.L1Pow X n` when `X` is nonempty. -/
instance instNonempty {X : Type*} [hX : Nonempty X] (n : ℕ) : Nonempty (L1Pow X n) :=
  ⟨⟨fun _ ↦ hX.some⟩⟩

/-- `L1Pow X 0` is uniquely inhabited. -/
instance instUniqueZero {X : Type*} : Unique (L1Pow X 0) where
  default := ⟨Fin.elim0⟩
  uniq _ := L1Pow.ext (funext fun i ↦ Fin.elim0 i)

/-- Explicit `PseudoMetricSpace` instance on `Metric.L1Pow X n`. -/
noncomputable instance instPseudoMetricSpace {X : Type*} [PseudoMetricSpace X] (n : ℕ) :
    PseudoMetricSpace (L1Pow X n) where
  dist u v := ∑ i : Fin n, dist (u.toFun i) (v.toFun i)
  dist_self _ := by simp
  dist_comm u v := by simp only [dist_comm]
  dist_triangle u v w := by
    simpa only [Finset.sum_add_distrib] using
      Finset.sum_le_sum fun i _ ↦ dist_triangle (u.toFun i) (v.toFun i) (w.toFun i)

/-- Explicit `MetricSpace` instance on `Metric.L1Pow X n`. -/
noncomputable instance instMetricSpace {X : Type*} [MetricSpace X] (n : ℕ) :
    MetricSpace (L1Pow X n) where
  eq_of_dist_eq_zero {u v} h := by
    have h0 : ∀ i ∈ (Finset.univ : Finset (Fin n)), dist (u.toFun i) (v.toFun i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ dist_nonneg).mp h
    exact L1Pow.ext (funext fun i ↦ dist_eq_zero.mp (h0 i (Finset.mem_univ i)))

/-- Definitional evaluation of `dist` on `Metric.L1Pow X n`. -/
@[simp, grind =]
lemma dist_eq {X : Type*} [PseudoMetricSpace X] {n : ℕ} (u v : L1Pow X n) :
    dist u v = ∑ i : Fin n, dist (u.toFun i) (v.toFun i) := rfl

lemma dist_def {X : Type*} [PseudoMetricSpace X] {n : ℕ} (u v : L1Pow X n) :
    dist u v = ∑ i : Fin n, dist (u.toFun i) (v.toFun i) := rfl

/-- Canonical isometric equivalence `L1Pow X (n + 1) ≃ᵢ L1Prod X (L1Pow X n)`. -/
def succIsometryEquiv (X : Type*) [PseudoMetricSpace X] (n : ℕ) :
    L1Pow X (n + 1) ≃ᵢ L1Prod X (L1Pow X n) where
  toFun u := ⟨u.toFun 0, ⟨fun i ↦ u.toFun i.succ⟩⟩
  invFun p := ⟨Fin.cons p.fst p.snd.toFun⟩
  left_inv u := L1Pow.ext (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)
  right_inv p := L1Prod.ext rfl (L1Pow.ext (funext fun _ ↦ rfl))
  isometry_toFun := Isometry.of_dist_eq fun u v ↦ by
    simp only [L1Prod.dist_eq, L1Pow.dist_eq, Fin.sum_univ_succ]

end L1Pow

private lemma hasSmallScaleMagnitudeLimit_iff_of_isometryEquiv {A B : Type*}
    [PseudoMetricSpace A] [PseudoMetricSpace B] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (e : A ≃ᵢ B) (L : ℝ) :
    MagnitudeHomology.HasSmallScaleMagnitudeLimit A L ↔
      MagnitudeHomology.HasSmallScaleMagnitudeLimit B L := by
  have hmag : ∀ q : ℝ, MagnitudeHomology.metricMagnitude A q =
      MagnitudeHomology.metricMagnitude B q := by
    intro q
    have hsub : MagnitudeHomology.similarityMatrix A q =
        (MagnitudeHomology.similarityMatrix B q).submatrix e.toEquiv e.toEquiv := by
      ext x y
      simp only [MagnitudeHomology.similarityMatrix_apply, Matrix.submatrix_apply,
        IsometryEquiv.coe_toEquiv, e.dist_eq]
    rw [MagnitudeHomology.metricMagnitude_def, MagnitudeHomology.metricMagnitude_def, hsub,
      Matrix.inv_submatrix_equiv (MagnitudeHomology.similarityMatrix B q) e.toEquiv e.toEquiv]
    change (∑ x : A, ∑ y : A,
        (MagnitudeHomology.similarityMatrix B q)⁻¹ (e.toEquiv x) (e.toEquiv y)) =
      ∑ x : B, ∑ y : B, (MagnitudeHomology.similarityMatrix B q)⁻¹ x y
    calc ∑ x : A, ∑ y : A, (MagnitudeHomology.similarityMatrix B q)⁻¹ (e.toEquiv x) (e.toEquiv y)
        = ∑ x : A, ∑ y : B, (MagnitudeHomology.similarityMatrix B q)⁻¹ (e.toEquiv x) y :=
            Finset.sum_congr rfl fun x _ ↦ e.toEquiv.sum_comp
              (fun y ↦ (MagnitudeHomology.similarityMatrix B q)⁻¹ (e.toEquiv x) y)
      _ = ∑ x : B, ∑ y : B, (MagnitudeHomology.similarityMatrix B q)⁻¹ x y :=
            e.toEquiv.sum_comp
              (fun x ↦ ∑ y : B, (MagnitudeHomology.similarityMatrix B q)⁻¹ x y)
  simp only [MagnitudeHomology.hasSmallScaleMagnitudeLimit_iff, hmag]

private lemma metricMagnitude_of_unique {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    [DecidableEq Z] [Unique Z] (q : ℝ) :
    MagnitudeHomology.metricMagnitude Z q = 1 := by
  have hZ : MagnitudeHomology.similarityMatrix Z q = 1 := by
    ext x y
    rw [Subsingleton.elim x y]
    simp
  rw [MagnitudeHomology.metricMagnitude_def, hZ, inv_one]
  simp

/-- Small-scale magnitude limit of iterated $\ell_1$-powers: if `X` has small-scale magnitude
limit `L`, then `Metric.L1Pow X n` has small-scale magnitude limit `L ^ n`. -/
theorem hasSmallScaleMagnitudeLimit_l1Pow {X : Type*} [MetricSpace X] [Fintype X]
    [DecidableEq X] {L : ℝ} (hX : MagnitudeHomology.HasSmallScaleMagnitudeLimit X L) (n : ℕ) :
    MagnitudeHomology.HasSmallScaleMagnitudeLimit (L1Pow X n) (L ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, MagnitudeHomology.hasSmallScaleMagnitudeLimit_iff]
    exact tendsto_const_nhds.congr fun t ↦ (metricMagnitude_of_unique _).symm
  | succ k ih =>
    rw [pow_succ', (hasSmallScaleMagnitudeLimit_iff_of_isometryEquiv
      (L1Pow.succIsometryEquiv X k) _)]
    exact hasSmallScaleMagnitudeLimit_l1Prod hX ih

end L1Product

/-! ### 2. One-point property for every finite subset of $\ell_1^d$ -/

section L1FiniteSubsets

private noncomputable def boxFinset {d : ℕ} (Fs : Fin d → Finset ℝ) :
    Finset (PiLp 1 (fun _ : Fin d ↦ ℝ)) :=
  (Fintype.piFinset Fs).map ⟨WithLp.toLp 1, WithLp.toLp_injective 1⟩

private lemma mem_boxFinset {d : ℕ} (Fs : Fin d → Finset ℝ) (x : PiLp 1 (fun _ : Fin d ↦ ℝ)) :
    x ∈ boxFinset Fs ↔ ∀ i : Fin d, x i ∈ Fs i := by
  simp only [boxFinset, Finset.mem_map, Function.Embedding.coeFn_mk, Fintype.mem_piFinset]
  constructor
  · rintro ⟨f, hf, rfl⟩ i
    exact hf i
  · intro hx
    exact ⟨x.ofLp, hx, rfl⟩

private noncomputable def boxSuccIsometryEquiv {k : ℕ} (Fs : Fin (k + 1) → Finset ℝ) :
    ↥(boxFinset Fs) ≃ᵢ L1Prod ↥(Fs 0) ↥(boxFinset (fun i : Fin k ↦ Fs i.succ)) where
  toFun x :=
    ⟨⟨x.1 0, (mem_boxFinset Fs x.1).mp x.2 0⟩,
     ⟨WithLp.toLp 1 (fun i ↦ x.1 i.succ),
      (mem_boxFinset _ _).mpr fun i ↦ (mem_boxFinset Fs x.1).mp x.2 i.succ⟩⟩
  invFun p :=
    ⟨WithLp.toLp 1 (Fin.cons p.fst.1 (fun i ↦ p.snd.1 i)),
     (mem_boxFinset Fs _).mpr fun i ↦ Fin.cases p.fst.2
       (fun j ↦ (mem_boxFinset _ _).mp p.snd.2 j) i⟩
  left_inv x := Subtype.ext <| PiLp.ext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
  right_inv p := L1Prod.ext (Subtype.ext rfl) (Subtype.ext <| PiLp.ext fun _ ↦ rfl)
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    rw [L1Prod.dist_eq, Subtype.dist_eq, Subtype.dist_eq, Subtype.dist_eq,
      PiLp.dist_eq_of_L1, PiLp.dist_eq_of_L1, Fin.sum_univ_succ]

private lemma hasSmallScaleMagnitudeLimit_boxFinset {d : ℕ} (Fs : Fin d → Finset ℝ)
    (hFs : ∀ i, (Fs i).Nonempty) :
    MagnitudeHomology.HasSmallScaleMagnitudeLimit (↥(boxFinset Fs)) 1 := by
  induction d with
  | zero =>
    have : Unique ↥(boxFinset Fs) :=
      ⟨⟨⟨WithLp.toLp 1 Fin.elim0, (mem_boxFinset Fs _).mpr fun i ↦ Fin.elim0 i⟩⟩,
       fun x ↦ Subtype.ext <| PiLp.ext fun i ↦ Fin.elim0 i⟩
    rw [MagnitudeHomology.hasSmallScaleMagnitudeLimit_iff]
    exact tendsto_const_nhds.congr fun t ↦ (metricMagnitude_of_unique _).symm
  | succ k ih =>
    have h0 : MagnitudeHomology.HasSmallScaleMagnitudeLimit ↥(Fs 0) 1 := by
      refine (hasOnePointProperty_finset_iff_hasSmallScaleMagnitudeLimit (hFs 0) ?_).mp
        (hasOnePointProperty_finset_real (hFs 0))
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact isPosDefAt_real ht
    have hk : MagnitudeHomology.HasSmallScaleMagnitudeLimit
        (↥(boxFinset (fun i : Fin k ↦ Fs i.succ))) 1 :=
      ih (fun i ↦ Fs i.succ) (fun i ↦ hFs i.succ)
    rw [hasSmallScaleMagnitudeLimit_iff_of_isometryEquiv (boxSuccIsometryEquiv Fs) 1,
      ← one_mul (1 : ℝ)]
    exact hasSmallScaleMagnitudeLimit_l1Prod h0 hk

/-- Every nonempty finite subset `F` of $\ell_1^d$ (`PiLp 1 (fun _ : Fin d ↦ ℝ)`) has small-scale
magnitude limit `1` (`MagnitudeHomology.HasSmallScaleMagnitudeLimit ↥F 1`). -/
theorem hasSmallScaleMagnitudeLimit_finset_piLp_one {d : ℕ}
    {F : Finset (PiLp 1 (fun _ : Fin d ↦ ℝ))} (hF : F.Nonempty) :
    MagnitudeHomology.HasSmallScaleMagnitudeLimit (↥F) 1 := by
  classical
  let Fs : Fin d → Finset ℝ := fun i ↦ F.image (fun x ↦ x i)
  have hFs : ∀ i, (Fs i).Nonempty := fun i ↦ hF.image (fun x ↦ x i)
  let B : Finset (PiLp 1 (fun _ : Fin d ↦ ℝ)) := boxFinset Fs
  have hBne : B.Nonempty := by
    obtain ⟨x, hx⟩ := hF
    exact ⟨x, (mem_boxFinset Fs x).mpr fun i ↦ Finset.mem_image_of_mem _ hx⟩
  have hFB : (F : Set (PiLp 1 (fun _ : Fin d ↦ ℝ))) ⊆ B := fun x hx ↦
    Finset.mem_coe.mpr ((mem_boxFinset Fs x).mpr fun i ↦ Finset.mem_image_of_mem _ hx)
  have hpd : ∀ᶠ t in 𝓝[>] (0 : ℝ), IsPosDefAt (PiLp 1 (fun _ : Fin d ↦ ℝ)) t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact isPosDefAt_piLp_one d ht
  have hBopp : HasOnePointProperty (B : Set (PiLp 1 (fun _ : Fin d ↦ ℝ))) :=
    (hasOnePointProperty_finset_iff_hasSmallScaleMagnitudeLimit hBne hpd).mpr
      (hasSmallScaleMagnitudeLimit_boxFinset Fs hFs)
  exact (hasOnePointProperty_finset_iff_hasSmallScaleMagnitudeLimit hF hpd).mp
    (hasOnePointProperty_mono hFB (Finset.coe_nonempty.mpr hF) hBopp)

/-- Every nonempty finite subset `F` of $\ell_1^d$ (`PiLp 1 (fun _ : Fin d ↦ ℝ)`) has the
one-point property (`Metric.HasOnePointProperty`). -/
theorem hasOnePointProperty_finset_piLp_one {d : ℕ}
    {F : Finset (PiLp 1 (fun _ : Fin d ↦ ℝ))} (hF : F.Nonempty) :
    HasOnePointProperty (F : Set (PiLp 1 (fun _ : Fin d ↦ ℝ))) := by
  classical
  refine (hasOnePointProperty_finset_iff_hasSmallScaleMagnitudeLimit hF ?_).mpr
    (hasSmallScaleMagnitudeLimit_finset_piLp_one hF)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact isPosDefAt_piLp_one d ht

/-- Every nonempty finite metric space admitting an isometric embedding into $\ell_1^d$ has
small-scale magnitude limit `1`. -/
theorem hasSmallScaleMagnitudeLimit_one_of_isometry_piLp_one {X : Type*} [MetricSpace X]
    [Fintype X] [DecidableEq X] [Nonempty X] {d : ℕ}
    {f : X → PiLp 1 (fun _ : Fin d ↦ ℝ)} (hf : Isometry f) :
    MagnitudeHomology.HasSmallScaleMagnitudeLimit X 1 := by
  let F : Finset (PiLp 1 (fun _ : Fin d ↦ ℝ)) := Finset.univ.image f
  have hF : F.Nonempty := Finset.univ_nonempty.image f
  let e : X ≃ᵢ ↥F :=
    { toFun := fun x ↦ ⟨f x, Finset.mem_image_of_mem f (Finset.mem_univ x)⟩
      invFun := fun y ↦ (Finset.mem_image.mp y.2).choose
      left_inv := fun x ↦ hf.injective
        (Finset.mem_image.mp (Finset.mem_image_of_mem f (Finset.mem_univ x))).choose_spec.2
      right_inv := fun y ↦ Subtype.ext (Finset.mem_image.mp y.2).choose_spec.2
      isometry_toFun := Isometry.of_dist_eq fun x y ↦ hf.dist_eq x y }
  rw [hasSmallScaleMagnitudeLimit_iff_of_isometryEquiv e 1]
  exact hasSmallScaleMagnitudeLimit_finset_piLp_one hF

end L1FiniteSubsets

/-! ### 3. Isometric embedding of spaces with at most 4 points into $\ell_1^2$ -/

section CardLeFour

private noncomputable def fourPointL1Embed {X : Type*} [PseudoMetricSpace X]
    (a b c d : X) : Fin 4 → PiLp 1 (fun _ : Fin 2 ↦ ℝ) :=
  let w₁ : ℝ := (dist a c + dist b d - dist a b - dist c d) / 2
  let w₂ : ℝ := (dist a c + dist b d - dist a d - dist b c) / 2
  let ra : ℝ := (dist a b + dist a d - dist b d) / 2
  let rb : ℝ := (dist a b + dist b c - dist a c) / 2
  let rc : ℝ := (dist b c + dist c d - dist b d) / 2
  let rd : ℝ := (dist a d + dist c d - dist a c) / 2
  ![WithLp.toLp 1 ![-ra, 0],
    WithLp.toLp 1 ![0, rb + w₂],
    WithLp.toLp 1 ![rc + w₁, w₂],
    WithLp.toLp 1 ![w₁, -rd]]

private lemma fourPointL1Embed_dist_eq {X : Type*} [PseudoMetricSpace X]
    {a b c d : X}
    (h1 : dist a b + dist c d ≤ dist a c + dist b d)
    (h2 : dist a d + dist b c ≤ dist a c + dist b d) (i j : Fin 4) :
    dist (fourPointL1Embed a b c d i) (fourPointL1Embed a b c d j) =
      dist (![a, b, c, d] i) (![a, b, c, d] j) := by
  let w₁ : ℝ := (dist a c + dist b d - dist a b - dist c d) / 2
  let w₂ : ℝ := (dist a c + dist b d - dist a d - dist b c) / 2
  let ra : ℝ := (dist a b + dist a d - dist b d) / 2
  let rb : ℝ := (dist a b + dist b c - dist a c) / 2
  let rc : ℝ := (dist b c + dist c d - dist b d) / 2
  let rd : ℝ := (dist a d + dist c d - dist a c) / 2
  have hw₁ : 0 ≤ w₁ := by dsimp [w₁]; linarith
  have hw₂ : 0 ≤ w₂ := by dsimp [w₂]; linarith
  have hra : 0 ≤ ra := by dsimp [ra]; linarith [dist_triangle b a d, dist_comm b a]
  have hrb : 0 ≤ rb := by dsimp [rb]; linarith [dist_triangle a b c]
  have hrc : 0 ≤ rc := by dsimp [rc]; linarith [dist_triangle b c d]
  have hrd : 0 ≤ rd := by dsimp [rd]; linarith [dist_triangle a d c, dist_comm d c]
  have h_ab : ra + rb + w₂ = dist a b := by dsimp [ra, rb, w₂]; ring
  have h_ac : ra + rc + w₁ + w₂ = dist a c := by dsimp [ra, rc, w₁, w₂]; ring
  have h_ad : ra + w₁ + rd = dist a d := by dsimp [ra, w₁, rd]; ring
  have h_bc : rc + w₁ + rb = dist b c := by dsimp [rc, w₁, rb]; ring
  have h_bd : w₁ + rb + w₂ + rd = dist b d := by dsimp [w₁, rb, w₂, rd]; ring
  have h_cd : rc + w₂ + rd = dist c d := by dsimp [rc, w₂, rd]; ring
  have h01 : dist (fourPointL1Embed a b c d 0) (fourPointL1Embed a b c d 1) = dist a b := by
    change dist (WithLp.toLp 1 ![-ra, 0]) (WithLp.toLp 1 ![0, rb + w₂]) = dist a b
    rw [PiLp.dist_eq_of_L1, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sub_zero, zero_sub,
      abs_neg, abs_of_nonneg hra, abs_of_nonneg (add_nonneg hrb hw₂)]
    linarith
  have h02 : dist (fourPointL1Embed a b c d 0) (fourPointL1Embed a b c d 2) = dist a c := by
    change dist (WithLp.toLp 1 ![-ra, 0]) (WithLp.toLp 1 ![rc + w₁, w₂]) = dist a c
    rw [PiLp.dist_eq_of_L1, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, zero_sub, abs_neg,
      show -ra - (rc + w₁) = -(ra + (rc + w₁)) by ring,
      abs_of_nonneg (add_nonneg hra (add_nonneg hrc hw₁)), abs_of_nonneg hw₂]
    linarith
  have h03 : dist (fourPointL1Embed a b c d 0) (fourPointL1Embed a b c d 3) = dist a d := by
    change dist (WithLp.toLp 1 ![-ra, 0]) (WithLp.toLp 1 ![w₁, -rd]) = dist a d
    rw [PiLp.dist_eq_of_L1, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, zero_sub, abs_neg,
      show -ra - w₁ = -(ra + w₁) by ring, abs_of_nonneg (add_nonneg hra hw₁), abs_of_nonneg hrd]
    linarith
  have h12 : dist (fourPointL1Embed a b c d 1) (fourPointL1Embed a b c d 2) = dist b c := by
    change dist (WithLp.toLp 1 ![0, rb + w₂]) (WithLp.toLp 1 ![rc + w₁, w₂]) = dist b c
    rw [PiLp.dist_eq_of_L1, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, zero_sub, abs_neg,
      add_sub_cancel_right, abs_of_nonneg (add_nonneg hrc hw₁), abs_of_nonneg hrb]
    linarith
  have h13 : dist (fourPointL1Embed a b c d 1) (fourPointL1Embed a b c d 3) = dist b d := by
    change dist (WithLp.toLp 1 ![0, rb + w₂]) (WithLp.toLp 1 ![w₁, -rd]) = dist b d
    rw [PiLp.dist_eq_of_L1, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, zero_sub, abs_neg,
      sub_neg_eq_add, abs_of_nonneg hw₁, abs_of_nonneg (add_nonneg (add_nonneg hrb hw₂) hrd)]
    linarith
  have h23 : dist (fourPointL1Embed a b c d 2) (fourPointL1Embed a b c d 3) = dist c d := by
    change dist (WithLp.toLp 1 ![rc + w₁, w₂]) (WithLp.toLp 1 ![w₁, -rd]) = dist c d
    rw [PiLp.dist_eq_of_L1, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, add_sub_cancel_right,
      sub_neg_eq_add, abs_of_nonneg hrc, abs_of_nonneg (add_nonneg hw₂ hrd)]
    linarith
  have h_eq : ∀ k l : Fin 4, k = l →
      dist (fourPointL1Embed a b c d k) (fourPointL1Embed a b c d l) =
        dist (![a, b, c, d] k) (![a, b, c, d] l) := fun _ _ hkl ↦ by subst hkl; simp
  fin_cases i <;> fin_cases j
  · exact h_eq 0 0 rfl
  · exact h01
  · exact h02
  · exact h03
  · change dist (fourPointL1Embed a b c d 1) (fourPointL1Embed a b c d 0) = dist b a
    rw [dist_comm, h01, dist_comm]
  · exact h_eq 1 1 rfl
  · exact h12
  · exact h13
  · change dist (fourPointL1Embed a b c d 2) (fourPointL1Embed a b c d 0) = dist c a
    rw [dist_comm, h02, dist_comm]
  · change dist (fourPointL1Embed a b c d 2) (fourPointL1Embed a b c d 1) = dist c b
    rw [dist_comm, h12, dist_comm]
  · exact h_eq 2 2 rfl
  · exact h23
  · change dist (fourPointL1Embed a b c d 3) (fourPointL1Embed a b c d 0) = dist d a
    rw [dist_comm, h03, dist_comm]
  · change dist (fourPointL1Embed a b c d 3) (fourPointL1Embed a b c d 1) = dist d b
    rw [dist_comm, h13, dist_comm]
  · change dist (fourPointL1Embed a b c d 3) (fourPointL1Embed a b c d 2) = dist d c
    rw [dist_comm, h23, dist_comm]
  · exact h_eq 3 3 rfl

private lemma exists_fourPoint_isometry_of_surj {X : Type*} [MetricSpace X] (p : Fin 4 → X)
    (hsurj : Function.Surjective p) :
    ∃ f : X → PiLp 1 (fun _ : Fin 2 ↦ ℝ), Isometry f := by
  classical
  have exists_ordered : ∃ q : Fin 4 → X, Function.Surjective q ∧
      dist (q 0) (q 1) + dist (q 2) (q 3) ≤ dist (q 0) (q 2) + dist (q 1) (q 3) ∧
      dist (q 0) (q 3) + dist (q 1) (q 2) ≤ dist (q 0) (q 2) + dist (q 1) (q 3) := by
    let x0 := p 0; let x1 := p 1; let x2 := p 2; let x3 := p 3
    have hx : ∀ x : X, x = x0 ∨ x = x1 ∨ x = x2 ∨ x = x3 := by
      intro x; obtain ⟨i, rfl⟩ := hsurj x; fin_cases i <;> simp [x0, x1, x2, x3]
    rcases le_total (dist x0 x1 + dist x2 x3) (dist x0 x2 + dist x1 x3) with h12 | h21
    · rcases le_total (dist x0 x3 + dist x1 x2) (dist x0 x2 + dist x1 x3) with h32 | h23
      · refine ⟨![x0, x1, x2, x3], fun x ↦ ?_, h12, h32⟩
        rcases hx x with rfl | rfl | rfl | rfl
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
      · refine ⟨![x0, x1, x3, x2], fun x ↦ ?_, ?_, ?_⟩
        · rcases hx x with rfl | rfl | rfl | rfl
          exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩]
        · simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
            (show dist x0 x1 + dist x3 x2 ≤ dist x0 x3 + dist x1 x2 by
              rw [dist_comm x3 x2]; exact h12.trans h23)
        · simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
            (show dist x0 x2 + dist x1 x3 ≤ dist x0 x3 + dist x1 x2 by exact h23)
    · rcases le_total (dist x0 x3 + dist x1 x2) (dist x0 x1 + dist x2 x3) with h31 | h13
      · refine ⟨![x0, x2, x1, x3], fun x ↦ ?_, ?_, ?_⟩
        · rcases hx x with rfl | rfl | rfl | rfl
          exacts [⟨0, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, ⟨3, rfl⟩]
        · simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
            (show dist x0 x2 + dist x1 x3 ≤ dist x0 x1 + dist x2 x3 by exact h21)
        · simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
            (show dist x0 x3 + dist x2 x1 ≤ dist x0 x1 + dist x2 x3 by
              rw [dist_comm x2 x1]; exact h31)
      · refine ⟨![x0, x1, x3, x2], fun x ↦ ?_, ?_, ?_⟩
        · rcases hx x with rfl | rfl | rfl | rfl
          exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩]
        · simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
            (show dist x0 x1 + dist x3 x2 ≤ dist x0 x3 + dist x1 x2 by
              rw [dist_comm x3 x2]; exact h13)
        · simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
            (show dist x0 x2 + dist x1 x3 ≤ dist x0 x3 + dist x1 x2 by exact h21.trans h13)
  obtain ⟨q, hq_surj, h1, h2⟩ := exists_ordered
  let φ := fourPointL1Embed (q 0) (q 1) (q 2) (q 3)
  have hφ : ∀ i j : Fin 4, dist (φ i) (φ j) = dist (q i) (q j) := fun i j ↦ by
    have hq_eq : ![q 0, q 1, q 2, q 3] = q := by
      ext k; fin_cases k <;> rfl
    simpa [hq_eq] using fourPointL1Embed_dist_eq h1 h2 i j
  let f : X → PiLp 1 (fun _ : Fin 2 ↦ ℝ) := fun x ↦ φ (hq_surj x).choose
  refine ⟨f, Isometry.of_dist_eq fun x y ↦ ?_⟩
  rw [hφ, (hq_surj x).choose_spec, (hq_surj y).choose_spec]

/-- Every finite metric space `X` with at most `4` points embeds isometrically into $\ell_1^2$
(`PiLp 1 (fun _ : Fin 2 ↦ ℝ)`) (Meckes 2013, Theorem 3.6(4)). -/
theorem exists_isometry_piLp_one_fin_two_of_card_le_four (X : Type*) [MetricSpace X] [Fintype X]
    (hcard : Fintype.card X ≤ 4) :
    ∃ f : X → PiLp 1 (fun _ : Fin 2 ↦ ℝ), Isometry f := by
  by_cases hemp : IsEmpty X
  · exact ⟨isEmptyElim, Isometry.of_dist_eq fun x ↦ isEmptyElim x⟩
  · have hpos : 0 < Fintype.card X := Fintype.card_pos_iff.mpr (not_isEmpty_iff.mp hemp)
    let e := Fintype.equivFin X
    let p : Fin 4 → X := fun i ↦
      if hi : i.1 < Fintype.card X then e.symm ⟨i.1, hi⟩ else e.symm ⟨0, hpos⟩
    refine exists_fourPoint_isometry_of_surj p fun x ↦ ?_
    refine ⟨⟨(e x).1, (e x).isLt.trans_le hcard⟩, ?_⟩
    simp [p, (e x).isLt]

/-- Every nonempty finite metric space with at most `4` points has small-scale magnitude limit
`1`. -/
theorem hasSmallScaleMagnitudeLimit_one_of_card_le_four (X : Type*) [MetricSpace X] [Fintype X]
    [DecidableEq X] [Nonempty X] (hcard : Fintype.card X ≤ 4) :
    MagnitudeHomology.HasSmallScaleMagnitudeLimit X 1 := by
  obtain ⟨f, hf⟩ := exists_isometry_piLp_one_fin_two_of_card_le_four X hcard
  exact hasSmallScaleMagnitudeLimit_one_of_isometry_piLp_one hf

end CardLeFour

/-! ### 4. Isometric embedding of finite trees into $\ell_1^n$ -/

section FiniteTrees

private lemma reachable_deleteEdges_endpoints_walk {V : Type*} {G : SimpleGraph V}
    (x y : V) : ∀ {w : V}, G.Walk w x →
      (G.deleteEdges {s(x, y)}).Reachable w x ∨ (G.deleteEdges {s(x, y)}).Reachable w y
  | _, .nil => Or.inl SimpleGraph.Reachable.rfl
  | w, .cons (v := v) hadj q => by
    by_cases he : s(w, v) = s(x, y)
    · rcases Sym2.eq_iff.mp he with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Or.inl SimpleGraph.Reachable.rfl
      · exact Or.inr SimpleGraph.Reachable.rfl
    · have hadj' : (G.deleteEdges {s(x, y)}).Adj w v :=
        SimpleGraph.deleteEdges_adj.mpr ⟨hadj, Set.mem_singleton_iff.not.mpr he⟩
      rcases reachable_deleteEdges_endpoints_walk x y q with hvx | hvy
      · exact Or.inl (hadj'.reachable.trans hvx)
      · exact Or.inr (hadj'.reachable.trans hvy)

private lemma reachable_deleteEdges_endpoints {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (x y w : V) :
    (G.deleteEdges {s(x, y)}).Reachable w x ∨ (G.deleteEdges {s(x, y)}).Reachable w y := by
  obtain ⟨q⟩ := hconn w x
  exact reachable_deleteEdges_endpoints_walk x y q

private lemma reachable_deleteEdges_iff_same_side {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {e : Sym2 V} (he : e ∈ T.edgeSet) (r u v : V) :
    ((T.deleteEdges {e}).Reachable r u ↔ (T.deleteEdges {e}).Reachable r v) ↔
      (T.deleteEdges {e}).Reachable u v := by
  constructor
  · intro hiff
    by_cases hru : (T.deleteEdges {e}).Reachable r u
    · exact hru.symm.trans (hiff.mp hru)
    · have hrv : ¬ (T.deleteEdges {e}).Reachable r v := fun h ↦ hru (hiff.mpr h)
      induction e with | h x y =>
      have hbr : ¬ (T.deleteEdges {s(x, y)}).Reachable x y :=
        SimpleGraph.isBridge_iff.mp ((T.isAcyclic_iff_forall_isBridge.mp hT.isAcyclic) he)
      rcases reachable_deleteEdges_endpoints hT.connected x y r with hrx | hry
      · have hux : ¬ (T.deleteEdges {s(x, y)}).Reachable u x :=
          fun h ↦ hru (hrx.trans h.symm)
        have hvx : ¬ (T.deleteEdges {s(x, y)}).Reachable v x :=
          fun h ↦ hrv (hrx.trans h.symm)
        have huy := (reachable_deleteEdges_endpoints hT.connected x y u).resolve_left hux
        have hvy := (reachable_deleteEdges_endpoints hT.connected x y v).resolve_left hvx
        exact huy.trans hvy.symm
      · have huy : ¬ (T.deleteEdges {s(x, y)}).Reachable u y :=
          fun h ↦ hru (hry.trans h.symm)
        have hvy : ¬ (T.deleteEdges {s(x, y)}).Reachable v y :=
          fun h ↦ hrv (hry.trans h.symm)
        have hux := (reachable_deleteEdges_endpoints hT.connected x y u).resolve_right huy
        have hvx := (reachable_deleteEdges_endpoints hT.connected x y v).resolve_right hvy
        exact hux.trans hvx.symm
  · intro huv
    exact ⟨fun hru ↦ hru.trans huv, fun hrv ↦ hrv.trans huv.symm⟩

private lemma not_reachable_deleteEdges_iff_mem_edges_path {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {u v : V} (p : T.Path u v) {e : Sym2 V} :
    ¬ (T.deleteEdges {e}).Reachable u v ↔ e ∈ (p : T.Walk u v).edges := by
  classical
  constructor
  · intro hnot
    exact SimpleGraph.Walk.mem_edges_of_not_reachable_deleteEdges (p : T.Walk u v) hnot
  · intro hep ⟨q⟩
    let q0 : T.Walk u v := q.mapLe (T.deleteEdges_le {e})
    let q' : T.Walk u v := q0.bypass
    have hq'_path : q'.IsPath := q0.bypass_isPath
    have hq'_eq : q' = (p : T.Walk u v) :=
      (hT.existsUnique_path u v).unique hq'_path p.isPath
    have hnot_mem : e ∉ q'.edges := by
      intro hmem
      have hmem1 := q0.edges_bypass_subset_edges hmem
      dsimp only [q0] at hmem1
      rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at hmem1
      have hadj := SimpleGraph.Walk.edges_subset_edgeSet q hmem1
      rw [SimpleGraph.edgeSet_deleteEdges] at hadj
      exact hadj.2 (Set.mem_singleton e)
    exact hnot_mem (hq'_eq ▸ hep)

private lemma dist_eq_length_uniquePath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (p : T.Path u v) :
    (p : T.Walk u v).length = T.dist u v := by
  classical
  obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist u v
  have hqb_eq : q.bypass = (p : T.Walk u v) :=
    (hT.existsUnique_path u v).unique q.bypass_isPath p.isPath
  exact le_antisymm (hqb_eq ▸ hq ▸ q.length_bypass_le_length) (SimpleGraph.dist_le (p : T.Walk u v))

/-- Every finite tree `T` equipped with its shortest-path metric `T.WithGraphDist` embeds
isometrically into $\ell_1^n$ (`PiLp 1 (fun _ : Fin n ↦ ℝ)`). -/
theorem exists_isometry_withGraphDist_piLp_one_of_isTree {V : Type*} [Finite V]
    (T : SimpleGraph V) (hT : T.IsTree) [Fact T.Connected] :
    ∃ n : ℕ, ∃ f : T.WithGraphDist → PiLp 1 (fun _ : Fin n ↦ ℝ), Isometry f := by
  classical
  have := Fintype.ofFinite V
  let r : V := hT.connected.nonempty.some
  let n : ℕ := Fintype.card T.edgeSet
  let edgeEquiv : ↥T.edgeSet ≃ Fin n := Fintype.equivFin T.edgeSet
  let f : T.WithGraphDist → PiLp 1 (fun _ : Fin n ↦ ℝ) := fun x ↦
    WithLp.toLp 1 (fun i ↦ if (T.deleteEdges {(edgeEquiv.symm i).1}).Reachable r x.toVert
      then (0 : ℝ) else 1)
  refine ⟨n, f, Isometry.of_dist_eq fun x y ↦ ?_⟩
  rw [PiLp.dist_eq_of_L1, SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def]
  have hcomp : (∑ i : Fin n, dist ((f x) i) ((f y) i)) =
      ∑ e : ↥T.edgeSet, dist ((f x) (edgeEquiv e)) ((f y) (edgeEquiv e)) :=
    (Fintype.sum_equiv edgeEquiv _ _ fun _ ↦ rfl).symm
  rw [hcomp]
  obtain ⟨p, hp_path, _⟩ := hT.existsUnique_path x.toVert y.toVert
  let path : T.Path x.toVert y.toVert := ⟨p, hp_path⟩
  have hterm : ∀ e : ↥T.edgeSet,
      dist (f x (edgeEquiv e)) (f y (edgeEquiv e)) =
        if e.1 ∈ p.edges then (1 : ℝ) else 0 := by
    intro e
    simp only [f, edgeEquiv.symm_apply_apply, Real.dist_eq]
    have hiff := reachable_deleteEdges_iff_same_side hT e.2 r x.toVert y.toVert
    have hmem := not_reachable_deleteEdges_iff_mem_edges_path hT path (e := e.1)
    by_cases hx : (T.deleteEdges {e.1}).Reachable r x.toVert <;>
      by_cases hy : (T.deleteEdges {e.1}).Reachable r y.toVert
    · have hreach : (T.deleteEdges {e.1}).Reachable x.toVert y.toVert :=
        hiff.mp ⟨fun _ ↦ hy, fun _ ↦ hx⟩
      have hnot : e.1 ∉ p.edges := fun hm ↦ (hmem.mpr hm) hreach
      simp [hx, hy, hnot]
    · have hnot_reach : ¬ (T.deleteEdges {e.1}).Reachable x.toVert y.toVert := fun h ↦
        hy (hiff.mpr h |>.mp hx)
      have hm : e.1 ∈ p.edges := hmem.mp hnot_reach
      simp [hx, hy, hm]
    · have hnot_reach : ¬ (T.deleteEdges {e.1}).Reachable x.toVert y.toVert := fun h ↦
        hx (hiff.mpr h |>.mpr hy)
      have hm : e.1 ∈ p.edges := hmem.mp hnot_reach
      simp [hx, hy, hm]
    · have hreach : (T.deleteEdges {e.1}).Reachable x.toVert y.toVert :=
        hiff.mp ⟨fun h ↦ absurd h hx, fun h ↦ absurd h hy⟩
      have hnot : e.1 ∉ p.edges := fun hm ↦ (hmem.mpr hm) hreach
      simp [hx, hy, hnot]
  have hsum_eq : (∑ e : ↥T.edgeSet, dist (f x (edgeEquiv e)) (f y (edgeEquiv e))) =
      ((Finset.univ.filter fun e : ↥T.edgeSet ↦ e.1 ∈ p.edges).card : ℝ) := by
    simp_rw [hterm, Finset.sum_boole]
  have hcard : (Finset.univ.filter fun e : ↥T.edgeSet ↦ e.1 ∈ p.edges).card = p.edges.length := by
    rw [← List.toFinset_card_of_nodup hp_path.edges_nodup]
    refine Finset.card_bij (fun e _ ↦ e.1) (fun e he ↦ List.mem_toFinset.mpr
        (Finset.mem_filter.mp he).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun e he ↦ ?_)
    have he' := List.mem_toFinset.mp he
    exact ⟨⟨e, p.edges_subset_edgeSet he'⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'⟩, rfl⟩
  rw [hsum_eq, hcard, SimpleGraph.Walk.length_edges, dist_eq_length_uniquePath hT path]

/-- `DecidableEq` instance on `SimpleGraph.WithGraphDist Γ` transported from `V`. -/
instance instDecidableEqWithGraphDist {V : Type*} (Γ : SimpleGraph V) [DecidableEq V] :
    DecidableEq Γ.WithGraphDist := fun x y ↦
  decidable_of_iff (x.toVert = y.toVert)
    ⟨fun h ↦ SimpleGraph.WithGraphDist.ext h, fun h ↦ congrArg SimpleGraph.WithGraphDist.toVert h⟩

/-- `Fintype` instance on `SimpleGraph.WithGraphDist Γ` transported from `V`. -/
instance instFintypeWithGraphDist {V : Type*} (Γ : SimpleGraph V) [Fintype V] :
    Fintype Γ.WithGraphDist :=
  Fintype.ofEquiv V ⟨.ofVert, SimpleGraph.WithGraphDist.toVert,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `Nonempty` instance on `SimpleGraph.WithGraphDist Γ` when `V` is nonempty. -/
instance instNonemptyWithGraphDist {V : Type*} (Γ : SimpleGraph V) [hV : Nonempty V] :
    Nonempty Γ.WithGraphDist :=
  ⟨.ofVert hV.some⟩

/-- Every finite tree `T` equipped with `T.WithGraphDist` has small-scale magnitude limit `1`. -/
theorem hasSmallScaleMagnitudeLimit_one_of_isTree {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) [Fact T.Connected] :
    MagnitudeHomology.HasSmallScaleMagnitudeLimit T.WithGraphDist 1 := by
  have : Nonempty T.WithGraphDist := ⟨.ofVert hT.connected.nonempty.some⟩
  obtain ⟨_, _, hf⟩ := exists_isometry_withGraphDist_piLp_one_of_isTree T hT
  exact hasSmallScaleMagnitudeLimit_one_of_isometry_piLp_one hf

end FiniteTrees

/-! ### 5. Schoenberg's Euclidean Embedding Criterion (1935, Theorem 1) -/

section SchoenbergEuclidean

private lemma gromovMatrix_posSemidef_of_isConditionallyNegDef {X : Type*}
    [PseudoMetricSpace X] [Finite X]
    (hK : TauCeti.IsConditionallyNegDef (fun x y : X ↦ dist x y ^ 2)) (x₀ : X) :
    (Matrix.of fun x y : X ↦ (dist x x₀ ^ 2 + dist y x₀ ^ 2 - dist x y ^ 2) / 2).PosSemidef := by
  have := Fintype.ofFinite X
  let G : Matrix X X ℝ :=
    Matrix.of fun x y : X ↦ (dist x x₀ ^ 2 + dist y x₀ ^ 2 - dist x y ^ 2) / 2
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext x y
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, dist_comm y x]
    rw [add_comm (dist y x₀ ^ 2) (dist x x₀ ^ 2)]
  · let c : Unit ⊕ X → ℝ := Sum.elim (fun _ ↦ -(∑ x : X, v x)) v
    let p : Unit ⊕ X → X := Sum.elim (fun _ ↦ x₀) id
    have hc : ∑ z : Unit ⊕ X, c z = 0 := by
      simp [c, Fintype.sum_sum_type]
    have hnonpos := hK.sum_nonpos p hc
    have hexp : (∑ i : Unit ⊕ X, ∑ j : Unit ⊕ X, c i * c j * dist (p i) (p j) ^ 2) =
        -2 * (star v ⬝ᵥ (G *ᵥ v)) := by
      have hquad : (star v ⬝ᵥ (G *ᵥ v)) = ∑ x : X, ∑ y : X, v x * v y * G x y := by
        simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
      rw [hquad]
      simp only [Fintype.sum_sum_type, Fintype.sum_unique, c, p, Sum.elim_inl, Sum.elim_inr,
        id_eq, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_add]
      have h1 : (∑ y : X, -(∑ x : X, v x) * v y * dist x₀ y ^ 2) =
          -(∑ x : X, ∑ y : X, v x * v y * dist y x₀ ^ 2) := by
        simp_rw [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact congrArg Neg.neg (Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
          rw [dist_comm x₀ y])
      have h2 : (∑ x : X, v x * -(∑ y : X, v y) * dist x x₀ ^ 2) =
          -(∑ x : X, ∑ y : X, v x * v y * dist x x₀ ^ 2) := by
        simp_rw [mul_neg, neg_mul, Finset.sum_neg_distrib]
        refine congrArg Neg.neg (Finset.sum_congr rfl fun x _ ↦ ?_)
        have hterm (y : X) : v x * v y * dist x x₀ ^ 2 = v x * dist x x₀ ^ 2 * v y := by ring
        simp_rw [hterm, ← Finset.mul_sum]
        ring
      rw [Finset.sum_add_distrib, h1, h2]
      have hrhs : (-2 * ∑ x : X, ∑ y : X, v x * v y * G x y) =
          -(∑ x : X, ∑ y : X, v x * v y * dist x x₀ ^ 2) -
            (∑ x : X, ∑ y : X, v x * v y * dist y x₀ ^ 2) +
            ∑ x : X, ∑ y : X, v x * v y * dist x y ^ 2 := by
        rw [Finset.mul_sum]
        simp_rw [Finset.mul_sum, G, Matrix.of_apply]
        have hterm (x y : X) : -2 * (v x * v y *
              ((dist x x₀ ^ 2 + dist y x₀ ^ 2 - dist x y ^ 2) / 2)) =
            -(v x * v y * dist x x₀ ^ 2) - v x * v y * dist y x₀ ^ 2 +
              v x * v y * dist x y ^ 2 := by ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      linarith
    linarith

/-- **Schoenberg's Euclidean Embedding Criterion (1935, Theorem 1)**: a finite metric space `X`
embeds isometrically into `EuclideanSpace ℝ (Fin d)` for some `d : ℕ` if and only if the squared
distance kernel `(x, y) ↦ dist x y ^ 2` is conditionally negative definite. -/
theorem schoenberg_euclidean_embedding_iff (X : Type*) [MetricSpace X] [Finite X] :
    (∃ d : ℕ, ∃ f : X → EuclideanSpace ℝ (Fin d), Isometry f) ↔
      TauCeti.IsConditionallyNegDef (fun x y : X ↦ dist x y ^ 2) := by
  classical
  have := Fintype.ofFinite X
  constructor
  · rintro ⟨d, f, hf⟩
    exact (TauCeti.isConditionallyNegDef_norm_sub_sq.comp f).congr fun x y ↦ by
      rw [← dist_eq_norm, hf.dist_eq]
  · intro hK
    by_cases hemp : IsEmpty X
    · exact ⟨0, isEmptyElim, Isometry.of_dist_eq fun x ↦ isEmptyElim x⟩
    · obtain ⟨x₀⟩ := not_isEmpty_iff.mp hemp
      let G : Matrix X X ℝ :=
        Matrix.of fun x y ↦ (dist x x₀ ^ 2 + dist y x₀ ^ 2 - dist x y ^ 2) / 2
      have hG : G.PosSemidef := gromovMatrix_posSemidef_of_isConditionallyNegDef hK x₀
      let U : Matrix X X ℝ := (hG.isHermitian.eigenvectorUnitary : Matrix X X ℝ)
      let ev : X → ℝ := hG.isHermitian.eigenvalues
      let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
      let f : X → EuclideanSpace ℝ (Fin (Fintype.card X)) := fun x ↦
        WithLp.toLp 2 (fun k ↦ Real.sqrt (ev (e.symm k)) * U x (e.symm k))
      have hspec : G = U * Matrix.diagonal ev * Uᵀ := by
        simpa [U, ev, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
          Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          hG.isHermitian.spectral_theorem
      have hinner : ∀ x y : X, ⟪f x, f y⟫ = G x y := by
        intro x y
        rw [EuclideanSpace.inner_toLp_toLp, dotProduct]
        simp only [star_trivial]
        have hsum : (∑ k : Fin (Fintype.card X),
            (Real.sqrt (ev (e.symm k)) * U y (e.symm k)) *
              (Real.sqrt (ev (e.symm k)) * U x (e.symm k))) =
            ∑ i : X, U x i * ev i * U y i := by
          refine Fintype.sum_equiv e.symm _ _ fun k ↦ ?_
          have hsq : Real.sqrt (ev (e.symm k)) * Real.sqrt (ev (e.symm k)) = ev (e.symm k) :=
            Real.mul_self_sqrt (hG.eigenvalues_nonneg (e.symm k))
          calc
            (Real.sqrt (ev (e.symm k)) * U y (e.symm k)) *
                (Real.sqrt (ev (e.symm k)) * U x (e.symm k)) =
                U x (e.symm k) * (Real.sqrt (ev (e.symm k)) * Real.sqrt (ev (e.symm k))) *
                  U y (e.symm k) := by ring
            _ = U x (e.symm k) * ev (e.symm k) * U y (e.symm k) := by rw [hsq]
        rw [hsum]
        have hGxy := congrFun (congrFun hspec x) y
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply] at hGxy
        exact hGxy.symm
      refine ⟨Fintype.card X, f, Isometry.of_dist_eq fun x y ↦ ?_⟩
      have hsq : dist (f x) (f y) ^ 2 = dist x y ^ 2 := by
        rw [dist_eq_norm, norm_sub_sq_real, ← real_inner_self_eq_norm_sq,
          ← real_inner_self_eq_norm_sq, hinner x x, hinner y y, hinner x y]
        simp only [G, Matrix.of_apply, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, sub_zero]
        ring
      exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq

/-! ### Positive and negative witnesses -/

/-- Positive witness: `MagnitudeHomology.TwoPointInt` embeds isometrically into
`EuclideanSpace ℝ (Fin 1)`. -/
theorem exists_isometry_euclideanSpace_twoPointInt :
    ∃ f : MagnitudeHomology.TwoPointInt → EuclideanSpace ℝ (Fin 1), Isometry f := by
  refine ⟨fun x ↦ WithLp.toLp 2 (fun _ ↦ (x.1 : ℝ)), Isometry.of_dist_eq fun x y ↦ ?_⟩
  simp [EuclideanSpace.dist_eq, Subtype.dist_eq, Real.dist_eq, Int.dist_eq, Real.sqrt_sq_eq_abs]

/-- Positive witness: `dist²` on `MagnitudeHomology.TwoPointInt` is conditionally negative
definite. -/
theorem isConditionallyNegDef_dist_sq_twoPointInt :
    TauCeti.IsConditionallyNegDef (fun x y : MagnitudeHomology.TwoPointInt ↦ dist x y ^ 2) :=
  (schoenberg_euclidean_embedding_iff MagnitudeHomology.TwoPointInt).mp
    ⟨1, exists_isometry_euclideanSpace_twoPointInt⟩

private lemma dist_starGraph_zero_succ (k : Fin 3) :
    let K13 := SimpleGraph.starGraph (0 : Fin 4)
    let _ : Fact K13.Connected := ⟨SimpleGraph.connected_starGraph 0⟩
    dist (SimpleGraph.WithGraphDist.ofVert (Γ := K13) 0) (.ofVert k.succ) = 1 := by
  intro K13 hconn
  rw [SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def]
  have hadj : K13.Adj 0 k.succ :=
    SimpleGraph.starGraph_center_adj (Fin.succ_ne_zero k).symm
  simp [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]

private lemma dist_starGraph_succ_succ {j k : Fin 3} (hjk : j ≠ k) :
    let K13 := SimpleGraph.starGraph (0 : Fin 4)
    let _ : Fact K13.Connected := ⟨SimpleGraph.connected_starGraph 0⟩
    dist (SimpleGraph.WithGraphDist.ofVert (Γ := K13) j.succ) (.ofVert k.succ) = 2 := by
  intro K13 hconn
  rw [SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def]
  have hed : K13.edist j.succ k.succ = 2 := by
    rw [SimpleGraph.edist_eq_two_iff]
    refine ⟨Fin.succ_inj.ne.mpr hjk, ?_, ⟨0, ?_⟩⟩
    · simp [K13, (Fin.succ_ne_zero j), (Fin.succ_ne_zero k)]
    · rw [SimpleGraph.mem_commonNeighbors]
      exact ⟨SimpleGraph.starGraph_center_adj' (Fin.succ_ne_zero j).symm,
        SimpleGraph.starGraph_center_adj' (Fin.succ_ne_zero k).symm⟩
  have hr := SimpleGraph.connected_starGraph (0 : Fin 4) j.succ k.succ
  have hd : K13.dist j.succ k.succ = 2 := by
    exact_mod_cast hr.coe_dist_eq_edist.trans hed
  rw [hd]
  norm_num

private lemma dist_starGraph_eq (a b : Fin 4) :
    let K13 := SimpleGraph.starGraph (0 : Fin 4)
    let _ : Fact K13.Connected := ⟨SimpleGraph.connected_starGraph 0⟩
    dist (SimpleGraph.WithGraphDist.ofVert (Γ := K13) a) (.ofVert b) =
      if a = b then 0 else if a = 0 ∨ b = 0 then 1 else 2 := by
  intro K13 hconn
  split_ifs with hab h0
  · subst hab; exact dist_self _
  · rcases h0 with rfl | rfl
    · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr (fun h ↦ hab h.symm)
      exact dist_starGraph_zero_succ k
    · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hab
      rw [dist_comm]
      exact dist_starGraph_zero_succ k
  · push Not at h0
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr h0.1
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr h0.2
    exact dist_starGraph_succ_succ (fun h ↦ hab (congrArg Fin.succ h))

private lemma realDist_starGraph_eq (a b : Fin 4) :
    (SimpleGraph.starGraph (0 : Fin 4)).realDist a b =
      if a = b then 0 else if a = 0 ∨ b = 0 then 1 else 2 := by
  have : Fact (SimpleGraph.starGraph (0 : Fin 4)).Connected := ⟨SimpleGraph.connected_starGraph 0⟩
  simpa [SimpleGraph.dist_withGraphDist] using dist_starGraph_eq a b

/-- Negative witness: on the 4-point claw graph $K_{1, 3}$ (`SimpleGraph.starGraph (0 : Fin 4)`),
the squared graph distance is not conditionally negative definite. -/
theorem not_isConditionallyNegDef_dist_sq_starGraph_fin_four :
    let K13 := SimpleGraph.starGraph (0 : Fin 4)
    have : Fact K13.Connected := ⟨SimpleGraph.connected_starGraph 0⟩
    ¬ TauCeti.IsConditionallyNegDef (fun x y : K13.WithGraphDist ↦ dist x y ^ 2) := by
  intro K13 hconn hK
  let x : Fin 4 → K13.WithGraphDist := fun i ↦ .ofVert i
  let c : Fin 4 → ℝ := ![-3, 1, 1, 1]
  have hc : ∑ i : Fin 4, c i = 0 := by simp [c, Fin.sum_univ_four]; norm_num
  have hle := hK.fin_sum_nonpos x hc
  have hval : (∑ i : Fin 4, ∑ j : Fin 4, c i * c j * dist (x i) (x j) ^ 2) = 6 := by
    simp only [Fin.sum_univ_four, c, x, SimpleGraph.dist_withGraphDist, K13, realDist_starGraph_eq]
    norm_num
  linarith

/-- Negative witness: the 4-point claw graph $K_{1, 3}$ does not embed isometrically into
`EuclideanSpace ℝ (Fin d)` for any `d : ℕ`. -/
theorem not_exists_isometry_euclideanSpace_starGraph_fin_four :
    let K13 := SimpleGraph.starGraph (0 : Fin 4)
    have : Fact K13.Connected := ⟨SimpleGraph.connected_starGraph 0⟩
    ¬ ∃ d : ℕ, ∃ f : K13.WithGraphDist → EuclideanSpace ℝ (Fin d), Isometry f := by
  intro K13 hconn
  rw [schoenberg_euclidean_embedding_iff]
  exact not_isConditionallyNegDef_dist_sq_starGraph_fin_four

/-- Positive witness: the 4-point claw graph $K_{1, 3}$ embeds isometrically into $\ell_1^3$. -/
theorem exists_isometry_piLp_one_fin_three_starGraph_fin_four :
    let K13 := SimpleGraph.starGraph (0 : Fin 4)
    have : Fact K13.Connected := ⟨SimpleGraph.connected_starGraph 0⟩
    ∃ f : K13.WithGraphDist → PiLp 1 (fun _ : Fin 3 ↦ ℝ), Isometry f := by
  intro K13 hconn
  let coords : Fin 4 → PiLp 1 (fun _ : Fin 3 ↦ ℝ) :=
    ![WithLp.toLp 1 ![0, 0, 0],
      WithLp.toLp 1 ![1, 0, 0],
      WithLp.toLp 1 ![0, 1, 0],
      WithLp.toLp 1 ![0, 0, 1]]
  refine ⟨fun x ↦ coords x.toVert, Isometry.of_dist_eq fun x y ↦ ?_⟩
  rcases x with ⟨i⟩; rcases y with ⟨j⟩
  change dist (coords i) (coords j) =
    dist (SimpleGraph.WithGraphDist.ofVert (Γ := K13) i) (.ofVert j)
  rw [dist_starGraph_eq]
  fin_cases i <;> fin_cases j <;>
    simp [coords, PiLp.dist_eq_of_L1, Fin.sum_univ_three, Real.dist_eq] <;>
    norm_num

/-- Positive witness: the 4-point claw graph $K_{1, 3}$ has small-scale magnitude limit `1`. -/
theorem hasSmallScaleMagnitudeLimit_starGraph_fin_four :
    let K13 := SimpleGraph.starGraph (0 : Fin 4)
    have : Fact K13.Connected := ⟨SimpleGraph.connected_starGraph 0⟩
    MagnitudeHomology.HasSmallScaleMagnitudeLimit K13.WithGraphDist 1 := by
  intro K13 hconn
  exact hasSmallScaleMagnitudeLimit_one_of_isTree K13 (SimpleGraph.isTree_starGraph 0)

end SchoenbergEuclidean

end Metric
