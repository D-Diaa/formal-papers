module

public import PaperLib.Analysis.MetricGraph.RealTreePushout
public import PaperLib.Topology.Connected.MonotoneLight
public import PaperLib.Topology.Path.ArcConnected

/-!
# Shrinking Projective Towers and Monotone Quotients of Compact Real Trees

This module constructs metric-tree structures on shrinking projective limits of compact
$\mathbb{R}$-trees and shows every Hausdorff monotone quotient of a compact $\mathbb{R}$-tree
is homeomorphic to a compact $\mathbb{R}$-tree:

1. **Shrinking projective towers (`Metric.ShrinkingRealTreeTower`)**: given compact
   $\mathbb{R}$-trees $(D_n)_{n \in \mathbb{N}}$ with isometric embeddings $i_n$, $1$-Lipschitz
   retractions $R_n$ ($R_n \circ i_n = \mathrm{id}_{D_n}$), and summable bounds $(c_n)$ with
   $\mathrm{dist}(z, i_n(R_n(z))) \le c_n$, `S.ProjectiveLimit` carries the limit metric
   $d_\infty(x, y) = \lim_{n \to \infty} \mathrm{dist}(x_n, y_n)$ agreeing with the product
   subspace topology, making `S.ProjectiveLimit` a compact $\mathbb{R}$-tree with isometric
   sections `S.sectionMap n` satisfying $\mathrm{dist}(x, \iota_n(x_n)) \le \sum_k c_{n+k}$.
2. **Monotone Hausdorff quotients of compact real trees**: for any compact $\mathbb{R}$-tree $T$,
   Hausdorff space $Y$, and monotone surjection $\pi \colon T \to Y$
   (`TopologicalSpace.IsMonotoneSurjection`), $Y$ contains no Jordan curve
   (`Metric.IsRealTree.not_isJordanCurve_of_isMonotoneSurjection`) and is homeomorphic to a
   compact $\mathbb{R}$-tree (`Metric.IsRealTree.exists_homeomorph_of_isMonotoneSurjection`).
3. **Witnesses and sharpness**: `Metric.collapseMiddleThird` is a non-injective monotone
   surjection $[0, 1] \to [0, 1]$, whereas `Circle` admits no $\mathbb{R}$-tree homeomorphism
   (`Metric.not_exists_isRealTree_homeomorph_circle`).

All results are proved under standard Lean axioms.

## Main declarations

- `Metric.ShrinkingRealTreeTower`, `Metric.ShrinkingRealTreeTower.ProjectiveLimit`,
  `Metric.ShrinkingRealTreeTower.instMetricSpaceProjectiveLimit`,
  `Metric.ShrinkingRealTreeTower.tendsto_dist_proj`,
  `Metric.ShrinkingRealTreeTower.topologicalSpace_eq_induced`,
  `Metric.ShrinkingRealTreeTower.subtypeHomeomorph`,
  `Metric.ShrinkingRealTreeTower.instCompactSpaceProjectiveLimit`,
  `Metric.ShrinkingRealTreeTower.sectionMap`, `Metric.ShrinkingRealTreeTower.isometry_sectionMap`,
  `Metric.ShrinkingRealTreeTower.dist_sectionMap_proj_le`,
  `Metric.ShrinkingRealTreeTower.instIsRealTreeProjectiveLimit`.
- `Metric.IsRealTree.not_isJordanCurve_of_isMonotoneSurjection`,
  `Metric.IsRealTree.exists_homeomorph_of_isMonotoneSurjection`.
- `Metric.collapseMiddleThird`, `Metric.isMonotoneSurjection_collapseMiddleThird`,
  `Metric.not_injective_collapseMiddleThird`, `Metric.not_exists_isRealTree_homeomorph_circle`.
-/

public section

namespace Metric

/-! ### 1. Biproportional Stability of `realTreeContract` -/

section RealTreeContractLemmas

variable {T T' : Type*} [MetricSpace T] [IsRealTree T] [MetricSpace T'] [IsRealTree T']

private lemma realTreeContract_symm_of_mem_Icc (a b : T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    realTreeContract a t b = realTreeContract b (1 - t) a := by
  have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
  have hm₂ : realTreeContract b (1 - t) a ∈ metricSegment T a b := by
    rw [metricSegment_comm]; exact realTreeContract_mem_metricSegment b (1 - t) a
  refine IsRealTree.eq_of_mem_metricSegment_of_dist_eq
    (realTreeContract_mem_metricSegment a t b) hm₂ ?_
  rw [dist_left_realTreeContract_of_mem_Icc a ht b, dist_comm a (realTreeContract b (1 - t) a),
    dist_realTreeContract_right_of_mem_Icc b ht' a, dist_comm b a]
  ring

private lemma dist_realTreeContract_le_add (a a' b b' : T) (t : ℝ) :
    dist (realTreeContract a t b) (realTreeContract a' t b') ≤ dist a a' + dist b b' := by
  let τ : ℝ := max 0 (min 1 t)
  have hτ : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclamp : ∀ x y : T, realTreeContract x t y = realTreeContract x τ y := fun x y ↦ by
    simp only [realTreeContract_def, τ]; congr 2
    rw [min_eq_right (max_le zero_le_one (min_le_left _ _)), max_eq_right (le_max_left _ _)]
  rw [hclamp a b, hclamp a' b']
  have h1 : dist (realTreeContract a τ b) (realTreeContract a τ b') ≤ dist b b' := by
    simpa using (lipschitzWith_realTreeContract a τ).dist_le_mul b b'
  have h2 : dist (realTreeContract a τ b') (realTreeContract a' τ b') ≤ dist a a' := by
    rw [realTreeContract_symm_of_mem_Icc a b' hτ, realTreeContract_symm_of_mem_Icc a' b' hτ]
    simpa using (lipschitzWith_realTreeContract b' (1 - τ)).dist_le_mul a a'
  linarith [dist_triangle (realTreeContract a τ b) (realTreeContract a τ b')
    (realTreeContract a' τ b')]

private lemma isometry_apply_realTreeContract {f : T → T'} (hf : Isometry f)
    (a b : T) (t : ℝ) :
    f (realTreeContract a t b) = realTreeContract (f a) t (f b) := by
  have hm₁ : f (realTreeContract a t b) ∈ metricSegment T' (f a) (f b) := by
    rw [mem_metricSegment_iff, hf.dist_eq, hf.dist_eq, hf.dist_eq]
    exact mem_metricSegment_iff.mp (realTreeContract_mem_metricSegment a t b)
  refine IsRealTree.eq_of_mem_metricSegment_of_dist_eq hm₁
    (realTreeContract_mem_metricSegment (f a) t (f b)) ?_
  rw [hf.dist_eq, dist_left_realTreeContract, dist_left_realTreeContract, hf.dist_eq]

private lemma dist_realTreeContract_apply_apply_of_mem_Icc (a b : T)
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (realTreeContract a s b) (realTreeContract a t b) = |s - t| * dist a b := by
  rw [IsRealTree.dist_eq_abs_sub_of_mem_metricSegment
      (realTreeContract_mem_metricSegment a s b) (realTreeContract_mem_metricSegment a t b),
    dist_left_realTreeContract_of_mem_Icc a hs b, dist_left_realTreeContract_of_mem_Icc a ht b,
    ← sub_mul, abs_mul, abs_of_nonneg dist_nonneg]

end RealTreeContractLemmas

/-! ### 2. Shrinking Projective Towers of Compact Real Trees -/

/-- A *shrinking projective tower of compact $\mathbb{R}$-trees* in universe `u`, consisting of
compact metric trees $(D_n)_{n \in \mathbb{N}}$, isometric embeddings
$i_n \colon D_n \to D_{n+1}$, $1$-Lipschitz retractions $R_n \colon D_{n+1} \to D_n$ with
$R_n \circ i_n = \mathrm{id}_{D_n}$, and a summable nonnegative sequence $(c_n)$ bounding
$\mathrm{dist}(z, i_n(R_n(z))) \le c_n$. -/
structure ShrinkingRealTreeTower.{u} where
  /-- Stagewise carrier types $(D_n)_{n \in \mathbb{N}}$. -/
  carrier : ℕ → Type u
  /-- Metric space structure on each stage $D_n$. -/
  metricSpace : ∀ n, MetricSpace (carrier n)
  /-- Compactness of each stage $D_n$. -/
  compactSpace : ∀ n, CompactSpace (carrier n)
  /-- Real-tree structure on each stage $D_n$. -/
  isRealTree : ∀ n, IsRealTree (carrier n)
  /-- Isometric embedding $i_n \colon D_n \to D_{n+1}$. -/
  embed : ∀ n, carrier n → carrier (n + 1)
  /-- $1$-Lipschitz retraction $R_n \colon D_{n+1} \to D_n$. -/
  retract : ∀ n, carrier (n + 1) → carrier n
  /-- Stagewise displacement bound $c_n \ge 0$. -/
  bound : ℕ → ℝ
  /-- Each `embed n` is an isometric embedding. -/
  isometry_embed : ∀ n, @Isometry _ _ (metricSpace n).toPseudoMetricSpace.toPseudoEMetricSpace
    (metricSpace (n + 1)).toPseudoMetricSpace.toPseudoEMetricSpace (embed n)
  /-- Each `retract n` is $1$-Lipschitz. -/
  lipschitzWith_retract : ∀ n, @LipschitzWith _ _
    (metricSpace (n + 1)).toPseudoMetricSpace.toPseudoEMetricSpace
    (metricSpace n).toPseudoMetricSpace.toPseudoEMetricSpace 1 (retract n)
  /-- `retract n` is a left inverse to `embed n`. -/
  retract_embed : ∀ n u, retract n (embed n u) = u
  /-- Stagewise bounds are nonnegative. -/
  bound_nonneg : ∀ n, 0 ≤ bound n
  /-- Stagewise bounds are summable. -/
  summable_bound : Summable bound
  /-- Every $z \in D_{n+1}$ lies within `bound n` of `embed n (retract n z)`. -/
  dist_embed_retract_le : ∀ n z,
    @Dist.dist _ (metricSpace (n + 1)).toDist z (embed n (retract n z)) ≤ bound n

namespace ShrinkingRealTreeTower

universe u

/-- `MetricSpace` instance on `S.carrier n`. -/
instance instMetricSpaceCarrier (S : ShrinkingRealTreeTower.{u}) (n : ℕ) :
    MetricSpace (S.carrier n) := S.metricSpace n

/-- `CompactSpace` instance on `S.carrier n`. -/
instance instCompactSpaceCarrier (S : ShrinkingRealTreeTower.{u}) (n : ℕ) :
    CompactSpace (S.carrier n) := S.compactSpace n

/-- `IsRealTree` instance on `S.carrier n`. -/
instance instIsRealTreeCarrier (S : ShrinkingRealTreeTower.{u}) (n : ℕ) :
    IsRealTree (S.carrier n) := S.isRealTree n

/-- The *projective limit* $\varprojlim (D_n, R_n)$ of a `Metric.ShrinkingRealTreeTower`,
consisting of coherent threads $(x_n)_{n \in \mathbb{N}} \in \prod_n D_n$ with
$R_n(x_{n+1}) = x_n$ for all $n \in \mathbb{N}$. -/
@[ext]
structure ProjectiveLimit (S : ShrinkingRealTreeTower.{u}) : Type u where
  /-- Underlying coordinate sequence in $\prod_{n \in \mathbb{N}} D_n$. -/
  val : ∀ n, S.carrier n
  /-- Stagewise coherence $R_n(x_{n+1}) = x_n$. -/
  retract_succ : ∀ n, S.retract n (val (n + 1)) = val n

/-- Stage-$n$ coordinate projection `S.proj n : S.ProjectiveLimit → S.carrier n`. -/
@[expose]
def proj (S : ShrinkingRealTreeTower.{u}) (n : ℕ) (x : S.ProjectiveLimit) : S.carrier n := x.val n

/-- Definitional unfolding of `Metric.ShrinkingRealTreeTower.proj`. -/
theorem proj_def (S : ShrinkingRealTreeTower.{u}) (n : ℕ) (x : S.ProjectiveLimit) :
    S.proj n x = x.val n := rfl

/-- Equivalence between `S.ProjectiveLimit` and the subtype
`{x : ∀ n, S.carrier n // ∀ n, S.retract n (x (n + 1)) = x n}`. -/
@[expose]
def subtypeEquiv (S : ShrinkingRealTreeTower.{u}) :
    S.ProjectiveLimit ≃ {x : ∀ n, S.carrier n // ∀ n, S.retract n (x (n + 1)) = x n} where
  toFun x := ⟨x.val, x.retract_succ⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

section LimitMetric

variable (S : ShrinkingRealTreeTower.{u})

private lemma dist_val_succ_ge (x y : S.ProjectiveLimit) (n : ℕ) :
    dist (x.val n) (y.val n) ≤ dist (x.val (n + 1)) (y.val (n + 1)) := by
  rw [← x.retract_succ n, ← y.retract_succ n]
  simpa using (S.lipschitzWith_retract n).dist_le_mul (x.val (n + 1)) (y.val (n + 1))

/-- Coordinate distances `n ↦ dist (x.val n) (y.val n)` form a monotone nondecreasing sequence. -/
theorem monotone_dist_proj (x y : S.ProjectiveLimit) :
    Monotone (fun n ↦ dist (x.val n) (y.val n)) :=
  monotone_nat_of_le_succ (dist_val_succ_ge S x y)

private lemma dist_val_succ_le (x y : S.ProjectiveLimit) (n : ℕ) :
    dist (x.val (n + 1)) (y.val (n + 1)) ≤ dist (x.val n) (y.val n) + 2 * S.bound n := by
  have hx : dist (x.val (n + 1)) (S.embed n (x.val n)) ≤ S.bound n := by
    have h := S.dist_embed_retract_le n (x.val (n + 1)); rwa [x.retract_succ n] at h
  have hy : dist (y.val (n + 1)) (S.embed n (y.val n)) ≤ S.bound n := by
    have h := S.dist_embed_retract_le n (y.val (n + 1)); rwa [y.retract_succ n] at h
  have hiso : dist (S.embed n (x.val n)) (S.embed n (y.val n)) = dist (x.val n) (y.val n) :=
    (S.isometry_embed n).dist_eq _ _
  linarith [dist_triangle (x.val (n + 1)) (S.embed n (x.val n)) (y.val (n + 1)),
    dist_triangle (S.embed n (x.val n)) (S.embed n (y.val n)) (y.val (n + 1)),
    dist_comm (S.embed n (y.val n)) (y.val (n + 1))]

private lemma dist_val_add_le (x y : S.ProjectiveLimit) (n k : ℕ) :
    dist (x.val (n + k)) (y.val (n + k)) ≤
      dist (x.val n) (y.val n) + 2 * ∑ j ∈ Finset.range k, S.bound (n + j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← Nat.add_assoc]; linarith [dist_val_succ_le S x y (n + k)]

private lemma summable_bound_shift (n : ℕ) : Summable (fun k ↦ S.bound (n + k)) := by
  simpa [Nat.add_comm] using (summable_nat_add_iff n).mpr S.summable_bound

private lemma dist_val_add_le_tsum (x y : S.ProjectiveLimit) (n k : ℕ) :
    dist (x.val (n + k)) (y.val (n + k)) ≤
      dist (x.val n) (y.val n) + 2 * ∑' j, S.bound (n + j) := by
  have hsum : ∑ j ∈ Finset.range k, S.bound (n + j) ≤ ∑' j, S.bound (n + j) :=
    (summable_bound_shift S n).sum_le_tsum (Finset.range k) fun j _ ↦ S.bound_nonneg (n + j)
  linarith [dist_val_add_le S x y n k]

private lemma bddAbove_dist_val (x y : S.ProjectiveLimit) :
    BddAbove (Set.range fun n ↦ dist (x.val n) (y.val n)) := by
  refine ⟨dist (x.val 0) (y.val 0) + 2 * ∑' j, S.bound (0 + j), ?_⟩
  rintro _ ⟨n, rfl⟩; have h := dist_val_add_le_tsum S x y 0 n; rwa [Nat.zero_add] at h

/-- Limit distance function $d_\infty(x, y) = \sup_n \mathrm{dist}(x_n, y_n)$ on
`S.ProjectiveLimit`. -/
noncomputable def limitDist (x y : S.ProjectiveLimit) : ℝ := ⨆ n, dist (x.val n) (y.val n)

/-- Coordinate distances converge to `S.limitDist x y` as $n \to \infty$. -/
theorem tendsto_limitDist (x y : S.ProjectiveLimit) :
    Filter.Tendsto (fun n ↦ dist (x.val n) (y.val n)) Filter.atTop (nhds (S.limitDist x y)) :=
  tendsto_atTop_ciSup (S.monotone_dist_proj x y) (bddAbove_dist_val S x y)

/-- Metric axioms for `Metric.ShrinkingRealTreeTower.limitDist`. -/
theorem limitDist_axioms :
    (∀ x, S.limitDist x x = 0) ∧ (∀ x y, S.limitDist x y = S.limitDist y x) ∧
      (∀ x y z, S.limitDist x z ≤ S.limitDist x y + S.limitDist y z) ∧
      (∀ {x y}, S.limitDist x y = 0 → x = y) := by
  refine ⟨fun x ↦ tendsto_nhds_unique (S.tendsto_limitDist x x) (by simp [dist_self]),
    fun x y ↦ tendsto_nhds_unique (S.tendsto_limitDist x y)
      (by simpa [dist_comm] using S.tendsto_limitDist y x),
    fun x y z ↦ le_of_tendsto_of_tendsto (S.tendsto_limitDist x z)
      ((S.tendsto_limitDist x y).add (S.tendsto_limitDist y z))
      (Filter.Eventually.of_forall fun n ↦ dist_triangle (x.val n) (y.val n) (z.val n)),
    fun {x y} h0 ↦ ?_⟩
  ext n
  exact dist_eq_zero.mp (le_antisymm (h0 ▸ le_ciSup (bddAbove_dist_val S x y) n) dist_nonneg)

/-- Limit `MetricSpace` structure on `S.ProjectiveLimit`. -/
noncomputable instance instMetricSpaceProjectiveLimit : MetricSpace S.ProjectiveLimit where
  dist := S.limitDist
  dist_self := S.limitDist_axioms.1
  dist_comm := S.limitDist_axioms.2.1
  dist_triangle := S.limitDist_axioms.2.2.1
  eq_of_dist_eq_zero := S.limitDist_axioms.2.2.2

/-- In `S.ProjectiveLimit`, `dist x y` is the limit of `dist (x.val n) (y.val n)` as
$n \to \infty$. -/
theorem tendsto_dist_proj (x y : S.ProjectiveLimit) :
    Filter.Tendsto (fun n ↦ dist (S.proj n x) (S.proj n y)) Filter.atTop (nhds (dist x y)) :=
  S.tendsto_limitDist x y

/-- Supremum formula `dist x y = ⨆ n, dist (S.proj n x) (S.proj n y)`. -/
theorem dist_eq_iSup_proj (x y : S.ProjectiveLimit) :
    dist x y = ⨆ n, dist (S.proj n x) (S.proj n y) := by rfl

/-- Stagewise distance is bounded by the limit distance:
`dist (S.proj n x) (S.proj n y) ≤ dist x y`. -/
theorem dist_proj_le (n : ℕ) (x y : S.ProjectiveLimit) :
    dist (S.proj n x) (S.proj n y) ≤ dist x y := le_ciSup (bddAbove_dist_val S x y) n

/-- Each coordinate projection `S.proj n : S.ProjectiveLimit → S.carrier n` is $1$-Lipschitz. -/
theorem lipschitzWith_proj (n : ℕ) : LipschitzWith 1 (S.proj n) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by simpa using S.dist_proj_le n x y

/-- Tail bound `dist x y ≤ dist (S.proj n x) (S.proj n y) + 2 * ∑' k, S.bound (n + k)`. -/
theorem dist_le_dist_proj_add (n : ℕ) (x y : S.ProjectiveLimit) :
    dist x y ≤ dist (S.proj n x) (S.proj n y) + 2 * ∑' k, S.bound (n + k) := by
  have hseq : Filter.Tendsto (fun k ↦ dist (x.val (n + k)) (y.val (n + k))) Filter.atTop
      (nhds (dist x y)) := by
    simpa [Function.comp_def, Nat.add_comm, proj_def] using
      (S.tendsto_dist_proj x y).comp (Filter.tendsto_add_atTop_nat n)
  exact le_of_tendsto hseq (Filter.Eventually.of_forall (dist_val_add_le_tsum S x y n))

private lemma tendsto_tsum_bound_shift :
    Filter.Tendsto (fun n ↦ ∑' k, S.bound (n + k)) Filter.atTop (nhds 0) := by
  have hpart : Filter.Tendsto (fun n ↦ ∑ k ∈ Finset.range n, S.bound k) Filter.atTop
      (nhds (∑' k, S.bound k)) := S.summable_bound.hasSum.tendsto_sum_nat
  have hsub : Filter.Tendsto (fun n ↦ (∑' k, S.bound k) - ∑ k ∈ Finset.range n, S.bound k)
      Filter.atTop (nhds 0) := by
    simpa [sub_self] using (tendsto_const_nhds (x := ∑' k, S.bound k)).sub hpart
  refine hsub.congr fun n ↦ ?_
  have hsplit := S.summable_bound.sum_add_tsum_nat_add n
  have hcomm : (∑' k, S.bound (k + n)) = ∑' k, S.bound (n + k) :=
    tsum_congr fun k ↦ congrArg S.bound (Nat.add_comm k n)
  linarith

/-- **Topology coincidence**: the $d_\infty$-metric topology on `S.ProjectiveLimit` equals the
topology induced from the Tychonoff product $\prod_{n \in \mathbb{N}} D_n$ via
`ProjectiveLimit.val`. -/
theorem topologicalSpace_eq_induced :
    (instMetricSpaceProjectiveLimit S).toUniformSpace.toTopologicalSpace =
      TopologicalSpace.induced ProjectiveLimit.val Pi.topologicalSpace := by
  have hcont_val : Continuous (ProjectiveLimit.val : S.ProjectiveLimit → ∀ n, S.carrier n) :=
    continuous_pi fun n ↦ (S.lipschitzWith_proj n).continuous
  refine le_antisymm (continuous_iff_le_induced.mp hcont_val) fun U hU ↦ ?_
  rw [Metric.isOpen_iff] at hU; rw [isOpen_induced_iff]
  choose δ hδ_pos hδ_ball using hU
  have hopen : ∀ x : S.ProjectiveLimit, ∀ (_ : x ∈ U), ∃ V : Set (∀ n, S.carrier n),
      IsOpen V ∧ x.val ∈ V ∧ ProjectiveLimit.val ⁻¹' V ⊆ U := fun x hx ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_tsum_bound_shift S) (δ x hx / 4)
      (by linarith [hδ_pos x hx])
    have htail : ∑' k, S.bound (N + k) < δ x hx / 4 := by
      have h0 := hN N le_rfl
      rwa [Real.dist_eq, sub_zero,
        abs_of_nonneg (tsum_nonneg fun k ↦ S.bound_nonneg (N + k))] at h0
    refine ⟨(fun f : ∀ n, S.carrier n ↦ f N) ⁻¹' ball (x.val N) (δ x hx / 2),
      isOpen_ball.preimage (continuous_apply N), mem_ball_self (by linarith [hδ_pos x hx]),
      fun y hy ↦ hδ_ball x hx (mem_ball.mpr ?_)⟩
    have hyN : dist (y.val N) (x.val N) < δ x hx / 2 := hy
    have hbound := S.dist_le_dist_proj_add N y x
    dsimp only [proj] at hbound; linarith
  choose V hV_open hxV hV_sub using hopen
  refine ⟨⋃ (x : S.ProjectiveLimit) (hx : x ∈ U), V x hx,
    isOpen_iUnion fun x ↦ isOpen_iUnion fun hx ↦ hV_open x hx, ?_⟩
  ext y; simp only [Set.mem_preimage, Set.mem_iUnion]
  exact ⟨fun ⟨x, hx, hy⟩ ↦ hV_sub x hx hy, fun hy ↦ ⟨y, hy, hxV y hy⟩⟩

/-- Canonical homeomorphism between `S.ProjectiveLimit` (with the $d_\infty$ metric) and the
subtype `{x : ∀ n, S.carrier n // ∀ n, S.retract n (x (n + 1)) = x n}` of the product space. -/
def subtypeHomeomorph :
    S.ProjectiveLimit ≃ₜ {x : ∀ n, S.carrier n // ∀ n, S.retract n (x (n + 1)) = x n} where
  toEquiv := S.subtypeEquiv
  continuous_toFun := (continuous_pi fun n ↦ (S.lipschitzWith_proj n).continuous).subtype_mk _
  continuous_invFun := by
    rw [continuous_iff_le_induced]
    change TopologicalSpace.induced Subtype.val Pi.topologicalSpace ≤
      TopologicalSpace.induced S.subtypeEquiv.invFun
        (instMetricSpaceProjectiveLimit S).toUniformSpace.toTopologicalSpace
    rw [S.topologicalSpace_eq_induced, induced_compose]; exact le_rfl

/-- `S.ProjectiveLimit` is compact whenever every stage `S.carrier n` is compact. -/
instance instCompactSpaceProjectiveLimit : CompactSpace S.ProjectiveLimit := by
  have hclosed : IsClosed {x : ∀ n, S.carrier n | ∀ n, S.retract n (x (n + 1)) = x n} := by
    have heq : {x : ∀ n, S.carrier n | ∀ n, S.retract n (x (n + 1)) = x n} =
        ⋂ n, {x : ∀ n, S.carrier n | S.retract n (x (n + 1)) = x n} := by ext x; simp
    rw [heq]
    exact isClosed_iInter fun n ↦
      isClosed_eq (((S.lipschitzWith_retract n).continuous).comp (continuous_apply (n + 1)))
        (continuous_apply n)
  have : CompactSpace {x : ∀ n, S.carrier n // ∀ n, S.retract n (x (n + 1)) = x n} :=
    isCompact_iff_compactSpace.mp hclosed.isCompact
  exact S.subtypeHomeomorph.symm.compactSpace

end LimitMetric

/-! ### 3. Multi-Step Embeddings, Isometric Sections, and `IsRealTree` on `ProjectiveLimit` -/

private def shiftTower (S : ShrinkingRealTreeTower.{u}) : ShrinkingRealTreeTower.{u} where
  carrier n := S.carrier (n + 1)
  metricSpace n := S.metricSpace (n + 1)
  compactSpace n := S.compactSpace (n + 1)
  isRealTree n := S.isRealTree (n + 1)
  embed n := S.embed (n + 1)
  retract n := S.retract (n + 1)
  bound n := S.bound (n + 1)
  isometry_embed n := S.isometry_embed (n + 1)
  lipschitzWith_retract n := S.lipschitzWith_retract (n + 1)
  retract_embed n := S.retract_embed (n + 1)
  bound_nonneg n := S.bound_nonneg (n + 1)
  summable_bound := (summable_nat_add_iff 1).mpr S.summable_bound
  dist_embed_retract_le n := S.dist_embed_retract_le (n + 1)

private def prependLimit (S : ShrinkingRealTreeTower.{u})
    (y : S.shiftTower.ProjectiveLimit) : S.ProjectiveLimit where
  val | 0 => S.retract 0 (y.val 0) | m + 1 => y.val m
  retract_succ | 0 => rfl | m + 1 => y.retract_succ m

private def embedZero (S : ShrinkingRealTreeTower.{u}) (u : S.carrier 0) : ∀ m : ℕ, S.carrier m
  | 0 => u
  | m + 1 => S.embed m (embedZero S u m)

private def sectionZero (S : ShrinkingRealTreeTower.{u}) (u : S.carrier 0) :
    S.ProjectiveLimit where
  val := embedZero S u
  retract_succ m := S.retract_embed m (embedZero S u m)

/-- Canonical isometric section $\iota_n \colon D_n \to \varprojlim D_m$, extending $u \in D_n$
upward via $i_m$ for $m \ge n$ and downward via $R_m$ for $m < n$. -/
def sectionMap : ∀ (S : ShrinkingRealTreeTower.{u}) (n : ℕ), S.carrier n → S.ProjectiveLimit
  | S, 0, u => sectionZero S u
  | S, n + 1, u => prependLimit S (sectionMap S.shiftTower n u)

/-- `S.proj n ∘ S.sectionMap n = id`. -/
@[simp, grind =]
theorem proj_sectionMap_self : ∀ (S : ShrinkingRealTreeTower.{u}) (n : ℕ) (u : S.carrier n),
    S.proj n (S.sectionMap n u) = u
  | _, 0, _ => rfl
  | S, n + 1, u => proj_sectionMap_self S.shiftTower n u

private lemma sectionMap_val_succ_of_le :
    ∀ (S : ShrinkingRealTreeTower.{u}) {n m : ℕ} (_ : n ≤ m) (u : S.carrier n),
      (S.sectionMap n u).val (m + 1) = S.embed m ((S.sectionMap n u).val m)
  | _, 0, _, _, _ => rfl
  | S, _ + 1, _ + 1, h, u =>
    sectionMap_val_succ_of_le S.shiftTower (Nat.le_of_succ_le_succ h) u

/-- Multi-step isometric transition $i_{n, m} \colon D_n \to D_m$ for $n \le m$. -/
def embedLe (S : ShrinkingRealTreeTower.{u}) {n m : ℕ} (u : S.carrier n) (_ : n ≤ m) :
    S.carrier m := S.proj m (S.sectionMap n u)

/-- `S.embedLe u (le_refl n) = u`. -/
@[simp, grind =]
theorem embedLe_refl (S : ShrinkingRealTreeTower.{u}) {n : ℕ} (u : S.carrier n) :
    S.embedLe u (le_refl n) = u := S.proj_sectionMap_self n u

/-- `S.embedLe` steps via `S.embed m`. -/
@[simp, grind =]
theorem embedLe_step (S : ShrinkingRealTreeTower.{u}) {n m : ℕ} (u : S.carrier n) (h : n ≤ m) :
    S.embedLe u (Nat.le_succ_of_le h) = S.embed m (S.embedLe u h) :=
  sectionMap_val_succ_of_le S h u

/-- For $m \ge n$, projecting `S.sectionMap n u` to stage $m$ applies `S.embedLe u h`. -/
theorem proj_sectionMap_of_le (S : ShrinkingRealTreeTower.{u}) {n m : ℕ} (h : n ≤ m)
    (u : S.carrier n) : S.proj m (S.sectionMap n u) = S.embedLe u h := by rfl

/-- `S.embedLe · h` is an isometric embedding for every $n \le m$. -/
theorem isometry_embedLe (S : ShrinkingRealTreeTower.{u}) {n m : ℕ} (h : n ≤ m) :
    Isometry (fun u : S.carrier n ↦ S.embedLe u h) := by
  induction h with
  | refl =>
    rw [show (fun u : S.carrier n ↦ S.embedLe u (le_refl n)) = id from
      funext fun u ↦ S.embedLe_refl u]; exact isometry_id
  | step h ih =>
    rw [show (fun u : S.carrier n ↦ S.embedLe u (Nat.le_succ_of_le h)) =
      S.embed _ ∘ fun u ↦ S.embedLe u h from funext fun u ↦ S.embedLe_step u h]
    exact (S.isometry_embed _).comp ih

private lemma embedZero_shift (S : ShrinkingRealTreeTower.{u}) (u : S.carrier 0) :
    ∀ m : ℕ, embedZero S.shiftTower (S.embed 0 u) m = S.embed m (embedZero S u m)
  | 0 => rfl
  | m + 1 => congrArg (S.embed (m + 1)) (embedZero_shift S u m)

/-- Coherence `S.sectionMap (n + 1) (S.embed n u) = S.sectionMap n u`. -/
@[simp, grind =]
theorem sectionMap_succ_embed : ∀ (S : ShrinkingRealTreeTower.{u}) (n : ℕ) (u : S.carrier n),
    S.sectionMap (n + 1) (S.embed n u) = S.sectionMap n u
  | S, 0, u => by
      ext m; cases m with
      | zero => exact S.retract_embed 0 u
      | succ m => exact embedZero_shift S u m
  | S, n + 1, u => congrArg (prependLimit S) (sectionMap_succ_embed S.shiftTower n u)

/-- Each `S.sectionMap n : S.carrier n → S.ProjectiveLimit` is an isometric embedding. -/
theorem isometry_sectionMap (S : ShrinkingRealTreeTower.{u}) (n : ℕ) :
    Isometry (S.sectionMap n) := by
  refine Isometry.of_dist_eq fun u v ↦ ?_
  have htail : Filter.Tendsto
      (fun k ↦ dist (S.proj (n + k) (S.sectionMap n u)) (S.proj (n + k) (S.sectionMap n v)))
      Filter.atTop (nhds (dist (S.sectionMap n u) (S.sectionMap n v))) := by
    simpa [Function.comp_def, Nat.add_comm] using
      (S.tendsto_dist_proj (S.sectionMap n u) (S.sectionMap n v)).comp
        (Filter.tendsto_add_atTop_nat n)
  have hconst : ∀ k : ℕ,
      dist (S.proj (n + k) (S.sectionMap n u)) (S.proj (n + k) (S.sectionMap n v)) = dist u v :=
    fun k ↦ by
      rw [S.proj_sectionMap_of_le (Nat.le_add_right n k),
        S.proj_sectionMap_of_le (Nat.le_add_right n k)]
      exact (S.isometry_embedLe (Nat.le_add_right n k)).dist_eq u v
  exact tendsto_nhds_unique htail
    ((tendsto_const_nhds (x := dist u v)).congr fun k ↦ (hconst k).symm)

/-- Tail approximation bound: every $x \in \varprojlim D_m$ satisfies
$\mathrm{dist}(x, \iota_n(x_n)) \le \sum_{k=0}^\infty c_{n+k}$. -/
theorem dist_sectionMap_proj_le (S : ShrinkingRealTreeTower.{u}) (n : ℕ)
    (x : S.ProjectiveLimit) :
    dist x (S.sectionMap n (S.proj n x)) ≤ ∑' k, S.bound (n + k) := by
  let z := S.sectionMap n (S.proj n x)
  have hstep : ∀ k : ℕ,
      dist (x.val (n + k)) (z.val (n + k)) ≤ ∑ j ∈ Finset.range k, S.bound (n + j) := fun k ↦ by
    induction k with
    | zero =>
      simp only [Nat.add_zero, Finset.range_zero, Finset.sum_empty]
      have hz : z.val n = x.val n := S.proj_sectionMap_self n (S.proj n x)
      rw [hz, dist_self]
    | succ k ih =>
      rw [Finset.sum_range_succ, ← Nat.add_assoc,
        sectionMap_val_succ_of_le S (Nat.le_add_right n k) (S.proj n x)]
      have hx_b : dist (x.val (n + k + 1)) (S.embed (n + k) (x.val (n + k))) ≤
          S.bound (n + k) := by
        have h := S.dist_embed_retract_le (n + k) (x.val (n + k + 1))
        rwa [x.retract_succ (n + k)] at h
      have hiso : dist (S.embed (n + k) (x.val (n + k))) (S.embed (n + k) (z.val (n + k))) =
          dist (x.val (n + k)) (z.val (n + k)) := (S.isometry_embed (n + k)).dist_eq _ _
      linarith [dist_triangle (x.val (n + k + 1)) (S.embed (n + k) (x.val (n + k)))
        (S.embed (n + k) (z.val (n + k)))]
  have hseq : Filter.Tendsto (fun k ↦ dist (x.val (n + k)) (z.val (n + k))) Filter.atTop
      (nhds (dist x z)) := by
    simpa [Function.comp_def, Nat.add_comm, proj_def] using
      (S.tendsto_dist_proj x z).comp (Filter.tendsto_add_atTop_nat n)
  refine le_of_tendsto hseq (Filter.Eventually.of_forall fun k ↦ (hstep k).trans ?_)
  exact (summable_bound_shift S n).sum_le_tsum (Finset.range k) fun j _ ↦ S.bound_nonneg (n + j)

private lemma isGromovHyperbolicWith_zero_projectiveLimit (S : ShrinkingRealTreeTower.{u}) :
    IsGromovHyperbolicWith 0 S.ProjectiveLimit := by
  rw [isGromovHyperbolicWith_iff_four_point]
  refine ⟨le_rfl, fun x y z w ↦ ?_⟩; rw [mul_zero, add_zero]
  refine le_of_tendsto ((S.tendsto_dist_proj x y).add (S.tendsto_dist_proj z w))
    (Filter.Eventually.of_forall fun n ↦ (IsRealTree.four_point_ineq
      (S.proj n x) (S.proj n y) (S.proj n z) (S.proj n w)).trans ?_)
  exact max_le_max (add_le_add (S.dist_proj_le n x z) (S.dist_proj_le n y w))
    (add_le_add (S.dist_proj_le n x w) (S.dist_proj_le n y z))

private lemma exists_isGeodesicSegment_projectiveLimit (S : ShrinkingRealTreeTower.{u})
    (x y : S.ProjectiveLimit) :
    ∃ γ : ℝ → S.ProjectiveLimit, TauCeti.IsGeodesicSegment γ x y := by
  let Γ : ℕ → ℝ → S.ProjectiveLimit := fun n t ↦
    S.sectionMap n (realTreeContract (x.val n) t (y.val n))
  have hstep : ∀ (n : ℕ) (t : ℝ), dist (Γ n t) (Γ (n + 1) t) ≤ 2 * S.bound n := fun n t ↦ by
    dsimp only [Γ]
    rw [← S.sectionMap_succ_embed n, (S.isometry_sectionMap (n + 1)).dist_eq,
      isometry_apply_realTreeContract (S.isometry_embed n), dist_comm]
    have hx : dist (x.val (n + 1)) (S.embed n (x.val n)) ≤ S.bound n := by
      have h := S.dist_embed_retract_le n (x.val (n + 1)); rwa [x.retract_succ n] at h
    have hy : dist (y.val (n + 1)) (S.embed n (y.val n)) ≤ S.bound n := by
      have h := S.dist_embed_retract_le n (y.val (n + 1)); rwa [y.retract_succ n] at h
    linarith [dist_realTreeContract_le_add (x.val (n + 1)) (S.embed n (x.val n))
      (y.val (n + 1)) (S.embed n (y.val n)) t]
  choose γ hγ using fun t ↦ cauchySeq_tendsto_of_complete
    (cauchySeq_of_dist_le_of_summable _ (fun n ↦ hstep n t) (S.summable_bound.mul_left 2))
  have htend : ∀ z : S.ProjectiveLimit,
      Filter.Tendsto (fun n ↦ S.sectionMap n (S.proj n z)) Filter.atTop (nhds z) := fun z ↦ by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_tsum_bound_shift S) ε hε
    refine ⟨N, fun n hn ↦ ?_⟩; have htail := hN n hn
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (tsum_nonneg fun k ↦ S.bound_nonneg (n + k))] at htail
    rw [dist_comm]; exact (S.dist_sectionMap_proj_le n z).trans_lt htail
  refine ⟨γ, ?_, ?_, fun s hs t ht ↦ ?_⟩
  · refine tendsto_nhds_unique (hγ 0) ((htend x).congr fun n ↦ ?_)
    dsimp only [Γ, proj]; congr 1
    have hd0 := dist_left_realTreeContract_of_mem_Icc (x.val n) ⟨le_rfl, zero_le_one⟩ (y.val n)
    rw [zero_mul] at hd0; exact dist_eq_zero.mp hd0
  · refine tendsto_nhds_unique (hγ 1) ((htend y).congr fun n ↦ ?_)
    dsimp only [Γ, proj]; congr 1
    have hd1 := dist_realTreeContract_right_of_mem_Icc (x.val n) ⟨zero_le_one, le_rfl⟩ (y.val n)
    rw [sub_self, zero_mul] at hd1; exact (dist_eq_zero.mp hd1).symm
  · have hdist_n : ∀ n : ℕ,
        dist (Γ n s) (Γ n t) = |s - t| * dist (S.proj n x) (S.proj n y) := fun n ↦ by
      dsimp only [Γ, proj]
      rw [(S.isometry_sectionMap n).dist_eq,
        dist_realTreeContract_apply_apply_of_mem_Icc (x.val n) (y.val n) hs ht]
    exact tendsto_nhds_unique (((hγ s).dist (hγ t)).congr hdist_n)
      (tendsto_const_nhds.mul (S.tendsto_dist_proj x y))

/-- The projective limit `S.ProjectiveLimit` of a `Metric.ShrinkingRealTreeTower` is an
$\mathbb{R}$-tree (`Metric.IsRealTree`). -/
instance instIsRealTreeProjectiveLimit (S : ShrinkingRealTreeTower.{u}) :
    IsRealTree S.ProjectiveLimit where
  exists_isGeodesicSegment := exists_isGeodesicSegment_projectiveLimit S
  isGromovHyperbolicWith_zero := isGromovHyperbolicWith_zero_projectiveLimit S

end ShrinkingRealTreeTower

private lemma mem_of_isPreconnected_real {S : Set ℝ} (hS : IsPreconnected S) {a b : ℝ} (x : ℝ)
    (ha : a ∈ S) (hb : b ∈ S) (hax : a ≤ x) (hxb : x ≤ b) : x ∈ S := by
  by_contra hx
  have hsub : S ⊆ Set.Iio x ∪ Set.Ioi x := fun y hy ↦
    lt_or_gt_of_ne fun hyx ↦ hx (by rwa [← hyx])
  rcases hS.subset_or_subset isOpen_Iio isOpen_Ioi
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1 h2) hsub with h | h
  · exact lt_irrefl x (hxb.trans_lt (h hb))
  · exact lt_irrefl x ((h ha).trans_le hax)

/-! ### 4. Absence of Jordan Curves, Unique Arcs, and Quotient Gate Retractions -/

section MonotoneQuotientGeometry

universe u v

variable {T : Type u} [MetricSpace T] [CompactSpace T] [IsRealTree T]
  {Y : Type v} [TopologicalSpace Y] [T2Space Y]

/-- **No Jordan curves in monotone Hausdorff quotients of compact real trees**: if $T$ is a
compact $\mathbb{R}$-tree and $\pi \colon T \to Y$ is a monotone surjection onto a Hausdorff space
$Y$, then no subset $C \subseteq Y$ is a Jordan curve (`TauCeti.IsJordanCurve`). -/
theorem IsRealTree.not_isJordanCurve_of_isMonotoneSurjection {π : T → Y}
    (hπ : TopologicalSpace.IsMonotoneSurjection π) {C : Set Y} :
    ¬ TauCeti.IsJordanCurve C := by
  intro hC
  have hπ_cl : IsClosedMap π := (hπ.isClosedMonotoneSurjection_of_compact_t2).isClosedMap
  obtain ⟨e⟩ := TauCeti.isJordanCurve_iff.mp hC
  let A_pos : Set Circle := Circle.exp '' Set.Icc (0 : ℝ) Real.pi
  let A_neg : Set Circle := Circle.exp '' Set.Icc (-Real.pi) 0
  let B_pos : Set Y := Subtype.val '' (e.symm '' A_pos)
  let B_neg : Set Y := Subtype.val '' (e.symm '' A_neg)
  have hK_pos : IsConnected (π ⁻¹' B_pos) :=
    TopologicalSpace.isConnected_preimage_of_isMonotoneSurjection hπ hπ_cl
      ((((isConnected_Icc Real.pi_pos.le).image _ Circle.exp.continuous.continuousOn).image _
        e.symm.continuous.continuousOn).image _ continuous_subtype_val.continuousOn)
  have hK_neg : IsConnected (π ⁻¹' B_neg) :=
    TopologicalSpace.isConnected_preimage_of_isMonotoneSurjection hπ hπ_cl
      ((((isConnected_Icc (neg_nonpos.mpr Real.pi_pos.le)).image _
        Circle.exp.continuous.continuousOn).image _ e.symm.continuous.continuousOn).image _
        continuous_subtype_val.continuousOn)
  obtain ⟨x₁, hx₁⟩ := hπ.surjective (e.symm 1 : C).1
  obtain ⟨x₂, hx₂⟩ := hπ.surjective (e.symm (-1) : C).1
  have h1_pos : (1 : Circle) ∈ A_pos := ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, Circle.exp_zero⟩
  have h1_neg : (1 : Circle) ∈ A_neg :=
    ⟨0, ⟨neg_nonpos.mpr Real.pi_pos.le, le_rfl⟩, Circle.exp_zero⟩
  have hm1_pos : (-1 : Circle) ∈ A_pos :=
    ⟨Real.pi, ⟨Real.pi_pos.le, le_rfl⟩, Subtype.ext (by simp [Circle.coe_exp])⟩
  have hm1_neg : (-1 : Circle) ∈ A_neg :=
    ⟨-Real.pi, ⟨le_rfl, neg_nonpos.mpr Real.pi_pos.le⟩, Subtype.ext (by simp [Circle.coe_exp])⟩
  have hseg_pos : metricSegment T x₁ x₂ ⊆ π ⁻¹' B_pos :=
    (IsRealTree.isGeodesicallyConvex_iff_subset_metricSegment.mp
      (IsRealTree.isPreconnected_iff_isGeodesicallyConvex.mp hK_pos.isPreconnected)) _
      ⟨e.symm 1, ⟨1, h1_pos, rfl⟩, hx₁.symm⟩ _ ⟨e.symm (-1), ⟨-1, hm1_pos, rfl⟩, hx₂.symm⟩
  have hseg_neg : metricSegment T x₁ x₂ ⊆ π ⁻¹' B_neg :=
    (IsRealTree.isGeodesicallyConvex_iff_subset_metricSegment.mp
      (IsRealTree.isPreconnected_iff_isGeodesicallyConvex.mp hK_neg.isPreconnected)) _
      ⟨e.symm 1, ⟨1, h1_neg, rfl⟩, hx₁.symm⟩ _ ⟨e.symm (-1), ⟨-1, hm1_neg, rfl⟩, hx₂.symm⟩
  have hseg_C : ∀ x ∈ metricSegment T x₁ x₂, π x ∈ C := fun x hx ↦ by
    obtain ⟨w, _, hw⟩ := hseg_pos hx; exact hw ▸ w.2
  let g : metricSegment T x₁ x₂ → Circle := fun x ↦ e ⟨π x.1, hseg_C x.1 x.2⟩
  have hg_cont : Continuous g :=
    e.continuous.comp ((hπ.continuous.comp continuous_subtype_val).subtype_mk _)
  have hre_conn : IsPreconnected ((fun z : Circle ↦ (z : ℂ).re) '' Set.range g) := by
    have : ConnectedSpace (metricSegment T x₁ x₂) :=
      isConnected_iff_connectedSpace.mp (IsRealTree.isConnected_metricSegment x₁ x₂)
    exact (isPreconnected_range hg_cont).image _
      (Complex.continuous_re.comp continuous_subtype_val).continuousOn
  have h1_mem : (1 : ℝ) ∈ (fun z : Circle ↦ (z : ℂ).re) '' Set.range g :=
    ⟨1, ⟨⟨x₁, left_mem_metricSegment x₁ x₂⟩, by
      dsimp only [g]; rw [show (⟨π x₁, _⟩ : C) = e.symm 1 from Subtype.ext hx₁,
        e.apply_symm_apply]⟩, by simp⟩
  have hm1_mem : (-1 : ℝ) ∈ (fun z : Circle ↦ (z : ℂ).re) '' Set.range g :=
    ⟨-1, ⟨⟨x₂, right_mem_metricSegment x₁ x₂⟩, by
      dsimp only [g]; rw [show (⟨π x₂, _⟩ : C) = e.symm (-1) from Subtype.ext hx₂,
        e.apply_symm_apply]⟩, by simp⟩
  obtain ⟨z, ⟨x₀, rfl⟩, hz_re⟩ :=
    mem_of_isPreconnected_real hre_conn 0 hm1_mem h1_mem (by norm_num) (by norm_num)
  have hz_pos : g x₀ ∈ A_pos := by
    obtain ⟨w, ⟨z, hzA, rfl⟩, hwx⟩ := hseg_pos x₀.2
    have hweq : e.symm z = ⟨π x₀.1, hseg_C x₀.1 x₀.2⟩ := Subtype.ext hwx
    dsimp only [g]; rw [← hweq, e.apply_symm_apply]; exact hzA
  have hz_neg : g x₀ ∈ A_neg := by
    obtain ⟨w, ⟨z, hzA, rfl⟩, hwx⟩ := hseg_neg x₀.2
    have hweq : e.symm z = ⟨π x₀.1, hseg_C x₀.1 x₀.2⟩ := Subtype.ext hwx
    dsimp only [g]; rw [← hweq, e.apply_symm_apply]; exact hzA
  have him_nonneg : 0 ≤ ((g x₀ : Circle) : ℂ).im := by
    obtain ⟨t, ht, hteq⟩ := hz_pos
    rw [← hteq, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    exact Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2
  have him_nonpos : ((g x₀ : Circle) : ℂ).im ≤ 0 := by
    obtain ⟨t, ht, hteq⟩ := hz_neg
    rw [← hteq, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr ht.2) (neg_le.mp ht.1)
    rw [Real.sin_neg] at hsin; linarith
  exact Circle.coe_ne_zero (g x₀) (Complex.ext hz_re (le_antisymm him_nonpos him_nonneg))

omit [CompactSpace T] [T2Space Y] in
private lemma image_metricSegment_eq_of_isMonotoneSurjection {π : T → Y}
    (hπ : TopologicalSpace.IsMonotoneSurjection π) {x₁ x₂ x₁' x₂' : T}
    (h₁ : π x₁ = π x₁') (h₂ : π x₂ = π x₂') :
    π '' metricSegment T x₁ x₂ = π '' metricSegment T x₁' x₂' := by
  have hsub : ∀ {a b a' b' : T}, π a = π a' → π b = π b' →
      π '' metricSegment T a b ⊆ π '' metricSegment T a' b' := by
    rintro a b a' b' ha hb _ ⟨w, hw, rfl⟩
    have hFa : metricSegment T a a' ⊆ π ⁻¹' {π a'} :=
      (IsRealTree.isGeodesicallyConvex_iff_subset_metricSegment.mp
        (IsRealTree.isPreconnected_iff_isGeodesicallyConvex.mp
          (hπ.isConnected_preimage_singleton (π a')).isPreconnected)) _ ha _ rfl
    have hFb : metricSegment T b' b ⊆ π ⁻¹' {π b'} :=
      (IsRealTree.isGeodesicallyConvex_iff_subset_metricSegment.mp
        (IsRealTree.isPreconnected_iff_isGeodesicallyConvex.mp
          (hπ.isConnected_preimage_singleton (π b')).isPreconnected)) _ rfl _ hb
    rcases IsRealTree.metricSegment_subset_union a a' b hw with hwa | hwb
    · exact ⟨a', left_mem_metricSegment a' b', (hFa hwa).symm⟩
    · rcases IsRealTree.metricSegment_subset_union a' b' b hwb with hwab | hwbb
      · exact ⟨w, hwab, rfl⟩
      · exact ⟨b', right_mem_metricSegment a' b', (hFb hwbb).symm⟩
  exact Set.Subset.antisymm (hsub h₁ h₂) (hsub h₁.symm h₂.symm)

private noncomputable def quotientArc {π : T → Y}
    (hπ : TopologicalSpace.IsMonotoneSurjection π) (y₁ y₂ : Y) : Set Y :=
  π '' metricSegment T (hπ.surjective y₁).choose (hπ.surjective y₂).choose

omit [CompactSpace T] [T2Space Y] in
private lemma quotientArc_eq_image {π : T → Y}
    (hπ : TopologicalSpace.IsMonotoneSurjection π) {y₁ y₂ : Y} {x₁ x₂ : T}
    (hx₁ : π x₁ = y₁) (hx₂ : π x₂ = y₂) :
    quotientArc hπ y₁ y₂ = π '' metricSegment T x₁ x₂ :=
  image_metricSegment_eq_of_isMonotoneSurjection hπ
    ((hπ.surjective y₁).choose_spec.trans hx₁.symm)
    ((hπ.surjective y₂).choose_spec.trans hx₂.symm)

private lemma exists_injective_path_quotientArc {π : T → Y}
    (hπ : TopologicalSpace.IsMonotoneSurjection π) {y₁ y₂ : Y} (hne : y₁ ≠ y₂) :
    ∃ α : Path y₁ y₂, Function.Injective α ∧ Set.range α = quotientArc hπ y₁ y₂ := by
  let x₁ := (hπ.surjective y₁).choose
  let x₂ := (hπ.surjective y₂).choose
  have hx₁ : π x₁ = y₁ := (hπ.surjective y₁).choose_spec
  have hx₂ : π x₂ = y₂ := (hπ.surjective y₂).choose_spec
  have hpc : IsPathConnected (quotientArc hπ y₁ y₂) :=
    (IsRealTree.isPathConnected_metricSegment x₁ x₂).image hπ.continuous
  obtain ⟨α, hα_inj, hα_sub⟩ := hpc.exists_injective_path
    ⟨x₁, left_mem_metricSegment x₁ x₂, hx₁⟩ ⟨x₂, right_mem_metricSegment x₁ x₂, hx₂⟩ hne
  refine ⟨α, hα_inj, Set.Subset.antisymm hα_sub ?_⟩
  have hπ_cl : IsClosedMap π := (hπ.isClosedMonotoneSurjection_of_compact_t2).isClosedMap
  have hpre_conn : IsConnected (π ⁻¹' Set.range α) :=
    TopologicalSpace.isConnected_preimage_of_isMonotoneSurjection hπ hπ_cl
      ⟨⟨y₁, α.source_mem_range⟩, isPreconnected_range α.continuous⟩
  have hseg : metricSegment T x₁ x₂ ⊆ π ⁻¹' Set.range α :=
    (IsRealTree.isGeodesicallyConvex_iff_subset_metricSegment.mp
      (IsRealTree.isPreconnected_iff_isGeodesicallyConvex.mp hpre_conn.isPreconnected)) _
      (by rw [Set.mem_preimage, hx₁]; exact α.source_mem_range) _
      (by rw [Set.mem_preimage, hx₂]; exact α.target_mem_range)
  rintro _ ⟨w, hw, rfl⟩; exact hseg hw

omit [IsRealTree T] in
private lemma preimage_continuum_props {π : T → Y}
    (hπ : TopologicalSpace.IsMonotoneSurjection π) {S : Set Y}
    (hS : TopologicalSpace.IsContinuum S) :
    (π ⁻¹' S).Nonempty ∧ IsCompact (π ⁻¹' S) ∧ IsPreconnected (π ⁻¹' S) := by
  obtain ⟨y₀, hy₀⟩ := hS.nonempty
  obtain ⟨x₀, hx₀⟩ := hπ.surjective y₀
  have hπ_cl : IsClosedMap π := (hπ.isClosedMonotoneSurjection_of_compact_t2).isClosedMap
  exact ⟨⟨x₀, by rw [Set.mem_preimage, hx₀]; exact hy₀⟩,
    (hS.isClosed.preimage hπ.continuous).isCompact,
    (TopologicalSpace.isConnected_preimage_of_isMonotoneSurjection
      hπ hπ_cl hS.isConnected).isPreconnected⟩

private noncomputable def quotientGateFun {π : T → Y}
    (hπ : TopologicalSpace.IsMonotoneSurjection π) {S : Set Y}
    (hS : TopologicalSpace.IsContinuum S) (y : Y) : ↥S :=
  let hp := preimage_continuum_props hπ hS
  let g := realTreeGate hp.1 hp.2.1 hp.2.2 (hπ.surjective y).choose
  ⟨π g.1, g.2⟩

private lemma quotientGateFun_pi {π : T → Y}
    (hπ : TopologicalSpace.IsMonotoneSurjection π) {S : Set Y}
    (hS : TopologicalSpace.IsContinuum S) (x : T) :
    quotientGateFun hπ hS (π x) =
      ⟨π (realTreeGate (preimage_continuum_props hπ hS).1
          (preimage_continuum_props hπ hS).2.1
          (preimage_continuum_props hπ hS).2.2 x : T),
        (realTreeGate (preimage_continuum_props hπ hS).1
          (preimage_continuum_props hπ hS).2.1
          (preimage_continuum_props hπ hS).2.2 x).2⟩ := by
  let hp := preimage_continuum_props hπ hS
  let a := (hπ.surjective (π x)).choose
  have hab : π a = π x := (hπ.surjective (π x)).choose_spec
  apply Subtype.ext; dsimp only [quotientGateFun]
  by_cases hya : π a ∈ S
  · have haS : a ∈ π ⁻¹' S := hya
    have hxS : x ∈ π ⁻¹' S := by rw [Set.mem_preimage, ← hab]; exact hya
    rw [realTreeGate_coe_of_mem hp.1 hp.2.1 hp.2.2 haS,
      realTreeGate_coe_of_mem hp.1 hp.2.1 hp.2.2 hxS, hab]
  · have hsub : π ⁻¹' {π a} ⊆ (π ⁻¹' S)ᶜ := fun z hz hzS ↦ by
      have hz' : π z = π a := hz; exact hya (hz' ▸ hzS)
    have hga := realTreeGate_eq_of_isPreconnected_subset_compl hp.1 hp.2.1 hp.2.2
      (hπ.isConnected_preimage_singleton (π a)).isPreconnected hsub (rfl : π a = π a) hab.symm
    exact congrArg (π ∘ Subtype.val) hga

private noncomputable def quotientGate {π : T → Y}
    (hπ : TopologicalSpace.IsMonotoneSurjection π) {S : Set Y}
    (hS : TopologicalSpace.IsContinuum S) : C(Y, ↥S) where
  toFun := quotientGateFun hπ hS
  continuous_toFun := by
    let hp := preimage_continuum_props hπ hS
    have hπ_cl : IsClosedMap π := (hπ.isClosedMonotoneSurjection_of_compact_t2).isClosedMap
    have hq : Topology.IsQuotientMap π := hπ_cl.isQuotientMap hπ.continuous hπ.surjective
    rw [hq.continuous_iff]
    have hcomp : quotientGateFun hπ hS ∘ π = fun x : T ↦
        (⟨π (realTreeGate hp.1 hp.2.1 hp.2.2 x : T),
          (realTreeGate hp.1 hp.2.1 hp.2.2 x).2⟩ : ↥S) :=
      funext (quotientGateFun_pi hπ hS)
    rw [hcomp]
    exact (hπ.continuous.comp (continuous_coe_realTreeGate hp.1 hp.2.1 hp.2.2)).subtype_mk _

private lemma quotientGate_apply_pi {π : T → Y}
    (hπ : TopologicalSpace.IsMonotoneSurjection π) {S : Set Y}
    (hS : TopologicalSpace.IsContinuum S) (x : T) :
    (quotientGate hπ hS (π x) : Y) =
      π (realTreeGate (preimage_continuum_props hπ hS).1
        (preimage_continuum_props hπ hS).2.1
        (preimage_continuum_props hπ hS).2.2 x : T) :=
  congrArg Subtype.val (quotientGateFun_pi hπ hS x)

private lemma quotientGate_eq_of_mem {π : T → Y}
    (hπ : TopologicalSpace.IsMonotoneSurjection π) {S : Set Y}
    (hS : TopologicalSpace.IsContinuum S) {y : Y} (hy : y ∈ S) :
    quotientGate hπ hS y = ⟨y, hy⟩ := by
  obtain ⟨x, rfl⟩ := hπ.surjective y
  have hxS : x ∈ π ⁻¹' S := hy
  apply Subtype.ext; rw [quotientGate_apply_pi, realTreeGate_coe_of_mem _ _ _ hxS]

private lemma quotientGate_mem_quotientArc {π : T → Y}
    (hπ : TopologicalSpace.IsMonotoneSurjection π) {S : Set Y}
    (hS : TopologicalSpace.IsContinuum S) (y : Y) {s : Y} (hs : s ∈ S) :
    (quotientGate hπ hS y : Y) ∈ quotientArc hπ y s := by
  obtain ⟨x, rfl⟩ := hπ.surjective y
  obtain ⟨w, rfl⟩ := hπ.surjective s
  have hwS : w ∈ π ⁻¹' S := hs
  rw [quotientArc_eq_image hπ rfl rfl, quotientGate_apply_pi]
  exact ⟨_, realTreeGate_mem_metricSegment _ _ _ x hwS, rfl⟩

private lemma quotientArc_quotientGate_inter_eq_singleton {π : T → Y}
    (hπ : TopologicalSpace.IsMonotoneSurjection π) {S : Set Y}
    (hS : TopologicalSpace.IsContinuum S) (y : Y) :
    quotientArc hπ (quotientGate hπ hS y : Y) y ∩ S = {(quotientGate hπ hS y : Y)} := by
  obtain ⟨x, rfl⟩ := hπ.surjective y
  let hp := preimage_continuum_props hπ hS
  let g := realTreeGate hp.1 hp.2.1 hp.2.2 x
  rw [quotientGate_apply_pi hπ hS x, quotientArc_eq_image hπ rfl rfl]
  refine Set.Subset.antisymm ?_
    (Set.singleton_subset_iff.mpr ⟨⟨g.1, left_mem_metricSegment g.1 x, rfl⟩, g.2⟩)
  rintro _ ⟨⟨u, hu_seg, rfl⟩, huS⟩
  have hu_seg' : u ∈ metricSegment T x g.1 := by rwa [metricSegment_comm] at hu_seg
  have hug : u = g.1 := Set.mem_singleton_iff.mp
    ((metricSegment_realTreeGate_inter_eq_singleton hp.1 hp.2.1 hp.2.2 x) ▸
      ⟨hu_seg', (show u ∈ π ⁻¹' S from huS)⟩)
  exact Set.mem_singleton_iff.mpr (congrArg π hug)

private lemma quotientGate_eq_on_entry_arc {π : T → Y}
    (hπ : TopologicalSpace.IsMonotoneSurjection π) {S : Set Y}
    (hS : TopologicalSpace.IsContinuum S) (y : Y)
    {z : Y} (hz : z ∈ quotientArc hπ (quotientGate hπ hS y : Y) y) :
    quotientGate hπ hS z = quotientGate hπ hS y := by
  obtain ⟨x, rfl⟩ := hπ.surjective y
  let hp := preimage_continuum_props hπ hS
  let g := realTreeGate hp.1 hp.2.1 hp.2.2 x
  rw [quotientGate_apply_pi hπ hS x, quotientArc_eq_image hπ rfl rfl] at hz
  obtain ⟨u, hu_seg, rfl⟩ := hz
  apply Subtype.ext; rw [quotientGate_apply_pi, quotientGate_apply_pi]
  have hgu : realTreeGate hp.1 hp.2.1 hp.2.2 u = g := by
    rw [eq_comm, eq_realTreeGate_iff]; intro b hb
    have hxb := dist_eq_dist_add_dist_realTreeGate hp.1 hp.2.1 hp.2.2 x hb
    have hu_eq := mem_metricSegment_iff.mp (metricSegment_comm g.1 x ▸ hu_seg)
    exact mem_metricSegment_iff.mpr (by linarith [dist_triangle u g.1 b, dist_triangle x u b])
  exact congrArg (π ∘ Subtype.val) hgu

private lemma quotientGate_quotientGate_of_subset {π : T → Y}
    (hπ : TopologicalSpace.IsMonotoneSurjection π) {S₁ S₂ : Set Y}
    (hS₁ : TopologicalSpace.IsContinuum S₁) (hS₂ : TopologicalSpace.IsContinuum S₂)
    (hsub : S₁ ⊆ S₂) (y : Y) :
    quotientGate hπ hS₁ (quotientGate hπ hS₂ y : Y) = quotientGate hπ hS₁ y := by
  obtain ⟨x, rfl⟩ := hπ.surjective y
  apply Subtype.ext; rw [quotientGate_apply_pi, quotientGate_apply_pi, quotientGate_apply_pi]
  exact congrArg (π ∘ Subtype.val)
    (realTreeGate_realTreeGate_of_subset _ _ _ _ _ _ (Set.preimage_mono hsub) x)

end MonotoneQuotientGeometry

/-! ### 5. Inductive Pushout Exhaustion and Main Metrization Theorem -/

private def shiftLeftIcc (c : ℝ) (hc : 0 < c) : C(unitInterval, Set.Icc (-1 : ℝ) c) where
  toFun t := ⟨(t : ℝ) - 1, by linarith [t.2.1], by linarith [t.2.2]⟩
  continuous_toFun := (continuous_subtype_val.sub continuous_const).subtype_mk _

private lemma injective_shiftLeftIcc (c : ℝ) (hc : 0 < c) :
    Function.Injective (shiftLeftIcc c hc) := fun s t h ↦ by
  have hv : (s : ℝ) - 1 = (t : ℝ) - 1 := congrArg Subtype.val h
  exact Subtype.ext (by linarith)

private lemma dist_shiftLeftIcc_gate_le (c : ℝ) (hc : 0 < c) (u : Set.Icc (-1 : ℝ) c) :
    dist u (realTreePathGate (shiftLeftIcc c hc) u : Set.Icc (-1 : ℝ) c) ≤ c := by
  by_cases hu : (u : ℝ) ≤ 0
  · have hmem : u ∈ Set.range (shiftLeftIcc c hc) :=
      ⟨⟨(u : ℝ) + 1, by linarith [u.2.1], by linarith⟩, by ext; dsimp [shiftLeftIcc]; ring⟩
    rw [realTreePathGate_def, realTreeGate_coe_of_mem _ _ _ hmem, dist_self]; exact hc.le
  · have h0_mem : (⟨0, by norm_num, hc.le⟩ : Set.Icc (-1 : ℝ) c) ∈
        Set.range (shiftLeftIcc c hc) := ⟨1, by ext; dsimp [shiftLeftIcc]; ring⟩
    have hle := dist_realTreeGate_le (Set.range_nonempty (shiftLeftIcc c hc))
      (isCompact_range (shiftLeftIcc c hc).continuous)
      (isPreconnected_range (shiftLeftIcc c hc).continuous) u h0_mem
    rw [← realTreePathGate_def] at hle
    have hd0 : dist u (⟨0, by norm_num, hc.le⟩ : Set.Icc (-1 : ℝ) c) = (u : ℝ) := by
      change |(u : ℝ) - 0| = (u : ℝ); rw [sub_zero, abs_of_pos (lt_of_not_ge hu)]
    linarith [u.2.2]

private noncomputable def clampScaleIcc (c : ℝ) (hc : 0 < c) :
    C(Set.Icc (-1 : ℝ) c, unitInterval) where
  toFun s := ⟨max 0 ((s : ℝ) / c), le_max_left _ _,
    max_le zero_le_one ((div_le_one hc).mpr s.2.2)⟩
  continuous_toFun := (continuous_const.max (continuous_subtype_val.div_const c)).subtype_mk _

section MetrizationProof

universe u v

private structure ExhaustionStage (Y : Type v) [TopologicalSpace Y] where
  set : Set Y
  isContinuum : TopologicalSpace.IsContinuum set
  tree : Type
  metricSpace : MetricSpace tree
  compactSpace : CompactSpace tree
  isRealTree : IsRealTree tree
  homeo : ↥set ≃ₜ tree

variable {T : Type u} [MetricSpace T] [CompactSpace T] [IsRealTree T]
  {Y : Type v} [TopologicalSpace Y] [T2Space Y]

private local instance instMetricSpaceExhaustionStageTree (E : ExhaustionStage Y) :
    MetricSpace E.tree := E.metricSpace

private local instance instCompactSpaceExhaustionStageTree (E : ExhaustionStage Y) :
    CompactSpace E.tree := E.compactSpace

private local instance instIsRealTreeExhaustionStageTree (E : ExhaustionStage Y) :
    IsRealTree E.tree := E.isRealTree

private structure ExhaustionStep {π : T → Y} (hπ : TopologicalSpace.IsMonotoneSurjection π)
    (E : ExhaustionStage Y) (p_next : Y) (c : ℝ) where
  next : ExhaustionStage Y
  subset : E.set ⊆ next.set
  mem_next : p_next ∈ next.set
  embed : E.tree → next.tree
  retract : next.tree → E.tree
  isometry_embed : Isometry embed
  lipschitzWith_retract : LipschitzWith 1 retract
  retract_embed : ∀ u, retract (embed u) = u
  dist_embed_retract_le : ∀ z, dist z (embed (retract z)) ≤ c
  embed_homeo : ∀ y : ↥E.set, embed (E.homeo y) = next.homeo ⟨y.1, subset y.2⟩
  retract_homeo : ∀ z : ↥next.set,
    retract (next.homeo z) = E.homeo (quotientGate hπ E.isContinuum z.1)

private noncomputable def buildExhaustionStep {π : T → Y}
    (hπ : TopologicalSpace.IsMonotoneSurjection π)
    (E : ExhaustionStage Y) (p_next : Y) {c : ℝ} (hc : 0 < c) :
    ExhaustionStep hπ E p_next c := by
  classical
  exact if hp : p_next ∈ E.set then
    { next := E, subset := Set.Subset.rfl, mem_next := hp, embed := id, retract := id,
      isometry_embed := isometry_id, lipschitzWith_retract := LipschitzWith.id,
      retract_embed := fun _ ↦ rfl,
      dist_embed_retract_le := fun z ↦ by change dist z z ≤ c; rw [dist_self]; exact hc.le,
      embed_homeo := fun _ ↦ rfl,
      retract_homeo := fun z ↦ by rw [quotientGate_eq_of_mem hπ E.isContinuum z.2]; rfl }
  else by
    let q := quotientGate hπ E.isContinuum p_next
    have hqp_ne : (q : Y) ≠ p_next := fun h ↦ hp (h ▸ q.2)
    let hα := exists_injective_path_quotientArc hπ hqp_ne
    let α := hα.choose
    have hα_inj : Function.Injective α := hα.choose_spec.1
    have hα_range : Set.range α = quotientArc hπ (q : Y) p_next := hα.choose_spec.2
    have hα_inter : Set.range α ∩ E.set = {(q : Y)} := by
      rw [hα_range]; exact quotientArc_quotientGate_inter_eq_singleton hπ E.isContinuum p_next
    let S_next : Set Y := E.set ∪ Set.range α
    have hS_next : TopologicalSpace.IsContinuum S_next := by
      rw [TopologicalSpace.isContinuum_iff]
      exact ⟨⟨q.1, Or.inl q.2⟩, E.isContinuum.isCompact.union (isCompact_range α.continuous),
        E.isContinuum.isConnected.union ⟨q.1, q.2, α.source_mem_range⟩
          ⟨⟨q.1, α.source_mem_range⟩, isPreconnected_range α.continuous⟩⟩
    let f₁ := shiftLeftIcc c hc
    have : Fact (Function.Injective f₁) := ⟨injective_shiftLeftIcc c hc⟩
    let f₂ : C(unitInterval, E.tree) := ContinuousMap.const unitInterval (E.homeo q)
    let P := RealTreePathPushout f₁ f₂
    let τ := clampScaleIcc c hc
    let g₁ : C(Set.Icc (-1 : ℝ) c, ↥S_next) :=
      ⟨fun s ↦ ⟨α (τ s), Or.inr (Set.mem_range_self (τ s))⟩,
        (α.continuous.comp τ.continuous).subtype_mk _⟩
    let g₂ : C(E.tree, ↥S_next) :=
      ⟨fun u ↦ ⟨(E.homeo.symm u : Y), Or.inl (E.homeo.symm u).2⟩,
        (continuous_subtype_val.comp E.homeo.symm.continuous).subtype_mk _⟩
    have hg : ∀ t : unitInterval, g₁ (f₁ t) = g₂ (f₂ t) := fun t ↦ by
      apply Subtype.ext
      have hle : (f₁ t : ℝ) ≤ 0 := by dsimp [f₁, shiftLeftIcc]; linarith [t.2.2]
      have hτ0 : τ (f₁ t) = 0 :=
        Subtype.ext (max_eq_left (div_nonpos_of_nonpos_of_nonneg hle hc.le))
      change α (τ (f₁ t)) = (E.homeo.symm (E.homeo q) : Y)
      rw [hτ0, α.source, E.homeo.symm_apply_apply]
    let ψ : C(P, ↥S_next) := RealTreePathPushout.desc f₁ f₂ g₁ g₂ hg
    have hψ_surj : Function.Surjective ψ := by
      rintro ⟨y, hy | ⟨t, rfl⟩⟩
      · refine ⟨realTreePathPushoutInr f₁ f₂ (E.homeo ⟨y, hy⟩), Subtype.ext ?_⟩
        change (E.homeo.symm (E.homeo ⟨y, hy⟩) : Y) = y; rw [E.homeo.symm_apply_apply]
      · let s : Set.Icc (-1 : ℝ) c := ⟨(t : ℝ) * c, by linarith [mul_nonneg t.2.1 hc.le],
          mul_le_of_le_one_left hc.le t.2.2⟩
        refine ⟨realTreePathPushoutInl f₁ f₂ s, Subtype.ext ?_⟩
        change α (τ s) = α t; congr 1; ext; dsimp [τ, clampScaleIcc, s]
        rw [mul_div_cancel_right₀ _ hc.ne', max_eq_right t.2.1]
    have hψ_inj : Function.Injective ψ := by
      have hinl_le : ∀ s : Set.Icc (-1 : ℝ) c, (s : ℝ) ≤ 0 →
          realTreePathPushoutInl f₁ f₂ s = realTreePathPushoutInr f₁ f₂ (E.homeo q) :=
        fun s hs ↦ by
          let t : unitInterval := ⟨(s : ℝ) + 1, by linarith [s.2.1], by linarith⟩
          have hft : f₁ t = s := by ext; dsimp [f₁, shiftLeftIcc, t]; ring
          rw [← hft]; exact realTreePathPushoutInl_apply_eq_inr f₁ f₂ t
      have hcross : ∀ (u : E.tree) (s : Set.Icc (-1 : ℝ) c), 0 < (s : ℝ) →
          (E.homeo.symm u : Y) ≠ α (τ s) := fun u s hs hv ↦ by
        have hq_eq : α (τ s) = (q : Y) := Set.mem_singleton_iff.mp
          (hα_inter ▸ ⟨Set.mem_range_self (τ s), hv ▸ (E.homeo.symm u).2⟩)
        have ht0 : τ s = 0 := hα_inj (hq_eq.trans α.source.symm)
        have hpos : 0 < (τ s : ℝ) := lt_max_of_lt_right (div_pos hs hc)
        rw [ht0] at hpos; exact lt_irrefl 0 hpos
      have hnorm : ∀ z : P, (∃ u : E.tree, z = realTreePathPushoutInr f₁ f₂ u) ∨
          ∃ s : Set.Icc (-1 : ℝ) c, 0 < (s : ℝ) ∧ z = realTreePathPushoutInl f₁ f₂ s := fun z ↦ by
        rcases RealTreePathPushout.eq_inl_or_inr z with ⟨s, rfl⟩ | ⟨u, rfl⟩
        · exact if hs : (s : ℝ) ≤ 0 then Or.inl ⟨E.homeo q, hinl_le s hs⟩
            else Or.inr ⟨s, lt_of_not_ge hs, rfl⟩
        · exact Or.inl ⟨u, rfl⟩
      intro z₁ z₂ hz; dsimp only [ψ] at hz
      rcases hnorm z₁ with ⟨u₁, rfl⟩ | ⟨s₁, hs₁, rfl⟩ <;>
        rcases hnorm z₂ with ⟨u₂, rfl⟩ | ⟨s₂, hs₂, rfl⟩
      · rw [RealTreePathPushout.desc_inr, RealTreePathPushout.desc_inr] at hz
        have hv : (E.homeo.symm u₁ : Y) = (E.homeo.symm u₂ : Y) :=
          congrArg (Subtype.val : ↥S_next → Y) hz
        exact congrArg (realTreePathPushoutInr f₁ f₂) (E.homeo.symm.injective (Subtype.ext hv))
      · rw [RealTreePathPushout.desc_inr, RealTreePathPushout.desc_inl] at hz
        exact (hcross u₁ s₂ hs₂ (congrArg Subtype.val hz)).elim
      · rw [RealTreePathPushout.desc_inl, RealTreePathPushout.desc_inr] at hz
        exact (hcross u₂ s₁ hs₁ (congrArg Subtype.val hz).symm).elim
      · rw [RealTreePathPushout.desc_inl, RealTreePathPushout.desc_inl] at hz
        have hτ_eq : (τ s₁ : ℝ) = (τ s₂ : ℝ) :=
          congrArg Subtype.val (hα_inj (congrArg Subtype.val hz))
        dsimp [τ, clampScaleIcc] at hτ_eq
        rw [max_eq_right (div_pos hs₁ hc).le, max_eq_right (div_pos hs₂ hc).le,
          div_left_inj₀ hc.ne'] at hτ_eq
        exact congrArg (realTreePathPushoutInl f₁ f₂) (Subtype.ext hτ_eq)
    let ψHomeo : P ≃ₜ ↥S_next :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩) ψ.continuous
    have hφ_const : ∀ a : ↥(Set.range f₁),
        realTreePushoutTransition f₁ Fact.out f₂ a = E.homeo q := fun a ↦ by
      obtain ⟨t, ht⟩ := a.2
      rw [show a = ⟨f₁ t, Set.mem_range_self t⟩ from Subtype.ext ht.symm,
        realTreePushoutTransition_apply_coe]; rfl
    refine
      { next :=
          { set := S_next, isContinuum := hS_next, tree := P
            metricSpace := inferInstance, compactSpace := inferInstance
            isRealTree := inferInstance, homeo := ψHomeo.symm }
        subset := Set.subset_union_left, mem_next := Or.inr ⟨1, α.target⟩
        embed := realTreePathPushoutInr f₁ f₂, retract := realTreePushoutRetract f₁ f₂
        isometry_embed := isometry_realTreePathPushoutInr f₁ f₂
        lipschitzWith_retract := lipschitzWith_realTreePushoutRetract f₁ f₂
        retract_embed := realTreePushoutRetract_inr f₁ f₂
        dist_embed_retract_le :=
          dist_inr_realTreePushoutRetract_le f₁ f₂ (dist_shiftLeftIcc_gate_le c hc)
        embed_homeo := fun y ↦ by
          apply ψHomeo.injective; rw [ψHomeo.apply_symm_apply]; apply Subtype.ext
          change (E.homeo.symm (E.homeo y) : Y) = y.1; rw [E.homeo.symm_apply_apply]
        retract_homeo := fun z ↦ by
          obtain ⟨w, rfl⟩ : ∃ w : P, ψHomeo w = z := ⟨ψHomeo.symm z, ψHomeo.apply_symm_apply z⟩
          rw [ψHomeo.symm_apply_apply]
          rcases RealTreePathPushout.eq_inl_or_inr w with ⟨s, rfl⟩ | ⟨u, rfl⟩
          · rw [realTreePushoutRetract_inl, hφ_const]
            have hmem : (ψHomeo (realTreePathPushoutInl f₁ f₂ s) : Y) ∈
                quotientArc hπ (q : Y) p_next := by rw [← hα_range]; exact ⟨τ s, rfl⟩
            rw [quotientGate_eq_on_entry_arc hπ E.isContinuum p_next hmem]
          · rw [realTreePushoutRetract_inr]
            have hz_val : (ψHomeo (realTreePathPushoutInr f₁ f₂ u) : Y) =
                (E.homeo.symm u : Y) := rfl
            rw [hz_val, quotientGate_eq_of_mem hπ E.isContinuum (E.homeo.symm u).2]
            exact (E.homeo.apply_symm_apply u).symm }

private lemma exists_cut_separation {π : T → Y}
    (hπ : TopologicalSpace.IsMonotoneSurjection π) {y₁ y₂ : Y} (hne : y₁ ≠ y₂) :
    ∃ (z₀ : Y) (U_Y V_Y : Set Y),
      IsOpen U_Y ∧ IsOpen V_Y ∧ Disjoint U_Y V_Y ∧ U_Y ∪ V_Y = {z₀}ᶜ ∧
        y₁ ∈ U_Y ∧ y₂ ∈ V_Y ∧ (∀ p ∈ U_Y, quotientArc hπ y₁ p ⊆ U_Y) ∧
        Disjoint (quotientArc hπ y₂ z₀) U_Y := by
  obtain ⟨α, hα_inj, hα_range⟩ := exists_injective_path_quotientArc hπ hne
  let mid : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let z₀ : Y := α mid
  have hz₀_ne₁ : z₀ ≠ y₁ := fun h ↦ by
    have hv : (mid : ℝ) = 0 := congrArg Subtype.val (hα_inj (h.trans α.source.symm))
    norm_num [mid] at hv
  have hz₀_ne₂ : z₀ ≠ y₂ := fun h ↦ by
    have hv : (mid : ℝ) = 1 := congrArg Subtype.val (hα_inj (h.trans α.target.symm))
    norm_num [mid] at hv
  let x₁ := (hπ.surjective y₁).choose; let x₂ := (hπ.surjective y₂).choose
  have hx₁ : π x₁ = y₁ := (hπ.surjective y₁).choose_spec
  have hx₂ : π x₂ = y₂ := (hπ.surjective y₂).choose_spec
  have hz₀_mem : z₀ ∈ π '' metricSegment T x₁ x₂ := by
    rw [← quotientArc_eq_image hπ hx₁ hx₂, ← hα_range]; exact Set.mem_range_self mid
  obtain ⟨w₀, hw₀_seg, hw₀_π⟩ := hz₀_mem
  let K₀ : Set T := π ⁻¹' {z₀}
  have hK₀_ne : K₀.Nonempty := ⟨w₀, hw₀_π⟩
  have hK₀_comp : IsCompact K₀ := (isClosed_singleton.preimage hπ.continuous).isCompact
  have hK₀_conn : IsPreconnected K₀ := (hπ.isConnected_preimage_singleton z₀).isPreconnected
  have hx₁_not : x₁ ∉ K₀ := fun h ↦ hz₀_ne₁ (hx₁.symm.trans h).symm
  have hx₂_not : x₂ ∉ K₀ := fun h ↦ hz₀_ne₂ (hx₂.symm.trans h).symm
  let U_T : Set T := {u | u ∉ K₀ ∧ ¬ (metricSegment T x₁ u ∩ K₀).Nonempty}
  let V_T : Set T := {u | u ∉ K₀ ∧ (metricSegment T x₁ u ∩ K₀).Nonempty}
  have hball_disj : ∀ {u u' : T},
      u' ∈ ball u (dist u (realTreeGate hK₀_ne hK₀_comp hK₀_conn u : T)) →
      ¬ (metricSegment T u u' ∩ K₀).Nonempty := fun {u u'} hu' ⟨k, hk_seg, hkK⟩ ↦ by
    rw [mem_ball, dist_comm] at hu'
    linarith [mem_metricSegment_iff.mp hk_seg,
      dist_realTreeGate_le hK₀_ne hK₀_comp hK₀_conn u hkK, (dist_nonneg : 0 ≤ dist k u')]
  have hUT_open : IsOpen U_T := by
    rw [Metric.isOpen_iff]; rintro u ⟨hu_not, hu_disj⟩
    refine ⟨dist u (realTreeGate hK₀_ne hK₀_comp hK₀_conn u : T),
      dist_realTreeGate_pos_of_notMem hK₀_ne hK₀_comp hK₀_conn hu_not, fun u' hu' ↦ ?_⟩
    refine ⟨fun hu'K ↦ hball_disj hu' ⟨u', right_mem_metricSegment u u', hu'K⟩, ?_⟩
    rintro ⟨k, hk_seg, hkK⟩
    rcases IsRealTree.metricSegment_subset_union x₁ u u' hk_seg with h1 | h2
    · exact hu_disj ⟨k, h1, hkK⟩
    · exact hball_disj hu' ⟨k, h2, hkK⟩
  have hVT_open : IsOpen V_T := by
    rw [Metric.isOpen_iff]; rintro u ⟨hu_not, hu_hit⟩
    refine ⟨dist u (realTreeGate hK₀_ne hK₀_comp hK₀_conn u : T),
      dist_realTreeGate_pos_of_notMem hK₀_ne hK₀_comp hK₀_conn hu_not, fun u' hu' ↦ ?_⟩
    refine ⟨fun hu'K ↦ hball_disj hu' ⟨u', right_mem_metricSegment u u', hu'K⟩, ?_⟩
    obtain ⟨k, hk_seg, hkK⟩ := hu_hit
    rcases IsRealTree.metricSegment_subset_union x₁ u' u hk_seg with h1 | h2
    · exact ⟨k, h1, hkK⟩
    · exact (hball_disj hu' ⟨k, metricSegment_comm u' u ▸ h2, hkK⟩).elim
  have hdisj_T : Disjoint U_T V_T := Set.disjoint_left.mpr fun _ hu hv ↦ hu.2 hv.2
  have hunion_T : U_T ∪ V_T = K₀ᶜ := by
    ext u; by_cases h : (metricSegment T x₁ u ∩ K₀).Nonempty <;> simp [U_T, V_T, h]
  have hπ_cl : IsClosedMap π := (hπ.isClosedMonotoneSurjection_of_compact_t2).isClosedMap
  have hsat : ∀ {W : Set T}, IsOpen W → W ⊆ K₀ᶜ →
      (∀ F : Set T, IsPreconnected F → F ⊆ K₀ᶜ → (F ∩ W).Nonempty → F ⊆ W) →
      π ⁻¹' (π '' W) = W ∧ IsOpen (π '' W) := fun {W} hW_open hWK hconnW ↦ by
    have heq : π ⁻¹' (π '' W) = W := by
      refine Set.Subset.antisymm ?_ (Set.subset_preimage_image π W)
      rintro u ⟨u₀, hu₀, hπu⟩
      have hF_K : π ⁻¹' {π u₀} ⊆ K₀ᶜ := fun w hw hwK ↦ by
        have hw' : π w = π u₀ := hw
        exact hWK hu₀ (by rw [Set.mem_preimage, Set.mem_singleton_iff, ← hw']; exact hwK)
      exact hconnW (π ⁻¹' {π u₀}) (hπ.isConnected_preimage_singleton (π u₀)).isPreconnected
        hF_K ⟨u₀, rfl, hu₀⟩ hπu.symm
    refine ⟨heq, isClosed_compl_iff.mp ?_⟩
    have hcompl : (π '' W)ᶜ = π '' Wᶜ := by
      ext y; obtain ⟨u, rfl⟩ := hπ.surjective y
      exact ⟨fun hy ↦ ⟨u, fun huW ↦ hy ⟨u, huW, rfl⟩, rfl⟩,
        fun ⟨u', hu'W, hπ'⟩ hy ↦ hu'W (by rw [← heq, Set.mem_preimage, hπ']; exact hy)⟩
    rw [hcompl]; exact hπ_cl Wᶜ hW_open.isClosed_compl
  have hU_sat := hsat hUT_open (fun _ h ↦ h.1) fun F hF hFK ⟨u₀, hu₀F, hu₀U⟩ ↦ by
    rcases hF.subset_or_subset hUT_open hVT_open hdisj_T (hunion_T.symm ▸ hFK) with h | h
    · exact h
    · exact (Set.disjoint_left.mp hdisj_T hu₀U (h hu₀F)).elim
  have hV_sat := hsat hVT_open (fun _ h ↦ h.1) fun F hF hFK ⟨u₀, hu₀F, hu₀V⟩ ↦ by
    rcases hF.subset_or_subset hUT_open hVT_open hdisj_T (hunion_T.symm ▸ hFK) with h | h
    · exact (Set.disjoint_left.mp hdisj_T (h hu₀F) hu₀V).elim
    · exact h
  let U_Y : Set Y := π '' U_T; let V_Y : Set Y := π '' V_T
  have hx₁_U : x₁ ∈ U_T := ⟨hx₁_not, by
    rw [metricSegment_self]; rintro ⟨k, rfl : k = x₁, hkK⟩; exact hx₁_not hkK⟩
  refine ⟨z₀, U_Y, V_Y, hU_sat.2, hV_sat.2, ?_, ?_,
    ⟨x₁, hx₁_U, hx₁⟩, ⟨x₂, ⟨hx₂_not, ⟨w₀, hw₀_seg, hw₀_π⟩⟩, hx₂⟩, ?_, ?_⟩
  · refine Set.disjoint_left.mpr ?_
    rintro _ ⟨u, hu, rfl⟩ hv; exact Set.disjoint_left.mp hdisj_T hu (by rwa [← hV_sat.1])
  · ext y; obtain ⟨u, rfl⟩ := hπ.surjective y
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro (hu | hv)
      · have hu' : u ∈ U_T := by rw [← hU_sat.1]; exact hu
        exact hu'.1
      · have hv' : u ∈ V_T := by rw [← hV_sat.1]; exact hv
        exact hv'.1
    · rcases (show u ∈ U_T ∪ V_T by rw [hunion_T]; exact hy) with hu | hu
      · exact Or.inl ⟨u, hu, rfl⟩
      · exact Or.inr ⟨u, hu, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩ _ hz
    rw [quotientArc_eq_image hπ hx₁ rfl] at hz; obtain ⟨w, hw, rfl⟩ := hz
    have hw_disj : ¬ (metricSegment T x₁ w ∩ K₀).Nonempty := fun ⟨k, hk, hkK⟩ ↦
      hu.2 ⟨k, (mem_metricSegment_of_mem_left hw hk).1, hkK⟩
    exact ⟨w, ⟨fun hwK ↦ hw_disj ⟨w, right_mem_metricSegment x₁ w, hwK⟩, hw_disj⟩, rfl⟩
  · refine Set.disjoint_left.mpr ?_
    let w₂ := (realTreeGate hK₀_ne hK₀_comp hK₀_conn x₂ : T)
    have hw₂_π : π w₂ = z₀ := (realTreeGate hK₀_ne hK₀_comp hK₀_conn x₂).2
    intro y hyU hyV
    rw [quotientArc_eq_image hπ hx₂ hw₂_π] at hyU; obtain ⟨v, hv_seg, rfl⟩ := hyU
    have hv_U : v ∈ U_T := by rw [← hU_sat.1]; exact hyV
    have hv_disj₂ : ¬ (metricSegment T v x₂ ∩ K₀).Nonempty := by
      rintro ⟨k, hk_seg, hkK⟩
      have hk_x₂w₂ : k ∈ metricSegment T x₂ w₂ :=
        (PaperLib.Metric.isRealSubtree_metricSegment x₂ w₂).2 v hv_seg x₂
          (left_mem_metricSegment x₂ w₂) hk_seg
      have hkw₂ : k = w₂ := Set.mem_singleton_iff.mp
        ((metricSegment_realTreeGate_inter_eq_singleton hK₀_ne hK₀_comp hK₀_conn x₂) ▸
          ⟨hk_x₂w₂, hkK⟩)
      rw [hkw₂] at hk_seg
      have hvw₂ : v = w₂ := dist_eq_zero.mp (by
        linarith [mem_metricSegment_iff.mp hv_seg, mem_metricSegment_iff.mp hk_seg,
          dist_comm x₂ v, dist_comm w₂ x₂])
      exact hv_U.1 (hvw₂ ▸ (realTreeGate hK₀_ne hK₀_comp hK₀_conn x₂).2)
    rcases IsRealTree.metricSegment_subset_union x₁ v x₂ hw₀_seg with h1 | h2
    · exact hv_U.2 ⟨w₀, h1, hw₀_π⟩
    · exact hv_disj₂ ⟨w₀, h2, hw₀_π⟩

private inductive EmptyTree : Type

private instance instMetricSpaceEmptyTree : MetricSpace EmptyTree where
  dist e := nomatch e
  dist_self e := nomatch e
  dist_comm e := nomatch e
  dist_triangle e := nomatch e
  eq_of_dist_eq_zero {e} := nomatch e

private instance instCompactSpaceEmptyTree : CompactSpace EmptyTree :=
  ⟨by convert isCompact_empty; ext e; exact nomatch e⟩

private instance instIsRealTreeEmptyTree : IsRealTree EmptyTree where
  exists_isGeodesicSegment e := nomatch e
  isGromovHyperbolicWith_zero := by
    rw [isGromovHyperbolicWith_iff]; exact ⟨le_rfl, fun e ↦ nomatch e⟩

/-- **Monotone Hausdorff quotients of compact real trees are compact real trees**: for any compact
$\mathbb{R}$-tree $T$, any Hausdorff space $Y$, and any monotone surjection $\pi \colon T \to Y$
(`TopologicalSpace.IsMonotoneSurjection`), $Y$ is homeomorphic to a compact $\mathbb{R}$-tree. -/
theorem IsRealTree.exists_homeomorph_of_isMonotoneSurjection {π : T → Y}
    (hπ : TopologicalSpace.IsMonotoneSurjection π) :
    ∃ (M : Type) (_ : MetricSpace M) (_ : CompactSpace M) (_ : IsRealTree M),
      Nonempty (Y ≃ₜ M) := by
  by_cases hneT : Nonempty T
  · have : Nonempty Y := Nonempty.map π hneT
    have hπ_cl : IsClosedMap π := (hπ.isClosedMonotoneSurjection_of_compact_t2).isClosedMap
    have : CompactSpace Y := by
      refine ⟨?_⟩; rw [← Set.range_eq_univ.mpr hπ.surjective]; exact isCompact_range hπ.continuous
    have : SecondCountableTopology Y :=
      TopologicalSpace.secondCountableTopology_of_isClosedMap_surjective
        hπ.continuous hπ_cl hπ.surjective fun y ↦
          (isClosed_singleton.preimage hπ.continuous).isCompact
    obtain ⟨p, hp_dense⟩ := TopologicalSpace.exists_dense_seq Y
    let E₀ : ExhaustionStage Y :=
      { set := {p 0}
        isContinuum := TopologicalSpace.isContinuum_iff.mpr
          ⟨⟨p 0, rfl⟩, isCompact_singleton, isConnected_singleton⟩
        tree := PUnit, metricSpace := inferInstance
        compactSpace := inferInstance, isRealTree := inferInstance
        homeo :=
          { toFun := fun _ ↦ PUnit.unit, invFun := fun _ ↦ ⟨p 0, Set.mem_singleton _⟩
            left_inv := fun ⟨y, hy⟩ ↦ Subtype.ext (Set.mem_singleton_iff.mp hy).symm
            right_inv := fun u ↦ by cases u; rfl
            continuous_toFun := continuous_const, continuous_invFun := continuous_const } }
    let c : ℕ → ℝ := fun n ↦ (2⁻¹ : ℝ) ^ (n + 1)
    have hc_pos : ∀ n, 0 < c n := fun n ↦ pow_pos (by norm_num) (n + 1)
    let stageAndStep : ∀ n : ℕ, Σ E : ExhaustionStage Y,
        ExhaustionStep hπ E (p (n + 1)) (c n) :=
      Nat.rec ⟨E₀, buildExhaustionStep hπ E₀ (p 1) (hc_pos 0)⟩ fun n prev ↦
        ⟨prev.2.next, buildExhaustionStep hπ prev.2.next (p (n + 2)) (hc_pos (n + 1))⟩
    let E : ℕ → ExhaustionStage Y := fun n ↦ (stageAndStep n).1
    let S : ShrinkingRealTreeTower.{0} :=
      { carrier := fun n ↦ (E n).tree, metricSpace := fun n ↦ (E n).metricSpace
        compactSpace := fun n ↦ (E n).compactSpace, isRealTree := fun n ↦ (E n).isRealTree
        embed := fun n ↦ (stageAndStep n).2.embed, retract := fun n ↦ (stageAndStep n).2.retract
        bound := c, isometry_embed := fun n ↦ (stageAndStep n).2.isometry_embed
        lipschitzWith_retract := fun n ↦ (stageAndStep n).2.lipschitzWith_retract
        retract_embed := fun n ↦ (stageAndStep n).2.retract_embed
        bound_nonneg := fun n ↦ (hc_pos n).le
        summable_bound := (summable_nat_add_iff 1).mpr
          (summable_geometric_of_lt_one (by norm_num) (by norm_num))
        dist_embed_retract_le := fun n ↦ (stageAndStep n).2.dist_embed_retract_le }
    have hsub_step : ∀ n, (E n).set ⊆ (E (n + 1)).set := fun n ↦ (stageAndStep n).2.subset
    have hsub_le : ∀ {n m : ℕ}, n ≤ m → (E n).set ⊆ (E m).set := by
      intro n m h; induction h with
      | refl => exact Set.Subset.rfl
      | step _ ih => exact ih.trans (hsub_step _)
    have hp_mem : ∀ n : ℕ, p n ∈ (E n).set := fun n ↦ by
      cases n with
      | zero => exact Set.mem_singleton (p 0)
      | succ n => exact (stageAndStep n).2.mem_next
    let Φ_coord (n : ℕ) (y : Y) : S.carrier n :=
      (E n).homeo (quotientGate hπ (E n).isContinuum y)
    have hΦ_coord_cont (n : ℕ) : Continuous (Φ_coord n) :=
      (E n).homeo.continuous.comp (quotientGate hπ (E n).isContinuum).continuous
    have hΦ_coh : ∀ (n : ℕ) (y : Y), S.retract n (Φ_coord (n + 1) y) = Φ_coord n y := fun n y ↦ by
      have hr := (stageAndStep n).2.retract_homeo (quotientGate hπ (E (n + 1)).isContinuum y)
      dsimp only [S, Φ_coord]
      rw [hr, quotientGate_quotientGate_of_subset hπ (E n).isContinuum
        (E (n + 1)).isContinuum (hsub_step n) y]
    let Φ : Y → S.ProjectiveLimit := fun y ↦ ⟨fun n ↦ Φ_coord n y, fun n ↦ hΦ_coh n y⟩
    have hΦ_cont : Continuous Φ :=
      S.subtypeHomeomorph.symm.continuous.comp
        ((continuous_pi hΦ_coord_cont).subtype_mk fun y n ↦ hΦ_coh n y)
    have hΦ_section : ∀ (n : ℕ) (y : ↥(E n).set),
        Φ y.1 = S.sectionMap n ((E n).homeo y) := fun n y ↦ by
      have hge : ∀ k : ℕ, (Φ y.1).val (n + k) = (S.sectionMap n ((E n).homeo y)).val (n + k) := by
        intro k; induction k with
        | zero =>
          simp only [Nat.add_zero]
          have h1 : (Φ y.1).val n = (E n).homeo y := by
            dsimp only [Φ, Φ_coord]
            rw [quotientGate_eq_of_mem hπ (E n).isContinuum y.2]
          exact h1.trans (S.proj_sectionMap_self n ((E n).homeo y)).symm
        | succ k ih =>
          rw [← Nat.add_assoc, ShrinkingRealTreeTower.sectionMap_val_succ_of_le S
            (Nat.le_add_right n k), ← ih]
          have hy_nk : y.1 ∈ (E (n + k)).set := hsub_le (Nat.le_add_right n k) y.2
          have hy_succ : y.1 ∈ (E (n + k + 1)).set := hsub_step (n + k) hy_nk
          dsimp only [Φ, Φ_coord, S]
          rw [quotientGate_eq_of_mem hπ (E (n + k + 1)).isContinuum hy_succ,
            quotientGate_eq_of_mem hπ (E (n + k)).isContinuum hy_nk]
          exact ((stageAndStep (n + k)).2.embed_homeo ⟨y.1, hy_nk⟩).symm
      ext m
      rcases le_or_gt n m with hnm | hmn
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm; exact hge k
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmn.le
        have hd_eq : ∀ d m : ℕ, m + d = n →
            (Φ y.1).val m = (S.sectionMap n ((E n).homeo y)).val m := fun d ↦ by
          induction d with
          | zero => intro m hm; subst hm; simpa using hge 0
          | succ d ih =>
            intro m hm
            rw [← (Φ y.1).retract_succ m,
              ← (S.sectionMap n ((E n).homeo y)).retract_succ m, ih (m + 1) (by omega)]
        exact hd_eq d m hd.symm
    have hΦ_surj : Function.Surjective Φ := by
      have hclosed : IsClosed (Set.range Φ) := (isCompact_range hΦ_cont).isClosed
      have hdense : Dense (Set.range Φ) := by
        rw [Metric.dense_iff]; intro z r hr
        obtain ⟨N, hN⟩ :=
          Metric.tendsto_atTop.mp (ShrinkingRealTreeTower.tendsto_tsum_bound_shift S) r hr
        have htail := hN N le_rfl
        rw [Real.dist_eq, sub_zero,
          abs_of_nonneg (tsum_nonneg fun k ↦ S.bound_nonneg (N + k))] at htail
        let yN := (E N).homeo.symm (S.proj N z)
        refine ⟨S.sectionMap N (S.proj N z), ?_, ⟨yN.1, ?_⟩⟩
        · rw [mem_ball, dist_comm]; exact (S.dist_sectionMap_proj_le N z).trans_lt htail
        · rw [hΦ_section N yN, (E N).homeo.apply_symm_apply]
      rw [← Set.range_eq_univ, ← hclosed.closure_eq, hdense.closure_eq]
    have hΦ_inj : Function.Injective Φ := by
      intro y₁ y₂ hΦ_eq; by_contra hne
      obtain ⟨z₀, U_Y, V_Y, hU_open, hV_open, hUV_disj, hUV_union,
        hy₁_U, hy₂_V, harc_U, harc_disj⟩ := exists_cut_separation hπ hne
      obtain ⟨n₁, hn₁⟩ := hp_dense.exists_mem_open hU_open ⟨y₁, hy₁_U⟩
      obtain ⟨n₂, hn₂⟩ := hp_dense.exists_mem_open hV_open ⟨y₂, hy₂_V⟩
      let n := max n₁ n₂
      have hp₁_En : p n₁ ∈ (E n).set := hsub_le (le_max_left n₁ n₂) (hp_mem n₁)
      have hp₂_En : p n₂ ∈ (E n).set := hsub_le (le_max_right n₁ n₂) (hp_mem n₂)
      have hz₀_En : z₀ ∈ (E n).set := by
        by_contra hz₀_not
        have hsub_UV : (E n).set ⊆ U_Y ∪ V_Y := by
          rw [hUV_union]; intro w hw hwz; exact hz₀_not (hwz ▸ hw)
        rcases (E n).isContinuum.isPreconnected.subset_or_subset hU_open hV_open
          hUV_disj hsub_UV with hsub | hsub
        · exact Set.disjoint_left.mp hUV_disj (hsub hp₂_En) hn₂
        · exact Set.disjoint_left.mp hUV_disj hn₁ (hsub hp₁_En)
      have hr₁_U : (quotientGate hπ (E n).isContinuum y₁ : Y) ∈ U_Y :=
        harc_U (p n₁) hn₁ (quotientGate_mem_quotientArc hπ (E n).isContinuum y₁ hp₁_En)
      have hr₂_notU : (quotientGate hπ (E n).isContinuum y₂ : Y) ∉ U_Y :=
        Set.disjoint_left.mp harc_disj
          (quotientGate_mem_quotientArc hπ (E n).isContinuum y₂ hz₀_En)
      have hcoord : (E n).homeo (quotientGate hπ (E n).isContinuum y₁) =
          (E n).homeo (quotientGate hπ (E n).isContinuum y₂) :=
        congrFun (congrArg ShrinkingRealTreeTower.ProjectiveLimit.val hΦ_eq) n
      exact hr₂_notU (congrArg Subtype.val ((E n).homeo.injective hcoord) ▸ hr₁_U)
    exact ⟨S.ProjectiveLimit, inferInstance, inferInstance, inferInstance,
      ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩) hΦ_cont⟩⟩
  · have : IsEmpty T := not_nonempty_iff.mp hneT
    have : IsEmpty Y := ⟨fun y ↦ IsEmpty.false (hπ.surjective y).choose⟩
    exact ⟨EmptyTree, inferInstance, inferInstance, inferInstance, ⟨{
      toFun := isEmptyElim, invFun := fun e ↦ nomatch e
      left_inv := isEmptyElim, right_inv := fun e ↦ nomatch e
      continuous_toFun := continuous_iff_continuousAt.mpr isEmptyElim
      continuous_invFun := continuous_iff_continuousAt.mpr fun e ↦ nomatch e }⟩⟩

end MetrizationProof

/-! ### 6. Positive Interval-Collapsing Witness and Circle Sharpness -/

section Witnesses

/-- Continuous monotone surjection $[0, 1] \to [0, 1]$ collapsing $[1/3, 2/3]$ to $1/2$ and
stretching $[0, 1/3]$ and $[2/3, 1]$ linearly onto $[0, 1/2]$ and $[1/2, 1]$. -/
noncomputable def collapseMiddleThird (t : unitInterval) : unitInterval :=
  ⟨(3 / 2 : ℝ) * (min (t : ℝ) (1 / 3) + max 0 ((t : ℝ) - 2 / 3)),
    mul_nonneg (by norm_num) (add_nonneg (le_min t.2.1 (by norm_num)) (le_max_left _ _)), by
      have h1 : min (t : ℝ) (1 / 3) ≤ 1 / 3 := min_le_right _ _
      have h2 : max 0 ((t : ℝ) - 2 / 3) ≤ 1 / 3 := max_le (by norm_num) (by linarith [t.2.2])
      linarith⟩

/-- Definitional unfolding of `Metric.collapseMiddleThird`. -/
theorem collapseMiddleThird_def (t : unitInterval) :
    (collapseMiddleThird t : ℝ) =
      (3 / 2 : ℝ) * (min (t : ℝ) (1 / 3) + max 0 ((t : ℝ) - 2 / 3)) := by rfl

/-- `Metric.collapseMiddleThird` is not injective (it identifies $1/3$ and $2/3$). -/
theorem not_injective_collapseMiddleThird : ¬ Function.Injective collapseMiddleThird := by
  intro hinj
  let a : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
  let b : unitInterval := ⟨2 / 3, by norm_num, by norm_num⟩
  have hab : collapseMiddleThird a = collapseMiddleThird b := by
    ext; dsimp [collapseMiddleThird, a, b]; norm_num
  have hne : a ≠ b := fun h ↦ by
    have hv : (1 / 3 : ℝ) = 2 / 3 := congrArg Subtype.val h; norm_num at hv
  exact hne (hinj hab)

/-- `Metric.collapseMiddleThird` is a monotone surjection
(`TopologicalSpace.IsMonotoneSurjection`) between compact $\mathbb{R}$-trees. -/
theorem isMonotoneSurjection_collapseMiddleThird :
    TopologicalSpace.IsMonotoneSurjection collapseMiddleThird := by
  have hcont : Continuous collapseMiddleThird :=
    (continuous_const.mul ((continuous_subtype_val.min continuous_const).add
      (continuous_const.max (continuous_subtype_val.sub continuous_const)))).subtype_mk _
  have hval : ∀ t : unitInterval,
      ((t : ℝ) ≤ 1 / 3 → (collapseMiddleThird t : ℝ) = (3 / 2) * (t : ℝ)) ∧
      (1 / 3 ≤ (t : ℝ) → (t : ℝ) ≤ 2 / 3 → (collapseMiddleThird t : ℝ) = 1 / 2) ∧
      (2 / 3 ≤ (t : ℝ) → (collapseMiddleThird t : ℝ) = (3 / 2) * (t : ℝ) - 1 / 2) := fun t ↦ by
    refine ⟨fun h ↦ ?_, fun h1 h2 ↦ ?_, fun h ↦ ?_⟩ <;> rw [collapseMiddleThird_def]
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h1, max_eq_left (by linarith)]; ring
    · rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
  have hfiber : ∀ y : unitInterval, IsConnected (collapseMiddleThird ⁻¹' {y}) := fun y ↦ by
    rcases lt_trichotomy (y : ℝ) (1 / 2) with hy | hy | hy
    · have heq : collapseMiddleThird ⁻¹' {y} =
          {⟨(2 / 3) * (y : ℝ), by linarith [y.2.1], by linarith⟩} := by
        ext t; simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff]
        refine ⟨fun h ↦ ?_, fun h ↦ by rw [(hval t).1 (by linarith), h]; ring⟩
        rcases le_total (t : ℝ) (1 / 3) with ht | ht
        · linarith [(hval t).1 ht]
        · rcases le_total (t : ℝ) (2 / 3) with ht' | ht'
          · linarith [(hval t).2.1 ht ht']
          · linarith [(hval t).2.2 ht']
      rw [heq]; exact isConnected_singleton
    · have heq : collapseMiddleThird ⁻¹' {y} =
          (fun s : ℝ ↦ (⟨max (1 / 3) (min (2 / 3) s), by norm_num,
            max_le (by norm_num) ((min_le_left _ _).trans (by norm_num))⟩ : unitInterval)) ''
            Set.Icc (1 / 3 : ℝ) (2 / 3) := by
        ext t; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image, Subtype.ext_iff]
        refine ⟨fun h ↦ ?_, fun ⟨s, _, hst⟩ ↦ ?_⟩
        · rw [hy] at h
          have ht1 : 1 / 3 ≤ (t : ℝ) := by by_contra hc; linarith [(hval t).1 (le_of_not_ge hc)]
          have ht2 : (t : ℝ) ≤ 2 / 3 := by by_contra hc; linarith [(hval t).2.2 (le_of_not_ge hc)]
          exact ⟨(t : ℝ), ⟨ht1, ht2⟩, by rw [min_eq_right ht2, max_eq_right ht1]⟩
        · rw [hy]
          exact (hval t).2.1 (by rw [← hst]; exact le_max_left _ _)
            (by rw [← hst]; exact max_le (by norm_num) (min_le_left _ _))
      rw [heq]
      exact (isConnected_Icc (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3)).image _
        ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _).continuousOn
    · have heq : collapseMiddleThird ⁻¹' {y} =
          {⟨(2 / 3) * (y : ℝ) + 1 / 3, by linarith, by linarith [y.2.2]⟩} := by
        ext t; simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff]
        refine ⟨fun h ↦ ?_, fun h ↦ by rw [(hval t).2.2 (by linarith), h]; ring⟩
        rcases le_total (2 / 3) (t : ℝ) with ht | ht
        · linarith [(hval t).2.2 ht]
        · rcases le_total (1 / 3) (t : ℝ) with ht' | ht'
          · linarith [(hval t).2.1 ht' ht]
          · linarith [(hval t).1 ht']
      rw [heq]; exact isConnected_singleton
  exact ⟨hcont, fun y ↦ (hfiber y).1, hfiber⟩

/-- **Sharpness of fiber connectedness**: `Circle` (which is a compact Hausdorff quotient of
`unitInterval` with a disconnected two-point fiber `{0, 1}`) is not homeomorphic to any
$\mathbb{R}$-tree (`Metric.IsRealTree`). -/
theorem not_exists_isRealTree_homeomorph_circle :
    ¬ ∃ (M : Type*) (_ : MetricSpace M) (_ : IsRealTree M), Nonempty (Circle ≃ₜ M) := by
  rintro ⟨M, _, _, ⟨e⟩⟩
  have : CompactSpace M := e.compactSpace
  have hmono : TopologicalSpace.IsMonotoneSurjection e.symm :=
    ⟨e.symm.continuous, e.symm.surjective, fun y ↦ by
      have hpre : e.symm ⁻¹' {y} = {e y} := by ext z; simp [Homeomorph.symm_apply_eq]
      rw [hpre]; exact isConnected_singleton⟩
  have hJ : TauCeti.IsJordanCurve (Set.univ : Set Circle) :=
    TauCeti.isJordanCurve_iff.mpr ⟨Homeomorph.Set.univ Circle⟩
  exact IsRealTree.not_isJordanCurve_of_isMonotoneSurjection hmono hJ

end Witnesses

end Metric
