module

public import PaperLib.Analysis.QuantitativeRectifiability.CoronaForest

/-!
# Whitney Stopping Cubes, Tree Bi-Lipschitz Estimate, and Rotated Graph

This module develops the single-tree geometry of the corona decomposition:

* $\ell^\infty$ cube distances `MeasureTheory.linfDist`, `MeasureTheory.linfDistCube`, and the
  $1$-Lipschitz tree distance `MeasureTheory.rTrDist`.
* Whitney stopping cubes `MeasureTheory.isWhitneyStop`, zero-distance residue
  `MeasureTheory.treeResidue`, skeleton `MeasureTheory.treeSkeleton`, strict `localDepth` drop
  (`MeasureTheory.localDepth_add_one_le_of_whitneyStop`), and neighbor cardinality bound `26 ^ n`
  (`MeasureTheory.card_whitneyStop_neighbors_le`).
* Unified tree bi-Lipschitz and $\frac{1}{2}$-slope cone theorem
  (`MeasureTheory.tree_bilipschitz_and_cone`) and rotated $\frac{1}{2}$-Lipschitz graph
  `MeasureTheory.coronaGraph` containing `g '' treeSkeleton`
  (`MeasureTheory.isRotatedLipschitzGraphWith_coronaGraph`,
  `MeasureTheory.image_treeSkeleton_subset_coronaGraph`).
-/

@[expose] public section

open Set Filter Metric MeasureTheory Measure TopologicalSpace
open scoped BigOperators ENNReal NNReal Topology RealInnerProductSpace

namespace MeasureTheory

/-! ### Section 4: Whitney stopping cubes and rotated $\frac{1}{2}$-Lipschitz graph -/

section WhitneyAndGraph

variable {n : ℕ}

/-- $\ell^\infty$ distance between two points in `EuclideanSpace ℝ (Fin n)`. -/
def linfDist (u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((Finset.univ.sup fun i : Fin n ↦ ‖u i - v i‖₊ : ℝ≥0) : ℝ)

/-- Coordinate distance from $x \in \mathbb{R}$ to the closed interval $[a, b]$. -/
def coordDistIcc (a b x : ℝ) : ℝ := max 0 (max (a - x) (x - b))

/-- $\ell^\infty$ distance from $u \in \mathbb{R}^n$ to a dyadic cube $Q$. -/
noncomputable def linfDistCube (u : EuclideanSpace ℝ (Fin n)) (Q : DyadicCube n) : ℝ :=
  ((Finset.univ.sup fun i : Fin n ↦ Real.toNNReal
    (coordDistIcc ((Q.coord i : ℝ) * Q.side) (((Q.coord i : ℝ) + 1) * Q.side) (u i)) : ℝ≥0) : ℝ)

/-- Nonnegativity of `linfDist`. -/
theorem linfDist_nonneg (u v : EuclideanSpace ℝ (Fin n)) : 0 ≤ linfDist u v :=
  NNReal.coe_nonneg _

/-- Self $\ell^\infty$-distance is zero. -/
@[simp] theorem linfDist_self (u : EuclideanSpace ℝ (Fin n)) : linfDist u u = 0 := by
  simp [linfDist]

/-- Symmetry of `linfDist`. -/
theorem linfDist_comm (u v : EuclideanSpace ℝ (Fin n)) : linfDist u v = linfDist v u := by
  simp only [linfDist]
  congr 1; refine Finset.sup_congr rfl fun i _ ↦ ?_
  rw [← NNReal.coe_inj]; simp [coe_nnNorm, abs_sub_comm]

/-- Coordinatewise bound `|u i - v i| ≤ linfDist u v`. -/
theorem abs_sub_le_linfDist (u v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |u i - v i| ≤ linfDist u v := by
  have h := NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun j : Fin n ↦ ‖u j - v j‖₊) (Finset.mem_univ i))
  simpa [linfDist, coe_nnNorm] using h

/-- Upper bound `linfDist u v ≤ t` from coordinatewise bounds `|u i - v i| ≤ t`. -/
theorem linfDist_le_of_forall {u v : EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ i : Fin n, |u i - v i| ≤ t) : linfDist u v ≤ t := by
  let tNN : ℝ≥0 := ⟨t, ht⟩
  have hsup : (Finset.univ.sup fun i : Fin n ↦ ‖u i - v i‖₊) ≤ tNN :=
    Finset.sup_le fun i _ ↦ by
      rw [← NNReal.coe_le_coe, show (tNN : ℝ) = t from rfl]; simpa [coe_nnNorm] using h i
  exact NNReal.coe_le_coe.mpr hsup

/-- Triangle inequality for `linfDist`. -/
theorem linfDist_triangle (u v w : EuclideanSpace ℝ (Fin n)) :
    linfDist u w ≤ linfDist u v + linfDist v w :=
  linfDist_le_of_forall (add_nonneg (linfDist_nonneg u v) (linfDist_nonneg v w)) fun i ↦
    (abs_sub_le (u i) (v i) (w i)).trans
      (add_le_add (abs_sub_le_linfDist u v i) (abs_sub_le_linfDist v w i))

/-- Equivalence of `linfDist` with the Euclidean norm: `linfDist u v ≤ ‖u - v‖`. -/
theorem linfDist_le_norm_sub (u v : EuclideanSpace ℝ (Fin n)) : linfDist u v ≤ ‖u - v‖ :=
  linfDist_le_of_forall (norm_nonneg _) fun i ↦ by
    simpa [PiLp.sub_apply] using PiLp.norm_apply_le (u - v) i

/-- Euclidean norm bound from `linfDist`: `‖u - v‖ ≤ √n * linfDist u v`. -/
theorem norm_sub_le_sqrt_mul_linfDist (u v : EuclideanSpace ℝ (Fin n)) :
    ‖u - v‖ ≤ Real.sqrt n * linfDist u v := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (linfDist_nonneg u v)),
    EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  calc ∑ i : Fin n, (u - v) i ^ 2
      ≤ ∑ _i : Fin n, linfDist u v ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [PiLp.sub_apply, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_linfDist u v i) 2
    _ = (n : ℝ) * linfDist u v ^ 2 := by simp

/-- Nonnegativity of `linfDistCube`. -/
theorem linfDistCube_nonneg (u : EuclideanSpace ℝ (Fin n)) (Q : DyadicCube n) :
    0 ≤ linfDistCube u Q := NNReal.coe_nonneg _

/-- Exact characterization of `linfDistCube u Q ≤ t`. -/
theorem linfDistCube_le_iff {u : EuclideanSpace ℝ (Fin n)} {Q : DyadicCube n} {t : ℝ}
    (ht : 0 ≤ t) :
    linfDistCube u Q ≤ t ↔
      ∀ i : Fin n, (Q.coord i : ℝ) * Q.side - t ≤ u i ∧
        u i ≤ ((Q.coord i : ℝ) + 1) * Q.side + t := by
  let tNN : ℝ≥0 := ⟨t, ht⟩
  have hnn_c : ∀ a b x : ℝ, 0 ≤ coordDistIcc a b x := fun _ _ _ ↦ le_max_left _ _
  have hiff : linfDistCube u Q ≤ t ↔ ∀ i : Fin n,
      coordDistIcc ((Q.coord i : ℝ) * Q.side) (((Q.coord i : ℝ) + 1) * Q.side) (u i) ≤ t := by
    constructor
    · intro h i
      have hi : (Real.toNNReal (coordDistIcc ((Q.coord i : ℝ) * Q.side)
          (((Q.coord i : ℝ) + 1) * Q.side) (u i)) : ℝ) ≤ t :=
        (NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j : Fin n ↦ Real.toNNReal
          (coordDistIcc ((Q.coord j : ℝ) * Q.side) (((Q.coord j : ℝ) + 1) * Q.side) (u j)))
          (Finset.mem_univ i))).trans h
      rwa [Real.coe_toNNReal _ (hnn_c _ _ _)] at hi
    · intro h
      have hsup : (Finset.univ.sup fun i : Fin n ↦ Real.toNNReal
          (coordDistIcc ((Q.coord i : ℝ) * Q.side) (((Q.coord i : ℝ) + 1) * Q.side) (u i))) ≤ tNN :=
        Finset.sup_le fun i _ ↦ by
          rw [← NNReal.coe_le_coe, show (tNN : ℝ) = t from rfl,
            Real.coe_toNNReal _ (hnn_c _ _ _)]
          exact h i
      exact NNReal.coe_le_coe.mpr hsup
  rw [hiff]
  refine forall_congr' fun i ↦ ?_
  simp only [coordDistIcc, max_le_iff, ht, true_and, sub_le_iff_le_add]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- `linfDistCube u Q = 0` for every $u \in Q.\mathrm{dilate}\,1$ (in particular $u \in Q$). -/
theorem linfDistCube_eq_zero_of_mem_dilate_one {u : EuclideanSpace ℝ (Fin n)} {Q : DyadicCube n}
    (hu : u ∈ Q.dilate 1) : linfDistCube u Q = 0 := by
  refine le_antisymm ?_ (linfDistCube_nonneg u Q)
  rw [linfDistCube_le_iff le_rfl]
  intro i
  have hi := (DyadicCube.mem_dilate_one_iff.mp hu) i
  constructor <;> linarith

/-- Exact equivalence: `linfDistCube u Q ≤ Q.side ↔ u ∈ Q.dilate 3`. -/
theorem linfDistCube_le_side_iff {u : EuclideanSpace ℝ (Fin n)} {Q : DyadicCube n} :
    linfDistCube u Q ≤ Q.side ↔ u ∈ Q.dilate 3 := by
  rw [linfDistCube_le_iff Q.side_nonneg, DyadicCube.mem_dilate_iff]
  refine forall_congr' fun i ↦ ?_
  rw [DyadicCube.center_apply, abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Monotonicity of `linfDistCube` under cube inclusion $Q \subseteq P$. -/
theorem linfDistCube_mono {u : EuclideanSpace ℝ (Fin n)} {Q P : DyadicCube n}
    (hsub : Q.toSet ⊆ P.toSet) : linfDistCube u P ≤ linfDistCube u Q := by
  rw [linfDistCube_le_iff (linfDistCube_nonneg u Q)]
  have hQ := (linfDistCube_le_iff (linfDistCube_nonneg u Q)).mp le_rfl
  have hQcl : Q.dilate 1 ⊆ P.dilate 1 := by
    rw [← Q.closure_toSet, ← P.closure_toSet]; exact closure_mono hsub
  have hlo : ∀ i : Fin n, (P.coord i : ℝ) * P.side ≤ (Q.coord i : ℝ) * Q.side := fun i ↦ by
    let p : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun k ↦ (Q.coord k : ℝ) * Q.side
    have hp : p ∈ Q.dilate 1 := DyadicCube.mem_dilate_one_iff.mpr fun k ↦
      ⟨le_rfl, by simp only [p]; linarith [Q.side_pos]⟩
    exact ((DyadicCube.mem_dilate_one_iff.mp (hQcl hp)) i).1
  have hhi : ∀ i : Fin n, ((Q.coord i : ℝ) + 1) * Q.side ≤ ((P.coord i : ℝ) + 1) * P.side :=
    fun i ↦ by
      let p : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun k ↦ ((Q.coord k : ℝ) + 1) * Q.side
      have hp : p ∈ Q.dilate 1 := DyadicCube.mem_dilate_one_iff.mpr fun k ↦
        ⟨by simp only [p]; linarith [Q.side_pos], le_rfl⟩
      exact ((DyadicCube.mem_dilate_one_iff.mp (hQcl hp)) i).2
  intro i; constructor <;> linarith [(hQ i).1, (hQ i).2, hlo i, hhi i]

/-- $1$-Lipschitz bound for `linfDistCube` with respect to `linfDist`. -/
theorem linfDistCube_le_add_linfDist (u v : EuclideanSpace ℝ (Fin n)) (Q : DyadicCube n) :
    linfDistCube u Q ≤ linfDistCube v Q + linfDist u v := by
  rw [linfDistCube_le_iff (add_nonneg (linfDistCube_nonneg v Q) (linfDist_nonneg u v))]
  have hv := (linfDistCube_le_iff (linfDistCube_nonneg v Q)).mp le_rfl
  intro i
  have hdiff := abs_le.mp (abs_sub_le_linfDist u v i)
  constructor <;> linarith [(hv i).1, (hv i).2, hdiff.1, hdiff.2]

/-- The subcubes of $W$ belonging to the same corona tree as $W$. -/
def activeTreeSet (Q₀ : DyadicCube n)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) (ε δ : ℝ)
    (W : DyadicCube n) : Set (DyadicCube n) :=
  {Q : DyadicCube n | Q.level ≤ W.level ∧ Q.toSet ⊆ W.toSet ∧ isAlive Q₀ g ε δ Q ∧
    treeRoot Q₀ g ε δ Q = treeRoot Q₀ g ε δ W}

/-- Tree distance function $d_W(u) = \inf_{Q \in \mathrm{activeTreeSet}\,W}
(\ell(Q) + d_\infty(u, Q))$. -/
noncomputable def rTrDist (Q₀ : DyadicCube n)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) (ε δ : ℝ)
    (W : DyadicCube n) (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf ((fun Q : DyadicCube n ↦ Q.side + linfDistCube u Q) '' activeTreeSet Q₀ g ε δ W)

/-- Nonnegativity of `rTrDist`. -/
theorem rTrDist_nonneg (Q₀ : DyadicCube n)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) (ε δ : ℝ)
    (W : DyadicCube n) (u : EuclideanSpace ℝ (Fin n)) :
    0 ≤ rTrDist Q₀ g ε δ W u :=
  Real.sInf_nonneg fun _ ⟨Q, _, hQ⟩ ↦ hQ ▸ add_nonneg Q.side_nonneg (linfDistCube_nonneg u Q)

/-- Upper bound `rTrDist Q₀ g ε δ W u ≤ Q.side + linfDistCube u Q` for any active tree cube $Q$. -/
theorem treeDist_le_of_mem {Q₀ W Q : DyadicCube n}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} {ε δ : ℝ}
    (hQ : Q ∈ activeTreeSet Q₀ g ε δ W) (u : EuclideanSpace ℝ (Fin n)) :
    rTrDist Q₀ g ε δ W u ≤ Q.side + linfDistCube u Q :=
  csInf_le ⟨0, fun _ ⟨S, _, hS⟩ ↦ hS ▸ add_nonneg S.side_nonneg (linfDistCube_nonneg u S)⟩
    ⟨Q, hQ, rfl⟩

/-- `rTrDist` is $1$-Lipschitz in `linfDist` whenever $W$ is alive. -/
theorem treeDist_le_add_linfDist {Q₀ W : DyadicCube n}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} {ε δ : ℝ}
    (halW : isAlive Q₀ g ε δ W) (u v : EuclideanSpace ℝ (Fin n)) :
    rTrDist Q₀ g ε δ W u ≤ rTrDist Q₀ g ε δ W v + linfDist u v := by
  have hne : ((fun Q : DyadicCube n ↦ Q.side + linfDistCube v Q) ''
      activeTreeSet Q₀ g ε δ W).Nonempty := ⟨_, ⟨W, ⟨le_rfl, Subset.rfl, halW, rfl⟩, rfl⟩⟩
  rw [← sub_le_iff_le_add]
  refine le_csInf hne fun r hr ↦ ?_
  obtain ⟨Q, hQ, rfl⟩ := hr
  have h1 := treeDist_le_of_mem hQ u
  have h2 := linfDistCube_le_add_linfDist u v Q
  linarith

/-- Continuity of `rTrDist` when $W$ is alive. -/
theorem continuous_treeDist {Q₀ W : DyadicCube n}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} {ε δ : ℝ}
    (halW : isAlive Q₀ g ε δ W) : Continuous (rTrDist Q₀ g ε δ W) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun u v ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul, abs_le]
  have h1 := treeDist_le_add_linfDist halW u v
  have h2 := treeDist_le_add_linfDist halW v u
  rw [linfDist_comm v u] at h2
  have h3 := linfDist_le_norm_sub u v
  constructor <;> linarith

/-- Witness extraction when `rTrDist Q₀ g ε δ W u < r`. -/
theorem exists_activeTree_of_treeDist_lt {Q₀ W : DyadicCube n}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} {ε δ : ℝ}
    (halW : isAlive Q₀ g ε δ W) {u : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hlt : rTrDist Q₀ g ε δ W u < r) :
    ∃ Q ∈ activeTreeSet Q₀ g ε δ W, Q.side + linfDistCube u Q < r := by
  have hne : ((fun Q : DyadicCube n ↦ Q.side + linfDistCube u Q) ''
      activeTreeSet Q₀ g ε δ W).Nonempty := ⟨_, ⟨W, ⟨le_rfl, Subset.rfl, halW, rfl⟩, rfl⟩⟩
  have hbdd : BddBelow ((fun Q : DyadicCube n ↦ Q.side + linfDistCube u Q) ''
      activeTreeSet Q₀ g ε δ W) :=
    ⟨0, fun _ ⟨S, _, hS⟩ ↦ hS ▸ add_nonneg S.side_nonneg (linfDistCube_nonneg u S)⟩
  obtain ⟨_, ⟨Q, hQ, rfl⟩, hQr⟩ := (csInf_lt_iff hbdd hne).mp hlt
  exact ⟨Q, hQ, hQr⟩

/-- Whitney stopping cubes $\mathcal{W}(W)$: maximal subcubes $Q \subseteq W$ satisfying
$20 \ell(Q) \le d_W(u)$ for all $u \in Q$. -/
def isWhitneyStop (Q₀ : DyadicCube n)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) (ε δ : ℝ)
    (W Q : DyadicCube n) : Prop :=
  Q.level ≤ W.level ∧ Q.toSet ⊆ W.toSet ∧
    (∀ u ∈ Q.toSet, 20 * Q.side ≤ rTrDist Q₀ g ε δ W u) ∧
    (Q.level < W.level → ∃ u ∈ Q.parent.toSet, rTrDist Q₀ g ε δ W u < 20 * Q.parent.side)

/-- Zero-distance residue set $G^*(W) = \{u \in W \mid d_W(u) = 0\}$. -/
def treeResidue (Q₀ : DyadicCube n)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) (ε δ : ℝ)
    (W : DyadicCube n) : Set (EuclideanSpace ℝ (Fin n)) :=
  {u ∈ W.toSet | rTrDist Q₀ g ε δ W u = 0}

/-- Tree skeleton $K(W) = G^*(W) \cup \{W'.\mathrm{center} \mid W' \in \mathcal{W}(W)\}$. -/
def treeSkeleton (Q₀ : DyadicCube n)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) (ε δ : ℝ)
    (W : DyadicCube n) : Set (EuclideanSpace ℝ (Fin n)) :=
  treeResidue Q₀ g ε δ W ∪ {u | ∃ W' : DyadicCube n, isWhitneyStop Q₀ g ε δ W W' ∧ u = W'.center}

/-- Every Whitney stopping cube of an alive cube $W$ is a strict subcube ($Q.\mathrm{level} <
W.\mathrm{level}$). -/
theorem isWhitneyStop_level_lt {Q₀ W Q : DyadicCube n}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} {ε δ : ℝ}
    (halW : isAlive Q₀ g ε δ W) (hQ : isWhitneyStop Q₀ g ε δ W Q) : Q.level < W.level := by
  rcases eq_or_lt_of_le hQ.1 with heq | hlt
  · exfalso
    have hQW : Q = W := DyadicCube.eq_of_level_eq_of_inter_nonempty heq
      ⟨Q.center, Q.center_mem_toSet, hQ.2.1 Q.center_mem_toSet⟩
    subst hQW
    have h1 := hQ.2.2.1 Q.center Q.center_mem_toSet
    have h2 : rTrDist Q₀ g ε δ Q Q.center ≤ Q.side := by
      have h := treeDist_le_of_mem (Q := Q) ⟨le_rfl, Subset.rfl, halW, rfl⟩ Q.center
      rwa [linfDistCube_eq_zero_of_mem_dilate_one (Q.toSet_subset_dilate_one Q.center_mem_toSet),
        add_zero] at h
    linarith [Q.side_pos]
  · exact hlt

/-- Scale equivalence on Whitney stopping cubes: for every $u \in Q.\mathrm{dilate}\,1$,
$20 \ell(Q) \le d_W(u) \le 42 \ell(Q)$. -/
theorem treeDist_bounds_on_whitneyStop {Q₀ W Q : DyadicCube n}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} {ε δ : ℝ}
    (halW : isAlive Q₀ g ε δ W) (hQ : isWhitneyStop Q₀ g ε δ W Q)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ Q.dilate 1) :
    20 * Q.side ≤ rTrDist Q₀ g ε δ W u ∧ rTrDist Q₀ g ε δ W u ≤ 42 * Q.side := by
  have hlt := isWhitneyStop_level_lt halW hQ
  have hlo : 20 * Q.side ≤ rTrDist Q₀ g ε δ W u := by
    rw [← Q.closure_toSet] at hu
    have hcl : IsClosed {v | 20 * Q.side ≤ rTrDist Q₀ g ε δ W v} :=
      isClosed_le continuous_const (continuous_treeDist halW)
    exact (hcl.closure_subset_iff.mpr fun v hv ↦ hQ.2.2.1 v hv) hu
  obtain ⟨v, hvP, hv_lt⟩ := hQ.2.2.2 hlt
  have huv : linfDist u v ≤ Q.parent.side := by
    have huP : u ∈ Q.parent.dilate 1 := Q.dilate_one_subset_parent hu
    have hvP1 : v ∈ Q.parent.dilate 1 := Q.parent.toSet_subset_dilate_one hvP
    refine linfDist_le_of_forall Q.parent.side_nonneg fun i ↦ ?_
    have h1 := (DyadicCube.mem_dilate_one_iff.mp huP) i
    have h2 := (DyadicCube.mem_dilate_one_iff.mp hvP1) i
    rw [abs_le]; constructor <;> linarith
  have hhi : rTrDist Q₀ g ε δ W u ≤ 42 * Q.side := by
    have h1 := treeDist_le_add_linfDist halW u v
    rw [Q.parent_side] at hv_lt huv; linarith
  exact ⟨hlo, hhi⟩

/-- Distinct Whitney stopping cubes of $W$ are pairwise disjoint. -/
theorem pairwiseDisjoint_isWhitneyStop {Q₀ W : DyadicCube n}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} {ε δ : ℝ}
    (halW : isAlive Q₀ g ε δ W) :
    {Q : DyadicCube n | isWhitneyStop Q₀ g ε δ W Q}.PairwiseDisjoint DyadicCube.toSet := by
  intro Q₁ h₁ Q₂ h₂ hne
  by_contra hnd; rw [Set.not_disjoint_iff_nonempty_inter] at hnd
  have hcontra : ∀ A B : DyadicCube n, isWhitneyStop Q₀ g ε δ W A → isWhitneyStop Q₀ g ε δ W B →
      A.level < B.level → (A.toSet ∩ B.toSet).Nonempty → False := fun A B hA hB hAB hinter ↦ by
    have hAp_lev : A.parent.level ≤ B.level := by rw [DyadicCube.parent_level]; omega
    have hAp_sub : A.parent.toSet ⊆ B.toSet :=
      (DyadicCube.nesting_or_disjoint hAp_lev).resolve_right
        (Set.not_disjoint_iff_nonempty_inter.mpr (by
          obtain ⟨x, hxA, hxB⟩ := hinter; exact ⟨x, A.subset_parent hxA, hxB⟩))
    obtain ⟨u, huAp, hu_lt⟩ := hA.2.2.2 (isWhitneyStop_level_lt halW hA)
    have hge := hB.2.2.1 u (hAp_sub huAp)
    have hside : A.parent.side ≤ B.side := by
      rw [DyadicCube.side_def, DyadicCube.side_def]
      exact zpow_le_zpow_right₀ one_le_two hAp_lev
    linarith
  rcases lt_trichotomy Q₁.level Q₂.level with hlt | heq | hgt
  · exact hcontra Q₁ Q₂ h₁ h₂ hlt hnd
  · exact hne (DyadicCube.eq_of_level_eq_of_inter_nonempty heq hnd)
  · exact hcontra Q₂ Q₁ h₂ h₁ hgt (Set.inter_comm _ _ ▸ hnd)

/-- Partition of $W$: every $u \in W$ lies either in `treeResidue W` or in some Whitney
stopping cube $Q \in \mathcal{W}(W)$. -/
theorem mem_treeResidue_or_exists_whitneyStop {Q₀ W : DyadicCube n}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} {ε δ : ℝ}
    (halW : isAlive Q₀ g ε δ W) {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ W.toSet) :
    u ∈ treeResidue Q₀ g ε δ W ∨ ∃ Q : DyadicCube n, isWhitneyStop Q₀ g ε δ W Q ∧ u ∈ Q.toSet := by
  by_cases hd0 : rTrDist Q₀ g ε δ W u = 0
  · exact Or.inl ⟨hu, hd0⟩
  · right
    have hd_pos : 0 < rTrDist Q₀ g ε δ W u :=
      lt_of_le_of_ne (rTrDist_nonneg _ _ _ _ _ _) (Ne.symm hd0)
    have hex : ∃ k : ℕ, ∀ v ∈ (DyadicCube.cubeAt (W.level - k) u).toSet,
        20 * (DyadicCube.cubeAt (W.level - k) u).side ≤ rTrDist Q₀ g ε δ W v := by
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < rTrDist Q₀ g ε δ W u / (21 * W.side) by
        have := W.side_pos; positivity) (show (1 / 2 : ℝ) < 1 by norm_num)
      refine ⟨k, fun v hv ↦ ?_⟩
      let Qk := DyadicCube.cubeAt (W.level - k) u
      have hside : Qk.side = W.side * (1 / 2 : ℝ) ^ k := by
        simp only [Qk, DyadicCube.side_def, DyadicCube.cubeAt_level]
        rw [zpow_sub₀ (two_ne_zero : (2 : ℝ) ≠ 0), zpow_natCast, div_eq_mul_inv, one_div, inv_pow]
      have hQk_lt : 21 * Qk.side < rTrDist Q₀ g ε δ W u := by
        rw [hside]
        have := (lt_div_iff₀ (show 0 < 21 * W.side by have := W.side_pos; positivity)).mp hk
        linarith
      have huv : linfDist u v ≤ Qk.side := by
        have hu1 := Qk.toSet_subset_dilate_one (DyadicCube.mem_cubeAt _ u)
        have hv1 := Qk.toSet_subset_dilate_one hv
        refine linfDist_le_of_forall Qk.side_nonneg fun i ↦ ?_
        have h1 := (DyadicCube.mem_dilate_one_iff.mp hu1) i
        have h2 := (DyadicCube.mem_dilate_one_iff.mp hv1) i
        rw [abs_le]; constructor <;> linarith
      have hlip := treeDist_le_add_linfDist halW u v
      linarith
    classical
    let k₀ : ℕ := Nat.find hex
    let Q := DyadicCube.cubeAt (W.level - k₀) u
    have huQ : u ∈ Q.toSet := DyadicCube.mem_cubeAt _ u
    have hQ_lev : Q.level ≤ W.level := by simp [Q]
    have hQ_sub : Q.toSet ⊆ W.toSet := DyadicCube.subset_of_level_le_of_mem hQ_lev huQ hu
    refine ⟨Q, ⟨hQ_lev, hQ_sub, Nat.find_spec hex, fun hlt ↦ ?_⟩, huQ⟩
    have hk₀_pos : 0 < k₀ := by
      by_contra h0; push Not at h0
      have h0' : k₀ = 0 := Nat.eq_zero_of_le_zero h0
      simp [Q, h0'] at hlt
    have hpar_eq : Q.parent = DyadicCube.cubeAt (W.level - (k₀ - 1 : ℕ)) u := by
      refine DyadicCube.eq_cubeAt_of_mem ?_ (Q.subset_parent huQ)
      simp only [Q, DyadicCube.parent_level, DyadicCube.cubeAt_level]; omega
    have hmin := Nat.find_min hex (Nat.sub_lt hk₀_pos zero_lt_one)
    push Not at hmin
    rwa [← hpar_eq] at hmin

/-- `treeSkeleton W` is always nonempty when $W$ is alive, and is contained in $W$. -/
theorem treeSkeleton_nonempty {Q₀ W : DyadicCube n}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} {ε δ : ℝ}
    (halW : isAlive Q₀ g ε δ W) : (treeSkeleton Q₀ g ε δ W).Nonempty := by
  rcases mem_treeResidue_or_exists_whitneyStop halW W.center_mem_toSet with hres | ⟨Q, hQ, _⟩
  · exact ⟨W.center, Or.inl hres⟩
  · exact ⟨Q.center, Or.inr ⟨Q, hQ, rfl⟩⟩

/-- Every point of `treeSkeleton W` belongs to $W$. -/
theorem treeSkeleton_subset {Q₀ W : DyadicCube n}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} {ε δ : ℝ} :
    treeSkeleton Q₀ g ε δ W ⊆ W.toSet := by
  rintro u (⟨huW, _⟩ | ⟨Q, hQ, rfl⟩)
  · exact huW
  · exact hQ.2.1 Q.center_mem_toSet

/-- Strict drop of `localDepth` from a good alive cube $W$ to any alive Whitney stopping cube
$W' \in \mathcal{W}(W)$. -/
theorem localDepth_add_one_le_of_whitneyStop {Q₀ W W' : DyadicCube n}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} {ε δ : ℝ}
    (halW : isAlive Q₀ g ε δ W) (hgoodW : ¬ badApprox g ε W)
    (hW' : isWhitneyStop Q₀ g ε δ W W') (halW' : isAlive Q₀ g ε δ W')
    {u : EuclideanSpace ℝ (Fin n)} (huW' : u ∈ W'.toSet) :
    localDepth Q₀ g ε δ W' u + 1 ≤ localDepth Q₀ g ε δ W u := by
  have hW'_lt : W'.level < W.level := isWhitneyStop_level_lt halW hW'
  have huW : u ∈ W.toSet := hW'.2.1 huW'
  have hW'_ne : treeRoot Q₀ g ε δ W' ≠ treeRoot Q₀ g ε δ W := fun heq ↦ by
    have hmem : W' ∈ activeTreeSet Q₀ g ε δ W := ⟨hW'.1, hW'.2.1, halW', heq⟩
    have h1 := hW'.2.2.1 u huW'
    have h2 := treeDist_le_of_mem hmem u
    rw [linfDistCube_eq_zero_of_mem_dilate_one (W'.toSet_subset_dilate_one huW'), add_zero] at h2
    linarith [W'.side_pos]
  have htc_le : transCount Q₀ g ε δ W' u ≤ transCount Q₀ g ε δ W u :=
    transCount_subcube_le hW'.1 huW'
  have hcase_root : ∀ (R' : DyadicCube n), treeRoot Q₀ g ε δ W' = some R' → R' ≠ W' →
      transCount Q₀ g ε δ W' u + 1 ≤ transCount Q₀ g ε δ W u ∧
        (treeRoot Q₀ g ε δ W = some W → transCount Q₀ g ε δ W' u + 2 ≤ transCount Q₀ g ε δ W u) :=
    fun R' hR' hne ↦ by
      have hspec := treeRoot_eq_some_spec halW' hR'
      have hW'ltR' : W'.level < R'.level := by
        rcases eq_or_lt_of_le hspec.2.2.1 with heq | hlt
        · exact (hne (DyadicCube.eq_of_level_eq_of_inter_nonempty heq
            ⟨W'.center, W'.center_mem_toSet, hspec.2.2.2.1 W'.center_mem_toSet⟩).symm).elim
        · exact hlt
      have hR'ltW : R'.level < W.level := by
        by_contra hge; push Not at hge
        have hWsubR' : W.toSet ⊆ R'.toSet :=
          DyadicCube.subset_of_level_le_of_mem hge huW (hspec.2.2.2.1 huW')
        let d : ℕ := (W.level - W'.level).toNat
        have hanc : W'.ancestor d = W :=
          DyadicCube.eq_of_level_eq_of_inter_nonempty
            (by rw [DyadicCube.ancestor_level]; omega)
            ⟨W'.center, W'.subset_ancestor d W'.center_mem_toSet, hW'.2.1 W'.center_mem_toSet⟩
        have hWq : treeRoot Q₀ g ε δ W = some R' := hanc ▸ hspec.2.2.2.2.2 d (by omega)
        exact hW'_ne (hR'.trans hWq.symm)
      have hR'tr : isTransition Q₀ g ε δ R' := ⟨hspec.2.1.1, Or.inr hspec.2.1.2⟩
      have h1 := transCount_add_one_le_of_transition_between hW'ltR' hR'ltW.le huW'
        (hspec.2.2.2.1 huW') hR'tr
      refine ⟨h1, fun hWself ↦ ?_⟩
      have hWtr : isTransition Q₀ g ε δ W := ⟨halW, Or.inr hWself⟩
      have h2 := transCount_add_one_le_of_transition_between hR'ltW le_rfl
        (hspec.2.2.2.1 huW') huW hWtr
      have h3 := transCount_add_one_le_of_transition_between hW'ltR' le_rfl huW'
        (hspec.2.2.2.1 huW') hR'tr
      calc transCount Q₀ g ε δ W' u + 2
          = (transCount Q₀ g ε δ W' u + 1) + 1 := by rw [add_assoc]; norm_num
        _ ≤ transCount Q₀ g ε δ R' u + 1 := add_le_add h3 le_rfl
        _ ≤ transCount Q₀ g ε δ W u := h2
  by_cases hWself : treeRoot Q₀ g ε δ W = some W
  · have hWtr : isTransition Q₀ g ε δ W := ⟨halW, Or.inr hWself⟩
    have hW_eq : localDepth Q₀ g ε δ W u = transCount Q₀ g ε δ W u := by
      rw [localDepth_def]
      simp only [hWself, ne_eq, not_true_eq_false, and_false, ↓reduceIte, add_zero]
    rw [hW_eq, localDepth_def]
    by_cases hW'_bonus_cond : ¬ badApprox g ε W' ∧ treeRoot Q₀ g ε δ W' ≠ some W'
    · have hW'ne : treeRoot Q₀ g ε δ W' ≠ none :=
        mt (treeRoot_eq_none_iff halW').mp hW'_bonus_cond.1
      obtain ⟨R', hR'⟩ := Option.ne_none_iff_exists'.mp hW'ne
      have hR'ne : R' ≠ W' := fun h ↦ hW'_bonus_cond.2 (h ▸ hR')
      have h2 := (hcase_root R' hR' hR'ne).2 hWself
      have hW'_eq : localDepth Q₀ g ε δ W' u = transCount Q₀ g ε δ W' u + 1 := by
        rw [localDepth_def]
        simp only [hW'_bonus_cond.1, hW'_bonus_cond.2, not_false_eq_true, ne_eq, and_self,
          ↓reduceIte]
      rw [← localDepth_def, hW'_eq]
      calc transCount Q₀ g ε δ W' u + 1 + 1 = transCount Q₀ g ε δ W' u + 2 := by
            rw [add_assoc]; norm_num
        _ ≤ transCount Q₀ g ε δ W u := h2
    · have h1 := transCount_add_one_le_of_transition_between hW'_lt le_rfl huW' huW hWtr
      simp only [hW'_bonus_cond, ↓reduceIte, add_zero]
      exact h1
  · have hW_eq : localDepth Q₀ g ε δ W u = transCount Q₀ g ε δ W u + 1 := by
      rw [localDepth_def]
      simp only [hgoodW, hWself, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
    rw [hW_eq, localDepth_def]
    by_cases hW'_bonus_cond : ¬ badApprox g ε W' ∧ treeRoot Q₀ g ε δ W' ≠ some W'
    · have hW'ne : treeRoot Q₀ g ε δ W' ≠ none :=
        mt (treeRoot_eq_none_iff halW').mp hW'_bonus_cond.1
      obtain ⟨R', hR'⟩ := Option.ne_none_iff_exists'.mp hW'ne
      have hR'ne : R' ≠ W' := fun h ↦ hW'_bonus_cond.2 (h ▸ hR')
      have h1 := (hcase_root R' hR' hR'ne).1
      have hW'_eq : localDepth Q₀ g ε δ W' u = transCount Q₀ g ε δ W' u + 1 := by
        rw [localDepth_def]
        simp only [hW'_bonus_cond.1, hW'_bonus_cond.2, not_false_eq_true, ne_eq, and_self,
          ↓reduceIte]
      rw [← localDepth_def, hW'_eq]
      calc transCount Q₀ g ε δ W' u + 1 + 1 = (transCount Q₀ g ε δ W' u + 1) + 1 := rfl
        _ ≤ transCount Q₀ g ε δ W u + 1 := add_le_add h1 le_rfl
    · simp only [hW'_bonus_cond, ↓reduceIte, add_zero]
      exact add_le_add htc_le le_rfl

/-- Neighboring Whitney stopping cubes with overlapping concentric triples have comparable
side lengths: $W_1.\mathrm{side} \le 2 \, W_2.\mathrm{side}$. -/
theorem whitneyStop_neighbor_side_le {Q₀ W W₁ W₂ : DyadicCube n}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} {ε δ : ℝ}
    (halW : isAlive Q₀ g ε δ W) (h₁ : isWhitneyStop Q₀ g ε δ W W₁)
    (h₂ : isWhitneyStop Q₀ g ε δ W W₂)
    (hinter : (W₁.dilate 3 ∩ W₂.dilate 3).Nonempty) : W₁.side ≤ 2 * W₂.side := by
  obtain ⟨z, hz₁, hz₂⟩ := hinter
  have h1z : linfDist W₁.center z ≤ 3 / 2 * W₁.side :=
    linfDist_le_of_forall (mul_nonneg (by norm_num) W₁.side_nonneg) fun i ↦ by
      rw [abs_sub_comm]; exact (DyadicCube.mem_dilate_iff.mp hz₁) i
  have hz2 : linfDist z W₂.center ≤ 3 / 2 * W₂.side :=
    linfDist_le_of_forall (mul_nonneg (by norm_num) W₂.side_nonneg) fun i ↦
      (DyadicCube.mem_dilate_iff.mp hz₂) i
  have h12 : linfDist W₁.center W₂.center ≤ 3 / 2 * W₁.side + 3 / 2 * W₂.side :=
    (linfDist_triangle W₁.center z W₂.center).trans (add_le_add h1z hz2)
  have hd₁ := (treeDist_bounds_on_whitneyStop halW h₁
    (W₁.toSet_subset_dilate_one W₁.center_mem_toSet)).1
  have hd₂ := (treeDist_bounds_on_whitneyStop halW h₂
    (W₂.toSet_subset_dilate_one W₂.center_mem_toSet)).2
  have hlip := treeDist_le_add_linfDist halW W₁.center W₂.center
  have hlt4 : W₁.side < 4 * W₂.side := by linarith [W₂.side_pos]
  have hlev : W₁.level ≤ W₂.level + 1 := by
    by_contra hgt; push Not at hgt
    have hge2 : W₂.level + 2 ≤ W₁.level := by omega
    have h4 : 4 * W₂.side ≤ W₁.side := by
      rw [DyadicCube.side_def, DyadicCube.side_def]
      calc 4 * (2 : ℝ) ^ W₂.level = (2 : ℝ) ^ (W₂.level + 2) := by
            rw [zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0)]; norm_num; ring
        _ ≤ (2 : ℝ) ^ W₁.level := zpow_le_zpow_right₀ one_le_two hge2
    linarith
  rw [DyadicCube.side_def, DyadicCube.side_def]
  calc (2 : ℝ) ^ W₁.level ≤ (2 : ℝ) ^ (W₂.level + 1) := zpow_le_zpow_right₀ one_le_two hlev
    _ = 2 * (2 : ℝ) ^ W₂.level := by rw [zpow_add_one₀ (two_ne_zero : (2 : ℝ) ≠ 0)]; ring

/-- Bounded neighbor cardinality for Whitney stopping cubes: any finite family of Whitney
stopping cubes whose concentric triples meet `W₁.dilate 3` has cardinality at most `26 ^ n`. -/
theorem card_whitneyStop_neighbors_le {Q₀ W W₁ : DyadicCube n}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} {ε δ : ℝ}
    (halW : isAlive Q₀ g ε δ W) (h₁ : isWhitneyStop Q₀ g ε δ W W₁)
    {𝓢 : Finset (DyadicCube n)}
    (h𝓢 : ∀ W₂ ∈ 𝓢, isWhitneyStop Q₀ g ε δ W W₂ ∧ (W₁.dilate 3 ∩ W₂.dilate 3).Nonempty) :
    𝓢.card ≤ 26 ^ n := by
  have hsub_box : ∀ W₂ ∈ 𝓢, W₂.toSet ⊆ W₁.dilate 13 := fun W₂ hW₂ u hu ↦ by
    obtain ⟨h₂, z, hz₁, hz₂⟩ := h𝓢 W₂ hW₂
    have hside2 : W₂.side ≤ 2 * W₁.side :=
      whitneyStop_neighbor_side_le halW h₂ h₁ ⟨z, hz₂, hz₁⟩
    rw [DyadicCube.mem_dilate_iff]
    intro i
    have h1 := (DyadicCube.mem_dilate_iff.mp hz₁) i
    have h2 := (DyadicCube.mem_dilate_iff.mp hz₂) i
    have hu2 := (DyadicCube.mem_dilate_iff.mp (W₂.toSet_subset_dilate_one hu)) i
    have htri : |u i - W₁.center i| ≤ |u i - W₂.center i| + |W₂.center i - z i| +
        |z i - W₁.center i| := by
      have a1 := abs_sub_le (u i) (W₂.center i) (W₁.center i)
      have a2 := abs_sub_le (W₂.center i) (z i) (W₁.center i)
      linarith
    rw [abs_sub_comm (W₂.center i) (z i)] at htri
    linarith [W₁.side_nonneg]
  have hvol_low : ∀ W₂ ∈ 𝓢, ENNReal.ofReal ((W₁.side / 2) ^ n) ≤ volume W₂.toSet := fun W₂ hW₂ ↦ by
    obtain ⟨h₂, hinter⟩ := h𝓢 W₂ hW₂
    have hside1 : W₁.side ≤ 2 * W₂.side := whitneyStop_neighbor_side_le halW h₁ h₂ hinter
    rw [W₂.volume_toSet]
    exact ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (div_nonneg W₁.side_nonneg zero_le_two) (by linarith) n)
  have hdisj : (𝓢 : Set (DyadicCube n)).PairwiseDisjoint DyadicCube.toSet :=
    (pairwiseDisjoint_isWhitneyStop halW).subset fun W₂ hW₂ ↦ (h𝓢 W₂ hW₂).1
  have hvol_ineq : ENNReal.ofReal ((𝓢.card : ℝ) * (W₁.side / 2) ^ n) ≤
      ENNReal.ofReal ((13 * W₁.side) ^ n) := by
    calc ENNReal.ofReal ((𝓢.card : ℝ) * (W₁.side / 2) ^ n)
        = ∑ _W₂ ∈ 𝓢, ENNReal.ofReal ((W₁.side / 2) ^ n) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ∑ W₂ ∈ 𝓢, volume W₂.toSet := Finset.sum_le_sum hvol_low
      _ = volume (⋃ W₂ ∈ 𝓢, W₂.toSet) :=
          (measure_biUnion_finset hdisj fun W₂ _ ↦ W₂.measurableSet_toSet).symm
      _ ≤ volume (W₁.dilate 13) := measure_mono (Set.iUnion₂_subset hsub_box)
      _ = ENNReal.ofReal ((13 * W₁.side) ^ n) := W₁.volume_dilate (by norm_num)
  have hreal := (ENNReal.ofReal_le_ofReal_iff
    (pow_nonneg (mul_nonneg (by norm_num) W₁.side_nonneg) n)).mp hvol_ineq
  have hpow : (13 * W₁.side) ^ n = (26 : ℝ) ^ n * (W₁.side / 2) ^ n := by
    rw [mul_pow, div_pow, mul_div_assoc', show (26 : ℝ) ^ n = 2 ^ n * 13 ^ n by
      rw [← mul_pow]; norm_num, mul_assoc, mul_comm ((2 : ℝ) ^ n),
      mul_div_cancel_right₀ _ (by positivity)]
  rw [hpow] at hreal
  have hcast : (𝓢.card : ℝ) ≤ (26 : ℝ) ^ n :=
    le_of_mul_le_mul_right hreal (pow_pos (half_pos W₁.side_pos) n)
  exact_mod_cast hcast

/-- **Unified Tree Bi-Lipschitz and Graph Cone Lemma**:
for an alive good cube $W \subseteq Q_0$ with `treeRoot W = some R*`, if $\varepsilon \le \delta /
(5000 \sqrt{n})$ ($n \ge 1$) and $u_1, u_2 \in W$ satisfy
$\min(d_W(u_1), d_W(u_2)) \le 100 \, d_\infty(u_1, u_2)$, then
$$(\delta / 2) \lVert u_1 - u_2 \rVert \le \lVert g(u_1) - g(u_2) \rVert \qquad\text{and}\qquad
  \bigl|(\Phi_{R^*}(g(u_1) - g(u_2)))_n\bigr| \le
    \frac{1}{2}\bigl\lVert(\Phi_{R^*}(g(u_1) - g(u_2))).\mathrm{initCoords}\bigr\rVert.$$ -/
theorem tree_bilipschitz_and_cone (hn : 1 ≤ n) {L : ℝ≥0}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} (hg : LipschitzWith L g)
    {ε δ : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hεδ : ε ≤ δ / (5000 * Real.sqrt n))
    {Q₀ W Rstar : DyadicCube n} (halW : isAlive Q₀ g ε δ W)
    (hWroot : treeRoot Q₀ g ε δ W = some Rstar)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n)} (hu₁ : u₁ ∈ W.toSet) (hu₂ : u₂ ∈ W.toSet)
    (hmin : min (rTrDist Q₀ g ε δ W u₁) (rTrDist Q₀ g ε δ W u₂) ≤ 100 * linfDist u₁ u₂) :
    (δ / 2) * ‖u₁ - u₂‖ ≤ ‖g u₁ - g u₂‖ ∧
      |(hyperplaneRot g ε Rstar (g u₁ - g u₂)) (Fin.last n)| ≤
        (1 / 2 : ℝ) * ‖(hyperplaneRot g ε Rstar (g u₁ - g u₂)).initCoords‖ := by
  by_cases heq : u₁ = u₂
  · subst heq; simp
  · have haux : ∀ a b : EuclideanSpace ℝ (Fin n), a ≠ b → a ∈ W.toSet → b ∈ W.toSet →
        rTrDist Q₀ g ε δ W a ≤ 100 * linfDist a b →
        (δ / 2) * ‖a - b‖ ≤ ‖g a - g b‖ ∧
          |(hyperplaneRot g ε Rstar (g a - g b)) (Fin.last n)| ≤
            (1 / 2 : ℝ) * ‖(hyperplaneRot g ε Rstar (g a - g b)).initCoords‖ :=
      fun a b hne haW hbW hda ↦ by
        let r : ℝ := linfDist a b
        have hr_pos : 0 < r := by
          by_contra hle; push Not at hle
          have hr0 : r = 0 := le_antisymm hle (linfDist_nonneg a b)
          apply hne; ext i
          have := abs_sub_le_linfDist a b i
          rw [show linfDist a b = 0 from hr0] at this
          linarith [(abs_le.mp this).1, (abs_le.mp this).2]
        have hda_lt : rTrDist Q₀ g ε δ W a < 101 * r := by linarith
        obtain ⟨Q, hQact, hQ_lt⟩ := exists_activeTree_of_treeDist_lt halW hda_lt
        have hex_P : ∃ P ∈ activeTreeSet Q₀ g ε δ W,
            P.side ≤ 204 * r ∧ a ∈ P.dilate 3 ∧ b ∈ P.dilate 3 := by
          by_cases hWsmall : W.side < 102 * r
          · exact ⟨W, ⟨le_rfl, Subset.rfl, halW, rfl⟩, by linarith,
              W.dilate_mono (by norm_num) (W.toSet_subset_dilate_one haW),
              W.dilate_mono (by norm_num) (W.toSet_subset_dilate_one hbW)⟩
          · push Not at hWsmall
            have hex_d : ∃ d : ℕ, d ≤ (W.level - Q.level).toNat ∧
                102 * r ≤ (Q.ancestor d).side :=
              ⟨(W.level - Q.level).toNat, le_rfl, by
                have hanc : Q.ancestor (W.level - Q.level).toNat = W :=
                  DyadicCube.eq_of_level_eq_of_inter_nonempty
                    (by rw [DyadicCube.ancestor_level]; have := hQact.1; omega)
                    ⟨Q.center, Q.subset_ancestor _ Q.center_mem_toSet, hQact.2.1 Q.center_mem_toSet⟩
                rwa [hanc]⟩
            classical
            let d₀ : ℕ := Nat.find hex_d
            let P := Q.ancestor d₀
            have hd₀_spec := Nat.find_spec hex_d
            have hP_side_le : P.side ≤ 204 * r := by
              by_cases hd0 : d₀ = 0
              · have hPQ : P = Q := by change Q.ancestor d₀ = Q; rw [hd0]; rfl
                rw [hPQ]
                linarith [linfDistCube_nonneg a Q]
              · have hlt := Nat.find_min hex_d (Nat.sub_lt (Nat.pos_of_ne_zero hd0) zero_lt_one)
                have hprev_lt : (Q.ancestor (d₀ - 1)).side < 102 * r := by
                  by_contra hge; push Not at hge
                  exact hlt ⟨(Nat.sub_le d₀ 1).trans hd₀_spec.1, hge⟩
                have hPpar : P = (Q.ancestor (d₀ - 1)).parent := by
                  have : d₀ = (d₀ - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hd0)).symm
                  conv_lhs => simp only [P]; rw [this]
                  rfl
                rw [hPpar, DyadicCube.parent_side]; linarith
            have hP_act : P ∈ activeTreeSet Q₀ g ε δ W := by
              have hPlev : P.level ≤ W.level := by
                simp only [P, DyadicCube.ancestor_level]; have := hQact.1; omega
              have hPsub : P.toSet ⊆ W.toSet :=
                (DyadicCube.nesting_or_disjoint hPlev).resolve_right
                  (Set.not_disjoint_iff_nonempty_inter.mpr
                    ⟨Q.center, Q.subset_ancestor _ Q.center_mem_toSet,
                      hQact.2.1 Q.center_mem_toSet⟩)
              have hPal : isAlive Q₀ g ε δ P :=
                isAlive_ancestor hQact.2.2.1 (by have := halW.1; omega)
              have hspecQ := treeRoot_eq_some_spec hQact.2.2.1 (hQact.2.2.2.trans hWroot)
              have hspecW := treeRoot_eq_some_spec halW hWroot
              have hProot : treeRoot Q₀ g ε δ P = some Rstar :=
                hspecQ.2.2.2.2.2 d₀ (by have := hspecW.2.2.1; omega)
              exact ⟨hPlev, hPsub, hPal, hProot.trans hWroot.symm⟩
            have ha_mem : a ∈ P.dilate 3 := by
              rw [← linfDistCube_le_side_iff]
              calc linfDistCube a P ≤ linfDistCube a Q := linfDistCube_mono (Q.subset_ancestor d₀)
                _ ≤ Q.side + linfDistCube a Q := le_add_of_nonneg_left Q.side_nonneg
                _ ≤ P.side := by linarith [hd₀_spec.2]
            have hb_mem : b ∈ P.dilate 3 := by
              rw [← linfDistCube_le_side_iff]
              have h1 := linfDistCube_le_add_linfDist b a P
              rw [linfDist_comm b a] at h1
              have h2 : linfDistCube a P ≤ linfDistCube a Q :=
                linfDistCube_mono (Q.subset_ancestor d₀)
              linarith [Q.side_nonneg, hd₀_spec.2]
            exact ⟨P, hP_act, hP_side_le, ha_mem, hb_mem⟩
        obtain ⟨P, hPact, hPside, haP, hbP⟩ := hex_P
        have hspecP := treeRoot_eq_some_spec hPact.2.2.1 (hPact.2.2.2.trans hWroot)
        have hPgood : ¬ badApprox g ε P := hspecP.1
        have hPnc : ¬ isCollapsed g ε δ P := hPact.2.2.1.2.2 0 (Nat.zero_le _)
        have hPang : angleOK g ε Rstar P := hspecP.2.2.2.2.1
        let T := chosenAffineLin g ε P
        let c := chosenAffineConst g ε P
        let w := a - b
        have hsqrt_ge : 1 ≤ Real.sqrt n := by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          simpa using Real.sqrt_le_sqrt this
        have h408 : 408 * ε ≤ δ / 10 := by
          have h1 := (le_div_iff₀ (by positivity : 0 < 5000 * Real.sqrt n)).mp hεδ
          nlinarith
        have herr : ‖(g a - g b) - T w‖ ≤ (δ / 10) * ‖w‖ := by
          have hrew : (g a - g b) - T w = (g a - (T a + c)) - (g b - (T b + c)) := by
            simp only [w, map_sub]; abel
          rw [hrew]
          have h1 := norm_sub_chosenAffine_le hPgood hg.continuous.continuousOn haP
          have h2 := norm_sub_chosenAffine_le hPgood hg.continuous.continuousOn hbP
          have hrw : r ≤ ‖w‖ := linfDist_le_norm_sub a b
          calc ‖(g a - (T a + c)) - (g b - (T b + c))‖
              ≤ ‖g a - (T a + c)‖ + ‖g b - (T b + c)‖ := norm_sub_le _ _
            _ ≤ 2 * ε * P.side := by linarith
            _ ≤ 408 * ε * r := by nlinarith
            _ ≤ (δ / 10) * ‖w‖ := by nlinarith [norm_nonneg w]
        have hTw : δ * ‖w‖ ≤ ‖T w‖ := mul_norm_le_chosenAffineLin hPgood hPnc w
        have hbilip : (δ / 2) * ‖w‖ ≤ ‖g a - g b‖ := by
          have hrev := norm_sub_norm_le (T w) (g a - g b)
          rw [norm_sub_rev (T w) (g a - g b)] at hrev
          linarith [mul_nonneg hδ0.le (norm_nonneg w)]
        let y := hyperplaneRot g ε Rstar (T w)
        let z := hyperplaneRot g ε Rstar (g a - g b)
        have hyz : ‖z - y‖ ≤ (1 / 10 : ℝ) * ‖y‖ := by
          rw [show z - y = hyperplaneRot g ε Rstar ((g a - g b) - T w) by simp [z, y, map_sub],
            (hyperplaneRot g ε Rstar).norm_map,
            show ‖y‖ = ‖T w‖ from (hyperplaneRot g ε Rstar).norm_map _]
          linarith
        have hy_ang : |y (Fin.last n)| ≤ (1 / 4 : ℝ) * ‖y.initCoords‖ := hPang w
        have hy_le : ‖y‖ ≤ (5 / 4 : ℝ) * ‖y.initCoords‖ := by
          have hpyth : ‖y‖ ^ 2 = ‖y.initCoords‖ ^ 2 + (y (Fin.last n)) ^ 2 := by
            conv_lhs => rw [← EuclideanSpace.snocCoords_initCoords_last y]
            exact EuclideanSpace.norm_sq_snocCoords y.initCoords (y (Fin.last n))
          have hsq : (y (Fin.last n)) ^ 2 ≤ (1 / 16 : ℝ) * ‖y.initCoords‖ ^ 2 := by
            rw [← sq_abs]
            have := pow_le_pow_left₀ (abs_nonneg _) hy_ang 2
            linarith
          have hle : ‖y‖ ^ 2 ≤ ((5 / 4 : ℝ) * ‖y.initCoords‖) ^ 2 := by
            nlinarith [sq_nonneg ‖y.initCoords‖]
          exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hle
        have hzy_le : ‖z - y‖ ≤ (1 / 8 : ℝ) * ‖y.initCoords‖ := by linarith
        have hz_last : |z (Fin.last n)| ≤ (3 / 8 : ℝ) * ‖y.initCoords‖ := by
          have h1 : |z (Fin.last n)| ≤ |y (Fin.last n)| + |(z - y) (Fin.last n)| := by
            have := abs_add_le (y (Fin.last n)) ((z - y) (Fin.last n))
            simpa [PiLp.sub_apply] using this
          have h2 : |(z - y) (Fin.last n)| ≤ ‖z - y‖ := by
            simpa using PiLp.norm_apply_le (z - y) (Fin.last n)
          linarith
        have hz_init : (7 / 8 : ℝ) * ‖y.initCoords‖ ≤ ‖z.initCoords‖ := by
          have h1 := norm_sub_norm_le y.initCoords z.initCoords
          rw [← EuclideanSpace.initCoords_sub] at h1
          have h2 : ‖(y - z).initCoords‖ ≤ ‖z - y‖ :=
            (EuclideanSpace.norm_initCoords_le (y - z)).trans_eq (norm_sub_rev y z)
          linarith
        refine ⟨hbilip, ?_⟩
        change |z (Fin.last n)| ≤ (1 / 2 : ℝ) * ‖z.initCoords‖
        linarith [norm_nonneg y.initCoords]
    rcases le_total (rTrDist Q₀ g ε δ W u₁) (rTrDist Q₀ g ε δ W u₂) with hle | hle
    · rw [min_eq_left hle] at hmin
      exact haux u₁ u₂ heq hu₁ hu₂ hmin
    · rw [min_eq_right hle, linfDist_comm u₁ u₂] at hmin
      obtain ⟨hb, hc⟩ := haux u₂ u₁ (Ne.symm heq) hu₂ hu₁ hmin
      rw [norm_sub_rev u₂ u₁, norm_sub_rev (g u₂) (g u₁)] at hb
      have hneg : hyperplaneRot g ε Rstar (g u₁ - g u₂) =
          -(hyperplaneRot g ε Rstar (g u₂ - g u₁)) := by rw [← map_neg, neg_sub]
      rw [hneg, PiLp.neg_apply, abs_neg,
        show (-(hyperplaneRot g ε Rstar (g u₂ - g u₁))).initCoords =
          -(hyperplaneRot g ε Rstar (g u₂ - g u₁)).initCoords by ext i; simp, norm_neg]
      exact ⟨hb, hc⟩

private lemma exists_coronaGraphFun (hn : 1 ≤ n) {L : ℝ≥0}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} (hg : LipschitzWith L g)
    {ε δ : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hεδ : ε ≤ δ / (5000 * Real.sqrt n))
    {Q₀ W Rstar : DyadicCube n} (halW : isAlive Q₀ g ε δ W)
    (hWroot : treeRoot Q₀ g ε δ W = some Rstar) :
    ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ, LipschitzWith (1 / 2 : ℝ≥0) φ ∧
      ∀ u ∈ treeSkeleton Q₀ g ε δ W,
        φ (hyperplaneRot g ε Rstar (g u)).initCoords =
          hyperplaneRot g ε Rstar (g u) (Fin.last n) := by
  let proj : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun u ↦ (hyperplaneRot g ε Rstar (g u)).initCoords
  let height : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun u ↦ hyperplaneRot g ε Rstar (g u) (Fin.last n)
  have hcone_skel : ∀ u₁ ∈ treeSkeleton Q₀ g ε δ W, ∀ u₂ ∈ treeSkeleton Q₀ g ε δ W,
      |height u₁ - height u₂| ≤ (1 / 2 : ℝ) * ‖proj u₁ - proj u₂‖ := by
    intro u₁ hu₁ u₂ hu₂
    by_cases hu_eq : u₁ = u₂
    · subst hu_eq; simp
    have hmin : min (rTrDist Q₀ g ε δ W u₁) (rTrDist Q₀ g ε δ W u₂) ≤ 100 * linfDist u₁ u₂ := by
      rcases hu₁ with ⟨_, hd₁⟩ | ⟨W₁, hW₁, rfl⟩
      · calc min (rTrDist Q₀ g ε δ W u₁) (rTrDist Q₀ g ε δ W u₂)
            ≤ rTrDist Q₀ g ε δ W u₁ := min_le_left _ _
          _ = 0 := hd₁
          _ ≤ 100 * linfDist u₁ u₂ := mul_nonneg (by norm_num) (linfDist_nonneg _ _)
      · rcases hu₂ with ⟨_, hd₂⟩ | ⟨W₂, hW₂, rfl⟩
        · calc min (rTrDist Q₀ g ε δ W W₁.center) (rTrDist Q₀ g ε δ W u₂)
              ≤ rTrDist Q₀ g ε δ W u₂ := min_le_right _ _
            _ = 0 := hd₂
            _ ≤ 100 * linfDist W₁.center u₂ := mul_nonneg (by norm_num) (linfDist_nonneg _ _)
        · have hEq : W₁ ≠ W₂ := fun h ↦ hu_eq (h ▸ rfl)
          have hdisj : Disjoint W₁.toSet W₂.toSet :=
            pairwiseDisjoint_isWhitneyStop halW hW₁ hW₂ hEq
          have hsep : (1 / 2 : ℝ) * max W₁.side W₂.side ≤ linfDist W₁.center W₂.center := by
            by_contra hlt; push Not at hlt
            have hex_i : ∃ i : Fin n,
                (1 / 2 : ℝ) * W₁.side + (1 / 2 : ℝ) * W₂.side ≤ |W₁.center i - W₂.center i| := by
              by_contra hall; push Not at hall
              let mid : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦
                max ((W₁.coord i : ℝ) * W₁.side) ((W₂.coord i : ℝ) * W₂.side)
              have hmid1 : mid ∈ W₁.toSet := fun i ↦ by
                have hi := abs_lt.mp (hall i)
                simp only [mid, DyadicCube.center_apply] at hi ⊢
                exact ⟨le_max_left _ _, max_lt (by linarith [W₁.side_pos]) (by linarith)⟩
              have hmid2 : mid ∈ W₂.toSet := fun i ↦ by
                have hi := abs_lt.mp (hall i)
                simp only [mid, DyadicCube.center_apply] at hi ⊢
                exact ⟨le_max_right _ _, max_lt (by linarith) (by linarith [W₂.side_pos])⟩
              exact Set.disjoint_left.mp hdisj hmid1 hmid2
            obtain ⟨i, hi⟩ := hex_i
            have hle := abs_sub_le_linfDist W₁.center W₂.center i
            have hmax : (1 / 2 : ℝ) * max W₁.side W₂.side ≤
                (1 / 2 : ℝ) * W₁.side + (1 / 2 : ℝ) * W₂.side := by
              rcases le_total W₁.side W₂.side with h | h
              · rw [max_eq_right h]; linarith [W₁.side_pos]
              · rw [max_eq_left h]; linarith [W₂.side_pos]
            linarith
          have hd₁ := (treeDist_bounds_on_whitneyStop halW hW₁
            (W₁.toSet_subset_dilate_one W₁.center_mem_toSet)).2
          have hmin_le : min (rTrDist Q₀ g ε δ W W₁.center) (rTrDist Q₀ g ε δ W W₂.center) ≤
              42 * max W₁.side W₂.side :=
            (min_le_left _ _).trans (hd₁.trans (mul_le_mul_of_nonneg_left (le_max_left _ _)
              (by norm_num)))
          linarith [W₁.side_nonneg.trans (le_max_left W₁.side W₂.side)]
    have hcone := (tree_bilipschitz_and_cone hn hg hδ0 hε0 hεδ halW hWroot
      (treeSkeleton_subset hu₁) (treeSkeleton_subset hu₂) hmin).2
    simpa [proj, height, map_sub, PiLp.sub_apply, EuclideanSpace.initCoords_sub] using hcone
  let S : Set (EuclideanSpace ℝ (Fin n)) := proj '' treeSkeleton Q₀ g ε δ W
  let f₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦ by classical
    exact if h : ∃ u ∈ treeSkeleton Q₀ g ε δ W, proj u = p then height h.choose else 0
  have hf₀_val : ∀ u ∈ treeSkeleton Q₀ g ε δ W, f₀ (proj u) = height u := fun u hu ↦ by
    have hex : ∃ v ∈ treeSkeleton Q₀ g ε δ W, proj v = proj u := ⟨u, hu, rfl⟩
    simp only [f₀, hex, ↓reduceDIte]
    have hspec := hex.choose_spec
    have h0 := hcone_skel hex.choose hspec.1 u hu
    rw [hspec.2, sub_self, norm_zero, mul_zero] at h0
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)
  have hf₀_lip : LipschitzOnWith (1 / 2 : ℝ≥0) f₀ S :=
    LipschitzOnWith.of_dist_le_mul fun p₁ hp₁ p₂ hp₂ ↦ by
      obtain ⟨u₁, hu₁, rfl⟩ := hp₁
      obtain ⟨u₂, hu₂, rfl⟩ := hp₂
      rw [hf₀_val u₁ hu₁, hf₀_val u₂ hu₂, Real.dist_eq, dist_eq_norm]
      simpa using hcone_skel u₁ hu₁ u₂ hu₂
  obtain ⟨φ, hφ_lip, hφ_eq⟩ := hf₀_lip.extend_real
  refine ⟨φ, hφ_lip, fun u hu ↦ ?_⟩
  rw [← hφ_eq ⟨u, hu, rfl⟩, hf₀_val u hu]

/-- Globally $\frac{1}{2}$-Lipschitz function $\varphi_W : \mathbb{R}^n \to \mathbb{R}$
interpolating the rotated tree skeleton `g '' treeSkeleton W`. -/
noncomputable def coronaGraphFun (Q₀ : DyadicCube n)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) (ε δ : ℝ)
    (W : DyadicCube n) : EuclideanSpace ℝ (Fin n) → ℝ :=
  match treeRoot Q₀ g ε δ W with
  | some Rstar =>
    by classical
    exact if h : ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ, LipschitzWith (1 / 2 : ℝ≥0) φ ∧
        ∀ u ∈ treeSkeleton Q₀ g ε δ W,
          φ (hyperplaneRot g ε Rstar (g u)).initCoords =
            hyperplaneRot g ε Rstar (g u) (Fin.last n)
      then h.choose else 0
  | none => 0

/-- The rotated $\frac{1}{2}$-Lipschitz graph $\Gamma_W$ associated with an alive good cube $W$. -/
noncomputable def coronaGraph (Q₀ : DyadicCube n)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) (ε δ : ℝ)
    (W : DyadicCube n) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  match treeRoot Q₀ g ε δ W with
  | some Rstar => (hyperplaneRot g ε Rstar).symm ''
      Set.range (fun u : EuclideanSpace ℝ (Fin n) ↦ u.snocCoords (coronaGraphFun Q₀ g ε δ W u))
  | none => ∅

/-- `coronaGraphFun` is globally $\frac{1}{2}$-Lipschitz and interpolates `g '' treeSkeleton W`. -/
theorem coronaGraphFun_spec (hn : 1 ≤ n) {L : ℝ≥0}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} (hg : LipschitzWith L g)
    {ε δ : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hεδ : ε ≤ δ / (5000 * Real.sqrt n))
    {Q₀ W Rstar : DyadicCube n} (halW : isAlive Q₀ g ε δ W)
    (hWroot : treeRoot Q₀ g ε δ W = some Rstar) :
    LipschitzWith (1 / 2 : ℝ≥0) (coronaGraphFun Q₀ g ε δ W) ∧
      ∀ u ∈ treeSkeleton Q₀ g ε δ W,
        coronaGraphFun Q₀ g ε δ W (hyperplaneRot g ε Rstar (g u)).initCoords =
          hyperplaneRot g ε Rstar (g u) (Fin.last n) := by
  have hex := exists_coronaGraphFun hn hg hδ0 hε0 hεδ halW hWroot
  unfold coronaGraphFun
  rw [hWroot]
  simp only [hex, ↓reduceDIte]
  exact hex.choose_spec

/-- `coronaGraph Q₀ g ε δ W` is a rotated $\frac{1}{2}$-Lipschitz graph. -/
theorem isRotatedLipschitzGraphWith_coronaGraph (hn : 1 ≤ n) {L : ℝ≥0}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} (hg : LipschitzWith L g)
    {ε δ : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hεδ : ε ≤ δ / (5000 * Real.sqrt n))
    {Q₀ W Rstar : DyadicCube n} (halW : isAlive Q₀ g ε δ W)
    (hWroot : treeRoot Q₀ g ε δ W = some Rstar) :
    IsRotatedLipschitzGraphWith (1 / 2 : ℝ≥0) (coronaGraph Q₀ g ε δ W) := by
  refine ⟨(hyperplaneRot g ε Rstar).symm, coronaGraphFun Q₀ g ε δ W,
    (coronaGraphFun_spec hn hg hδ0 hε0 hεδ halW hWroot).1, ?_⟩
  simp [coronaGraph, hWroot]

/-- The image of the tree skeleton `g '' treeSkeleton W` lies inside `coronaGraph W`. -/
theorem image_treeSkeleton_subset_coronaGraph (hn : 1 ≤ n) {L : ℝ≥0}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} (hg : LipschitzWith L g)
    {ε δ : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hεδ : ε ≤ δ / (5000 * Real.sqrt n))
    {Q₀ W Rstar : DyadicCube n} (halW : isAlive Q₀ g ε δ W)
    (hWroot : treeRoot Q₀ g ε δ W = some Rstar) :
    g '' treeSkeleton Q₀ g ε δ W ⊆ coronaGraph Q₀ g ε δ W := by
  rintro _ ⟨u, hu, rfl⟩
  simp only [coronaGraph, hWroot]
  refine ⟨(hyperplaneRot g ε Rstar (g u)).initCoords.snocCoords
    (coronaGraphFun Q₀ g ε δ W (hyperplaneRot g ε Rstar (g u)).initCoords), ⟨_, rfl⟩, ?_⟩
  rw [(coronaGraphFun_spec hn hg hδ0 hε0 hεδ halW hWroot).2 u hu,
    EuclideanSpace.snocCoords_initCoords_last, LinearIsometryEquiv.symm_apply_apply]

end WhitneyAndGraph

end MeasureTheory
