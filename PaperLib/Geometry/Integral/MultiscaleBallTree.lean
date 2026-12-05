module

public import PaperLib.MeasureTheory.Geometric.PurelyUnrectifiable
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProductMeasure

import PaperLib.Geometry.Integral.PureUnrectifiability
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Probability.Distributions.Uniform.Finite
import TauCeti.Topology.MetricSpace.Bounded

/-!
# Multi-Scale Closed-Ball Cantor Trees, Frostman Measures, and Pure $1$-Unrectifiability

This module formalizes $b$-ary multi-scale closed-ball Cantor trees (`MultiscaleBallTree b E`),
proving symbolic coding surjectivity and homeomorphism from $\{0, \dots, b - 1\}^{\mathbb{N}}$, the
upper bound $\mathcal{H}^1(K_T) \le 2 r_0$, the pushed-forward Cantor uniform $1$-Frostman
probability measure $\mu_T$ and positivity $\mathcal{H}^1(K_T) > 0$ under annular separation, pure
$1$-unrectifiability of annular-separated limit sets in finite-dimensional real normed Borel spaces,
and explicit positive and negative planar $3$-disk witnesses in $\mathbb{C}$.

## Main declarations

- `MultiscaleBallTree`, `MultiscaleBallTree.scaleRadius`, `MultiscaleBallTree.piece`,
  `MultiscaleBallTree.levelUnion`, `MultiscaleBallTree.limitSet`: $b$-ary closed-ball tree data,
  scale radius $r_0 / b^k$, pieces, level unions, and Cantor intersection $K_T$.
- `MultiscaleBallTree.IsNested`, `MultiscaleBallTree.IsAnnularSeparated`: nested piece inclusion and
  sibling center separation $(2 r_0 + \gamma) / b^{k+1}$.
- `MultiscaleBallTree.codingMap`, `MultiscaleBallTree.codingHomeomorph`: symbolic coding map from
  `ℕ → Fin b` onto `T.limitSet`, promoted to a homeomorphism under annular separation.
- `MultiscaleBallTree.cantorUniformMeasure`, `MultiscaleBallTree.frostmanMeasure`,
  `MultiscaleBallTree.frostmanConstant`: infinite product uniform measure on `ℕ → Fin b`, its
  pushforward probability measure on $K_T$, and $\mu_T(B(z, \rho)) \le \max(2 b / \gamma, 1)\,\rho$.
- `MultiscaleBallTree.purelyUnrectifiable_one_limitSet`: pure $1$-unrectifiability of $K_T$.
- `MultiscaleBallTree.planarThreeDiskTree`, `MultiscaleBallTree.planarNegGapTree`: planar $3$-disk
  similarity Cantor tree and negative witness in $\mathbb{C}$.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

/-- A $b$-ary multi-scale closed-ball tree in $E$ with initial radius `r0`, sibling gap `gap`, and
centers `center k w`. -/
@[ext]
structure MultiscaleBallTree (b : ℕ) (E : Type*) where
  /-- Initial closed-ball radius $r_0 \in \mathbb{R}$ at depth $0$. -/
  r0 : ℝ
  /-- Sibling boundary-gap parameter $\gamma \in \mathbb{R}$. -/
  gap : ℝ
  /-- Closed-ball center $c_{k, w} \in E$ at depth $k$ and word $w \in \{0, \dots, b - 1\}^k$. -/
  center : (k : ℕ) → (Fin k → Fin b) → E

namespace MultiscaleBallTree

section Definitions
variable {b : ℕ} {E : Type*} (T : MultiscaleBallTree b E)

/-- Scale radius $r_k := r_0 / b^k$ of a $b$-ary multi-scale closed-ball tree at depth $k$. -/
noncomputable def scaleRadius (k : ℕ) : ℝ := T.r0 / (b : ℝ) ^ k

lemma scaleRadius_def (k : ℕ) : T.scaleRadius k = T.r0 / (b : ℝ) ^ k := rfl

@[simp, grind =] theorem scaleRadius_zero : T.scaleRadius 0 = T.r0 := by simp [scaleRadius]

@[simp, grind =]
theorem scaleRadius_succ (k : ℕ) : T.scaleRadius (k + 1) = T.scaleRadius k / b := by
  rw [scaleRadius, scaleRadius, pow_succ, div_div]

/-- Center-independent $1$-Frostman constant $C_T := \max(2 b / \gamma, 1)$ of $T$. -/
noncomputable def frostmanConstant : ℝ := max (2 * (b : ℝ) / T.gap) 1

lemma frostmanConstant_def : T.frostmanConstant = max (2 * (b : ℝ) / T.gap) 1 := rfl

/-- `T.frostmanConstant` is always at least $1$. -/
theorem one_le_frostmanConstant : 1 ≤ T.frostmanConstant := le_max_right _ _

/-- `T.frostmanConstant` is strictly positive. -/
theorem frostmanConstant_pos : 0 < T.frostmanConstant := zero_lt_one.trans_le (le_max_right _ _)
end Definitions

section Pseudometric
variable {b : ℕ} {E : Type*} [PseudoMetricSpace E]

/-- Closed-ball piece $P_{k, w} := \overline{B}(c_{k, w}, r_k)$ at depth $k$ and word $w$. -/
noncomputable def piece (T : MultiscaleBallTree b E) (k : ℕ) (w : Fin k → Fin b) : Set E :=
  Metric.closedBall (T.center k w) (T.scaleRadius k)

lemma piece_def (T : MultiscaleBallTree b E) (k : ℕ) (w : Fin k → Fin b) :
    T.piece k w = Metric.closedBall (T.center k w) (T.scaleRadius k) := rfl

/-- Every piece $P_{k, w}$ is closed. -/
theorem isClosed_piece (T : MultiscaleBallTree b E) (k : ℕ) (w : Fin k → Fin b) :
    IsClosed (T.piece k w) := Metric.isClosed_closedBall

/-- Depth-$k$ level union $U_k := \bigcup_{w \in \{0, \dots, b - 1\}^k} P_{k, w}$. -/
noncomputable def levelUnion (T : MultiscaleBallTree b E) (k : ℕ) : Set E :=
  ⋃ w : Fin k → Fin b, T.piece k w

lemma levelUnion_def (T : MultiscaleBallTree b E) (k : ℕ) :
    T.levelUnion k = ⋃ w : Fin k → Fin b, T.piece k w := rfl

/-- Every depth-$k$ piece is contained in `T.levelUnion k`. -/
theorem piece_subset_levelUnion (T : MultiscaleBallTree b E) (k : ℕ) (w : Fin k → Fin b) :
    T.piece k w ⊆ T.levelUnion k := subset_iUnion (T.piece k) w

/-- Every finite level union $U_k$ is closed. -/
theorem isClosed_levelUnion (T : MultiscaleBallTree b E) (k : ℕ) : IsClosed (T.levelUnion k) :=
  isClosed_iUnion_of_finite fun w ↦ T.isClosed_piece k w

/-- In a proper pseudometric space, every finite level union $U_k$ is compact. -/
theorem isCompact_levelUnion [ProperSpace E] (T : MultiscaleBallTree b E) (k : ℕ) :
    IsCompact (T.levelUnion k) := isCompact_iUnion fun _ ↦ isCompact_closedBall _ _

/-- Limit set $K_T := \bigcap_{k = 0}^\infty U_k$ of a $b$-ary multi-scale closed-ball tree. -/
noncomputable def limitSet (T : MultiscaleBallTree b E) : Set E := ⋂ k : ℕ, T.levelUnion k

lemma limitSet_def (T : MultiscaleBallTree b E) : T.limitSet = ⋂ k : ℕ, T.levelUnion k := rfl

/-- `T.limitSet` is contained in every level union `T.levelUnion k`. -/
theorem limitSet_subset_levelUnion (T : MultiscaleBallTree b E) (k : ℕ) :
    T.limitSet ⊆ T.levelUnion k := iInter_subset T.levelUnion k

/-- The limit set $K_T$ is closed. -/
theorem isClosed_limitSet (T : MultiscaleBallTree b E) : IsClosed T.limitSet :=
  isClosed_iInter T.isClosed_levelUnion

/-- At depth $0$, `T.levelUnion 0` is the root closed ball $\overline{B}(c_{0, \emptyset}, r_0)$. -/
@[simp] theorem levelUnion_zero (T : MultiscaleBallTree b E) :
    T.levelUnion 0 = Metric.closedBall (T.center 0 Fin.elim0) T.r0 := by
  ext x; simp only [levelUnion_def, mem_iUnion, piece_def, Metric.mem_closedBall, scaleRadius_zero]
  exact ⟨fun ⟨w, hw⟩ ↦ Subsingleton.elim w Fin.elim0 ▸ hw, fun hx ↦ ⟨Fin.elim0, hx⟩⟩

/-- `T.limitSet` is contained in the initial closed ball $\overline{B}(c_{0, \emptyset}, r_0)$. -/
theorem limitSet_subset_closedBall_zero (T : MultiscaleBallTree b E) :
    T.limitSet ⊆ Metric.closedBall (T.center 0 Fin.elim0) T.r0 :=
  T.levelUnion_zero ▸ T.limitSet_subset_levelUnion 0

/-- A $b$-ary multi-scale closed-ball tree is *nested* if $b \ge 2$, $r_0 > 0$, and every child
piece $P_{k+1, w i}$ is contained in its parent piece $P_{k, w}$. -/
def IsNested (T : MultiscaleBallTree b E) : Prop :=
  2 ≤ b ∧ 0 < T.r0 ∧
    ∀ (k : ℕ) (w : Fin k → Fin b) (i : Fin b), T.piece (k + 1) (Fin.snoc w i) ⊆ T.piece k w

lemma isNested_def (T : MultiscaleBallTree b E) : T.IsNested = (2 ≤ b ∧ 0 < T.r0 ∧
    ∀ (k : ℕ) (w : Fin k → Fin b) (i : Fin b), T.piece (k + 1) (Fin.snoc w i) ⊆ T.piece k w) := rfl

/-- A $b$-ary multi-scale closed-ball tree is *annular-separated* if it is nested, has $\gamma > 0$,
and sibling centers at depth $k + 1$ have distance at least $(2 r_0 + \gamma) / b^{k+1}$. -/
def IsAnnularSeparated (T : MultiscaleBallTree b E) : Prop :=
  T.IsNested ∧ 0 < T.gap ∧ ∀ (k : ℕ) (w : Fin k → Fin b) {i j : Fin b}, i ≠ j →
    (2 * T.r0 + T.gap) / (b : ℝ) ^ (k + 1) ≤
      dist (T.center (k + 1) (Fin.snoc w i)) (T.center (k + 1) (Fin.snoc w j))

lemma isAnnularSeparated_def (T : MultiscaleBallTree b E) :
    T.IsAnnularSeparated = (T.IsNested ∧ 0 < T.gap ∧
      ∀ (k : ℕ) (w : Fin k → Fin b) {i j : Fin b}, i ≠ j →
        (2 * T.r0 + T.gap) / (b : ℝ) ^ (k + 1) ≤
          dist (T.center (k + 1) (Fin.snoc w i)) (T.center (k + 1) (Fin.snoc w j))) := rfl

variable {T : MultiscaleBallTree b E}

@[simp, grind =] theorem mem_piece_iff {k : ℕ} {w : Fin k → Fin b} {x : E} :
    x ∈ T.piece k w ↔ dist x (T.center k w) ≤ T.scaleRadius k := Metric.mem_closedBall

@[grind =] theorem mem_levelUnion_iff {k : ℕ} {x : E} :
    x ∈ T.levelUnion k ↔ ∃ w : Fin k → Fin b, x ∈ T.piece k w := mem_iUnion

@[grind =] theorem mem_limitSet_iff {x : E} :
    x ∈ T.limitSet ↔ ∀ k : ℕ, x ∈ T.levelUnion k := mem_iInter

@[grind =] theorem isNested_iff : T.IsNested ↔ 2 ≤ b ∧ 0 < T.r0 ∧
    ∀ (k : ℕ) (w : Fin k → Fin b) (i : Fin b), T.piece (k + 1) (Fin.snoc w i) ⊆ T.piece k w :=
  Iff.rfl

@[grind =] theorem isAnnularSeparated_iff : T.IsAnnularSeparated ↔ T.IsNested ∧ 0 < T.gap ∧
    ∀ (k : ℕ) (w : Fin k → Fin b) {i j : Fin b}, i ≠ j →
      (2 * T.r0 + T.gap) / (b : ℝ) ^ (k + 1) ≤
        dist (T.center (k + 1) (Fin.snoc w i)) (T.center (k + 1) (Fin.snoc w j)) := Iff.rfl

/-- Nonzero branching factor of a nested tree. -/
theorem IsNested.neZero (hT : T.IsNested) : NeZero b := ⟨by have := hT.1; omega⟩

/-- Every scale radius $r_k$ of a nested tree is strictly positive. -/
theorem IsNested.scaleRadius_pos (hT : T.IsNested) (k : ℕ) : 0 < T.scaleRadius k :=
  div_pos hT.2.1 (pow_pos (by exact_mod_cast (Nat.zero_lt_two.trans_le hT.1)) k)

/-- For a nested tree, the scale radii $r_k = r_0 / b^k$ converge to $0$ as $k \to \infty$. -/
theorem IsNested.tendsto_scaleRadius (hT : T.IsNested) : Tendsto T.scaleRadius atTop (𝓝 0) := by
  rw [show T.scaleRadius = fun k ↦ T.r0 / (b : ℝ) ^ k from funext T.scaleRadius_def]
  exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hT.1))

private lemma antitone_piece_prefix (hT : T.IsNested) (α : ℕ → Fin b) :
    Antitone fun k ↦ T.piece k (fun j : Fin k ↦ α j) :=
  antitone_nat_of_succ_le fun k ↦ by
    have hsnoc : Fin.snoc (fun j : Fin k ↦ α j) (α k) = fun j : Fin (k + 1) ↦ α j := by
      ext j; exact Fin.lastCases (by simp) (fun i ↦ by simp [Fin.val_castSucc]) j
    exact hsnoc ▸ hT.2.2 k (fun j ↦ α j) (α k)

/-- If $T$ is nested, the sequence of level unions $(U_k)_{k \ge 0}$ is antitone. -/
theorem antitone_levelUnion (hT : T.IsNested) : Antitone T.levelUnion :=
  antitone_nat_of_succ_le fun k _ hx ↦ by
    obtain ⟨w, hw⟩ := mem_levelUnion_iff.mp hx
    have hsub := hT.2.2 k (Fin.init w) (w (Fin.last k))
    rw [Fin.snoc_init_self w] at hsub; exact mem_levelUnion_iff.mpr ⟨Fin.init w, hsub hw⟩

/-- Every annular-separated tree is nested. -/
theorem IsAnnularSeparated.isNested (hT : T.IsAnnularSeparated) : T.IsNested := hT.1

/-- Positivity $\gamma > 0$ of the gap parameter of an annular-separated tree. -/
theorem IsAnnularSeparated.gap_pos (hT : T.IsAnnularSeparated) : 0 < T.gap := hT.2.1

/-- Distinct depth-$k$ pieces of an annular-separated tree have distance at least $\gamma / b^k$. -/
theorem le_dist_of_mem_piece_of_ne (hT : T.IsAnnularSeparated) {k : ℕ}
    {w₁ w₂ : Fin k → Fin b} (hne : w₁ ≠ w₂) {x₁ x₂ : E}
    (hx₁ : x₁ ∈ T.piece k w₁) (hx₂ : x₂ ∈ T.piece k w₂) :
    T.gap / (b : ℝ) ^ k ≤ dist x₁ x₂ := by
  induction k with
  | zero => exact (hne (Subsingleton.elim w₁ w₂)).elim
  | succ k ih =>
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by have := hT.1.1; omega : 1 ≤ b)
    have hpow_pos : (0 : ℝ) < (b : ℝ) ^ k := pow_pos (zero_lt_one.trans_le hb1) k
    by_cases hinit : Fin.init w₁ = Fin.init w₂
    · set w := Fin.init w₁; set i₁ := w₁ (Fin.last k); set i₂ := w₂ (Fin.last k)
      have hw₁ : w₁ = Fin.snoc w i₁ := (Fin.snoc_init_self w₁).symm
      have hw₂ : w₂ = Fin.snoc w i₂ := (hinit ▸ Fin.snoc_init_self w₂).symm
      have hc := hT.2.2 k w (fun (h : i₁ = i₂) ↦ hne (by rw [hw₁, hw₂, h]))
      rw [hw₁, mem_piece_iff] at hx₁; rw [hw₂, mem_piece_iff] at hx₂
      have h1 := dist_triangle (T.center (k + 1) (Fin.snoc w i₁)) x₁
        (T.center (k + 1) (Fin.snoc w i₂))
      have h2 := dist_triangle x₁ x₂ (T.center (k + 1) (Fin.snoc w i₂))
      rw [dist_comm (T.center (k + 1) (Fin.snoc w i₁)) x₁] at h1
      have hsplit : (2 * T.r0 + T.gap) / (b : ℝ) ^ (k + 1) =
          2 * T.scaleRadius (k + 1) + T.gap / (b : ℝ) ^ (k + 1) := by rw [scaleRadius_def]; ring
      linarith
    · have h₁ := hT.1.2.2 k (Fin.init w₁) (w₁ (Fin.last k))
      have h₂ := hT.1.2.2 k (Fin.init w₂) (w₂ (Fin.last k))
      rw [Fin.snoc_init_self w₁] at h₁; rw [Fin.snoc_init_self w₂] at h₂
      refine (?_ : T.gap / (b : ℝ) ^ (k + 1) ≤ T.gap / (b : ℝ) ^ k).trans
        (ih hinit (h₁ hx₁) (h₂ hx₂))
      rw [pow_succ]
      exact div_le_div_of_nonneg_left hT.2.1.le hpow_pos (le_mul_of_one_le_right hpow_pos.le hb1)
end Pseudometric

section BorelMetric
variable {b : ℕ} {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  {T : MultiscaleBallTree b E}
/-- For a nested tree in a Borel metric space, $\mathcal{H}^1(K_T) \le 2 r_0$. -/
theorem hausdorffMeasure_one_limitSet_le (hT : T.IsNested) :
    μH[1] T.limitSet ≤ ENNReal.ofReal (2 * T.r0) := by
  let r : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (2 * T.scaleRadius k)
  have hr : Tendsto r atTop (𝓝 0) :=
    ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal (by simpa using hT.tendsto_scaleRadius.const_mul 2)
  have hed : ∀ k : ℕ, ∀ w : Fin k → Fin b, Metric.ediam (T.piece k w) ≤ r k :=
    fun k w ↦ Metric.ediam_closedBall_le (T.center k w) (T.scaleRadius k)
  have hlim := Measure.hausdorffMeasure_le_liminf_sum 1 T.limitSet r hr (fun k w ↦ T.piece k w)
    (Eventually.of_forall hed) (Eventually.of_forall T.limitSet_subset_levelUnion)
  have hsum_le : ∀ k : ℕ,
      (∑ w : Fin k → Fin b, Metric.ediam (T.piece k w) ^ (1 : ℝ)) ≤ ENNReal.ofReal (2 * T.r0) :=
    fun k ↦ by
      have hb_pos : (0 : ℝ) < b := by exact_mod_cast (Nat.zero_lt_two.trans_le hT.1)
      have hbk_ne : (b : ℝ) ^ k ≠ 0 := (pow_pos hb_pos k).ne'
      calc ∑ w : Fin k → Fin b, Metric.ediam (T.piece k w) ^ (1 : ℝ)
          ≤ ∑ _w : Fin k → Fin b, r k :=
            Finset.sum_le_sum fun w _ ↦ by rw [ENNReal.rpow_one]; exact hed k w
        _ = ENNReal.ofReal ((b : ℝ) ^ k * (2 * T.scaleRadius k)) := by
            dsimp only [r]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_pow, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow hb_pos.le]
            rw [← ENNReal.ofReal_mul (pow_nonneg hb_pos.le k)]
        _ = ENNReal.ofReal (2 * T.r0) := by congr 1; rw [scaleRadius_def]; field_simp
  exact hlim.trans ((Filter.liminf_le_liminf (Eventually.of_forall hsum_le)).trans_eq
    (liminf_const (ENNReal.ofReal (2 * T.r0))))

/-- For a nested tree in a Borel metric space, $\mathcal{H}^1(K_T) < \infty$. -/
theorem hausdorffMeasure_one_limitSet_lt_top (hT : T.IsNested) : μH[1] T.limitSet < ⊤ :=
  (T.hausdorffMeasure_one_limitSet_le hT).trans_lt ENNReal.ofReal_lt_top
end BorelMetric
/-- Symbolic coding map sending $\alpha$ to the limit of prefix centers
$c_{k, \alpha\upharpoonright k}$. -/
noncomputable def codingMap {b : ℕ} {E : Type*} [TopologicalSpace E]
    (T : MultiscaleBallTree b E) (α : ℕ → Fin b) : E :=
  @limUnder E _ ℕ ⟨T.center 0 Fin.elim0⟩ atTop fun k ↦ T.center k (fun j : Fin k ↦ α j)

lemma codingMap_def {b : ℕ} {E : Type*} [TopologicalSpace E] (T : MultiscaleBallTree b E)
    (α : ℕ → Fin b) : T.codingMap α =
      @limUnder E _ ℕ ⟨T.center 0 Fin.elim0⟩ atTop fun k ↦ T.center k (fun j : Fin k ↦ α j) := rfl

section CompleteMetric
variable {b : ℕ} {E : Type*} [MetricSpace E] [CompleteSpace E] {T : MultiscaleBallTree b E}

/-- For a nested tree in a complete metric space, the prefix centers converge to `T.codingMap α`. -/
theorem tendsto_center_codingMap (hT : T.IsNested) (α : ℕ → Fin b) :
    Tendsto (fun k ↦ T.center k (fun j : Fin k ↦ α j)) atTop (𝓝 (T.codingMap α)) := by
  have hcauchy : CauchySeq fun k ↦ T.center k (fun j : Fin k ↦ α j) := by
    refine cauchySeq_of_le_tendsto_0 (fun k ↦ 2 * T.scaleRadius k) (fun n m N hNn hNm ↦ ?_)
      (by simpa using hT.tendsto_scaleRadius.const_mul 2)
    have hn := mem_piece_iff.mp (antitone_piece_prefix hT α hNn
      (Metric.mem_closedBall_self (hT.scaleRadius_pos n).le))
    have hm := mem_piece_iff.mp (antitone_piece_prefix hT α hNm
      (Metric.mem_closedBall_self (hT.scaleRadius_pos m).le))
    have htri := dist_triangle (T.center n (fun j ↦ α j)) (T.center N (fun j ↦ α j))
      (T.center m (fun j ↦ α j))
    rw [dist_comm (T.center N _) (T.center m _)] at htri; linarith
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  let _ : Nonempty E := ⟨T.center 0 Fin.elim0⟩; rw [codingMap_def, hx.limUnder_eq]; exact hx

/-- For every depth $k$, `T.codingMap α` lies in the prefix piece at $\alpha\upharpoonright k$. -/
theorem codingMap_mem_piece (hT : T.IsNested) (α : ℕ → Fin b) (k : ℕ) :
    T.codingMap α ∈ T.piece k (fun j : Fin k ↦ α j) := by
  refine (T.isClosed_piece k _).mem_of_tendsto (T.tendsto_center_codingMap hT α) ?_
  filter_upwards [eventually_ge_atTop k] with m hm
  exact antitone_piece_prefix hT α hm (Metric.mem_closedBall_self (hT.scaleRadius_pos m).le)

/-- For a nested tree, `T.codingMap α` lies in the limit set $K_T$. -/
theorem codingMap_mem_limitSet (hT : T.IsNested) (α : ℕ → Fin b) : T.codingMap α ∈ T.limitSet :=
  mem_limitSet_iff.mpr fun k ↦ mem_levelUnion_iff.mpr ⟨fun j ↦ α j, T.codingMap_mem_piece hT α k⟩

/-- For a nested tree, the symbolic coding map $\Phi_T$ is continuous. -/
theorem continuous_codingMap (hT : T.IsNested) : Continuous T.codingMap := by
  rw [continuous_iff_continuousAt]; intro α; rw [Metric.continuousAt_iff']; intro ε hε
  have htend : Tendsto (fun k ↦ 2 * T.scaleRadius k) atTop (𝓝 0) := by
    simpa using hT.tendsto_scaleRadius.const_mul 2
  obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  have hopen : IsOpen {β : ℕ → Fin b | ∀ j : Fin k, β j = α j} := by
    have heq : {β : ℕ → Fin b | ∀ j : Fin k, β j = α j} =
        ⋂ j : Fin k, (fun β : ℕ → Fin b ↦ β j) ⁻¹' {α j} := by ext β; simp
    exact heq ▸ isOpen_iInter_of_finite fun _ ↦ (isOpen_discrete _).preimage (continuous_apply _)
  filter_upwards [hopen.mem_nhds (fun _ ↦ rfl)] with β hβ
  have hβp := mem_piece_iff.mp (funext hβ ▸ T.codingMap_mem_piece hT β k)
  have hαp := mem_piece_iff.mp (T.codingMap_mem_piece hT α k)
  have htri := dist_triangle (T.codingMap β) (T.center k (fun j ↦ α j)) (T.codingMap α)
  rw [dist_comm (T.center k _) (T.codingMap α)] at htri; linarith

/-- For a nested tree in a complete metric space, `Set.range T.codingMap = T.limitSet`. -/
theorem range_codingMap (hT : T.IsNested) : Set.range T.codingMap = T.limitSet := by
  refine Subset.antisymm (range_subset_iff.mpr (T.codingMap_mem_limitSet hT)) fun x hx ↦ ?_
  let i₀ : Fin b := ⟨0, Nat.zero_lt_two.trans_le hT.1⟩
  let C : ℕ → Set (ℕ → Fin b) := fun k ↦
    (fun α : ℕ → Fin b ↦ fun j : Fin k ↦ α j) ⁻¹' {w : Fin k → Fin b | x ∈ T.piece k w}
  have hC_closed : ∀ k : ℕ, IsClosed (C k) := fun k ↦
    (isClosed_discrete _).preimage (continuous_pi fun j : Fin k ↦ continuous_apply (j : ℕ))
  have hC_ne : ∀ k : ℕ, (C k).Nonempty := fun k ↦ by
    obtain ⟨w, hw⟩ := mem_levelUnion_iff.mp (mem_limitSet_iff.mp hx k)
    refine ⟨fun n ↦ if hn : n < k then w ⟨n, hn⟩ else i₀, ?_⟩
    have hpre : (fun j : Fin k ↦ if hn : (j : ℕ) < k then w ⟨j, hn⟩ else i₀) = w := by
      ext j; simp [j.isLt]
    simpa [C, hpre] using hw
  obtain ⟨α, hα⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    (fun k α h ↦ antitone_piece_prefix hT α (Nat.le_succ k) h) hC_ne (hC_closed 0).isCompact
    hC_closed
  refine ⟨α, dist_eq_zero.mp (le_antisymm ?_ dist_nonneg)⟩
  refine ge_of_tendsto (by simpa using hT.tendsto_scaleRadius.const_mul 2)
    (Eventually.of_forall fun k ↦ ?_)
  have hx_k := mem_piece_iff.mp (mem_iInter.mp hα k)
  have hα_k := mem_piece_iff.mp (T.codingMap_mem_piece hT α k)
  have htri := dist_triangle (T.codingMap α) (T.center k (fun j ↦ α j)) x
  rw [dist_comm (T.center k _) x] at htri; linarith

/-- Restricting the codomain of `T.codingMap` to `T.limitSet` yields a surjection onto $K_T$. -/
theorem surjective_codingMap (hT : T.IsNested) :
    Function.Surjective (Set.codRestrict T.codingMap T.limitSet (T.codingMap_mem_limitSet hT)) := by
  rintro ⟨x, hx⟩; obtain ⟨α, rfl⟩ := T.range_codingMap hT ▸ hx; exact ⟨α, rfl⟩

/-- For a nested tree in a complete metric space, the limit set $K_T$ is compact. -/
theorem isCompact_limitSet (hT : T.IsNested) : IsCompact T.limitSet :=
  T.range_codingMap hT ▸ isCompact_range (T.continuous_codingMap hT)

/-- For an annular-separated tree in a complete metric space, `T.codingMap` is injective. -/
theorem injective_codingMap (hT : T.IsAnnularSeparated) : Function.Injective T.codingMap := by
  intro α₁ α₂ heq; by_contra hne; obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  have hd := T.le_dist_of_mem_piece_of_ne hT
    (fun hw ↦ hk (by simpa using congr_fun hw (Fin.last k)))
    (T.codingMap_mem_piece hT.isNested α₁ (k + 1)) (T.codingMap_mem_piece hT.isNested α₂ (k + 1))
  rw [heq, dist_self] at hd
  have hb : (0 : ℝ) < b := by exact_mod_cast (Nat.zero_lt_two.trans_le hT.1.1)
  linarith [div_pos hT.gap_pos (pow_pos hb (k + 1))]

/-- Symbolic coding homeomorphism from `ℕ → Fin b` onto `T.limitSet`. -/
noncomputable def codingHomeomorph (hT : T.IsAnnularSeparated) : (ℕ → Fin b) ≃ₜ T.limitSet :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
    (Set.codRestrict T.codingMap T.limitSet (T.codingMap_mem_limitSet hT.isNested))
    ⟨fun _ _ h ↦ T.injective_codingMap hT (congr_arg Subtype.val h),
      T.surjective_codingMap hT.isNested⟩) ((T.continuous_codingMap hT.isNested).subtype_mk _)

lemma codingHomeomorph_def (hT : T.IsAnnularSeparated) :
    T.codingHomeomorph hT = Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
      (Set.codRestrict T.codingMap T.limitSet (T.codingMap_mem_limitSet hT.isNested))
      ⟨fun _ _ h ↦ T.injective_codingMap hT (congr_arg Subtype.val h),
        T.surjective_codingMap hT.isNested⟩)
      ((T.continuous_codingMap hT.isNested).subtype_mk _) := rfl

@[simp, grind =] theorem coe_codingHomeomorph_apply (hT : T.IsAnnularSeparated) (α : ℕ → Fin b) :
    (T.codingHomeomorph hT α : E) = T.codingMap α := rfl

@[simp, grind =] theorem codingHomeomorph_symm_apply_codingMap (hT : T.IsAnnularSeparated)
    (α : ℕ → Fin b) :
    (T.codingHomeomorph hT).symm ⟨T.codingMap α, T.codingMap_mem_limitSet hT.isNested α⟩ = α :=
  (T.codingHomeomorph hT).symm_apply_apply α

@[simp] theorem codingMap_codingHomeomorph_symm (hT : T.IsAnnularSeparated) (x : T.limitSet) :
    T.codingMap ((T.codingHomeomorph hT).symm x) = x :=
  congr_arg Subtype.val ((T.codingHomeomorph hT).apply_symm_apply x)

/-- For an annular-separated tree, `T.limitSet` contains at least two distinct points. -/
theorem nontrivial_limitSet (hT : T.IsAnnularSeparated) : T.limitSet.Nontrivial := by
  have hb := hT.1.1
  let α₀ : ℕ → Fin b := fun _ ↦ ⟨0, by omega⟩; let α₁ : ℕ → Fin b := fun _ ↦ ⟨1, by omega⟩
  have hne : α₀ ≠ α₁ := fun h ↦ by simpa [α₀, α₁, Fin.ext_iff] using congr_fun h 0
  exact ⟨T.codingMap α₀, T.codingMap_mem_limitSet hT.isNested α₀,
    T.codingMap α₁, T.codingMap_mem_limitSet hT.isNested α₁,
    fun heq ↦ hne (T.injective_codingMap hT heq)⟩

/-- If $\mathrm{ediam}(A) < \gamma / b^k$ and $\alpha_0 \in \Phi_T^{-1}(A)$, then $\Phi_T^{-1}(A)$
lies in the depth-$k$ cylinder at $\alpha_0$. -/
theorem preimage_codingMap_subset_cylinder_of_ediam_lt (hT : T.IsAnnularSeparated)
    {A : Set E} {k : ℕ} (hdiam : Metric.ediam A < ENNReal.ofReal (T.gap / (b : ℝ) ^ k))
    {α₀ : ℕ → Fin b} (hα₀ : α₀ ∈ T.codingMap ⁻¹' A) :
    T.codingMap ⁻¹' A ⊆ {β : ℕ → Fin b | ∀ j : Fin k, β j = α₀ j} := by
  intro β hβ j; by_contra hj
  have hd := T.le_dist_of_mem_piece_of_ne hT (fun hw ↦ hj (congr_fun hw j))
    (T.codingMap_mem_piece hT.isNested β k) (T.codingMap_mem_piece hT.isNested α₀ k)
  exact not_lt_of_ge ((ENNReal.ofReal_le_ofReal hd).trans
    (edist_dist (T.codingMap β) (T.codingMap α₀) ▸ Metric.edist_le_ediam_of_mem hβ hα₀)) hdiam

/-- If $A$ is bounded with $\mathrm{diam}(A) < \gamma / b^k$ and $\alpha_0 \in \Phi_T^{-1}(A)$, then
$\Phi_T^{-1}(A)$ lies in the depth-$k$ cylinder at $\alpha_0$. -/
theorem preimage_codingMap_subset_cylinder_of_diam_lt (hT : T.IsAnnularSeparated)
    {A : Set E} (hbdd : Bornology.IsBounded A) {k : ℕ} (hdiam : Metric.diam A < T.gap / (b : ℝ) ^ k)
    {α₀ : ℕ → Fin b} (hα₀ : α₀ ∈ T.codingMap ⁻¹' A) :
    T.codingMap ⁻¹' A ⊆ {β : ℕ → Fin b | ∀ j : Fin k, β j = α₀ j} := by
  intro β hβ j; by_contra hj
  have hd := T.le_dist_of_mem_piece_of_ne hT (fun hw ↦ hj (congr_fun hw j))
    (T.codingMap_mem_piece hT.isNested β k) (T.codingMap_mem_piece hT.isNested α₀ k)
  exact not_lt_of_ge (hd.trans (Metric.dist_le_diam_of_mem hbdd hβ hα₀)) hdiam
end CompleteMetric

section CantorMeasure
/-- Infinite product $\nu_b$ of uniform probability measures on $\{0, \dots, b - 1\}$. -/
noncomputable def cantorUniformMeasure (b : ℕ) : Measure (ℕ → Fin b) :=
  Measure.infinitePi fun _ ↦ Measure.uniformOfFinset (Finset.univ : Finset (Fin b))

lemma cantorUniformMeasure_def (b : ℕ) : cantorUniformMeasure b =
    Measure.infinitePi fun _ ↦ Measure.uniformOfFinset (Finset.univ : Finset (Fin b)) := rfl

/-- For $b \neq 0$, `cantorUniformMeasure b` is a probability measure on `ℕ → Fin b`. -/
theorem isProbabilityMeasure_cantorUniformMeasure (b : ℕ) [NeZero b] :
    IsProbabilityMeasure (cantorUniformMeasure b) := by
  refine ⟨?_⟩
  have huniv : (univ : Set (ℕ → Fin b)) = ((∅ : Finset ℕ) : Set ℕ).pi fun _ ↦ univ := by simp
  rw [cantorUniformMeasure_def, huniv, Measure.infinitePi_pi _ (by simp)]
  simp

/-- Every depth-$k$ cylinder in `ℕ → Fin b` has `cantorUniformMeasure b` equal to $b^{-k}$. -/
theorem cantorUniformMeasure_cylinder (b : ℕ) [NeZero b] (k : ℕ) (α₀ : ℕ → Fin b) :
    cantorUniformMeasure b {β : ℕ → Fin b | ∀ j : Fin k, β j = α₀ j} = ((b : ℝ≥0∞) ^ k)⁻¹ := by
  have hset : {β : ℕ → Fin b | ∀ j : Fin k, β j = α₀ j} =
      (Finset.range k : Set ℕ).pi (fun m ↦ {α₀ m}) := by
    ext β; simp only [Set.mem_pi, Finset.mem_coe, Finset.mem_range, Set.mem_singleton_iff]
    exact ⟨fun h m hm ↦ h ⟨m, hm⟩, fun h j ↦ h j.1 j.2⟩
  rw [cantorUniformMeasure_def, hset, Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.singleton _)]
  simp [ENNReal.inv_pow]

/-- Pushforward Cantor measure $\mu_T := (\Phi_T)_\# \nu_b$ on $E$. -/
noncomputable def frostmanMeasure {b : ℕ} {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (T : MultiscaleBallTree b E) : Measure E := (cantorUniformMeasure b).map T.codingMap

lemma frostmanMeasure_def {b : ℕ} {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (T : MultiscaleBallTree b E) : T.frostmanMeasure = (cantorUniformMeasure b).map T.codingMap :=
  rfl
end CantorMeasure

section BorelCompleteMetric
variable {b : ℕ} {E : Type*} [MetricSpace E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  {T : MultiscaleBallTree b E}
/-- For a nested tree, `T.frostmanMeasure` is a Borel probability measure on $E$. -/
theorem isProbabilityMeasure_frostmanMeasure (hT : T.IsNested) :
    IsProbabilityMeasure T.frostmanMeasure := by
  have _ : NeZero b := hT.neZero; refine ⟨?_⟩
  rw [frostmanMeasure_def, Measure.map_apply (T.continuous_codingMap hT).measurable .univ,
    preimage_univ, (isProbabilityMeasure_cantorUniformMeasure b).measure_univ]

/-- `T.frostmanMeasure` assigns total mass $1$ to `T.limitSet`. -/
theorem frostmanMeasure_limitSet (hT : T.IsNested) : T.frostmanMeasure T.limitSet = 1 := by
  have _ : NeZero b := hT.neZero
  have hpre : T.codingMap ⁻¹' T.limitSet = univ := eq_univ_of_forall (T.codingMap_mem_limitSet hT)
  rw [frostmanMeasure_def,
    Measure.map_apply (T.continuous_codingMap hT).measurable T.isClosed_limitSet.measurableSet,
    hpre, (isProbabilityMeasure_cantorUniformMeasure b).measure_univ]

/-- `T.frostmanMeasure` vanishes outside `T.limitSet`. -/
theorem frostmanMeasure_compl_limitSet (hT : T.IsNested) : T.frostmanMeasure T.limitSetᶜ = 0 := by
  have hpre : T.codingMap ⁻¹' T.limitSetᶜ = ∅ :=
    eq_empty_of_forall_notMem fun α (hα : T.codingMap α ∉ T.limitSet) ↦
      hα (T.codingMap_mem_limitSet hT α)
  rw [frostmanMeasure_def, Measure.map_apply (T.continuous_codingMap hT).measurable
    T.isClosed_limitSet.measurableSet.compl, hpre, measure_empty]

/-- **Center-independent $1$-Frostman ball bound**: $\mu_T(B(z, \rho)) \le C_T \rho$ for all $z$
and $\rho > 0$. -/
theorem frostmanMeasure_ball_le (hT : T.IsAnnularSeparated) (z : E) {ρ : ℝ} (hρ : 0 < ρ) :
    T.frostmanMeasure (Metric.ball z ρ) ≤ ENNReal.ofReal (T.frostmanConstant * ρ) := by
  have _ : NeZero b := hT.isNested.neZero; have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hT.1.1
  have hb1 : (1 : ℝ) < b := lt_of_lt_of_le one_lt_two hb2
  have hb0 : (0 : ℝ) < b := zero_lt_one.trans hb1
  by_cases hbig : T.gap / 2 ≤ ρ
  · have hprob := T.isProbabilityMeasure_frostmanMeasure hT.isNested; have hgap := hT.gap_pos
    have h1 : (1 : ℝ) ≤ (2 * (b : ℝ) / T.gap) * ρ := calc
      (1 : ℝ) = (2 / T.gap) * (T.gap / 2) := by field_simp
      _ ≤ (2 * (b : ℝ) / T.gap) * ρ := mul_le_mul
        (div_le_div_of_nonneg_right (by linarith) hgap.le) hbig (by positivity) (by positivity)
    calc T.frostmanMeasure (Metric.ball z ρ)
        ≤ T.frostmanMeasure univ := measure_mono (subset_univ _)
      _ = ENNReal.ofReal 1 := by rw [hprob.measure_univ, ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal (T.frostmanConstant * ρ) :=
        ENNReal.ofReal_le_ofReal (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hρ.le))
  · push Not at hbig
    rw [frostmanMeasure_def, Measure.map_apply (T.continuous_codingMap hT.isNested).measurable
      Metric.isOpen_ball.measurableSet]
    rcases (T.codingMap ⁻¹' Metric.ball z ρ).eq_empty_or_nonempty with hemp | ⟨α₀, hα₀⟩
    · simp [hemp]
    classical
    have htend : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (b : ℝ) ^ m) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hb1)
    have hex : ∃ m : ℕ, 1 / (b : ℝ) ^ m ≤ 2 * ρ / T.gap :=
      (htend.eventually (ge_mem_nhds (div_pos (by positivity) hT.gap_pos))).exists
    set m : ℕ := Nat.find hex; have hm_spec : 1 / (b : ℝ) ^ m ≤ 2 * ρ / T.gap := Nat.find_spec hex
    have hm_ne : m ≠ 0 := fun hm0 ↦ by
      rw [hm0, pow_zero, div_one] at hm_spec
      linarith [(div_lt_one hT.gap_pos).mpr (by linarith : 2 * ρ < T.gap)]
    set k : ℕ := m - 1; have hkm : k + 1 = m := Nat.sub_add_cancel (Nat.pos_of_ne_zero hm_ne)
    have hk_lt : 2 * ρ / T.gap < 1 / (b : ℝ) ^ k := not_le.mp (Nat.find_min hex (by omega))
    have hpow_pos : (0 : ℝ) < (b : ℝ) ^ k := pow_pos hb0 k
    have h2ρ_lt : 2 * ρ < T.gap / (b : ℝ) ^ k := (lt_div_iff₀ hpow_pos).mpr
      (((div_lt_div_iff₀ hT.gap_pos hpow_pos).mp hk_lt).trans_eq (one_mul T.gap))
    have hediam := ((Metric.ediam_mono Metric.ball_subset_closedBall).trans
      (Metric.ediam_closedBall_le z ρ)).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (div_pos hT.gap_pos hpow_pos)).mpr h2ρ_lt)
    have hsub := T.preimage_codingMap_subset_cylinder_of_ediam_lt hT hediam hα₀
    have hbk_eq : ((b : ℝ≥0∞) ^ k)⁻¹ = ENNReal.ofReal (1 / (b : ℝ) ^ k) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos hpow_pos, ENNReal.ofReal_pow hb0.le,
        ENNReal.ofReal_natCast]
    have hreal_le : 1 / (b : ℝ) ^ k ≤ T.frostmanConstant * ρ := by
      rw [← hkm, pow_succ] at hm_spec; have hmul := mul_le_mul_of_nonneg_left hm_spec hb0.le
      have hlhs : (b : ℝ) * (1 / ((b : ℝ) ^ k * (b : ℝ))) = 1 / (b : ℝ) ^ k := by field_simp
      have hrhs : (b : ℝ) * (2 * ρ / T.gap) = (2 * (b : ℝ) / T.gap) * ρ := by ring
      exact (by linarith : 1 / (b : ℝ) ^ k ≤ (2 * (b : ℝ) / T.gap) * ρ).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hρ.le)
    exact (measure_mono hsub).trans (((cantorUniformMeasure_cylinder b k α₀).trans hbk_eq).trans_le
      (ENNReal.ofReal_le_ofReal hreal_le))

/-- Restricted $1$-Frostman bound on `T.limitSet ∩ Metric.ball z ρ`. -/
theorem frostmanMeasure_inter_limitSet_ball_le (hT : T.IsAnnularSeparated) (z : E) {ρ : ℝ}
    (hρ : 0 < ρ) :
    T.frostmanMeasure (T.limitSet ∩ Metric.ball z ρ) ≤ ENNReal.ofReal (T.frostmanConstant * ρ) :=
  (measure_mono inter_subset_right).trans (T.frostmanMeasure_ball_le hT z hρ)

/-- Restricted $1$-Frostman bound on `Metric.ball z ρ ∩ T.limitSet`. -/
theorem frostmanMeasure_ball_inter_limitSet_le (hT : T.IsAnnularSeparated) (z : E) {ρ : ℝ}
    (hρ : 0 < ρ) :
    T.frostmanMeasure (Metric.ball z ρ ∩ T.limitSet) ≤ ENNReal.ofReal (T.frostmanConstant * ρ) :=
  (measure_mono inter_subset_left).trans (T.frostmanMeasure_ball_le hT z hρ)

/-- Quantitative Hausdorff lower bound $\mathcal{H}^1(K_T) \ge C_T^{-1}$ for an annular-separated
tree in a complete Borel metric space. -/
theorem inv_frostmanConstant_le_hausdorffMeasure_one_limitSet (hT : T.IsAnnularSeparated) :
    (ENNReal.ofReal T.frostmanConstant)⁻¹ ≤ μH[1] T.limitSet := by
  let c : ℝ≥0∞ := ENNReal.ofReal T.frostmanConstant
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr T.frostmanConstant_pos).ne'
  have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hle : c⁻¹ • T.frostmanMeasure ≤ μH[1] := by
    refine Measure.le_hausdorffMeasure 1 (c⁻¹ • T.frostmanMeasure) 1 zero_lt_one fun s hs ↦ ?_
    rw [ENNReal.rpow_one, smul_apply, smul_eq_mul]
    rcases s.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
    · simp
    set d : ℝ := (Metric.ediam s).toReal
    have hofReal_d : ENNReal.ofReal d = Metric.ediam s :=
      ENNReal.ofReal_toReal (hs.trans_lt ENNReal.one_lt_top).ne
    have hbound : ∀ m : ℕ,
        c⁻¹ * T.frostmanMeasure s ≤ ENNReal.ofReal (d + 1 / ((m : ℝ) + 1)) := fun m ↦ by
      have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := Nat.one_div_pos_of_nat
      set ρ : ℝ := d + 1 / ((m : ℝ) + 1)
      have hρ_pos : 0 < ρ := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hm_pos
      have hs_sub : s ⊆ Metric.ball z ρ := fun y hy ↦
        Metric.mem_ball.mpr (edist_lt_ofReal.mp ((Metric.edist_le_ediam_of_mem hy hz).trans_lt
          (hofReal_d ▸ (ENNReal.ofReal_lt_ofReal_iff hρ_pos).mpr (lt_add_of_pos_right d hm_pos))))
      calc c⁻¹ * T.frostmanMeasure s
          ≤ c⁻¹ * ENNReal.ofReal (T.frostmanConstant * ρ) :=
            mul_le_mul_right ((measure_mono hs_sub).trans (T.frostmanMeasure_ball_le hT z hρ_pos)) _
        _ = ENNReal.ofReal ρ := by
            rw [ENNReal.ofReal_mul T.frostmanConstant_pos.le, ENNReal.inv_mul_cancel_left hc0 hctop]
    have htend0 : Tendsto (fun m : ℕ ↦ d + 1 / ((m : ℝ) + 1)) atTop (𝓝 d) := by
      simpa using
        (tendsto_const_nhds (x := d)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact ge_of_tendsto (hofReal_d ▸ ENNReal.tendsto_ofReal htend0) (Eventually.of_forall hbound)
  simpa [smul_apply, smul_eq_mul, T.frostmanMeasure_limitSet hT.isNested] using hle T.limitSet

/-- For an annular-separated tree in a complete Borel metric space, $\mathcal{H}^1(K_T) > 0$. -/
theorem hausdorffMeasure_one_limitSet_pos (hT : T.IsAnnularSeparated) : 0 < μH[1] T.limitSet :=
  (ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top).trans_le
    (T.inv_frostmanConstant_le_hausdorffMeasure_one_limitSet hT)
end BorelCompleteMetric

section PureUnrectifiability
/-- **Spherical-shell avoidance**: in a real normed space, if $p \in K_T$ lies strictly outside
$P_{k, w}$ ($\|p - c_{k, w}\| > r_k$), then $\|p - c_{k, w}\| \ge r_k + \gamma / b^k$. -/
theorem scaleRadius_add_le_norm_sub_center_of_mem_limitSet
    {b : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : MultiscaleBallTree b E} (hT : T.IsAnnularSeparated) {p : E} (hp : p ∈ T.limitSet)
    {k : ℕ} {w : Fin k → Fin b} (hout : T.scaleRadius k < ‖p - T.center k w‖) :
    T.scaleRadius k + T.gap / (b : ℝ) ^ k ≤ ‖p - T.center k w‖ := by
  obtain ⟨w', hw'⟩ := mem_levelUnion_iff.mp (mem_limitSet_iff.mp hp k)
  have hw_ne : w' ≠ w := fun heq ↦
    not_lt_of_ge (by rwa [heq, mem_piece_iff, dist_eq_norm] at hw') hout
  set u : E := p - T.center k w; have hr_pos : 0 < T.scaleRadius k := hT.isNested.scaleRadius_pos k
  have hu_pos : 0 < ‖u‖ := hr_pos.trans hout
  let q : E := T.center k w + (T.scaleRadius k / ‖u‖) • u
  have hq_mem : q ∈ T.piece k w := by
    rw [mem_piece_iff, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hr_pos hu_pos), div_mul_cancel₀ _ hu_pos.ne']
  have hsub : p - q = (1 - T.scaleRadius k / ‖u‖) • u := by
    dsimp [q, u]; rw [sub_smul, one_smul]; abel
  have hpq : dist p q = ‖u‖ - T.scaleRadius k := by
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr ((div_lt_one hu_pos).mpr hout)), sub_mul, one_mul,
      div_mul_cancel₀ _ hu_pos.ne']
  linarith [T.le_dist_of_mem_piece_of_ne hT hw_ne hw' hq_mem]

private lemma exists_closed_linearApprox_pos_volume
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {F : Set E} (hF : IsClosed F)
    {K : ℝ≥0} {g : ℝ → E} (hg : LipschitzWith K g) (hpos : 0 < μH[1] (F ∩ Set.range g))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Set ℝ) (v₀ : E), MeasurableSet S ∧ S ⊆ g ⁻¹' F ∧ 0 < volume S ∧ v₀ ≠ 0 ∧
      ∀ x ∈ S, ∀ y ∈ S, ‖g x - g y - (x - y) • v₀‖ ≤ ε * ‖v₀‖ * |x - y| := by
  have hP_closed : IsClosed (g ⁻¹' F) := hF.preimage hg.continuous
  have hcont_g : Continuous g := hg.continuous
  let P_reg : Set ℝ := {t : ℝ | g t ∈ F ∧ DifferentiableAt ℝ g t ∧ deriv g t ≠ 0}
  have hPreg_pos : 0 < volume P_reg :=
    MeasureTheory.volume_preimage_differentiableAt_deriv_ne_zero_pos hg hpos
  let f' : ℝ → ℝ →L[ℝ] E := fun t ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv g t)
  classical
  let rad_fn : (ℝ →L[ℝ] E) → ℝ≥0 := fun A ↦ if A 1 = 0 then 1 else Real.toNNReal ε * ‖A 1‖₊
  have hrad_ne : ∀ A : ℝ →L[ℝ] E, rad_fn A ≠ 0 := fun A ↦ by
    change (if A 1 = 0 then (1 : ℝ≥0) else Real.toNNReal ε * ‖A 1‖₊) ≠ 0
    split_ifs with hA
    · exact one_ne_zero
    · exact mul_ne_zero (Real.toNNReal_pos.mpr hε).ne' (nnNorm_ne_zero_iff.mpr hA)
  obtain ⟨t_part, A_lin, -, -, hPreg_cov, hap, hval⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt g P_reg f'
      (fun t ht ↦ ht.2.1.hasDerivAt.hasFDerivAt.hasFDerivWithinAt) rad_fn hrad_ne
  obtain ⟨n, hn_pos⟩ := MeasureTheory.exists_measure_pos_of_not_measure_iUnion_null
    (fun h0 ↦ hPreg_pos.ne' (measure_mono_null
      (inter_iUnion _ _ ▸ subset_inter Subset.rfl hPreg_cov) h0))
  obtain ⟨y₀, hy₀, hAn⟩ := hval (nonempty_of_measure_ne_zero hPreg_pos.ne') n
  set v₀ : E := deriv g y₀; have hv₀_ne : v₀ ≠ 0 := hy₀.2.2
  have hA1 : A_lin n 1 = v₀ := by simp [hAn, f', v₀]
  set S₀ : Set ℝ := P_reg ∩ t_part n
  have hlin_S₀ : ∀ x ∈ S₀, ∀ y ∈ S₀, ‖g x - g y - (x - y) • v₀‖ ≤ ε * ‖v₀‖ * |x - y| := by
    intro x hx y hy; have hraw := hap n x hx y hy
    have hite : rad_fn (A_lin n) = Real.toNNReal ε * ‖A_lin n 1‖₊ :=
      ite_eq_right_iff.mpr fun h0 ↦ (hv₀_ne (hA1 ▸ h0)).elim
    have hrad_eq : (rad_fn (A_lin n) : ℝ) = ε * ‖v₀‖ := by
      rw [hite, NNReal.coe_mul, Real.coe_toNNReal ε hε.le, coe_nnNorm, hA1]
    rwa [show A_lin n (x - y) = (x - y) • v₀ by simp [hAn, f', v₀], hrad_eq,
      Real.norm_eq_abs] at hraw
  refine ⟨closure S₀, v₀, isClosed_closure.measurableSet,
    closure_minimal (inter_subset_left.trans fun _ ht ↦ ht.1) hP_closed,
    hn_pos.trans_le (measure_mono subset_closure), hv₀_ne, ?_⟩
  have hstep1 : ∀ y ∈ S₀, ∀ x ∈ closure S₀, ‖g x - g y - (x - y) • v₀‖ ≤ ε * ‖v₀‖ * |x - y| :=
    fun y hy ↦ closure_minimal (fun x hx ↦ hlin_S₀ x hx y hy)
      (isClosed_le (f := fun x ↦ ‖g x - g y - (x - y) • v₀‖)
        (g := fun x ↦ ε * ‖v₀‖ * |x - y|) (by fun_prop) (by fun_prop))
  exact fun x hx ↦ closure_minimal (fun y hy ↦ hstep1 y hy x hx)
    (isClosed_le (f := fun y ↦ ‖g x - g y - (x - y) • v₀‖)
      (g := fun y ↦ ε * ‖v₀‖ * |x - y|) (by fun_prop) (by fun_prop))

private lemma volume_inter_scale_interval_le
    {b : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : MultiscaleBallTree b E} (hT : T.IsAnnularSeparated) {g : ℝ → E}
    {S : Set ℝ} (hS_lim : S ⊆ g ⁻¹' T.limitSet) {v₀ : E} (hv₀_pos : 0 < ‖v₀‖)
    (hlin : ∀ x ∈ S, ∀ y ∈ S,
      ‖g x - g y - (x - y) • v₀‖ ≤ (T.gap / (8 * (2 * T.r0 + T.gap))) * ‖v₀‖ * |x - y|)
    {x₀ : ℝ} (hx₀S : x₀ ∈ S) (k : ℕ) :
    let δ := ((2 * T.r0 + T.gap / 2) / ‖v₀‖) / (b : ℝ) ^ k
    let q := 1 - (T.gap / 8) / (2 * T.r0 + T.gap / 2)
    volume (S ∩ Icc x₀ (x₀ + δ)) ≤ ENNReal.ofReal (q * δ) := by
  intro δ q
  have hr0_pos : 0 < T.r0 := hT.1.2.1; have hgap_pos : 0 < T.gap := hT.gap_pos
  set ε : ℝ := T.gap / (8 * (2 * T.r0 + T.gap)); have hε_pos : 0 < ε := by positivity
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (Nat.zero_lt_two.trans_le hT.1.1)
  have hpow_pos : 0 < (b : ℝ) ^ k := pow_pos hb0 k
  set η : ℝ := T.gap / (b : ℝ) ^ k; set rk : ℝ := T.scaleRadius k; set L : ℝ := η / (8 * ‖v₀‖)
  have hL_pos : 0 < L := by positivity
  have hδ_pos : 0 < δ := by positivity
  have hδ_v₀ : δ * ‖v₀‖ = 2 * rk + η / 2 := by dsimp [δ, rk, η]; rw [scaleRadius_def]; field_simp
  have h4L_lt_δ : 4 * L < δ := lt_of_mul_lt_mul_right
    (by have : 4 * L * ‖v₀‖ = η / 2 := by dsimp [L]; field_simp; ring
        linarith [hT.isNested.scaleRadius_pos k]) hv₀_pos.le
  obtain ⟨w, hw_x₀⟩ := mem_levelUnion_iff.mp (mem_limitSet_iff.mp (hS_lim hx₀S) k)
  rw [mem_piece_iff, dist_eq_norm] at hw_x₀
  let φ : ℝ → ℝ := fun u ↦ ‖g x₀ + u • v₀ - T.center k w‖
  have hφ_cont : ContinuousOn φ (Icc 0 δ) := by fun_prop
  have hφ0 : φ 0 ≤ rk + η / 2 := by
    simp only [φ, zero_smul, add_zero]; linarith [div_pos hgap_pos hpow_pos]
  have hφδ : rk + η / 2 ≤ φ δ := by
    have h := norm_sub_norm_le (δ • v₀) (T.center k w - g x₀)
    rw [show δ • v₀ - (T.center k w - g x₀) = g x₀ + δ • v₀ - T.center k w by abel,
      norm_sub_rev (T.center k w) (g x₀), norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos,
      hδ_v₀] at h
    dsimp [φ]; linarith
  obtain ⟨u_star, hu_mem, hu_eq⟩ := intermediate_value_Icc hδ_pos.le hφ_cont ⟨hφ0, hφδ⟩
  set a_J : ℝ := max x₀ (x₀ + u_star - L); set b_J : ℝ := min (x₀ + δ) (x₀ + u_star + L)
  have ha_le_b : a_J ≤ b_J := by
    simp only [a_J, b_J, max_le_iff, le_min_iff]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [hu_mem.1, hu_mem.2]
  have hL_le_len : L ≤ b_J - a_J := by
    dsimp only [a_J, b_J]
    rcases le_total x₀ (x₀ + u_star - L) with ha | ha <;>
      rcases le_total (x₀ + δ) (x₀ + u_star + L) with hb | hb
    · rw [max_eq_right ha, min_eq_left hb]; linarith [hu_mem.2]
    · rw [max_eq_right ha, min_eq_right hb]; linarith
    · rw [max_eq_left ha, min_eq_left hb]; linarith
    · rw [max_eq_left ha, min_eq_right hb]; linarith [hu_mem.1]
  set J : Set ℝ := Icc a_J b_J
  have hJ_sub : J ⊆ Icc x₀ (x₀ + δ) := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hJ_disj : Disjoint S J := by
    rw [disjoint_left]; intro x hxS hxJ; have hx_Icc : x ∈ Icc x₀ (x₀ + δ) := hJ_sub hxJ
    have hu_close : |(x - x₀) - u_star| ≤ L := abs_le.mpr
      ⟨by linarith [(le_max_right x₀ (x₀ + u_star - L)).trans hxJ.1],
       by linarith [hxJ.2.trans (min_le_right (x₀ + δ) (x₀ + u_star + L))]⟩
    have hlin_err : ‖g x - g x₀ - (x - x₀) • v₀‖ < η / 8 := by
      have habs : |x - x₀| ≤ δ := by
        rw [abs_of_nonneg (sub_nonneg.mpr hx_Icc.1)]; linarith [hx_Icc.2]
      have h2 : ε * ‖v₀‖ * |x - x₀| ≤ ε * (δ * ‖v₀‖) := by
        have := mul_le_mul_of_nonneg_left habs (by positivity : 0 ≤ ε * ‖v₀‖); linarith
      have hnum : 2 * rk + η / 2 < (2 * T.r0 + T.gap) / (b : ℝ) ^ k := by
        dsimp only [rk, η]; rw [scaleRadius_def, show 2 * (T.r0 / (b : ℝ) ^ k) +
          T.gap / (b : ℝ) ^ k / 2 = (2 * T.r0 + T.gap / 2) / (b : ℝ) ^ k by ring]
        exact div_lt_div_of_pos_right (by linarith) hpow_pos
      have h3 : ε * (δ * ‖v₀‖) < η / 8 := hδ_v₀ ▸ (mul_lt_mul_of_pos_left hnum hε_pos).trans_eq
        (by dsimp only [ε, η]; field_simp)
      linarith [hlin x hxS x₀ hx₀S]
    have hdir_err : ‖((x - x₀) - u_star) • v₀‖ ≤ η / 8 := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |x - x₀ - u_star| * ‖v₀‖ ≤ L * ‖v₀‖ := mul_le_mul_of_nonneg_right hu_close hv₀_pos.le
        _ = η / 8 := by dsimp only [L]; field_simp
    set A_vec : E := g x₀ + u_star • v₀ - T.center k w
    set E_vec : E := ((x - x₀) - u_star) • v₀ + (g x - g x₀ - (x - x₀) • v₀)
    have hsum : g x - T.center k w = A_vec + E_vec := by dsimp [A_vec, E_vec]; rw [sub_smul]; abel
    have hE_lt : ‖E_vec‖ < η / 4 := (norm_add_le _ _).trans_lt (by linarith : _ < η / 4)
    have hrev := norm_sub_norm_le A_vec (-E_vec)
    have htri := norm_add_le A_vec E_vec
    rw [sub_neg_eq_add, norm_neg, ← hsum, show ‖A_vec‖ = rk + η / 2 from hu_eq] at hrev
    rw [← hsum, show ‖A_vec‖ = rk + η / 2 from hu_eq] at htri
    exact not_lt_of_ge
      (T.scaleRadius_add_le_norm_sub_center_of_mem_limitSet hT (hS_lim hxS) (by linarith))
      (by linarith)
  have hsub_diff : S ∩ Icc x₀ (x₀ + δ) ⊆ Icc x₀ (x₀ + δ) \ J := fun t ⟨htS, htI⟩ ↦
    ⟨htI, disjoint_left.mp hJ_disj htS⟩
  have hδ_sub_L : δ - L = q * δ := by dsimp only [q, δ, L, η]; field_simp
  calc volume (S ∩ Icc x₀ (x₀ + δ))
      ≤ volume (Icc x₀ (x₀ + δ)) - volume J :=
        (measure_mono hsub_diff).trans_eq (measure_sdiff hJ_sub measurableSet_Icc.nullMeasurableSet
          (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
    _ = ENNReal.ofReal (δ - (b_J - a_J)) := by
        rw [Real.volume_Icc, add_sub_cancel_left, Real.volume_Icc,
          ENNReal.ofReal_sub δ (sub_nonneg.mpr ha_le_b)]
    _ ≤ ENNReal.ofReal (q * δ) := hδ_sub_L ▸ ENNReal.ofReal_le_ofReal (by linarith)

/-- In a finite-dimensional real normed Borel space, the limit set $K_T$ of every annular-separated
tree $T$ is purely $1$-unrectifiable. -/
theorem purelyUnrectifiable_one_limitSet
    {b : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {T : MultiscaleBallTree b E}
    (hT : T.IsAnnularSeparated) :
    MeasureTheory.PurelyUnrectifiable 1 T.limitSet := by
  rw [MeasureTheory.purelyUnrectifiable_one_iff]; intro g ⟨K, hg⟩; by_contra hpos_iff
  have hr0_pos : 0 < T.r0 := hT.1.2.1; have hgap_pos : 0 < T.gap := hT.gap_pos
  obtain ⟨S, v₀, hS_meas, hS_sub, hS_pos, hv₀_ne, hlin⟩ :=
    exists_closed_linearApprox_pos_volume T.isClosed_limitSet hg (pos_iff_ne_zero.mpr hpos_iff)
      (show 0 < T.gap / (8 * (2 * T.r0 + T.gap)) by positivity)
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
  let c0 : ℝ := (2 * T.r0 + T.gap / 2) / ‖v₀‖; let q : ℝ := 1 - (T.gap / 8) / (2 * T.r0 + T.gap / 2)
  have hc0_pos : 0 < c0 := by positivity
  have hq_nonneg : 0 ≤ q := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have hq_lt_one : q < 1 := sub_lt_self 1 (by positivity)
  let rad : ℕ → ℝ := fun k ↦ (c0 / 2) / (b : ℝ) ^ k
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hT.1.1
  have hrad_pos : ∀ k : ℕ, 0 < rad k := fun _ ↦ by positivity
  have hrad_tend : Tendsto rad atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hb1),
      Eventually.of_forall hrad_pos⟩
  have hae : ∀ᵐ x ∂(volume : Measure ℝ).restrict S, x ∈ S ∧
      Tendsto (fun k ↦ volume (S ∩ Metric.closedBall (x + rad k) (rad k)) /
        volume (Metric.closedBall (x + rad k) (rad k))) atTop (𝓝 1) := by
    filter_upwards [ae_restrict_mem hS_meas,
      IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div (μ := (volume : Measure ℝ)) S 1]
      with x hxS hxdens
    refine ⟨hxS, hxdens (fun k ↦ x + rad k) rad hrad_tend (Eventually.of_forall fun k ↦ ?_)⟩
    rw [Metric.mem_closedBall, Real.dist_eq, show x - (x + rad k) = -rad k by ring,
      abs_neg, abs_of_pos (hrad_pos k), one_mul]
  have hex_x₀ : ∃ x₀, x₀ ∈ S ∧
      Tendsto (fun k ↦ volume (S ∩ Metric.closedBall (x₀ + rad k) (rad k)) /
        volume (Metric.closedBall (x₀ + rad k) (rad k))) atTop (𝓝 1) := by
    by_contra hall
    have hne : ((volume : Measure ℝ).restrict S) univ ≠ 0 := by
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact hS_pos.ne'
    refine hne ?_; convert mem_ae_iff.mp hae using 2
    ext x; simp only [mem_compl_iff, mem_univ, true_iff]; exact forall_not_of_not_exists hall x
  obtain ⟨x₀, hx₀S, htend⟩ := hex_x₀
  have hratio_le : ∀ k : ℕ,
      volume (S ∩ Metric.closedBall (x₀ + rad k) (rad k)) /
        volume (Metric.closedBall (x₀ + rad k) (rad k)) ≤ ENNReal.ofReal q := fun k ↦ by
    set δ : ℝ := c0 / (b : ℝ) ^ k
    have hδ_pos : 0 < δ := div_pos hc0_pos (pow_pos (zero_lt_one.trans hb1) k)
    have hball_eq : Metric.closedBall (x₀ + rad k) (rad k) = Icc x₀ (x₀ + δ) := by
      rw [Real.closedBall_eq_Icc]; dsimp only [rad, δ]; congr 1 <;> ring
    rw [hball_eq, show volume (Icc x₀ (x₀ + δ)) = ENNReal.ofReal δ by
      rw [Real.volume_Icc, add_sub_cancel_left]]
    calc volume (S ∩ Icc x₀ (x₀ + δ)) / ENNReal.ofReal δ
        ≤ ENNReal.ofReal (q * δ) / ENNReal.ofReal δ :=
          ENNReal.div_le_div_right (volume_inter_scale_interval_le hT hS_sub hv₀_pos hlin hx₀S k) _
      _ = ENNReal.ofReal q := by
          rw [ENNReal.ofReal_mul hq_nonneg]
          exact ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr hδ_pos).ne'
            ENNReal.ofReal_ne_top
  exact not_lt_of_ge (le_of_tendsto htend (Eventually.of_forall hratio_le) :
      (1 : ℝ≥0∞) ≤ ENNReal.ofReal q)
    (by rwa [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one])
end PureUnrectifiability

section PlanarWitnesses
/-- The three root-to-child center displacements $\frac{3}{5}$, $-\frac{2}{5} + \frac{2}{5} i$, and
$-\frac{2}{5} - \frac{2}{5} i$ of the planar $3$-disk similarity Cantor tree in $\mathbb{C}$. -/
noncomputable def planarThreeDiskDisp : Fin 3 → ℂ
  | 0 => 3 / 5
  | 1 => -2 / 5 + (2 / 5) * Complex.I
  | 2 => -2 / 5 - (2 / 5) * Complex.I

lemma planarThreeDiskDisp_def : planarThreeDiskDisp = fun i : Fin 3 ↦
    match i with
    | 0 => 3 / 5
    | 1 => -2 / 5 + (2 / 5) * Complex.I
    | 2 => -2 / 5 - (2 / 5) * Complex.I := rfl

@[simp, grind =] theorem planarThreeDiskDisp_zero : planarThreeDiskDisp 0 = 3 / 5 := rfl

@[simp, grind =]
theorem planarThreeDiskDisp_one : planarThreeDiskDisp 1 = -2 / 5 + (2 / 5) * Complex.I := rfl

@[simp, grind =]
theorem planarThreeDiskDisp_two : planarThreeDiskDisp 2 = -2 / 5 - (2 / 5) * Complex.I := rfl

private lemma norm_planarThreeDiskDisp_le (i : Fin 3) : ‖planarThreeDiskDisp i‖ ≤ 3 / 5 := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), ← Complex.normSq_eq_norm_sq]
  fin_cases i <;> simp [planarThreeDiskDisp, Complex.normSq_apply] <;> norm_num

private lemma le_norm_sub_planarThreeDiskDisp {i j : Fin 3} (hij : i ≠ j) :
    4 / 5 ≤ ‖planarThreeDiskDisp i - planarThreeDiskDisp j‖ := by
  rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), ← Complex.normSq_eq_norm_sq]
  fin_cases i <;> fin_cases j <;> simp_all [planarThreeDiskDisp, Complex.normSq_apply] <;> norm_num

/-- The planar $3$-ary similarity closed-disk tree $T_3$ in $\mathbb{C}$ with $r_0 = 1$,
$\gamma = \frac{1}{5}$, and displacements `planarThreeDiskDisp`. -/
noncomputable def planarThreeDiskTree : MultiscaleBallTree 3 ℂ where
  r0 := 1
  gap := 1 / 5
  center k w := ∑ j : Fin k, planarThreeDiskDisp (w j) / (3 : ℂ) ^ (j : ℕ)

lemma planarThreeDiskTree_def : planarThreeDiskTree =
    { r0 := 1, gap := 1 / 5,
      center := fun k w ↦ ∑ j : Fin k, planarThreeDiskDisp (w j) / (3 : ℂ) ^ (j : ℕ) } := rfl

@[simp, grind =] theorem planarThreeDiskTree_r0 : planarThreeDiskTree.r0 = 1 := rfl

@[simp, grind =] theorem planarThreeDiskTree_gap : planarThreeDiskTree.gap = 1 / 5 := rfl

@[simp, grind =] theorem planarThreeDiskTree_center_zero (w : Fin 0 → Fin 3) :
    planarThreeDiskTree.center 0 w = 0 := by simp [planarThreeDiskTree]

@[simp, grind =] theorem planarThreeDiskTree_center_snoc (k : ℕ) (w : Fin k → Fin 3) (i : Fin 3) :
    planarThreeDiskTree.center (k + 1) (Fin.snoc w i) =
      planarThreeDiskTree.center k w + planarThreeDiskDisp i / (3 : ℂ) ^ k := by
  simp [planarThreeDiskTree, Fin.sum_univ_castSucc, Fin.val_castSucc]

/-- `planarThreeDiskTree` is nested. -/
theorem isNested_planarThreeDiskTree : planarThreeDiskTree.IsNested := by
  refine ⟨by decide, zero_lt_one, fun k w i z hz ↦ ?_⟩
  rw [mem_piece_iff, dist_eq_norm, planarThreeDiskTree_center_snoc, scaleRadius_def,
    planarThreeDiskTree_r0] at hz
  rw [mem_piece_iff, dist_eq_norm, scaleRadius_def, planarThreeDiskTree_r0]
  have hdisp : ‖planarThreeDiskDisp i / (3 : ℂ) ^ k‖ ≤ (3 / 5) / (3 : ℝ) ^ k := by
    rw [norm_div, norm_pow, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right (norm_planarThreeDiskDisp_le i) (by positivity)
  have htri : ‖z - planarThreeDiskTree.center k w‖ ≤
      ‖z - (planarThreeDiskTree.center k w + planarThreeDiskDisp i / (3 : ℂ) ^ k)‖ +
        ‖planarThreeDiskDisp i / (3 : ℂ) ^ k‖ := by
    simpa [sub_add_eq_sub_sub] using norm_add_le
      (z - (planarThreeDiskTree.center k w + planarThreeDiskDisp i / (3 : ℂ) ^ k))
      (planarThreeDiskDisp i / (3 : ℂ) ^ k)
  have h14 : 1 / (3 : ℝ) ^ (k + 1) + (3 / 5) / (3 : ℝ) ^ k ≤ 1 / (3 : ℝ) ^ k := by
    rw [pow_succ]; have hpow : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
    calc 1 / ((3 : ℝ) ^ k * 3) + 3 / 5 / (3 : ℝ) ^ k = (14 / 15) / (3 : ℝ) ^ k := by ring
      _ ≤ 1 / (3 : ℝ) ^ k := div_le_div_of_nonneg_right (by norm_num) hpow.le
  linarith

/-- Positive witness: `planarThreeDiskTree` is annular-separated in $\mathbb{C}$. -/
theorem isAnnularSeparated_planarThreeDiskTree : planarThreeDiskTree.IsAnnularSeparated := by
  refine ⟨isNested_planarThreeDiskTree, by norm_num, fun k w {i j} hij ↦ ?_⟩
  rw [dist_eq_norm, planarThreeDiskTree_center_snoc, planarThreeDiskTree_center_snoc,
    planarThreeDiskTree_r0, planarThreeDiskTree_gap]
  have hsub :
      (planarThreeDiskTree.center k w + planarThreeDiskDisp i / (3 : ℂ) ^ k) -
        (planarThreeDiskTree.center k w + planarThreeDiskDisp j / (3 : ℂ) ^ k) =
      (planarThreeDiskDisp i - planarThreeDiskDisp j) / (3 : ℂ) ^ k := by ring
  rw [hsub, norm_div, norm_pow, Complex.norm_ofNat]
  have hpow : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
  calc (2 * (1 : ℝ) + 1 / 5) / (3 : ℝ) ^ (k + 1) = (11 / 15) / (3 : ℝ) ^ k := by rw [pow_succ]; ring
    _ ≤ (4 / 5) / (3 : ℝ) ^ k := div_le_div_of_nonneg_right (by norm_num) hpow.le
    _ ≤ ‖planarThreeDiskDisp i - planarThreeDiskDisp j‖ / (3 : ℝ) ^ k :=
        div_le_div_of_nonneg_right (le_norm_sub_planarThreeDiskDisp hij) hpow.le

/-- Negative witness tree in $\mathbb{C}$ sharing the centers and radius of `planarThreeDiskTree`
with negative gap parameter $\gamma = -1$. -/
noncomputable def planarNegGapTree : MultiscaleBallTree 3 ℂ :=
  { planarThreeDiskTree with gap := -1 }

lemma planarNegGapTree_def : planarNegGapTree = { planarThreeDiskTree with gap := -1 } := rfl

@[simp, grind =] theorem planarNegGapTree_r0 : planarNegGapTree.r0 = 1 := rfl

@[simp, grind =] theorem planarNegGapTree_gap : planarNegGapTree.gap = -1 := rfl

@[simp, grind =]
theorem planarNegGapTree_center : planarNegGapTree.center = planarThreeDiskTree.center := rfl

/-- `planarNegGapTree` is nested (nestedness is independent of `gap`). -/
theorem isNested_planarNegGapTree : planarNegGapTree.IsNested := isNested_planarThreeDiskTree

/-- Negative witness: `planarNegGapTree` ($\gamma = -1$) is not annular-separated. -/
theorem not_isAnnularSeparated_planarNegGapTree : ¬ planarNegGapTree.IsAnnularSeparated := by
  intro h; have hpos := h.gap_pos; norm_num [planarNegGapTree_gap] at hpos

/-- Both nested and non-nested $3$-ary multi-scale closed-ball trees exist in $\mathbb{C}$. -/
theorem exists_isNested_and_not_isNested :
    (∃ T : MultiscaleBallTree 3 ℂ, T.IsNested) ∧ (∃ T : MultiscaleBallTree 3 ℂ, ¬ T.IsNested) :=
  ⟨⟨planarThreeDiskTree, isNested_planarThreeDiskTree⟩,
    ⟨{ planarThreeDiskTree with r0 := -1 }, fun h ↦ by have := h.2.1; norm_num at this⟩⟩

/-- Both annular-separated and non-annular-separated $3$-ary multi-scale closed-ball trees exist in
$\mathbb{C}$. -/
theorem exists_isAnnularSeparated_and_not_isAnnularSeparated :
    (∃ T : MultiscaleBallTree 3 ℂ, T.IsAnnularSeparated) ∧
      (∃ T : MultiscaleBallTree 3 ℂ, ¬ T.IsAnnularSeparated) :=
  ⟨⟨planarThreeDiskTree, isAnnularSeparated_planarThreeDiskTree⟩,
    ⟨planarNegGapTree, not_isAnnularSeparated_planarNegGapTree⟩⟩
end PlanarWitnesses

end MultiscaleBallTree
