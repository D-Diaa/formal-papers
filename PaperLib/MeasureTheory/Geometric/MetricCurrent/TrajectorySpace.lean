module

public import PaperLib.MeasureTheory.Geometric.MetricCurrent.Defs
public import PaperLib.MeasureTheory.Geometric.MetricCurrent.RiemannStieltjes
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Metrizable.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-!
# Centered Kuratowski Coordinates and Polish Coordinate-Trajectory Space

Given a nonempty separable pseudometric space $E$ with dense sequence $(z_k)_{k \in \mathbb{N}}$,
this module defines the centered Kuratowski coordinates $\psi_k(x) = d(x, z_k) - d(z_0, z_k)$,
their $1$-Lipschitz finite-dimensional projections $P_d : E \to (\mathrm{Fin}\,d \to \mathbb{R})$,
and the Polish trajectory space `PaperLib.MeasureTheory.CoordLipTrajectory` of coordinatewise
$1$-Lipschitz maps $w : \mathbb{N} \times \mathbb{Q} \to \mathbb{R}$ equipped with the subspace
product topology.

## Main definitions

- `PaperLib.MeasureTheory.kuratowskiCoord`, `PaperLib.MeasureTheory.kuratowskiSeq`,
  `PaperLib.MeasureTheory.kuratowskiFin`: centered Kuratowski coordinates and projections.
- `PaperLib.MeasureTheory.CoordLipTrajectory`, `PaperLib.MeasureTheory.evalCoord`,
  `PaperLib.MeasureTheory.evalSeq`, `PaperLib.MeasureTheory.evalFin`,
  `PaperLib.MeasureTheory.shiftTraj`, `PaperLib.MeasureTheory.trajBox`,
  `PaperLib.MeasureTheory.rsPairingTraj`: Polish space of coordinatewise $1$-Lipschitz
  trajectories, real-time evaluation/shift maps, initial-value boxes, and Riemann–Stieltjes
  pairings.

## Main results

- `PaperLib.MeasureTheory.dist_kuratowskiFin_le`,
  `PaperLib.MeasureTheory.dist_kuratowskiFin_denseSeq`,
  `PaperLib.MeasureTheory.dist_le_iff_forall_abs_kuratowskiCoord_sub_le`: $1$-Lipschitz and
  isometric distance recovery properties of centered Kuratowski projections.
- `PaperLib.MeasureTheory.isCompact_trajBox`,
  `PaperLib.MeasureTheory.continuous_rsPairingTraj`: Tychonoff compactness of trajectory boxes and
  continuity of Riemann–Stieltjes pairings.

## References

- E. Paolini and E. Stepanov, *Decomposition of acyclic normal currents in a metric space*,
  J. Funct. Anal. **263** (2012), no. 11, 3358–3390,
  <https://doi.org/10.1016/j.jfa.2012.08.009>.
- P. Billingsley, *Convergence of Probability Measures*, 2nd ed., John Wiley & Sons, 1999,
  <https://doi.org/10.1002/9780470316962>.
- A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics **156**,
  Springer-Verlag, New York, 1995, <https://doi.org/10.1007/978-1-4612-4190-4>.
-/

universe u

namespace PaperLib.MeasureTheory

public section

open Filter Set
open _root_.MeasureTheory
open scoped Topology

/-! ### Centered Kuratowski coordinates and finite-dimensional projections -/

/-- The $k$-th centered Kuratowski coordinate $\psi_k(x) = d(x, z_k) - d(z_0, z_k)$ associated to
`TopologicalSpace.denseSeq E`. -/
noncomputable def kuratowskiCoord (E : Type u) [PseudoMetricSpace E]
    [TopologicalSpace.SeparableSpace E] [Nonempty E] (k : ℕ) (x : E) : ℝ :=
  dist x (TopologicalSpace.denseSeq E k) -
    dist (TopologicalSpace.denseSeq E 0) (TopologicalSpace.denseSeq E k)

/-- Countable Kuratowski coordinate map $\iota : E \to (\mathbb{N} \to \mathbb{R})$. -/
noncomputable def kuratowskiSeq (E : Type u) [PseudoMetricSpace E]
    [TopologicalSpace.SeparableSpace E] [Nonempty E] (x : E) : ℕ → ℝ :=
  fun k ↦ kuratowskiCoord E k x

/-- Finite-dimensional Kuratowski projection $P_d : E \to (\mathrm{Fin}\,d \to \mathbb{R})$. -/
noncomputable def kuratowskiFin (E : Type u) [PseudoMetricSpace E]
    [TopologicalSpace.SeparableSpace E] [Nonempty E] (d : ℕ) (x : E) : Fin d → ℝ :=
  fun i ↦ kuratowskiCoord E i.val x

lemma kuratowskiFin_apply (E : Type u) [PseudoMetricSpace E]
    [TopologicalSpace.SeparableSpace E] [Nonempty E] (d : ℕ) (x : E) (i : Fin d) :
    kuratowskiFin E d x i = kuratowskiCoord E i.val x := by rfl

lemma kuratowskiSeq_apply (E : Type u) [PseudoMetricSpace E]
    [TopologicalSpace.SeparableSpace E] [Nonempty E] (x : E) (k : ℕ) :
    kuratowskiSeq E x k = kuratowskiCoord E k x := by rfl

lemma abs_kuratowskiCoord_sub_le (E : Type u) [PseudoMetricSpace E]
    [TopologicalSpace.SeparableSpace E] [Nonempty E] (k : ℕ) (x y : E) :
    |kuratowskiCoord E k x - kuratowskiCoord E k y| ≤ dist x y := by
  dsimp only [kuratowskiCoord]
  rw [sub_sub_sub_cancel_right]
  exact abs_dist_sub_le x y (TopologicalSpace.denseSeq E k)

lemma continuous_kuratowskiCoord (E : Type u) [PseudoMetricSpace E]
    [TopologicalSpace.SeparableSpace E] [Nonempty E] (k : ℕ) :
    Continuous (kuratowskiCoord E k) :=
  (continuous_id.dist continuous_const).sub continuous_const

lemma continuous_kuratowskiSeq (E : Type u) [PseudoMetricSpace E]
    [TopologicalSpace.SeparableSpace E] [Nonempty E] :
    Continuous (kuratowskiSeq E) :=
  continuous_pi fun k ↦ continuous_kuratowskiCoord E k

lemma continuous_kuratowskiFin (E : Type u) [PseudoMetricSpace E]
    [TopologicalSpace.SeparableSpace E] [Nonempty E] (d : ℕ) :
    Continuous (kuratowskiFin E d) :=
  continuous_pi fun i ↦ continuous_kuratowskiCoord E i.val

/-- Each finite-dimensional Kuratowski projection $P_d : E \to (\mathrm{Fin}\,d \to \mathbb{R})$
is $1$-Lipschitz with respect to the supremum norm on `Fin d → ℝ`. -/
lemma dist_kuratowskiFin_le (E : Type u) [PseudoMetricSpace E]
    [TopologicalSpace.SeparableSpace E] [Nonempty E] (d : ℕ) (x y : E) :
    dist (kuratowskiFin E d x) (kuratowskiFin E d y) ≤ dist x y := by
  rw [dist_pi_le_iff dist_nonneg]
  intro i
  rw [Real.dist_eq]
  exact abs_kuratowskiCoord_sub_le E i.val x y

/-- Isometric distance preservation from every point $x \in E$ to the first $d$ dense points
$z_0, \dots, z_{d-1}$ under $P_d$. -/
theorem dist_kuratowskiFin_denseSeq (E : Type u) [PseudoMetricSpace E]
    [TopologicalSpace.SeparableSpace E] [Nonempty E] (d : ℕ) (i : Fin d) (x : E) :
    dist (kuratowskiFin E d x) (kuratowskiFin E d (TopologicalSpace.denseSeq E i.val)) =
      dist x (TopologicalSpace.denseSeq E i.val) := by
  apply le_antisymm
  · exact dist_kuratowskiFin_le E d x (TopologicalSpace.denseSeq E i.val)
  · have hi := dist_le_pi_dist (kuratowskiFin E d x)
      (kuratowskiFin E d (TopologicalSpace.denseSeq E i.val)) i
    rw [Real.dist_eq] at hi
    dsimp only [kuratowskiFin, kuratowskiCoord] at hi
    rw [sub_sub_sub_cancel_right, dist_self, sub_zero, abs_of_nonneg dist_nonneg] at hi
    exact hi

/-- Distance characterization via all centered Kuratowski coordinates:
$d(x, y) \le C$ if and only if $|\psi_k(x) - \psi_k(y)| \le C$ for every $k \in \mathbb{N}$. -/
theorem dist_le_iff_forall_abs_kuratowskiCoord_sub_le (E : Type u) [PseudoMetricSpace E]
    [TopologicalSpace.SeparableSpace E] [Nonempty E] {C : ℝ} (x y : E) :
    dist x y ≤ C ↔ ∀ k : ℕ, |kuratowskiCoord E k x - kuratowskiCoord E k y| ≤ C := by
  refine ⟨fun h k ↦ (abs_kuratowskiCoord_sub_le E k x y).trans h, fun h ↦ ?_⟩
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hd_dense := TopologicalSpace.denseRange_denseSeq E
  obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hd_dense y (δ / 2) (half_pos hδ)
  have hk_coord := h k
  dsimp only [kuratowskiCoord] at hk_coord
  rw [sub_sub_sub_cancel_right] at hk_coord
  have hdiff : dist x (TopologicalSpace.denseSeq E k) - dist y (TopologicalSpace.denseSeq E k) ≤
      C := (le_abs_self _).trans hk_coord
  have htri : dist x y ≤ dist x (TopologicalSpace.denseSeq E k) +
      dist (TopologicalSpace.denseSeq E k) y := dist_triangle x _ y
  rw [dist_comm y] at hk hdiff
  linarith

/-! ### Polish space of coordinatewise $1$-Lipschitz trajectories -/

/-- Space of coordinatewise $1$-Lipschitz rational-time trajectories
$w : \mathbb{N} \times \mathbb{Q} \to \mathbb{R}$, equipped with the subspace topology and Borel
$\sigma$-algebra inherited from the countable product $\mathbb{R}^{\mathbb{N} \times \mathbb{Q}}$.
-/
abbrev CoordLipTrajectory : Type :=
  {w : ℕ × ℚ → ℝ // ∀ (k : ℕ) (q₁ q₂ : ℚ), |w (k, q₁) - w (k, q₂)| ≤ |(q₁ : ℝ) - (q₂ : ℝ)|}

instance : Nonempty CoordLipTrajectory := ⟨⟨fun _ ↦ 0, fun _ _ _ ↦ by simp⟩⟩

/-- Dyadic-like rational approximation $\lfloor t (n + 1) \rfloor / (n + 1)$ of $t \in \mathbb{R}$.
-/
noncomputable def approxRat (t : ℝ) (n : ℕ) : ℚ :=
  (⌊t * ((n : ℝ) + 1)⌋ : ℚ) / ((n : ℚ) + 1)

lemma abs_approxRat_sub_le (t : ℝ) (n : ℕ) :
    |(approxRat t n : ℝ) - t| ≤ 1 / ((n : ℝ) + 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hcast : (approxRat t n : ℝ) = (⌊t * ((n : ℝ) + 1)⌋ : ℝ) / ((n : ℝ) + 1) := by
    dsimp only [approxRat]; push_cast; rfl
  have hle : (⌊t * ((n : ℝ) + 1)⌋ : ℝ) ≤ t * ((n : ℝ) + 1) := Int.floor_le _
  have hlt : t * ((n : ℝ) + 1) < (⌊t * ((n : ℝ) + 1)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have h1 : (approxRat t n : ℝ) ≤ t := by rw [hcast, div_le_iff₀ hn_pos]; exact hle
  have h2 : t - 1 / ((n : ℝ) + 1) ≤ (approxRat t n : ℝ) := by
    rw [hcast, le_div_iff₀ hn_pos]
    have hmul : (t - 1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) = t * ((n : ℝ) + 1) - 1 := by
      field_simp [hn_pos.ne']
    linarith
  rw [abs_le]; constructor <;> linarith

private lemma tendsto_approxRat_eval (k : ℕ) (t : ℝ) (w : CoordLipTrajectory) :
    ∃ L : ℝ, Tendsto (fun n : ℕ ↦ w.1 (k, approxRat t n)) atTop (𝓝 L) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (2 / ε)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hm_r : (N : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hm 1
  have hn_r : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
  have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [Real.dist_eq]
  calc |w.1 (k, approxRat t m) - w.1 (k, approxRat t n)|
      ≤ |(approxRat t m : ℝ) - (approxRat t n : ℝ)| := w.2 k _ _
    _ ≤ |(approxRat t m : ℝ) - t| + |t - (approxRat t n : ℝ)| := by
        rw [show (approxRat t m : ℝ) - (approxRat t n : ℝ) =
          ((approxRat t m : ℝ) - t) + (t - (approxRat t n : ℝ)) by ring]
        exact abs_add_le _ _
    _ ≤ 1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by
        rw [abs_sub_comm t]
        exact add_le_add (abs_approxRat_sub_le t m) (abs_approxRat_sub_le t n)
    _ ≤ 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) :=
        add_le_add (one_div_le_one_div_of_le hN_pos hm_r) (one_div_le_one_div_of_le hN_pos hn_r)
    _ = 2 / ((N : ℝ) + 1) := by ring
    _ < ε := (div_lt_iff₀ hN_pos).mpr (by linarith [(div_lt_iff₀ hε).mp hN_gt])

/-- Continuous extension of the $k$-th coordinate of $w \in \mathrm{CoordLipTrajectory}$ to real
times $t \in \mathbb{R}$. -/
noncomputable def evalCoord (k : ℕ) (t : ℝ) (w : CoordLipTrajectory) : ℝ :=
  limUnder atTop (fun n : ℕ ↦ w.1 (k, approxRat t n))

lemma tendsto_evalCoord (k : ℕ) (t : ℝ) (w : CoordLipTrajectory) :
    Tendsto (fun n : ℕ ↦ w.1 (k, approxRat t n)) atTop (𝓝 (evalCoord k t w)) := by
  obtain ⟨L, hL⟩ := tendsto_approxRat_eval k t w
  simpa [evalCoord, hL.limUnder_eq] using hL

lemma evalCoord_coe_rat (k : ℕ) (q : ℚ) (w : CoordLipTrajectory) :
    evalCoord k (q : ℝ) w = w.1 (k, q) := by
  have htend : Tendsto (fun n : ℕ ↦ w.1 (k, approxRat (q : ℝ) n)) atTop (𝓝 (w.1 (k, q))) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    rw [Real.norm_eq_abs]
    exact (w.2 k _ q).trans (abs_approxRat_sub_le (q : ℝ) n)
  exact tendsto_nhds_unique (tendsto_evalCoord k (q : ℝ) w) htend

lemma abs_evalCoord_sub_le (k : ℕ) (t₁ t₂ : ℝ) (w : CoordLipTrajectory) :
    |evalCoord k t₁ w - evalCoord k t₂ w| ≤ |t₁ - t₂| := by
  have hlim1 := (continuous_abs.tendsto _).comp
    ((tendsto_evalCoord k t₁ w).sub (tendsto_evalCoord k t₂ w))
  have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlim2 : Tendsto (fun n : ℕ ↦ |t₁ - t₂| + (1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1)))
      atTop (𝓝 |t₁ - t₂|) := by
    simpa using (tendsto_const_nhds (x := |t₁ - t₂|)).add (h0.add h0)
  refine le_of_tendsto_of_tendsto hlim1 hlim2 (Eventually.of_forall fun n ↦ ?_)
  dsimp only [Function.comp_apply]
  calc |w.1 (k, approxRat t₁ n) - w.1 (k, approxRat t₂ n)|
      ≤ |(approxRat t₁ n : ℝ) - (approxRat t₂ n : ℝ)| := w.2 k _ _
    _ ≤ |(approxRat t₁ n : ℝ) - t₁| + |t₁ - t₂| + |t₂ - (approxRat t₂ n : ℝ)| := by
        rw [show (approxRat t₁ n : ℝ) - (approxRat t₂ n : ℝ) =
          (((approxRat t₁ n : ℝ) - t₁) + (t₁ - t₂)) + (t₂ - (approxRat t₂ n : ℝ)) by ring]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ |t₁ - t₂| + (1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1)) := by
        rw [abs_sub_comm t₂]
        linarith [abs_approxRat_sub_le t₁ n, abs_approxRat_sub_le t₂ n]

lemma continuous_evalCoord (k : ℕ) :
    Continuous (fun p : ℝ × CoordLipTrajectory ↦ evalCoord k p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, w₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (4 / ε)
  have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h1N : 1 / ((N : ℝ) + 1) < ε / 4 := by
    rw [div_lt_iff₀ hN_pos]
    have h4 : 4 < ε * ((N : ℝ) + 1) := by linarith [(div_lt_iff₀ hε).mp hN_gt]
    linarith
  let q₀ : ℚ := approxRat t₀ N
  have hcont_q : Continuous (fun w : CoordLipTrajectory ↦ w.1 (k, q₀)) :=
    (continuous_apply (k, q₀)).comp continuous_subtype_val
  have hopen : {w : CoordLipTrajectory | |w.1 (k, q₀) - w₀.1 (k, q₀)| < ε / 4} ∈ 𝓝 w₀ :=
    (isOpen_lt (Continuous.abs (hcont_q.sub continuous_const)) continuous_const).mem_nhds
      (show |w₀.1 (k, q₀) - w₀.1 (k, q₀)| < ε / 4 by rw [sub_self, abs_zero]; positivity)
  have ht_nhds : Metric.ball t₀ (ε / 4) ∈ 𝓝 t₀ := Metric.ball_mem_nhds t₀ (by positivity)
  rw [nhds_prod_eq]
  filter_upwards [Filter.prod_mem_prod ht_nhds hopen] with ⟨t, w⟩ ⟨ht_ball, hw_q⟩
  dsimp only at ht_ball
  rw [Metric.mem_ball, Real.dist_eq] at ht_ball
  change |w.1 (k, q₀) - w₀.1 (k, q₀)| < ε / 4 at hw_q
  rw [Real.dist_eq]
  have h_tw : |evalCoord k t w - w.1 (k, q₀)| ≤ |t - t₀| + |(q₀ : ℝ) - t₀| := by
    rw [← evalCoord_coe_rat k q₀ w]
    refine (abs_evalCoord_sub_le k t (q₀ : ℝ) w).trans ?_
    rw [show t - (q₀ : ℝ) = (t - t₀) + (t₀ - (q₀ : ℝ)) by ring, abs_sub_comm (q₀ : ℝ) t₀]
    exact abs_add_le _ _
  have h_w0 : |w₀.1 (k, q₀) - evalCoord k t₀ w₀| ≤ |(q₀ : ℝ) - t₀| := by
    rw [← evalCoord_coe_rat k q₀ w₀]; exact abs_evalCoord_sub_le k (q₀ : ℝ) t₀ w₀
  have hq0_err : |(q₀ : ℝ) - t₀| ≤ 1 / ((N : ℝ) + 1) := abs_approxRat_sub_le t₀ N
  have htri : |evalCoord k t w - evalCoord k t₀ w₀| ≤
      |evalCoord k t w - w.1 (k, q₀)| + |w.1 (k, q₀) - w₀.1 (k, q₀)| +
        |w₀.1 (k, q₀) - evalCoord k t₀ w₀| := by
    rw [show evalCoord k t w - evalCoord k t₀ w₀ =
      ((evalCoord k t w - w.1 (k, q₀)) + (w.1 (k, q₀) - w₀.1 (k, q₀))) +
        (w₀.1 (k, q₀) - evalCoord k t₀ w₀) by ring]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

/-- Evaluation of $w \in \mathrm{CoordLipTrajectory}$ at time $t \in \mathbb{R}$ in
$\mathbb{R}^{\mathbb{N}}$. -/
noncomputable def evalSeq (t : ℝ) (w : CoordLipTrajectory) : ℕ → ℝ :=
  fun k ↦ evalCoord k t w

/-- Evaluation of the first $d$ coordinates of $w \in \mathrm{CoordLipTrajectory}$ at time
$t \in \mathbb{R}$. -/
noncomputable def evalFin (d : ℕ) (t : ℝ) (w : CoordLipTrajectory) : Fin d → ℝ :=
  fun i ↦ evalCoord i.val t w

lemma evalSeq_apply (t : ℝ) (w : CoordLipTrajectory) (k : ℕ) :
    evalSeq t w k = evalCoord k t w := by rfl

lemma evalFin_apply (d : ℕ) (t : ℝ) (w : CoordLipTrajectory) (i : Fin d) :
    evalFin d t w i = evalCoord i.val t w := by rfl

lemma continuous_evalSeq (t : ℝ) : Continuous (evalSeq t) :=
  continuous_pi fun k ↦ (continuous_evalCoord k).comp (continuous_const.prodMk continuous_id)

lemma continuous_evalFin (d : ℕ) :
    Continuous (fun p : ℝ × CoordLipTrajectory ↦ evalFin d p.1 p.2) :=
  continuous_pi fun i ↦ continuous_evalCoord i.val

lemma dist_evalFin_le (d : ℕ) (t₁ t₂ : ℝ) (w : CoordLipTrajectory) :
    dist (evalFin d t₁ w) (evalFin d t₂ w) ≤ |t₁ - t₂| := by
  rw [dist_pi_le_iff (abs_nonneg _)]
  intro i
  rw [Real.dist_eq]
  exact abs_evalCoord_sub_le i.val t₁ t₂ w

/-- Real-time translation $(w \mapsto w(\cdot + s))$ on `CoordLipTrajectory`. -/
noncomputable def shiftTraj (s : ℝ) (w : CoordLipTrajectory) : CoordLipTrajectory :=
  ⟨fun p ↦ evalCoord p.1 ((p.2 : ℝ) + s) w, fun k q₁ q₂ ↦ by
    simpa [add_sub_add_right_eq_sub] using
      abs_evalCoord_sub_le k ((q₁ : ℝ) + s) ((q₂ : ℝ) + s) w⟩

lemma shiftTraj_coe_apply (s : ℝ) (w : CoordLipTrajectory) (k : ℕ) (q : ℚ) :
    (shiftTraj s w).1 (k, q) = evalCoord k ((q : ℝ) + s) w := by rfl

@[simp]
lemma shiftTraj_zero (w : CoordLipTrajectory) : shiftTraj 0 w = w := by
  apply Subtype.ext; ext ⟨k, q⟩
  rw [shiftTraj_coe_apply, add_zero, evalCoord_coe_rat]

lemma continuous_shiftTraj (s : ℝ) : Continuous (shiftTraj s) :=
  Continuous.subtype_mk (continuous_pi fun p : ℕ × ℚ ↦
    (continuous_evalCoord p.1).comp (continuous_const.prodMk continuous_id)) _

lemma evalCoord_shiftTraj (k : ℕ) (s t : ℝ) (w : CoordLipTrajectory) :
    evalCoord k t (shiftTraj s w) = evalCoord k (t + s) w := by
  have h1 := tendsto_evalCoord k t (shiftTraj s w)
  simp_rw [shiftTraj_coe_apply] at h1
  have h2 : Tendsto (fun n : ℕ ↦ evalCoord k ((approxRat t n : ℝ) + s) w) atTop
      (𝓝 (evalCoord k (t + s) w)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    rw [Real.norm_eq_abs]
    refine (abs_evalCoord_sub_le k ((approxRat t n : ℝ) + s) (t + s) w).trans ?_
    rw [add_sub_add_right_eq_sub]
    exact abs_approxRat_sub_le t n
  exact tendsto_nhds_unique h1 h2

lemma evalSeq_shiftTraj (s t : ℝ) (w : CoordLipTrajectory) :
    evalSeq t (shiftTraj s w) = evalSeq (t + s) w := by
  ext k; exact evalCoord_shiftTraj k s t w

lemma evalFin_shiftTraj (d : ℕ) (s t : ℝ) (w : CoordLipTrajectory) :
    evalFin d t (shiftTraj s w) = evalFin d (t + s) w := by
  ext i; exact evalCoord_shiftTraj i.val s t w

/-- Initial-value trajectory box $\{w \in \mathcal{W} : \forall k,\, |w(k, 0)| \le R_k\}$. -/
def trajBox (R : ℕ → ℝ) : Set CoordLipTrajectory :=
  {w | ∀ k : ℕ, |w.1 (k, 0)| ≤ R k}

lemma mem_trajBox_iff (R : ℕ → ℝ) (w : CoordLipTrajectory) :
    w ∈ trajBox R ↔ ∀ k : ℕ, |w.1 (k, 0)| ≤ R k := Iff.rfl

/-- Every initial-value trajectory box `trajBox R` is compact in `CoordLipTrajectory`. -/
theorem isCompact_trajBox (R : ℕ → ℝ) : IsCompact (trajBox R) := by
  let B_pi : Set (ℕ × ℚ → ℝ) :=
    Set.pi univ fun p : ℕ × ℚ ↦ Icc (-(R p.1 + |(p.2 : ℝ)|)) (R p.1 + |(p.2 : ℝ)|)
  have hB_comp : IsCompact B_pi := isCompact_univ_pi fun _ ↦ isCompact_Icc
  let S_lip : Set (ℕ × ℚ → ℝ) :=
    {w | ∀ (k : ℕ) (q₁ q₂ : ℚ), |w (k, q₁) - w (k, q₂)| ≤ |(q₁ : ℝ) - (q₂ : ℝ)|}
  let S_0 : Set (ℕ × ℚ → ℝ) := {w | ∀ k : ℕ, |w (k, 0)| ≤ R k}
  have hS_lip_closed : IsClosed S_lip := by
    have heq : S_lip = ⋂ (k : ℕ) (q₁ : ℚ) (q₂ : ℚ),
        {w : ℕ × ℚ → ℝ | |w (k, q₁) - w (k, q₂)| ≤ |(q₁ : ℝ) - (q₂ : ℝ)|} := by
      ext w; simp [S_lip]
    rw [heq]
    exact isClosed_iInter fun k ↦ isClosed_iInter fun q₁ ↦ isClosed_iInter fun q₂ ↦
      isClosed_le (Continuous.abs ((continuous_apply (k, q₁)).sub (continuous_apply (k, q₂))))
        continuous_const
  have hS_0_closed : IsClosed S_0 := by
    have heq : S_0 = ⋂ k : ℕ, {w : ℕ × ℚ → ℝ | |w (k, 0)| ≤ R k} := by ext w; simp [S_0]
    rw [heq]
    exact isClosed_iInter fun k ↦ isClosed_le (Continuous.abs (continuous_apply (k, 0)))
      continuous_const
  have hsub : S_lip ∩ S_0 ⊆ B_pi := fun w ⟨hlip, h0⟩ p _ ↦ by
    have hdiff := hlip p.1 p.2 0
    rw [Rat.cast_zero, sub_zero] at hdiff
    have h0k := h0 p.1
    have habs : |w p| ≤ R p.1 + |(p.2 : ℝ)| := by
      rcases p with ⟨k, q⟩
      linarith [abs_sub_abs_le_abs_sub (w (k, q)) (w (k, 0))]
    exact abs_le.mp habs
  have hcomp_inter : IsCompact (S_lip ∩ S_0) :=
    hB_comp.of_isClosed_subset (hS_lip_closed.inter hS_0_closed) hsub
  have himg : (Subtype.val '' trajBox R : Set (ℕ × ℚ → ℝ)) = S_lip ∩ S_0 := by
    ext w
    constructor
    · rintro ⟨⟨v, hv⟩, hbox, rfl⟩
      exact ⟨hv, hbox⟩
    · rintro ⟨hw, hbox⟩
      exact ⟨⟨w, hw⟩, hbox, rfl⟩
  exact Subtype.isCompact_iff.mpr (himg.symm ▸ hcomp_inter)

/-- Riemann-Stieltjes pairing $\int_0^l F(w_d(t))\, d(g(w_d(t)))$ along the first $d$ coordinates of
$w \in \mathrm{CoordLipTrajectory}$. -/
noncomputable def rsPairingTraj (d : ℕ) (F g : (Fin d → ℝ) → ℝ) (l : ℝ)
    (w : CoordLipTrajectory) : ℝ :=
  riemannStieltjesIntegral (fun t ↦ F (evalFin d t w)) (fun t ↦ g (evalFin d t w)) 0 l

lemma rsPairingTraj_apply (d : ℕ) (F g : (Fin d → ℝ) → ℝ) (l : ℝ) (w : CoordLipTrajectory) :
    rsPairingTraj d F g l w =
      riemannStieltjesIntegral (fun t ↦ F (evalFin d t w)) (fun t ↦ g (evalFin d t w)) 0 l := by
  rfl

lemma abs_rsPairingTraj_le {d : ℕ} {F g : (Fin d → ℝ) → ℝ} (hF : IsBoundedLip F) (hg : IsLip g)
    {l : ℝ} (hl : 0 ≤ l) (w : CoordLipTrajectory) :
    |rsPairingTraj d F g l w| ≤ supNorm F * lipConst g * l := by
  have hbd := abs_riemannStieltjesIntegral_le_of_lipschitzOn hl
    (M := supNorm F) (L_F := lipConst F) (K := lipConst g)
    (fun t _ ↦ hF.abs_le_supNorm _)
    (fun t₁ _ t₂ _ ↦ (abs_sub_le_lipConst_mul_dist hF.isLip _ _).trans
      (mul_le_mul_of_nonneg_left (dist_evalFin_le d t₁ t₂ w) (lipConst_nonneg F)))
    (fun t₁ _ t₂ _ ↦ (abs_sub_le_lipConst_mul_dist hg _ _).trans
      (mul_le_mul_of_nonneg_left (dist_evalFin_le d t₁ t₂ w) (lipConst_nonneg g)))
  simpa [rsPairingTraj] using hbd

/-- Continuity of the Riemann-Stieltjes pairing `rsPairingTraj d F g l` on `CoordLipTrajectory`. -/
theorem continuous_rsPairingTraj {d : ℕ} {F g : (Fin d → ℝ) → ℝ}
    (hF : IsBoundedLip F) (hg : IsLip g) {l : ℝ} (hl : 0 ≤ l) :
    Continuous (rsPairingTraj d F g l) := by
  let S_grid : ℕ → CoordLipTrajectory → ℝ := fun m w ↦
    ∑ j ∈ Finset.range (m + 1),
      F (evalFin d (uniformGridPt 0 l (m + 1) j) w) *
        (g (evalFin d (uniformGridPt 0 l (m + 1) (j + 1)) w) -
          g (evalFin d (uniformGridPt 0 l (m + 1) j) w))
  have hcont_m : ∀ m : ℕ, Continuous (S_grid m) := fun m ↦ by
    have hterm : ∀ j : ℕ, Continuous (fun w : CoordLipTrajectory ↦
        F (evalFin d (uniformGridPt 0 l (m + 1) j) w) *
          (g (evalFin d (uniformGridPt 0 l (m + 1) (j + 1)) w) -
            g (evalFin d (uniformGridPt 0 l (m + 1) j) w))) := fun j ↦
      (hF.continuous.comp ((continuous_evalFin d).comp
        (continuous_const.prodMk continuous_id))).mul
        ((hg.continuous.comp ((continuous_evalFin d).comp
          (continuous_const.prodMk continuous_id))).sub
          (hg.continuous.comp ((continuous_evalFin d).comp
            (continuous_const.prodMk continuous_id))))
    have hind : ∀ s : Finset ℕ, Continuous (fun w : CoordLipTrajectory ↦
        ∑ j ∈ s, F (evalFin d (uniformGridPt 0 l (m + 1) j) w) *
          (g (evalFin d (uniformGridPt 0 l (m + 1) (j + 1)) w) -
            g (evalFin d (uniformGridPt 0 l (m + 1) j) w))) := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => exact continuous_const
      | @insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hterm a).add ih
    exact hind (Finset.range (m + 1))
  have hunif : TendstoUniformly S_grid (rsPairingTraj d F g l) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    let C : ℝ := lipConst F * lipConst g * l ^ 2 + 1
    have hC_pos : 0 < C := by
      have : 0 ≤ lipConst F := lipConst_nonneg F
      have : 0 ≤ lipConst g := lipConst_nonneg g
      positivity
    obtain ⟨N, hN_gt⟩ := exists_nat_gt (C / ε)
    refine eventually_atTop.mpr ⟨N, fun m hm w ↦ ?_⟩
    have hm_pos : 0 < m + 1 := Nat.succ_pos m
    have hm_r : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr hm_pos
    have hN_le : (N : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_of_le hm
    have h_mono : Monotone (uniformGridPt 0 l (m + 1)) := monotone_uniformGridPt hl (m + 1)
    have hrs := abs_riemannStieltjesIntegral_sub_sum_le hl hm_pos
      (L_F := lipConst F) (K := lipConst g)
      (fun t₁ _ t₂ _ ↦ (abs_sub_le_lipConst_mul_dist hF.isLip _ _).trans
        (mul_le_mul_of_nonneg_left (dist_evalFin_le d t₁ t₂ w) (lipConst_nonneg F)))
      (fun t₁ _ t₂ _ ↦ (abs_sub_le_lipConst_mul_dist hg _ _).trans
        (mul_le_mul_of_nonneg_left (dist_evalFin_le d t₁ t₂ w) (lipConst_nonneg g)))
      (uniformGridPt 0 l (m + 1))
      (fun i _ ↦ ⟨le_rfl, h_mono (Nat.le_succ i)⟩)
    rw [Real.dist_eq, rsPairingTraj_apply]
    have hlt_C : C / ((m + 1 : ℕ) : ℝ) < ε :=
      (div_lt_iff₀ hm_r).mpr (by nlinarith [(div_lt_iff₀ hε).mp hN_gt])
    have hle_C : lipConst F * lipConst g * (l - 0) ^ 2 / ((m + 1 : ℕ) : ℝ) ≤
        C / ((m + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (by dsimp [C]; linarith) hm_r.le
    exact (hrs.trans hle_C).trans_lt hlt_C
  exact hunif.continuous (Frequently.of_forall hcont_m)

end

end PaperLib.MeasureTheory
