module

public import PaperLib.ModelTheory.Saturation.InternalSet
public import PaperLib.ModelTheory.Saturation.TopologicalMonad
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Stieltjes

import PaperLib.ModelTheory.Saturation.SIntegrability
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Hyperfinite Ordered Partitions of the Unit Interval and Riemann–Stieltjes Convergence

Building on `Ultrafilter.HyperfiniteSet`, `Ultrafilter.directedUltrafilter`, and
`Ultrafilter.InfinitesimallyClose`, this module formalizes finite ordered partitions of $[0, 1]$,
partition mesh, left-endpoint Riemann–Stieltjes sums and step functions, sequential and filter
convergence to Lebesgue–Stieltjes integrals $\int_{(0, 1]} g_-\,d\mu_F$ for bounded functions with
left limits, and the canonical hyperfinite unit partition with infinitesimal mesh over
`Ultrafilter.directedUltrafilter`:

- Sorted subinterval endpoints (`Ultrafilter.unitPartitionLeftNode`,
  `Ultrafilter.unitPartitionRightNode`), mesh (`Ultrafilter.unitPartitionMesh`), left-endpoint
  Riemann–Stieltjes sums (`Ultrafilter.leftRiemannStieltjesSum`), and left-endpoint step functions
  (`Ultrafilter.unitPartitionStep`) over finite subsets $P \subseteq [0, 1]$.
- Subinterval disjointness, covering of $(0, 1]$ when $0, 1 \in P$, step-function integral identity,
  dominated-convergence limit along vanishing-mesh sequences, uniform $\varepsilon$-$\delta$ mesh
  bound, filter-general convergence, and infinitesimal proximity in ultrapowers with infinitesimal
  mesh (`Ultrafilter.infinitesimallyClose_leftRiemannStieltjesSum`).
- Uniform grid points (`Ultrafilter.unitGridPoint`), stagewise finite partitions
  (`Ultrafilter.hyperfiniteUnitPartitionStage`), and the canonical hyperfinite unit partition
  (`Ultrafilter.hyperfiniteUnitPartition`), containing every standard point $t \in [0, 1]$
  internally, having infinitesimal mesh, and realizing $\int_{(0, 1]} g_-\,d\mu_F$ up to
  infinitesimals.

## Main declarations

- `Ultrafilter.unitPartitionLeftNode`, `Ultrafilter.unitPartitionRightNode`,
  `Ultrafilter.unitPartitionMesh`, `Ultrafilter.leftRiemannStieltjesSum`,
  `Ultrafilter.unitPartitionStep`: sorted partition endpoints, mesh, left-endpoint
  Riemann–Stieltjes sum, and left-endpoint step function on $[0, 1]$.
- `Ultrafilter.setIntegral_unitPartitionStep_eq_leftRiemannStieltjesSum`,
  `Ultrafilter.tendsto_leftRiemannStieltjesSum_seq`,
  `Ultrafilter.exists_pos_forall_abs_leftRiemannStieltjesSum_sub_lt`,
  `Ultrafilter.tendsto_leftRiemannStieltjesSum_of_tendsto_mesh`,
  `Ultrafilter.infinitesimallyClose_leftRiemannStieltjesSum`: Stieltjes step-integral identity,
  dominated-convergence limit, uniform $\varepsilon$-$\delta$ mesh bound, and ultrapower proximity.
- `Ultrafilter.unitGridPoint`, `Ultrafilter.hyperfiniteUnitPartitionStage`,
  `Ultrafilter.hyperfiniteUnitPartition`,
  `Ultrafilter.internalMem_const_hyperfiniteUnitPartition`,
  `Ultrafilter.infinitesimallyClose_mesh_hyperfiniteUnitPartitionStage`,
  `Ultrafilter.infinitesimallyClose_leftRiemannStieltjesSum_hyperfiniteUnitPartitionStage`:
  canonical hyperfinite partition of $[0, 1]$, internal membership of standard points,
  infinitesimal mesh, and left-endpoint Riemann–Stieltjes representation.
-/

@[expose] public section

section HyperfiniteUnitPartitions

open Filter Function MeasureTheory
open scoped ENNReal Topology

namespace Ultrafilter

/-- Left endpoint $t_j \in [0, 1]$ of the $j$-th subinterval of a finite subset
$P \subseteq [0, 1]$. -/
noncomputable def unitPartitionLeftNode (P : Finset (Set.Icc (0 : ℝ) 1))
    (j : Fin (P.card - 1)) : ℝ :=
  (P.orderEmbOfFin rfl ⟨j.1, by omega⟩).1

/-- Definitional equality for `Ultrafilter.unitPartitionLeftNode`. -/
lemma unitPartitionLeftNode_def (P : Finset (Set.Icc (0 : ℝ) 1)) :
    unitPartitionLeftNode P = fun j ↦ (P.orderEmbOfFin rfl ⟨j.1, by omega⟩).1 := rfl

/-- Evaluation of `Ultrafilter.unitPartitionLeftNode` via `Finset.orderEmbOfFin`. -/
@[simp, grind =] lemma unitPartitionLeftNode_apply (P : Finset (Set.Icc (0 : ℝ) 1))
    (j : Fin (P.card - 1)) :
    unitPartitionLeftNode P j = (P.orderEmbOfFin rfl ⟨j.1, by omega⟩).1 := rfl

/-- Right endpoint $t_{j+1} \in [0, 1]$ of the $j$-th subinterval of a finite subset
$P \subseteq [0, 1]$. -/
noncomputable def unitPartitionRightNode (P : Finset (Set.Icc (0 : ℝ) 1))
    (j : Fin (P.card - 1)) : ℝ :=
  (P.orderEmbOfFin rfl ⟨j.1 + 1, by omega⟩).1

/-- Definitional equality for `Ultrafilter.unitPartitionRightNode`. -/
lemma unitPartitionRightNode_def (P : Finset (Set.Icc (0 : ℝ) 1)) :
    unitPartitionRightNode P = fun j ↦ (P.orderEmbOfFin rfl ⟨j.1 + 1, by omega⟩).1 := rfl

/-- Evaluation of `Ultrafilter.unitPartitionRightNode` via `Finset.orderEmbOfFin`. -/
@[simp, grind =] lemma unitPartitionRightNode_apply (P : Finset (Set.Icc (0 : ℝ) 1))
    (j : Fin (P.card - 1)) :
    unitPartitionRightNode P j = (P.orderEmbOfFin rfl ⟨j.1 + 1, by omega⟩).1 := rfl

/-- The mesh $\max_{0 \le j < |P| - 1} (t_{j+1} - t_j)$ of a finite subset $P \subseteq [0, 1]$
(equal to $0$ when $|P| \le 1$). -/
noncomputable def unitPartitionMesh (P : Finset (Set.Icc (0 : ℝ) 1)) : ℝ :=
  if h : (Finset.univ : Finset (Fin (P.card - 1))).Nonempty then
    Finset.univ.sup' h (fun j ↦ unitPartitionRightNode P j - unitPartitionLeftNode P j)
  else 0

/-- Definitional unfolding of `Ultrafilter.unitPartitionMesh`. -/
@[grind =] lemma unitPartitionMesh_def (P : Finset (Set.Icc (0 : ℝ) 1)) :
    unitPartitionMesh P = if h : (Finset.univ : Finset (Fin (P.card - 1))).Nonempty then
      Finset.univ.sup' h (fun j ↦ unitPartitionRightNode P j - unitPartitionLeftNode P j)
    else 0 := rfl

/-- The mesh of the empty partition is $0$. -/
@[simp, grind =] lemma unitPartitionMesh_empty : unitPartitionMesh ∅ = 0 := by
  rw [unitPartitionMesh_def]
  split_ifs with h
  · obtain ⟨j, -⟩ := h
    exact absurd j.2 (by simp)
  · rfl

/-- The left-endpoint Riemann–Stieltjes sum $\sum_{j=0}^{|P|-2} g(t_j)\,(F(t_{j+1}) - F(t_j))$ over
a finite subset $P \subseteq [0, 1]$. -/
noncomputable def leftRiemannStieltjesSum (P : Finset (Set.Icc (0 : ℝ) 1)) (g F : ℝ → ℝ) : ℝ :=
  ∑ j : Fin (P.card - 1),
    g (unitPartitionLeftNode P j) * (F (unitPartitionRightNode P j) - F (unitPartitionLeftNode P j))

/-- Definitional unfolding of `Ultrafilter.leftRiemannStieltjesSum`. -/
@[grind =] lemma leftRiemannStieltjesSum_def (P : Finset (Set.Icc (0 : ℝ) 1)) (g F : ℝ → ℝ) :
    leftRiemannStieltjesSum P g F = ∑ j : Fin (P.card - 1), g (unitPartitionLeftNode P j) *
      (F (unitPartitionRightNode P j) - F (unitPartitionLeftNode P j)) := rfl

/-- Over the empty partition, `Ultrafilter.leftRiemannStieltjesSum` vanishes. -/
@[simp, grind =] lemma leftRiemannStieltjesSum_empty (g F : ℝ → ℝ) :
    leftRiemannStieltjesSum ∅ g F = 0 :=
  Finset.sum_eq_zero fun j _ ↦ absurd j.2 (by simp)

/-- The piecewise-constant left-endpoint step function
$s_P(t) = \sum_{j=0}^{|P|-2} g(t_j)\,\mathbf{1}_{(t_j, t_{j+1}]}(t)$ over $P \subseteq [0, 1]$. -/
noncomputable def unitPartitionStep (P : Finset (Set.Icc (0 : ℝ) 1)) (g : ℝ → ℝ) : ℝ → ℝ :=
  fun t ↦ ∑ j : Fin (P.card - 1),
    (Set.Ioc (unitPartitionLeftNode P j) (unitPartitionRightNode P j)).indicator
      (fun _ ↦ g (unitPartitionLeftNode P j)) t

/-- Definitional equality for `Ultrafilter.unitPartitionStep`. -/
lemma unitPartitionStep_def (P : Finset (Set.Icc (0 : ℝ) 1)) (g : ℝ → ℝ) :
    unitPartitionStep P g = fun t ↦ ∑ j : Fin (P.card - 1),
      (Set.Ioc (unitPartitionLeftNode P j) (unitPartitionRightNode P j)).indicator
        (fun _ ↦ g (unitPartitionLeftNode P j)) t := rfl

/-- Pointwise evaluation of `Ultrafilter.unitPartitionStep`. -/
@[simp, grind =] lemma unitPartitionStep_apply (P : Finset (Set.Icc (0 : ℝ) 1)) (g : ℝ → ℝ)
    (t : ℝ) :
    unitPartitionStep P g t = ∑ j : Fin (P.card - 1),
      (Set.Ioc (unitPartitionLeftNode P j) (unitPartitionRightNode P j)).indicator
        (fun _ ↦ g (unitPartitionLeftNode P j)) t := rfl

/-- Strict inequality $t_j < t_{j+1}$ between consecutive sorted nodes of $P \subseteq [0, 1]$. -/
theorem unitPartitionLeftNode_lt_rightNode (P : Finset (Set.Icc (0 : ℝ) 1))
    (j : Fin (P.card - 1)) :
    unitPartitionLeftNode P j < unitPartitionRightNode P j :=
  Subtype.coe_lt_coe.mpr ((P.orderEmbOfFin rfl).strictMono (Nat.lt_succ_self j.1))

/-- Every subinterval length $t_{j+1} - t_j$ is bounded above by `Ultrafilter.unitPartitionMesh`. -/
theorem sub_le_unitPartitionMesh (P : Finset (Set.Icc (0 : ℝ) 1)) (j : Fin (P.card - 1)) :
    unitPartitionRightNode P j - unitPartitionLeftNode P j ≤ unitPartitionMesh P := by
  have hne : (Finset.univ : Finset (Fin (P.card - 1))).Nonempty := ⟨j, Finset.mem_univ j⟩
  rw [unitPartitionMesh_def, dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.le_sup'
    (fun k ↦ unitPartitionRightNode P k - unitPartitionLeftNode P k) (Finset.mem_univ j)

/-- `Ultrafilter.unitPartitionMesh` is nonnegative for every finite subset $P \subseteq [0, 1]$. -/
theorem unitPartitionMesh_nonneg (P : Finset (Set.Icc (0 : ℝ) 1)) : 0 ≤ unitPartitionMesh P := by
  by_cases hne : (Finset.univ : Finset (Fin (P.card - 1))).Nonempty
  · obtain ⟨j, -⟩ := hne
    exact (sub_pos.mpr (unitPartitionLeftNode_lt_rightNode P j)).le.trans
      (sub_le_unitPartitionMesh P j)
  · simp [unitPartitionMesh_def, hne]

/-- Pairwise disjointness of the half-open subintervals $(t_j, t_{j+1}]$ of $P \subseteq [0, 1]$. -/
theorem pairwise_disjoint_Ioc_unitPartition (P : Finset (Set.Icc (0 : ℝ) 1)) :
    Pairwise (Disjoint on fun j : Fin (P.card - 1) ↦
      Set.Ioc (unitPartitionLeftNode P j) (unitPartitionRightNode P j)) := by
  have haux : ∀ {j₁ j₂ : Fin (P.card - 1)}, j₁ < j₂ →
      Disjoint (Set.Ioc (unitPartitionLeftNode P j₁) (unitPartitionRightNode P j₁))
        (Set.Ioc (unitPartitionLeftNode P j₂) (unitPartitionRightNode P j₂)) := fun {j₁ j₂} hlt ↦
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ not_lt_of_ge
      (hx₁.2.trans (Subtype.coe_le_coe.mpr
        ((P.orderEmbOfFin rfl).monotone (Nat.succ_le_of_lt hlt)))) hx₂.1
  exact fun _ _ hne ↦ (lt_or_gt_of_ne hne).elim haux fun hgt ↦ (haux hgt).symm

/-- When $0, 1 \in P$, every $t \in (0, 1]$ belongs to $(t_j, t_{j+1}]$ for some $j$. -/
theorem exists_mem_Ioc_unitPartition {P : Finset (Set.Icc (0 : ℝ) 1)}
    (h0 : (0 : Set.Icc (0 : ℝ) 1) ∈ P) (h1 : (1 : Set.Icc (0 : ℝ) 1) ∈ P)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ j : Fin (P.card - 1),
      t ∈ Set.Ioc (unitPartitionLeftNode P j) (unitPartitionRightNode P j) := by
  have hcard : 2 ≤ P.card := Finset.one_lt_card_iff.mpr ⟨0, 1, h0, h1, zero_ne_one⟩
  let e := P.orderEmbOfFin rfl
  have he0 : (e ⟨0, by omega⟩).1 = 0 := by
    obtain ⟨k0, hk0⟩ : (0 : Set.Icc (0 : ℝ) 1) ∈ Set.range e := P.range_orderEmbOfFin rfl ▸ h0
    have hle : (e ⟨0, by omega⟩).1 ≤ (e k0).1 := Subtype.coe_le_coe.mpr (e.monotone (Nat.zero_le _))
    rw [hk0] at hle
    exact le_antisymm hle (e ⟨0, by omega⟩).2.1
  have he1 : (e ⟨P.card - 1, by omega⟩).1 = 1 := by
    obtain ⟨k1, hk1⟩ : (1 : Set.Icc (0 : ℝ) 1) ∈ Set.range e := P.range_orderEmbOfFin rfl ▸ h1
    have hk1_lt : k1.1 < P.card := k1.2
    have h1' : k1 ≤ ⟨P.card - 1, by omega⟩ := Fin.le_iff_val_le_val.mpr (by dsimp only; omega)
    have hle := Subtype.coe_le_coe.mpr (e.monotone h1')
    rw [hk1] at hle
    exact le_antisymm (e ⟨P.card - 1, by omega⟩).2.2 hle
  let S : Finset (Fin P.card) := Finset.univ.filter (fun k ↦ (e k).1 < t)
  have hS_ne : S.Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he0.trans_lt ht.1⟩⟩
  let k₀ : Fin P.card := S.max' hS_ne
  have hk₀_lt : (e k₀).1 < t := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
  have hk₀_ne_last : k₀.1 < P.card - 1 := by
    by_contra hge
    have := k₀.2
    rw [show k₀ = ⟨P.card - 1, by omega⟩ from Fin.ext (by dsimp; omega), he1] at hk₀_lt
    exact not_lt_of_ge ht.2 hk₀_lt
  refine ⟨⟨k₀.1, by omega⟩, hk₀_lt, ?_⟩
  by_contra hgt
  have : k₀.1 + 1 ≤ k₀.1 := Fin.le_iff_val_le_val.mp <|
    Finset.le_max' S _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hgt⟩)
  omega

/-- Step-function Stieltjes integral identity:
$\int_{(0, 1]} s_P\,d\mu_F = \sum_j g(t_j)\,(F(t_{j+1}) - F(t_j))$. -/
theorem setIntegral_unitPartitionStep_eq_leftRiemannStieltjesSum
    (P : Finset (Set.Icc (0 : ℝ) 1)) (g : ℝ → ℝ) (F : StieltjesFunction ℝ) :
    ∫ t in Set.Ioc (0 : ℝ) 1, unitPartitionStep P g t ∂F.measure =
      leftRiemannStieltjesSum P g F := by
  have hsub : ∀ j : Fin (P.card - 1),
      Set.Ioc (unitPartitionLeftNode P j) (unitPartitionRightNode P j) ⊆ Set.Ioc (0 : ℝ) 1 :=
    fun j _ hx ↦ ⟨(P.orderEmbOfFin rfl ⟨j.1, by omega⟩).2.1.trans_lt hx.1,
      hx.2.trans (P.orderEmbOfFin rfl ⟨j.1 + 1, by omega⟩).2.2⟩
  have hint : ∀ j : Fin (P.card - 1), Integrable
      ((Set.Ioc (unitPartitionLeftNode P j) (unitPartitionRightNode P j)).indicator
        (fun _ ↦ g (unitPartitionLeftNode P j))) (F.measure.restrict (Set.Ioc (0 : ℝ) 1)) :=
    fun j ↦ (integrableOn_const (hs := by
      rw [Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_left.mpr (hsub j), F.measure_Ioc]
      exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Ioc
  simp_rw [unitPartitionStep_apply]
  rw [leftRiemannStieltjesSum_def, integral_finsetSum _ fun j _ ↦ hint j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr (hsub j), setIntegral_const, smul_eq_mul, mul_comm, measureReal_def,
    F.measure_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (F.mono (unitPartitionLeftNode_lt_rightNode P j).le))]

/-- Sequential left-endpoint Riemann–Stieltjes convergence via Lebesgue's dominated convergence
theorem for bounded $g$ on $[0, 1]$ with left limits $g_-$ on $(0, 1]$. -/
theorem tendsto_leftRiemannStieltjesSum_seq {P : ℕ → Finset (Set.Icc (0 : ℝ) 1)}
    (h0 : ∀ n, (0 : Set.Icc (0 : ℝ) 1) ∈ P n) (h1 : ∀ n, (1 : Set.Icc (0 : ℝ) 1) ∈ P n)
    (hmesh : Tendsto (fun n ↦ unitPartitionMesh (P n)) atTop (𝓝 0))
    {g g_left : ℝ → ℝ} {C : ℝ} (hC : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ C)
    (hleft : ∀ t ∈ Set.Ioc (0 : ℝ) 1, Tendsto g (𝓝[<] t) (𝓝 (g_left t)))
    (F : StieltjesFunction ℝ) :
    Tendsto (fun n ↦ leftRiemannStieltjesSum (P n) g F) atTop
      (𝓝 (∫ t in Set.Ioc (0 : ℝ) 1, g_left t ∂F.measure)) := by
  have hstep_val : ∀ (n : ℕ) {t : ℝ} (j₀ : Fin ((P n).card - 1)),
      t ∈ Set.Ioc (unitPartitionLeftNode (P n) j₀) (unitPartitionRightNode (P n) j₀) →
      unitPartitionStep (P n) g t = g (unitPartitionLeftNode (P n) j₀) := fun n {t} j₀ hj₀ ↦ by
    rw [unitPartitionStep_apply, Finset.sum_eq_single j₀ (fun j _ hne ↦ Set.indicator_of_notMem
      (Set.disjoint_left.mp (pairwise_disjoint_Ioc_unitPartition (P n) hne.symm) hj₀) _)
      fun h ↦ absurd (Finset.mem_univ j₀) h, Set.indicator_of_mem hj₀]
  simp_rw [← setIntegral_unitPartitionStep_eq_leftRiemannStieltjesSum]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
    (fun n ↦ (Finset.measurable_sum _ fun _ _ ↦
      measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable)
    (integrableOn_const (hs := by rw [F.measure_Ioc]; exact ENNReal.ofReal_ne_top))
    (fun n ↦ (ae_restrict_iff' measurableSet_Ioc).mpr <| ae_of_all _ fun t ht ↦ ?_)
    ((ae_restrict_iff' measurableSet_Ioc).mpr <| ae_of_all _ fun t ht ↦ ?_)
  · obtain ⟨j₀, hj₀⟩ := exists_mem_Ioc_unitPartition (h0 n) (h1 n) ht
    rw [Real.norm_eq_abs, hstep_val n j₀ hj₀]
    exact hC _ ((P n).orderEmbOfFin rfl ⟨j₀.1, by omega⟩).2
  · choose jn hjn using fun n ↦ exists_mem_Ioc_unitPartition (h0 n) (h1 n) ht
    rw [show (fun n ↦ unitPartitionStep (P n) g t) =
        fun n ↦ g (unitPartitionLeftNode (P n) (jn n)) from
      funext fun n ↦ hstep_val n (jn n) (hjn n)]
    refine (hleft t ht).comp (tendsto_nhdsWithin_iff.mpr ⟨Metric.tendsto_atTop.mpr fun ε hε ↦ ?_,
      Eventually.of_forall fun n ↦ (hjn n).1⟩)
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hmesh) ε hε
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have hm_lt : unitPartitionMesh (P n) < ε := by
      simpa [Real.dist_eq, abs_of_nonneg (unitPartitionMesh_nonneg (P n))] using hN₀ n hn
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr (hjn n).1)]
    exact ((sub_le_sub_right (hjn n).2 _).trans
      (sub_le_unitPartitionMesh (P n) (jn n))).trans_lt hm_lt

/-- Uniform $\varepsilon$-$\delta$ mesh bound for left-endpoint Riemann–Stieltjes sums over finite
subsets $P \subseteq [0, 1]$ containing $0$ and $1$. -/
theorem exists_pos_forall_abs_leftRiemannStieltjesSum_sub_lt
    {g g_left : ℝ → ℝ} {C : ℝ} (hC : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ C)
    (hleft : ∀ t ∈ Set.Ioc (0 : ℝ) 1, Tendsto g (𝓝[<] t) (𝓝 (g_left t)))
    (F : StieltjesFunction ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ P : Finset (Set.Icc (0 : ℝ) 1),
      (0 : Set.Icc (0 : ℝ) 1) ∈ P → (1 : Set.Icc (0 : ℝ) 1) ∈ P → unitPartitionMesh P < δ →
      |leftRiemannStieltjesSum P g F - ∫ t in Set.Ioc (0 : ℝ) 1, g_left t ∂F.measure| < ε := by
  by_contra hnot
  push Not at hnot
  choose Pn h0 h1 hm herr using fun n : ℕ ↦ hnot (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp (tendsto_leftRiemannStieltjesSum_seq h0 h1
    (squeeze_zero (fun n ↦ unitPartitionMesh_nonneg _) (fun n ↦ (hm n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat) hC hleft F)) ε hε
  exact not_lt_of_ge (herr N₀) (Real.dist_eq _ _ ▸ hN₀ N₀ le_rfl)

/-- Filter-general left-endpoint Riemann–Stieltjes convergence along any filter where $0, 1 \in P_i$
eventually and $\mathrm{mesh}(P_i) \to 0$. -/
theorem tendsto_leftRiemannStieltjesSum_of_tendsto_mesh {ι : Type*} {l : Filter ι}
    {P : ι → Finset (Set.Icc (0 : ℝ) 1)}
    (h01 : ∀ᶠ i in l, (0 : Set.Icc (0 : ℝ) 1) ∈ P i ∧ (1 : Set.Icc (0 : ℝ) 1) ∈ P i)
    (hmesh : Tendsto (fun i ↦ unitPartitionMesh (P i)) l (𝓝 0))
    {g g_left : ℝ → ℝ} {C : ℝ} (hC : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ C)
    (hleft : ∀ t ∈ Set.Ioc (0 : ℝ) 1, Tendsto g (𝓝[<] t) (𝓝 (g_left t)))
    (F : StieltjesFunction ℝ) :
    Tendsto (fun i ↦ leftRiemannStieltjesSum (P i) g F) l
      (𝓝 (∫ t in Set.Ioc (0 : ℝ) 1, g_left t ∂F.measure)) :=
  Metric.tendsto_nhds.mpr fun ε hε ↦ by
    obtain ⟨δ, hδ, hbound⟩ := exists_pos_forall_abs_leftRiemannStieltjesSum_sub_lt hC hleft F hε
    refine (h01.and (((Metric.tendsto_nhds.mp hmesh) δ hδ).mono fun i hi ↦ by
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (unitPartitionMesh_nonneg (P i))] at hi)).mono
      fun i ⟨⟨h0i, h1i⟩, hmi⟩ ↦ Real.dist_eq _ _ ▸ hbound (P i) h0i h1i hmi

/-- Infinitesimal proximity of left-endpoint Riemann–Stieltjes sums to
^*(\int_{(0, 1]} g_-\,d\mu_F)$ in any ultrapower where $0, 1 \in P_i$ eventually and the mesh is
infinitesimal. -/
theorem infinitesimallyClose_leftRiemannStieltjesSum {I : Type*} (U : Ultrafilter I)
    {P : I → Finset (Set.Icc (0 : ℝ) 1)}
    (h01 : ∀ᶠ i in (U : Filter I), (0 : Set.Icc (0 : ℝ) 1) ∈ P i ∧ (1 : Set.Icc (0 : ℝ) 1) ∈ P i)
    (hmesh : U.InfinitesimallyClose ((fun i ↦ unitPartitionMesh (P i)) : Germ (U : Filter I) ℝ) 0)
    {g g_left : ℝ → ℝ} {C : ℝ} (hC : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ C)
    (hleft : ∀ t ∈ Set.Ioc (0 : ℝ) 1, Tendsto g (𝓝[<] t) (𝓝 (g_left t)))
    (F : StieltjesFunction ℝ) :
    U.InfinitesimallyClose ((fun i ↦ leftRiemannStieltjesSum (P i) g F) : Germ (U : Filter I) ℝ)
      ((∫ t in Set.Ioc (0 : ℝ) 1, g_left t ∂F.measure : ℝ) : Germ (U : Filter I) ℝ) :=
  have hzero : ((0 : ℝ) : Germ (U : Filter I) ℝ) = 0 := rfl
  (PaperLib.Ultrafilter.infinitesimallyClose_coe_const_iff_tendsto U _ _).mpr <|
    tendsto_leftRiemannStieltjesSum_of_tendsto_mesh h01
      ((PaperLib.Ultrafilter.infinitesimallyClose_coe_const_iff_tendsto U
          (fun i ↦ unitPartitionMesh (P i)) 0).mp
        (hzero ▸ hmesh)) hC hleft F

/-- Uniform grid point $k / (n + 1) \in [0, 1]$ for $0 \le k \le n + 1$. -/
noncomputable def unitGridPoint (n : ℕ) (k : Fin (n + 2)) : Set.Icc (0 : ℝ) 1 :=
  ⟨(k.1 : ℝ) / ((n : ℝ) + 1), by positivity, (div_le_one (by positivity)).mpr <| by
    have : k.1 ≤ n + 1 := Nat.le_of_lt_succ k.2
    exact_mod_cast this⟩

/-- Definitional unfolding of `Ultrafilter.unitGridPoint`. -/
@[grind =] lemma unitGridPoint_def (n : ℕ) (k : Fin (n + 2)) :
    unitGridPoint n k = ⟨(k.1 : ℝ) / ((n : ℝ) + 1), by positivity,
      (div_le_one (by positivity)).mpr <| by
        have : k.1 ≤ n + 1 := Nat.le_of_lt_succ k.2
        exact_mod_cast this⟩ := rfl

/-- Underlying real coordinate of `Ultrafilter.unitGridPoint`. -/
@[simp, grind =] lemma coe_unitGridPoint (n : ℕ) (k : Fin (n + 2)) :
    (unitGridPoint n k : ℝ) = (k.1 : ℝ) / ((n : ℝ) + 1) := rfl

/-- Stagewise finite partition $P_i = i \cup \{k / (|i| + 1) : 0 \le k \le |i| + 1\} \subseteq
[0, 1]$. -/
noncomputable def hyperfiniteUnitPartitionStage
    (i : Finset (Set.Icc (0 : ℝ) 1)) : Finset (Set.Icc (0 : ℝ) 1) :=
  i ∪ Finset.univ.image (unitGridPoint i.card)

/-- Definitional equality for `Ultrafilter.hyperfiniteUnitPartitionStage`. -/
lemma hyperfiniteUnitPartitionStage_def (i : Finset (Set.Icc (0 : ℝ) 1)) :
    hyperfiniteUnitPartitionStage i = i ∪ Finset.univ.image (unitGridPoint i.card) := rfl

/-- Membership characterization for `Ultrafilter.hyperfiniteUnitPartitionStage`. -/
@[simp, grind =] lemma mem_hyperfiniteUnitPartitionStage_iff
    (i : Finset (Set.Icc (0 : ℝ) 1)) (t : Set.Icc (0 : ℝ) 1) :
    t ∈ hyperfiniteUnitPartitionStage i ↔
      t ∈ i ∨ ∃ k : Fin (i.card + 2), unitGridPoint i.card k = t := by
  simp [hyperfiniteUnitPartitionStage_def]

/-- The canonical hyperfinite unit partition $[i \mapsto P_i]$ of $[0, 1]$ over
`Ultrafilter.directedUltrafilter`. -/
noncomputable def hyperfiniteUnitPartition :
    HyperfiniteSet (directedUltrafilter (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1) :=
  (hyperfiniteUnitPartitionStage :
    Germ (directedUltrafilter (Set.Icc (0 : ℝ) 1) : Filter (Finset (Set.Icc (0 : ℝ) 1))) _)

/-- Definitional unfolding of `Ultrafilter.hyperfiniteUnitPartition`. -/
@[grind =] lemma hyperfiniteUnitPartition_def :
    hyperfiniteUnitPartition =
      (hyperfiniteUnitPartitionStage :
        Germ (directedUltrafilter (Set.Icc (0 : ℝ) 1) : Filter (Finset (Set.Icc (0 : ℝ) 1))) _) :=
  rfl

/-- Underlying internal set of `Ultrafilter.hyperfiniteUnitPartition`. -/
@[simp, grind =] lemma toInternalSet_hyperfiniteUnitPartition :
    hyperfiniteUnitPartition.toInternalSet =
      ((fun i ↦ (hyperfiniteUnitPartitionStage i : Set (Set.Icc (0 : ℝ) 1))) :
        Germ (directedUltrafilter (Set.Icc (0 : ℝ) 1) : Filter (Finset (Set.Icc (0 : ℝ) 1))) _) :=
  HyperfiniteSet.toInternalSet_coe hyperfiniteUnitPartitionStage

/-- Every stage $P_i$ of `Ultrafilter.hyperfiniteUnitPartitionStage` contains $0$. -/
theorem zero_mem_hyperfiniteUnitPartitionStage (i : Finset (Set.Icc (0 : ℝ) 1)) :
    (0 : Set.Icc (0 : ℝ) 1) ∈ hyperfiniteUnitPartitionStage i :=
  (mem_hyperfiniteUnitPartitionStage_iff i 0).mpr (Or.inr ⟨⟨0, by omega⟩, Subtype.ext (by simp)⟩)

/-- Every stage $P_i$ of `Ultrafilter.hyperfiniteUnitPartitionStage` contains $1$. -/
theorem one_mem_hyperfiniteUnitPartitionStage (i : Finset (Set.Icc (0 : ℝ) 1)) :
    (1 : Set.Icc (0 : ℝ) 1) ∈ hyperfiniteUnitPartitionStage i :=
  (mem_hyperfiniteUnitPartitionStage_iff i 1).mpr (Or.inr ⟨⟨i.card + 1, by omega⟩, Subtype.ext <| by
    simp only [coe_unitGridPoint, Nat.cast_add, Nat.cast_one, Set.Icc.coe_one]
    exact div_self (by positivity)⟩)

/-- Every standard point $t \in [0, 1]$ belongs to `Ultrafilter.hyperfiniteUnitPartitionStage`
eventually along `Ultrafilter.directedUltrafilter`. -/
theorem eventually_mem_hyperfiniteUnitPartitionStage (t : Set.Icc (0 : ℝ) 1) :
    ∀ᶠ i in (directedUltrafilter (Set.Icc (0 : ℝ) 1) : Filter (Finset (Set.Icc (0 : ℝ) 1))),
      t ∈ hyperfiniteUnitPartitionStage i :=
  (eventually_mem_directedUltrafilter t).mono fun _ hti ↦ Finset.mem_union_left _ hti

/-- Every standard point $t \in [0, 1]$ belongs internally to
`Ultrafilter.hyperfiniteUnitPartition`. -/
theorem internalMem_const_hyperfiniteUnitPartition (t : Set.Icc (0 : ℝ) 1) :
    InternalMem (directedUltrafilter (Set.Icc (0 : ℝ) 1))
      (t : Germ (directedUltrafilter (Set.Icc (0 : ℝ) 1) :
        Filter (Finset (Set.Icc (0 : ℝ) 1))) (Set.Icc (0 : ℝ) 1))
      hyperfiniteUnitPartition.toInternalSet := by
  rw [toInternalSet_hyperfiniteUnitPartition]
  exact internalMem_coe.mpr
    ((eventually_mem_hyperfiniteUnitPartitionStage t).mono fun _ hti ↦ Finset.mem_coe.mpr hti)

/-- Stagewise mesh bound $\mathrm{mesh}(P_i) \le 1 / (|i| + 1)$ for every finite subset
$i \subseteq [0, 1]$. -/
theorem unitPartitionMesh_hyperfiniteUnitPartitionStage_le (i : Finset (Set.Icc (0 : ℝ) 1)) :
    unitPartitionMesh (hyperfiniteUnitPartitionStage i) ≤ 1 / ((i.card : ℝ) + 1) := by
  let P := hyperfiniteUnitPartitionStage i
  by_cases hne : (Finset.univ : Finset (Fin (P.card - 1))).Nonempty
  · rw [unitPartitionMesh_def, dite_eq_left_of_eq_true (eq_true hne), Finset.sup'_le_iff]
    intro (j : Fin (P.card - 1)) _
    have hj_bound : j.1 < P.card - 1 := j.2
    let l := unitPartitionLeftNode P j
    let r := unitPartitionRightNode P j
    let N : ℕ := i.card + 1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hl_nn : 0 ≤ l := (P.orderEmbOfFin rfl ⟨j.1, by omega⟩).2.1
    have hl_lt1 : l < 1 := (unitPartitionLeftNode_lt_rightNode P j).trans_le
      (P.orderEmbOfFin rfl ⟨j.1 + 1, by omega⟩).2.2
    let k : ℕ := ⌊l * (N : ℝ)⌋₊
    have hk_lt_N : k < N := (Nat.floor_lt (mul_nonneg hl_nn hN_pos.le)).mpr (by nlinarith)
    let x_grid : Set.Icc (0 : ℝ) 1 := unitGridPoint i.card ⟨k + 1, by omega⟩
    have hx_eq : x_grid.1 = ((k : ℝ) + 1) / (N : ℝ) := by simp [x_grid, N]
    have hl_lt_x : l < x_grid.1 := by
      rw [hx_eq, lt_div_iff₀ hN_pos]
      linarith [Nat.lt_floor_add_one (l * (N : ℝ))]
    obtain ⟨m_idx, hm_eq⟩ : x_grid ∈ Set.range (P.orderEmbOfFin rfl) := P.range_orderEmbOfFin rfl ▸
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have hj_lt_val : j.1 < m_idx.1 := Fin.lt_def.mp <| by
      by_contra hge
      exact not_lt_of_ge (hm_eq ▸ Subtype.coe_le_coe.mpr
        ((P.orderEmbOfFin rfl).monotone (le_of_not_gt hge))) hl_lt_x
    have hr_le_x : r ≤ x_grid.1 := hm_eq ▸ Subtype.coe_le_coe.mpr
      ((P.orderEmbOfFin rfl).monotone (Fin.le_iff_val_le_val.mpr (by dsimp only; omega)))
    have hk_le_l := (div_le_iff₀ hN_pos).mpr (Nat.floor_le (mul_nonneg hl_nn hN_pos.le))
    have hN_eq : (N : ℝ) = (i.card : ℝ) + 1 := by dsimp [N]; push_cast; rfl
    rw [hx_eq] at hr_le_x
    rw [← hN_eq]
    linarith [add_div (k : ℝ) 1 (N : ℝ)]
  · rw [unitPartitionMesh_def, dite_eq_right_of_eq_false (eq_false hne)]
    positivity

/-- Convergence $\mathrm{mesh}(P_i) \to 0$ along `Ultrafilter.directedUltrafilter`. -/
theorem tendsto_mesh_hyperfiniteUnitPartitionStage :
    Tendsto (fun i ↦ unitPartitionMesh (hyperfiniteUnitPartitionStage i))
      (directedUltrafilter (Set.Icc (0 : ℝ) 1)) (𝓝 0) :=
  Metric.tendsto_nhds.mpr fun ε hε ↦ by
    obtain ⟨M, hM_gt⟩ := exists_nat_gt (1 / ε)
    have hM_pos : 0 < M := Nat.cast_pos.mp ((div_pos one_pos hε).trans hM_gt)
    let F_set : Finset (Set.Icc (0 : ℝ) 1) := (Finset.range M).attach.image fun ⟨k, hk⟩ ↦
      unitGridPoint M ⟨k, by have := Finset.mem_range.mp hk; omega⟩
    have hF_card : F_set.card = M := by
      rw [Finset.card_image_of_injOn, Finset.card_attach, Finset.card_range]
      intro ⟨k₁, _⟩ _ ⟨k₂, _⟩ _ heq
      have hval := congrArg Subtype.val heq
      simp only [coe_unitGridPoint] at hval
      exact Subtype.ext
        (Nat.cast_injective ((div_left_inj₀ (by positivity : (M : ℝ) + 1 ≠ 0)).mp hval))
    refine (eventually_directedUltrafilter_of_atTop
      (eventually_atTop.mpr ⟨F_set, fun i hi ↦ hF_card ▸ Finset.card_le_card hi⟩)).mono
      fun i hcard ↦ ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (unitPartitionMesh_nonneg _)]
    have h2 : 1 / ((i.card : ℝ) + 1) ≤ 1 / (M : ℝ) := one_div_le_one_div_of_le
      (Nat.cast_pos.mpr hM_pos) (by linarith [show (M : ℝ) ≤ i.card from Nat.cast_le.mpr hcard])
    have h3 : 1 / (M : ℝ) < ε := (div_lt_iff₀ (Nat.cast_pos.mpr hM_pos)).mpr
      (((div_lt_iff₀ hε).mp hM_gt).trans_eq (mul_comm _ _))
    linarith [unitPartitionMesh_hyperfiniteUnitPartitionStage_le i]

/-- The mesh germ $[\mathrm{mesh}(P_i)]$ over `Ultrafilter.directedUltrafilter` is infinitesimally
close to $0$. -/
theorem infinitesimallyClose_mesh_hyperfiniteUnitPartitionStage :
    (directedUltrafilter (Set.Icc (0 : ℝ) 1)).InfinitesimallyClose
      ((fun i ↦ unitPartitionMesh (hyperfiniteUnitPartitionStage i)) :
        Germ (directedUltrafilter (Set.Icc (0 : ℝ) 1) : Filter (Finset (Set.Icc (0 : ℝ) 1))) ℝ)
      0 :=
  (PaperLib.Ultrafilter.infinitesimallyClose_coe_const_iff_tendsto
      (directedUltrafilter (Set.Icc (0 : ℝ) 1))
      (fun i ↦ unitPartitionMesh (hyperfiniteUnitPartitionStage i)) 0).mpr
    tendsto_mesh_hyperfiniteUnitPartitionStage

/-- Left-endpoint Riemann–Stieltjes representation of $\int_{(0, 1]} g_-\,d\mu_F$ up to
infinitesimals over `Ultrafilter.hyperfiniteUnitPartitionStage`. -/
theorem infinitesimallyClose_leftRiemannStieltjesSum_hyperfiniteUnitPartitionStage
    {g g_left : ℝ → ℝ} {C : ℝ} (hC : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ C)
    (hleft : ∀ t ∈ Set.Ioc (0 : ℝ) 1, Tendsto g (𝓝[<] t) (𝓝 (g_left t)))
    (F : StieltjesFunction ℝ) :
    (directedUltrafilter (Set.Icc (0 : ℝ) 1)).InfinitesimallyClose
      ((fun i ↦ leftRiemannStieltjesSum (hyperfiniteUnitPartitionStage i) g F) :
        Germ (directedUltrafilter (Set.Icc (0 : ℝ) 1) : Filter (Finset (Set.Icc (0 : ℝ) 1))) ℝ)
      ((∫ t in Set.Ioc (0 : ℝ) 1, g_left t ∂F.measure : ℝ) :
        Germ (directedUltrafilter (Set.Icc (0 : ℝ) 1) : Filter (Finset (Set.Icc (0 : ℝ) 1))) ℝ) :=
  infinitesimallyClose_leftRiemannStieltjesSum (directedUltrafilter (Set.Icc (0 : ℝ) 1))
    (Eventually.of_forall fun i ↦
      ⟨zero_mem_hyperfiniteUnitPartitionStage i, one_mem_hyperfiniteUnitPartitionStage i⟩)
    infinitesimallyClose_mesh_hyperfiniteUnitPartitionStage hC hleft F

end Ultrafilter

end HyperfiniteUnitPartitions
