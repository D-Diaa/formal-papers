module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Probability.StatisticalMechanics.DirectedPolymer.Basic
public import PaperLib.Probability.Percolation.UniqueCluster
public import PaperLib.Probability.RandomWalk.LatticeWalk.Basic

import PaperLib.Probability.Percolation.KestenSupercritical
import PaperLib.Probability.Percolation.PhaseDichotomy
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Cluster Simple Random Walk and Barlow's Quenched Gaussian Heat-Kernel Lower Bound

Constructs the canonical nearest-neighbor simple random walk Markov kernel
`PaperLib.SimpleGraph.intLatticeClusterWalkKernel` ($q_\mu$) on Bernoulli bond percolation
configurations $\mu$ of $\mathbb{Z}^d$, establishes its structural properties under standard Lean
axioms, declares the atomic megatheorem
`PaperLib.SimpleGraph.barlow_quenched_heatKernel_lower_bound` (Barlow 2004, Theorem 1), derives
`@[megatheorem_corollary]` consequences, and proves two benchmarks under standard Lean axioms: full
verification of the megatheorem conclusion on $\mathbb{Z}^2$ at $p = 1$, and disproof of replacing
chemical distance by $\ell_1$-distance ($\rho = 1$) for all $d \ge 2$ and supercritical $p < 1$.

## Main definitions

- `PaperLib.SimpleGraph.intLatticeOpenNeighbors`: finite set of open nearest neighbors of a vertex
  in a bond configuration on `intLatticeGraph d`.
- `PaperLib.SimpleGraph.intLatticeClusterWalkKernel`: nearest-neighbor simple random walk Markov
  kernel on the open bond subgraph of `intLatticeGraph d` (holding at isolated vertices).

## Main results

- `PaperLib.SimpleGraph.instIsMarkovKernelIntLatticeClusterWalkKernel`,
  `PaperLib.SimpleGraph.intLatticeClusterWalkKernel_hasBoundedStepSupport`,
  `PaperLib.SimpleGraph.intLatticeClusterWalkKernel_eq_latticeWalk_of_all_open`,
  `PaperLib.SimpleGraph.intLatticeClusterWalkKernel_intLatticeBondShift`,
  `PaperLib.SimpleGraph.intLatticeClusterWalkKernel_pow_pos_of_walk`,
  `PaperLib.SimpleGraph.exists_intLatticeClusterWalkKernel_pow_pos_of_mem_uniqueInfBondCluster`,
  `PaperLib.SimpleGraph.intLatticeClusterWalkKernel_pow_apply_eq_zero_of_ne_parity`,
  `PaperLib.SimpleGraph.intLatticeClusterWalkKernel_pow_real_eq_zero_of_ne_parity`,
  `PaperLib.SimpleGraph.intLatticeClusterWalkKernel_pow_real_add_succ_eq_of_same_parity`,
  `PaperLib.SimpleGraph.intLatticeClusterWalkKernel_pow_apply_eq_zero_of_lt_intL1Dist`.
- `PaperLib.SimpleGraph.pos_and_ae_lt_top_of_stretchedExp_tail`: stretched-exponential scale tails
  imply positive tail prefactor and almost-sure finiteness on the infinite cluster.
- `PaperLib.SimpleGraph.barlow_quenched_heatKernel_lower_bound`,
  `PaperLib.SimpleGraph.barlow_single_step_lower_bound_of_same_parity`,
  `PaperLib.SimpleGraph.barlow_quenched_heatKernel_lower_bound_of_half_lt`.
- `PaperLib.SimpleGraph.binom_div_two_pow_gaussian_lower`,
  `PaperLib.SimpleGraph.intLatticeClusterWalkKernel_allTrue_dim_one_pow_real`,
  `PaperLib.SimpleGraph.intLatticeClusterWalkKernel_allTrue_dim_two_gaussian_lower`,
  `PaperLib.SimpleGraph.uniqueInfBondCluster_allTrue`,
  `PaperLib.SimpleGraph.intLatticeClusterWalkKernel_allTrue_dim_two_gaussian_lower_bound`,
  `PaperLib.SimpleGraph.not_quenched_heatKernel_lower_bound_rho_one`,
  `PaperLib.SimpleGraph.not_quenched_heatKernel_lower_bound_rho_one_of_bondCritProb_lt`.

## References

- M. T. Barlow, *Random walks on supercritical percolation clusters*, Ann. Probab. **32** (2004),
  no. 4, 3024–3084, DOI: 10.1214/009117904000000748.
- M. T. Barlow, *Random Walks and Heat Kernels on Graphs*, Cambridge University Press, 2017,
  DOI: 10.1017/9781107415690.
- R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  DOI: 10.1017/9781316672815.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph Combinatorics.Grid Filter MeasureTheory _root_.ProbabilityTheory
open PaperLib.ProbabilityTheory
open scoped ENNReal Finset Topology unitInterval

/-! ### Simple random walk kernel on a bond percolation configuration -/

section ClusterWalkKernel

/-- Nearest neighbors of `x` connected to `x` by an open bond in `μ` on `intLatticeGraph d`. -/
def intLatticeOpenNeighbors (d : ℕ) (μ : (intLatticeGraph d).BondConfig) (x : Fin d → ℤ) :
    Finset (Fin d → ℤ) :=
  (intLatticeNeighbors x).filter fun y ↦
    if h : (intLatticeGraph d).Adj x y then
      μ ⟨s(x, y), (intLatticeGraph d).mem_edgeSet.mpr h⟩ = true
    else false

/-- Definitional unfolding of `intLatticeOpenNeighbors`. -/
theorem intLatticeOpenNeighbors_def (d : ℕ) (μ : (intLatticeGraph d).BondConfig) (x : Fin d → ℤ) :
    intLatticeOpenNeighbors d μ x = (intLatticeNeighbors x).filter fun y ↦
      if h : (intLatticeGraph d).Adj x y then
        μ ⟨s(x, y), (intLatticeGraph d).mem_edgeSet.mpr h⟩ = true
      else false := by rfl

/-- Membership in `intLatticeOpenNeighbors d μ x` is adjacency in `bondOpenGraph μ`. -/
@[simp, grind =]
theorem mem_intLatticeOpenNeighbors {d : ℕ} {μ : (intLatticeGraph d).BondConfig}
    {x y : Fin d → ℤ} :
    y ∈ intLatticeOpenNeighbors d μ x ↔ ((intLatticeGraph d).bondOpenGraph μ).Adj x y := by
  rw [intLatticeOpenNeighbors_def, Finset.mem_filter, mem_intLatticeNeighbors, bondOpenGraph_adj]
  exact ⟨fun ⟨h, hμ⟩ ↦ ⟨h, by rwa [dite_eq_left h] at hμ⟩,
    fun ⟨h, hμ⟩ ↦ ⟨h, by rwa [dite_eq_left h]⟩⟩

/-- `intLatticeOpenNeighbors d μ x` is a subset of `intLatticeNeighbors x`. -/
theorem intLatticeOpenNeighbors_subset_intLatticeNeighbors (d : ℕ)
    (μ : (intLatticeGraph d).BondConfig) (x : Fin d → ℤ) :
    intLatticeOpenNeighbors d μ x ⊆ intLatticeNeighbors x := Finset.filter_subset _ _

/-- Every lattice vertex has at most `2 * d` open neighbors. -/
theorem card_intLatticeOpenNeighbors_le (d : ℕ) (μ : (intLatticeGraph d).BondConfig)
    (x : Fin d → ℤ) : (intLatticeOpenNeighbors d μ x).card ≤ 2 * d :=
  (Finset.card_le_card (intLatticeOpenNeighbors_subset_intLatticeNeighbors d μ x)).trans_eq
    (card_intLatticeNeighbors x)

/-- Adjacency in `bondOpenGraph` under a lattice bond shift `intLatticeBondShift d z μ`. -/
theorem bondOpenGraph_intLatticeBondShift_adj {d : ℕ} (z : Fin d → ℤ)
    (μ : (intLatticeGraph d).BondConfig) (u v : Fin d → ℤ) :
    ((intLatticeGraph d).bondOpenGraph (intLatticeBondShift d z μ)).Adj u v ↔
      ((intLatticeGraph d).bondOpenGraph μ).Adj (u + z) (v + z) := by
  simp only [bondOpenGraph_adj, intLatticeBondShift_apply]
  refine ⟨fun ⟨h, hμ⟩ ↦ ?_, fun ⟨h, hμ⟩ ↦ ?_⟩
  · have h' := (intLatticeTranslateIso z).map_rel_iff.mpr h
    exact ⟨h', (show intLatticeTranslateEdge d z ⟨s(u, v), (intLatticeGraph d).mem_edgeSet.mpr h⟩ =
      ⟨s(u + z, v + z), (intLatticeGraph d).mem_edgeSet.mpr h'⟩ from Subtype.ext <| by simp) ▸ hμ⟩
  · have h' := (intLatticeTranslateIso z).map_rel_iff.mp h
    exact ⟨h', (show ⟨s(u + z, v + z), (intLatticeGraph d).mem_edgeSet.mpr h⟩ =
      intLatticeTranslateEdge d z ⟨s(u, v), (intLatticeGraph d).mem_edgeSet.mpr h'⟩ from
        Subtype.ext <| by simp) ▸ hμ⟩

/-- Shifting a bond configuration by `z` translates `intLatticeOpenNeighbors` by `-z`. -/
theorem intLatticeOpenNeighbors_intLatticeBondShift (d : ℕ) (z : Fin d → ℤ)
    (μ : (intLatticeGraph d).BondConfig) (x : Fin d → ℤ) :
    intLatticeOpenNeighbors d (intLatticeBondShift d z μ) x =
      (intLatticeOpenNeighbors d μ (x + z)).image (fun y ↦ y - z) := by
  ext y; simp only [mem_intLatticeOpenNeighbors, Finset.mem_image,
    bondOpenGraph_intLatticeBondShift_adj]
  exact ⟨fun h ↦ ⟨y + z, h, add_sub_cancel_right y z⟩, fun ⟨_, hw, hwy⟩ ↦ by simpa [← hwy] using hw⟩

/-- If all lattice edges at `x` are open, `intLatticeOpenNeighbors` equals
`intLatticeNeighbors`. -/
theorem intLatticeOpenNeighbors_eq_intLatticeNeighbors_of_all_open {d : ℕ}
    {μ : (intLatticeGraph d).BondConfig} {x : Fin d → ℤ}
    (hopen : ∀ y, (h : (intLatticeGraph d).Adj x y) →
      μ ⟨s(x, y), (intLatticeGraph d).mem_edgeSet.mpr h⟩ = true) :
    intLatticeOpenNeighbors d μ x = intLatticeNeighbors x := by
  ext y; simp only [mem_intLatticeOpenNeighbors, bondOpenGraph_adj, mem_intLatticeNeighbors]
  exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, hopen y h⟩⟩

/-- Every vertex in an infinite open bond cluster has at least one open neighbor. -/
theorem intLatticeOpenNeighbors_nonempty_of_mem_uniqueInfBondCluster {d : ℕ}
    {μ : (intLatticeGraph d).BondConfig} {x : Fin d → ℤ}
    (hx : x ∈ (intLatticeGraph d).uniqueInfBondCluster μ) :
    (intLatticeOpenNeighbors d μ x).Nonempty := by
  obtain ⟨y, hy_mem, hy_ne⟩ :=
    ((mem_uniqueInfBondCluster _ μ x).mp hx |>.sdiff (Set.finite_singleton x)).nonempty
  obtain ⟨w⟩ := (mem_bondCluster _ μ x y).mp hy_mem
  cases w with
  | nil => exact absurd rfl hy_ne
  | cons hadj _ => exact ⟨_, mem_intLatticeOpenNeighbors.mpr hadj⟩

/-- Simple random walk Markov kernel $q_\mu$ on a bond percolation configuration $\mu$: jump
uniformly to an open neighbor if one exists, and stay at $x$ otherwise. -/
noncomputable def intLatticeClusterWalkKernel (d : ℕ) (μ : (intLatticeGraph d).BondConfig) :
    Kernel (Fin d → ℤ) (Fin d → ℤ) :=
  ⟨fun x ↦ if (intLatticeOpenNeighbors d μ x).Nonempty then
        ((intLatticeOpenNeighbors d μ x).card : ℝ≥0∞)⁻¹ •
          ∑ y ∈ intLatticeOpenNeighbors d μ x, Measure.dirac y
      else Measure.dirac x, Measurable.of_discrete⟩

/-- Definitional expansion of `intLatticeClusterWalkKernel` at a lattice vertex `x`. -/
theorem intLatticeClusterWalkKernel_def (d : ℕ) (μ : (intLatticeGraph d).BondConfig)
    (x : Fin d → ℤ) :
    intLatticeClusterWalkKernel d μ x = if (intLatticeOpenNeighbors d μ x).Nonempty then
      ((intLatticeOpenNeighbors d μ x).card : ℝ≥0∞)⁻¹ •
        ∑ y ∈ intLatticeOpenNeighbors d μ x, Measure.dirac y
    else Measure.dirac x := by rfl

/-- Evaluation of `intLatticeClusterWalkKernel d μ x` when `x` has an open neighbor. -/
theorem intLatticeClusterWalkKernel_apply_of_nonempty {d : ℕ} {μ : (intLatticeGraph d).BondConfig}
    {x : Fin d → ℤ} (hne : (intLatticeOpenNeighbors d μ x).Nonempty) :
    intLatticeClusterWalkKernel d μ x = ((intLatticeOpenNeighbors d μ x).card : ℝ≥0∞)⁻¹ •
      ∑ y ∈ intLatticeOpenNeighbors d μ x, Measure.dirac y := by
  rw [intLatticeClusterWalkKernel_def, ite_eq_left hne]

/-- Evaluation of `intLatticeClusterWalkKernel d μ x` when `x` has no open neighbors. -/
theorem intLatticeClusterWalkKernel_apply_of_empty {d : ℕ} {μ : (intLatticeGraph d).BondConfig}
    {x : Fin d → ℤ} (hempty : intLatticeOpenNeighbors d μ x = ∅) :
    intLatticeClusterWalkKernel d μ x = Measure.dirac x := by
  rw [intLatticeClusterWalkKernel_def, ite_eq_right (by simp [hempty])]

/-- `intLatticeClusterWalkKernel d μ` is a Markov transition kernel for every `d` and `μ`. -/
instance instIsMarkovKernelIntLatticeClusterWalkKernel (d : ℕ)
    (μ : (intLatticeGraph d).BondConfig) : IsMarkovKernel (intLatticeClusterWalkKernel d μ) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩; rw [intLatticeClusterWalkKernel_def]; split_ifs with hne
  · simp only [smul_apply, smul_eq_mul, sum_apply, Measure.dirac_apply_of_mem, Set.mem_univ,
      Finset.sum_const, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hne.card_ne_zero) (ENNReal.natCast_ne_top _)
  · simp

/-- `intLatticeClusterWalkKernel d μ` has step support bounded by `max (2 * d) 1`. -/
theorem intLatticeClusterWalkKernel_hasBoundedStepSupport (d : ℕ)
    (μ : (intLatticeGraph d).BondConfig) :
    HasBoundedStepSupport (intLatticeClusterWalkKernel d μ) (max (2 * d) 1) := by
  rw [hasBoundedStepSupport_iff]
  intro x; by_cases hne : (intLatticeOpenNeighbors d μ x).Nonempty
  · refine ⟨intLatticeOpenNeighbors d μ x,
      (card_intLatticeOpenNeighbors_le d μ x).trans (le_max_left _ _), ?_⟩
    rw [intLatticeClusterWalkKernel_apply_of_nonempty hne, smul_apply, smul_eq_mul, sum_apply,
      Finset.sum_eq_zero fun y hy ↦ by
        rw [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_notMem]; simp [hy],
      mul_zero]
  · refine ⟨{x}, by simp, ?_⟩
    rw [intLatticeClusterWalkKernel_def, ite_eq_right hne,
      Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_notMem]; simp

/-- One-step singleton mass of `intLatticeClusterWalkKernel d μ` when `x` has an open neighbor. -/
theorem intLatticeClusterWalkKernel_apply_singleton_of_nonempty {d : ℕ}
    {μ : (intLatticeGraph d).BondConfig} {x y : Fin d → ℤ}
    (hne : (intLatticeOpenNeighbors d μ x).Nonempty) :
    intLatticeClusterWalkKernel d μ x {y} = if y ∈ intLatticeOpenNeighbors d μ x then
      ((intLatticeOpenNeighbors d μ x).card : ℝ≥0∞)⁻¹ else 0 := by
  rw [intLatticeClusterWalkKernel_apply_of_nonempty hne, smul_apply, smul_eq_mul, sum_apply]
  have hsum : ∑ u ∈ intLatticeOpenNeighbors d μ x, Measure.dirac u ({y} : Set (Fin d → ℤ)) =
      if y ∈ intLatticeOpenNeighbors d μ x then 1 else 0 := by
    simp_rw [Measure.dirac_apply' _ (measurableSet_singleton y), Set.indicator_apply,
      Set.mem_singleton_iff, Pi.one_apply]
    simp [Finset.sum_ite_eq']
  rw [hsum]; split_ifs <;> simp

/-- If all edges incident to `x` are open (`d ≥ 1`), `intLatticeClusterWalkKernel` agrees with
`latticeWalk d`. -/
theorem intLatticeClusterWalkKernel_eq_latticeWalk_of_all_open {d : ℕ} [NeZero d]
    {μ : (intLatticeGraph d).BondConfig} {x : Fin d → ℤ}
    (hopen : ∀ y, (h : (intLatticeGraph d).Adj x y) →
      μ ⟨s(x, y), (intLatticeGraph d).mem_edgeSet.mpr h⟩ = true) :
    intLatticeClusterWalkKernel d μ x = latticeWalk d x := by
  have hEq := intLatticeOpenNeighbors_eq_intLatticeNeighbors_of_all_open hopen
  have hcard : (intLatticeOpenNeighbors d μ x).card = 2 * d := by
    rw [hEq, card_intLatticeNeighbors]
  have hne : (intLatticeOpenNeighbors d μ x).Nonempty := Finset.card_pos.mp (by
    rw [hcard]; exact Nat.mul_pos (by omega) (Nat.pos_of_ne_zero (NeZero.ne d)))
  rw [intLatticeClusterWalkKernel_apply_of_nonempty hne, latticeWalk_apply_eq_sum, hcard, hEq,
    Nat.cast_mul, Nat.cast_ofNat]
  congr 1; rw [intLatticeNeighbors_def]
  have hdisj : Disjoint (Finset.univ.image fun i : Fin d ↦ x + intAxisPoint d i 1)
      (Finset.univ.image fun i : Fin d ↦ x - intAxisPoint d i 1) :=
    Finset.disjoint_left.mpr fun _ hy₁ hy₂ ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy₁; obtain ⟨j, _, hjeq⟩ := Finset.mem_image.mp hy₂
      have hi := congrFun hjeq i
      by_cases hij : i = j
      · subst hij; simp at hi; omega
      · simp [hij] at hi
  have hinj₁ : Function.Injective (fun i : Fin d ↦ x + intAxisPoint d i 1) := fun i j h ↦ by
    have hi := congrFun h i; by_contra hij; simp [hij] at hi
  have hinj₂ : Function.Injective (fun i : Fin d ↦ x - intAxisPoint d i 1) := fun i j h ↦ by
    have hi := congrFun h i; by_contra hij; simp [hij] at hi
  rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ hinj₁ h),
    Finset.sum_image (fun _ _ _ _ h ↦ hinj₂ h), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [intAxisPoint_def]

/-- Translation equivariance of `intLatticeClusterWalkKernel` under lattice bond shifts. -/
theorem intLatticeClusterWalkKernel_intLatticeBondShift (d : ℕ) (z : Fin d → ℤ)
    (μ : (intLatticeGraph d).BondConfig) (x : Fin d → ℤ) :
    intLatticeClusterWalkKernel d (intLatticeBondShift d z μ) x =
      (intLatticeClusterWalkKernel d μ (x + z)).map (fun y ↦ y - z) := by
  have hsub_inj : Function.Injective (fun y : Fin d → ℤ ↦ y - z) := fun _ _ h ↦ by
    simpa using congrArg (· + z) h
  have hm : Measurable (fun y : Fin d → ℤ ↦ y - z) := Measurable.of_discrete
  have hN := intLatticeOpenNeighbors_intLatticeBondShift d z μ x
  by_cases hne : (intLatticeOpenNeighbors d μ (x + z)).Nonempty
  · rw [intLatticeClusterWalkKernel_apply_of_nonempty (hN ▸ hne.image _),
      intLatticeClusterWalkKernel_apply_of_nonempty hne, Measure.map_smul _ hm.aemeasurable,
      Measure.map_finset_sum hm.aemeasurable, hN, Finset.card_image_of_injective _ hsub_inj,
      Finset.sum_image (fun _ _ _ _ h ↦ hsub_inj h)]
    congr 1; exact Finset.sum_congr rfl fun y _ ↦ (Measure.map_dirac' hm y).symm
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [intLatticeClusterWalkKernel_apply_of_empty (by simp [hN, hempty]),
      intLatticeClusterWalkKernel_apply_of_empty hempty, Measure.map_dirac' hm,
      add_sub_cancel_right]

/-- Any open walk `w` from `x` to `y` yields positive `w.length`-step transition probability. -/
theorem intLatticeClusterWalkKernel_pow_pos_of_walk {d : ℕ} {μ : (intLatticeGraph d).BondConfig}
    {x y : Fin d → ℤ} (w : ((intLatticeGraph d).bondOpenGraph μ).Walk x y) :
    0 < (intLatticeClusterWalkKernel d μ ^ w.length) x {y} := by
  induction w with
  | nil => change 0 < Kernel.id _ _; simp [Kernel.id_apply]
  | @cons a b _ hadj _ ih =>
    have hb : b ∈ intLatticeOpenNeighbors d μ a := mem_intLatticeOpenNeighbors.mpr hadj
    have hstep : 0 < (intLatticeClusterWalkKernel d μ ^ 1) a {b} := by
      rw [pow_one, intLatticeClusterWalkKernel_apply_singleton_of_nonempty ⟨b, hb⟩, ite_eq_left hb]
      exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
    simpa [Walk.length_cons, Nat.add_comm] using Kernel.pow_add_apply_pos hstep ih

/-- Any two vertices in `uniqueInfBondCluster` communicate under `intLatticeClusterWalkKernel`. -/
theorem exists_intLatticeClusterWalkKernel_pow_pos_of_mem_uniqueInfBondCluster {d : ℕ}
    {μ : (intLatticeGraph d).BondConfig} (huniq : (intLatticeGraph d).HasUniqueInfBondCluster μ)
    {x y : Fin d → ℤ} (hx : x ∈ (intLatticeGraph d).uniqueInfBondCluster μ)
    (hy : y ∈ (intLatticeGraph d).uniqueInfBondCluster μ) :
    ∃ k : ℕ, 0 < (intLatticeClusterWalkKernel d μ ^ k) x {y} :=
  let ⟨w⟩ := (mem_uniqueInfBondCluster_iff_reachable _ huniq hx y).mp hy
  ⟨w.length, intLatticeClusterWalkKernel_pow_pos_of_walk w⟩

private lemma coordSum_sub_mod_two_of_adj {d : ℕ} {u v : Fin d → ℤ}
    (hadj : (intLatticeGraph d).Adj u v) : (∑ i : Fin d, (v i - u i)) % 2 = 1 := by
  obtain ⟨j, heq, habs⟩ := intLatticeGraph_adj_iff_exists_unique_coord.mp hadj
  rw [Finset.sum_eq_single j (fun i _ hi ↦ by simp [heq i hi])
    (fun hj ↦ False.elim (hj (Finset.mem_univ j)))]
  simp only [← Int.natCast_natAbs] at habs; omega

/-- **Bipartite parity vanishing (`ℝ≥0∞` form)**: if `x` has an open neighbor, `k`-step mass at
`z` vanishes when `(∑ i, (z i - x i)) % 2 ≠ (k : ℤ) % 2`. -/
theorem intLatticeClusterWalkKernel_pow_apply_eq_zero_of_ne_parity {d : ℕ}
    {μ : (intLatticeGraph d).BondConfig} :
    ∀ (k : ℕ) {x z : Fin d → ℤ}, (intLatticeOpenNeighbors d μ x).Nonempty →
      (∑ i : Fin d, (z i - x i)) % 2 ≠ (k : ℤ) % 2 →
      (intLatticeClusterWalkKernel d μ ^ k) x {z} = 0
  | 0, x, z, _, hpar => by
    have hne : x ≠ z := by rintro rfl; exact hpar (by simp)
    change Kernel.id x {z} = 0; simp [Kernel.id_apply, hne]
  | k + 1, x, z, hne, hpar => by
    rw [show k + 1 = 1 + k by omega,
      Kernel.pow_add_apply_eq_lintegral _ 1 k x (measurableSet_singleton z), pow_one,
      intLatticeClusterWalkKernel_apply_of_nonempty hne, lintegral_smul_measure,
      lintegral_finsetSum_measure, Finset.sum_eq_zero fun u hu ↦ ?_, smul_eq_mul, mul_zero]
    rw [lintegral_dirac' _ (Kernel.measurable_coe _ (measurableSet_singleton z))]
    have hadj_open := mem_intLatticeOpenNeighbors.mp hu
    have hstep_par := coordSum_sub_mod_two_of_adj hadj_open.1
    have hsplit : ∑ i : Fin d, (z i - x i) =
        (∑ i : Fin d, (z i - u i)) + ∑ i : Fin d, (u i - x i) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    exact intLatticeClusterWalkKernel_pow_apply_eq_zero_of_ne_parity k
      ⟨x, mem_intLatticeOpenNeighbors.mpr hadj_open.symm⟩ fun heq ↦ hpar (by push_cast; omega)

/-- **Bipartite parity vanishing (`ℝ` form)** on mismatched step/coordinate parity. -/
theorem intLatticeClusterWalkKernel_pow_real_eq_zero_of_ne_parity {d : ℕ}
    {μ : (intLatticeGraph d).BondConfig} {k : ℕ} {x z : Fin d → ℤ}
    (hne : (intLatticeOpenNeighbors d μ x).Nonempty)
    (hpar : (∑ i : Fin d, (z i - x i)) % 2 ≠ (k : ℤ) % 2) :
    ((intLatticeClusterWalkKernel d μ ^ k) x).real {z} = 0 := by
  rw [measureReal_def, intLatticeClusterWalkKernel_pow_apply_eq_zero_of_ne_parity k hne hpar,
    ENNReal.toReal_zero]

/-- On matching parity `(∑ i, (y i - x i)) % 2 = (n : ℤ) % 2`, the `(n + 1)`-step term vanishes. -/
theorem intLatticeClusterWalkKernel_pow_real_add_succ_eq_of_same_parity {d : ℕ}
    {μ : (intLatticeGraph d).BondConfig} {n : ℕ} {x y : Fin d → ℤ}
    (hne : (intLatticeOpenNeighbors d μ x).Nonempty)
    (hpar : (∑ i : Fin d, (y i - x i)) % 2 = (n : ℤ) % 2) :
    ((intLatticeClusterWalkKernel d μ ^ n) x).real {y} +
        ((intLatticeClusterWalkKernel d μ ^ (n + 1)) x).real {y} =
      ((intLatticeClusterWalkKernel d μ ^ n) x).real {y} := by
  rw [intLatticeClusterWalkKernel_pow_real_eq_zero_of_ne_parity (k := n + 1) hne
    (by push_cast; omega), add_zero]

/-- **$\ell_1$ light-cone vanishing**: `((intLatticeClusterWalkKernel d μ ^ k) x) {y} = 0` whenever
`k < intL1Dist x y`. -/
theorem intLatticeClusterWalkKernel_pow_apply_eq_zero_of_lt_intL1Dist {d : ℕ}
    {μ : (intLatticeGraph d).BondConfig} {k : ℕ} {x y : Fin d → ℤ} (hk : k < intL1Dist x y) :
    ((intLatticeClusterWalkKernel d μ ^ k) x) {y} = 0 := by
  induction k generalizing x with
  | zero =>
    have hne : x ≠ y := by rintro rfl; simp at hk
    change Kernel.id x {y} = 0; simp [Kernel.id_apply, hne]
  | succ k ih =>
    rw [show k + 1 = 1 + k by omega,
      Kernel.pow_add_apply_eq_lintegral _ 1 k x (measurableSet_singleton y), pow_one]
    by_cases hne : (intLatticeOpenNeighbors d μ x).Nonempty
    · rw [intLatticeClusterWalkKernel_apply_of_nonempty hne, lintegral_smul_measure,
        lintegral_finsetSum_measure, Finset.sum_eq_zero fun z hz ↦ ?_, smul_eq_mul, mul_zero]
      rw [lintegral_dirac' _ (Kernel.measurable_coe _ (measurableSet_singleton y))]
      have hxz := intLatticeGraph_adj_iff_intL1Dist_eq_one.mp (mem_intLatticeOpenNeighbors.mp hz).1
      have htri := intL1Dist_triangle x z y
      exact ih (by omega)
    · rw [intLatticeClusterWalkKernel_apply_of_empty (Finset.not_nonempty_iff_eq_empty.mp hne),
        lintegral_dirac' _ (Kernel.measurable_coe _ (measurableSet_singleton y))]
      exact ih (Nat.lt_of_succ_lt hk)

/-- Any random scale family `R` satisfying a uniform stretched-exponential tail bound above $p_c$
has a strictly positive tail prefactor and is almost surely finite on the infinite cluster. -/
theorem pos_and_ae_lt_top_of_stretchedExp_tail {d : ℕ} {p : unitInterval}
    (hp : (intLatticeGraph d).bondCritProb 0 < (p : ℝ))
    {R : (Fin d → ℤ) → (intLatticeGraph d).BondConfig → ℕ∞} {c_tail θ : ℝ} (hθ : 0 < θ)
    (htail : ∀ (x : Fin d → ℤ) (n : ℕ),
      ((intLatticeGraph d).bondMeasure p).real
          {μ | x ∈ (intLatticeGraph d).uniqueInfBondCluster μ ∧ (n : ℕ∞) ≤ R x μ} ≤
        c_tail * Real.exp (-((n : ℝ) ^ θ))) :
    0 < c_tail ∧
      ∀ᵐ μ ∂((intLatticeGraph d).bondMeasure p),
        ∀ x ∈ (intLatticeGraph d).uniqueInfBondCluster μ, R x μ < ⊤ := by
  have hc_tail : 0 < c_tail := by
    have h0 := htail 0 0
    have hθ0 : 0 < (intLatticeGraph d).bondTheta p 0 :=
      (intLatticeGraph d).bondTheta_pos_of_bondCritProb_lt (connected_intLatticeGraph d) hp 0
    have hset : {μ | (0 : Fin d → ℤ) ∈ (intLatticeGraph d).uniqueInfBondCluster μ ∧
        ((0 : ℕ) : ℕ∞) ≤ R 0 μ} = (intLatticeGraph d).bondInfClusterEvent 0 := by
      ext μ; simp [mem_uniqueInfBondCluster, mem_bondInfClusterEvent]
    rw [hset, ← bondTheta_def, Nat.cast_zero, Real.zero_rpow hθ.ne', neg_zero, Real.exp_zero,
      mul_one] at h0
    exact lt_of_lt_of_le hθ0 h0
  refine ⟨hc_tail, ?_⟩
  rw [ae_all_iff]
  intro x
  have hzero : (intLatticeGraph d).bondMeasure p
      {μ | x ∈ (intLatticeGraph d).uniqueInfBondCluster μ ∧ R x μ = ⊤} = 0 := by
    have hreal : ((intLatticeGraph d).bondMeasure p).real
        {μ | x ∈ (intLatticeGraph d).uniqueInfBondCluster μ ∧ R x μ = ⊤} ≤ 0 := by
      have htend : Tendsto (fun n : ℕ ↦ c_tail * Real.exp (-((n : ℝ) ^ θ))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ θ) atTop atTop :=
          (tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop
        have h2 : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) ^ θ))) atTop (𝓝 0) :=
          Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
        simpa using h2.const_mul c_tail
      refine ge_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
      have hsub : {μ | x ∈ (intLatticeGraph d).uniqueInfBondCluster μ ∧ R x μ = ⊤} ⊆
          {μ | x ∈ (intLatticeGraph d).uniqueInfBondCluster μ ∧ (n : ℕ∞) ≤ R x μ} :=
        fun μ ⟨hx, htop⟩ ↦ ⟨hx, htop ▸ le_top⟩
      exact (measureReal_mono hsub).trans (htail x n)
    have hreal_eq : ((intLatticeGraph d).bondMeasure p).real
        {μ | x ∈ (intLatticeGraph d).uniqueInfBondCluster μ ∧ R x μ = ⊤} = 0 :=
      le_antisymm hreal measureReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff _).mp hreal_eq |>.resolve_right (measure_ne_top _ _)
  rw [ae_iff]
  refine measure_mono_null (fun μ hμ ↦ ?_) hzero
  push Not at hμ
  exact ⟨hμ.1, top_le_iff.mp hμ.2⟩

end ClusterWalkKernel

/-! ### Barlow (2004) quenched Gaussian heat-kernel lower bound -/

section BarlowMegatheoremAndCorollaries

/-- **Barlow's quenched Gaussian heat-kernel lower bound** (M. T. Barlow, *Random walks on
supercritical percolation clusters*, *Ann. Probab.* **32** (2004), no. 4, 3024–3084, Equations
(0.4)–(0.5) and Theorem 1, DOI: 10.1214/009117904000000748): for every dimension $d \ge 2$ and
supercritical bond density $p > p_c^{\mathrm{bond}}(\mathbb{Z}^d, 0)$, there exist a measurable
random-scale family $R(x, \cdot)$ with uniform stretched-exponential tail
$\mathbb{P}_p(x \in \mathcal{C}_\infty,\, R(x, \mu) \ge n) \le c_{\mathrm{tail}} \exp(-n^\theta)$
and constants $c, c' > 0$ such that for $\mathbb{P}_p$-almost every $\mu$, all
$x, y \in \mathcal{C}_\infty(\mu)$, and every $n \ge 1$ with $n \ge R(x, \mu)$ and
$n \ge d_\mu(x, y)$, the two-step transition probability satisfies
$c n^{-d/2} \exp(-c' d_\mu(x, y)^2 / n) \le p_n^\mu(x, y) + p_{n+1}^\mu(x, y)$. -/
megatheorem barlow_quenched_heatKernel_lower_bound {d : ℕ} (hd : 2 ≤ d)
    {p : unitInterval} (hp : (intLatticeGraph d).bondCritProb 0 < (p : ℝ)) :
    ∃ (R : (Fin d → ℤ) → (intLatticeGraph d).BondConfig → ℕ∞)
      (c c' c_tail θ : ℝ),
      0 < c ∧ 0 < c' ∧ 0 < θ ∧
      (∀ x : Fin d → ℤ, Measurable (R x)) ∧
      (∀ᵐ μ ∂((intLatticeGraph d).bondMeasure p),
        ∀ x ∈ (intLatticeGraph d).uniqueInfBondCluster μ,
          ∀ y ∈ (intLatticeGraph d).uniqueInfBondCluster μ, ∀ n : ℕ,
            1 ≤ n → R x μ ≤ (n : ℕ∞) →
            ((intLatticeGraph d).bondOpenGraph μ).dist x y ≤ n →
            (c / (n : ℝ) ^ ((d : ℝ) / 2)) *
                Real.exp (-c' * ((((intLatticeGraph d).bondOpenGraph μ).dist x y : ℝ) ^ 2 /
                  (n : ℝ))) ≤
              ((intLatticeClusterWalkKernel d μ ^ n) x).real {y} +
                ((intLatticeClusterWalkKernel d μ ^ (n + 1)) x).real {y}) ∧
      (∀ (x : Fin d → ℤ) (n : ℕ),
        ((intLatticeGraph d).bondMeasure p).real
            {μ | x ∈ (intLatticeGraph d).uniqueInfBondCluster μ ∧ (n : ℕ∞) ≤ R x μ} ≤
          c_tail * Real.exp (-((n : ℝ) ^ θ)))

/-- **Same-parity single-step lower bound**: for $d \ge 2$ and
$p > p_c^{\mathrm{bond}}(\mathbb{Z}^d, 0)$, on matching parity `(∑ i, (y i - x i)) % 2 = n % 2`
(and at $x = 0$ when `(∑ i, y i) % 2 = n % 2`), `((intLatticeClusterWalkKernel d μ ^ n) x).real {y}`
alone satisfies Barlow's quenched Gaussian lower bound, with positive tail constant and
almost-surely finite scales on the infinite cluster. -/
@[megatheorem_corollary]
theorem barlow_single_step_lower_bound_of_same_parity {d : ℕ} (hd : 2 ≤ d)
    {p : unitInterval} (hp : (intLatticeGraph d).bondCritProb 0 < (p : ℝ)) :
    ∃ (R : (Fin d → ℤ) → (intLatticeGraph d).BondConfig → ℕ∞)
      (c c' c_tail θ : ℝ),
      0 < c ∧ 0 < c' ∧ 0 < c_tail ∧ 0 < θ ∧
      (∀ x : Fin d → ℤ, Measurable (R x)) ∧
      (∀ᵐ μ ∂((intLatticeGraph d).bondMeasure p),
        ∀ x ∈ (intLatticeGraph d).uniqueInfBondCluster μ, R x μ < ⊤) ∧
      (∀ᵐ μ ∂((intLatticeGraph d).bondMeasure p),
        ∀ x ∈ (intLatticeGraph d).uniqueInfBondCluster μ,
          ∀ y ∈ (intLatticeGraph d).uniqueInfBondCluster μ, ∀ n : ℕ,
            1 ≤ n → R x μ ≤ (n : ℕ∞) →
            ((intLatticeGraph d).bondOpenGraph μ).dist x y ≤ n →
            (∑ i : Fin d, (y i - x i)) % 2 = (n : ℤ) % 2 →
            (c / (n : ℝ) ^ ((d : ℝ) / 2)) *
                Real.exp (-c' * ((((intLatticeGraph d).bondOpenGraph μ).dist x y : ℝ) ^ 2 /
                  (n : ℝ))) ≤
              ((intLatticeClusterWalkKernel d μ ^ n) x).real {y}) ∧
      (∀ᵐ μ ∂((intLatticeGraph d).bondMeasure p),
        (0 : Fin d → ℤ) ∈ (intLatticeGraph d).uniqueInfBondCluster μ →
          ∀ y ∈ (intLatticeGraph d).uniqueInfBondCluster μ, ∀ n : ℕ,
            1 ≤ n → R 0 μ ≤ (n : ℕ∞) →
            ((intLatticeGraph d).bondOpenGraph μ).dist 0 y ≤ n →
            (∑ i : Fin d, y i) % 2 = (n : ℤ) % 2 →
            (c / (n : ℝ) ^ ((d : ℝ) / 2)) *
                Real.exp (-c' * ((((intLatticeGraph d).bondOpenGraph μ).dist 0 y : ℝ) ^ 2 /
                  (n : ℝ))) ≤
              ((intLatticeClusterWalkKernel d μ ^ n) 0).real {y}) ∧
      (∀ (x : Fin d → ℤ) (n : ℕ),
        ((intLatticeGraph d).bondMeasure p).real
            {μ | x ∈ (intLatticeGraph d).uniqueInfBondCluster μ ∧ (n : ℕ∞) ≤ R x μ} ≤
          c_tail * Real.exp (-((n : ℝ) ^ θ))) := by
  obtain ⟨R, c, c', c_tail, θ, hc, hc', hθ, hRm, hHK, htail⟩ :=
    barlow_quenched_heatKernel_lower_bound hd hp
  obtain ⟨hct, hRfin⟩ := pos_and_ae_lt_top_of_stretchedExp_tail hp hθ htail
  have hgen : ∀ᵐ μ ∂((intLatticeGraph d).bondMeasure p),
      ∀ x ∈ (intLatticeGraph d).uniqueInfBondCluster μ,
        ∀ y ∈ (intLatticeGraph d).uniqueInfBondCluster μ, ∀ n : ℕ,
          1 ≤ n → R x μ ≤ (n : ℕ∞) →
          ((intLatticeGraph d).bondOpenGraph μ).dist x y ≤ n →
          (∑ i : Fin d, (y i - x i)) % 2 = (n : ℤ) % 2 →
          (c / (n : ℝ) ^ ((d : ℝ) / 2)) *
              Real.exp (-c' * ((((intLatticeGraph d).bondOpenGraph μ).dist x y : ℝ) ^ 2 /
                (n : ℝ))) ≤
            ((intLatticeClusterWalkKernel d μ ^ n) x).real {y} := by
    filter_upwards [hHK] with μ hμ x hx y hy n hn hRn hd' hp'
    have hlb := hμ x hx y hy n hn hRn hd'
    rwa [intLatticeClusterWalkKernel_pow_real_add_succ_eq_of_same_parity
      (intLatticeOpenNeighbors_nonempty_of_mem_uniqueInfBondCluster hx) hp'] at hlb
  refine ⟨R, c, c', c_tail, θ, hc, hc', hct, hθ, hRm, hRfin, hgen, ?_, htail⟩
  filter_upwards [hgen] with μ hμ h0 y hy n hn hRn hd' hp'
  exact hμ 0 h0 y hy n hn hRn hd' (by simpa using hp')

/-- Combining `barlow_quenched_heatKernel_lower_bound` with Kesten's bound
`bondCritProb_intLatticeGraph_le_half` yields the quenched bound for all $d \ge 2$ and
$p \in (1 / 2, 1]$. -/
@[megatheorem_corollary]
theorem barlow_quenched_heatKernel_lower_bound_of_half_lt {d : ℕ} (hd : 2 ≤ d)
    {p : unitInterval} (hp : (1 : ℝ) / 2 < (p : ℝ)) :
    ∃ (R : (Fin d → ℤ) → (intLatticeGraph d).BondConfig → ℕ∞)
      (c c' c_tail θ : ℝ),
      0 < c ∧ 0 < c' ∧ 0 < θ ∧
      (∀ x : Fin d → ℤ, Measurable (R x)) ∧
      (∀ᵐ μ ∂((intLatticeGraph d).bondMeasure p),
        ∀ x ∈ (intLatticeGraph d).uniqueInfBondCluster μ,
          ∀ y ∈ (intLatticeGraph d).uniqueInfBondCluster μ, ∀ n : ℕ,
            1 ≤ n → R x μ ≤ (n : ℕ∞) →
            ((intLatticeGraph d).bondOpenGraph μ).dist x y ≤ n →
            (c / (n : ℝ) ^ ((d : ℝ) / 2)) *
                Real.exp (-c' * ((((intLatticeGraph d).bondOpenGraph μ).dist x y : ℝ) ^ 2 /
                  (n : ℝ))) ≤
              ((intLatticeClusterWalkKernel d μ ^ n) x).real {y} +
                ((intLatticeClusterWalkKernel d μ ^ (n + 1)) x).real {y}) ∧
      (∀ (x : Fin d → ℤ) (n : ℕ),
        ((intLatticeGraph d).bondMeasure p).real
            {μ | x ∈ (intLatticeGraph d).uniqueInfBondCluster μ ∧ (n : ℕ∞) ≤ R x μ} ≤
          c_tail * Real.exp (-((n : ℝ) ^ θ))) :=
  barlow_quenched_heatKernel_lower_bound hd
    (lt_of_le_of_lt (bondCritProb_intLatticeGraph_le_half hd 0) hp)

end BarlowMegatheoremAndCorollaries

/-! ### $d = 2, p = 1$ full witness for the quenched Gaussian lower bound (under standard Lean
  axioms) -/

section AllOpenPlanarGaussianWitness

private lemma central_binom_div_pow_ge (k : ℕ) :
    1 / Real.sqrt (4 * (k : ℝ) + 1) ≤ (Nat.choose (2 * k) k : ℝ) / 4 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrec : (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) / 4 ^ (k + 1) =
        ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) * ((Nat.choose (2 * k) k : ℝ) / 4 ^ k) := by
      have hc : (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) =
          (2 * k + 1) * (2 * Nat.choose (2 * k) k) := by
        have h1 := Nat.add_one_mul_choose_eq (2 * k + 1) k
        have h2 := Nat.add_one_mul_choose_eq (2 * k) k
        have h3 : Nat.choose (2 * k + 1) k = Nat.choose (2 * k + 1) (k + 1) := by
          rw [← Nat.choose_symm (by omega : k ≤ 2 * k + 1)]; congr 1; omega
        rw [show 2 * (k + 1) = 2 * k + 2 by omega]; nlinarith
      have hcr : ((k : ℝ) + 1) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) =
          (2 * (k : ℝ) + 1) * (2 * (Nat.choose (2 * k) k : ℝ)) := by exact_mod_cast hc
      rw [pow_succ]; field_simp; linarith
    have hstep : Real.sqrt (4 * (k : ℝ) + 1) / Real.sqrt (4 * ((k + 1 : ℕ) : ℝ) + 1) ≤
        (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (by positivity)]
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      push_cast; nlinarith
    have hs : Real.sqrt (4 * (k : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [hrec, show 1 / Real.sqrt (4 * ((k + 1 : ℕ) : ℝ) + 1) =
      (Real.sqrt (4 * (k : ℝ) + 1) / Real.sqrt (4 * ((k + 1 : ℕ) : ℝ) + 1)) *
        (1 / Real.sqrt (4 * (k : ℝ) + 1)) by field_simp [hs]]
    exact mul_le_mul hstep ih (by positivity) (by positivity)

private lemma middle_binom_div_two_pow_ge {m : ℕ} (hm : 1 ≤ m) :
    (1 / 4 : ℝ) / Real.sqrt (m : ℝ) ≤ (Nat.choose m (m / 2) : ℝ) / 2 ^ m := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have hk : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    rw [Nat.mul_div_cancel_left k zero_lt_two,
      show (2 : ℝ) ^ (2 * k) = 4 ^ k by rw [pow_mul]; norm_num]
    refine le_trans ?_ (central_binom_div_pow_ge k)
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    push_cast; nlinarith
  · rw [show (2 * k + 1) / 2 = k by omega]
    have hc : (k + 1) * Nat.choose (2 * k + 1) k = (2 * k + 1) * Nat.choose (2 * k) k := by
      have h1 := Nat.add_one_mul_choose_eq (2 * k) k
      have h2 : Nat.choose (2 * k + 1) k = Nat.choose (2 * k + 1) (k + 1) := by
        rw [← Nat.choose_symm (by omega : k ≤ 2 * k + 1)]; congr 1; omega
      nlinarith
    have hcb : (Nat.choose (2 * k + 1) k : ℝ) / 2 ^ (2 * k + 1) =
        ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) * ((Nat.choose (2 * k) k : ℝ) / 4 ^ k) := by
      have hcr : ((k : ℝ) + 1) * (Nat.choose (2 * k + 1) k : ℝ) =
          (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ) := by exact_mod_cast hc
      rw [pow_succ, show (2 : ℝ) ^ (2 * k) = 4 ^ k by rw [pow_mul]; norm_num]; field_simp; linarith
    have hhalf : (1 / 2 : ℝ) ≤ (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) := by
      rw [div_le_div_iff₀ zero_lt_two (by positivity)]; linarith
    have hsq1 : (1 / 4 : ℝ) / Real.sqrt ((2 * k + 1 : ℕ) : ℝ) ≤
        (1 / 2 : ℝ) * (1 / Real.sqrt (4 * (k : ℝ) + 1)) := by
      rw [mul_one_div, div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (by positivity)]
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      push_cast; nlinarith
    rw [hcb]
    exact hsq1.trans (mul_le_mul hhalf (central_binom_div_pow_ge k) (by positivity) (by positivity))

/-- Elementary Gaussian lower bound for normalized binomial probabilities $\binom{m}{a} 2^{-m}$. -/
theorem binom_div_two_pow_gaussian_lower {m a : ℕ} (hm : 1 ≤ m) (ha : a ≤ m) :
    ((1 / 4 : ℝ) / Real.sqrt (m : ℝ)) *
        Real.exp (-16 * ((2 * (a : ℝ) - (m : ℝ)) ^ 2 / (m : ℝ))) ≤
      (Nat.choose m a : ℝ) / 2 ^ m := by
  suffices hsym : ∀ a' : ℕ, 2 * a' ≤ m → ((1 / 4 : ℝ) / Real.sqrt (m : ℝ)) *
      Real.exp (-16 * ((2 * (a' : ℝ) - (m : ℝ)) ^ 2 / (m : ℝ))) ≤ (Nat.choose m a' : ℝ) / 2 ^ m by
    rcases le_or_gt (2 * a) m with h | h
    · exact hsym a h
    · have h' := hsym (m - a) (by omega)
      rwa [Nat.choose_symm ha, show (2 * ((m - a : ℕ) : ℝ) - (m : ℝ)) ^ 2 =
        (2 * (a : ℝ) - (m : ℝ)) ^ 2 by rw [Nat.cast_sub ha]; ring] at h'
  intro a' ha'
  let b := m / 2; let r := b - a'
  have hz_ge : 2 * (r : ℝ) ≤ (m : ℝ) - 2 * (a' : ℝ) := by
    have h2 : ((2 * r : ℕ) : ℝ) ≤ ((m - 2 * a' : ℕ) : ℝ) :=
      by exact_mod_cast (by omega : 2 * r ≤ m - 2 * a')
    rw [Nat.cast_sub ha'] at h2; push_cast at h2 ⊢; linarith
  have hz_sq : 4 * (r : ℝ) ^ 2 ≤ (2 * (a' : ℝ) - (m : ℝ)) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) r]
  by_cases hr0 : r = 0
  · rw [show a' = b by omega]
    have hnn : 0 ≤ (2 * (b : ℝ) - (m : ℝ)) ^ 2 / (m : ℝ) := by positivity
    exact (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by linarith))).trans (middle_binom_div_two_pow_ge hm)
  · by_cases hr_big : m < 8 * r
    · have hm_lt : (m : ℝ) < 16 * ((2 * (a' : ℝ) - (m : ℝ)) ^ 2 / (m : ℝ)) := by
        have hm8 : (m : ℝ) < 8 * (r : ℝ) := by exact_mod_cast hr_big
        rw [← mul_div_assoc, lt_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ))]
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have hlog2 : Real.log 2 ≤ 1 := by
        rw [Real.log_le_iff_le_exp zero_lt_two]; linarith [Real.add_one_le_exp (1 : ℝ)]
      have hexp : Real.exp (-16 * ((2 * (a' : ℝ) - (m : ℝ)) ^ 2 / (m : ℝ))) ≤ 1 / 2 ^ m := by
        rw [one_div, ← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ m), Real.log_pow,
          ← Real.exp_neg]
        exact Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
      have hpre : (1 / 4 : ℝ) / Real.sqrt (m : ℝ) ≤ 1 := by
        rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
        have hs1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) :=
          Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast hm)
        linarith
      have hc1 : (1 : ℝ) ≤ (Nat.choose m a' : ℝ) :=
        by exact_mod_cast Nat.choose_pos (by omega : a' ≤ m)
      refine (mul_le_mul hpre hexp (by positivity) zero_le_one).trans ?_
      rw [one_mul, one_div, div_eq_mul_inv]
      simpa using mul_le_mul_of_nonneg_right hc1 (inv_nonneg.mpr (pow_nonneg zero_le_two m))
    · have hr_small : 8 * r ≤ m := not_lt.mp hr_big
      have hstep_choose : ∀ j : ℕ, j < r →
          Real.exp (-8 * ((j : ℝ) + 1) / (m : ℝ)) * (Nat.choose m (b - j) : ℝ) ≤
            (Nat.choose m (b - (j + 1)) : ℝ) := by
        intro j hj
        have hrel : (m - (b - (j + 1))) * Nat.choose m (b - (j + 1)) =
            (b - j) * Nat.choose m (b - j) := by
          have h1 := Nat.choose_succ_right_eq m (b - (j + 1))
          rw [show b - (j + 1) + 1 = b - j by omega] at h1; linarith
        have hrelR : ((m - (b - (j + 1)) : ℕ) : ℝ) * (Nat.choose m (b - (j + 1)) : ℝ) =
            ((b - j : ℕ) : ℝ) * (Nat.choose m (b - j) : ℝ) := by exact_mod_cast hrel
        set u : ℝ := (((m - (b - (j + 1)) : ℕ) : ℝ) - ((b - j : ℕ) : ℝ)) /
            ((m - (b - (j + 1)) : ℕ) : ℝ)
        have hden_ge : (m : ℝ) / 2 ≤ ((m - (b - (j + 1)) : ℕ) : ℝ) := by
          have h1 : (m : ℝ) ≤ 2 * ((m - (b - (j + 1)) : ℕ) : ℝ) :=
            by exact_mod_cast (by omega : m ≤ 2 * (m - (b - (j + 1))))
          linarith
        have hnum_le : ((m - (b - (j + 1)) : ℕ) : ℝ) - ((b - j : ℕ) : ℝ) ≤ 2 * ((j : ℝ) + 1) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          have hb2 : (m : ℝ) ≤ 2 * (b : ℝ) + 1 := by exact_mod_cast (by omega : m ≤ 2 * b + 1)
          push_cast; linarith
        have hden_pos : 0 < ((m - (b - (j + 1)) : ℕ) : ℝ) := by
          have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
          linarith
        have hu_le : u ≤ 4 * ((j : ℝ) + 1) / (m : ℝ) := by
          dsimp [u]; rw [div_le_div_iff₀ hden_pos (by positivity)]; nlinarith
        have hu_half : u ≤ 1 / 2 := by
          have hjr : (j : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ r)
          have hrm : 8 * (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hr_small
          exact hu_le.trans (by rw [div_le_div_iff₀ (by positivity) zero_lt_two]; nlinarith)
        have hu_nn : 0 ≤ u := div_nonneg (by
          have hbj : ((b - j : ℕ) : ℝ) ≤ ((m - (b - (j + 1)) : ℕ) : ℝ) :=
            by exact_mod_cast (by omega : b - j ≤ m - (b - (j + 1)))
          linarith) hden_pos.le
        have hexp_u : Real.exp (-(2 * u)) ≤ 1 - u := by
          rw [Real.exp_neg, inv_le_iff_one_le_mul₀' (Real.exp_pos _)]
          nlinarith [Real.add_one_le_exp (2 * u)]
        have hratio_ge : Real.exp (-8 * ((j : ℝ) + 1) / (m : ℝ)) ≤
            ((b - j : ℕ) : ℝ) / ((m - (b - (j + 1)) : ℕ) : ℝ) := by
          have hexp_step : Real.exp (-8 * ((j : ℝ) + 1) / (m : ℝ)) ≤ Real.exp (-(2 * u)) :=
            Real.exp_le_exp.mpr (by
              linarith [show 2 * (4 * ((j : ℝ) + 1) / (m : ℝ)) = 8 * ((j : ℝ) + 1) / (m : ℝ) by
                ring, show -8 * ((j : ℝ) + 1) / (m : ℝ) = -(8 * ((j : ℝ) + 1) / (m : ℝ)) by ring])
          exact (hexp_step.trans hexp_u).trans_eq
            (by dsimp [u]; field_simp [hden_pos.ne']; ring)
        refine (mul_le_mul_of_nonneg_right hratio_ge (Nat.cast_nonneg _)).trans_eq ?_
        rw [div_mul_eq_mul_div, ← hrelR, mul_div_cancel_left₀ _ hden_pos.ne']
      have hind : ∀ t : ℕ, t ≤ r → Real.exp (-4 * ((t : ℝ) * ((t : ℝ) + 1)) / (m : ℝ)) *
          (Nat.choose m b : ℝ) ≤ (Nat.choose m (b - t) : ℝ) := by
        intro t ht; induction t with
        | zero => simp
        | succ t ih =>
          have h3 := mul_le_mul_of_nonneg_left (ih (by omega))
            (Real.exp_nonneg (-8 * ((t : ℝ) + 1) / (m : ℝ)))
          refine le_trans ?_ (h3.trans (hstep_choose t (by omega)))
          rw [← mul_assoc (Real.exp (-8 * ((t : ℝ) + 1) / (m : ℝ))), ← Real.exp_add]
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
          push_cast; ring_nf; rfl
      have hfinal := hind r le_rfl; rw [show b - r = a' by omega] at hfinal
      have hdiv_r := div_le_div_of_nonneg_right hfinal (by positivity : (0 : ℝ) ≤ 2 ^ m)
      have hrr : 4 * ((r : ℝ) * ((r : ℝ) + 1)) ≤ 16 * (2 * (a' : ℝ) - (m : ℝ)) ^ 2 := by
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
        nlinarith
      have hexp_le : Real.exp (-16 * ((2 * (a' : ℝ) - (m : ℝ)) ^ 2 / (m : ℝ))) ≤
          Real.exp (-4 * ((r : ℝ) * ((r : ℝ) + 1)) / (m : ℝ)) :=
        Real.exp_le_exp.mpr <| by
          rw [show -16 * ((2 * (a' : ℝ) - (m : ℝ)) ^ 2 / (m : ℝ)) =
              -(16 * (2 * (a' : ℝ) - (m : ℝ)) ^ 2) / (m : ℝ) by ring,
            show -4 * ((r : ℝ) * ((r : ℝ) + 1)) / (m : ℝ) =
              -(4 * ((r : ℝ) * ((r : ℝ) + 1))) / (m : ℝ) by ring]
          exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg m)
      calc ((1 / 4 : ℝ) / Real.sqrt (m : ℝ)) *
              Real.exp (-16 * ((2 * (a' : ℝ) - (m : ℝ)) ^ 2 / (m : ℝ)))
          ≤ ((Nat.choose m b : ℝ) / 2 ^ m) *
              Real.exp (-4 * ((r : ℝ) * ((r : ℝ) + 1)) / (m : ℝ)) :=
            mul_le_mul (middle_binom_div_two_pow_ge hm) hexp_le (by positivity) (by positivity)
        _ = Real.exp (-4 * ((r : ℝ) * ((r : ℝ) + 1)) / (m : ℝ)) *
              (Nat.choose m b : ℝ) / 2 ^ m := by ring
        _ ≤ (Nat.choose m a' : ℝ) / 2 ^ m := hdiv_r

private lemma intLatticeClusterWalkKernel_allTrue_pow_step_sum {d : ℕ} [NeZero d] (m : ℕ)
    (x y : Fin d → ℤ) :
    ((intLatticeClusterWalkKernel d (fun _ ↦ true) ^ (m + 1)) x).real {y} =
      (2 * (d : ℝ))⁻¹ * ∑ i : Fin d,
        (((intLatticeClusterWalkKernel d (fun _ ↦ true) ^ m) (x + Pi.single i 1)).real {y} +
          ((intLatticeClusterWalkKernel d (fun _ ↦ true) ^ m) (x - Pi.single i 1)).real {y}) := by
  have henn : (intLatticeClusterWalkKernel d (fun _ ↦ true) ^ (m + 1)) x {y} =
      (2 * (d : ℝ≥0∞))⁻¹ * ∑ i : Fin d,
        ((intLatticeClusterWalkKernel d (fun _ ↦ true) ^ m) (x + Pi.single i 1) {y} +
          (intLatticeClusterWalkKernel d (fun _ ↦ true) ^ m) (x - Pi.single i 1) {y}) := by
    rw [pow_succ]
    change ((intLatticeClusterWalkKernel d (fun _ ↦ true) ^ m) ∘ₖ
      intLatticeClusterWalkKernel d (fun _ ↦ true)) x {y} = _
    rw [Kernel.comp_apply' _ _ _ (measurableSet_singleton y),
      intLatticeClusterWalkKernel_eq_latticeWalk_of_all_open (d := d) (μ := fun _ ↦ true)
        (fun _ _ ↦ rfl),
      latticeWalk_apply_eq_sum, lintegral_smul_measure, smul_eq_mul, ← Measure.sum_fintype,
      lintegral_sum_measure, tsum_fintype]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by
      rw [lintegral_add_measure,
        lintegral_dirac' _ (Kernel.measurable_coe _ (measurableSet_singleton y)),
        lintegral_dirac' _ (Kernel.measurable_coe _ (measurableSet_singleton y))])
  rw [measureReal_def, henn, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_mul,
    ENNReal.toReal_ofNat, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measureReal_def, measureReal_def])

/-- Exact binomial formula for the $m$-step transition probability of the 1D all-open walk. -/
theorem intLatticeClusterWalkKernel_allTrue_dim_one_pow_real (m : ℕ) (x y : Fin 1 → ℤ) (a : ℕ)
    (ha : a ≤ m) (hz : y 0 - x 0 = 2 * (a : ℤ) - (m : ℤ)) :
    ((intLatticeClusterWalkKernel 1 (fun _ ↦ true) ^ m) x).real {y} =
      (Nat.choose m a : ℝ) / 2 ^ m := by
  have hzero_of_far : ∀ (k : ℕ) (z : Fin 1 → ℤ), k < (z 0 - y 0).natAbs →
      ((intLatticeClusterWalkKernel 1 (fun _ ↦ true) ^ k) z).real {y} = 0 := fun k z hdist0 ↦ by
    have hdist : k < intL1Dist z y := by
      simpa [intL1Dist_def, intL1Norm_def, Fin.sum_univ_one] using hdist0
    rw [measureReal_def, intLatticeClusterWalkKernel_pow_apply_eq_zero_of_lt_intL1Dist hdist,
      ENNReal.toReal_zero]
  induction m generalizing x a with
  | zero =>
    obtain rfl : a = 0 := by omega
    obtain rfl : x = y := by ext i; fin_cases i; change x 0 = y 0; omega
    rw [pow_zero]; change (Kernel.id x).real {x} = _; simp [Kernel.id_apply]
  | succ m ih =>
    let e0 : Fin 1 → ℤ := Pi.single 0 (1 : ℤ)
    have hstep : ((intLatticeClusterWalkKernel 1 (fun _ ↦ true) ^ (m + 1)) x).real {y} =
        (1 / 2 : ℝ) * ((intLatticeClusterWalkKernel 1 (fun _ ↦ true) ^ m) (x + e0)).real {y} +
        (1 / 2 : ℝ) * ((intLatticeClusterWalkKernel 1 (fun _ ↦ true) ^ m) (x - e0)).real {y} := by
      have hs := intLatticeClusterWalkKernel_allTrue_pow_step_sum (d := 1) m x y
      rw [Nat.cast_one, mul_one, Fin.sum_univ_one] at hs; dsimp only [e0]; linarith
    have hx_plus : y 0 - (x + e0) 0 = 2 * (a : ℤ) - (m : ℤ) - 2 := by
      simp only [e0, Pi.add_apply, Pi.single_eq_same]; omega
    have hx_minus : y 0 - (x - e0) 0 = 2 * (a : ℤ) - (m : ℤ) := by
      simp only [e0, Pi.sub_apply, Pi.single_eq_same]; omega
    rw [hstep]
    by_cases ha0 : a = 0
    · subst ha0; rw [hzero_of_far m (x + e0) (by omega), ih (x - e0) 0 (Nat.zero_le m) (by omega)]
      simp [pow_succ]
    · by_cases ham : a = m + 1
      · subst ham; rw [hzero_of_far m (x - e0) (by omega), ih (x + e0) m le_rfl (by omega)]
        simp [pow_succ]
      · rw [ih (x + e0) (a - 1) (by omega) (by omega), ih (x - e0) a (by omega) (by omega)]
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha0
        rw [Nat.choose_succ_succ m k, show k + 1 - 1 = k by omega, Nat.cast_add, pow_succ]; ring

private lemma intLatticeClusterWalkKernel_allTrue_dim_one_step (m : ℕ) (z : ℤ) :
    ((intLatticeClusterWalkKernel 1 (fun _ ↦ true) ^ (m + 1)) 0).real {fun _ ↦ z} =
      (1 / 2 : ℝ) * (((intLatticeClusterWalkKernel 1 (fun _ ↦ true) ^ m) 0).real {fun _ ↦ z - 1} +
        ((intLatticeClusterWalkKernel 1 (fun _ ↦ true) ^ m) 0).real {fun _ ↦ z + 1}) := by
  have h := intLatticeClusterWalkKernel_allTrue_pow_step_sum (d := 1) m 0 (fun _ ↦ z)
  rw [Nat.cast_one, mul_one, Fin.sum_univ_one] at h
  have hshift : ∀ a : ℤ,
      ((intLatticeClusterWalkKernel 1 (fun _ ↦ true) ^ m) (fun _ ↦ a)).real {fun _ ↦ z} =
        ((intLatticeClusterWalkKernel 1 (fun _ ↦ true) ^ m) 0).real {fun _ ↦ z - a} := fun a ↦ by
    have hlat : intLatticeClusterWalkKernel 1 (fun _ ↦ true) = latticeWalk 1 := by
      ext v s; rw [intLatticeClusterWalkKernel_eq_latticeWalk_of_all_open (fun _ _ ↦ rfl)]
    rw [hlat, measureReal_def, measureReal_def]
    have htr := latticeWalk_pow_add_right 1 m 0 (fun _ ↦ z - a) (fun _ ↦ a)
    rw [zero_add, show (fun _ : Fin 1 ↦ z - a) + (fun _ ↦ a) = fun _ ↦ z by ext i; simp] at htr
    exact congrArg ENNReal.toReal htr
  rw [show (0 : Fin 1 → ℤ) + Pi.single 0 1 = fun _ ↦ 1 by ext i; fin_cases i; simp,
    show (0 : Fin 1 → ℤ) - Pi.single 0 1 = fun _ ↦ -1 by ext i; fin_cases i; simp,
    hshift 1, hshift (-1), sub_neg_eq_add] at h
  linarith

private lemma intLatticeClusterWalkKernel_allTrue_dim_two_eq_prod (m : ℕ) (x y : Fin 2 → ℤ) :
    ((intLatticeClusterWalkKernel 2 (fun _ ↦ true) ^ m) x).real {y} =
      ((intLatticeClusterWalkKernel 1 (fun _ ↦ true) ^ m) 0).real
        {fun _ ↦ (y 0 - x 0) + (y 1 - x 1)} *
      ((intLatticeClusterWalkKernel 1 (fun _ ↦ true) ^ m) 0).real
        {fun _ ↦ (y 0 - x 0) - (y 1 - x 1)} := by
  induction m generalizing x with
  | zero =>
    rw [pow_zero, pow_zero, measureReal_def, measureReal_def, measureReal_def]
    simp only [Kernel.one_def, Kernel.id_apply, Measure.dirac_apply' _ (measurableSet_singleton _)]
    by_cases hxy : x = y
    · subst hxy; simp [show (fun _ : Fin 1 ↦ (0 : ℤ)) = 0 from rfl]
    · rw [Set.indicator_of_notMem (fun h ↦ hxy (Set.mem_singleton_iff.mp h)), ENNReal.toReal_zero]
      by_cases h1 : (0 : Fin 1 → ℤ) ∈ ({fun _ ↦ (y 0 - x 0) + (y 1 - x 1)} : Set _)
      · have h2 : (0 : Fin 1 → ℤ) ∉ ({fun _ ↦ (y 0 - x 0) - (y 1 - x 1)} : Set _) := fun h2 ↦ by
          have e1 := congrFun (Set.mem_singleton_iff.mp h1).symm 0
          have e2 := congrFun (Set.mem_singleton_iff.mp h2).symm 0
          simp only [Pi.zero_apply] at e1 e2
          exact hxy (by ext i; fin_cases i <;> [exact (by omega : x 0 = y 0);
            exact (by omega : x 1 = y 1)])
        rw [Set.indicator_of_notMem h2, ENNReal.toReal_zero, mul_zero]
      · rw [Set.indicator_of_notMem h1, ENNReal.toReal_zero, zero_mul]
  | succ m ih =>
    rw [intLatticeClusterWalkKernel_allTrue_pow_step_sum (d := 2) m x y, Fin.sum_univ_two,
      ih, ih, ih, ih,
      intLatticeClusterWalkKernel_allTrue_dim_one_step m ((y 0 - x 0) + (y 1 - x 1)),
      intLatticeClusterWalkKernel_allTrue_dim_one_step m ((y 0 - x 0) - (y 1 - x 1))]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, sub_zero]
    set u : ℤ := (y 0 - x 0) + (y 1 - x 1); set v : ℤ := (y 0 - x 0) - (y 1 - x 1)
    rw [show y 0 - (x 0 + 1) + (y 1 - x 1) = u - 1 by omega,
      show y 0 - (x 0 + 1) - (y 1 - x 1) = v - 1 by omega,
      show y 0 - (x 0 - 1) + (y 1 - x 1) = u + 1 by omega,
      show y 0 - (x 0 - 1) - (y 1 - x 1) = v + 1 by omega,
      show y 0 - x 0 + (y 1 - (x 1 + 1)) = u - 1 by omega,
      show y 0 - x 0 - (y 1 - (x 1 + 1)) = v + 1 by omega,
      show y 0 - x 0 + (y 1 - (x 1 - 1)) = u + 1 by omega,
      show y 0 - x 0 - (y 1 - (x 1 - 1)) = v - 1 by omega]
    norm_num; ring

/-- Rotated-coordinate Gaussian lower bound for the $m$-step 2D all-open simple random walk. -/
theorem intLatticeClusterWalkKernel_allTrue_dim_two_gaussian_lower {m : ℕ} (hm : 1 ≤ m)
    {x y : Fin 2 → ℤ} (hdist : (y 0 - x 0).natAbs + (y 1 - x 1).natAbs ≤ m)
    (hpar : ((y 0 - x 0) + (y 1 - x 1) + (m : ℤ)) % 2 = 0) :
    ((1 / 16 : ℝ) / (m : ℝ)) *
        Real.exp (-32 * ((((y 0 - x 0 : ℤ) : ℝ) ^ 2 + ((y 1 - x 1 : ℤ) : ℝ) ^ 2) / (m : ℝ))) ≤
      ((intLatticeClusterWalkKernel 2 (fun _ ↦ true) ^ m) x).real {y} := by
  rw [intLatticeClusterWalkKernel_allTrue_dim_two_eq_prod]
  let a₁ : ℕ := Int.toNat (((y 0 - x 0) + (y 1 - x 1) + (m : ℤ)) / 2)
  let a₂ : ℕ := Int.toNat (((y 0 - x 0) - (y 1 - x 1) + (m : ℤ)) / 2)
  have ha₁ : a₁ ≤ m := by dsimp [a₁]; omega
  have ha₂ : a₂ ≤ m := by dsimp [a₂]; omega
  have hz₁ : (fun _ : Fin 1 ↦ (y 0 - x 0) + (y 1 - x 1)) 0 - (0 : Fin 1 → ℤ) 0 =
      2 * (a₁ : ℤ) - (m : ℤ) := by dsimp [a₁]; simp; omega
  have hz₂ : (fun _ : Fin 1 ↦ (y 0 - x 0) - (y 1 - x 1)) 0 - (0 : Fin 1 → ℤ) 0 =
      2 * (a₂ : ℤ) - (m : ℤ) := by dsimp [a₂]; simp; omega
  rw [intLatticeClusterWalkKernel_allTrue_dim_one_pow_real m 0 _ a₁ ha₁ hz₁,
    intLatticeClusterWalkKernel_allTrue_dim_one_pow_real m 0 _ a₂ ha₂ hz₂]
  have hg₁ := binom_div_two_pow_gaussian_lower hm ha₁
  have hg₂ := binom_div_two_pow_gaussian_lower hm ha₂
  have hsq₁ : (2 * (a₁ : ℝ) - (m : ℝ)) ^ 2 =
      (((y 0 - x 0 : ℤ) : ℝ) + ((y 1 - x 1 : ℤ) : ℝ)) ^ 2 := by
    have hr := congrArg (Int.cast (R := ℝ))
      (show (2 * (a₁ : ℤ) - (m : ℤ) : ℤ) = (y 0 - x 0) + (y 1 - x 1) by simpa using hz₁.symm)
    push_cast at hr ⊢; rw [hr]
  have hsq₂ : (2 * (a₂ : ℝ) - (m : ℝ)) ^ 2 =
      (((y 0 - x 0 : ℤ) : ℝ) - ((y 1 - x 1 : ℤ) : ℝ)) ^ 2 := by
    have hr := congrArg (Int.cast (R := ℝ))
      (show (2 * (a₂ : ℤ) - (m : ℤ) : ℤ) = (y 0 - x 0) - (y 1 - x 1) by simpa using hz₂.symm)
    push_cast at hr ⊢; rw [hr]
  rw [hsq₁] at hg₁; rw [hsq₂] at hg₂
  refine le_trans (le_of_eq ?_) (mul_le_mul hg₁ hg₂ (by positivity) (by positivity))
  rw [mul_mul_mul_comm, ← Real.exp_add]
  congr 1
  · rw [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg m)]; ring
  · congr 1; ring

/-- On `fun _ ↦ true` in dimension `d ≥ 1`, `uniqueInfBondCluster` is `Set.univ`. -/
@[simp]
theorem uniqueInfBondCluster_allTrue (d : ℕ) [NeZero d] :
    (intLatticeGraph d).uniqueInfBondCluster (fun _ ↦ true) = Set.univ := by
  have hinf_univ : (Set.univ : Set (Fin d → ℤ)).Infinite := by
    let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
    have hinj : Function.Injective (fun m : ℤ ↦ intAxisPoint d i₀ m) := fun _ _ h ↦ by
      simpa using congrFun h i₀
    exact Set.infinite_univ.image hinj.injOn |>.mono (Set.subset_univ _)
  ext x; simp only [mem_uniqueInfBondCluster, Set.mem_univ, iff_true]
  rw [show (intLatticeGraph d).bondCluster (fun _ ↦ true) x = Set.univ by
    ext y; simp only [mem_bondCluster, bondOpenGraph_true, Set.mem_univ, iff_true]
    exact (connected_intLatticeGraph d).preconnected x y]
  exact hinf_univ

/-- **$d = 2, p = 1$ full conclusion witness (under standard Lean axioms)**: at $d = 2$ and $p = 1$,
`bondCritProb 0 < 1` and the full existential conclusion of
`barlow_quenched_heatKernel_lower_bound` holds with $R \equiv 0$, $c = 1 / 32$, $c' = 32$,
$c_{\mathrm{tail}} = 1$, and $\theta = 1$. -/
theorem intLatticeClusterWalkKernel_allTrue_dim_two_gaussian_lower_bound :
    (intLatticeGraph 2).bondCritProb 0 < ((1 : unitInterval) : ℝ) ∧
      ∃ (R : (Fin 2 → ℤ) → (intLatticeGraph 2).BondConfig → ℕ∞) (c c' c_tail θ : ℝ),
        0 < c ∧ 0 < c' ∧ 0 < θ ∧ (∀ x : Fin 2 → ℤ, Measurable (R x)) ∧
        (∀ᵐ μ ∂((intLatticeGraph 2).bondMeasure (1 : unitInterval)),
          ∀ x ∈ (intLatticeGraph 2).uniqueInfBondCluster μ,
            ∀ y ∈ (intLatticeGraph 2).uniqueInfBondCluster μ, ∀ n : ℕ,
              1 ≤ n → R x μ ≤ (n : ℕ∞) →
              ((intLatticeGraph 2).bondOpenGraph μ).dist x y ≤ n →
              (c / (n : ℝ) ^ (((2 : ℕ) : ℝ) / 2)) *
                  Real.exp (-c' * ((((intLatticeGraph 2).bondOpenGraph μ).dist x y : ℝ) ^ 2 /
                    (n : ℝ))) ≤
                ((intLatticeClusterWalkKernel 2 μ ^ n) x).real {y} +
                  ((intLatticeClusterWalkKernel 2 μ ^ (n + 1)) x).real {y}) ∧
        (∀ (x : Fin 2 → ℤ) (n : ℕ),
          ((intLatticeGraph 2).bondMeasure (1 : unitInterval)).real
              {μ | x ∈ (intLatticeGraph 2).uniqueInfBondCluster μ ∧ (n : ℕ∞) ≤ R x μ} ≤
            c_tail * Real.exp (-((n : ℝ) ^ θ))) := by
  refine ⟨lt_of_le_of_lt (bondCritProb_intLatticeGraph_two_le_half 0) (by norm_num), ?_⟩
  have hmeas : MeasurableSet ({(fun _ : (intLatticeGraph 2).edgeSet ↦ true)} :
      Set (intLatticeGraph 2).BondConfig) := by
    rw [show ({(fun _ : (intLatticeGraph 2).edgeSet ↦ true)} : Set _) =
      ⋂ e : (intLatticeGraph 2).edgeSet, (fun μ : (intLatticeGraph 2).BondConfig ↦ μ e) ⁻¹' {true}
      by ext μ; simp [funext_iff]]
    exact .iInter fun e ↦ MeasurableSet.of_discrete.preimage (measurable_pi_apply e)
  refine ⟨fun _ _ ↦ 0, 1 / 32, 32, 1, 1, by norm_num, by norm_num, zero_lt_one,
    fun _ ↦ measurable_const, ?_, ?_⟩
  · have hae : ∀ᵐ μ ∂((intLatticeGraph 2).bondMeasure (1 : unitInterval)),
        μ = fun _ ↦ true := by
      rw [ae_iff, bondMeasure_def, bernoulliHomMeasure_one]
      change (Measure.dirac (fun _ ↦ true)) ({fun _ ↦ true}ᶜ) = 0
      rw [Measure.dirac_apply' _ hmeas.compl]; simp
    filter_upwards [hae] with μ hμ x _ y _ n hn _ hdist_chem
    subst hμ
    rw [bondOpenGraph_true, intLatticeGraph_dist_eq_intL1Dist] at hdist_chem ⊢
    have hdist2 : (y 0 - x 0).natAbs + (y 1 - x 1).natAbs ≤ n := by
      rw [intL1Dist_comm] at hdist_chem
      simpa [intL1Dist_def, intL1Norm_def, Fin.sum_univ_two] using hdist_chem
    have hl1_eq : (intL1Dist x y : ℝ) =
        (((y 0 - x 0).natAbs : ℝ) + ((y 1 - x 1).natAbs : ℝ)) := by
      rw [intL1Dist_comm, intL1Dist_def, intL1Norm_def, Fin.sum_univ_two]; push_cast; rfl
    have hl2_le_l1 : ((y 0 - x 0 : ℤ) : ℝ) ^ 2 + ((y 1 - x 1 : ℤ) : ℝ) ^ 2 ≤
        (intL1Dist x y : ℝ) ^ 2 := by
      rw [hl1_eq]
      have h0 : ((y 0 - x 0 : ℤ) : ℝ) ^ 2 = ((y 0 - x 0).natAbs : ℝ) ^ 2 := by simp
      have h1 : ((y 1 - x 1 : ℤ) : ℝ) ^ 2 = ((y 1 - x 1).natAbs : ℝ) ^ 2 := by simp
      rw [h0, h1]
      nlinarith [Nat.cast_nonneg (α := ℝ) (y 0 - x 0).natAbs,
        Nat.cast_nonneg (α := ℝ) (y 1 - x 1).natAbs]
    rw [show (n : ℝ) ^ (((2 : ℕ) : ℝ) / 2) = (n : ℝ) by
        rw [show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one]]
    have hle_of_m : ∀ m : ℕ, (m = n ∨ m = n + 1) →
        (((y 0 - x 0) + (y 1 - x 1) + (m : ℤ)) % 2 = 0) → ((1 / 32 : ℝ) / (n : ℝ)) *
          Real.exp (-32 * ((intL1Dist x y : ℝ) ^ 2 / (n : ℝ))) ≤
        ((intLatticeClusterWalkKernel 2 (fun _ ↦ true) ^ m) x).real {y} := fun m hm_eq hpar ↦ by
      have hm1 : 1 ≤ m := by omega
      have hm2n : (m : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : m ≤ 2 * n)
      have hnm : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : n ≤ m)
      refine le_trans ?_
        (intLatticeClusterWalkKernel_allTrue_dim_two_gaussian_lower hm1 (by omega) hpar)
      have hpre : (1 / 32 : ℝ) / (n : ℝ) ≤ (1 / 16 : ℝ) / (m : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      have hdiv1 : (((y 0 - x 0 : ℤ) : ℝ) ^ 2 + ((y 1 - x 1 : ℤ) : ℝ) ^ 2) / (m : ℝ) ≤
          (((y 0 - x 0 : ℤ) : ℝ) ^ 2 + ((y 1 - x 1 : ℤ) : ℝ) ^ 2) / (n : ℝ) :=
        div_le_div_of_nonneg_left
          (add_nonneg (sq_nonneg ((y 0 - x 0 : ℤ) : ℝ)) (sq_nonneg ((y 1 - x 1 : ℤ) : ℝ)))
          (by positivity : (0 : ℝ) < (n : ℝ)) hnm
      have hdiv2 : (((y 0 - x 0 : ℤ) : ℝ) ^ 2 + ((y 1 - x 1 : ℤ) : ℝ) ^ 2) / (n : ℝ) ≤
          (intL1Dist x y : ℝ) ^ 2 / (n : ℝ) :=
        div_le_div_of_nonneg_right hl2_le_l1 (Nat.cast_nonneg n)
      exact mul_le_mul hpre (Real.exp_le_exp.mpr (by linarith)) (by positivity) (by positivity)
    by_cases hpar : ((y 0 - x 0) + (y 1 - x 1) + (n : ℤ)) % 2 = 0
    · exact (hle_of_m n (Or.inl rfl) hpar).trans (le_add_of_nonneg_right measureReal_nonneg)
    · exact (hle_of_m (n + 1) (Or.inr rfl) (by omega)).trans
        (le_add_of_nonneg_left measureReal_nonneg)
  · intro x n; cases n with
    | zero =>
      simp only [Nat.cast_zero, Real.rpow_one, neg_zero, Real.exp_zero, mul_one]
      exact measureReal_le_one
    | succ k =>
      rw [show {μ : (intLatticeGraph 2).BondConfig |
        x ∈ (intLatticeGraph 2).uniqueInfBondCluster μ ∧ ((k + 1 : ℕ) : ℕ∞) ≤ 0} = ∅ by ext; simp,
        measureReal_empty]
      exact mul_nonneg zero_le_one (Real.exp_nonneg _)

end AllOpenPlanarGaussianWitness

/-! ### disproof of $\rho = 1$ for supercritical percolation ($p < 1$) (under standard Lean axioms)
-/

section RhoOneDisproof

private lemma mem_uniqueInfBondCluster_intLatticeBondShift {d : ℕ} (z : Fin d → ℤ)
    (μ : (intLatticeGraph d).BondConfig) (v : Fin d → ℤ) :
    v ∈ (intLatticeGraph d).uniqueInfBondCluster (intLatticeBondShift d z μ) ↔
      v + z ∈ (intLatticeGraph d).uniqueInfBondCluster μ := by
  have hreach : ∀ a b : Fin d → ℤ,
      ((intLatticeGraph d).bondOpenGraph (intLatticeBondShift d z μ)).Reachable a b ↔
        ((intLatticeGraph d).bondOpenGraph μ).Reachable (a + z) (b + z) := fun a b ↦
    ⟨fun ⟨w⟩ ↦ ⟨w.map ⟨(· + z), fun h ↦ (bondOpenGraph_intLatticeBondShift_adj z μ _ _).mp h⟩⟩,
     fun ⟨w⟩ ↦ ⟨(w.map ⟨(· - z),
       fun h ↦ (bondOpenGraph_intLatticeBondShift_adj z μ _ _).mpr (by simpa using h)⟩).copy
       (by simp) (by simp)⟩⟩
  rw [mem_uniqueInfBondCluster, mem_uniqueInfBondCluster,
    show (intLatticeGraph d).bondCluster (intLatticeBondShift d z μ) v =
      Equiv.addRight z ⁻¹' (intLatticeGraph d).bondCluster μ (v + z) from
      Set.ext fun u ↦ (mem_bondCluster _ _ v u).trans
        ((hreach v u).trans (mem_bondCluster _ _ (v + z) (u + z)).symm)]
  exact ⟨fun h ↦ (h.image (Equiv.addRight z).injective.injOn).mono (Set.image_preimage_subset _ _),
    fun h ↦ h.preimage fun y _ ↦ ⟨y - z, by simp⟩⟩

private lemma bondMeasure_pos_of_finset_override_aux {d : ℕ} {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (F : Finset (intLatticeGraph d).edgeSet)
    (η : ↥(F : Set (intLatticeGraph d).edgeSet) → Bool)
    {A B : Set (intLatticeGraph d).BondConfig} (hB : MeasurableSet B)
    (hA_pos : 0 < (intLatticeGraph d).bondMeasure p A)
    (hmap : ∀ ω ∈ A,
      (splitSetMeasurableEquiv (F : Set _)).symm (η, (F : Set _)ᶜ.domRestrict ω) ∈ B) :
    0 < (intLatticeGraph d).bondMeasure p B := by
  let S : Set (intLatticeGraph d).edgeSet := F; let eqv := splitSetMeasurableEquiv S
  let μ₁ := bernoulliProdMeasure (fun _ : S ↦ p)
  let μ₂ := bernoulliProdMeasure (fun _ : (Sᶜ : Set (intLatticeGraph d).edgeSet) ↦ p)
  have hmp : MeasurePreserving eqv ((intLatticeGraph d).bondMeasure p) (μ₁.prod μ₂) := by
    rw [bondMeasure_def, bernoulliHomMeasure_def]
    exact measurePreserving_splitSetMeasurableEquiv (fun _ ↦ p) S
  let U : Set ((Sᶜ : Set (intLatticeGraph d).edgeSet) → Bool) := {ζ | eqv.symm (η, ζ) ∈ B}
  have hmU : MeasurableSet U :=
    hB.preimage (eqv.symm.measurable.comp (measurable_const.prodMk measurable_id))
  have hU_pos : 0 < μ₂ U := hA_pos.trans_le <|
    (measure_mono (show A ⊆ eqv ⁻¹' (Set.univ ×ˢ U) from fun ω hω ↦ ⟨trivial, hmap ω hω⟩)).trans_eq
      <| by rw [hmp.measure_preimage (MeasurableSet.univ.prod hmU).nullMeasurableSet,
        Measure.prod_prod, measure_univ, one_mul]
  have hη_pos : 0 < μ₁ {η} := by
    rw [bernoulliProdMeasure_singleton, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro e _; cases η e <;> simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, ENNReal.coe_eq_zero]
      <;> intro h0
    · linarith [show 1 - (p : ℝ) = 0 by
        simpa [unitInterval.coe_symm_eq] using congrArg NNReal.toReal h0]
    · linarith [show (p : ℝ) = 0 by simpa using congrArg NNReal.toReal h0]
  exact (ENNReal.mul_pos hη_pos.ne' hU_pos.ne').trans_le <| (Measure.prod_prod _ _).symm.trans_le <|
    (measure_mono (by rintro ⟨ξ, ζ⟩ ⟨hξ, hζ⟩; obtain rfl := Set.mem_singleton_iff.mp hξ; exact hζ :
      ({η} : Set (S → Bool)) ×ˢ U ⊆ eqv.symm ⁻¹' B)).trans_eq
      (hmp.symm.measure_preimage hB.nullMeasurableSet)

private lemma bondMeasure_origin_infCluster_and_axisEdge_false_pos {d : ℕ} (hd : 2 ≤ d)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp_lt : (p : ℝ) < 1)
    (hθ_meas :
      0 < (intLatticeGraph d).bondMeasure p ((intLatticeGraph d).bondInfClusterEvent 0))
    (i₀ : Fin d) (hi₀ : i₀ = ⟨0, by omega⟩) :
    let e₁ := intAxisPoint d i₀ 1
    let hadj₀₁ : (intLatticeGraph d).Adj 0 e₁ :=
      intLatticeGraph_adj_iff_exists_unique_coord.mpr
        ⟨i₀, fun j hj ↦ by simp [e₁, hj], by simp [e₁]⟩
    let ed₀₁ : (intLatticeGraph d).edgeSet := ⟨s(0, e₁), (intLatticeGraph d).mem_edgeSet.mpr hadj₀₁⟩
    0 < (intLatticeGraph d).bondMeasure p
      {μ | (0 : Fin d → ℤ) ∈ (intLatticeGraph d).uniqueInfBondCluster μ ∧ μ ed₀₁ = false} := by
  classical
  intro e₁ hadj₀₁ ed₀₁
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi₁₀ : i₁ ≠ i₀ := by simp [i₁, hi₀]
  let e₂ := intAxisPoint d i₁ 1
  have hadj₀₂ : (intLatticeGraph d).Adj 0 e₂ :=
    intLatticeGraph_adj_iff_exists_unique_coord.mpr ⟨i₁, fun j hj ↦ by simp [e₂, hj], by simp [e₂]⟩
  have hadj₂_₁₂ : (intLatticeGraph d).Adj e₂ (e₁ + e₂) :=
    intLatticeGraph_adj_iff_exists_unique_coord.mpr ⟨i₀, fun j hj ↦ by simp [e₁, hj], by simp [e₁]⟩
  have hadj₁₂_₁ : (intLatticeGraph d).Adj (e₁ + e₂) e₁ :=
    intLatticeGraph_adj_iff_exists_unique_coord.mpr ⟨i₁, fun j hj ↦ by simp [e₂, hj], by simp [e₂]⟩
  let ed₀₂ : (intLatticeGraph d).edgeSet := ⟨s(0, e₂), (intLatticeGraph d).mem_edgeSet.mpr hadj₀₂⟩
  let ed₂_₁₂ : (intLatticeGraph d).edgeSet :=
    ⟨s(e₂, e₁ + e₂), (intLatticeGraph d).mem_edgeSet.mpr hadj₂_₁₂⟩
  let ed₁₂_₁ : (intLatticeGraph d).edgeSet :=
    ⟨s(e₁ + e₂, e₁), (intLatticeGraph d).mem_edgeSet.mpr hadj₁₂_₁⟩
  have hed₀₁_coord : ∀ u ∈ ed₀₁.1, u i₁ = 0 := fun u hu ↦ by
    rcases Sym2.mem_iff.mp hu with rfl | rfl <;> simp [e₁, hi₁₀]
  have hne₀₂ : ed₀₂ ≠ ed₀₁ := fun h ↦ by
    have hm := hed₀₁_coord e₂ (h ▸ Sym2.mem_mk_right 0 e₂); simp [e₂] at hm
  have hne₂_₁₂ : ed₂_₁₂ ≠ ed₀₁ := fun h ↦ by
    have hm := hed₀₁_coord e₂ (h ▸ Sym2.mem_mk_left e₂ (e₁ + e₂)); simp [e₂] at hm
  have hne₁₂_₁ : ed₁₂_₁ ≠ ed₀₁ := fun h ↦ by
    have hm := hed₀₁_coord (e₁ + e₂) (h ▸ Sym2.mem_mk_left (e₁ + e₂) e₁)
    simp [e₁, e₂, hi₁₀] at hm
  let F : Finset (intLatticeGraph d).edgeSet := {ed₀₁, ed₀₂, ed₂_₁₂, ed₁₂_₁}
  let η₀ : ↥(F : Set (intLatticeGraph d).edgeSet) → Bool := fun e ↦ decide (e.1 ≠ ed₀₁)
  let E : Set (intLatticeGraph d).BondConfig :=
    {μ | (0 : Fin d → ℤ) ∈ (intLatticeGraph d).uniqueInfBondCluster μ ∧ μ ed₀₁ = false}
  have hmE : MeasurableSet E := ((intLatticeGraph d).measurableSet_bondInfClusterEvent 0).inter
    ((measurableSet_singleton false).preimage (measurable_pi_apply ed₀₁))
  refine bondMeasure_pos_of_finset_override_aux hp0 hp_lt F η₀ hmE hθ_meas fun ω hω ↦ ?_
  let S : Set (intLatticeGraph d).edgeSet := F
  let ω' := (splitSetMeasurableEquiv S).symm (η₀, (Sᶜ : Set _).domRestrict ω)
  have hcl : ω' ed₀₁ = false := by
    have hm : ed₀₁ ∈ S := by simp [S, F]
    simp [ω', splitSetMeasurableEquiv_symm_apply_of_mem S _ hm, η₀]
  have hopenF : ∀ {u v : Fin d → ℤ} (h : (intLatticeGraph d).Adj u v),
      (⟨s(u, v), (intLatticeGraph d).mem_edgeSet.mpr h⟩ : (intLatticeGraph d).edgeSet) ∈ S →
      (⟨s(u, v), (intLatticeGraph d).mem_edgeSet.mpr h⟩ : (intLatticeGraph d).edgeSet) ≠ ed₀₁ →
      ((intLatticeGraph d).bondOpenGraph ω').Adj u v := fun h hm hne ↦
    ⟨h, by dsimp only [ω']; rw [splitSetMeasurableEquiv_symm_apply_of_mem S _ hm]; simpa [η₀]⟩
  have hdetour : ((intLatticeGraph d).bondOpenGraph ω').Reachable 0 e₁ :=
    (hopenF hadj₀₂ (by simp [S, F, ed₀₂]) hne₀₂).reachable.trans <|
      (hopenF hadj₂_₁₂ (by simp [S, F, ed₂_₁₂]) hne₂_₁₂).reachable.trans
        (hopenF hadj₁₂_₁ (by simp [S, F, ed₁₂_₁]) hne₁₂_₁).reachable
  have hwalk : ∀ {a b : Fin d → ℤ}, ((intLatticeGraph d).bondOpenGraph ω).Walk a b →
      ((intLatticeGraph d).bondOpenGraph ω').Reachable a b := by
    intro a b w; induction w with
    | nil => exact Reachable.refl _
    | @cons u v _ hadj _ ih =>
      obtain ⟨huv, _⟩ := hadj
      let euv : (intLatticeGraph d).edgeSet := ⟨s(u, v), (intLatticeGraph d).mem_edgeSet.mpr huv⟩
      have hstep : ((intLatticeGraph d).bondOpenGraph ω').Reachable u v := by
        by_cases heq : euv = ed₀₁
        · rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hdetour
          · exact hdetour.symm
        · by_cases hm : euv ∈ S
          · exact (hopenF huv hm heq).reachable
          · refine Adj.reachable ⟨huv, ?_⟩
            change ω' euv = true; dsimp only [ω']
            rwa [splitSetMeasurableEquiv_symm_apply_of_notMem S _ hm]
      exact hstep.trans ih
  refine ⟨?_, hcl⟩; rw [mem_uniqueInfBondCluster]
  exact ((mem_bondInfClusterEvent _ 0 ω).mp hω).mono fun y hy ↦ by
    obtain ⟨w⟩ := (mem_bondCluster _ ω 0 y).mp hy
    exact (mem_bondCluster _ ω' 0 y).mpr (hwalk w)

private lemma clusterWalkKernel_pow_axis_eq_zero_of_edge_closed {d : ℕ}
    {μ : (intLatticeGraph d).BondConfig} (i₀ : Fin d) {M : ℕ} (hM : 1 ≤ M)
    (h0C : (0 : Fin d → ℤ) ∈ (intLatticeGraph d).uniqueInfBondCluster μ)
    (hadj₀₁ : (intLatticeGraph d).Adj 0 (intAxisPoint d i₀ 1))
    (hcl : μ ⟨s(0, intAxisPoint d i₀ 1), (intLatticeGraph d).mem_edgeSet.mpr hadj₀₁⟩ = false) :
    ((intLatticeClusterWalkKernel d μ ^ M) 0).real {M • intAxisPoint d i₀ 1} = 0 := by
  let e₁ := intAxisPoint d i₀ 1
  have hne_open0 := intLatticeOpenNeighbors_nonempty_of_mem_uniqueInfBondCluster h0C
  have hMe₁_apply : ∀ j : Fin d, (M • e₁) j = if j = i₀ then (M : ℤ) else 0 := fun j ↦ by
    simp only [Pi.smul_apply, e₁, intAxisPoint_apply, nsmul_eq_mul]; split_ifs <;> ring
  have henn0 : ((intLatticeClusterWalkKernel d μ ^ M) 0) {M • e₁} = 0 := by
    nth_rw 1 [show M = 1 + (M - 1) by omega]
    rw [Kernel.pow_add_apply_eq_lintegral _ 1 (M - 1) 0 (measurableSet_singleton (M • e₁)),
      pow_one, intLatticeClusterWalkKernel_apply_of_nonempty hne_open0, lintegral_smul_measure,
      lintegral_finsetSum_measure, Finset.sum_eq_zero fun z hz ↦ ?_, smul_eq_mul, mul_zero]
    rw [lintegral_dirac' _ (Kernel.measurable_coe _ (measurableSet_singleton (M • e₁)))]
    obtain ⟨hadj0z, hopen0z⟩ := mem_intLatticeOpenNeighbors.mp hz
    have hzne : z ≠ e₁ := fun hze ↦ by
      subst hze; exact Bool.false_ne_true (hcl.symm.trans hopen0z)
    have hzi₀_le : z i₀ ≤ 0 := by
      by_contra hgt; push Not at hgt
      obtain ⟨j', hj_eq, hj_abs⟩ := intLatticeGraph_adj_iff_exists_unique_coord.mp hadj0z
      have hj'_eq : j' = i₀ := by
        by_contra hne_j; have h0z := hj_eq i₀ (Ne.symm hne_j)
        simp only [Pi.zero_apply] at h0z; omega
      have hz1 : z i₀ = 1 := by
        subst hj'_eq
        simp only [Pi.zero_apply, zero_sub, abs_neg] at hj_abs
        rcases abs_cases (z j') with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      exact hzne <| funext fun k ↦ by
        by_cases hk : k = i₀
        · subst hk; simp [e₁, hz1]
        · have h0k := hj_eq k (hj'_eq ▸ hk); simp [e₁, hk, ← h0k]
    have hle_sum : (z i₀ - (M • e₁) i₀).natAbs ≤ intL1Dist z (M • e₁) := by
      rw [intL1Dist_def, intL1Norm_def]
      exact Finset.single_le_sum (f := fun k : Fin d ↦ (z k - (M • e₁) k).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
    have hcoord : M ≤ (z i₀ - (M • e₁) i₀).natAbs := by
      rw [hMe₁_apply i₀, ite_eq_left rfl]; omega
    exact intLatticeClusterWalkKernel_pow_apply_eq_zero_of_lt_intL1Dist (by omega)
  rw [measureReal_def, henn0, ENNReal.toReal_zero]

/-- **Disproof of $\rho = 1$ in the quenched heat-kernel lower bound (under standard Lean axioms)**:
for every $d \ge 2$ and supercritical $p < 1$ ($\theta_{\mathbb{Z}^d}^{\mathrm{bond}}(p, 0) > 0$),
replacing the chemical-distance horizon $d_\mu(x, y) \le n$ in
`barlow_quenched_heatKernel_lower_bound` by the $\ell_1$-distance horizon $n \ge \|x - y\|_1$
($\rho = 1$) fails. -/
theorem not_quenched_heatKernel_lower_bound_rho_one {d : ℕ} (hd : 2 ≤ d)
    {p : unitInterval} (hp_lt : (p : ℝ) < 1) (hθ : 0 < (intLatticeGraph d).bondTheta p 0) :
    ¬ ∃ (Ω₁ : Set (intLatticeGraph d).BondConfig)
        (R : (Fin d → ℤ) → (intLatticeGraph d).BondConfig → ℕ∞) (c c' : ℝ),
        MeasurableSet Ω₁ ∧ (intLatticeGraph d).bondMeasure p Ω₁ = 1 ∧ 0 < c ∧ 0 < c' ∧
        (∀ μ ∈ Ω₁, ∀ x ∈ (intLatticeGraph d).uniqueInfBondCluster μ, R x μ < ⊤) ∧
        (∀ μ ∈ Ω₁, ∀ x ∈ (intLatticeGraph d).uniqueInfBondCluster μ,
          ∀ y ∈ (intLatticeGraph d).uniqueInfBondCluster μ, ∀ n : ℕ,
          1 ≤ n → R x μ ≤ (n : ℕ∞) → intL1Dist x y ≤ n →
          (c / (n : ℝ) ^ ((d : ℝ) / 2)) *
              Real.exp (-c' * ((∑ i : Fin d, ((x i - y i : ℤ) : ℝ) ^ 2) / (n : ℝ))) ≤
            ((intLatticeClusterWalkKernel d μ ^ n) x).real {y} +
              ((intLatticeClusterWalkKernel d μ ^ (n + 1)) x).real {y}) := by
  classical
  rintro ⟨Ω₁, R, c, _, hΩ₁m, hΩ₁1, hc, _, hRfin, hHK⟩
  have hp0 : 0 < (p : ℝ) := by
    by_contra hp_le
    have hp_eq : p = 0 := Subtype.ext (le_antisymm (not_lt.mp hp_le) p.2.1)
    rw [hp_eq, bondTheta_zero] at hθ; exact lt_irrefl 0 hθ
  have hθ_meas :
      0 < (intLatticeGraph d).bondMeasure p ((intLatticeGraph d).bondInfClusterEvent 0) :=
    pos_iff_ne_zero.mpr fun h0 ↦ by
      rw [bondTheta_def, measureReal_def, h0, ENNReal.toReal_zero] at hθ; exact lt_irrefl 0 hθ
  let i₀ : Fin d := ⟨0, by omega⟩
  let e₁ := intAxisPoint d i₀ 1
  have hadj₀₁ : (intLatticeGraph d).Adj 0 e₁ :=
    intLatticeGraph_adj_iff_exists_unique_coord.mpr ⟨i₀, fun j hj ↦ by simp [e₁, hj], by simp [e₁]⟩
  let ed₀₁ : (intLatticeGraph d).edgeSet := ⟨s(0, e₁), (intLatticeGraph d).mem_edgeSet.mpr hadj₀₁⟩
  let E : Set (intLatticeGraph d).BondConfig :=
    {μ | (0 : Fin d → ℤ) ∈ (intLatticeGraph d).uniqueInfBondCluster μ ∧ μ ed₀₁ = false}
  have hE_pos : 0 < (intLatticeGraph d).bondMeasure p E :=
    bondMeasure_origin_infCluster_and_axisEdge_false_pos hd hp0 hp_lt hθ_meas i₀ rfl
  let A : ℕ → Set (intLatticeGraph d).BondConfig :=
    fun N ↦ ⋃ (M : ℕ) (_ : N ≤ M), (intLatticeGraph d).bondInfClusterEvent (M • e₁)
  let R_inf : Set (intLatticeGraph d).BondConfig := ⋂ N : ℕ, A N
  have hmA : ∀ N : ℕ, MeasurableSet (A N) := fun N ↦
    .iUnion fun M ↦ .iUnion fun _ ↦ (intLatticeGraph d).measurableSet_bondInfClusterEvent (M • e₁)
  have hmI : MeasurableSet R_inf := .iInter hmA
  have hinvI : intLatticeBondShift d e₁ ⁻¹' R_inf = R_inf := by
    ext μ; simp only [R_inf, A, Set.mem_preimage, Set.mem_iInter, Set.mem_iUnion]
    have hsh : ∀ M : ℕ, intLatticeBondShift d e₁ μ ∈
        (intLatticeGraph d).bondInfClusterEvent (M • e₁) ↔
        μ ∈ (intLatticeGraph d).bondInfClusterEvent ((M + 1) • e₁) := fun M ↦ by
      rw [mem_bondInfClusterEvent, mem_bondInfClusterEvent, ← mem_uniqueInfBondCluster,
        ← mem_uniqueInfBondCluster, mem_uniqueInfBondCluster_intLatticeBondShift, succ_nsmul]
    simp_rw [hsh]
    exact ⟨fun h N ↦ let ⟨M, hMN, hM⟩ := h N; ⟨M + 1, by omega, hM⟩,
      fun h N ↦ let ⟨M', hM'N, hM'⟩ := h (N + 1);
        ⟨M' - 1, by omega, by rwa [show M' - 1 + 1 = M' by omega]⟩⟩
  have he₁_ne : e₁ ≠ 0 := fun h ↦ by have h0 := congrFun h i₀; simp [e₁] at h0
  have hanti : Antitone A := fun _ _ hN _ hμ ↦ by
    simp only [A, Set.mem_iUnion] at hμ ⊢
    obtain ⟨M, hMN₂, hM⟩ := hμ; exact ⟨M, le_trans hN hMN₂, hM⟩
  have hI_pos : 0 < (intLatticeGraph d).bondMeasure p R_inf := by
    rw [show R_inf = ⋂ N : ℕ, A N from rfl,
      hanti.measure_iInter (fun N ↦ (hmA N).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
    refine hθ_meas.trans_le (le_iInf fun N ↦ ?_)
    have hpreN : intLatticeBondShift d (N • e₁) ⁻¹' ((intLatticeGraph d).bondInfClusterEvent 0) =
        (intLatticeGraph d).bondInfClusterEvent (N • e₁) := by
      ext μ; rw [Set.mem_preimage, mem_bondInfClusterEvent, mem_bondInfClusterEvent,
        ← mem_uniqueInfBondCluster, ← mem_uniqueInfBondCluster,
        mem_uniqueInfBondCluster_intLatticeBondShift, zero_add]
    rw [← (measurePreserving_intLatticeBondShift d (N • e₁) p).measure_preimage
      ((intLatticeGraph d).measurableSet_bondInfClusterEvent 0).nullMeasurableSet, hpreN]
    exact measure_mono fun μ hμ ↦ Set.mem_iUnion₂.mpr ⟨N, le_rfl, hμ⟩
  have hI1 : (intLatticeGraph d).bondMeasure p R_inf = 1 :=
    (bondMeasure_eq_zero_or_one_of_intLatticeBondShift_invariant he₁_ne p hmI hinvI).resolve_left
      hI_pos.ne'
  have hne_inter : (Ω₁ ∩ R_inf ∩ E).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : E ⊆ Ω₁ᶜ ∪ R_infᶜ := fun μ hμE ↦ by
      by_contra hnot; rw [Set.mem_union, Set.mem_compl_iff, Set.mem_compl_iff] at hnot
      push Not at hnot; exact Set.eq_empty_iff_forall_notMem.mp hemp μ ⟨⟨hnot.1, hnot.2⟩, hμE⟩
    have hΩc := (prob_compl_eq_zero_iff hΩ₁m).mpr hΩ₁1
    have hIc := (prob_compl_eq_zero_iff hmI).mpr hI1
    exact hE_pos.ne' (le_antisymm
      ((measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hΩc, hIc, add_zero])))
      bot_le)
  obtain ⟨μ, ⟨hμΩ, hμI⟩, h0C, hcl₀₁⟩ := hne_inter
  have hR0_lt : R 0 μ < ⊤ := hRfin μ hμΩ 0 h0C
  let r₀ : ℕ := (R 0 μ).toNat
  have hμI' : ∀ N : ℕ, ∃ M ≥ N, M • e₁ ∈ (intLatticeGraph d).uniqueInfBondCluster μ := fun N ↦ by
    have hN := Set.mem_iInter.mp hμI N
    simp only [A, Set.mem_iUnion, mem_bondInfClusterEvent, ← mem_uniqueInfBondCluster] at hN
    obtain ⟨M, hMN, hM⟩ := hN; exact ⟨M, hMN, hM⟩
  obtain ⟨M, hM_max, hMC⟩ := hμI' (max r₀ 1)
  have hM1 : 1 ≤ M := le_trans (le_max_right r₀ 1) hM_max
  have hRM : R 0 μ ≤ (M : ℕ∞) := by
    rw [(ENat.natCast_toNat hR0_lt.ne).symm]; exact_mod_cast le_trans (le_max_left r₀ 1) hM_max
  have hMe₁_apply : ∀ j : Fin d, (M • e₁) j = if j = i₀ then (M : ℤ) else 0 := fun j ↦ by
    simp only [Pi.smul_apply, e₁, intAxisPoint_apply, nsmul_eq_mul]; split_ifs <;> ring
  have hdist_M : intL1Dist 0 (M • e₁) = M := by
    rw [intL1Dist_zero_left, intL1Norm_def,
      Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [hMe₁_apply j, hj])
        (fun hi ↦ False.elim (hi (Finset.mem_univ i₀)))]; simp [hMe₁_apply i₀]
  have hne_open0 := intLatticeOpenNeighbors_nonempty_of_mem_uniqueInfBondCluster h0C
  have hpar_M1 : ((intLatticeClusterWalkKernel d μ ^ (M + 1)) 0).real {M • e₁} = 0 := by
    refine intLatticeClusterWalkKernel_pow_real_eq_zero_of_ne_parity hne_open0 ?_
    rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [hMe₁_apply j, hj])
      (fun hi ↦ False.elim (hi (Finset.mem_univ i₀)))]; simp [hMe₁_apply i₀]; omega
  have hstep_M : ((intLatticeClusterWalkKernel d μ ^ M) 0).real {M • e₁} = 0 :=
    clusterWalkKernel_pow_axis_eq_zero_of_edge_closed i₀ hM1 h0C hadj₀₁ hcl₀₁
  have hlb := hHK μ hμΩ 0 h0C (M • e₁) hMC M hM1 hRM hdist_M.le
  rw [hstep_M, hpar_M1, add_zero] at hlb
  exact (not_le_of_gt
    (mul_pos (div_pos hc (Real.rpow_pos_of_pos (by positivity) _)) (Real.exp_pos _))) hlb

/-- Specialization of `not_quenched_heatKernel_lower_bound_rho_one` to
$p \in (p_c^{\mathrm{bond}}(\mathbb{Z}^d, 0), 1)$ for $d \ge 2$. -/
theorem not_quenched_heatKernel_lower_bound_rho_one_of_bondCritProb_lt {d : ℕ} (hd : 2 ≤ d)
    {p : unitInterval} (hp_gt : (intLatticeGraph d).bondCritProb 0 < (p : ℝ))
    (hp_lt : (p : ℝ) < 1) :
    ¬ ∃ (Ω₁ : Set (intLatticeGraph d).BondConfig)
        (R : (Fin d → ℤ) → (intLatticeGraph d).BondConfig → ℕ∞) (c c' : ℝ),
        MeasurableSet Ω₁ ∧ (intLatticeGraph d).bondMeasure p Ω₁ = 1 ∧ 0 < c ∧ 0 < c' ∧
        (∀ μ ∈ Ω₁, ∀ x ∈ (intLatticeGraph d).uniqueInfBondCluster μ, R x μ < ⊤) ∧
        (∀ μ ∈ Ω₁, ∀ x ∈ (intLatticeGraph d).uniqueInfBondCluster μ,
          ∀ y ∈ (intLatticeGraph d).uniqueInfBondCluster μ, ∀ n : ℕ,
          1 ≤ n → R x μ ≤ (n : ℕ∞) → intL1Dist x y ≤ n →
          (c / (n : ℝ) ^ ((d : ℝ) / 2)) *
              Real.exp (-c' * ((∑ i : Fin d, ((x i - y i : ℤ) : ℝ) ^ 2) / (n : ℝ))) ≤
            ((intLatticeClusterWalkKernel d μ ^ n) x).real {y} +
              ((intLatticeClusterWalkKernel d μ ^ (n + 1)) x).real {y}) :=
  not_quenched_heatKernel_lower_bound_rho_one hd hp_lt
    ((intLatticeGraph d).bondTheta_pos_of_bondCritProb_lt (connected_intLatticeGraph d) hp_gt 0)

end RhoOneDisproof

end PaperLib.SimpleGraph
