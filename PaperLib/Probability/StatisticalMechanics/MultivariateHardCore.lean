module

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import TauCeti.Probability.Distributions.HardCore
public import TauCeti.Probability.MarkovChain.Examples.HardCore.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Multivariate Hard-Core Model, Tree Uniqueness Threshold, and Glauber Dynamics

For a finite simple graph $G = (V, E)$ and vertex-dependent nonnegative activities
$w : V \to \mathbb{R}_{\ge 0}$, the multivariate hard-core partition function assigns each
independent set $I \subseteq V$ weight $\prod_{v \in I} w(v)$ and sums over all independent sets
of $G$. This generalizes the univariate hard-core law (`SimpleGraph.hardCorePartition`,
`SimpleGraph.hardCorePMF`) and its single-site heat-bath Glauber dynamics
(`TauCeti.Probability.HardCore.kernel`) to arbitrary heterogeneous vertex activities.

We also define the classical hard-core uniqueness threshold on the $\Delta$-regular tree,
$\lambda_c(\Delta) = (\Delta - 1)^{\Delta - 1} / (\Delta - 2)^\Delta$ for $\Delta \ge 3$ (and
$\infty$ for $\Delta \le 2$), and prove the elementary strict lower bound
$e / \Delta < \lambda_c(\Delta)$ together with monotonicity and the upper bound
$\lambda_c(\Delta) \le 4$.

## Main declarations

- `SimpleGraph.IndepSet`, `SimpleGraph.IndepSet.empty`, `SimpleGraph.IndepSet.erase`,
  `SimpleGraph.IndepSet.occupy`, `SimpleGraph.IndepSet.inter`.
- `SimpleGraph.mvHardCoreWeight`, `SimpleGraph.mvHardCorePartition`,
  `SimpleGraph.mvHardCorePartition_const`, `SimpleGraph.mvHardCorePartition_bot`,
  `SimpleGraph.mvHardCorePartition_mono_weight`, `SimpleGraph.mvHardCorePartition_anti_graph`,
  `SimpleGraph.mvHardCorePartition_le_prod_one_add`, `SimpleGraph.mvHardCorePartition_le_exp_sum`,
  `SimpleGraph.mvHardCorePartition_equiv`.
- `SimpleGraph.mvHardCorePMF`, `SimpleGraph.mvHardCorePMF_single_site_balance`,
  `SimpleGraph.mvHardCoreGibbs`, `SimpleGraph.isProbDist_mvHardCoreGibbs`,
  `SimpleGraph.mvHardCoreGibbs_eq_pmf_toReal`.
- `SimpleGraph.hardCoreTreeThresholdReal`, `SimpleGraph.hardCoreTreeThreshold`,
  `SimpleGraph.hardCoreTreeThresholdReal_pos`, `SimpleGraph.hardCoreTreeThresholdReal_le_four`,
  `SimpleGraph.exp_one_div_lt_hardCoreTreeThresholdReal`,
  `SimpleGraph.ofReal_exp_one_div_lt_hardCoreTreeThreshold`.
- `SimpleGraph.mvGlauberMatrix`, `SimpleGraph.mvGlauberMatrix_nonneg`,
  `SimpleGraph.isStochasticMatrix_mvGlauberMatrix`,
  `SimpleGraph.isReversibleMeasure_mvGlauberMatrix`,
  `SimpleGraph.isStationaryMeasure_mvGlauberMatrix`,
  `SimpleGraph.mvGlauberMatrix_const_eq_kernel`.
-/

public section

open scoped BigOperators NNReal ENNReal
open Finset ProbabilityTheory

namespace SimpleGraph

/-! ### 1. Independent Set Carrier and Single-Site Operations -/

section IndepSet

variable {V : Type*}

/-- The type of finite independent vertex sets of a simple graph `G`, definitionally equal to
`TauCeti.Probability.HardCore.State G`. -/
abbrev IndepSet (G : SimpleGraph V) : Type _ :=
  {s : Finset V // G.IsIndepSet (s : Set V)}

/-- The empty independent set of a simple graph `G`. -/
def IndepSet.empty (G : SimpleGraph V) : G.IndepSet :=
  ⟨∅, by simp [isIndepSet_iff]⟩

/-- Unfolding identity for `IndepSet.empty`. -/
theorem IndepSet.empty_def (G : SimpleGraph V) :
    IndepSet.empty G = ⟨∅, by simp [isIndepSet_iff]⟩ := by rfl

/-- The underlying finite set of `IndepSet.empty` is `∅`. -/
@[simp, grind =]
theorem IndepSet.empty_val (G : SimpleGraph V) : (IndepSet.empty G).val = ∅ := by rfl

/-- Remove a vertex `v` from an independent set `I`. -/
def IndepSet.erase [DecidableEq V] {G : SimpleGraph V} (I : G.IndepSet) (v : V) : G.IndepSet :=
  ⟨I.val.erase v,
    I.property.mono (by simp only [Finset.coe_subset]; exact Finset.erase_subset v _)⟩

/-- Unfolding identity for `IndepSet.erase`. -/
theorem IndepSet.erase_def [DecidableEq V] {G : SimpleGraph V} (I : G.IndepSet) (v : V) :
    I.erase v = ⟨I.val.erase v,
      I.property.mono (by simp only [Finset.coe_subset]; exact Finset.erase_subset v _)⟩ := by
  rfl

/-- The underlying finite set of `I.erase v` is `I.val.erase v`. -/
@[simp, grind =]
theorem IndepSet.erase_val [DecidableEq V] {G : SimpleGraph V} (I : G.IndepSet) (v : V) :
    (I.erase v).val = I.val.erase v := by rfl

/-- Erasing a vertex not in `I` leaves `I` unchanged. -/
@[simp]
theorem IndepSet.erase_of_notMem [DecidableEq V] {G : SimpleGraph V} (I : G.IndepSet) {v : V}
    (hv : v ∉ I.val) : I.erase v = I :=
  Subtype.ext (Finset.erase_eq_of_notMem hv)

/-- Erasing a vertex twice is idempotent. -/
theorem IndepSet.erase_erase [DecidableEq V] {G : SimpleGraph V} (I : G.IndepSet) (v : V) :
    (I.erase v).erase v = I.erase v :=
  Subtype.ext (by simp [IndepSet.erase_val])

/-- Erasing a vertex from the empty independent set yields the empty independent set. -/
theorem IndepSet.erase_empty [DecidableEq V] (G : SimpleGraph V) (v : V) :
    (IndepSet.empty G).erase v = IndepSet.empty G :=
  Subtype.ext (by simp)

/-- Insert vertex `v` into `I` if the resulting set remains independent; otherwise erase `v`. -/
def IndepSet.occupy [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (I : G.IndepSet) (v : V) : G.IndepSet :=
  if h : G.IsIndepSet (↑(insert v I.val) : Set V) then ⟨insert v I.val, h⟩ else I.erase v

/-- Unfolding identity for `IndepSet.occupy`. -/
theorem IndepSet.occupy_def [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (I : G.IndepSet) (v : V) :
    I.occupy v =
      if h : G.IsIndepSet (↑(insert v I.val) : Set V) then
        ⟨insert v I.val, h⟩
      else I.erase v := by
  rfl

/-- If inserting `v` preserves independence, then `(I.occupy v).val = insert v I.val`. -/
theorem IndepSet.occupy_val_of_indep [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (I : G.IndepSet) (v : V) (h : G.IsIndepSet (↑(insert v I.val) : Set V)) :
    (I.occupy v).val = insert v I.val := by
  rw [IndepSet.occupy_def, dite_eq_left h]

/-- If inserting `v` violates independence, then `I.occupy v = I.erase v`. -/
theorem IndepSet.occupy_of_not_indep [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (I : G.IndepSet) (v : V) (h : ¬ G.IsIndepSet (↑(insert v I.val) : Set V)) :
    I.occupy v = I.erase v := by
  rw [IndepSet.occupy_def, dite_eq_right h]

/-- Erasing `v` after occupying `v` agrees with erasing `v` directly. -/
@[simp]
theorem IndepSet.erase_occupy [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (I : G.IndepSet) (v : V) : (I.occupy v).erase v = I.erase v := by
  rw [IndepSet.occupy_def]
  split_ifs with h
  · apply Subtype.ext
    simp [IndepSet.erase_val]
  · simp

/-- Occupying a vertex already present in `I` leaves `I` unchanged. -/
@[simp]
theorem IndepSet.occupy_of_mem [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (I : G.IndepSet) {v : V} (hv : v ∈ I.val) : I.occupy v = I := by
  have h : insert v I.val = I.val := Finset.insert_eq_of_mem hv
  rw [IndepSet.occupy_def, dite_eq_left (by rw [h]; exact I.property)]
  exact Subtype.ext h

/-- Occupying a vertex `v` after erasing it recovers `I` whenever `v ∈ I.val`. -/
@[simp]
theorem IndepSet.occupy_erase_of_mem [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (I : G.IndepSet) {v : V} (hv : v ∈ I.val) : (I.erase v).occupy v = I := by
  have h : insert v (I.erase v).val = I.val := by simp [hv]
  rw [IndepSet.occupy_def, dite_eq_left (by rw [h]; exact I.property)]
  exact Subtype.ext h

/-- The intersection of two independent sets is an independent set. -/
def IndepSet.inter [DecidableEq V] {G : SimpleGraph V} (I J : G.IndepSet) : G.IndepSet :=
  ⟨I.val ∩ J.val,
    I.property.mono (by simp only [Finset.coe_subset]; exact Finset.inter_subset_left)⟩

/-- Unfolding identity for `IndepSet.inter`. -/
theorem IndepSet.inter_def [DecidableEq V] {G : SimpleGraph V} (I J : G.IndepSet) :
    I.inter J = ⟨I.val ∩ J.val,
      I.property.mono (by simp only [Finset.coe_subset]; exact Finset.inter_subset_left)⟩ := by
  rfl

/-- The underlying finite set of `I.inter J` is `I.val ∩ J.val`. -/
@[simp, grind =]
theorem IndepSet.inter_val [DecidableEq V] {G : SimpleGraph V} (I J : G.IndepSet) :
    (I.inter J).val = I.val ∩ J.val := by rfl

/-- Intersection of independent sets is commutative. -/
theorem IndepSet.inter_comm [DecidableEq V] {G : SimpleGraph V} (I J : G.IndepSet) :
    I.inter J = J.inter I :=
  Subtype.ext (Finset.inter_comm I.val J.val)

/-- Intersection of an independent set with itself is itself. -/
@[simp]
theorem IndepSet.inter_self [DecidableEq V] {G : SimpleGraph V} (I : G.IndepSet) :
    I.inter I = I :=
  Subtype.ext (Finset.inter_self I.val)

/-- `IndepSet.erase` agrees with `TauCeti.Probability.HardCore.erase`. -/
theorem IndepSet.erase_eq_hardCore_erase [DecidableEq V] {G : SimpleGraph V}
    (I : G.IndepSet) (v : V) :
    I.erase v = TauCeti.Probability.HardCore.erase G I v :=
  Subtype.ext (by simp [TauCeti.Probability.HardCore.erase_val])

/-- `IndepSet.occupy` agrees with `TauCeti.Probability.HardCore.occupy`. -/
theorem IndepSet.occupy_eq_hardCore_occupy [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (I : G.IndepSet) (v : V) :
    I.occupy v = TauCeti.Probability.HardCore.occupy G I v := by
  by_cases h : G.IsIndepSet (↑(insert v I.val) : Set V)
  · apply Subtype.ext
    rw [IndepSet.occupy_val_of_indep I v h,
      TauCeti.Probability.HardCore.occupy_val_of_indep G I v h]
  · rw [IndepSet.occupy_of_not_indep I v h,
      TauCeti.Probability.HardCore.occupy_of_not_indep G I v h,
      IndepSet.erase_eq_hardCore_erase]

end IndepSet

/-! ### 2. Multivariate Hard-Core Weight, Partition Function, PMF, and Gibbs Distribution -/

section PartitionAndGibbs

variable {V : Type*}

/-- The multivariate hard-core weight of an independent set `I` under vertex activities `w`. -/
def mvHardCoreWeight {G : SimpleGraph V} (w : V → ℝ≥0) (I : G.IndepSet) : ℝ≥0 :=
  ∏ v ∈ I.val, w v

/-- Unfolding identity for `mvHardCoreWeight`. -/
theorem mvHardCoreWeight_def {G : SimpleGraph V} (w : V → ℝ≥0) (I : G.IndepSet) :
    mvHardCoreWeight w I = ∏ v ∈ I.val, w v := by rfl

/-- The empty independent set has multivariate hard-core weight `1`. -/
@[simp, grind =]
theorem mvHardCoreWeight_empty (G : SimpleGraph V) (w : V → ℝ≥0) :
    mvHardCoreWeight w (IndepSet.empty G) = 1 := by
  simp [mvHardCoreWeight_def]

/-- For a constant activity `a`, the multivariate weight reduces to `a ^ I.val.card`. -/
@[simp]
theorem mvHardCoreWeight_const {G : SimpleGraph V} (a : ℝ≥0) (I : G.IndepSet) :
    mvHardCoreWeight (fun _ ↦ a) I = a ^ I.val.card := by
  simp [mvHardCoreWeight_def]

/-- Factoring out the contribution of a single vertex `v` from `mvHardCoreWeight`. -/
theorem mvHardCoreWeight_eq_erase_mul [DecidableEq V] {G : SimpleGraph V}
    (w : V → ℝ≥0) (I : G.IndepSet) (v : V) :
    mvHardCoreWeight w I = mvHardCoreWeight w (I.erase v) * if v ∈ I.val then w v else 1 := by
  by_cases hv : v ∈ I.val
  · simp only [hv, ↓reduceIte, mvHardCoreWeight_def, IndepSet.erase_val]
    rw [mul_comm, Finset.mul_prod_erase I.val w hv]
  · simp [hv]

/-- The multivariate hard-core partition function of a finite simple graph `G` with vertex
activities `w : V → ℝ≥0`. -/
def mvHardCorePartition [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ≥0) : ℝ≥0 :=
  ∑ I : G.IndepSet, mvHardCoreWeight w I

/-- Unfolding identity for `mvHardCorePartition`. -/
theorem mvHardCorePartition_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℝ≥0) :
    G.mvHardCorePartition w = ∑ I : G.IndepSet, mvHardCoreWeight w I := by rfl

/-- At constant activity `a`, `mvHardCorePartition` agrees with
`SimpleGraph.hardCorePartition`. -/
theorem mvHardCorePartition_const [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a : ℝ≥0) :
    G.mvHardCorePartition (fun _ ↦ a) = G.hardCorePartition a := by
  rw [mvHardCorePartition_def, hardCorePartition_def]
  exact Finset.sum_congr (by ext I; simp) fun I _ ↦ mvHardCoreWeight_const a I

/-- The empty independent set contributes at least `1` to the multivariate partition function. -/
theorem one_le_mvHardCorePartition [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℝ≥0) : 1 ≤ G.mvHardCorePartition w := by
  rw [mvHardCorePartition_def]
  have h := Finset.single_le_sum (f := fun I : G.IndepSet ↦ mvHardCoreWeight w I)
    (fun _ _ ↦ (zero_le : (0 : ℝ≥0) ≤ _)) (Finset.mem_univ (IndepSet.empty G))
  simpa [mvHardCoreWeight_empty] using h

/-- The multivariate hard-core partition function is strictly positive. -/
theorem mvHardCorePartition_pos [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℝ≥0) : 0 < G.mvHardCorePartition w :=
  lt_of_lt_of_le zero_lt_one (G.one_le_mvHardCorePartition w)

/-- At zero activities, only the empty independent set contributes and the partition function
equals `1`. -/
@[simp]
theorem mvHardCorePartition_zero [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.mvHardCorePartition 0 = 1 := by
  have h : (0 : V → ℝ≥0) = fun _ ↦ 0 := rfl
  rw [h, mvHardCorePartition_const, hardCorePartition_zero]

/-- On the edgeless graph `⊥`, the multivariate hard-core partition function factors completely
as `∏ v : V, (1 + w v)`. -/
theorem mvHardCorePartition_bot [Fintype V] [DecidableEq V]
    [DecidableRel (⊥ : SimpleGraph V).Adj] (w : V → ℝ≥0) :
    (⊥ : SimpleGraph V).mvHardCorePartition w = ∏ v : V, (1 + w v) := by
  rw [mvHardCorePartition_def]
  let e : (⊥ : SimpleGraph V).IndepSet ≃ Finset V :=
    { toFun := Subtype.val
      invFun := fun s ↦ ⟨s, fun _ _ _ _ _ hadj ↦ hadj⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  calc ∑ I : (⊥ : SimpleGraph V).IndepSet, mvHardCoreWeight w I
      = ∑ s : Finset V, ∏ v ∈ s, w v :=
        Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
    _ = ∑ s ∈ (Finset.univ : Finset V).powerset, ∏ v ∈ s, w v := by
        refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
        ext s
        simp
    _ = ∏ v : V, (1 + w v) := by
        rw [Finset.prod_one_add]

/-- The multivariate hard-core partition function is monotone in the vertex activities. -/
theorem mvHardCorePartition_mono_weight [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w₁ w₂ : V → ℝ≥0} (hw : ∀ v, w₁ v ≤ w₂ v) :
    G.mvHardCorePartition w₁ ≤ G.mvHardCorePartition w₂ := by
  rw [mvHardCorePartition_def, mvHardCorePartition_def]
  exact Finset.sum_le_sum fun I _ ↦ Finset.prod_le_prod fun v _ ↦ hw v

/-- Adding edges decreases (antimonotonically) the multivariate hard-core partition function. -/
theorem mvHardCorePartition_anti_graph [Fintype V] [DecidableEq V]
    {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hG : G₁ ≤ G₂) (w : V → ℝ≥0) :
    G₂.mvHardCorePartition w ≤ G₁.mvHardCorePartition w := by
  rw [mvHardCorePartition_def, mvHardCorePartition_def]
  let f : G₂.IndepSet ↪ G₁.IndepSet :=
    ⟨fun I ↦ ⟨I.val, fun u hu v hv huv hadj ↦ I.property hu hv huv (hG hadj)⟩,
      fun _ _ hIJ ↦ Subtype.ext (Subtype.mk.inj hIJ)⟩
  have hmap : ∑ I : G₂.IndepSet, mvHardCoreWeight w I =
      ∑ I ∈ Finset.univ.map f, mvHardCoreWeight w I := by
    rw [Finset.sum_map]
    rfl
  rw [hmap]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- The multivariate hard-core partition function is bounded above by the independent-site
product `∏ v, (1 + w v)`. -/
theorem mvHardCorePartition_le_prod_one_add [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℝ≥0) :
    G.mvHardCorePartition w ≤ ∏ v : V, (1 + w v) := by
  classical
  have hanti := mvHardCorePartition_anti_graph (G₁ := ⊥) (G₂ := G) bot_le w
  exact hanti.trans_eq (mvHardCorePartition_bot w)

/-- Exponential upper bound on the multivariate hard-core partition function. -/
theorem mvHardCorePartition_le_exp_sum [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℝ≥0) :
    (G.mvHardCorePartition w : ℝ) ≤ Real.exp (∑ v : V, (w v : ℝ)) := by
  have h1 : (G.mvHardCorePartition w : ℝ) ≤ ∏ v : V, (1 + (w v : ℝ)) := by
    exact_mod_cast G.mvHardCorePartition_le_prod_one_add w
  have h2 : ∏ v : V, (1 + (w v : ℝ)) ≤ ∏ v : V, Real.exp (w v : ℝ) := by
    refine Finset.prod_le_prod₀ (fun v _ ↦ by positivity) fun v _ ↦ ?_
    simpa [add_comm] using Real.add_one_le_exp (w v : ℝ)
  rw [Real.exp_sum]
  exact h1.trans h2

/-- Graph isomorphism invariance of the multivariate hard-core partition function. -/
theorem mvHardCorePartition_equiv {W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) (w : W → ℝ≥0) :
    G₁.mvHardCorePartition (w ∘ e) = G₂.mvHardCorePartition w := by
  rw [mvHardCorePartition_def, mvHardCorePartition_def]
  let φ : G₁.IndepSet ≃ G₂.IndepSet :=
    { toFun := fun I ↦ ⟨I.val.map e.toEquiv.toEmbedding, by
        intro x hx y hy hxy hadj
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
        obtain ⟨u, hu, rfl⟩ := hx
        obtain ⟨v, hv, rfl⟩ := hy
        have huv : u ≠ v := fun h ↦ hxy (congrArg e.toEquiv h)
        exact I.property hu hv huv (e.map_rel_iff.mp hadj)⟩
      invFun := fun J ↦ ⟨J.val.map e.toEquiv.symm.toEmbedding, by
        intro u hu v hv huv hadj
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hu hv
        obtain ⟨x, hx, rfl⟩ := hu
        obtain ⟨y, hy, rfl⟩ := hv
        have hxy : x ≠ y := fun h ↦ huv (congrArg e.toEquiv.symm h)
        exact J.property hx hy hxy (e.symm.map_rel_iff.mp hadj)⟩
      left_inv := fun I ↦ by
        apply Subtype.ext
        ext v
        simp only [Finset.mem_map_equiv, Equiv.symm_symm, Equiv.symm_apply_apply]
      right_inv := fun J ↦ by
        apply Subtype.ext
        ext x
        simp only [Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply] }
  refine Fintype.sum_equiv φ _ _ fun I ↦ ?_
  change ∏ v ∈ I.val, w (e v) = ∏ x ∈ I.val.map e.toEquiv.toEmbedding, w x
  rw [Finset.prod_map]
  rfl

/-- The multivariate hard-core probability mass function on independent sets of `G`. -/
noncomputable def mvHardCorePMF [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℝ≥0) : PMF G.IndepSet :=
  PMF.normalize (fun I ↦ (mvHardCoreWeight w I : ℝ≥0∞))
    (by
      rw [tsum_fintype, ← ENNReal.ofNNReal_finsetSum]
      exact_mod_cast (G.mvHardCorePartition_pos w).ne')
    (by
      rw [tsum_fintype, ← ENNReal.ofNNReal_finsetSum]
      exact ENNReal.coe_ne_top)

/-- Each independent set receives probability mass equal to its weight divided by the
multivariate partition function. -/
@[simp]
theorem mvHardCorePMF_apply [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℝ≥0) (I : G.IndepSet) :
    G.mvHardCorePMF w I = (mvHardCoreWeight w I : ℝ≥0∞) / G.mvHardCorePartition w := by
  simp only [mvHardCorePMF, PMF.normalize_apply, tsum_fintype, mvHardCorePartition_def,
    div_eq_mul_inv, ENNReal.ofNNReal_finsetSum]

/-- At constant activity `a`, `mvHardCorePMF` coincides with `SimpleGraph.hardCorePMF`. -/
theorem mvHardCorePMF_const [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a : ℝ≥0) :
    G.mvHardCorePMF (fun _ ↦ a) = G.hardCorePMF a := by
  ext I
  rw [mvHardCorePMF_apply, hardCorePMF_apply, mvHardCoreWeight_const, mvHardCorePartition_const,
    ENNReal.coe_pow]

/-- Single-site balance for the multivariate hard-core PMF: if two independent sets agree off
vertex `v`, their masses balance the local weights `w v` and `1`. -/
theorem mvHardCorePMF_single_site_balance [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℝ≥0) (I J : G.IndepSet) (v : V)
    (h : I.val.erase v = J.val.erase v) :
    G.mvHardCorePMF w I * (if v ∈ J.val then (w v : ℝ≥0∞) else 1) =
      G.mvHardCorePMF w J * (if v ∈ I.val then (w v : ℝ≥0∞) else 1) := by
  have hI := congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (mvHardCoreWeight_eq_erase_mul w I v)
  have hJ := congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (mvHardCoreWeight_eq_erase_mul w J v)
  have heq : I.erase v = J.erase v := Subtype.ext h
  simp only [ENNReal.coe_mul, apply_ite ((↑) : ℝ≥0 → ℝ≥0∞), ENNReal.coe_one] at hI hJ
  rw [mvHardCorePMF_apply, mvHardCorePMF_apply, hI, hJ, heq]
  simp only [div_eq_mul_inv]
  ring

/-- The real-valued multivariate hard-core Gibbs probability distribution on `G.IndepSet`. -/
noncomputable def mvHardCoreGibbs [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℝ≥0) (I : G.IndepSet) : ℝ :=
  (mvHardCoreWeight w I : ℝ) / (G.mvHardCorePartition w : ℝ)

/-- Unapplied unfolding identity for `mvHardCoreGibbs`. -/
theorem mvHardCoreGibbs_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℝ≥0) :
    G.mvHardCoreGibbs w = fun I ↦ (mvHardCoreWeight w I : ℝ) / (G.mvHardCorePartition w : ℝ) := by
  rfl

/-- Applied unfolding identity for `mvHardCoreGibbs`. -/
@[simp]
theorem mvHardCoreGibbs_apply [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℝ≥0) (I : G.IndepSet) :
    G.mvHardCoreGibbs w I = (mvHardCoreWeight w I : ℝ) / (G.mvHardCorePartition w : ℝ) := by
  rfl

/-- Every configuration has nonnegative multivariate hard-core Gibbs probability. -/
theorem mvHardCoreGibbs_nonneg [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℝ≥0) (I : G.IndepSet) :
    0 ≤ G.mvHardCoreGibbs w I := by
  rw [mvHardCoreGibbs_apply]
  positivity

/-- A configuration has strictly positive multivariate Gibbs probability if and only if every
occupied vertex has strictly positive activity. -/
theorem mvHardCoreGibbs_pos_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℝ≥0) (I : G.IndepSet) :
    0 < G.mvHardCoreGibbs w I ↔ ∀ v ∈ I.val, 0 < w v := by
  have hZ : (0 : ℝ) < (G.mvHardCorePartition w : ℝ) :=
    NNReal.coe_pos.mpr (G.mvHardCorePartition_pos w)
  rw [mvHardCoreGibbs_apply, div_pos_iff_of_pos_right hZ, NNReal.coe_pos,
    mvHardCoreWeight_def]
  simp only [pos_iff_ne_zero, Finset.prod_ne_zero_iff]

/-- The real-valued multivariate hard-core Gibbs law is a finite probability distribution. -/
theorem isProbDist_mvHardCoreGibbs [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℝ≥0) :
    ProbabilityTheory.IsProbDist (G.mvHardCoreGibbs w) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨G.mvHardCoreGibbs_nonneg w, ?_⟩
  have hZ : (G.mvHardCorePartition w : ℝ) ≠ 0 :=
    (NNReal.coe_pos.mpr (G.mvHardCorePartition_pos w)).ne'
  simp_rw [mvHardCoreGibbs_apply, ← Finset.sum_div]
  have hsum : (∑ I : G.IndepSet, (mvHardCoreWeight w I : ℝ)) = (G.mvHardCorePartition w : ℝ) := by
    rw [mvHardCorePartition_def, NNReal.coe_sum]
  rw [hsum, div_self hZ]

/-- The real-valued Gibbs probability agrees with the `.toReal` value of `mvHardCorePMF`. -/
theorem mvHardCoreGibbs_eq_pmf_toReal [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℝ≥0) (I : G.IndepSet) :
    G.mvHardCoreGibbs w I = (G.mvHardCorePMF w I).toReal := by
  rw [mvHardCoreGibbs_apply, mvHardCorePMF_apply, ENNReal.toReal_div,
    ENNReal.coe_toReal, ENNReal.coe_toReal]

end PartitionAndGibbs

/-! ### 3. Hard-Core Tree Uniqueness Threshold -/

section TreeThreshold

/-- The real-valued hard-core uniqueness threshold formula
$\lambda_c(\Delta) = (\Delta - 1)^{\Delta - 1} / (\Delta - 2)^\Delta$ (intended for
$\Delta \ge 3$). -/
noncomputable def hardCoreTreeThresholdReal (Δ : ℕ) : ℝ :=
  ((Δ : ℝ) - 1) ^ (Δ - 1) / ((Δ : ℝ) - 2) ^ Δ

/-- Unfolding identity for `hardCoreTreeThresholdReal`. -/
theorem hardCoreTreeThresholdReal_def (Δ : ℕ) :
    hardCoreTreeThresholdReal Δ = ((Δ : ℝ) - 1) ^ (Δ - 1) / ((Δ : ℝ) - 2) ^ Δ := by rfl

/-- The extended nonnegative real hard-core uniqueness threshold on the $\Delta$-regular tree:
$\infty$ for $\Delta \le 2$, and $(\Delta - 1)^{\Delta - 1} / (\Delta - 2)^\Delta$ for
$\Delta \ge 3$. -/
noncomputable def hardCoreTreeThreshold (Δ : ℕ) : ℝ≥0∞ :=
  if Δ ≤ 2 then ⊤ else ENNReal.ofReal (hardCoreTreeThresholdReal Δ)

/-- Unfolding identity for `hardCoreTreeThreshold`. -/
theorem hardCoreTreeThreshold_def (Δ : ℕ) :
    hardCoreTreeThreshold Δ =
      if Δ ≤ 2 then ⊤ else ENNReal.ofReal (hardCoreTreeThresholdReal Δ) := by rfl

/-- For degree at most `2`, the tree uniqueness threshold is `⊤`. -/
@[simp]
theorem hardCoreTreeThreshold_of_le_two {Δ : ℕ} (hΔ : Δ ≤ 2) :
    hardCoreTreeThreshold Δ = ⊤ := by
  simp [hardCoreTreeThreshold_def, hΔ]

/-- For degree at least `3`, the tree uniqueness threshold is `ENNReal.ofReal` of the real
threshold formula. -/
theorem hardCoreTreeThreshold_of_three_le {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    hardCoreTreeThreshold Δ = ENNReal.ofReal (hardCoreTreeThresholdReal Δ) := by
  have hnot : ¬ Δ ≤ 2 := by omega
  simp [hardCoreTreeThreshold_def, hnot]

/-- The real hard-core tree uniqueness threshold is strictly positive for $\Delta \ge 3$. -/
theorem hardCoreTreeThresholdReal_pos {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    0 < hardCoreTreeThresholdReal Δ := by
  rw [hardCoreTreeThresholdReal_def]
  have h1 : (0 : ℝ) < (Δ : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    linarith
  have h2 : (0 : ℝ) < (Δ : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    linarith
  exact div_pos (pow_pos h1 _) (pow_pos h2 _)

/-- Exact value at degree `3`: $\lambda_c(3) = 4$. -/
@[simp]
theorem hardCoreTreeThresholdReal_three : hardCoreTreeThresholdReal 3 = 4 := by
  rw [hardCoreTreeThresholdReal_def]
  norm_num

/-- The real hard-core tree uniqueness threshold is strictly decreasing for $\Delta \ge 3$. -/
theorem hardCoreTreeThresholdReal_succ_lt {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    hardCoreTreeThresholdReal (Δ + 1) < hardCoreTreeThresholdReal Δ := by
  rw [hardCoreTreeThresholdReal_def, hardCoreTreeThresholdReal_def]
  have hΔr : (3 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have h1 : (0 : ℝ) < (Δ : ℝ) - 1 := by linarith
  have h2 : (0 : ℝ) < (Δ : ℝ) - 2 := by linarith
  have h3 : (0 : ℝ) < ((Δ + 1 : ℕ) : ℝ) - 2 := by push_cast; linarith
  rw [div_lt_div_iff₀ (pow_pos h3 _) (pow_pos h2 _)]
  have hcast1 : ((Δ + 1 : ℕ) : ℝ) - 1 = (Δ : ℝ) := by push_cast; ring
  have hcast2 : ((Δ + 1 : ℕ) : ℝ) - 2 = (Δ : ℝ) - 1 := by push_cast; ring
  rw [hcast1, hcast2, Nat.add_sub_cancel]
  have hpow_lhs : (Δ : ℝ) ^ Δ * ((Δ : ℝ) - 2) ^ Δ = ((Δ : ℝ) * ((Δ : ℝ) - 2)) ^ Δ :=
    (mul_pow _ _ _).symm
  have hpow_rhs : ((Δ : ℝ) - 1) ^ (Δ - 1) * ((Δ : ℝ) - 1) ^ (Δ + 1) =
      (((Δ : ℝ) - 1) ^ 2) ^ Δ := by
    rw [← pow_add, ← pow_mul]
    congr 1
    omega
  rw [hpow_lhs, hpow_rhs]
  refine pow_lt_pow_left₀ ?_ (by positivity) (by omega)
  nlinarith

/-- For every $\Delta \ge 3$, the hard-core tree uniqueness threshold satisfies
$\lambda_c(\Delta) \le 4$, with equality at $\Delta = 3$. -/
theorem hardCoreTreeThresholdReal_le_four {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    hardCoreTreeThresholdReal Δ ≤ 4 := by
  induction Δ, hΔ using Nat.le_induction with
  | base => exact hardCoreTreeThresholdReal_three.le
  | succ k hk ih => exact (hardCoreTreeThresholdReal_succ_lt hk).le.trans ih

/-- Elementary strict lower bound: $e / \Delta < \lambda_c(\Delta)$ for all $\Delta \ge 3$. -/
theorem exp_one_div_lt_hardCoreTreeThresholdReal {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    Real.exp 1 / (Δ : ℝ) < hardCoreTreeThresholdReal Δ := by
  have hΔr : (3 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  set t : ℝ := (Δ : ℝ) - 2 with ht_def
  have ht : 0 < t := by linarith
  have ht1 : 0 < t + 1 := by linarith
  have hratio_pos : 0 < t / (t + 1) := div_pos ht ht1
  have hratio_ne : t / (t + 1) ≠ 1 := by
    intro h
    have : t = t + 1 := (div_eq_one_iff_eq ht1.ne').mp h
    linarith
  have hlog_lt : Real.log (t / (t + 1)) < t / (t + 1) - 1 :=
    Real.log_lt_sub_one_of_pos hratio_pos hratio_ne
  have hsub : t / (t + 1) - 1 = -(1 / (t + 1)) := by
    field_simp [ht1.ne']
    ring
  have hlog_inv : Real.log ((t + 1) / t) = -Real.log (t / (t + 1)) := by
    rw [Real.log_div ht1.ne' ht.ne', Real.log_div ht.ne' ht1.ne']
    ring
  have hlog_gt : 1 / (t + 1) < Real.log ((t + 1) / t) := by
    rw [hlog_inv]
    linarith [hlog_lt, hsub]
  have hmul_gt : 1 < (t + 1) * Real.log ((t + 1) / t) := by
    have := mul_lt_mul_of_pos_left hlog_gt ht1
    rwa [mul_one_div_cancel ht1.ne'] at this
  have hcast : ((Δ - 1 : ℕ) : ℝ) = t + 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ Δ), Nat.cast_one, ht_def]
    ring
  have hexp_lt : Real.exp 1 < ((t + 1) / t) ^ (Δ - 1) := by
    have hpow_pos : 0 < ((t + 1) / t) ^ (Δ - 1) := pow_pos (div_pos ht1 ht) _
    rw [← Real.exp_log hpow_pos, Real.log_pow, hcast]
    exact Real.exp_lt_exp.mpr hmul_gt
  have hdiv1 : Real.exp 1 / (Δ : ℝ) < Real.exp 1 / t :=
    div_lt_div_of_pos_left (Real.exp_pos 1) ht (by linarith)
  have hdiv2 : Real.exp 1 / t < ((t + 1) / t) ^ (Δ - 1) / t :=
    div_lt_div_of_pos_right hexp_lt ht
  have hrhs : ((t + 1) / t) ^ (Δ - 1) / t = hardCoreTreeThresholdReal Δ := by
    rw [hardCoreTreeThresholdReal_def, div_pow, div_div, ← pow_succ,
      Nat.sub_add_cancel (by omega : 1 ≤ Δ), ht_def]
    congr 2
    ring
  exact (hdiv1.trans hdiv2).trans_eq hrhs

/-- Extended nonnegative real form of the lower bound: for all $\Delta \ge 2$,
$\mathrm{ofReal}(e / \Delta) < \lambda_c(\Delta)$. -/
theorem ofReal_exp_one_div_lt_hardCoreTreeThreshold {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    ENNReal.ofReal (Real.exp 1 / (Δ : ℝ)) < hardCoreTreeThreshold Δ := by
  rcases eq_or_lt_of_le hΔ with rfl | h3
  · rw [hardCoreTreeThreshold_of_le_two le_rfl]
    exact ENNReal.ofReal_lt_top
  · rw [hardCoreTreeThreshold_of_three_le h3,
      ENNReal.ofReal_lt_ofReal_iff (hardCoreTreeThresholdReal_pos h3)]
    exact exp_one_div_lt_hardCoreTreeThresholdReal h3

end TreeThreshold

/-! ### 4. Multivariate Glauber Dynamics Transition Matrix -/

section GlauberMatrix

variable {V : Type*}

/-- The single-site heat-bath Glauber dynamics transition matrix for the multivariate hard-core
model on `G` with vertex activities `w`. On an empty vertex set it is the identity matrix on the
unique independent set. -/
noncomputable def mvGlauberMatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℝ≥0) : Matrix G.IndepSet G.IndepSet ℝ :=
  if Fintype.card V = 0 then (1 : Matrix G.IndepSet G.IndepSet ℝ)
  else Matrix.of fun I J ↦
    (Fintype.card V : ℝ)⁻¹ * ∑ v : V,
      ((if I.occupy v = J then (w v : ℝ) / (1 + (w v : ℝ)) else 0) +
        (if I.erase v = J then 1 / (1 + (w v : ℝ)) else 0))

/-- Unfolding identity for `mvGlauberMatrix`. -/
theorem mvGlauberMatrix_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℝ≥0) :
    G.mvGlauberMatrix w =
      if Fintype.card V = 0 then (1 : Matrix G.IndepSet G.IndepSet ℝ)
      else Matrix.of fun I J ↦
        (Fintype.card V : ℝ)⁻¹ * ∑ v : V,
          ((if I.occupy v = J then (w v : ℝ) / (1 + (w v : ℝ)) else 0) +
            (if I.erase v = J then 1 / (1 + (w v : ℝ)) else 0)) := by rfl

/-- On an empty vertex set, the Glauber transition matrix is the identity matrix. -/
@[simp]
theorem mvGlauberMatrix_of_isEmpty [Fintype V] [DecidableEq V] [IsEmpty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℝ≥0) : G.mvGlauberMatrix w = 1 := by
  simp [mvGlauberMatrix_def]

/-- Entrywise formula for `mvGlauberMatrix` on a nonempty vertex set. -/
theorem mvGlauberMatrix_apply [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℝ≥0) (I J : G.IndepSet) :
    G.mvGlauberMatrix w I J =
      (Fintype.card V : ℝ)⁻¹ * ∑ v : V,
        ((if I.occupy v = J then (w v : ℝ) / (1 + (w v : ℝ)) else 0) +
          (if I.erase v = J then 1 / (1 + (w v : ℝ)) else 0)) := by
  simp [mvGlauberMatrix_def, Fintype.card_ne_zero]

/-- All entries of `mvGlauberMatrix` are nonnegative. -/
theorem mvGlauberMatrix_nonneg [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℝ≥0) (I J : G.IndepSet) :
    0 ≤ G.mvGlauberMatrix w I J := by
  rw [mvGlauberMatrix_def]
  split_ifs with h0
  · by_cases hIJ : I = J <;> simp [Matrix.one_apply, hIJ]
  · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun v _ ↦ add_nonneg ?_ ?_)
    · split_ifs <;> positivity
    · split_ifs <;> positivity

/-- The multivariate hard-core Glauber transition matrix is row-stochastic. -/
theorem isStochasticMatrix_mvGlauberMatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℝ≥0) :
    ProbabilityTheory.IsStochasticMatrix (G.mvGlauberMatrix w) := by
  by_cases h0 : Fintype.card V = 0
  · rw [mvGlauberMatrix_def, ite_eq_left_iff.mpr fun h ↦ absurd h0 h]
    exact ProbabilityTheory.isStochasticMatrix_one
  · rw [ProbabilityTheory.isStochasticMatrix_iff]
    refine ⟨G.mvGlauberMatrix_nonneg w, fun I ↦ ?_⟩
    have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
    simp_rw [mvGlauberMatrix_def, ite_eq_right_iff.mpr fun h ↦ absurd h h0, Matrix.of_apply,
      ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ v : V,
        ∑ J : G.IndepSet,
          ((if I.occupy v = J then (w v : ℝ) / (1 + (w v : ℝ)) else 0) +
            (if I.erase v = J then 1 / (1 + (w v : ℝ)) else 0)) = 1 := by
      intro v
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ↓reduceIte]
      have hden : (1 + (w v : ℝ)) ≠ 0 := by positivity
      field_simp [hden]
      ring
    simp_rw [hinner]
    simp [hcard]

/-- Single-site detailed balance for the unnormalized weights and one vertex `v`. -/
private lemma mvGlauber_single_site_balance [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (w : V → ℝ≥0) (v : V) (I J : G.IndepSet) :
    (mvHardCoreWeight w I : ℝ) *
        ((if I.occupy v = J then (w v : ℝ) / (1 + (w v : ℝ)) else 0) +
          (if I.erase v = J then 1 / (1 + (w v : ℝ)) else 0)) =
      (mvHardCoreWeight w J : ℝ) *
        ((if J.occupy v = I then (w v : ℝ) / (1 + (w v : ℝ)) else 0) +
          (if J.erase v = I then 1 / (1 + (w v : ℝ)) else 0)) := by
  by_cases hIJ : I = J
  · subst hIJ; rfl
  by_cases her : I.erase v = J.erase v
  · have hstep : ∀ A B : G.IndepSet, A ≠ B → A.erase v = B.erase v →
        v ∉ A.val → v ∈ B.val →
        (mvHardCoreWeight w A : ℝ) *
            ((if A.occupy v = B then (w v : ℝ) / (1 + (w v : ℝ)) else 0) +
              (if A.erase v = B then 1 / (1 + (w v : ℝ)) else 0)) =
          (mvHardCoreWeight w B : ℝ) *
            ((if B.occupy v = A then (w v : ℝ) / (1 + (w v : ℝ)) else 0) +
              (if B.erase v = A then 1 / (1 + (w v : ℝ)) else 0)) := by
      intro A B hAB hABer hvA hvB
      have hBA : B ≠ A := hAB.symm
      have hAer : A.erase v = A := IndepSet.erase_of_notMem A hvA
      have hBer : B.erase v = A := hABer.symm.trans hAer
      have hAocc : A.occupy v = B := by rw [← hBer, IndepSet.occupy_erase_of_mem B hvB]
      have hBocc : B.occupy v = B := IndepSet.occupy_of_mem B hvB
      have hAer_ne : A.erase v ≠ B := hAer.trans_ne hAB
      have hBocc_ne : B.occupy v ≠ A := hBocc.trans_ne hBA
      simp only [hAocc, hAer_ne, hBocc_ne, hBer, ↓reduceIte, add_zero, zero_add]
      have hwB := congrArg ((↑) : ℝ≥0 → ℝ) (mvHardCoreWeight_eq_erase_mul w B v)
      simp only [hvB, ↓reduceIte, NNReal.coe_mul, hBer] at hwB
      rw [hwB]
      ring
    by_cases hvI : v ∈ I.val <;> by_cases hvJ : v ∈ J.val
    · exfalso
      apply hIJ
      apply Subtype.ext
      rw [← Finset.insert_erase hvI, ← Finset.insert_erase hvJ]
      exact congrArg (insert v) (congrArg Subtype.val her)
    · exact (hstep J I (Ne.symm hIJ) her.symm hvJ hvI).symm
    · exact hstep I J hIJ her hvI hvJ
    · exfalso
      apply hIJ
      rw [← IndepSet.erase_of_notMem I hvI, ← IndepSet.erase_of_notMem J hvJ, her]
  · have h1 : I.occupy v ≠ J := fun h ↦ her (by rw [← h, IndepSet.erase_occupy])
    have h2 : I.erase v ≠ J := fun h ↦ her (by rw [← h, IndepSet.erase_erase])
    have h3 : J.occupy v ≠ I := fun h ↦ her (by rw [← h, IndepSet.erase_occupy])
    have h4 : J.erase v ≠ I := fun h ↦ her (by rw [← h, IndepSet.erase_erase])
    simp [h1, h2, h3, h4]

/-- The multivariate hard-core Gibbs distribution is reversible for `mvGlauberMatrix`. -/
theorem isReversibleMeasure_mvGlauberMatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℝ≥0) :
    ProbabilityTheory.IsReversibleMeasure (G.mvGlauberMatrix w) (G.mvHardCoreGibbs w) := by
  rw [ProbabilityTheory.isReversibleMeasure_iff]
  intro I J
  by_cases h0 : Fintype.card V = 0
  · rw [mvGlauberMatrix_def, ite_eq_left_iff.mpr fun h ↦ absurd h0 h]
    by_cases hIJ : I = J
    · subst hIJ; rfl
    · simp [hIJ, Ne.symm hIJ]
  · rw [mvGlauberMatrix_def, ite_eq_right_iff.mpr fun h ↦ absurd h h0, Matrix.of_apply,
      Matrix.of_apply, mvHardCoreGibbs_apply, mvHardCoreGibbs_apply]
    have hsum :
        (mvHardCoreWeight w I : ℝ) * ∑ v : V,
            ((if I.occupy v = J then (w v : ℝ) / (1 + (w v : ℝ)) else 0) +
              (if I.erase v = J then 1 / (1 + (w v : ℝ)) else 0)) =
          (mvHardCoreWeight w J : ℝ) * ∑ v : V,
            ((if J.occupy v = I then (w v : ℝ) / (1 + (w v : ℝ)) else 0) +
              (if J.erase v = I then 1 / (1 + (w v : ℝ)) else 0)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ mvGlauber_single_site_balance w v I J
    calc (mvHardCoreWeight w I : ℝ) / (G.mvHardCorePartition w : ℝ) *
            ((Fintype.card V : ℝ)⁻¹ * ∑ v : V,
              ((if I.occupy v = J then (w v : ℝ) / (1 + (w v : ℝ)) else 0) +
                (if I.erase v = J then 1 / (1 + (w v : ℝ)) else 0)))
        = (G.mvHardCorePartition w : ℝ)⁻¹ * (Fintype.card V : ℝ)⁻¹ *
            ((mvHardCoreWeight w I : ℝ) * ∑ v : V,
              ((if I.occupy v = J then (w v : ℝ) / (1 + (w v : ℝ)) else 0) +
                (if I.erase v = J then 1 / (1 + (w v : ℝ)) else 0))) := by ring
      _ = (G.mvHardCorePartition w : ℝ)⁻¹ * (Fintype.card V : ℝ)⁻¹ *
            ((mvHardCoreWeight w J : ℝ) * ∑ v : V,
              ((if J.occupy v = I then (w v : ℝ) / (1 + (w v : ℝ)) else 0) +
                (if J.erase v = I then 1 / (1 + (w v : ℝ)) else 0))) := by rw [hsum]
      _ = (mvHardCoreWeight w J : ℝ) / (G.mvHardCorePartition w : ℝ) *
            ((Fintype.card V : ℝ)⁻¹ * ∑ v : V,
              ((if J.occupy v = I then (w v : ℝ) / (1 + (w v : ℝ)) else 0) +
                (if J.erase v = I then 1 / (1 + (w v : ℝ)) else 0))) := by ring

/-- The multivariate hard-core Gibbs distribution is stationary for `mvGlauberMatrix`. -/
theorem isStationaryMeasure_mvGlauberMatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℝ≥0) :
    ProbabilityTheory.IsStationaryMeasure (G.mvGlauberMatrix w) (G.mvHardCoreGibbs w) :=
  (G.isReversibleMeasure_mvGlauberMatrix w).isStationaryMeasure
    (G.isStochasticMatrix_mvGlauberMatrix w)

/-- At constant activity `a` on a nonempty vertex set, `mvGlauberMatrix` agrees entrywise with
the real-valued transition kernel `TauCeti.Probability.HardCore.kernel`. -/
theorem mvGlauberMatrix_const_eq_kernel [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : ℝ≥0) (I J : G.IndepSet) :
    G.mvGlauberMatrix (fun _ ↦ a) I J =
      (TauCeti.Probability.HardCore.kernel G
        (TauCeti.Probability.HardCore.activityProbability a) I {J}).toReal := by
  rw [mvGlauberMatrix_apply, TauCeti.Probability.HardCore.kernel_apply_singleton,
    Finset.mul_sum]
  have hcard_ne_top : (Fintype.card V : ℝ≥0∞)⁻¹ ≠ ⊤ := by
    simp [Fintype.card_ne_zero]
  have hfin : ∀ v ∈ (Finset.univ : Finset V),
      (Fintype.card V : ℝ≥0∞)⁻¹ *
        ((if TauCeti.Probability.HardCore.occupy G I v = J then
            ENNReal.ofReal (TauCeti.Probability.HardCore.activityProbability a) else 0) +
          (if TauCeti.Probability.HardCore.erase G I v = J then
            ENNReal.ofReal (1 - TauCeti.Probability.HardCore.activityProbability a) else 0)) ≠
        ⊤ := by
    intro v _
    refine ENNReal.mul_ne_top hcard_ne_top (ENNReal.add_ne_top.mpr ⟨?_, ?_⟩)
    · split_ifs <;> simp
    · split_ifs <;> simp
  rw [ENNReal.toReal_sum hfin]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_add (by split_ifs <;> simp) (by split_ifs <;> simp)]
  congr 1
  have hp : (TauCeti.Probability.HardCore.activityProbability a : ℝ) =
      (a : ℝ) / (1 + (a : ℝ)) :=
    TauCeti.Probability.HardCore.coe_activityProbability a
  have h1p : 1 - (TauCeti.Probability.HardCore.activityProbability a : ℝ) =
      1 / (1 + (a : ℝ)) := by
    rw [hp]
    have hden : (1 + (a : ℝ)) ≠ 0 := by positivity
    field_simp [hden]
    ring
  rw [IndepSet.occupy_eq_hardCore_occupy, IndepSet.erase_eq_hardCore_erase]
  congr 1
  · by_cases h : TauCeti.Probability.HardCore.occupy G I v = J
    · simp only [h, ↓reduceIte, hp]
      rw [ENNReal.toReal_ofReal (by positivity)]
    · simp [h]
  · by_cases h : TauCeti.Probability.HardCore.erase G I v = J
    · simp only [h, ↓reduceIte, h1p]
      rw [ENNReal.toReal_ofReal (by positivity)]
    · simp [h]

end GlauberMatrix

/-! ### 5. Concrete Sharpness and Non-Vacuity Witness -/

section Witness

/-- On the complete graph on two vertices, the independent sets are `∅`, `{0}`, and `{1}`, so
the multivariate hard-core partition function equals `1 + w 0 + w 1`. -/
theorem mvHardCorePartition_top_fin_two (w : Fin 2 → ℝ≥0) :
    (⊤ : SimpleGraph (Fin 2)).mvHardCorePartition w = 1 + w 0 + w 1 := by
  classical
  let e0 : (⊤ : SimpleGraph (Fin 2)).IndepSet := IndepSet.empty ⊤
  let e1 : (⊤ : SimpleGraph (Fin 2)).IndepSet :=
    ⟨{0}, by simp [isIndepSet_iff]⟩
  let e2 : (⊤ : SimpleGraph (Fin 2)).IndepSet :=
    ⟨{1}, by simp [isIndepSet_iff]⟩
  have huniv : (Finset.univ : Finset (⊤ : SimpleGraph (Fin 2)).IndepSet) = {e0, e1, e2} := by
    ext I
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h0 : (0 : Fin 2) ∈ I.val <;> by_cases h1 : (1 : Fin 2) ∈ I.val
    · exfalso
      exact I.property h0 h1 (by decide) (by simp)
    · right; left
      apply Subtype.ext
      ext x
      fin_cases x <;> simp [e1, h0, h1]
    · right; right
      apply Subtype.ext
      ext x
      fin_cases x <;> simp [e2, h0, h1]
    · left
      apply Subtype.ext
      ext x
      fin_cases x <;> simp [e0, h0, h1]
  have h01 : e0 ≠ e1 := by intro h; exact absurd (congrArg Subtype.val h) (by decide)
  have h02 : e0 ≠ e2 := by intro h; exact absurd (congrArg Subtype.val h) (by decide)
  have h12 : e1 ≠ e2 := by intro h; exact absurd (congrArg Subtype.val h) (by decide)
  rw [mvHardCorePartition_def, huniv,
    Finset.sum_insert (by simp [h01, h02]),
    Finset.sum_insert (by simp [h12]),
    Finset.sum_singleton]
  simp [mvHardCoreWeight_def, e0, e1, e2, add_assoc]

end Witness

end SimpleGraph
