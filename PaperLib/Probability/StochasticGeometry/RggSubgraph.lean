module

public import PaperLib.Probability.PointProcess.PoissonConfigMeasure
public import PaperLib.Probability.StochasticGeometry.RandomGeometricGraph
public import Mathlib.Combinatorics.SimpleGraph.Copy

/-!
# Subgraph Counts in Random Geometric Graphs and Poisson Concentration Rate Constants

Tuple-level and configuration-level non-induced subgraph count statistics for random geometric
graphs (`SimpleGraph.geometricGraph`), standardized subgraph counts under random measures, and the
Poisson concentration rate constant `rggRateConst` from Schulte–Thäle / Eichhorn–Thäle.

## Main declarations

* `ProbabilityTheory.rggTupleSubgraphCount` (`_def`, `_apply`, `_nonneg`, `_le_one`,
  `_comp_isometry`, `_smul`, `_bot`, `_of_neg`, `_perm`, `_top_fin_two_of_le`,
  `_top_fin_two_of_lt`): tuple-level normalized subgraph count `f(x_1, ..., x_q, G, r)` counting
  subgraphs of `SimpleGraph.geometricGraph x r` isomorphic to `G : SimpleGraph (Fin q)` divided by
  `q!`, together with its measurability (`ProbabilityTheory.measurable_rggTupleSubgraphCount`).
* `ProbabilityTheory.rggSubgraphCount` (`_def`, `_apply`, `_nonneg`, `_zero`,
  `_finsetSum_dirac`, `_finsetSum_dirac_eq_sum_embedding`,
  `_finsetSum_dirac_eq_sum_filter`, `_window_toMeasure`, `_top_fin_two_pair_of_le`,
  `_top_fin_two_pair_of_lt`): off-diagonal `q`-fold product integral over injective `q`-tuples,
  exact finite-configuration evaluation over `∑ a ∈ S, Measure.dirac a` and
  `PointConfig.window`, and `K_2` pair evaluations.
* `ProbabilityTheory.rggSubgraphNormalized` (`_def`, `_apply`,
  `ProbabilityTheory.integral_rggSubgraphNormalized_eq_zero`,
  `ProbabilityTheory.variance_rggSubgraphNormalized_eq_one`):
  centered and variance-standardized subgraph count `(S - E[S]) / √(Var(S))`.
* `ProbabilityTheory.rggRateConst` (`_def`, `_apply`, `_nonneg`, `_pos`, `_q_one`): Poisson
  subgraph concentration rate constant in terms of dimension `d`, variance lower-bound scale `v`,
  intensity `t`, connection radius `r`, vertex count `q`, and window volume `volW`.
* `ProbabilityTheory.exists_nontrivial_rggSubgraphCount_top_fin_two`,
  `ProbabilityTheory.exists_nontrivial_rggSubgraphNormalized_and_rate`: `[Nontrivial]` witnesses
  on `EuclideanSpace ℝ (Fin 2)`.
-/

public section

noncomputable section

open Bornology Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Tuple-Level Subgraph Count Function `f(x_1, ..., x_q, G, r)` -/

section TupleSubgraphCount

variable {q : ℕ} {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Normalized count `f(x_1, ..., x_q, G, r)` of subgraphs of `SimpleGraph.geometricGraph x r`
isomorphic to `G : SimpleGraph (Fin q)`, divided by `q!`. -/
def rggTupleSubgraphCount (G : SimpleGraph (Fin q)) (r : ℝ) (x : Fin q → X) : ℝ :=
  ((SimpleGraph.geometricGraph x r).copyCount G : ℝ) / (q.factorial : ℝ)

/-- Definitional expansion of `ProbabilityTheory.rggTupleSubgraphCount`. -/
theorem rggTupleSubgraphCount_def (G : SimpleGraph (Fin q)) (r : ℝ) :
    rggTupleSubgraphCount (X := X) G r = fun x : Fin q → X ↦
      ((SimpleGraph.geometricGraph x r).copyCount G : ℝ) / (q.factorial : ℝ) := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.rggTupleSubgraphCount`. -/
@[simp, grind =]
theorem rggTupleSubgraphCount_apply (G : SimpleGraph (Fin q)) (r : ℝ) (x : Fin q → X) :
    rggTupleSubgraphCount G r x =
      ((SimpleGraph.geometricGraph x r).copyCount G : ℝ) / (q.factorial : ℝ) := by rfl

/-- `rggTupleSubgraphCount G r x` is always nonnegative. -/
theorem rggTupleSubgraphCount_nonneg (G : SimpleGraph (Fin q)) (r : ℝ) (x : Fin q → X) :
    0 ≤ rggTupleSubgraphCount G r x :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma copyCount_le_factorial {q : ℕ} (H G : SimpleGraph (Fin q)) :
    H.copyCount G ≤ q.factorial := by
  calc H.copyCount G
      ≤ H.labelledCopyCount G := SimpleGraph.copyCount_le_labelledCopyCount
    _ = Nat.card (G.Copy H) := by
        classical
        rw [SimpleGraph.labelledCopyCount]
        convert (Nat.card_eq_fintype_card (α := G.Copy H)).symm
    _ ≤ Nat.card (Fin q ↪ Fin q) :=
        Nat.card_le_card_of_injective SimpleGraph.Copy.toEmbedding
          fun _ _ h ↦ SimpleGraph.Copy.ext fun i ↦
            congrArg (fun f : Fin q ↪ Fin q ↦ f i) h
    _ = q.factorial := by
        rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin,
          Nat.descFactorial_self]

/-- `rggTupleSubgraphCount G r x` is always at most `1`, since every unlabelled copy corresponds to
at least one permutation in `Equiv.Perm (Fin q)`. -/
theorem rggTupleSubgraphCount_le_one (G : SimpleGraph (Fin q)) (r : ℝ) (x : Fin q → X) :
    rggTupleSubgraphCount G r x ≤ 1 := by
  rw [rggTupleSubgraphCount_apply, div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos q))]
  exact_mod_cast copyCount_le_factorial (SimpleGraph.geometricGraph x r) G

/-- Post-composition by an isometry preserves `rggTupleSubgraphCount`. -/
theorem rggTupleSubgraphCount_comp_isometry {f : X → Y} (hf : Isometry f)
    (G : SimpleGraph (Fin q)) (r : ℝ) (x : Fin q → X) :
    rggTupleSubgraphCount G r (f ∘ x) = rggTupleSubgraphCount G r x := by
  simp only [rggTupleSubgraphCount_apply, SimpleGraph.geometricGraph_comp_isometry hf]

/-- Positive scalar rescaling of points and threshold preserves `rggTupleSubgraphCount` in any real
seminormed space. -/
theorem rggTupleSubgraphCount_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (G : SimpleGraph (Fin q)) {c : ℝ} (hc : 0 < c) (r : ℝ) (x : Fin q → E) :
    rggTupleSubgraphCount G (c * r) (fun i ↦ c • x i) = rggTupleSubgraphCount G r x := by
  simp only [rggTupleSubgraphCount_apply, SimpleGraph.geometricGraph_smul x hc r]

/-- For the edgeless pattern graph `⊥ : SimpleGraph (Fin q)`, `rggTupleSubgraphCount` equals
`1 / q!` identically. -/
theorem rggTupleSubgraphCount_bot (r : ℝ) (x : Fin q → X) :
    rggTupleSubgraphCount (⊥ : SimpleGraph (Fin q)) r x = 1 / (q.factorial : ℝ) := by
  simp [rggTupleSubgraphCount_apply]

/-- For a negative radius `r < 0` and any nonempty-edge pattern `G ≠ ⊥`,
`rggTupleSubgraphCount G r x = 0`. -/
theorem rggTupleSubgraphCount_of_neg {G : SimpleGraph (Fin q)} (hG : G ≠ ⊥) {r : ℝ} (hr : r < 0)
    (x : Fin q → X) :
    rggTupleSubgraphCount G r x = 0 := by
  rw [rggTupleSubgraphCount_apply, SimpleGraph.geometricGraph_eq_bot_of_neg x hr,
    SimpleGraph.copyCount_eq_zero.mpr (SimpleGraph.free_bot hG), Nat.cast_zero, zero_div]

private lemma subgraph_map_symm_map {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) (G' : G₁.Subgraph) :
    (G'.map e.toHom).map e.symm.toHom = G' := by
  ext u v
  · simp [SimpleGraph.Subgraph.map_verts]
  · simp only [SimpleGraph.Subgraph.map_adj, Relation.map_apply]
    constructor
    · rintro ⟨a, b, ⟨a', b', hadj, rfl, rfl⟩, rfl, rfl⟩
      simpa using hadj
    · intro hadj
      exact ⟨e u, e v, ⟨u, v, hadj, rfl, rfl⟩, e.symm_apply_apply u, e.symm_apply_apply v⟩

private lemma copyCount_congr_left {V W : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    {H : SimpleGraph W} (e : G₁ ≃g G₂) :
    G₁.copyCount H = G₂.copyCount H := by
  classical
  simp only [SimpleGraph.copyCount]
  refine Finset.card_bij (fun G' _ ↦ G'.map e.toHom) (fun G' hG' ↦ ?_) ?_ (fun G'' hG'' ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG' ⊢
    obtain ⟨φ⟩ := hG'
    exact ⟨(SimpleGraph.Copy.isoSubgraphMap e.toCopy G').comp φ⟩
  · intro G'₁ _ G'₂ _ heq
    have hcomp := congrArg (SimpleGraph.Subgraph.map e.symm.toHom) heq
    simpa [subgraph_map_symm_map] using hcomp
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG''
    obtain ⟨φ⟩ := hG''
    refine ⟨G''.map e.symm.toHom, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(SimpleGraph.Copy.isoSubgraphMap e.symm.toCopy G'').comp φ⟩
    · exact subgraph_map_symm_map e.symm G''

/-- `rggTupleSubgraphCount G r x` is invariant under permutations of the tuple coordinates. -/
theorem rggTupleSubgraphCount_perm (G : SimpleGraph (Fin q)) (r : ℝ) (τ : Equiv.Perm (Fin q))
    (x : Fin q → X) :
    rggTupleSubgraphCount G r (x ∘ τ) = rggTupleSubgraphCount G r x := by
  rw [rggTupleSubgraphCount_apply, rggTupleSubgraphCount_apply]
  congr 2
  refine copyCount_congr_left ⟨τ, fun {u v} ↦ ?_⟩
  simp [SimpleGraph.geometricGraph_adj, τ.injective.eq_iff]

/-- Measurability of `x ↦ rggTupleSubgraphCount G r x` on `Fin q → X` whenever `X` is second
countable with open sets measurable. -/
theorem measurable_rggTupleSubgraphCount [SecondCountableTopology X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (G : SimpleGraph (Fin q)) (r : ℝ) :
    Measurable (rggTupleSubgraphCount (X := X) G r) := by
  classical
  have hfib : ∀ H : SimpleGraph (Fin q),
      MeasurableSet {x : Fin q → X | SimpleGraph.geometricGraph x r = H} := fun H ↦ by
    have heq : {x : Fin q → X | SimpleGraph.geometricGraph x r = H} =
        ⋂ i : Fin q, ⋂ j : Fin q,
          if H.Adj i j then {x : Fin q → X | i ≠ j ∧ dist (x i) (x j) ≤ r}
          else {x : Fin q → X | ¬ (i ≠ j ∧ dist (x i) (x j) ≤ r)} := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter, SimpleGraph.ext_iff, funext_iff, eq_iff_iff,
        SimpleGraph.geometricGraph_adj]
      refine forall₂_congr fun i j ↦ ?_
      by_cases hadj : H.Adj i j <;> simp [hadj]
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
    have hm : MeasurableSet {x : Fin q → X | i ≠ j ∧ dist (x i) (x j) ≤ r} :=
      (MeasurableSet.const (i ≠ j)).inter
        (measurableSet_le (f := fun x : Fin q → X ↦ dist (x i) (x j))
          (by fun_prop) measurable_const)
    split_ifs <;> [exact hm; exact hm.compl]
  have hsum : rggTupleSubgraphCount (X := X) G r =
      fun x ↦ ∑ H : SimpleGraph (Fin q),
        if SimpleGraph.geometricGraph x r = H then (H.copyCount G : ℝ) / (q.factorial : ℝ)
        else 0 := funext fun x ↦ by
    rw [Finset.sum_eq_single (SimpleGraph.geometricGraph x r)]
    · simp [rggTupleSubgraphCount_apply]
    · intro H _ hH; simp [hH.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum]
  exact Finset.measurable_sum _ fun H _ ↦
    Measurable.ite (hfib H) measurable_const measurable_const

private lemma copyCount_top_self (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).copyCount (⊤ : SimpleGraph (Fin n)) = 1 := by
  classical
  rw [SimpleGraph.copyCount]
  convert Finset.card_singleton (⊤ : (⊤ : SimpleGraph (Fin n)).Subgraph)
  ext G'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ h ▸ ⟨SimpleGraph.Subgraph.topIso.symm⟩⟩
  have hverts : G'.verts = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    by_contra hx
    have hlt : Fintype.card G'.verts < Fintype.card (Fin n) :=
      Fintype.card_lt_of_injective_of_notMem (Subtype.val : G'.verts → Fin n)
        Subtype.val_injective (by simpa using hx)
    have heq := Fintype.card_congr e.toEquiv
    omega
  ext u v
  · simp [hverts]
  · simp only [SimpleGraph.Subgraph.top_adj, SimpleGraph.top_adj]
    refine ⟨fun huv ↦ huv.ne, fun huv ↦ ?_⟩
    have hu : u ∈ G'.verts := hverts ▸ Set.mem_univ u
    have hv : v ∈ G'.verts := hverts ▸ Set.mem_univ v
    have hne : (⟨u, hu⟩ : G'.verts) ≠ ⟨v, hv⟩ := fun h ↦ huv (congrArg Subtype.val h)
    have hadj : (⊤ : SimpleGraph (Fin n)).Adj (e.symm ⟨u, hu⟩) (e.symm ⟨v, hv⟩) :=
      e.symm.injective.ne hne
    simpa [SimpleGraph.Subgraph.coe_adj] using e.symm.map_adj_iff.mp hadj

/-- Evaluation on `K_2 = (⊤ : SimpleGraph (Fin 2))` for a pair of points within threshold `r`:
`rggTupleSubgraphCount (⊤ : SimpleGraph (Fin 2)) r x = 1 / 2`. -/
theorem rggTupleSubgraphCount_top_fin_two_of_le {r : ℝ} {x : Fin 2 → X}
    (hx : dist (x 0) (x 1) ≤ r) :
    rggTupleSubgraphCount (⊤ : SimpleGraph (Fin 2)) r x = 1 / 2 := by
  have hgraph : SimpleGraph.geometricGraph x r = (⊤ : SimpleGraph (Fin 2)) := by
    ext u v
    fin_cases u <;> fin_cases v
    · simp
    · simp [hx]
    · simp [dist_comm, hx]
    · simp
  rw [rggTupleSubgraphCount_apply, hgraph, copyCount_top_self 2]
  norm_num

/-- Evaluation on `K_2 = (⊤ : SimpleGraph (Fin 2))` for a pair of points beyond threshold `r`:
`rggTupleSubgraphCount (⊤ : SimpleGraph (Fin 2)) r x = 0`. -/
theorem rggTupleSubgraphCount_top_fin_two_of_lt {r : ℝ} {x : Fin 2 → X}
    (hx : r < dist (x 0) (x 1)) :
    rggTupleSubgraphCount (⊤ : SimpleGraph (Fin 2)) r x = 0 := by
  have hgraph : SimpleGraph.geometricGraph x r = (⊥ : SimpleGraph (Fin 2)) := by
    ext u v
    fin_cases u <;> fin_cases v
    · simp
    · simp [not_le.mpr hx]
    · simp [dist_comm, not_le.mpr hx]
    · simp
  have hne : (⊤ : SimpleGraph (Fin 2)) ≠ ⊥ := fun h ↦ by
    have := SimpleGraph.ext_iff.mp h
    have hadj := congrFun (congrFun this 0) 1
    simp at hadj
  rw [rggTupleSubgraphCount_apply, hgraph,
    SimpleGraph.copyCount_eq_zero.mpr (SimpleGraph.free_bot hne)]
  norm_num

end TupleSubgraphCount

/-! ### 2. Configuration Subgraph Count, Dirac-Sum Evaluation, and Normalization -/

section SubgraphCount

variable {q : ℕ} {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Total non-induced subgraph count `∑_{(x_1, ..., x_q) ∈ ν_{\neq}^q} f(x_1, ..., x_q, G, r)`
defined as the off-diagonal `q`-fold product integral over injective tuples
`x : Fin q → X` with respect to `Measure.pi (fun _ : Fin q ↦ ν)`. -/
def rggSubgraphCount (G : SimpleGraph (Fin q)) (r : ℝ) (ν : Measure X) : ℝ :=
  ∫ x in {x : Fin q → X | Function.Injective x},
    rggTupleSubgraphCount G r x ∂(Measure.pi fun _ : Fin q ↦ ν)

/-- Definitional expansion of `ProbabilityTheory.rggSubgraphCount`. -/
theorem rggSubgraphCount_def (G : SimpleGraph (Fin q)) (r : ℝ) (ν : Measure X) :
    rggSubgraphCount G r ν =
      ∫ x in {x : Fin q → X | Function.Injective x},
        rggTupleSubgraphCount G r x ∂(Measure.pi fun _ : Fin q ↦ ν) := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.rggSubgraphCount`. -/
@[simp, grind =]
theorem rggSubgraphCount_apply (G : SimpleGraph (Fin q)) (r : ℝ) (ν : Measure X) :
    rggSubgraphCount G r ν =
      ∫ x in {x : Fin q → X | Function.Injective x},
        rggTupleSubgraphCount G r x ∂(Measure.pi fun _ : Fin q ↦ ν) := by rfl

/-- `rggSubgraphCount G r ν` is always nonnegative. -/
theorem rggSubgraphCount_nonneg (G : SimpleGraph (Fin q)) (r : ℝ) (ν : Measure X) :
    0 ≤ rggSubgraphCount G r ν :=
  integral_nonneg fun x ↦ rggTupleSubgraphCount_nonneg G r x

/-- For `1 ≤ q`, `rggSubgraphCount` of the zero measure vanishes. -/
theorem rggSubgraphCount_zero (G : SimpleGraph (Fin q)) (r : ℝ) (hq : 1 ≤ q) :
    rggSubgraphCount G r (0 : Measure X) = 0 := by
  have hpi : Measure.pi (fun _ : Fin q ↦ (0 : Measure X)) = 0 := by
    rw [← Measure.measure_univ_eq_zero, Measure.pi_univ]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hq⟩) rfl
  rw [rggSubgraphCount_apply, hpi, Measure.restrict_zero, integral_zero_measure]

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (S : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ a ∈ S, μ a) A = ∑ a ∈ S, μ a A := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [ih]

omit [PseudoMetricSpace X] in
private lemma pi_finsetSum_dirac (q : ℕ) (S : Finset X) :
    Measure.pi (fun _ : Fin q ↦ ∑ a ∈ S, Measure.dirac a) =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin q ↦ S), Measure.dirac x := by
  have hfin : IsFiniteMeasure (∑ a ∈ S, Measure.dirac a) :=
    ⟨by rw [finset_sum_measure_apply]; simp⟩
  refine Measure.pi_eq (μ := fun _ : Fin q ↦ ∑ a ∈ S, Measure.dirac a) fun A hA ↦ ?_
  rw [finset_sum_measure_apply]
  have hterm : ∀ x : Fin q → X,
      Measure.dirac x (Set.univ.pi A) = ∏ i : Fin q, (A i).indicator (1 : X → ℝ≥0∞) (x i) :=
    fun x ↦ by
      rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hA)]
      by_cases hx : x ∈ Set.univ.pi A
      · rw [indicator_of_mem hx, Pi.one_apply]
        exact (Finset.prod_eq_one fun i _ ↦ by
          rw [indicator_of_mem (hx i (Set.mem_univ i)), Pi.one_apply]).symm
      · rw [indicator_of_notMem hx]
        rw [Set.mem_univ_pi] at hx
        push Not at hx
        obtain ⟨i₀, hi₀⟩ := hx
        exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (indicator_of_notMem hi₀ _)).symm
  simp_rw [hterm]
  rw [← Finset.prod_univ_sum (t := fun _ : Fin q ↦ S)
    (f := fun (i : Fin q) a ↦ (A i).indicator (1 : X → ℝ≥0∞) a)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [finset_sum_measure_apply]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [Measure.dirac_apply' _ (hA i)]

/-- **Finite-configuration Dirac-sum evaluation**: on any finite set `S : Finset X`,
`rggSubgraphCount G r (∑ a ∈ S, Measure.dirac a)` equals the sum over `distinctTuples q (S : Set X)`
matching $\sum_{(x_1, \dots, x_q) \in S_{\neq}^q} f(x_1, \dots, x_q, G, r)$. -/
theorem rggSubgraphCount_finsetSum_dirac [MeasurableSingletonClass X]
    (G : SimpleGraph (Fin q)) (r : ℝ) (S : Finset X) :
    rggSubgraphCount G r (∑ a ∈ S, Measure.dirac a) =
      ∑' x : distinctTuples q (S : Set X), rggTupleSubgraphCount G r x.1 := by
  classical
  let T : Finset (Fin q → X) := Fintype.piFinset fun _ : Fin q ↦ S
  let U : Set (Fin q → X) := {x | Function.Injective x}
  rw [rggSubgraphCount_apply, pi_finsetSum_dirac q S]
  have hrest : (∑ x ∈ T, Measure.dirac x).restrict U =
      ∑ x ∈ T, (Measure.dirac x).restrict U :=
    map_sum (Measure.restrictₗ U) _ T
  rw [hrest, integral_finsetSum_measure (fun x _ ↦
    (integrable_dirac (a := x) eNorm_lt_top).integrableOn)]
  simp_rw [setIntegral_dirac, ← Finset.sum_filter]
  have hfilt : T.filter (· ∈ U) = T.filter Function.Injective := rfl
  rw [hfilt]
  let e : distinctTuples q (S : Set X) ≃
      {x : Fin q → X // x ∈ T.filter Function.Injective} :=
    { toFun := fun x ↦
        have hx := mem_distinctTuples_iff.mp x.2
        ⟨x.1, Finset.mem_filter.mpr
          ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_coe.mp (hx.2 ⟨i, rfl⟩), hx.1⟩⟩
      invFun := fun x ↦ ⟨x.1, mem_distinctTuples_iff.mpr ⟨(Finset.mem_filter.mp x.2).2, by
        rintro z ⟨i, rfl⟩
        exact Finset.mem_coe.mpr (Fintype.mem_piFinset.mp (Finset.mem_filter.mp x.2).1 i)⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [← Finset.sum_coe_sort (T.filter Function.Injective) (fun x ↦ rggTupleSubgraphCount G r x),
    ← tsum_fintype (L := SummationFilter.unconditional _)
      (fun x : ↑(T.filter Function.Injective) ↦ rggTupleSubgraphCount G r x.1),
    ← e.tsum_eq]
  rfl

/-- Finset-filter form of the finite-configuration Dirac-sum evaluation under `[DecidableEq X]`. -/
theorem rggSubgraphCount_finsetSum_dirac_eq_sum_filter [DecidableEq X]
    [MeasurableSingletonClass X] (G : SimpleGraph (Fin q)) (r : ℝ) (S : Finset X) :
    rggSubgraphCount G r (∑ a ∈ S, Measure.dirac a) =
      ∑ x ∈ (Fintype.piFinset fun _ : Fin q ↦ S).filter Function.Injective,
        rggTupleSubgraphCount G r x := by
  let e : distinctTuples q (S : Set X) ≃
      {x : Fin q → X // x ∈ (Fintype.piFinset fun _ : Fin q ↦ S).filter Function.Injective} :=
    { toFun := fun x ↦
        have hx := mem_distinctTuples_iff.mp x.2
        ⟨x.1, Finset.mem_filter.mpr
          ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_coe.mp (hx.2 ⟨i, rfl⟩), hx.1⟩⟩
      invFun := fun x ↦ ⟨x.1, mem_distinctTuples_iff.mpr ⟨(Finset.mem_filter.mp x.2).2, by
        rintro z ⟨i, rfl⟩
        exact Finset.mem_coe.mpr (Fintype.mem_piFinset.mp (Finset.mem_filter.mp x.2).1 i)⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [rggSubgraphCount_finsetSum_dirac,
    ← Finset.sum_coe_sort ((Fintype.piFinset fun _ : Fin q ↦ S).filter Function.Injective)
      (fun x ↦ rggTupleSubgraphCount G r x),
    ← tsum_fintype (L := SummationFilter.unconditional _)
      (fun x : ↑((Fintype.piFinset fun _ : Fin q ↦ S).filter Function.Injective) ↦
        rggTupleSubgraphCount G r x.1),
    ← e.tsum_eq]
  rfl

/-- Embedding-indexed form of the finite-configuration Dirac-sum evaluation. -/
theorem rggSubgraphCount_finsetSum_dirac_eq_sum_embedding [MeasurableSingletonClass X]
    (G : SimpleGraph (Fin q)) (r : ℝ) (S : Finset X) :
    rggSubgraphCount G r (∑ a ∈ S, Measure.dirac a) =
      ∑ e : Fin q ↪ S, rggTupleSubgraphCount G r (fun i ↦ (e i).1) := by
  classical
  rw [rggSubgraphCount_finsetSum_dirac_eq_sum_filter]
  refine Finset.sum_bij (fun x hx ↦
    ⟨fun i ↦ ⟨x i, (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx).1) i⟩,
      fun i j hij ↦ (Finset.mem_filter.mp hx).2 (congrArg Subtype.val hij)⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun x₁ _ x₂ _ h ↦ funext fun i ↦ congrArg Subtype.val
      (congrArg (fun f : Fin q ↪ S ↦ f i) h))
    (fun e _ ↦ ⟨fun i ↦ (e i).1,
      Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ (e i).2,
        fun i j hij ↦ e.injective (Subtype.ext hij)⟩,
      by ext i; rfl⟩)
    (fun _ _ ↦ rfl)

/-- Evaluation of `rggSubgraphCount` on a bounded-window restriction `(ω.window W).toMeasure` of
any point configuration `ω : PointConfig X`. -/
theorem rggSubgraphCount_window_toMeasure [MeasurableSingletonClass X]
    (G : SimpleGraph (Fin q)) (r : ℝ) (ω : PointConfig X) {W : Set X} (hWb : IsBounded W) :
    rggSubgraphCount G r (ω.window W).toMeasure =
      ∑' x : distinctTuples q (ω.window W).pts, rggTupleSubgraphCount G r x.1 := by
  classical
  let S : Finset X := (ω.finite_inter hWb).toFinset
  have hS_coe : (S : Set X) = (ω.window W).pts := by
    ext y; simp [S]
  have hmeas : (ω.window W).toMeasure = ∑ a ∈ S, Measure.dirac a := by
    ext A hA
    rw [PointConfig.toMeasure_apply _ hA, finset_sum_measure_apply]
    have hpts : (ω.window W).pts ∩ A = ↑(S.filter (· ∈ A)) := by
      ext y; simp [S]; tauto
    rw [hpts, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, Finset.card_filter,
      Nat.cast_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Measure.dirac_apply' _ hA]
    by_cases ha : a ∈ A <;> simp [ha]
  rw [hmeas, rggSubgraphCount_finsetSum_dirac, hS_coe]

/-- On a distinct two-point configuration `{p, q}` within threshold `r`, `rggSubgraphCount` for
`K_2 = (⊤ : SimpleGraph (Fin 2))` equals `1`. -/
theorem rggSubgraphCount_top_fin_two_pair_of_le [MeasurableSingletonClass X] {r : ℝ}
    {p q : X} (hpq : p ≠ q) (hdist : dist p q ≤ r) :
    rggSubgraphCount (⊤ : SimpleGraph (Fin 2)) r (Measure.dirac p + Measure.dirac q) = 1 := by
  classical
  let S : Finset X := {p, q}
  have hsum : Measure.dirac p + Measure.dirac q = ∑ a ∈ S, Measure.dirac a := by
    simp [S, Finset.sum_pair hpq]
  let F : Finset (Fin 2 → X) := (Fintype.piFinset fun _ : Fin 2 ↦ S).filter Function.Injective
  have hF : F = {![p, q], ![q, p]} := by
    ext x
    simp only [F, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_insert,
      Finset.mem_singleton, S]
    constructor
    · rintro ⟨hx, hinj⟩
      have hne : x 0 ≠ x 1 := fun h ↦ absurd (hinj h) (by decide)
      rcases hx 0 with h0 | h0 <;> rcases hx 1 with h1 | h1
      · exact absurd (h0.trans h1.symm) hne
      · left; ext i; fin_cases i <;> simp [h0, h1]
      · right; ext i; fin_cases i <;> simp [h0, h1]
      · exact absurd (h0.trans h1.symm) hne
    · rintro (rfl | rfl)
      · refine ⟨fun i ↦ by fin_cases i <;> simp, fun i j hij ↦ ?_⟩
        fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> tauto
      · refine ⟨fun i ↦ by fin_cases i <;> simp, fun i j hij ↦ ?_⟩
        fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> tauto
  have hne_pair : (![p, q] : Fin 2 → X) ≠ ![q, p] := fun h ↦ hpq (congrFun h 0)
  rw [hsum, rggSubgraphCount_finsetSum_dirac_eq_sum_filter]
  change ∑ x ∈ F, rggTupleSubgraphCount (⊤ : SimpleGraph (Fin 2)) r x = 1
  rw [hF, Finset.sum_pair hne_pair,
    rggTupleSubgraphCount_top_fin_two_of_le (x := ![p, q]) (by simpa using hdist),
    rggTupleSubgraphCount_top_fin_two_of_le (x := ![q, p]) (by simpa [dist_comm] using hdist)]
  norm_num

/-- On a distinct two-point configuration `{p, q}` beyond threshold `r`, `rggSubgraphCount` for
`K_2 = (⊤ : SimpleGraph (Fin 2))` equals `0`. -/
theorem rggSubgraphCount_top_fin_two_pair_of_lt [MeasurableSingletonClass X] {r : ℝ}
    {p q : X} (hpq : p ≠ q) (hdist : r < dist p q) :
    rggSubgraphCount (⊤ : SimpleGraph (Fin 2)) r (Measure.dirac p + Measure.dirac q) = 0 := by
  classical
  let S : Finset X := {p, q}
  have hsum : Measure.dirac p + Measure.dirac q = ∑ a ∈ S, Measure.dirac a := by
    simp [S, Finset.sum_pair hpq]
  rw [hsum, rggSubgraphCount_finsetSum_dirac_eq_sum_filter]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hmem := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx).1
  have hinj := (Finset.mem_filter.mp hx).2
  have hne : x 0 ≠ x 1 := fun h ↦ absurd (hinj h) (by decide)
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem 0 with h0 | h0 <;> rcases hmem 1 with h1 | h1
  · exact absurd (h0.trans h1.symm) hne
  · exact rggTupleSubgraphCount_top_fin_two_of_lt (by simpa [h0, h1] using hdist)
  · exact rggTupleSubgraphCount_top_fin_two_of_lt (by simpa [h0, h1, dist_comm] using hdist)
  · exact absurd (h0.trans h1.symm) hne

end SubgraphCount

section Normalization

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {q : ℕ} {X : Type*}
  [PseudoMetricSpace X] [MeasurableSpace X]

/-- Centered and variance-standardized random geometric subgraph count
`(S(ω) - E[S]) / √(Var(S))`, where `S(ω) = rggSubgraphCount G r (N ω)`. -/
def rggSubgraphNormalized (P : Measure Ω) (N : Ω → Measure X) (G : SimpleGraph (Fin q))
    (r : ℝ) (ω : Ω) : ℝ :=
  (rggSubgraphCount G r (N ω) - ∫ ω', rggSubgraphCount G r (N ω') ∂P) /
    Real.sqrt (Var[fun ω' ↦ rggSubgraphCount G r (N ω'); P])

/-- Definitional expansion of `ProbabilityTheory.rggSubgraphNormalized`. -/
theorem rggSubgraphNormalized_def (P : Measure Ω) (N : Ω → Measure X)
    (G : SimpleGraph (Fin q)) (r : ℝ) :
    rggSubgraphNormalized P N G r = fun ω : Ω ↦
      (rggSubgraphCount G r (N ω) - ∫ ω', rggSubgraphCount G r (N ω') ∂P) /
        Real.sqrt (Var[fun ω' ↦ rggSubgraphCount G r (N ω'); P]) := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.rggSubgraphNormalized`. -/
@[simp, grind =]
theorem rggSubgraphNormalized_apply (P : Measure Ω) (N : Ω → Measure X)
    (G : SimpleGraph (Fin q)) (r : ℝ) (ω : Ω) :
    rggSubgraphNormalized P N G r ω =
      (rggSubgraphCount G r (N ω) - ∫ ω', rggSubgraphCount G r (N ω') ∂P) /
        Real.sqrt (Var[fun ω' ↦ rggSubgraphCount G r (N ω'); P]) := by rfl

/-- Whenever `ω ↦ rggSubgraphCount G r (N ω)` is `P`-integrable on a probability space,
`rggSubgraphNormalized P N G r` has zero expectation. -/
theorem integral_rggSubgraphNormalized_eq_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Measure X} {G : SimpleGraph (Fin q)} {r : ℝ}
    (hint : Integrable (fun ω ↦ rggSubgraphCount G r (N ω)) P) :
    ∫ ω, rggSubgraphNormalized P N G r ω ∂P = 0 := by
  rw [rggSubgraphNormalized_def, integral_div,
    integral_sub hint (integrable_const _), integral_const, smul_eq_mul, probReal_univ,
    one_mul, sub_self, zero_div]

/-- Whenever `ω ↦ rggSubgraphCount G r (N ω)` belongs to `L²(P)` with strictly positive variance,
`rggSubgraphNormalized P N G r` has unit variance `1`. -/
theorem variance_rggSubgraphNormalized_eq_one {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Measure X} {G : SimpleGraph (Fin q)} {r : ℝ}
    (hmem : MemLp (fun ω ↦ rggSubgraphCount G r (N ω)) 2 P)
    (hvar : 0 < Var[fun ω ↦ rggSubgraphCount G r (N ω); P]) :
    Var[rggSubgraphNormalized P N G r; P] = 1 := by
  let S : Ω → ℝ := fun ω ↦ rggSubgraphCount G r (N ω)
  let σ : ℝ := Real.sqrt (Var[S; P])
  have hfun : rggSubgraphNormalized P N G r = fun ω ↦ σ⁻¹ * (S ω - ∫ ω', S ω' ∂P) := by
    ext ω; rw [rggSubgraphNormalized_apply, div_eq_inv_mul]
  rw [hfun, variance_const_mul,
    variance_sub_const hmem.aestronglyMeasurable, inv_pow,
    Real.sq_sqrt hvar.le, inv_mul_cancel₀ hvar.ne']

end Normalization

/-! ### 3. Poisson Subgraph Concentration Rate Constant -/

section RateConstant

/-- Poisson concentration rate constant
`c(q, f, α) = √(v * t * min(1, t * κ_d * r ^ d) ^ (q - 1)) / (q ^ (3 * q) * max(1, volW / v))`,
where `κ_d = (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal`. -/
def rggRateConst (d : ℕ) (v t r : ℝ) (q : ℕ) (volW : ℝ) : ℝ :=
  Real.sqrt
      (v * t *
        (min 1 (t * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal *
          r ^ d)) ^ (q - 1)) /
    ((q : ℝ) ^ (3 * q) * max 1 (volW / v))

/-- Definitional expansion of `ProbabilityTheory.rggRateConst`. -/
theorem rggRateConst_def (d : ℕ) (v t r : ℝ) (q : ℕ) (volW : ℝ) :
    rggRateConst d v t r q volW =
      Real.sqrt
          (v * t *
            (min 1 (t * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal *
              r ^ d)) ^ (q - 1)) /
        ((q : ℝ) ^ (3 * q) * max 1 (volW / v)) := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.rggRateConst`. -/
@[simp, grind =]
theorem rggRateConst_apply (d : ℕ) (v t r : ℝ) (q : ℕ) (volW : ℝ) :
    rggRateConst d v t r q volW =
      Real.sqrt
          (v * t *
            (min 1 (t * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal *
              r ^ d)) ^ (q - 1)) /
        ((q : ℝ) ^ (3 * q) * max 1 (volW / v)) := by rfl

/-- `rggRateConst d v t r q volW` is always nonnegative. -/
theorem rggRateConst_nonneg (d : ℕ) (v t r : ℝ) (q : ℕ) (volW : ℝ) :
    0 ≤ rggRateConst d v t r q volW :=
  div_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg q) _) (zero_le_one.trans (le_max_left _ _)))

/-- For `0 < v`, `0 < t`, `0 < r`, and `1 ≤ q`, `rggRateConst d v t r q volW` is strictly positive.
-/
theorem rggRateConst_pos (d : ℕ) {v t r : ℝ} (hv : 0 < v) (ht : 0 < t) (hr : 0 < r)
    {q : ℕ} (hq : 1 ≤ q) (volW : ℝ) :
    0 < rggRateConst d v t r q volW := by
  have hκ_pos : 0 < (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal :=
    ENNReal.toReal_pos
      ((Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).trans_le
        (measure_mono Metric.ball_subset_closedBall)).ne'
      measure_closedBall_lt_top.ne
  have hmin_pos :
      0 < min 1
        (t * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal * r ^ d) :=
    lt_min zero_lt_one (mul_pos (mul_pos ht hκ_pos) (pow_pos hr d))
  have hnum_pos :
      0 < Real.sqrt (v * t *
        (min 1 (t * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal *
          r ^ d)) ^ (q - 1)) :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos hv ht) (pow_pos hmin_pos _))
  have hden_pos : 0 < (q : ℝ) ^ (3 * q) * max 1 (volW / v) :=
    mul_pos (pow_pos (Nat.cast_pos.mpr hq) _) (zero_lt_one.trans_le (le_max_left _ _))
  exact div_pos hnum_pos hden_pos

/-- At `q = 1`, `rggRateConst d v t r 1 volW` simplifies to `√(v * t) / max 1 (volW / v)`. -/
theorem rggRateConst_q_one (d : ℕ) (v t r volW : ℝ) :
    rggRateConst d v t r 1 volW = Real.sqrt (v * t) / max 1 (volW / v) := by
  simp [rggRateConst_apply]

end RateConstant

/-! ### 4. Nontrivial Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- `[Nontrivial]` two-point witnesses for `K_2 = (⊤ : SimpleGraph (Fin 2))` on
`EuclideanSpace ℝ (Fin 2)`: unit-separated points `p₀ = 0` and `p₁ = single 0 1` yield tuple count
`1 / 2` and configuration count `1` at threshold `r = 1`, and both vanish at threshold `r = 1 / 2`.
-/
theorem exists_nontrivial_rggSubgraphCount_top_fin_two :
    ∃ (p₀ p₁ : EuclideanSpace ℝ (Fin 2)), p₀ ≠ p₁ ∧
      rggTupleSubgraphCount (⊤ : SimpleGraph (Fin 2)) 1 ![p₀, p₁] = 1 / 2 ∧
      rggSubgraphCount (⊤ : SimpleGraph (Fin 2)) 1
        (∑ a ∈ ({p₀, p₁} : Finset (EuclideanSpace ℝ (Fin 2))), Measure.dirac a) = 1 ∧
      rggTupleSubgraphCount (⊤ : SimpleGraph (Fin 2)) (1 / 2) ![p₀, p₁] = 0 ∧
      rggSubgraphCount (⊤ : SimpleGraph (Fin 2)) (1 / 2)
        (∑ a ∈ ({p₀, p₁} : Finset (EuclideanSpace ℝ (Fin 2))), Measure.dirac a) = 0 := by
  let p₀ : EuclideanSpace ℝ (Fin 2) := 0
  let p₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hdist : dist p₀ p₁ = 1 := by
    simp [p₀, p₁, dist_zero_left]
  have hpq : p₀ ≠ p₁ := fun h ↦ by
    have : dist p₀ p₁ = 0 := by rw [h, dist_self]
    linarith
  have hsum : ∑ a ∈ ({p₀, p₁} : Finset (EuclideanSpace ℝ (Fin 2))), Measure.dirac a =
      Measure.dirac p₀ + Measure.dirac p₁ := by
    rw [Finset.sum_pair hpq]
  refine ⟨p₀, p₁, hpq,
    rggTupleSubgraphCount_top_fin_two_of_le hdist.le,
    hsum ▸ rggSubgraphCount_top_fin_two_pair_of_le hpq hdist.le,
    rggTupleSubgraphCount_top_fin_two_of_lt
      (by simpa [hdist] using (by norm_num : (1 : ℝ) / 2 < 1)),
    hsum ▸ rggSubgraphCount_top_fin_two_pair_of_lt hpq (by linarith)⟩

/-- `[Nontrivial]` normalization and rate-constant witness: a two-point-or-empty coin-flip random
measure on `EuclideanSpace ℝ (Fin 2)` yields standardized `rggSubgraphNormalized` with mean `0` and
variance `1`, positive `rggRateConst 2 1 1 1 2 1`, and boundary sharpness
`rggRateConst 2 1 1 0 2 1 = 0`. -/
theorem exists_nontrivial_rggSubgraphNormalized_and_rate :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (N : Ω → Measure (EuclideanSpace ℝ (Fin 2))),
      ∫ ω, rggSubgraphNormalized P N (⊤ : SimpleGraph (Fin 2)) 1 ω ∂P = 0 ∧
      Var[rggSubgraphNormalized P N (⊤ : SimpleGraph (Fin 2)) 1; P] = 1 ∧
      0 < rggRateConst 2 1 1 1 2 1 ∧
      rggRateConst 2 1 1 0 2 1 = 0 := by
  obtain ⟨p₀, p₁, hpq, _, h1, _, _⟩ := exists_nontrivial_rggSubgraphCount_top_fin_two
  have hsum : Measure.dirac p₀ + Measure.dirac p₁ =
      ∑ a ∈ ({p₀, p₁} : Finset (EuclideanSpace ℝ (Fin 2))), Measure.dirac a :=
    (Finset.sum_pair hpq).symm
  let P : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  have hP : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two⟩
  let N : Bool → Measure (EuclideanSpace ℝ (Fin 2)) :=
    fun b ↦ if b then Measure.dirac p₀ + Measure.dirac p₁ else 0
  let S : Bool → ℝ := fun b ↦ rggSubgraphCount (⊤ : SimpleGraph (Fin 2)) 1 (N b)
  have hS_false : S false = 0 := by
    simpa [S, N] using
      rggSubgraphCount_zero (X := EuclideanSpace ℝ (Fin 2)) (⊤ : SimpleGraph (Fin 2)) 1 (by omega)
  have hS_true : S true = 1 := by
    simpa [S, N, hsum] using h1
  have hmem : MemLp S 2 P := MemLp.of_discrete
  have hint_S : Integrable S P := hmem.integrable one_le_two
  have hhalf : ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 := by norm_num
  have hmean : ∫ b, S b ∂P = 1 / 2 := by
    have hadd := integral_add_measure (f := S) (μ := (1 / 2 : ℝ≥0∞) • Measure.dirac false)
      (ν := (1 / 2 : ℝ≥0∞) • Measure.dirac true)
      (Integrable.of_finite.smul_measure (by simp))
      (Integrable.of_finite.smul_measure (by simp))
    change ∫ b, S b ∂P = 1 / 2
    rw [show P = (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true by rfl,
      hadd, integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      smul_eq_mul, smul_eq_mul, hhalf, hS_false, hS_true]
    norm_num
  have hvar : Var[S; P] = 1 / 4 := by
    rw [variance_eq_integral hmem.aemeasurable]
    have hadd := integral_add_measure (f := fun ω ↦ (S ω - ∫ x, S x ∂P) ^ 2)
      (μ := (1 / 2 : ℝ≥0∞) • Measure.dirac false)
      (ν := (1 / 2 : ℝ≥0∞) • Measure.dirac true)
      (Integrable.of_finite.smul_measure (by simp))
      (Integrable.of_finite.smul_measure (by simp))
    rw [show P = (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true by rfl,
      hadd, integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      smul_eq_mul, smul_eq_mul, hhalf, hmean, hS_false, hS_true]
    norm_num
  refine ⟨Bool, inferInstance, inferInstance, P, hP, N,
    integral_rggSubgraphNormalized_eq_zero hint_S,
    variance_rggSubgraphNormalized_eq_one hmem (by rw [hvar]; norm_num),
    rggRateConst_pos 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1,
    by simp [rggRateConst_apply]⟩

end Witnesses

end ProbabilityTheory
