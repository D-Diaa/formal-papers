module

public import PaperLib.Probability.BranchingProcess.Extinction
public import PaperLib.Probability.Concentration.BoundedDifferences
public import PaperLib.Probability.Percolation.GraphPercolation
public import PaperLib.Probability.Percolation.PoissonDomination
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Percolation Cluster Branching Domination and Small-Cluster Concentration

Develops finite-graph open-cluster stochastic domination (both upper and lower bounds) by binomial
and Poisson branching processes, exponential McDiarmid concentration for small-cluster vertex
counts on finite simple graphs, and `K_2` Lipschitz sharpness witnesses under standard Lean
axioms.

## Main declarations

- `SimpleGraph.bondMeasure_real_ncard_bondCluster_ge_le_gwProgenyTail`,
  `SimpleGraph.gwProgenyTail_le_bondMeasure_real_ncard_bondCluster_ge`,
  `SimpleGraph.gwSurvivalProb_binomial_le_bondMeasure_real_ncard_bondCluster_ge`,
  `SimpleGraph.gwSurvivalProb_poissonMeasure_le_bondMeasure_real_ncard_bondCluster_ge`.
- `SimpleGraph.smallClusterVertCount`,
  `SimpleGraph.smallClusterVertCount_def`,
  `SimpleGraph.smallClusterVertCount_apply`,
  `SimpleGraph.measurable_smallClusterVertCount`,
  `SimpleGraph.integral_smallClusterVertCount`,
  `SimpleGraph.integral_smallClusterVertCount_eq_card_sub_sum`,
  `SimpleGraph.hasBoundedDifferences_smallClusterVertCount`,
  `SimpleGraph.bondMeasure_real_smallClusterVertCount_le_sub_le`,
  `SimpleGraph.bondMeasure_real_abs_smallClusterVertCount_sub_integral_ge_le`.
- `SimpleGraph.smallClusterVertCount_completeGraph_fin_two_false`,
  `SimpleGraph.smallClusterVertCount_completeGraph_fin_two_true`,
  `SimpleGraph.not_hasBoundedDifferences_smallClusterVertCount_completeGraph_fin_two`.

## Proof notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace SimpleGraph

/-! ### 1. Finite-graph open-cluster upper and lower branching-process domination -/

section ClusterDomination

open ProbabilityTheory

private lemma tsum_binomial_mul_mono {p : unitInterval} {f : ℕ → ℝ} (hmono : Monotone f) :
    Monotone (fun n : ℕ ↦ ∑' j : ℕ, (binomial n p).real {j} * f j) := by
  have hfin : ∀ n : ℕ, ∑' j : ℕ, (binomial n p).real {j} * f j =
      ∑ j ∈ Finset.range (n + 1), (binomial n p).real {j} * f j := fun n ↦
    tsum_eq_sum fun j hj ↦ by
      rw [Finset.mem_range, not_lt] at hj
      rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt hj, Nat.cast_zero, zero_mul,
        zero_mul, zero_mul]
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [hfin n, hfin (n + 1)]
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have hstep : ∑ j ∈ Finset.range (n + 1), (binomial n p).real {j} * f j ≤
      ∑ j ∈ Finset.range (n + 1),
        (binomial n p).real {j} * ((1 - (p : ℝ)) * f j + (p : ℝ) * f (j + 1)) :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (by have hj := hmono (Nat.le_succ j); nlinarith) measureReal_nonneg
  refine hstep.trans_eq ?_
  have hlhs : ∑ j ∈ Finset.range (n + 1),
      (binomial n p).real {j} * ((1 - (p : ℝ)) * f j + (p : ℝ) * f (j + 1)) =
      (∑ j ∈ Finset.range (n + 1), (binomial n p).real {j} * (1 - (p : ℝ)) * f j) +
        ∑ j ∈ Finset.range (n + 1), (binomial n p).real {j} * (p : ℝ) * f (j + 1) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hrhs_split : ∑ j ∈ Finset.range (n + 1 + 1), (binomial (n + 1) p).real {j} * f j =
      (1 - (p : ℝ)) ^ (n + 1) * f 0 +
        (∑ i ∈ Finset.range n,
          ((n + 1).choose (i + 1) : ℝ) * (p : ℝ) ^ (i + 1) *
            (1 - (p : ℝ)) ^ (n + 1 - (i + 1)) * f (i + 1)) +
        (p : ℝ) ^ (n + 1) * f (n + 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [binomial_real_singleton, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul,
      Nat.sub_zero, Nat.choose_self, tsub_self]
    ring
  have hlhs_left : ∑ j ∈ Finset.range (n + 1), (binomial n p).real {j} * (1 - (p : ℝ)) * f j =
      (1 - (p : ℝ)) ^ (n + 1) * f 0 +
        ∑ i ∈ Finset.range n,
          (n.choose (i + 1) : ℝ) * (p : ℝ) ^ (i + 1) * (1 - (p : ℝ)) ^ (n - (i + 1)) *
            (1 - (p : ℝ)) * f (i + 1) := by
    rw [Finset.sum_range_succ']
    simp only [binomial_real_singleton, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul,
      Nat.sub_zero]
    rw [← pow_succ]; ring
  have hlhs_right : ∑ j ∈ Finset.range (n + 1), (binomial n p).real {j} * (p : ℝ) * f (j + 1) =
      (∑ i ∈ Finset.range n,
        (n.choose i : ℝ) * (p : ℝ) ^ i * (1 - (p : ℝ)) ^ (n - i) * (p : ℝ) * f (i + 1)) +
        (p : ℝ) ^ (n + 1) * f (n + 1) := by
    rw [Finset.sum_range_succ]
    simp only [binomial_real_singleton, Nat.choose_self, Nat.cast_one, one_mul, tsub_self,
      pow_zero, mul_one]
    rw [← pow_succ]
  have hmid : (∑ i ∈ Finset.range n,
        (n.choose (i + 1) : ℝ) * (p : ℝ) ^ (i + 1) * (1 - (p : ℝ)) ^ (n - (i + 1)) *
          (1 - (p : ℝ)) * f (i + 1)) +
      (∑ i ∈ Finset.range n,
        (n.choose i : ℝ) * (p : ℝ) ^ i * (1 - (p : ℝ)) ^ (n - i) * (p : ℝ) * f (i + 1)) =
      ∑ i ∈ Finset.range n,
        ((n + 1).choose (i + 1) : ℝ) * (p : ℝ) ^ (i + 1) *
          (1 - (p : ℝ)) ^ (n + 1 - (i + 1)) * f (i + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hsub1 : n - i = (n - (i + 1)) + 1 := by omega
    have hsub2 : n + 1 - (i + 1) = n - i := by omega
    rw [Nat.choose_succ_succ n i, Nat.cast_add, hsub2, hsub1, pow_succ, pow_succ]
    ring
  rw [hlhs, hrhs_split, hlhs_left, hlhs_right]
  linarith [hmid]

private lemma integral_card_true_bernoulliHomMeasure {ι : Type*} [Fintype ι] (p : unitInterval)
    (f : ℕ → ℝ) :
    (∫ ω : ι → Bool, f (Finset.univ.filter (fun i : ι ↦ ω i = true)).card
      ∂bernoulliHomMeasure ι p) =
      ∑' j : ℕ, (binomial (Fintype.card ι) p).real {j} * f j := by
  classical
  rw [bernoulliHomMeasure_def, integral_bernoulliProdMeasure_fintype, tsum_fintype]
  let e : (ι → Bool) ≃ Finset ι :=
    { toFun := fun ω ↦ Finset.univ.filter (fun i ↦ ω i = true)
      invFun := fun s i ↦ decide (i ∈ s)
      left_inv := fun ω ↦ by ext i; simp
      right_inv := fun s ↦ by ext i; simp }
  have hterm : ∀ s : Finset ι,
      (∏ i : ι, if e.symm s i then (p : ℝ) else 1 - (p : ℝ)) * f s.card =
      (p : ℝ) ^ s.card * (1 - (p : ℝ)) ^ (Fintype.card ι - s.card) * f s.card := by
    intro s
    congr 1
    rw [(Finset.union_compl s).symm, Finset.prod_union disjoint_compl_right]
    have hs1 : ∏ i ∈ s, (if e.symm s i then (p : ℝ) else 1 - (p : ℝ)) = (p : ℝ) ^ s.card :=
      (Finset.prod_congr rfl fun i hi ↦ by simp [e, hi]).trans (Finset.prod_const (p : ℝ))
    have hs2 : ∏ i ∈ sᶜ, (if e.symm s i then (p : ℝ) else 1 - (p : ℝ)) =
        (1 - (p : ℝ)) ^ (Fintype.card ι - s.card) :=
      (Finset.prod_congr rfl fun i hi ↦ by
        rw [Finset.mem_compl] at hi; simp [e, hi]).trans
        ((Finset.prod_const (1 - (p : ℝ))).trans (by rw [Finset.card_compl]))
    rw [hs1, hs2]
  have hrew : ∑ s : Finset ι, (∏ i : ι, if e.symm s i then (p : ℝ) else 1 - (p : ℝ)) * f s.card =
      ∑ ω : ι → Bool,
        (∏ i : ι, if ω i then (p : ℝ) else 1 - (p : ℝ)) *
          f (Finset.univ.filter (fun i : ι ↦ ω i = true)).card :=
    Finset.sum_equiv e.symm (fun _ ↦ by simp) (fun s _ ↦ by
      have hcard : (Finset.univ.filter (fun i : ι ↦ e.symm s i = true)).card = s.card := by
        simp [e]
      rw [hcard])
  rw [← hrew]
  simp_rw [hterm]
  have hfin : ∑' j : ℕ, (binomial (Fintype.card ι) p).real {j} * f j =
      ∑ j ∈ Finset.range (Fintype.card ι + 1),
        (binomial (Fintype.card ι) p).real {j} * f j :=
    tsum_eq_sum fun j hj ↦ by
      rw [Finset.mem_range, not_lt] at hj
      rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt hj, Nat.cast_zero, zero_mul,
        zero_mul, zero_mul]
  rw [hfin, ← Finset.sum_fiberwise_of_maps_to
    (g := Finset.card) (t := Finset.range (Fintype.card ι + 1))
    (fun s _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ s)))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpow : Finset.univ.filter (fun s : Finset ι ↦ s.card = j) =
      (Finset.univ : Finset ι).powersetCard j := by ext s; simp [Finset.mem_powersetCard]
  rw [hpow, Finset.sum_congr rfl (fun s hs ↦ by rw [(Finset.mem_powersetCard.mp hs).2]),
    Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul,
    binomial_real_singleton]
  ring

private lemma integral_filter_card_true_bernoulliHomMeasure {ι : Type*}
    (p : unitInterval) (T : Finset ι) (f : ℕ → ℝ) :
    (∫ ω : ι → Bool, f (T.filter (fun i : ι ↦ ω i = true)).card
      ∂bernoulliHomMeasure ι p) =
      ∑' j : ℕ, (binomial T.card p).real {j} * f j := by
  classical
  let S : Set ι := (T : Set ι)
  let _ : Finite S := T.finite_toSet
  let _ : Fintype S := Fintype.ofFinite S
  have hmp :
      MeasurePreserving S.domRestrict (bernoulliHomMeasure ι p) (bernoulliHomMeasure S p) :=
    { measurable := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
      map_eq := by
        rw [bernoulliHomMeasure_def, bernoulliHomMeasure_def]
        exact map_domRestrict_bernoulliProdMeasure (fun _ ↦ p) S }
  have hcard : ∀ ω : ι → Bool,
      (T.filter fun i : ι ↦ ω i = true).card =
        (Finset.univ.filter fun i : S ↦ S.domRestrict ω i = true).card := fun ω ↦ by
    refine Finset.card_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).1⟩)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun i hi ↦ ?_)
    exact ⟨i.1, Finset.mem_filter.mpr ⟨i.2, (Finset.mem_filter.mp hi).2⟩, by ext; rfl⟩
  simp_rw [hcard]
  have hm_g : Measurable (fun ω₁ : S → Bool ↦
      f (Finset.univ.filter fun i : S ↦ ω₁ i = true).card) := by
    rw [measurableSpace_pi_bool_eq_top]
    exact measurable_from_top
  have hcard_eq : Fintype.card S = T.card := by simp [S]
  rw [← hcard_eq, ← integral_card_true_bernoulliHomMeasure (ι := S) p f,
    ← hmp.map_eq, integral_map hmp.measurable.aemeasurable hm_g.aestronglyMeasurable]

private def clusterUnionSet {W : Type*} (H : SimpleGraph W) (ω : H.edgeSet → Bool)
    (A : Set W) : Set W :=
  {w : W | ∃ a ∈ A, (H.bondOpenGraph ω).Reachable a w}

private lemma mem_clusterUnionSet {W : Type*} (H : SimpleGraph W) (ω : H.edgeSet → Bool)
    (A : Set W) (w : W) :
    w ∈ clusterUnionSet H ω A ↔ ∃ a ∈ A, (H.bondOpenGraph ω).Reachable a w :=
  Iff.rfl

private lemma subset_clusterUnionSet {W : Type*} (H : SimpleGraph W) (ω : H.edgeSet → Bool)
    (A : Set W) : A ⊆ clusterUnionSet H ω A :=
  fun a ha ↦ ⟨a, ha, Reachable.refl a⟩

private lemma ncard_clusterUnionSet_singleton {W : Type*} (H : SimpleGraph W)
    (ω : H.edgeSet → Bool) (v : W) :
    (clusterUnionSet H ω {v}).ncard = (H.bondCluster ω v).ncard := by
  have heq : clusterUnionSet H ω {v} = H.bondCluster ω v := by
    ext u; simp [mem_clusterUnionSet, H.mem_bondCluster]
  rw [heq]

private def vertexIncidentEdgeEquiv {W : Type*} (H : SimpleGraph W) (x₀ : W) :
    H.neighborSet x₀ ≃ {e : H.edgeSet // x₀ ∈ e.1} where
  toFun y := ⟨⟨s(x₀, y.1), H.mem_edgeSet.mpr y.2⟩, Sym2.mem_mk_left x₀ y.1⟩
  invFun e := ⟨Sym2.Mem.other e.2, by
    have h := Sym2.other_spec e.2
    have he := e.1.2
    rwa [← h, H.mem_edgeSet] at he⟩
  left_inv y := by
    ext
    have hne : y.1 ≠ x₀ := H.ne_of_adj y.2.symm
    rcases Sym2.eq_iff.mp (Sym2.other_spec (Sym2.mem_mk_left x₀ y.1)) with ⟨_, hy⟩ | ⟨hx, _⟩
    · exact hy
    · exact (hne hx.symm).elim
  right_inv e := by ext1; ext1; exact Sym2.other_spec e.2

private def nonIncidentEdgeMap {W : Type*} (H : SimpleGraph W) (x₀ : W)
    (e' : (H.induce {w : W | w ≠ x₀}).edgeSet) :
    ({e : H.edgeSet | x₀ ∈ e.1}ᶜ : Set H.edgeSet) :=
  ⟨⟨Sym2.map Subtype.val e'.1, by
    rcases e' with ⟨q, hq⟩
    induction q using Sym2.ind with
    | _ u v => exact H.mem_edgeSet.mpr (H.mem_edgeSet.mp hq)⟩, by
    rcases e' with ⟨q, _⟩
    induction q using Sym2.ind with
    | _ u v =>
      change ¬ x₀ ∈ s(u.1, v.1)
      rw [Sym2.mem_iff, not_or]
      exact ⟨u.2.symm, v.2.symm⟩⟩

private def nonIncidentEdgeEquiv {W : Type*} (H : SimpleGraph W) (x₀ : W) :
    (H.induce {w : W | w ≠ x₀}).edgeSet ≃
      ({e : H.edgeSet | x₀ ∈ e.1}ᶜ : Set H.edgeSet) :=
  Equiv.ofBijective (nonIncidentEdgeMap H x₀) ⟨fun e₁ e₂ h ↦ by
    ext1
    exact Sym2.map.injective Subtype.val_injective (congrArg (fun z ↦ z.1.1) h), fun e ↦ by
    rcases e with ⟨⟨q, hq⟩, hnot⟩
    induction q using Sym2.ind with
    | _ u v =>
      have hnot' : ¬ x₀ ∈ s(u, v) := hnot
      rw [Sym2.mem_iff, not_or] at hnot'
      refine ⟨⟨s(⟨u, Ne.symm hnot'.1⟩, ⟨v, Ne.symm hnot'.2⟩), H.mem_edgeSet.mp hq⟩, ?_⟩
      ext1; ext1; rfl⟩

private def splitVertexConfig {W : Type*} (H : SimpleGraph W) (x₀ : W)
    (ω : H.edgeSet → Bool) :
    (H.neighborSet x₀ → Bool) × ((H.induce {w : W | w ≠ x₀}).edgeSet → Bool) :=
  (fun y ↦ ω (vertexIncidentEdgeEquiv H x₀ y).1,
    fun e' ↦ ω (nonIncidentEdgeEquiv H x₀ e').1)

private lemma measurable_splitVertexConfig {W : Type*} (H : SimpleGraph W) (x₀ : W) :
    Measurable (splitVertexConfig H x₀) := by
  refine (measurable_pi_iff.mpr fun y ↦
    measurable_pi_apply (vertexIncidentEdgeEquiv H x₀ y).1).prodMk
    (measurable_pi_iff.mpr fun e' ↦ measurable_pi_apply (nonIncidentEdgeEquiv H x₀ e').1)

private lemma map_splitVertexConfig_bondMeasure {W : Type*} (H : SimpleGraph W)
    (p : unitInterval) (x₀ : W) :
    (H.bondMeasure p).map (splitVertexConfig H x₀) =
      (bernoulliHomMeasure (H.neighborSet x₀) p).prod
        ((H.induce {w : W | w ≠ x₀}).bondMeasure p) := by
  let S₀ : Set H.edgeSet := {e : H.edgeSet | x₀ ∈ e.1}
  let e₁ := MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) (vertexIncidentEdgeEquiv H x₀).symm
  let e₂ := MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) (nonIncidentEdgeEquiv H x₀).symm
  have he₁ : ∀ (f : S₀ → Bool) (y : H.neighborSet x₀),
      e₁ f y = f (vertexIncidentEdgeEquiv H x₀ y) := fun f y ↦ by
    change (Equiv.piCongrLeft (fun _ ↦ Bool) (vertexIncidentEdgeEquiv H x₀).symm) f y =
      f (vertexIncidentEdgeEquiv H x₀ y)
    simpa using Equiv.piCongrLeft_apply_apply (fun _ ↦ Bool)
      (vertexIncidentEdgeEquiv H x₀).symm f (vertexIncidentEdgeEquiv H x₀ y)
  have he₂ : ∀ (g : (S₀ᶜ : Set H.edgeSet) → Bool)
      (e' : (H.induce {w : W | w ≠ x₀}).edgeSet),
      e₂ g e' = g (nonIncidentEdgeEquiv H x₀ e') := fun g e' ↦ by
    change (Equiv.piCongrLeft (fun _ ↦ Bool) (nonIncidentEdgeEquiv H x₀).symm) g e' =
      g (nonIncidentEdgeEquiv H x₀ e')
    simpa using Equiv.piCongrLeft_apply_apply (fun _ ↦ Bool)
      (nonIncidentEdgeEquiv H x₀).symm g (nonIncidentEdgeEquiv H x₀ e')
  have hcomp : splitVertexConfig H x₀ = Prod.map e₁ e₂ ∘ splitSetMeasurableEquiv S₀ := by
    ext ω y
    · rw [Function.comp_apply, Prod.map_fst, he₁, splitSetMeasurableEquiv_apply]; rfl
    · rw [Function.comp_apply, Prod.map_snd, he₂, splitSetMeasurableEquiv_apply]; rfl
  rw [hcomp, bondMeasure_def, bondMeasure_def, bernoulliHomMeasure_def,
    ← Measure.map_map (e₁.measurable.prodMap e₂.measurable)
      (splitSetMeasurableEquiv S₀).measurable,
    (measurePreserving_splitSetMeasurableEquiv (fun _ : H.edgeSet ↦ p) S₀).map_eq,
    ← Measure.map_prod_map _ _ e₁.measurable e₂.measurable]
  have h1 : (bernoulliProdMeasure fun _ : S₀ ↦ p).map e₁ =
      bernoulliHomMeasure (H.neighborSet x₀) p :=
    (map_piCongrLeft_bernoulliProdMeasure (fun _ : H.neighborSet x₀ ↦ p)
      (vertexIncidentEdgeEquiv H x₀).symm).trans (bernoulliHomMeasure_def _ p).symm
  have h2 : (bernoulliProdMeasure fun _ : (S₀ᶜ : Set H.edgeSet) ↦ p).map e₂ =
      bernoulliHomMeasure (H.induce {w : W | w ≠ x₀}).edgeSet p :=
    (map_piCongrLeft_bernoulliProdMeasure (fun _ : (H.induce {w : W | w ≠ x₀}).edgeSet ↦ p)
      (nonIncidentEdgeEquiv H x₀).symm).trans (bernoulliHomMeasure_def _ p).symm
  rw [h1, h2]

private def restSeedSet {W : Type*} (x₀ : W) (A : Set W) : Set {w : W | w ≠ x₀} :=
  Subtype.val ⁻¹' A

private def openNeighborSubSet {W : Type*} (H : SimpleGraph W) (x₀ : W)
    (ω₀ : H.neighborSet x₀ → Bool) : Set {w : W | w ≠ x₀} :=
  {y | ∃ hy : H.Adj x₀ y.1, ω₀ ⟨y.1, hy⟩ = true}

private lemma ncard_restSeedSet {W : Type*} {x₀ : W} {A : Set W} (hx₀ : x₀ ∈ A) :
    (restSeedSet x₀ A).ncard = A.ncard - 1 := by
  have himg : Subtype.val '' restSeedSet x₀ A = A \ {x₀} := by
    ext w
    simp only [Set.mem_image, Subtype.exists, Set.mem_ofPred_eq, restSeedSet, Set.mem_preimage,
      Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun ⟨u, hne, huA, hwu⟩ ↦ hwu ▸ ⟨huA, hne⟩, fun ⟨hwA, hne⟩ ↦ ⟨w, hne, hwA, rfl⟩⟩
  rw [← Set.ncard_image_of_injective (restSeedSet x₀ A) Subtype.val_injective, himg,
    Set.ncard_sdiff_singleton_of_mem hx₀]

private lemma ncard_openNeighborSubSet_le {W : Type*} [Finite W] (H : SimpleGraph W)
    (x₀ : W) (ω₀ : H.neighborSet x₀ → Bool) :
    (openNeighborSubSet H x₀ ω₀).ncard ≤
      ({z : H.neighborSet x₀ | ω₀ z = true} : Set (H.neighborSet x₀)).ncard := by
  classical
  let _ : Fintype {w : W | w ≠ x₀} := Fintype.ofFinite _
  let _ : Fintype (H.neighborSet x₀) := Fintype.ofFinite _
  let A_fin : Finset {w : W | w ≠ x₀} :=
    Finset.univ.filter fun y ↦ y ∈ openNeighborSubSet H x₀ ω₀
  let B_fin : Finset (H.neighborSet x₀) := Finset.univ.filter fun z ↦ ω₀ z = true
  have hA : (openNeighborSubSet H x₀ ω₀).ncard = A_fin.card := by
    rw [← Set.ncard_coe_finset A_fin]
    congr 1; ext y; simp [A_fin]
  have hB : ({z : H.neighborSet x₀ | ω₀ z = true} : Set (H.neighborSet x₀)).ncard =
      B_fin.card := by
    rw [← Set.ncard_coe_finset B_fin]
    congr 1; ext z; simp [B_fin]
  rw [hA, hB]
  let g : {y // y ∈ A_fin} → {z // z ∈ B_fin} := fun y ↦ by
    have hy : ∃ hy : H.Adj x₀ y.1.1, ω₀ ⟨y.1.1, hy⟩ = true := by
      simpa [A_fin, openNeighborSubSet] using y.2
    exact ⟨⟨y.1.1, hy.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.2⟩⟩
  have hginj : Function.Injective g := fun y₁ y₂ h ↦ by
    ext1; ext1; exact congrArg (fun z ↦ z.1.1) h
  have hcard := Fintype.card_le_of_injective g hginj
  rwa [Fintype.card_coe, Fintype.card_coe] at hcard

private lemma mem_clusterUnionSet_sub_iff {W : Type*} (H : SimpleGraph W)
    {x₀ : W} {A : Set W} (hx₀ : x₀ ∈ A) (ω : H.edgeSet → Bool) (y : {w : W | w ≠ x₀}) :
    let z := splitVertexConfig H x₀ ω
    y.1 ∈ clusterUnionSet H ω A ↔
      y ∈ clusterUnionSet (H.induce {w : W | w ≠ x₀}) z.2
        (restSeedSet x₀ A ∪ openNeighborSubSet H x₀ z.1) := by
  set H' := H.induce {w : W | w ≠ x₀}
  set z := splitVertexConfig H x₀ ω
  have hadj_lift : ∀ {u v : {w : W | w ≠ x₀}},
      (H'.bondOpenGraph z.2).Adj u v ↔ (H.bondOpenGraph ω).Adj u.1 v.1 := fun {u v} ↦ by
    rw [bondOpenGraph_adj, bondOpenGraph_adj]
    have heq : ∀ huv : H'.Adj u v,
        (nonIncidentEdgeEquiv H x₀ ⟨s(u, v), H'.mem_edgeSet.mpr huv⟩).1 =
          ⟨s(u.1, v.1), H.mem_edgeSet.mpr huv⟩ := fun _ ↦ rfl
    exact ⟨fun ⟨huv, hω⟩ ↦ ⟨huv, by simpa [z, splitVertexConfig, heq huv] using hω⟩,
      fun ⟨huv, hω⟩ ↦ ⟨huv, by simpa [z, splitVertexConfig, heq huv] using hω⟩⟩
  have hreach_up : ∀ {u v : {w : W | w ≠ x₀}},
      (H'.bondOpenGraph z.2).Reachable u v → (H.bondOpenGraph ω).Reachable u.1 v.1 := by
    rintro u v ⟨p⟩
    induction p with
    | nil => exact Reachable.refl _
    | cons h _ ih => exact (hadj_lift.mp h).reachable.trans ih
  have hwalk_down : ∀ {u w₀ : W} (hw₀ : w₀ ≠ x₀) (p : (H.bondOpenGraph ω).Walk u w₀),
      (∃ b ∈ openNeighborSubSet H x₀ z.1,
        (H'.bondOpenGraph z.2).Reachable b ⟨w₀, hw₀⟩) ∨
        ∃ hu : u ≠ x₀, (H'.bondOpenGraph z.2).Reachable ⟨u, hu⟩ ⟨w₀, hw₀⟩ := by
    intro u w₀ hw₀ p
    induction p with
    | nil => exact Or.inr ⟨hw₀, Reachable.refl _⟩
    | @cons u v _ h _ ih =>
      rcases ih hw₀ with ⟨b, hb, hrb⟩ | ⟨hv, hrv⟩
      · exact Or.inl ⟨b, hb, hrb⟩
      · by_cases hux : u = x₀
        · subst hux
          rcases (bondOpenGraph_adj H ω u v).mp h with ⟨hadj, hω⟩
          have hb : (⟨v, hv⟩ : {w : W | w ≠ u}) ∈ openNeighborSubSet H u z.1 := ⟨hadj, hω⟩
          exact Or.inl ⟨⟨v, hv⟩, hb, hrv⟩
        · exact Or.inr ⟨hux,
            ((@hadj_lift ⟨u, hux⟩ ⟨v, hv⟩).mpr h).reachable.trans hrv⟩
  simp only [mem_clusterUnionSet]
  constructor
  · rintro ⟨a, ha, ⟨p⟩⟩
    rcases hwalk_down y.2 p with ⟨b, hb, hrb⟩ | ⟨ha_ne, hra⟩
    · exact ⟨b, Set.mem_union_right _ hb, hrb⟩
    · exact ⟨⟨a, ha_ne⟩, Set.mem_union_left _ ha, hra⟩
  · rintro ⟨b, hb, hrb⟩
    rcases hb with hbA | hbN
    · exact ⟨b.1, hbA, hreach_up hrb⟩
    · rcases hbN with ⟨hadj, hω⟩
      exact ⟨x₀, hx₀,
        ((bondOpenGraph_adj H ω x₀ b.1).mpr ⟨hadj, hω⟩).reachable.trans (hreach_up hrb)⟩

private lemma ncard_clusterUnionSet_eq_succ {W : Type*} [Finite W] (H : SimpleGraph W)
    {x₀ : W} {A : Set W} (hx₀ : x₀ ∈ A) (ω : H.edgeSet → Bool) :
    let z := splitVertexConfig H x₀ ω
    (clusterUnionSet H ω A).ncard =
      (clusterUnionSet (H.induce {w : W | w ≠ x₀}) z.2
        (restSeedSet x₀ A ∪ openNeighborSubSet H x₀ z.1)).ncard + 1 := by
  set H' := H.induce {w : W | w ≠ x₀}
  set z := splitVertexConfig H x₀ ω
  set B := restSeedSet x₀ A ∪ openNeighborSubSet H x₀ z.1
  have himg : Subtype.val '' clusterUnionSet H' z.2 B = clusterUnionSet H ω A \ {x₀} := by
    ext w
    simp only [Set.mem_image, Subtype.exists, Set.mem_ofPred_eq, Set.mem_sdiff,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨u, hne, hu, hwu⟩ ↦
        hwu ▸ ⟨(mem_clusterUnionSet_sub_iff H hx₀ ω ⟨u, hne⟩).mpr hu, hne⟩,
      fun ⟨hw, hne⟩ ↦ ⟨w, hne, (mem_clusterUnionSet_sub_iff H hx₀ ω ⟨w, hne⟩).mp hw, rfl⟩⟩
  have hdiff : (clusterUnionSet H ω A \ {x₀}).ncard = (clusterUnionSet H ω A).ncard - 1 :=
    Set.ncard_sdiff_singleton_of_mem (subset_clusterUnionSet H ω A hx₀)
  have hpos : 1 ≤ (clusterUnionSet H ω A).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨x₀, subset_clusterUnionSet H ω A hx₀⟩
  have himg_ncard :
      (clusterUnionSet H' z.2 B).ncard = (Subtype.val '' clusterUnionSet H' z.2 B).ncard :=
    (Set.ncard_image_of_injective (clusterUnionSet H' z.2 B) Subtype.val_injective).symm
  dsimp only
  change (clusterUnionSet H ω A).ncard = (clusterUnionSet H' z.2 B).ncard + 1
  rw [himg_ncard, himg, hdiff]
  omega

private lemma measureReal_clusterUnionSet_succ_eq_integral {W : Type*} [Finite W]
    (H : SimpleGraph W) (p : unitInterval) {x₀ : W} {A : Set W} (hx₀ : x₀ ∈ A) (m : ℕ) :
    (H.bondMeasure p).real {ω | m + 1 ≤ (clusterUnionSet H ω A).ncard} =
      ∫ ω₀ : H.neighborSet x₀ → Bool,
        ((H.induce {w : W | w ≠ x₀}).bondMeasure p).real
          {ω' | m ≤ (clusterUnionSet (H.induce {w : W | w ≠ x₀}) ω'
            (restSeedSet x₀ A ∪ openNeighborSubSet H x₀ ω₀)).ncard}
        ∂bernoulliHomMeasure (H.neighborSet x₀) p := by
  set H' := H.induce {w : W | w ≠ x₀}
  let E : Set ((H.neighborSet x₀ → Bool) × (H'.edgeSet → Bool)) :=
    {z | m ≤ (clusterUnionSet H' z.2
      (restSeedSet x₀ A ∪ openNeighborSubSet H x₀ z.1)).ncard}
  have hE_meas : MeasurableSet E := (Set.toFinite E).countable.measurableSet
  have hpre : {ω : H.edgeSet → Bool | m + 1 ≤ (clusterUnionSet H ω A).ncard} =
      (splitVertexConfig H x₀) ⁻¹' E := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_preimage, E]
    rw [ncard_clusterUnionSet_eq_succ H hx₀ ω]
    exact Nat.add_le_add_iff_right
  rw [hpre, Measure.real,
    ← Measure.map_apply (measurable_splitVertexConfig H x₀) hE_meas,
    map_splitVertexConfig_bondMeasure H p x₀, Measure.prod_apply hE_meas]
  have hlint : (∫⁻ ω₀ : H.neighborSet x₀ → Bool,
      ((H.induce {w : W | w ≠ x₀}).bondMeasure p) (Prod.mk ω₀ ⁻¹' E)
      ∂bernoulliHomMeasure (H.neighborSet x₀) p) =
      ∫⁻ ω₀ : H.neighborSet x₀ → Bool,
        ENNReal.ofReal ((H'.bondMeasure p).real (Prod.mk ω₀ ⁻¹' E))
        ∂bernoulliHomMeasure (H.neighborSet x₀) p :=
    lintegral_congr fun ω₀ ↦ (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [hlint]
  have hint : Integrable (fun ω₀ : H.neighborSet x₀ → Bool ↦
      (H'.bondMeasure p).real (Prod.mk ω₀ ⁻¹' E))
      (bernoulliHomMeasure (H.neighborSet x₀) p) := Integrable.of_finite
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]
  rfl

private lemma induce_ncard_neighborSet_le {W : Type*} [Finite W] (H : SimpleGraph W) (x₀ : W)
    (y : {w : W | w ≠ x₀}) :
    ((H.induce {w : W | w ≠ x₀}).neighborSet y).ncard ≤ (H.neighborSet y.1).ncard :=
  Set.ncard_le_ncard_of_injOn Subtype.val (fun _ hz ↦ hz)
    (fun _ _ _ _ h ↦ Subtype.ext h) (Set.toFinite _)

private lemma ncard_neighborSet_le_induce_add_one {W : Type*} [Finite W] (H : SimpleGraph W)
    (x₀ : W) (y : {w : W | w ≠ x₀}) :
    (H.neighborSet y.1).ncard ≤
      ((H.induce {w : W | w ≠ x₀}).neighborSet y).ncard + 1 := by
  have hsub : H.neighborSet y.1 ⊆
      insert x₀ (Subtype.val '' (H.induce {w : W | w ≠ x₀}).neighborSet y) := by
    intro w hw
    rw [mem_neighborSet] at hw
    by_cases hwx : w = x₀
    · rw [hwx]; exact Set.mem_insert x₀ _
    · exact Set.mem_insert_of_mem _ ⟨⟨w, hwx⟩, hw, rfl⟩
  calc
    (H.neighborSet y.1).ncard
      ≤ (insert x₀ (Subtype.val '' (H.induce {w : W | w ≠ x₀}).neighborSet y)).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ (Subtype.val '' (H.induce {w : W | w ≠ x₀}).neighborSet y).ncard + 1 :=
        Set.ncard_insert_le _ _
    _ = ((H.induce {w : W | w ≠ x₀}).neighborSet y).ncard + 1 := by
        rw [Set.ncard_image_of_injective _ Subtype.val_injective]

private lemma clusterUnion_upper_aux {Δ m : ℕ} (p : unitInterval) :
    ∀ {W : Type*} [Finite W] (H : SimpleGraph W), (∀ w : W, (H.neighborSet w).ncard ≤ Δ) →
      ∀ A : Set W,
        (H.bondMeasure p).real {ω | m ≤ (clusterUnionSet H ω A).ncard} ≤
          gwProgenyTail (binomial Δ p) m A.ncard := by
  induction m with
  | zero =>
    intro W _ H _ A
    rw [gwProgenyTail_zero]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  | succ m ih =>
    intro W _ H hdeg A
    rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · have hempty : {ω : H.edgeSet → Bool | m + 1 ≤ (clusterUnionSet H ω ∅).ncard} = ∅ := by
        ext ω; simp [clusterUnionSet]
      rw [hempty, measureReal_empty, Set.ncard_empty, gwProgenyTail_succ_zero]
    · classical
      let _ : Fintype (H.neighborSet x₀) := Fintype.ofFinite _
      set H' := H.induce {w : W | w ≠ x₀}
      have hdeg' : ∀ y : {w : W | w ≠ x₀}, (H'.neighborSet y).ncard ≤ Δ :=
        fun y ↦ (induce_ncard_neighborSet_le H x₀ y).trans (hdeg y.1)
      have hA_pos : 1 ≤ A.ncard := (Set.ncard_pos (Set.toFinite A)).mpr ⟨x₀, hx₀⟩
      rw [measureReal_clusterUnionSet_succ_eq_integral H p hx₀ m]
      have hpt : ∀ ω₀ : H.neighborSet x₀ → Bool,
          (H'.bondMeasure p).real {ω' | m ≤ (clusterUnionSet H' ω'
            (restSeedSet x₀ A ∪ openNeighborSubSet H x₀ ω₀)).ncard} ≤
          gwProgenyTail (binomial Δ p) m
            ((A.ncard - 1) +
              (Finset.univ.filter fun z : H.neighborSet x₀ ↦ ω₀ z = true).card) := by
        intro ω₀
        refine (ih H' hdeg' _).trans (monotone_gwProgenyTail (binomial Δ p) m ?_)
        have hfilt_ncard :
            ({z : H.neighborSet x₀ | ω₀ z = true} : Set (H.neighborSet x₀)).ncard =
              (Finset.univ.filter fun z : H.neighborSet x₀ ↦ ω₀ z = true).card := by
          rw [← Set.ncard_coe_finset (Finset.univ.filter fun z : H.neighborSet x₀ ↦ ω₀ z = true)]
          congr 1; ext z; simp
        calc
          (restSeedSet x₀ A ∪ openNeighborSubSet H x₀ ω₀).ncard
            ≤ (restSeedSet x₀ A).ncard + (openNeighborSubSet H x₀ ω₀).ncard :=
              Set.ncard_union_le _ _
          _ ≤ (A.ncard - 1) +
                (Finset.univ.filter fun z : H.neighborSet x₀ ↦ ω₀ z = true).card := by
              rw [ncard_restSeedSet hx₀, ← hfilt_ncard]
              exact Nat.add_le_add_left (ncard_openNeighborSubSet_le H x₀ ω₀) _
      calc
        (∫ ω₀ : H.neighborSet x₀ → Bool,
            (H'.bondMeasure p).real {ω' | m ≤ (clusterUnionSet H' ω'
              (restSeedSet x₀ A ∪ openNeighborSubSet H x₀ ω₀)).ncard}
            ∂bernoulliHomMeasure (H.neighborSet x₀) p)
          ≤ ∫ ω₀ : H.neighborSet x₀ → Bool,
              gwProgenyTail (binomial Δ p) m ((A.ncard - 1) +
                (Finset.univ.filter fun z : H.neighborSet x₀ ↦ ω₀ z = true).card)
              ∂bernoulliHomMeasure (H.neighborSet x₀) p :=
            integral_mono Integrable.of_finite Integrable.of_finite hpt
        _ = ∑' j : ℕ, (binomial (Fintype.card (H.neighborSet x₀)) p).real {j} *
              gwProgenyTail (binomial Δ p) m ((A.ncard - 1) + j) :=
            integral_card_true_bernoulliHomMeasure p
              (fun j ↦ gwProgenyTail (binomial Δ p) m ((A.ncard - 1) + j))
        _ ≤ ∑' j : ℕ, (binomial Δ p).real {j} *
              gwProgenyTail (binomial Δ p) m ((A.ncard - 1) + j) := by
            refine tsum_binomial_mul_mono
              (fun j₁ j₂ hj ↦ monotone_gwProgenyTail (binomial Δ p) m (by omega)) ?_
            rw [Set.fintypeCard_eq_ncard]
            exact hdeg x₀
        _ = gwProgenyTail (binomial Δ p) (m + 1) A.ncard := by
            conv_rhs => rw [← Nat.sub_add_cancel hA_pos, gwProgenyTail_succ_succ]

/-- **Maximum-degree open-cluster upper bound**: on any finite simple graph `G` with maximum
degree at most `Δ`, the probability that the open cluster of `v` has at least `m` vertices is
bounded above by `gwProgenyTail (binomial Δ p) m 1`. -/
theorem bondMeasure_real_ncard_bondCluster_ge_le_gwProgenyTail {V : Type*} [Finite V]
    (G : SimpleGraph V) [G.LocallyFinite] {Δ : ℕ} (hdeg : ∀ x : V, G.degree x ≤ Δ)
    (p : unitInterval) (v : V) (m : ℕ) :
    (G.bondMeasure p).real {ω | m ≤ (G.bondCluster ω v).ncard} ≤
      gwProgenyTail (binomial Δ p) m 1 := by
  have h := clusterUnion_upper_aux p G (fun w ↦ (G.ncard_neighborSet w).trans_le (hdeg w)) {v}
    (m := m)
  simpa only [ncard_clusterUnionSet_singleton, Set.ncard_singleton] using h

private lemma clusterUnion_lower_aux {d' m : ℕ} (q : unitInterval) :
    ∀ {W : Type*} [Finite W] (H : SimpleGraph W), (∀ w : W, d' + m ≤ (H.neighborSet w).ncard) →
      ∀ A : Set W,
        gwProgenyTail (binomial d' q) m A.ncard ≤
          (H.bondMeasure q).real {ω | m ≤ (clusterUnionSet H ω A).ncard} := by
  induction m with
  | zero =>
    intro W _ H _ A
    have huniv : {ω : H.edgeSet → Bool | 0 ≤ (clusterUnionSet H ω A).ncard} = Set.univ := by
      ext ω; simp
    rw [gwProgenyTail_zero, huniv, probReal_univ]
  | succ m ih =>
    intro W _ H hdeg A
    rcases le_or_gt (m + 1) A.ncard with hbig | hsmall
    · have huniv :
          {ω : H.edgeSet → Bool | m + 1 ≤ (clusterUnionSet H ω A).ncard} = Set.univ := by
        ext ω
        simp only [Set.mem_ofPred_eq, mem_univ, iff_true]
        exact hbig.trans (Set.ncard_le_ncard (subset_clusterUnionSet H ω A) (Set.toFinite _))
      rw [huniv, probReal_univ]
      exact (gwProgenyTail_mem_Icc (binomial d' q) (m + 1) A.ncard).2
    · rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
      · rw [Set.ncard_empty, gwProgenyTail_succ_zero]
        exact measureReal_nonneg
      · classical
        let _ : Fintype W := Fintype.ofFinite W
        let _ : Fintype (H.neighborSet x₀) := Fintype.ofFinite _
        set H' := H.induce {w : W | w ≠ x₀}
        have hdeg' : ∀ y : {w : W | w ≠ x₀}, d' + m ≤ (H'.neighborSet y).ncard := fun y ↦ by
          have h1 := hdeg y.1
          have h2 : (H.neighborSet y.1).ncard ≤ (H'.neighborSet y).ncard + 1 :=
            ncard_neighborSet_le_induce_add_one H x₀ y
          omega
        have hA_pos : 1 ≤ A.ncard := (Set.ncard_pos (Set.toFinite A)).mpr ⟨x₀, hx₀⟩
        let A_fin : Finset W := (Set.toFinite A).toFinset
        have hA_fin_card : A_fin.card = A.ncard :=
          (Set.ncard_eq_toFinset_card A (Set.toFinite A)).symm
        have hx₀_fin : x₀ ∈ A_fin := (Set.Finite.mem_toFinset _).mpr hx₀
        let T : Finset (H.neighborSet x₀) := Finset.univ.filter fun z ↦ z.1 ∉ A
        let T_in : Finset (H.neighborSet x₀) := Finset.univ.filter fun z ↦ z.1 ∈ A
        have hT_in_le : T_in.card ≤ A.ncard - 1 := by
          rw [← hA_fin_card, ← Finset.card_erase_of_mem hx₀_fin]
          refine Finset.card_le_card_of_injOn (fun z ↦ z.1)
            (fun z hz ↦ Finset.mem_erase.mpr
              ⟨H.ne_of_adj z.2.symm, (Set.Finite.mem_toFinset _).mpr (Finset.mem_filter.mp hz).2⟩)
            (fun z₁ _ z₂ _ h ↦ by ext1; exact h)
        have hT_sum : T.card + T_in.card = (H.neighborSet x₀).ncard := by
          rw [← Set.fintypeCard_eq_ncard, ← Finset.card_univ]
          have hs := (Finset.univ : Finset (H.neighborSet x₀)).card_filter_add_card_filter_not
            (fun z ↦ z.1 ∉ A)
          simpa [T, T_in] using hs
        have hT_ge : d' ≤ T.card := by
          have hdeg_x₀ := hdeg x₀
          omega
        rw [measureReal_clusterUnionSet_succ_eq_integral H q hx₀ m]
        have hpt : ∀ ω₀ : H.neighborSet x₀ → Bool,
            gwProgenyTail (binomial d' q) m
              ((A.ncard - 1) + (T.filter fun z ↦ ω₀ z = true).card) ≤
            (H'.bondMeasure q).real {ω' | m ≤ (clusterUnionSet H' ω'
              (restSeedSet x₀ A ∪ openNeighborSubSet H x₀ ω₀)).ncard} := by
          intro ω₀
          let extOpen : Finset {w : W | w ≠ x₀} :=
            (T.filter fun z ↦ ω₀ z = true).map
              ⟨fun z : H.neighborSet x₀ ↦ ⟨z.1, (H.ne_of_adj z.2).symm⟩,
                fun _ _ h ↦ Subtype.ext (congrArg (fun y : {w : W | w ≠ x₀} ↦ y.1) h)⟩
          have hdisj : Disjoint (restSeedSet x₀ A) (extOpen : Set {w : W | w ≠ x₀}) :=
            Set.disjoint_left.mpr fun y hy1 hy2 ↦ by
              rcases Finset.mem_map.mp hy2 with ⟨z, hz, rfl⟩
              exact (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2 hy1
          have hext_sub : (extOpen : Set {w : W | w ≠ x₀}) ⊆ openNeighborSubSet H x₀ ω₀ := by
            intro y hy
            rcases Finset.mem_map.mp hy with ⟨z, hz, rfl⟩
            exact ⟨z.2, (Finset.mem_filter.mp hz).2⟩
          have hcard_le : (A.ncard - 1) + (T.filter fun z ↦ ω₀ z = true).card ≤
              (restSeedSet x₀ A ∪ openNeighborSubSet H x₀ ω₀).ncard := by
            calc
              (A.ncard - 1) + (T.filter fun z ↦ ω₀ z = true).card
                = (restSeedSet x₀ A).ncard + (extOpen : Set {w : W | w ≠ x₀}).ncard := by
                    rw [ncard_restSeedSet hx₀, Set.ncard_coe_finset, Finset.card_map]
              _ = (restSeedSet x₀ A ∪ (extOpen : Set {w : W | w ≠ x₀})).ncard :=
                    (Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)).symm
              _ ≤ (restSeedSet x₀ A ∪ openNeighborSubSet H x₀ ω₀).ncard :=
                    Set.ncard_le_ncard (Set.union_subset_union_right _ hext_sub) (Set.toFinite _)
          exact (monotone_gwProgenyTail (binomial d' q) m hcard_le).trans (ih H' hdeg' _)
        calc
          gwProgenyTail (binomial d' q) (m + 1) A.ncard
            = ∑' j : ℕ, (binomial d' q).real {j} *
                gwProgenyTail (binomial d' q) m ((A.ncard - 1) + j) := by
                conv_lhs => rw [← Nat.sub_add_cancel hA_pos, gwProgenyTail_succ_succ]
          _ ≤ ∑' j : ℕ, (binomial T.card q).real {j} *
                gwProgenyTail (binomial d' q) m ((A.ncard - 1) + j) :=
              tsum_binomial_mul_mono
                (fun j₁ j₂ hj ↦ monotone_gwProgenyTail (binomial d' q) m (by omega)) hT_ge
          _ = ∫ ω₀ : H.neighborSet x₀ → Bool,
                gwProgenyTail (binomial d' q) m
                  ((A.ncard - 1) + (T.filter fun z ↦ ω₀ z = true).card)
                ∂bernoulliHomMeasure (H.neighborSet x₀) q :=
              (integral_filter_card_true_bernoulliHomMeasure q T
                (fun j ↦ gwProgenyTail (binomial d' q) m ((A.ncard - 1) + j))).symm
          _ ≤ ∫ ω₀ : H.neighborSet x₀ → Bool,
                (H'.bondMeasure q).real {ω' | m ≤ (clusterUnionSet H' ω'
                  (restSeedSet x₀ A ∪ openNeighborSubSet H x₀ ω₀)).ncard}
                ∂bernoulliHomMeasure (H.neighborSet x₀) q :=
              integral_mono Integrable.of_finite Integrable.of_finite hpt

/-- **Minimum-degree open-cluster progeny-tail lower bound**: on any finite simple graph `G` with
minimum degree at least `d` and any `k ≤ d`, the probability that the open cluster of `v` has at
least `k` vertices is bounded below by `gwProgenyTail (binomial (d - k) q) k 1`. -/
theorem gwProgenyTail_le_bondMeasure_real_ncard_bondCluster_ge {V : Type*} [Finite V]
    (G : SimpleGraph V) [G.LocallyFinite] {d k : ℕ} (hdeg : ∀ x : V, d ≤ G.degree x)
    (hk : k ≤ d) (q : unitInterval) (v : V) :
    gwProgenyTail (binomial (d - k) q) k 1 ≤
      (G.bondMeasure q).real {ω | k ≤ (G.bondCluster ω v).ncard} := by
  have h := clusterUnion_lower_aux (d' := d - k) (m := k) q G
    (fun w ↦ by have := (G.ncard_neighborSet w).symm ▸ hdeg w; omega) {v}
  simpa only [ncard_clusterUnionSet_singleton, Set.ncard_singleton] using h

/-- **Minimum-degree binomial survival lower bound**: on any finite simple graph `G` with minimum
degree at least `d` and any `k ≤ d`, the probability that the open cluster of `v` has at least `k`
vertices is bounded below by `gwSurvivalProb (binomial (d - k) q)`. -/
theorem gwSurvivalProb_binomial_le_bondMeasure_real_ncard_bondCluster_ge {V : Type*} [Finite V]
    (G : SimpleGraph V) [G.LocallyFinite] {d k : ℕ} (hdeg : ∀ x : V, d ≤ G.degree x)
    (hk : k ≤ d) (q : unitInterval) (v : V) :
    gwSurvivalProb (binomial (d - k) q) ≤
      (G.bondMeasure q).real {ω | k ≤ (G.bondCluster ω v).ncard} :=
  (gwSurvivalProb_le_gwProgenyTail (binomial (d - k) q) k).trans
    (gwProgenyTail_le_bondMeasure_real_ncard_bondCluster_ge G hdeg hk q v)

/-- **Minimum-degree Poisson survival lower bound**: on any finite simple graph `G` with minimum
degree at least `d` and any `k ≤ d`, the probability that the open cluster of `v` has at least `k`
vertices is bounded below by
`gwSurvivalProb (poissonMeasure (((d - k : ℕ) : ℝ) * q).toNNReal)`. -/
theorem gwSurvivalProb_poissonMeasure_le_bondMeasure_real_ncard_bondCluster_ge {V : Type*}
    [Finite V] (G : SimpleGraph V) [G.LocallyFinite] {d k : ℕ} (hdeg : ∀ x : V, d ≤ G.degree x)
    (hk : k ≤ d) (q : unitInterval) (v : V) :
    gwSurvivalProb (poissonMeasure (((d - k : ℕ) : ℝ) * (q : ℝ)).toNNReal) ≤
      (G.bondMeasure q).real {ω | k ≤ (G.bondCluster ω v).ncard} :=
  (gwSurvivalProb_poissonMeasure_le_binomial (d - k) q).trans
    (gwSurvivalProb_binomial_le_bondMeasure_real_ncard_bondCluster_ge G hdeg hk q v)

end ClusterDomination

/-! ### 2. Bounded-differences McDiarmid concentration for small-cluster vertex counts -/

section SmallClusterMcDiarmid

open ProbabilityTheory

/-- Number of vertices `v : V` whose open bond cluster in configuration `ω` has cardinality at
most `k`, cast to `ℝ`. -/
def smallClusterVertCount {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (ω : G.edgeSet → Bool) : ℝ :=
  ((Finset.univ.filter fun v : V ↦ (G.bondCluster ω v).ncard ≤ k).card : ℝ)

/-- Definitional expansion of `smallClusterVertCount`. -/
theorem smallClusterVertCount_def {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.smallClusterVertCount k =
      fun ω ↦ ((Finset.univ.filter fun v : V ↦ (G.bondCluster ω v).ncard ≤ k).card : ℝ) := by
  rfl

/-- Pointwise evaluation formula for `smallClusterVertCount`. -/
@[simp, grind =]
theorem smallClusterVertCount_apply {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (ω : G.edgeSet → Bool) :
    G.smallClusterVertCount k ω =
      ((Finset.univ.filter fun v : V ↦ (G.bondCluster ω v).ncard ≤ k).card : ℝ) := by
  rfl

/-- On a finite graph, `G.smallClusterVertCount k` is measurable on edge configurations. -/
theorem measurable_smallClusterVertCount {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    Measurable (G.smallClusterVertCount k) := by
  let _ : Finite G.edgeSet := Subtype.finite
  rw [measurableSpace_pi_bool_eq_top]
  exact measurable_from_top

/-- Expectation formula for `smallClusterVertCount`: the expected number of vertices in clusters
of size at most `k` equals the sum of individual small-cluster probabilities. -/
theorem integral_smallClusterVertCount {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (p : unitInterval) :
    (∫ ω, G.smallClusterVertCount k ω ∂G.bondMeasure p) =
      ∑ v : V, (G.bondMeasure p).real {ω | (G.bondCluster ω v).ncard ≤ k} := by
  classical
  have hrew : (fun ω : G.edgeSet → Bool ↦ G.smallClusterVertCount k ω) =
      fun ω ↦ ∑ v : V,
        ({ω' : G.edgeSet → Bool | (G.bondCluster ω' v).ncard ≤ k} : Set _).indicator 1 ω := by
    ext ω
    rw [smallClusterVertCount_apply, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : (G.bondCluster ω v).ncard ≤ k <;> simp [hv]
  rw [hrew, integral_finsetSum _ fun v _ ↦ Integrable.of_finite]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hmeas : MeasurableSet {ω' : G.edgeSet → Bool | (G.bondCluster ω' v).ncard ≤ k} :=
    (Set.toFinite _).countable.measurableSet
  rw [integral_indicator_one hmeas]

/-- Complement expectation formula: `E[N_{≤ k}(G)] = |V| - ∑_v P(|C(v)| > k)`. -/
theorem integral_smallClusterVertCount_eq_card_sub_sum {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (p : unitInterval) :
    (∫ ω, G.smallClusterVertCount k ω ∂G.bondMeasure p) =
      (Fintype.card V : ℝ) -
        ∑ v : V, (G.bondMeasure p).real {ω | k < (G.bondCluster ω v).ncard} := by
  rw [integral_smallClusterVertCount]
  have hterm : ∀ v : V, (G.bondMeasure p).real {ω | (G.bondCluster ω v).ncard ≤ k} =
      1 - (G.bondMeasure p).real {ω | k < (G.bondCluster ω v).ncard} := fun v ↦ by
    have hcompl : {ω : G.edgeSet → Bool | k < (G.bondCluster ω v).ncard} =
        ({ω : G.edgeSet → Bool | (G.bondCluster ω v).ncard ≤ k})ᶜ := by
      ext ω; simp [not_le]
    rw [hcompl, measureReal_compl ((Set.toFinite _).countable.measurableSet), probReal_univ]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]

private lemma reachable_edge_endpoint_of_not_reachable {V : Type*} (G : SimpleGraph V)
    {ω₀ ω₁ : G.edgeSet → Bool} {e : G.edgeSet} (hagree : ∀ j, j ≠ e → ω₀ j = ω₁ j)
    {u w : V} (he : e.1 = s(u, w)) :
    ∀ {v y : V}, (G.bondOpenGraph ω₁).Walk v y → ¬ (G.bondOpenGraph ω₀).Reachable v y →
      (G.bondOpenGraph ω₀).Reachable u v ∨ (G.bondOpenGraph ω₀).Reachable w v := by
  intro v y p hnot
  induction p with
  | nil => exact (hnot (Reachable.refl _)).elim
  | @cons v v' y hadj _ ih =>
    by_cases hadj₀ : (G.bondOpenGraph ω₀).Adj v v'
    · have hnot' : ¬ (G.bondOpenGraph ω₀).Reachable v' y :=
        fun hrv ↦ hnot (hadj₀.reachable.trans hrv)
      rcases ih hnot' with hru | hrw
      · exact Or.inl (hru.trans hadj₀.symm.reachable)
      · exact Or.inr (hrw.trans hadj₀.symm.reachable)
    · rcases (bondOpenGraph_adj G ω₁ v v').mp hadj with ⟨hG, hω₁⟩
      have hω₀ : ω₀ ⟨s(v, v'), G.mem_edgeSet.mpr hG⟩ ≠ true :=
        fun htrue ↦ hadj₀ ((bondOpenGraph_adj G ω₀ v v').mpr ⟨hG, htrue⟩)
      have heq : (⟨s(v, v'), G.mem_edgeSet.mpr hG⟩ : G.edgeSet) = e := by
        by_contra hne
        exact hω₀ ((hagree _ hne).trans hω₁)
      have hsym : s(v, v') = s(u, w) := (congrArg Subtype.val heq).trans he
      rcases Sym2.eq_iff.mp hsym with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Or.inl (Reachable.refl _)
      · exact Or.inr (Reachable.refl _)

private lemma smallClusterVertCount_mono_diff_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) {e : G.edgeSet} {ω₀ ω₁ : G.edgeSet → Bool}
    (hagree : ∀ j, j ≠ e → ω₀ j = ω₁ j) (h0 : ω₀ e = false) (h1 : ω₁ e = true) :
    |G.smallClusterVertCount k ω₀ - G.smallClusterVertCount k ω₁| ≤ 2 * (k : ℝ) := by
  classical
  have hle : ω₀ ≤ ω₁ := fun j ↦ by
    by_cases hj : j = e
    · subst hj; rw [h0, h1]; exact Bool.false_le true
    · rw [hagree j hj]
  let S₀ : Finset V := Finset.univ.filter fun v : V ↦ (G.bondCluster ω₀ v).ncard ≤ k
  let S₁ : Finset V := Finset.univ.filter fun v : V ↦ (G.bondCluster ω₁ v).ncard ≤ k
  have hsub : S₁ ⊆ S₀ := fun v hv ↦ by
    simp only [S₀, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact (Set.ncard_le_ncard (G.bondCluster_mono v hle) (Set.toFinite _)).trans hv
  have hdiff_eq : G.smallClusterVertCount k ω₀ - G.smallClusterVertCount k ω₁ =
      ((S₀ \ S₁).card : ℝ) := by
    rw [smallClusterVertCount_apply, smallClusterVertCount_apply,
      ← Nat.cast_sub (Finset.card_le_card hsub), Finset.card_sdiff_of_subset hsub]
  rw [hdiff_eq, abs_of_nonneg (Nat.cast_nonneg _)]
  rcases e with ⟨q, hq⟩
  induction q using Sym2.ind with
  | _ u w =>
    let Au : Finset V := S₀.filter fun v ↦ v ∈ G.bondCluster ω₀ u
    let Aw : Finset V := S₀.filter fun v ↦ v ∈ G.bondCluster ω₀ w
    have hcov : S₀ \ S₁ ⊆ Au ∪ Aw := fun v hv ↦ by
      rcases Finset.mem_sdiff.mp hv with ⟨hv0, hv1⟩
      have hv0_le : (G.bondCluster ω₀ v).ncard ≤ k := (Finset.mem_filter.mp hv0).2
      have hv1_lt : k < (G.bondCluster ω₁ v).ncard := by
        simpa only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, not_le] using hv1
      have hnot_sub : ¬ G.bondCluster ω₁ v ⊆ G.bondCluster ω₀ v := fun hsub_cl ↦
        absurd ((hv1_lt.trans_le (Set.ncard_le_ncard hsub_cl (Set.toFinite _))).trans_le hv0_le)
          (lt_irrefl k)
      rcases Set.not_subset.mp hnot_sub with ⟨y, hy1, hy0⟩
      rw [G.mem_bondCluster] at hy1 hy0
      rcases hy1 with ⟨p⟩
      rcases reachable_edge_endpoint_of_not_reachable G hagree (u := u) (w := w) rfl p hy0 with
        hru | hrw
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hv0, (G.mem_bondCluster _ _ _).mpr hru⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hv0, (G.mem_bondCluster _ _ _).mpr hrw⟩)
    have hAu_le : Au.card ≤ k := by
      rcases Au.eq_empty_or_nonempty with hempty | ⟨v₀, hv₀⟩
      · simp [hempty]
      · rcases Finset.mem_filter.mp hv₀ with ⟨hv₀S, hv₀C⟩
        have hv₀_le : (G.bondCluster ω₀ v₀).ncard ≤ k := (Finset.mem_filter.mp hv₀S).2
        have hAu_sub : (Au : Set V) ⊆ G.bondCluster ω₀ v₀ := fun v hv ↦ by
          have hvC : v ∈ G.bondCluster ω₀ u := (Finset.mem_filter.mp hv).2
          rw [G.mem_bondCluster] at hv₀C hvC ⊢
          exact hv₀C.symm.trans hvC
        calc
          Au.card = (Au : Set V).ncard := (Set.ncard_coe_finset Au).symm
          _ ≤ (G.bondCluster ω₀ v₀).ncard := Set.ncard_le_ncard hAu_sub (Set.toFinite _)
          _ ≤ k := hv₀_le
    have hAw_le : Aw.card ≤ k := by
      rcases Aw.eq_empty_or_nonempty with hempty | ⟨v₀, hv₀⟩
      · simp [hempty]
      · rcases Finset.mem_filter.mp hv₀ with ⟨hv₀S, hv₀C⟩
        have hv₀_le : (G.bondCluster ω₀ v₀).ncard ≤ k := (Finset.mem_filter.mp hv₀S).2
        have hAw_sub : (Aw : Set V) ⊆ G.bondCluster ω₀ v₀ := fun v hv ↦ by
          have hvC : v ∈ G.bondCluster ω₀ w := (Finset.mem_filter.mp hv).2
          rw [G.mem_bondCluster] at hv₀C hvC ⊢
          exact hv₀C.symm.trans hvC
        calc
          Aw.card = (Aw : Set V).ncard := (Set.ncard_coe_finset Aw).symm
          _ ≤ (G.bondCluster ω₀ v₀).ncard := Set.ncard_le_ncard hAw_sub (Set.toFinite _)
          _ ≤ k := hv₀_le
    have hcard_le : (S₀ \ S₁).card ≤ 2 * k := by
      calc
        (S₀ \ S₁).card ≤ (Au ∪ Aw).card := Finset.card_le_card hcov
        _ ≤ Au.card + Aw.card := Finset.card_union_le Au Aw
        _ ≤ k + k := add_le_add hAu_le hAw_le
        _ = 2 * k := (two_mul k).symm
    exact_mod_cast hcard_le

/-- **Bounded differences for small-cluster vertex counts**: flipping any single edge changes
`G.smallClusterVertCount k` by at most `2 * k`. -/
theorem hasBoundedDifferences_smallClusterVertCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) :
    HasBoundedDifferences (G.smallClusterVertCount k) (fun _ : G.edgeSet ↦ 2 * (k : ℝ)) := by
  rw [hasBoundedDifferences_iff]
  intro e ω ω' hagree
  cases h0 : ω e <;> cases h1 : ω' e
  · have heq : ω = ω' := funext fun j ↦ by
      by_cases hj : j = e
      · subst hj; rw [h0, h1]
      · exact hagree j hj
    rw [heq, sub_self, abs_zero]
    positivity
  · exact smallClusterVertCount_mono_diff_le G k hagree h0 h1
  · rw [abs_sub_comm]
    exact smallClusterVertCount_mono_diff_le G k (fun j hj ↦ (hagree j hj).symm) h1 h0
  · have heq : ω = ω' := funext fun j ↦ by
      by_cases hj : j = e
      · subst hj; rw [h0, h1]
      · exact hagree j hj
    rw [heq, sub_self, abs_zero]
    positivity

private lemma bondMeasure_eq_pi {V : Type*} (G : SimpleGraph V) (p : unitInterval)
    [Fintype G.edgeSet] :
    G.bondMeasure p = Measure.pi (fun _ : G.edgeSet ↦ bernoulliMeasure true false p) := by
  rw [bondMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_eq_pi]

private lemma exp_neg_two_div_sum_eq {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (ε : ℝ) [Fintype G.edgeSet] :
    -2 * ε ^ 2 / ∑ _ : G.edgeSet, (2 * (k : ℝ)) ^ 2 =
      -ε ^ 2 / (2 * (G.edgeSet.ncard : ℝ) * (k : ℝ) ^ 2) := by
  have hcard : (Fintype.card G.edgeSet : ℝ) = (G.edgeSet.ncard : ℝ) := by
    congr 1
    rw [← Set.ncard_coe G.edgeSet, Set.ncard_univ, Nat.card_eq_fintype_card]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have hl : -2 * ε ^ 2 = 2 * (-ε ^ 2) := by ring
  have hr : (G.edgeSet.ncard : ℝ) * (2 * (k : ℝ)) ^ 2 =
      2 * (2 * (G.edgeSet.ncard : ℝ) * (k : ℝ) ^ 2) := by ring
  rw [hl, hr, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- **One-sided lower McDiarmid tail for small-cluster vertex counts**: for any `ε ≥ 0`,
`P(N_{≤ k}(G) ≤ E[N_{≤ k}(G)] - ε) ≤ exp(-ε^2 / (2 * |E(G)| * k^2))`. -/
theorem bondMeasure_real_smallClusterVertCount_le_sub_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (p : unitInterval) {ε : ℝ} (hε : 0 ≤ ε) :
    (G.bondMeasure p).real
        {ω | G.smallClusterVertCount k ω ≤
          (∫ ω', G.smallClusterVertCount k ω' ∂G.bondMeasure p) - ε} ≤
      Real.exp (-ε ^ 2 / (2 * (G.edgeSet.ncard : ℝ) * (k : ℝ) ^ 2)) := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  have hpi : G.bondMeasure p = Measure.pi (fun _ : G.edgeSet ↦ bernoulliMeasure true false p) :=
    bondMeasure_eq_pi G p
  have hset : {ω | G.smallClusterVertCount k ω ≤
      (∫ ω', G.smallClusterVertCount k ω' ∂G.bondMeasure p) - ε} =
      {ω | G.smallClusterVertCount k ω -
        (∫ ω', G.smallClusterVertCount k ω' ∂G.bondMeasure p) ≤ -ε} := by
    ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [hset, hpi]
  have hbd := (G.hasBoundedDifferences_smallClusterVertCount k).measureReal_sub_integral_le_neg_le
    (fun _ : G.edgeSet ↦ bernoulliMeasure true false p)
    (G.measurable_smallClusterVertCount k) hε
  rwa [exp_neg_two_div_sum_eq G k ε] at hbd

/-- **Two-sided McDiarmid tail for small-cluster vertex counts**: for any `ε ≥ 0`,
`P(|N_{≤ k}(G) - E[N_{≤ k}(G)]| ≥ ε) ≤ 2 * exp(-ε^2 / (2 * |E(G)| * k^2))`. -/
theorem bondMeasure_real_abs_smallClusterVertCount_sub_integral_ge_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (p : unitInterval) {ε : ℝ} (hε : 0 ≤ ε) :
    (G.bondMeasure p).real
        {ω | ε ≤ |G.smallClusterVertCount k ω -
          ∫ ω', G.smallClusterVertCount k ω' ∂G.bondMeasure p|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * (G.edgeSet.ncard : ℝ) * (k : ℝ) ^ 2)) := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  have hpi : G.bondMeasure p = Measure.pi (fun _ : G.edgeSet ↦ bernoulliMeasure true false p) :=
    bondMeasure_eq_pi G p
  rw [hpi]
  have hbd := (G.hasBoundedDifferences_smallClusterVertCount k).measureReal_abs_sub_integral_ge_le
    (fun _ : G.edgeSet ↦ bernoulliMeasure true false p)
    (G.measurable_smallClusterVertCount k) hε
  rwa [exp_neg_two_div_sum_eq G k ε] at hbd

end SmallClusterMcDiarmid

/-! ### 3. Lipschitz sharpness witnesses on K_2 -/

section ClusterDominationWitnesses

open ProbabilityTheory

/-- On `K_2`, under the all-closed bond configuration `ω ≡ false`, both vertices have isolated
clusters of size `1 ≤ 1`, so `smallClusterVertCount 1 = 2`. -/
theorem smallClusterVertCount_completeGraph_fin_two_false :
    (⊤ : SimpleGraph (Fin 2)).smallClusterVertCount 1 (fun _ ↦ false) = 2 := by
  have hcl : ∀ v : Fin 2, (⊤ : SimpleGraph (Fin 2)).bondCluster (fun _ ↦ false) v = {v} := by
    intro v
    ext u
    rw [mem_bondCluster, bondOpenGraph_false]
    constructor
    · rintro ⟨p⟩
      induction p with
      | nil => rfl
      | cons h _ _ => exact absurd h (by simp)
    · rintro rfl; exact Reachable.refl _
  rw [smallClusterVertCount_apply]
  have hfilt : (Finset.univ.filter fun v : Fin 2 ↦
      ((⊤ : SimpleGraph (Fin 2)).bondCluster (fun _ ↦ false) v).ncard ≤ 1) = Finset.univ := by
    ext v; simp [hcl v]
  rw [hfilt, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- On `K_2`, under the all-open bond configuration `ω ≡ true`, the single connected component has
cardinality `2 > 1`, so `smallClusterVertCount 1 = 0`. -/
theorem smallClusterVertCount_completeGraph_fin_two_true :
    (⊤ : SimpleGraph (Fin 2)).smallClusterVertCount 1 (fun _ ↦ true) = 0 := by
  have hcl : ∀ v : Fin 2,
      (⊤ : SimpleGraph (Fin 2)).bondCluster (fun _ ↦ true) v = Set.univ := by
    intro v
    ext u
    rw [mem_bondCluster, bondOpenGraph_true]
    simp only [Set.mem_univ, iff_true]
    by_cases huv : v = u
    · subst huv; exact Reachable.refl v
    · exact Adj.reachable (by simp [huv])
  rw [smallClusterVertCount_apply]
  have hfilt : (Finset.univ.filter fun v : Fin 2 ↦
      ((⊤ : SimpleGraph (Fin 2)).bondCluster (fun _ ↦ true) v).ncard ≤ 1) = ∅ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_le]
    rw [hcl v, Set.ncard_univ, Nat.card_fin]
    norm_num
  rw [hfilt, Finset.card_empty, Nat.cast_zero]

/-- Sharpness of the `2 * k` bounded-differences constant at `k = 1` on `K_2`:
`(⊤ : SimpleGraph (Fin 2)).smallClusterVertCount 1` does not satisfy `HasBoundedDifferences` with
any uniform constant `c < 2`. -/
theorem not_hasBoundedDifferences_smallClusterVertCount_completeGraph_fin_two {c : ℝ}
    (hc : c < 2) :
    ¬ HasBoundedDifferences ((⊤ : SimpleGraph (Fin 2)).smallClusterVertCount 1) (fun _ ↦ c) := by
  intro hbd
  rw [hasBoundedDifferences_iff] at hbd
  let e₀ : (⊤ : SimpleGraph (Fin 2)).edgeSet := ⟨s((0 : Fin 2), (1 : Fin 2)), by simp⟩
  have h := hbd e₀ (fun _ ↦ false) (fun _ ↦ true) fun j hj ↦ by
    exfalso
    apply hj
    rcases j with ⟨q, hq⟩
    induction q using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by simpa using hq
      fin_cases u <;> fin_cases v
      · simp at huv
      · ext1; rfl
      · ext1; exact Sym2.eq_swap
      · simp at huv
  rw [smallClusterVertCount_completeGraph_fin_two_false,
    smallClusterVertCount_completeGraph_fin_two_true] at h
  norm_num at h
  linarith

end ClusterDominationWitnesses

end SimpleGraph
