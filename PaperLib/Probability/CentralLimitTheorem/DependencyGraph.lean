module

public import PaperLib.Probability.CentralLimitTheorem.JointCumulant
public import PaperLib.Probability.CentralLimitTheorem.MarcinkiewiczCumulant
public import PaperLib.Probability.Independence.DependencyGraph
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import PaperLib.Probability.Moments.MultivariateCumulant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance

/-!
# Dependency-Graph Central Limit Theorem via Cumulants (Janson 1988)

This module formalizes Janson's dependency-graph cumulant method and central limit theorem
(Janson, *Ann. Probab.* **16** (1988), 305–312, Lemma and Theorem 2):

1. **Dependency-graph cumulant bounds**: joint cumulants vanish on tuples whose dependency-induced
   graph (`ProbabilityTheory.dependencyInducedGraph`) is disconnected, yielding a connected-tuple
   bound `ProbabilityTheory.card_filter_dependencyInducedGraph_connected_le` and Janson's diagonal
   cumulant bound `ProbabilityTheory.abs_diagCumulant_sum_le_of_isStrongDependencyGraph`.
2. **Janson's dependency-graph CLT (Theorem 2)**: for sums $W_i = \sum_{v \in V_i} Y_{i,v}$ along a
   strong dependency graph $G_i$ with $|Y_{i,v}| \le A_i$ a.e. and effective maximum degree
   $M_i$, if $(N_i / M_i)^{1/m} M_i A_i / \sigma_i \to 0$ for some $m \ge 1$, then
   $(W_i - \mathbb{E}[W_i]) / \sigma_i \xrightarrow{d} \mathcal{N}(0, 1)$ with convergence of all
   moments (both exact and upper-bound forms).
3. **Examples**: an explicit i.i.d. Rademacher sum satisfying the theorem (with `m = 3`) and a
   Rademacher example illustrating sharpness when the degree/variance ratio fails to vanish.

## Main declarations

* `ProbabilityTheory.bellCumulantConst`, `ProbabilityTheory.bellCumulantConst_def`,
  `ProbabilityTheory.bellCumulantConst_pos`
* `ProbabilityTheory.dependencyInducedGraph`, `ProbabilityTheory.dependencyInducedGraph_def`,
  `ProbabilityTheory.dependencyInducedGraph_adj`
* `ProbabilityTheory.dependencyMaxDegree`, `ProbabilityTheory.dependencyMaxDegree_def`,
  `ProbabilityTheory.one_le_dependencyMaxDegree`,
  `ProbabilityTheory.degree_le_dependencyMaxDegree`,
  `ProbabilityTheory.dependencyMaxDegree_le_card`
* `ProbabilityTheory.IsStrongDependencyGraph.jointCumulant_eq_zero_of_not_connected`,
  `ProbabilityTheory.card_filter_dependencyInducedGraph_connected_le`,
  `ProbabilityTheory.abs_diagCumulant_sum_le_of_isStrongDependencyGraph`
* `ProbabilityTheory.tendsto_integral_pow_gaussianReal_of_isStrongDependencyGraph_le`,
  `ProbabilityTheory.tendstoInDistribution_gaussianReal_of_isStrongDependencyGraph_le`,
  `ProbabilityTheory.tendsto_integral_pow_gaussianReal_of_isStrongDependencyGraph`,
  `ProbabilityTheory.tendstoInDistribution_gaussianReal_of_isStrongDependencyGraph`
* `ProbabilityTheory.exists_tendstoInDistribution_bernoulli_dependencyGraph_witness`,
  `ProbabilityTheory.exists_not_tendstoInDistribution_cubic_rademacher_witness`
-/

public section

open Filter MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology

namespace ProbabilityTheory

/-! ### 1. Dependency-Induced Graphs and Cumulant Bounds -/

section CumulantBounds

/-- Combinatorial constant bounding the order-`r` cumulant sum over connected tuples in Janson's
dependency-graph inequality. -/
noncomputable def bellCumulantConst (r : ℕ) : ℝ :=
  (r : ℝ) ^ (2 * r) * (2 : ℝ) ^ (r - 1) *
    ∑ Q : Finpartition (Finset.univ : Finset (Fin r)), ((Q.parts.card - 1).factorial : ℝ)

/-- Unfolding equation for `ProbabilityTheory.bellCumulantConst`. -/
theorem bellCumulantConst_def (r : ℕ) :
    bellCumulantConst r =
      (r : ℝ) ^ (2 * r) * (2 : ℝ) ^ (r - 1) *
        ∑ Q : Finpartition (Finset.univ : Finset (Fin r)),
          ((Q.parts.card - 1).factorial : ℝ) := by rfl

/-- For every `r ≥ 1`, `bellCumulantConst r` is strictly positive. -/
theorem bellCumulantConst_pos {r : ℕ} (hr : 1 ≤ r) : 0 < bellCumulantConst r := by
  rw [bellCumulantConst_def]
  have hne : (Finset.univ : Finset (Fin r)).Nonempty :=
    ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  let P₀ : Finpartition (Finset.univ : Finset (Fin r)) :=
    Finpartition.indiscrete hne.ne_empty
  have hterm : 1 ≤ ((P₀.parts.card - 1).factorial : ℝ) :=
    by exact_mod_cast Nat.factorial_pos (P₀.parts.card - 1)
  have hsum : 1 ≤ ∑ Q : Finpartition (Finset.univ : Finset (Fin r)),
      ((Q.parts.card - 1).factorial : ℝ) :=
    hterm.trans (Finset.single_le_sum (f := fun Q : Finpartition (Finset.univ : Finset (Fin r)) ↦
        ((Q.parts.card - 1).factorial : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ P₀))
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  positivity

/-- The graph on index type `ι` induced by a simple graph `G` on `V` and tuple `f : ι → V`:
distinct indices `i ≠ j` are adjacent iff `f i = f j` or `G.Adj (f i) (f j)`. -/
def dependencyInducedGraph {V ι : Type*} (G : SimpleGraph V) (f : ι → V) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ (f i = f j ∨ G.Adj (f i) (f j))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp Eq.symm SimpleGraph.Adj.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Unfolding equation for `ProbabilityTheory.dependencyInducedGraph`. -/
theorem dependencyInducedGraph_def {V ι : Type*} (G : SimpleGraph V) (f : ι → V) :
    (dependencyInducedGraph G f).Adj =
      fun i j ↦ i ≠ j ∧ (f i = f j ∨ G.Adj (f i) (f j)) := by rfl

/-- Adjacency characterization for `ProbabilityTheory.dependencyInducedGraph`. -/
@[simp, grind =]
theorem dependencyInducedGraph_adj {V ι : Type*} {G : SimpleGraph V} {f : ι → V} {i j : ι} :
    (dependencyInducedGraph G f).Adj i j ↔
      i ≠ j ∧ (f i = f j ∨ G.Adj (f i) (f j)) := by rfl

/-- Effective maximum degree of a finite simple graph `G`, defined as `max G.maxDegree 1`. -/
noncomputable def dependencyMaxDegree {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical exact max G.maxDegree 1

/-- Unfolding equation for `ProbabilityTheory.dependencyMaxDegree`. -/
theorem dependencyMaxDegree_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    dependencyMaxDegree G = max G.maxDegree 1 := by
  dsimp only [dependencyMaxDegree]
  congr 1
  convert rfl

/-- Every finite simple graph has `1 ≤ dependencyMaxDegree G`. -/
theorem one_le_dependencyMaxDegree {V : Type*} [Fintype V] (G : SimpleGraph V) :
    1 ≤ dependencyMaxDegree G := by
  classical
  rw [dependencyMaxDegree_def]
  exact le_max_right _ _

/-- For every finite simple graph `G`, `G.degree v ≤ dependencyMaxDegree G`. -/
theorem degree_le_dependencyMaxDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    G.degree v ≤ dependencyMaxDegree G := by
  rw [dependencyMaxDegree_def]
  exact (G.degree_le_maxDegree v).trans (le_max_left _ _)

/-- For a nonempty finite graph `G`, `dependencyMaxDegree G ≤ Fintype.card V`. -/
theorem dependencyMaxDegree_le_card {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    dependencyMaxDegree G ≤ Fintype.card V := by
  classical
  rw [dependencyMaxDegree_def]
  exact max_le G.maxDegree_lt_card_verts.le Fintype.card_pos

/-- **Disconnected cumulant vanishing**: if `G` is a strong dependency graph for `X` under `P` and
the induced graph `dependencyInducedGraph G f` on a nonempty finite index type `ι` is disconnected,
then `jointCumulant Finset.univ (fun i ↦ X (f i)) P = 0`. -/
theorem IsStrongDependencyGraph.jointCumulant_eq_zero_of_not_connected
    {V ι Ω : Type*} [MeasurableSpace Ω] {G : SimpleGraph V} {X : V → Ω → ℝ} {P : Measure Ω}
    (hG : IsStrongDependencyGraph G X P) [Fintype ι] [DecidableEq ι] [Nonempty ι] (f : ι → V)
    (hconn : ¬ (dependencyInducedGraph G f).Connected) :
    jointCumulant Finset.univ (fun i ↦ X (f i)) P = 0 := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let H := dependencyInducedGraph G f
  let I : Finset ι := Finset.univ.filter fun i ↦ H.Reachable i₀ i
  let J : Finset ι := Finset.univ \ I
  have hi₀I : i₀ ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl i₀⟩
  have hI_ne : I.Nonempty := ⟨i₀, hi₀I⟩
  have hJ_ne : J.Nonempty := by
    by_contra hJe
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hJe
    apply hconn
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    exact ⟨i₀, fun w ↦ (Finset.mem_filter.mp (hJe (Finset.mem_univ w))).2⟩
  have hIJ_disj : Disjoint I J := Finset.disjoint_sdiff
  have hIJ_un : I ∪ J = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ I)
  let A : Finset V := I.image f
  let B : Finset V := J.image f
  have hno_reach : ∀ a ∈ I, ∀ b ∈ J, ¬ H.Reachable a b := by
    intro a ha b hb hreach
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_sdiff.mp hb).2
    exact hb' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'.trans hreach⟩)
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    obtain ⟨a, haI, rfl⟩ := Finset.mem_image.mp hvA
    obtain ⟨b, hbJ, hfab⟩ := Finset.mem_image.mp hvB
    have hab : a ≠ b := fun heq ↦ Finset.disjoint_left.mp hIJ_disj haI (heq ▸ hbJ)
    exact hno_reach a haI b hbJ (SimpleGraph.Adj.reachable (by simp [H, hab, hfab]))
  have hAB_adj : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v := by
    intro u hu v hv hadj
    obtain ⟨a, haI, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, hbJ, rfl⟩ := Finset.mem_image.mp hv
    have hab : a ≠ b := fun heq ↦ Finset.disjoint_left.mp hIJ_disj haI (heq ▸ hbJ)
    exact hno_reach a haI b hbJ (SimpleGraph.Adj.reachable (by simp [H, hab, hadj]))
  have hind : IndepFun (fun ω (u : A) ↦ X u.1 ω) (fun ω (v : B) ↦ X v.1 ω) P :=
    hG.indepFun_finset hAB_disj hAB_adj
  rw [jointCumulant_def]
  refine setCumulant_eq_zero_of_mul_disjoint hIJ_disj hI_ne hJ_ne hIJ_un fun I' hI' J' hJ' ↦ ?_
  let φA : (A → ℝ) → ℝ :=
    fun g ↦ ∏ i : I', g ⟨f i.1, Finset.mem_image_of_mem f (hI' i.2)⟩
  let φB : (B → ℝ) → ℝ :=
    fun g ↦ ∏ j : J', g ⟨f j.1, Finset.mem_image_of_mem f (hJ' j.2)⟩
  have hφA : Measurable φA :=
    Finset.measurable_fun_prod Finset.univ fun i _ ↦ measurable_pi_apply _
  have hφB : Measurable φB :=
    Finset.measurable_fun_prod Finset.univ fun j _ ↦ measurable_pi_apply _
  have hind_prod :
      IndepFun (fun ω ↦ ∏ i ∈ I', X (f i) ω) (fun ω ↦ ∏ j ∈ J', X (f j) ω) P := by
    have hcomp := hind.comp hφA hφB
    have h1 : (fun ω ↦ φA (fun u : A ↦ X u.1 ω)) = fun ω ↦ ∏ i ∈ I', X (f i) ω := by
      ext ω
      dsimp only [φA]
      rw [← Finset.prod_coe_sort I' (fun i ↦ X (f i) ω)]
    have h2 : (fun ω ↦ φB (fun v : B ↦ X v.1 ω)) = fun ω ↦ ∏ j ∈ J', X (f j) ω := by
      ext ω
      dsimp only [φB]
      rw [← Finset.prod_coe_sort J' (fun j ↦ X (f j) ω)]
    change IndepFun (fun ω ↦ φA (fun u : A ↦ X u.1 ω))
      (fun ω ↦ φB (fun v : B ↦ X v.1 ω)) P at hcomp
    rwa [h1, h2] at hcomp
  have hm1 : AEStronglyMeasurable (fun ω ↦ ∏ i ∈ I', X (f i) ω) P :=
    (Finset.measurable_fun_prod I' fun i _ ↦ hG.measurable (f i)).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (fun ω ↦ ∏ j ∈ J', X (f j) ω) P :=
    (Finset.measurable_fun_prod J' fun j _ ↦ hG.measurable (f j)).aestronglyMeasurable
  have heq := hind_prod.integral_fun_mul_eq_mul_integral hm1 hm2
  have hdisj' : Disjoint I' J' := hIJ_disj.mono hI' hJ'
  simp only [jointMomentSetFun_def]
  rw [show (fun ω ↦ ∏ x ∈ I' ∪ J', X (f x) ω) =
      fun ω ↦ (∏ i ∈ I', X (f i) ω) * (∏ j ∈ J', X (f j) ω) by
    ext ω; rw [Finset.prod_union hdisj']]
  exact heq

private lemma exists_edge_across_of_connected {r : ℕ} (hr : 1 ≤ r) (H : SimpleGraph (Fin r))
    (hH : H.Connected) (A : Finset (Fin r)) (h0 : ⟨0, hr⟩ ∈ A) (hA : A ≠ Finset.univ) :
    ∃ w ∈ Finset.univ \ A, ∃ u ∈ A, H.Adj u w := by
  classical
  have hne : (Finset.univ \ A).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [Finset.sdiff_eq_empty_iff_subset] at hemp
    exact hA (Finset.eq_univ_iff_forall.mpr fun x ↦ hemp (Finset.mem_univ x))
  obtain ⟨y, hy⟩ := hne
  obtain ⟨p⟩ := hH ⟨0, hr⟩ y
  have hcross : ∀ {a b : Fin r} (q : H.Walk a b), a ∈ A → b ∉ A →
      ∃ w, w ∉ A ∧ ∃ u ∈ A, H.Adj u w := by
    intro a b q
    induction q with
    | nil => intro ha hna; exact absurd ha hna
    | @cons a c b hadj q' ih =>
      intro ha hb
      by_cases hc : c ∈ A
      · exact ih hc hb
      · exact ⟨c, hc, a, ha, hadj⟩
  obtain ⟨w, hw, u, hu, hadj⟩ := hcross p h0 (Finset.mem_sdiff.mp hy).2
  exact ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw⟩, u, hu, hadj⟩

private noncomputable def primStep {r : ℕ} (hr : 1 ≤ r) (H : SimpleGraph (Fin r))
    (A : Finset (Fin r)) : Fin r × Fin r := by
  classical
  exact if h : A.Nonempty ∧ A ≠ Finset.univ ∧ ∃ w ∈ Finset.univ \ A, ∃ u ∈ A, H.Adj u w then
    let cands : Finset (Fin r) := Finset.univ.filter fun w ↦ w ∉ A ∧ ∃ u ∈ A, H.Adj u w
    have hc : cands.Nonempty := by
      obtain ⟨w, hw, u, hu, hadj⟩ := h.2.2
      exact ⟨w, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hw).2, u, hu, hadj⟩⟩
    let w : Fin r := cands.min' hc
    have hw_spec := (Finset.mem_filter.mp (cands.min'_mem hc)).2
    let u : Fin r := (A.filter fun u ↦ H.Adj u w).min' (by
      obtain ⟨u, hu, hadj⟩ := hw_spec.2
      exact ⟨u, Finset.mem_filter.mpr ⟨hu, hadj⟩⟩)
    (u, w)
  else (⟨0, hr⟩, ⟨0, hr⟩)

private lemma primStep_spec {r : ℕ} (hr : 1 ≤ r) (H : SimpleGraph (Fin r)) (hH : H.Connected)
    (A : Finset (Fin r)) (h0 : ⟨0, hr⟩ ∈ A) (hA : A ≠ Finset.univ) :
    let p := primStep hr H A
    p.1 ∈ A ∧ p.2 ∉ A ∧ H.Adj p.1 p.2 := by
  classical
  have hcond : A.Nonempty ∧ A ≠ Finset.univ ∧ ∃ w ∈ Finset.univ \ A, ∃ u ∈ A, H.Adj u w :=
    ⟨⟨⟨0, hr⟩, h0⟩, hA, exists_edge_across_of_connected hr H hH A h0 hA⟩
  dsimp only [primStep]
  rw [dite_eq_left hcond]
  set cands : Finset (Fin r) := Finset.univ.filter fun w ↦ w ∉ A ∧ ∃ u ∈ A, H.Adj u w
  have hc : cands.Nonempty := by
    obtain ⟨w, hw, u, hu, hadj⟩ := hcond.2.2
    exact ⟨w, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hw).2, u, hu, hadj⟩⟩
  set w : Fin r := cands.min' hc
  have hw_spec := (Finset.mem_filter.mp (cands.min'_mem hc)).2
  have hu_ne : (A.filter fun u ↦ H.Adj u w).Nonempty := by
    obtain ⟨u, hu, hadj⟩ := hw_spec.2
    exact ⟨u, Finset.mem_filter.mpr ⟨hu, hadj⟩⟩
  have hu_mem := Finset.mem_filter.mp ((A.filter fun u ↦ H.Adj u w).min'_mem hu_ne)
  exact ⟨hu_mem.1, hw_spec.1, hu_mem.2⟩

private noncomputable def primSeq {r : ℕ} (hr : 1 ≤ r) (H : SimpleGraph (Fin r)) :
    ℕ → Fin r × Fin r
  | 0 => (⟨0, hr⟩, ⟨0, hr⟩)
  | k + 1 =>
    let A : Finset (Fin r) :=
      (Finset.univ : Finset (Fin (k + 1))).image fun i ↦ (primSeq hr H i.1).2
    primStep hr H A
termination_by k => k
decreasing_by exact i.2

private lemma primSeq_succ {r : ℕ} (hr : 1 ≤ r) (H : SimpleGraph (Fin r)) (k : ℕ) :
    primSeq hr H (k + 1) =
      primStep hr H ((Finset.range (k + 1)).image fun i ↦ (primSeq hr H i).2) := by
  rw [primSeq]
  congr 1
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, i.2, hi⟩, fun ⟨i, hi, hxi⟩ ↦ ⟨⟨i, hi⟩, hxi⟩⟩

private lemma primSeq_spec {r : ℕ} (hr : 1 ≤ r) (H : SimpleGraph (Fin r)) (hH : H.Connected) :
    ∀ k < r,
      ((Finset.range (k + 1)).image fun i ↦ (primSeq hr H i).2).card = k + 1 ∧
        (1 ≤ k →
          (primSeq hr H k).1 ∈ (Finset.range k).image (fun i ↦ (primSeq hr H i).2) ∧
          H.Adj (primSeq hr H k).1 (primSeq hr H k).2)
  | 0, _ => ⟨by simp [primSeq], fun h ↦ by omega⟩
  | k + 1, hk => by
    have hk_lt : k < r := by omega
    obtain ⟨ih_card, _⟩ := primSeq_spec hr H hH k hk_lt
    let A : Finset (Fin r) := (Finset.range (k + 1)).image fun i ↦ (primSeq hr H i).2
    have h0 : ⟨0, hr⟩ ∈ A :=
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos k), by simp [primSeq]⟩
    have hA_ne : A ≠ Finset.univ := by
      intro heq
      have hc := congrArg Finset.card heq
      rw [ih_card, Finset.card_univ, Fintype.card_fin] at hc
      omega
    have hstep := primStep_spec hr H hH A h0 hA_ne
    have hnext : primSeq hr H (k + 1) = primStep hr H A := primSeq_succ hr H k
    rw [← hnext] at hstep
    have hrange : (Finset.range (k + 2)).image (fun i ↦ (primSeq hr H i).2) =
        insert (primSeq hr H (k + 1)).2 A := by
      rw [Finset.range_add_one, Finset.image_insert]
    rw [hrange, Finset.card_insert_of_notMem hstep.2.1, ih_card]
    exact ⟨rfl, fun _ ↦ ⟨hstep.1, hstep.2.2⟩⟩

private lemma primSeq_surjective {r : ℕ} (hr : 1 ≤ r) (H : SimpleGraph (Fin r))
    (hH : H.Connected) :
    Function.Surjective fun i : Fin r ↦ (primSeq hr H i.1).2 := by
  have hsub : (Finset.univ.image fun i : Fin r ↦ (primSeq hr H i.1).2) = Finset.univ := by
    have himg : (Finset.univ.image fun i : Fin r ↦ (primSeq hr H i.1).2) =
        (Finset.range r).image fun i ↦ (primSeq hr H i).2 := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, i.2, hi⟩, fun ⟨i, hi, hxi⟩ ↦ ⟨⟨i, hi⟩, hxi⟩⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    exact Finset.eq_univ_of_card _
      (by rw [himg, (primSeq_spec hr H hH m (Nat.lt_succ_self m)).1, Fintype.card_fin])
  intro x
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hsub ▸ Finset.mem_univ x)
  exact ⟨i, hi⟩

/-- **Connected tuple counting bound**: in any finite subset `S : Finset V` where each vertex has at
most `M` neighbors in `S` (`1 ≤ M`), the number of `r`-tuples (`1 ≤ r`) whose induced dependency
graph is connected is at most `r ^ (2 * r) * 2 ^ (r - 1) * S.card * M ^ (r - 1)`. -/
theorem card_filter_dependencyInducedGraph_connected_le
    {V : Type*} (G : SimpleGraph V) (S : Finset V) {r M : ℕ} (hr : 1 ≤ r) (hM : 1 ≤ M)
    (hdeg : ∀ v ∈ S, ({w : V | w ∈ (S : Set V) ∧ G.Adj v w}).ncard ≤ M) :
    (by classical exact
      ((Finset.univ : Finset (Fin r → S)).filter
        fun f ↦ (dependencyInducedGraph G (fun k ↦ (f k).1)).Connected).card) ≤
      r ^ (2 * r) * 2 ^ (r - 1) * S.card * M ^ (r - 1) := by
  classical
  let Dom := {f : Fin r → S // (dependencyInducedGraph G (fun k ↦ (f k).1)).Connected}
  let Cod := (Fin r → Fin r) × (Fin r → Fin r) × S × (Fin (r - 1) → Fin (M + 1))
  let nbrSet (u : V) : Finset S := S.attach.filter fun w ↦ w.1 = u ∨ G.Adj u w.1
  have hnbr_card : ∀ u ∈ S, (nbrSet u).card ≤ M + 1 := by
    intro u hu
    let adjSet : Finset S := S.attach.filter fun w ↦ G.Adj u w.1
    have hadj_eq : adjSet.card = ({w : V | w ∈ (S : Set V) ∧ G.Adj u w}).ncard := by
      have hfin : ({w : V | w ∈ (S : Set V) ∧ G.Adj u w}).Finite :=
        S.finite_toSet.subset fun w hw ↦ hw.1
      rw [Set.ncard_eq_toFinset_card _ hfin]
      refine Finset.card_bij (fun w _ ↦ w.1)
        (fun w hw ↦ hfin.mem_toFinset.mpr ⟨w.2, (Finset.mem_filter.mp hw).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun w hw ↦ by
          have hw' := hfin.mem_toFinset.mp hw
          exact ⟨⟨w, hw'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hw'.2⟩, rfl⟩)
    have hsub : nbrSet u ⊆ insert ⟨u, hu⟩ adjSet := by
      intro w hw
      simp only [nbrSet, Finset.mem_filter, Finset.mem_attach, true_and] at hw
      rcases hw with rfl | hadj
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hadj⟩)
    calc (nbrSet u).card ≤ (insert ⟨u, hu⟩ adjSet).card := Finset.card_le_card hsub
      _ ≤ adjSet.card + 1 := Finset.card_insert_le _ _
      _ ≤ M + 1 := Nat.add_le_add_right (hadj_eq ▸ hdeg u hu) 1
  let parentIdx (H : SimpleGraph (Fin r)) (hH : H.Connected) (k : Fin (r - 1)) : Fin r :=
    let A := (Finset.range (k.1 + 1)).image fun i ↦ (primSeq hr H i).2
    let hmem : (primSeq hr H (k.1 + 1)).1 ∈ A :=
      ((primSeq_spec hr H hH (k.1 + 1) (by omega)).2 (by omega)).1
    ⟨(Finset.mem_image.mp hmem).choose, by
      have := (Finset.mem_image.mp hmem).choose_spec.1; rw [Finset.mem_range] at this; omega⟩
  have hparentIdx_spec (H : SimpleGraph (Fin r)) (hH : H.Connected) (k : Fin (r - 1)) :
      (parentIdx H hH k).1 < k.1 + 1 ∧
        (primSeq hr H (parentIdx H hH k).1).2 = (primSeq hr H (k.1 + 1)).1 ∧
        H.Adj (primSeq hr H (k.1 + 1)).1 (primSeq hr H (k.1 + 1)).2 := by
    let A := (Finset.range (k.1 + 1)).image fun i ↦ (primSeq hr H i).2
    have hspec := (primSeq_spec hr H hH (k.1 + 1) (by omega)).2 (by omega)
    have hmem : (primSeq hr H (k.1 + 1)).1 ∈ A := hspec.1
    have hch := (Finset.mem_image.mp hmem).choose_spec
    exact ⟨Finset.mem_range.mp hch.1, hch.2, hspec.2⟩
  let encode : Dom → Cod := fun ⟨f, hf⟩ ↦
    let H := dependencyInducedGraph G fun k ↦ (f k).1
    let σ : Fin r → Fin r := fun k ↦ (primSeq hr H k.1).2
    let p : Fin r → Fin r := fun k ↦
      if hk : k.1 = 0 then ⟨0, hr⟩ else parentIdx H hf ⟨k.1 - 1, by omega⟩
    let v₀ : S := f (σ ⟨0, hr⟩)
    let c : Fin (r - 1) → Fin (M + 1) := fun k ↦
      let u := f (primSeq hr H (k.1 + 1)).1
      let w := f (primSeq hr H (k.1 + 1)).2
      have hw : w ∈ nbrSet u.1 := by
        have hadj := (hparentIdx_spec H hf k).2.2
        rw [dependencyInducedGraph_adj] at hadj
        refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩
        rcases hadj.2 with heq | hadjG
        · exact Or.inl heq.symm
        · exact Or.inr hadjG
      Fin.castLE (hnbr_card u.1 u.2) ((nbrSet u.1).equivFin ⟨w, hw⟩)
    (σ, p, v₀, c)
  have hencode_inj : Function.Injective encode := by
    rintro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ heq
    have hσ : (encode ⟨f₁, hf₁⟩).1 = (encode ⟨f₂, hf₂⟩).1 := congrArg Prod.fst heq
    have hp : (encode ⟨f₁, hf₁⟩).2.1 = (encode ⟨f₂, hf₂⟩).2.1 :=
      congrArg (fun x ↦ x.2.1) heq
    have hv₀ : (encode ⟨f₁, hf₁⟩).2.2.1 = (encode ⟨f₂, hf₂⟩).2.2.1 :=
      congrArg (fun x ↦ x.2.2.1) heq
    have hc : (encode ⟨f₁, hf₁⟩).2.2.2 = (encode ⟨f₂, hf₂⟩).2.2.2 :=
      congrArg (fun x ↦ x.2.2.2) heq
    let H₁ := dependencyInducedGraph G fun k ↦ (f₁ k).1
    let H₂ := dependencyInducedGraph G fun k ↦ (f₂ k).1
    have hprim_eq : ∀ k (hk : k < r),
        (primSeq hr H₁ k).2 = (primSeq hr H₂ k).2 :=
      fun k hk ↦ congrFun hσ ⟨k, hk⟩
    have hstep_val : ∀ k (hk : k < r),
        f₁ (primSeq hr H₁ k).2 = f₂ (primSeq hr H₂ k).2 := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk
        rcases eq_or_ne k 0 with rfl | hk0
        · exact hv₀
        · let k' : Fin (r - 1) := ⟨k - 1, by omega⟩
          have hk1 : k'.1 + 1 = k := by dsimp only [k']; omega
          have hp1 := hparentIdx_spec H₁ hf₁ k'
          have hp2 := hparentIdx_spec H₂ hf₂ k'
          have hp_eq : parentIdx H₁ hf₁ k' = parentIdx H₂ hf₂ k' := by
            have hpk := congrFun hp ⟨k, hk⟩
            simpa [encode, hk0, k'] using hpk
          have hu_eq : f₁ (primSeq hr H₁ (k'.1 + 1)).1 = f₂ (primSeq hr H₂ (k'.1 + 1)).1 := by
            rw [← hp1.2.1, ← hp2.2.1, hp_eq]
            exact ih (parentIdx H₂ hf₂ k').1 (by omega) (by omega)
          have hck := congrFun hc k'
          dsimp only [encode] at hck
          set u₁ := f₁ (primSeq hr H₁ (k'.1 + 1)).1
          set u₂ := f₂ (primSeq hr H₂ (k'.1 + 1)).1
          change u₁ = u₂ at hu_eq
          have hcast_eq :
              ((Fin.castLE (hnbr_card u₁.1 u₁.2)
                  ((nbrSet u₁.1).equivFin ⟨f₁ (primSeq hr H₁ (k'.1 + 1)).2, _⟩) :
                  Fin (M + 1)) : ℕ) =
                ((Fin.castLE (hnbr_card u₂.1 u₂.2)
                  ((nbrSet u₂.1).equivFin ⟨f₂ (primSeq hr H₂ (k'.1 + 1)).2, _⟩) :
                  Fin (M + 1)) : ℕ) :=
            congrArg Fin.val hck
          simp only [Fin.val_castLE] at hcast_eq
          have heq_sub : ∀ (u₁ u₂ : S) (w₁ : nbrSet u₁.1) (w₂ : nbrSet u₂.1),
              u₁ = u₂ →
              ((nbrSet u₁.1).equivFin w₁ : ℕ) = ((nbrSet u₂.1).equivFin w₂ : ℕ) →
              w₁.1 = w₂.1 := by
            rintro u _ w₁ w₂ rfl hval
            exact congrArg Subtype.val ((nbrSet u.1).equivFin.injective (Fin.ext hval))
          have hsub_eq := heq_sub u₁ u₂
            ⟨f₁ (primSeq hr H₁ (k'.1 + 1)).2, by
              have hadj := hp1.2.2
              rw [dependencyInducedGraph_adj] at hadj
              refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩
              rcases hadj.2 with h_eq | hadjG
              · exact Or.inl h_eq.symm
              · exact Or.inr hadjG⟩
            ⟨f₂ (primSeq hr H₂ (k'.1 + 1)).2, by
              have hadj := hp2.2.2
              rw [dependencyInducedGraph_adj] at hadj
              refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩
              rcases hadj.2 with h_eq | hadjG
              · exact Or.inl h_eq.symm
              · exact Or.inr hadjG⟩
            hu_eq hcast_eq
          simpa [hk1] using hsub_eq
    refine Subtype.ext (funext fun x ↦ ?_)
    obtain ⟨i, hi⟩ := primSeq_surjective hr H₁ hf₁ x
    rw [← hi]
    change f₁ (primSeq hr H₁ i.1).2 = f₂ (primSeq hr H₁ i.1).2
    rw [hstep_val i.1 i.2, hprim_eq i.1 i.2]
  have hle : Fintype.card Dom ≤ Fintype.card Cod := Fintype.card_le_of_injective encode hencode_inj
  have hdom : ((Finset.univ : Finset (Fin r → S)).filter
      fun f ↦ (dependencyInducedGraph G (fun k ↦ (f k).1)).Connected).card =
      Fintype.card Dom := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun f ↦ by simp)
  have hcod : Fintype.card Cod = r ^ (2 * r) * S.card * (M + 1) ^ (r - 1) := by
    simp only [Cod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    rw [show r ^ r * (r ^ r * (S.card * (M + 1) ^ (r - 1))) =
        (r ^ r * r ^ r) * S.card * (M + 1) ^ (r - 1) by ring, ← pow_add, two_mul]
  have hpow : (M + 1) ^ (r - 1) ≤ (2 * M) ^ (r - 1) := by
    gcongr
    omega
  rw [hdom]
  refine hle.trans (hcod ▸ ?_)
  calc r ^ (2 * r) * S.card * (M + 1) ^ (r - 1)
      ≤ r ^ (2 * r) * S.card * (2 * M) ^ (r - 1) := by gcongr
    _ = r ^ (2 * r) * 2 ^ (r - 1) * S.card * M ^ (r - 1) := by rw [mul_pow]; ring

/-- **Janson's dependency-graph cumulant bound**: if `G` is a strong dependency graph for `X` on a
probability space `P`, `|X v ω| ≤ A` a.e. for all `v ∈ S`, and every vertex in `S` has at most `M`
neighbors in `S` (`1 ≤ M`), then for every `r ≥ 1`,
`|diagCumulant r (fun ω ↦ ∑ v ∈ S, X v ω) P| ≤ bellCumulantConst r * S.card * M ^ (r - 1) * A ^ r`.
-/
theorem abs_diagCumulant_sum_le_of_isStrongDependencyGraph
    {V Ω : Type*} [MeasurableSpace Ω] {G : SimpleGraph V} {X : V → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hG : IsStrongDependencyGraph G X P) (S : Finset V) {r M : ℕ}
    (hr : 1 ≤ r) (hM : 1 ≤ M)
    (hdeg : ∀ v ∈ S, ({w : V | w ∈ (S : Set V) ∧ G.Adj v w}).ncard ≤ M)
    {A : ℝ} (hA0 : 0 ≤ A) (hA : ∀ v ∈ S, ∀ᵐ ω ∂P, |X v ω| ≤ A) :
    |diagCumulant r (fun ω ↦ ∑ v ∈ S, X v ω) P| ≤
      bellCumulantConst r * (S.card : ℝ) * (M : ℝ) ^ (r - 1) * A ^ r := by
  classical
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hmemLp : ∀ v ∈ S, MemLp (X v) r P := fun v hv ↦
    MemLp.of_bound (hG.measurable v).aestronglyMeasurable A
      ((hA v hv).mono fun _ h ↦ by simpa only [Real.norm_eq_abs] using h)
  have hsum := diagCumulant_sum r S (fun _ ↦ 1) X hmemLp
  simp only [one_mul, Finset.prod_const_one] at hsum
  rw [hsum]
  have hterm : ∀ f : Fin r → S,
      |jointCumulant Finset.univ (fun k ↦ X (f k).1) P| ≤
        if (dependencyInducedGraph G (fun k ↦ (f k).1)).Connected then
          (∑ Q : Finpartition (Finset.univ : Finset (Fin r)),
            ((Q.parts.card - 1).factorial : ℝ)) * A ^ r
        else 0 := by
    intro f
    by_cases hc : (dependencyInducedGraph G (fun k ↦ (f k).1)).Connected
    · rw [ite_eq_left hc, jointCumulant_eq_sum_finpartition, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun Q _ ↦ ?_)
      have hcard : |(-1 : ℝ) ^ (Q.parts.card - 1) * ((Q.parts.card - 1).factorial : ℝ)| =
          ((Q.parts.card - 1).factorial : ℝ) := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (Nat.cast_nonneg _)]
      rw [abs_mul, hcard]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [Finset.abs_prod]
      have hprod_le : (∏ I ∈ Q.parts, |∫ ω, ∏ k ∈ I, X (f k).1 ω ∂P|) ≤
          ∏ I ∈ Q.parts, A ^ I.card := by
        gcongr with I _
        have hint : Integrable (fun ω ↦ ∏ k ∈ I, X (f k).1 ω) P := by
          refine Integrable.of_bound
            ((Finset.measurable_fun_prod I fun k _ ↦ hG.measurable (f k).1).aestronglyMeasurable)
            (A ^ I.card) ?_
          have hball : ∀ᵐ ω ∂P, ∀ k ∈ I, |X (f k).1 ω| ≤ A :=
            (Filter.eventually_all_finset I).mpr fun k _ ↦ hA (f k).1 (f k).2
          filter_upwards [hball] with ω hω
          rw [Real.norm_eq_abs, Finset.abs_prod]
          calc ∏ k ∈ I, |X (f k).1 ω| ≤ ∏ _ ∈ I, A := Finset.prod_le_prod₀
                (fun _ _ ↦ abs_nonneg _) fun k hk ↦ hω k hk
            _ = A ^ I.card := Finset.prod_const A
        refine (abs_integral_le_integral_abs).trans ?_
        have hball : ∀ᵐ ω ∂P, |∏ k ∈ I, X (f k).1 ω| ≤ A ^ I.card := by
          filter_upwards [(Filter.eventually_all_finset I).mpr fun k _ ↦ hA (f k).1 (f k).2]
            with ω hω
          rw [Finset.abs_prod]
          calc ∏ k ∈ I, |X (f k).1 ω| ≤ ∏ _ ∈ I, A := Finset.prod_le_prod₀
                (fun _ _ ↦ abs_nonneg _) fun k hk ↦ hω k hk
            _ = A ^ I.card := Finset.prod_const A
        calc ∫ ω, |∏ k ∈ I, X (f k).1 ω| ∂P
            ≤ ∫ _ : Ω, A ^ I.card ∂P := integral_mono_ae hint.abs (integrable_const _) hball
          _ = A ^ I.card := by simp
      have hpow_eq : (∏ I ∈ Q.parts, A ^ I.card) = A ^ r := by
        rw [Finset.prod_pow_eq_pow_sum, Q.sum_card_parts, Finset.card_univ, Fintype.card_fin]
      exact hprod_le.trans_eq hpow_eq
    · rw [ite_eq_right hc,
        hG.jointCumulant_eq_zero_of_not_connected (ι := Fin r) (fun k ↦ (f k).1) hc, abs_zero]
  have hle_sum : |∑ idx : Fin r → S, jointCumulant Finset.univ (fun k ↦ X (idx k).1) P| ≤
      ∑ idx : Fin r → S,
        if (dependencyInducedGraph G (fun k ↦ (idx k).1)).Connected then
          (∑ Q : Finpartition (Finset.univ : Finset (Fin r)),
            ((Q.parts.card - 1).factorial : ℝ)) * A ^ r
        else 0 :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun idx _ ↦ hterm idx)
  refine hle_sum.trans ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcnt := card_filter_dependencyInducedGraph_connected_le G S hr hM hdeg
  have hcntR : ((Finset.univ.filter fun f : Fin r → S ↦
      (dependencyInducedGraph G (fun k ↦ (f k).1)).Connected).card : ℝ) ≤
      (r : ℝ) ^ (2 * r) * (2 : ℝ) ^ (r - 1) * (S.card : ℝ) * (M : ℝ) ^ (r - 1) := by
    exact_mod_cast hcnt
  have hfac_nn : 0 ≤ (∑ Q : Finpartition (Finset.univ : Finset (Fin r)),
      ((Q.parts.card - 1).factorial : ℝ)) * A ^ r :=
    mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (pow_nonneg hA0 r)
  calc ((Finset.univ.filter fun f : Fin r → S ↦
          (dependencyInducedGraph G (fun k ↦ (f k).1)).Connected).card : ℝ) *
        ((∑ Q : Finpartition (Finset.univ : Finset (Fin r)),
          ((Q.parts.card - 1).factorial : ℝ)) * A ^ r)
      ≤ ((r : ℝ) ^ (2 * r) * (2 : ℝ) ^ (r - 1) * (S.card : ℝ) * (M : ℝ) ^ (r - 1)) *
          ((∑ Q : Finpartition (Finset.univ : Finset (Fin r)),
            ((Q.parts.card - 1).factorial : ℝ)) * A ^ r) :=
        mul_le_mul_of_nonneg_right hcntR hfac_nn
    _ = bellCumulantConst r * (S.card : ℝ) * (M : ℝ) ^ (r - 1) * A ^ r := by
        rw [bellCumulantConst_def]; ring

end CumulantBounds

/-! ### 2. Janson (1988) Theorem 2: Dependency-Graph Central Limit Theorem -/

section JansonTheoremTwo

private lemma real_mul_pow_sub_one_le_rpow {N₀ M₀ N_ub M_ub : ℝ}
    (hM0 : 1 ≤ M₀) (hMN : M₀ ≤ N₀) (hN : N₀ ≤ N_ub) (hM : M₀ ≤ M_ub)
    {r m : ℕ} (hm : 1 ≤ m) (hr : m ≤ r) :
    N₀ * M₀ ^ (r - 1) ≤ ((N_ub / M_ub) ^ (1 / (m : ℝ)) * M_ub) ^ r := by
  have hM0_pos : 0 < M₀ := by linarith
  have hN0_pos : 0 < N₀ := by linarith
  have hMub_pos : 0 < M_ub := by linarith
  have hNub_pos : 0 < N_ub := by linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hrm_ge1 : (1 : ℝ) ≤ (r : ℝ) / m := (one_le_div hm_pos).mpr (by exact_mod_cast hr)
  have h1m_nn : 0 ≤ (r : ℝ) * (1 - 1 / (m : ℝ)) := by
    refine mul_nonneg hr_pos.le (sub_nonneg.mpr ?_)
    exact (div_le_one hm_pos).mpr (by exact_mod_cast hm)
  have hNM_ge1 : 1 ≤ N₀ / M₀ := (one_le_div hM0_pos).mpr hMN
  have hstep1 : N₀ * M₀ ^ (r - 1) = (N₀ / M₀) * M₀ ^ r := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨r', rfl⟩
    rw [Nat.succ_sub_one, pow_succ']
    field_simp [hM0_pos.ne']
  have hstep2 : (N₀ / M₀) * M₀ ^ r ≤ (N₀ / M₀) ^ ((r : ℝ) / m) * M₀ ^ r := by
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hM0_pos.le r)
    calc N₀ / M₀ = (N₀ / M₀) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (N₀ / M₀) ^ ((r : ℝ) / m) := Real.rpow_le_rpow_of_exponent_le hNM_ge1 hrm_ge1
  have hstep3 : (N₀ / M₀) ^ ((r : ℝ) / m) * M₀ ^ r =
      N₀ ^ ((r : ℝ) / m) * M₀ ^ ((r : ℝ) * (1 - 1 / (m : ℝ))) := by
    rw [Real.div_rpow hN0_pos.le hM0_pos.le, ← Real.rpow_natCast M₀ r]
    have hsub_exp : (r : ℝ) - (r : ℝ) / m = (r : ℝ) * (1 - 1 / (m : ℝ)) := by ring
    rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hM0_pos.le, ← Real.rpow_add hM0_pos]
    congr 2; linarith
  have hstep4 : N₀ ^ ((r : ℝ) / m) * M₀ ^ ((r : ℝ) * (1 - 1 / (m : ℝ))) ≤
      N_ub ^ ((r : ℝ) / m) * M_ub ^ ((r : ℝ) * (1 - 1 / (m : ℝ))) :=
    mul_le_mul (Real.rpow_le_rpow hN0_pos.le hN (by positivity))
      (Real.rpow_le_rpow hM0_pos.le hM h1m_nn) (by positivity) (by positivity)
  have hstep5 : N_ub ^ ((r : ℝ) / m) * M_ub ^ ((r : ℝ) * (1 - 1 / (m : ℝ))) =
      ((N_ub / M_ub) ^ (1 / (m : ℝ)) * M_ub) ^ r := by
    rw [← Real.rpow_natCast ((N_ub / M_ub) ^ (1 / (m : ℝ)) * M_ub) r,
      Real.mul_rpow (Real.rpow_nonneg (div_nonneg hNub_pos.le hMub_pos.le) _) hMub_pos.le,
      ← Real.rpow_mul (div_nonneg hNub_pos.le hMub_pos.le),
      Real.div_rpow hNub_pos.le hMub_pos.le,
      div_mul_eq_mul_div, eq_div_iff (Real.rpow_pos_of_pos hMub_pos _).ne',
      mul_assoc, ← Real.rpow_add hMub_pos]
    congr 1
    · congr 1; ring
    · congr 1; ring
  exact hstep1.trans_le (hstep2.trans (hstep3.trans_le (hstep4.trans_eq hstep5)))

private lemma normalized_depGraph_cumulant_hypotheses
    {ι : Type*} {V Ω : ι → Type*} [∀ i, Fintype (V i)] [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {G : ∀ i, SimpleGraph (V i)} {Y : ∀ i, V i → Ω i → ℝ} {l : Filter ι}
    (hG : ∀ i, IsStrongDependencyGraph (G i) (Y i) (P i))
    {A : ι → ℝ} (hA0 : ∀ᶠ i in l, 0 ≤ A i)
    (hA : ∀ᶠ i in l, ∀ v : V i, ∀ᵐ ω ∂(P i), |Y i v ω| ≤ A i)
    (hvar : ∀ᶠ i in l, 0 < Var[fun ω ↦ ∑ v : V i, Y i v ω; P i])
    {N_ub M_ub : ι → ℕ} (hN : ∀ᶠ i in l, Fintype.card (V i) ≤ N_ub i)
    (hM1 : ∀ᶠ i in l, 1 ≤ M_ub i)
    (hdeg : ∀ᶠ i in l, ∀ v : V i, ({w : V i | (G i).Adj v w}).ncard ≤ M_ub i)
    {m : ℕ} (hm : 1 ≤ m)
    (hlim : Tendsto (fun i ↦ ((N_ub i : ℝ) / (M_ub i : ℝ)) ^ (1 / (m : ℝ)) *
      (M_ub i : ℝ) * A i / √(Var[fun ω ↦ ∑ v : V i, Y i v ω; P i])) l (𝓝 0)) :
    let W : (i : ι) → Ω i → ℝ := fun i ω ↦ ∑ v : V i, Y i v ω
    let Z : (i : ι) → Ω i → ℝ := fun i ω ↦
      (W i ω - ∫ ω', W i ω' ∂(P i)) / √(Var[W i; P i])
    (∀ i, AEMeasurable (Z i) (P i)) ∧
      (∀ k : ℕ, ∀ᶠ i in l, Integrable (fun ω ↦ Z i ω ^ k) (P i)) ∧
      Tendsto (fun i ↦ ∫ ω, Z i ω ∂(P i)) l (𝓝 0) ∧
      Tendsto (fun i ↦ ∫ ω, Z i ω ^ 2 ∂(P i)) l (𝓝 ((1 : ℝ≥0) : ℝ)) ∧
      ∀ r ≥ max m 3, Tendsto (fun i ↦ diagCumulant r (Z i) (P i)) l (𝓝 0) := by
  intro W Z
  have hZ_meas : ∀ i, AEMeasurable (Z i) (P i) := fun i ↦
    (((Finset.measurable_fun_sum Finset.univ fun v _ ↦ (hG i).measurable v).sub
      measurable_const).div_const _).aemeasurable
  have hW_memLp : ∀ᶠ i in l, ∀ p : ℝ≥0∞, p ≠ ⊤ → MemLp (W i) p (P i) := by
    filter_upwards [hA0, hA] with i hA0i hAi p hp
    refine MemLp.of_bound
      (Finset.measurable_fun_sum Finset.univ fun v _ ↦ (hG i).measurable v).aestronglyMeasurable
      ((Fintype.card (V i) : ℝ) * A i) ?_
    filter_upwards [(Filter.eventually_all_finset (Finset.univ : Finset (V i))).mpr
        fun v _ ↦ hAi v] with ω hω
    rw [Real.norm_eq_abs]
    calc |W i ω| ≤ ∑ v : V i, |Y i v ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : V i, A i := Finset.sum_le_sum fun v _ ↦ hω v (Finset.mem_univ v)
      _ = (Fintype.card (V i) : ℝ) * A i := by simp
  have hZ_int : ∀ k : ℕ, ∀ᶠ i in l, Integrable (fun ω ↦ Z i ω ^ k) (P i) := by
    intro k
    filter_upwards [hW_memLp] with i hi
    have hmem : MemLp (Z i) (k : ℝ≥0∞) (P i) := by
      have h1 : MemLp (fun ω ↦ W i ω - ∫ ω', W i ω' ∂(P i)) (k : ℝ≥0∞) (P i) :=
        (hi k (ENNReal.natCast_ne_top k)).sub (memLp_const _)
      have h2 : Z i = fun ω ↦ (√(Var[W i; P i]))⁻¹ *
          (W i ω - ∫ ω', W i ω' ∂(P i)) := by
        ext ω; dsimp only [Z]; rw [div_eq_inv_mul]
      rw [h2]
      exact h1.const_mul _
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · exact (hmem.norm_rpow (Nat.cast_ne_zero.mpr hk) (ENNReal.natCast_ne_top k) |>.integrable
        le_rfl).mono' ((hZ_meas i).pow_const k).aestronglyMeasurable
          (ae_of_all _ fun _ ↦ by simp [Real.norm_eq_abs, ENNReal.toReal_natCast])
  have hZ_mean : Tendsto (fun i ↦ ∫ ω, Z i ω ∂(P i)) l (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hW_memLp] with i hi
    have hintW : Integrable (W i) (P i) := (hi 1 (by simp)).integrable le_rfl
    have heq : (fun ω ↦ Z i ω) = fun ω ↦ (W i ω - ∫ ω', W i ω' ∂(P i)) / √(Var[W i; P i]) :=
      rfl
    rw [eq_comm, heq, integral_div, integral_sub hintW (integrable_const _), integral_const,
      probReal_univ, smul_eq_mul, one_mul, sub_self, zero_div]
  have hZ_var : Tendsto (fun i ↦ ∫ ω, Z i ω ^ 2 ∂(P i)) l (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hW_memLp, hvar] with i hi hvari
    have hLp2 : MemLp (W i) 2 (P i) := hi 2 (by simp)
    have hLp1 : Integrable (W i) (P i) := hLp2.integrable one_le_two
    have hsq_int : Integrable (fun ω ↦ W i ω ^ 2) (P i) := hLp2.integrable_sq
    let μ := ∫ ω', W i ω' ∂(P i)
    have hsub_sq : (fun ω ↦ (W i ω - μ) ^ 2) =
        fun ω ↦ (W i ω ^ 2 - 2 * μ * W i ω) + μ ^ 2 := by ext ω; ring
    have hint_sub1 : Integrable (fun ω ↦ W i ω ^ 2 - 2 * μ * W i ω) (P i) :=
      hsq_int.sub (hLp1.const_mul (2 * μ))
    have hint_sub : ∫ ω, (W i ω - μ) ^ 2 ∂(P i) =
        (∫ ω, W i ω ^ 2 ∂(P i)) - μ ^ 2 := by
      rw [hsub_sq, integral_add hint_sub1 (integrable_const _)]
      change (∫ ω, (W i ω ^ 2 - 2 * μ * W i ω) ∂(P i)) + ∫ _ : Ω i, μ ^ 2 ∂(P i) = _
      rw [integral_sub hsq_int (hLp1.const_mul (2 * μ)), integral_const_mul, integral_const,
        probReal_univ, smul_eq_mul, one_mul]
      change (∫ ω, W i ω ^ 2 ∂(P i)) - 2 * μ * μ + μ ^ 2 = _
      ring
    have hvar_eq : Var[W i; P i] = (∫ ω, W i ω ^ 2 ∂(P i)) - μ ^ 2 := by
      rw [variance_eq_sub hLp2]; rfl
    have hσ2 : (√(Var[W i; P i])) ^ 2 = Var[W i; P i] := Real.sq_sqrt hvari.le
    have hZ_sq : (fun ω ↦ Z i ω ^ 2) =
        fun ω ↦ (W i ω - μ) ^ 2 / (√(Var[W i; P i])) ^ 2 := by
      ext ω; dsimp only [Z]; rw [div_pow]
    rw [eq_comm, hZ_sq, integral_div, hint_sub, ← hvar_eq, hσ2, div_self hvari.ne']
    norm_num
  have hZ_cum : ∀ r ≥ max m 3, Tendsto (fun i ↦ diagCumulant r (Z i) (P i)) l (𝓝 0) := by
    intro r hr
    have hr3 : 3 ≤ r := (le_max_right m 3).trans hr
    have hrm : m ≤ r := (le_max_left m 3).trans hr
    have hr2 : 2 ≤ r := by omega
    have hbound : ∀ᶠ i in l,
        |diagCumulant r (Z i) (P i)| ≤
          bellCumulantConst r *
            (((N_ub i : ℝ) / (M_ub i : ℝ)) ^ (1 / (m : ℝ)) * (M_ub i : ℝ) * A i /
              √(Var[W i; P i])) ^ r := by
      filter_upwards [hW_memLp, hA0, hA, hvar, hN, hM1, hdeg]
        with i hWii hA0i hAi hvari hNi hM1i hdegi
      have hne_V : Nonempty (V i) := by
        by_contra hemp
        have : IsEmpty (V i) := not_nonempty_iff.mp hemp
        have hW0 : (fun ω ↦ ∑ v : V i, Y i v ω) = 0 := funext fun ω ↦ by simp
        rw [hW0, variance_zero] at hvari
        exact lt_irrefl 0 hvari
      have hσ_pos : 0 < √(Var[W i; P i]) := Real.sqrt_pos.mpr hvari
      have hZ_eq : Z i = fun ω ↦ (√(Var[W i; P i]))⁻¹ * (W i ω - ∫ ω', W i ω' ∂(P i)) := by
        ext ω; dsimp only [Z]; rw [div_eq_inv_mul]
      have hWr : MemLp (W i) (r : ℝ≥0∞) (P i) := hWii r (ENNReal.natCast_ne_top r)
      rw [hZ_eq, diagCumulant_const_mul, diagCumulant_sub_const_of_two_le hWr _ hr2, abs_mul,
        abs_pow, abs_inv, abs_of_pos hσ_pos, inv_pow]
      let N₀ := Fintype.card (V i)
      let M₀ := dependencyMaxDegree (G i)
      have hM0_ge1 : 1 ≤ M₀ := one_le_dependencyMaxDegree (G i)
      have hM0_le_N0 : M₀ ≤ N₀ := dependencyMaxDegree_le_card (G i)
      have hM0_le_ub : M₀ ≤ M_ub i := by
        classical
        dsimp only [M₀]
        rw [dependencyMaxDegree_def]
        refine max_le (SimpleGraph.maxDegree_le_of_forall_degree_le (G i) (M_ub i) fun v ↦ ?_) hM1i
        have hcard_eq : (G i).degree v = ({w : V i | (G i).Adj v w}).ncard := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset]
          congr 1; ext w; simp
        exact hcard_eq.symm ▸ hdegi v
      have hdeg_univ : ∀ v ∈ (Finset.univ : Finset (V i)),
          ({w : V i | w ∈ ((Finset.univ : Finset (V i)) : Set (V i)) ∧
            (G i).Adj v w}).ncard ≤ M₀ := by
        intro v _
        classical
        have h1 : ({w : V i | w ∈ ((Finset.univ : Finset (V i)) : Set (V i)) ∧
            (G i).Adj v w}).ncard = (G i).degree v := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset]
          congr 1; ext w; simp
        exact h1.symm ▸ degree_le_dependencyMaxDegree (G i) v
      have hcum_le := abs_diagCumulant_sum_le_of_isStrongDependencyGraph (hG i) Finset.univ
        (by omega : 1 ≤ r) hM0_ge1 hdeg_univ hA0i fun v _ ↦ hAi v
      simp only [Finset.card_univ] at hcum_le
      have hNM_le : (N₀ : ℝ) * (M₀ : ℝ) ^ (r - 1) ≤
          (((N_ub i : ℝ) / (M_ub i : ℝ)) ^ (1 / (m : ℝ)) * (M_ub i : ℝ)) ^ r :=
        real_mul_pow_sub_one_le_rpow (by exact_mod_cast hM0_ge1) (by exact_mod_cast hM0_le_N0)
          (by exact_mod_cast hNi) (by exact_mod_cast hM0_le_ub) hm hrm
      have hdiv_pow : ((√(Var[W i; P i])) ^ r)⁻¹ *
          (bellCumulantConst r * (N₀ : ℝ) * (M₀ : ℝ) ^ (r - 1) * A i ^ r) =
          bellCumulantConst r * ((N₀ : ℝ) * (M₀ : ℝ) ^ (r - 1)) * (A i / √(Var[W i; P i])) ^ r := by
        rw [div_pow]; ring
      calc ((√(Var[W i; P i])) ^ r)⁻¹ * |diagCumulant r (W i) (P i)|
          ≤ ((√(Var[W i; P i])) ^ r)⁻¹ *
              (bellCumulantConst r * (N₀ : ℝ) * (M₀ : ℝ) ^ (r - 1) * A i ^ r) :=
            mul_le_mul_of_nonneg_left hcum_le (inv_nonneg.mpr (pow_nonneg hσ_pos.le r))
        _ = bellCumulantConst r * ((N₀ : ℝ) * (M₀ : ℝ) ^ (r - 1)) *
              (A i / √(Var[W i; P i])) ^ r := hdiv_pow
        _ ≤ bellCumulantConst r *
              ((((N_ub i : ℝ) / (M_ub i : ℝ)) ^ (1 / (m : ℝ)) * (M_ub i : ℝ)) ^ r) *
              (A i / √(Var[W i; P i])) ^ r := by
            have hbc : 0 ≤ bellCumulantConst r := (bellCumulantConst_pos (by omega)).le
            gcongr
        _ = bellCumulantConst r *
              (((N_ub i : ℝ) / (M_ub i : ℝ)) ^ (1 / (m : ℝ)) * (M_ub i : ℝ) * A i /
                √(Var[W i; P i])) ^ r := by
            rw [mul_assoc (bellCumulantConst r), ← mul_pow]; congr 2; ring
    have hpow_lim : Tendsto
        (fun i ↦ bellCumulantConst r *
          (((N_ub i : ℝ) / (M_ub i : ℝ)) ^ (1 / (m : ℝ)) * (M_ub i : ℝ) * A i /
            √(Var[W i; P i])) ^ r)
        l (𝓝 0) := by
      have h1 := (hlim.pow r).const_mul (bellCumulantConst r)
      rwa [zero_pow (by omega : r ≠ 0), mul_zero] at h1
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    simpa only [Real.norm_eq_abs] using
      squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) hbound hpow_lim
  exact ⟨hZ_meas, hZ_int, hZ_mean, hZ_var, hZ_cum⟩

/-- **Janson (1988) Theorem 2 (upper-bound form, all-moments convergence)**: for sums
`W i ω = ∑ v : V i, Y i v ω` along strong dependency graphs `G i` with a.e. bounds
`|Y i v ω| ≤ A i`, cardinality upper bounds `Fintype.card (V i) ≤ N_ub i`, and degree upper
bounds `≤ M_ub i` (`1 ≤ M_ub i`), if
`((N_ub i / M_ub i) ^ (1 / m) * M_ub i * A i / √(Var[W i; P i])) → 0` for some `m ≥ 1`, then
every `k`-th moment of `(W i - E[W i]) / √(Var[W i])` converges to the `k`-th moment of
`gaussianReal 0 1`. -/
theorem tendsto_integral_pow_gaussianReal_of_isStrongDependencyGraph_le
    {ι : Type*} {V Ω : ι → Type*} [∀ i, Fintype (V i)] [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {G : ∀ i, SimpleGraph (V i)} {Y : ∀ i, V i → Ω i → ℝ} {l : Filter ι}
    [l.IsCountablyGenerated]
    (hG : ∀ i, IsStrongDependencyGraph (G i) (Y i) (P i))
    {A : ι → ℝ} (hA0 : ∀ᶠ i in l, 0 ≤ A i)
    (hA : ∀ᶠ i in l, ∀ v : V i, ∀ᵐ ω ∂(P i), |Y i v ω| ≤ A i)
    (hvar : ∀ᶠ i in l, 0 < Var[fun ω ↦ ∑ v : V i, Y i v ω; P i])
    {N_ub M_ub : ι → ℕ} (hN : ∀ᶠ i in l, Fintype.card (V i) ≤ N_ub i)
    (hM1 : ∀ᶠ i in l, 1 ≤ M_ub i)
    (hdeg : ∀ᶠ i in l, ∀ v : V i, ({w : V i | (G i).Adj v w}).ncard ≤ M_ub i)
    {m : ℕ} (hm : 1 ≤ m)
    (hlim : Tendsto (fun i ↦ ((N_ub i : ℝ) / (M_ub i : ℝ)) ^ (1 / (m : ℝ)) *
      (M_ub i : ℝ) * A i / √(Var[fun ω ↦ ∑ v : V i, Y i v ω; P i])) l (𝓝 0))
    (k : ℕ) :
    Tendsto
      (fun i ↦ ∫ ω, ((∑ v : V i, Y i v ω -
        ∫ ω', ∑ v : V i, Y i v ω' ∂(P i)) /
          √(Var[fun ω ↦ ∑ v : V i, Y i v ω; P i])) ^ k ∂(P i))
      l (𝓝 (∫ x : ℝ, x ^ k ∂gaussianReal 0 1)) := by
  obtain ⟨_, hZ_int, hZ_mean, hZ_var, hZ_cum⟩ :=
    normalized_depGraph_cumulant_hypotheses hG hA0 hA hvar hN hM1 hdeg hm hlim
  exact tendsto_integral_pow_gaussianReal_of_diagCumulant_eventually_zero 1 (max m 3)
    hZ_int hZ_mean hZ_var hZ_cum k

/-- **Janson (1988) Theorem 2 (upper-bound form, convergence in distribution)**: under the
hypotheses of `tendsto_integral_pow_gaussianReal_of_isStrongDependencyGraph_le`, the standardized
sums `(W i - E[W i]) / √(Var[W i])` converge in distribution to `Z_lim` with law `gaussianReal 0 1`.
-/
theorem tendstoInDistribution_gaussianReal_of_isStrongDependencyGraph_le
    {ι Ω' : Type*} {V Ω : ι → Type*} [∀ i, Fintype (V i)] [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G : ∀ i, SimpleGraph (V i)} {Y : ∀ i, V i → Ω i → ℝ} {Z_lim : Ω' → ℝ} {l : Filter ι}
    [l.IsCountablyGenerated]
    (hG : ∀ i, IsStrongDependencyGraph (G i) (Y i) (P i))
    (hZ_lim : HasLaw Z_lim (gaussianReal 0 1) P')
    {A : ι → ℝ} (hA0 : ∀ᶠ i in l, 0 ≤ A i)
    (hA : ∀ᶠ i in l, ∀ v : V i, ∀ᵐ ω ∂(P i), |Y i v ω| ≤ A i)
    (hvar : ∀ᶠ i in l, 0 < Var[fun ω ↦ ∑ v : V i, Y i v ω; P i])
    {N_ub M_ub : ι → ℕ} (hN : ∀ᶠ i in l, Fintype.card (V i) ≤ N_ub i)
    (hM1 : ∀ᶠ i in l, 1 ≤ M_ub i)
    (hdeg : ∀ᶠ i in l, ∀ v : V i, ({w : V i | (G i).Adj v w}).ncard ≤ M_ub i)
    {m : ℕ} (hm : 1 ≤ m)
    (hlim : Tendsto (fun i ↦ ((N_ub i : ℝ) / (M_ub i : ℝ)) ^ (1 / (m : ℝ)) *
      (M_ub i : ℝ) * A i / √(Var[fun ω ↦ ∑ v : V i, Y i v ω; P i])) l (𝓝 0)) :
    TendstoInDistribution
      (fun i ω ↦ (∑ v : V i, Y i v ω - ∫ ω', ∑ v : V i, Y i v ω' ∂(P i)) /
        √(Var[fun ω ↦ ∑ v : V i, Y i v ω; P i]))
      l Z_lim P P' := by
  obtain ⟨hZ_meas, hZ_int, hZ_mean, hZ_var, hZ_cum⟩ :=
    normalized_depGraph_cumulant_hypotheses hG hA0 hA hvar hN hM1 hdeg hm hlim
  exact tendstoInDistribution_gaussianReal_of_diagCumulant_eventually_zero 1 (max m 3)
    hZ_meas hZ_lim hZ_int hZ_mean hZ_var hZ_cum

/-- **Janson (1988) Theorem 2 (exact-degree form, all-moments convergence)**: exact-cardinality
and `dependencyMaxDegree` version of
`tendsto_integral_pow_gaussianReal_of_isStrongDependencyGraph_le`. -/
theorem tendsto_integral_pow_gaussianReal_of_isStrongDependencyGraph
    {ι : Type*} {V Ω : ι → Type*} [∀ i, Fintype (V i)] [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {G : ∀ i, SimpleGraph (V i)} {Y : ∀ i, V i → Ω i → ℝ} {l : Filter ι}
    [l.IsCountablyGenerated]
    (hG : ∀ i, IsStrongDependencyGraph (G i) (Y i) (P i))
    {A : ι → ℝ} (hA0 : ∀ᶠ i in l, 0 ≤ A i)
    (hA : ∀ᶠ i in l, ∀ v : V i, ∀ᵐ ω ∂(P i), |Y i v ω| ≤ A i)
    (hvar : ∀ᶠ i in l, 0 < Var[fun ω ↦ ∑ v : V i, Y i v ω; P i])
    {m : ℕ} (hm : 1 ≤ m)
    (hlim : Tendsto (fun i ↦ ((Fintype.card (V i) : ℝ) / (dependencyMaxDegree (G i) : ℝ)) ^
      (1 / (m : ℝ)) * (dependencyMaxDegree (G i) : ℝ) * A i /
        √(Var[fun ω ↦ ∑ v : V i, Y i v ω; P i])) l (𝓝 0))
    (k : ℕ) :
    Tendsto
      (fun i ↦ ∫ ω, ((∑ v : V i, Y i v ω -
        ∫ ω', ∑ v : V i, Y i v ω' ∂(P i)) /
          √(Var[fun ω ↦ ∑ v : V i, Y i v ω; P i])) ^ k ∂(P i))
      l (𝓝 (∫ x : ℝ, x ^ k ∂gaussianReal 0 1)) := by
  refine tendsto_integral_pow_gaussianReal_of_isStrongDependencyGraph_le hG hA0 hA hvar
    (Eventually.of_forall fun _ ↦ le_rfl)
    (Eventually.of_forall fun i ↦ one_le_dependencyMaxDegree (G i))
    (Eventually.of_forall fun i v ↦ ?_) hm hlim k
  classical
  have h1 : ({w : V i | (G i).Adj v w}).ncard = (G i).degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset]
    congr 1; ext w; simp
  exact h1.symm ▸ degree_le_dependencyMaxDegree (G i) v

/-- **Janson (1988) Theorem 2 (exact-degree form, convergence in distribution)**: exact-cardinality
and `dependencyMaxDegree` version of
`tendstoInDistribution_gaussianReal_of_isStrongDependencyGraph_le`. -/
theorem tendstoInDistribution_gaussianReal_of_isStrongDependencyGraph
    {ι Ω' : Type*} {V Ω : ι → Type*} [∀ i, Fintype (V i)] [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G : ∀ i, SimpleGraph (V i)} {Y : ∀ i, V i → Ω i → ℝ} {Z_lim : Ω' → ℝ} {l : Filter ι}
    [l.IsCountablyGenerated]
    (hG : ∀ i, IsStrongDependencyGraph (G i) (Y i) (P i))
    (hZ_lim : HasLaw Z_lim (gaussianReal 0 1) P')
    {A : ι → ℝ} (hA0 : ∀ᶠ i in l, 0 ≤ A i)
    (hA : ∀ᶠ i in l, ∀ v : V i, ∀ᵐ ω ∂(P i), |Y i v ω| ≤ A i)
    (hvar : ∀ᶠ i in l, 0 < Var[fun ω ↦ ∑ v : V i, Y i v ω; P i])
    {m : ℕ} (hm : 1 ≤ m)
    (hlim : Tendsto (fun i ↦ ((Fintype.card (V i) : ℝ) / (dependencyMaxDegree (G i) : ℝ)) ^
      (1 / (m : ℝ)) * (dependencyMaxDegree (G i) : ℝ) * A i /
        √(Var[fun ω ↦ ∑ v : V i, Y i v ω; P i])) l (𝓝 0)) :
    TendstoInDistribution
      (fun i ω ↦ (∑ v : V i, Y i v ω - ∫ ω', ∑ v : V i, Y i v ω' ∂(P i)) /
        √(Var[fun ω ↦ ∑ v : V i, Y i v ω; P i]))
      l Z_lim P P' := by
  refine tendstoInDistribution_gaussianReal_of_isStrongDependencyGraph_le hG hZ_lim hA0 hA hvar
    (Eventually.of_forall fun _ ↦ le_rfl)
    (Eventually.of_forall fun i ↦ one_le_dependencyMaxDegree (G i))
    (Eventually.of_forall fun i v ↦ ?_) hm hlim
  classical
  have h1 : ({w : V i | (G i).Adj v w}).ncard = (G i).degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset]
    congr 1; ext w; simp
  exact h1.symm ▸ degree_le_dependencyMaxDegree (G i) v

end JansonTheoremTwo

/-! ### 3. Sharpness and Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness for Janson's Theorem 2: independent Rademacher sums
`W_n = ∑_{i < n+1} ω_i` with edgeless dependency graph `⊥`, `A = 1`, `M = 1`, and `m = 3`
satisfy `(N_n / M_n)^{1/3} M_n A_n / σ_n = (n + 1)^{-1/6} → 0` and converge in distribution and
all moments to `gaussianReal 0 1`. -/
theorem exists_tendstoInDistribution_bernoulli_dependencyGraph_witness :
    let Ω := fun n : ℕ ↦ Fin (n + 1) → ℝ
    let P : (n : ℕ) → Measure (Ω n) :=
      fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.Probability.rademacherMeasure
    let Y : (n : ℕ) → Fin (n + 1) → Ω n → ℝ := fun _ i ω ↦ ω i
    have : ∀ n, IsProbabilityMeasure (P n) := fun _ ↦ inferInstance
    (∀ n, IsStrongDependencyGraph (⊥ : SimpleGraph (Fin (n + 1))) (Y n) (P n)) ∧
      TendstoInDistribution
        (fun n ω ↦ (∑ i : Fin (n + 1), Y n i ω -
          ∫ ω', ∑ i : Fin (n + 1), Y n i ω' ∂(P n)) /
            √(Var[fun ω ↦ ∑ i : Fin (n + 1), Y n i ω; P n]))
        atTop id P (gaussianReal 0 1) ∧
      ∀ k : ℕ, Tendsto
        (fun n ↦ ∫ ω, ((∑ i : Fin (n + 1), Y n i ω -
          ∫ ω', ∑ i : Fin (n + 1), Y n i ω' ∂(P n)) /
            √(Var[fun ω ↦ ∑ i : Fin (n + 1), Y n i ω; P n])) ^ k ∂(P n))
        atTop (𝓝 (∫ x : ℝ, x ^ k ∂gaussianReal 0 1)) := by
  let Ω := fun n : ℕ ↦ Fin (n + 1) → ℝ
  let P : (n : ℕ) → Measure (Ω n) :=
    fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.Probability.rademacherMeasure
  let Y : (n : ℕ) → Fin (n + 1) → Ω n → ℝ := fun _ i ω ↦ ω i
  have (n : ℕ) : IsProbabilityMeasure (P n) := inferInstance
  have hG : ∀ n, IsStrongDependencyGraph (⊥ : SimpleGraph (Fin (n + 1))) (Y n) (P n) := by
    intro n
    rw [isStrongDependencyGraph_bot_iff]
    refine ⟨fun i ↦ measurable_pi_apply i, iIndepFun_pi fun _ ↦ aemeasurable_id⟩
  have hA : ∀ n (i : Fin (n + 1)), ∀ᵐ ω ∂(P n), |Y n i ω| ≤ (1 : ℝ) := by
    intro n i
    have hrad : ∀ᵐ x : ℝ ∂TauCeti.Probability.rademacherMeasure, |x| ≤ 1 := by
      rw [ae_iff, TauCeti.Probability.rademacherMeasure_eq]
      simp
    have hqmp := Measure.quasiMeasurePreserving_eval
      (fun _ : Fin (n + 1) ↦ TauCeti.Probability.rademacherMeasure) i
    exact hqmp.ae hrad
  have hvar_eq : ∀ n, Var[fun ω ↦ ∑ i : Fin (n + 1), Y n i ω; P n] = (n : ℝ) + 1 := by
    intro n
    have hmem : ∀ i : Fin (n + 1), MemLp (id : ℝ → ℝ) 2 TauCeti.Probability.rademacherMeasure :=
      fun _ ↦ MemLp.of_bound aestronglyMeasurable_id 1 (by
        rw [ae_iff, TauCeti.Probability.rademacherMeasure_eq]; simp)
    have hsum := variance_sum_pi (μ := fun _ : Fin (n + 1) ↦
      TauCeti.Probability.rademacherMeasure) (X := fun _ ↦ (id : ℝ → ℝ)) hmem
    have h1 : Var[id; TauCeti.Probability.rademacherMeasure] = 1 := by
      rw [variance_eq_sub (hmem 0)]
      simp only [id_eq, Pi.pow_apply, TauCeti.Probability.integral_id_rademacherMeasure,
        TauCeti.Probability.integral_pow_rademacherMeasure 2, show Even 2 by decide]
      norm_num
    have hsum_fn : (fun ω : Ω n ↦ ∑ i : Fin (n + 1), Y n i ω) =
        ∑ i : Fin (n + 1), fun ω : Ω n ↦ id (ω i) := by
      ext ω; simp [Y]
    rw [hsum_fn]
    change Var[∑ i : Fin (n + 1), fun ω ↦ id (ω i);
      Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.Probability.rademacherMeasure] = (n : ℝ) + 1
    rw [hsum]
    simp [h1]
  have hvar : ∀ᶠ n in atTop, 0 < Var[fun ω ↦ ∑ i : Fin (n + 1), Y n i ω; P n] :=
    Eventually.of_forall fun n ↦ by rw [hvar_eq n]; positivity
  have hlim : Tendsto (fun n ↦
      (((n + 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) ^ (1 / ((3 : ℕ) : ℝ)) * ((1 : ℕ) : ℝ) * (1 : ℝ) /
        √(Var[fun ω ↦ ∑ i : Fin (n + 1), Y n i ω; P n])) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦
        (((n + 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) ^ (1 / ((3 : ℕ) : ℝ)) * ((1 : ℕ) : ℝ) * (1 : ℝ) /
          √(Var[fun ω ↦ ∑ i : Fin (n + 1), Y n i ω; P n])) =
        fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(1 / 6 : ℝ)) := by
      ext n
      rw [hvar_eq n]
      have hn : 0 < (n : ℝ) + 1 := by positivity
      rw [Nat.cast_one, div_one, mul_one, mul_one, Nat.cast_add, Nat.cast_one,
        show ((3 : ℕ) : ℝ) = 3 by norm_num, Real.sqrt_eq_rpow, ← Real.rpow_sub hn]
      norm_num
    rw [heq]
    have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp ht
  refine ⟨hG,
    tendstoInDistribution_gaussianReal_of_isStrongDependencyGraph_le hG
      ⟨aemeasurable_id, Measure.map_id⟩ (Eventually.of_forall fun _ ↦ zero_le_one)
      (Eventually.of_forall hA) hvar
      (Eventually.of_forall fun _ ↦ by simp) (Eventually.of_forall fun _ ↦ le_rfl)
      (Eventually.of_forall fun _ _ ↦ by simp) (by omega : 1 ≤ 3) hlim,
    fun k ↦ tendsto_integral_pow_gaussianReal_of_isStrongDependencyGraph_le hG
      (Eventually.of_forall fun _ ↦ zero_le_one) (Eventually.of_forall hA) hvar
      (Eventually.of_forall fun _ ↦ by simp) (Eventually.of_forall fun _ ↦ le_rfl)
      (Eventually.of_forall fun _ _ ↦ by simp) (by omega : 1 ≤ 3) hlim k⟩

/-- Sharpness witness for Janson's Theorem 2: a single symmetric Rademacher variable at each `n`
(`N_n = 1, M_n = 1, A_n = 1, σ_n = 1`) has `(N_n / M_n)^{1/m} M_n A_n / σ_n = 1 ↛ 0` and fails
to converge in distribution to `gaussianReal 0 1`. -/
theorem exists_not_tendstoInDistribution_cubic_rademacher_witness :
    let P : (n : ℕ) → Measure ℝ := fun _ ↦ TauCeti.Probability.rademacherMeasure
    let Y : (n : ℕ) → Fin 1 → ℝ → ℝ := fun _ _ x ↦ x
    have : ∀ n, IsProbabilityMeasure (P n) := fun _ ↦ inferInstance
    (∀ n, IsStrongDependencyGraph (⊥ : SimpleGraph (Fin 1)) (Y n) (P n)) ∧
      (∀ n (m : ℕ), 1 ≤ m →
        ((Fintype.card (Fin 1) : ℝ) /
          (dependencyMaxDegree (⊥ : SimpleGraph (Fin 1)) : ℝ)) ^ (1 / (m : ℝ)) *
          (dependencyMaxDegree (⊥ : SimpleGraph (Fin 1)) : ℝ) * 1 /
          √(Var[fun ω ↦ ∑ v : Fin 1, Y n v ω; P n]) = 1) ∧
      ¬ TendstoInDistribution
          (fun n ω ↦ (∑ v : Fin 1, Y n v ω -
            ∫ ω', ∑ v : Fin 1, Y n v ω' ∂(P n)) /
              √(Var[fun ω ↦ ∑ v : Fin 1, Y n v ω; P n]))
          atTop id P (gaussianReal 0 1) := by
  let P : (n : ℕ) → Measure ℝ := fun _ ↦ TauCeti.Probability.rademacherMeasure
  let Y : (n : ℕ) → Fin 1 → ℝ → ℝ := fun _ _ x ↦ x
  have (n : ℕ) : IsProbabilityMeasure (P n) := inferInstance
  have hG : ∀ n, IsStrongDependencyGraph (⊥ : SimpleGraph (Fin 1)) (Y n) (P n) := by
    intro n
    rw [isStrongDependencyGraph_bot_iff]
    refine ⟨fun _ ↦ measurable_id, ?_⟩
    exact iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun S sets _ ↦ by
      rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
      · simp
      · have hS : S = {0} := by ext x; simp [Fin.eq_zero x, Fin.eq_zero v ▸ hv]
        subst hS; simp
  have hM1 : dependencyMaxDegree (⊥ : SimpleGraph (Fin 1)) = 1 := by
    rw [dependencyMaxDegree_def]
    simp
  have hvar1 : ∀ n, Var[fun ω ↦ ∑ v : Fin 1, Y n v ω; P n] = 1 := by
    intro n
    have hmem : MemLp (id : ℝ → ℝ) 2 TauCeti.Probability.rademacherMeasure :=
      MemLp.of_bound aestronglyMeasurable_id 1 (by
        rw [ae_iff, TauCeti.Probability.rademacherMeasure_eq]; simp)
    have hsum_id : (fun ω ↦ ∑ v : Fin 1, Y n v ω) = (id : ℝ → ℝ) := by
      ext ω; simp [Y]
    rw [hsum_id]
    change Var[id; TauCeti.Probability.rademacherMeasure] = 1
    rw [variance_eq_sub hmem]
    simp only [id_eq, Pi.pow_apply, TauCeti.Probability.integral_id_rademacherMeasure,
      TauCeti.Probability.integral_pow_rademacherMeasure 2, show Even 2 by decide]
    norm_num
  refine ⟨hG, fun n m _ ↦ ?_, fun h ↦ ?_⟩
  · rw [Fintype.card_fin, hM1, hvar1 n]
    simp
  · have hnorm : (fun n ω ↦ (∑ v : Fin 1, Y n v ω -
        ∫ ω', ∑ v : Fin 1, Y n v ω' ∂(P n)) /
          √(Var[fun ω ↦ ∑ v : Fin 1, Y n v ω; P n])) = fun _ ↦ id := by
      ext n ω
      have hvar_id : Var[id; TauCeti.Probability.rademacherMeasure] = 1 := by
        rw [← hvar1 n]
        congr 1
        ext ω
        simp [Y]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Y, P,
        TauCeti.Probability.integral_id_rademacherMeasure, sub_zero]
      change ω / √Var[id; TauCeti.Probability.rademacherMeasure] = id ω
      rw [hvar_id]
      simp
    rw [hnorm] at h
    let p₁ : ProbabilityMeasure ℝ := ⟨TauCeti.Probability.rademacherMeasure, inferInstance⟩
    let p₂ : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
    have hlim : Tendsto (fun _ : ℕ ↦ p₁) atTop (𝓝 p₂) := by
      simpa only [p₁, p₂, Measure.map_id] using h.tendsto
    have heq : p₁ = p₂ := tendsto_nhds_unique tendsto_const_nhds hlim
    have hmeas : TauCeti.Probability.rademacherMeasure = gaussianReal 0 1 :=
      congrArg ProbabilityMeasure.toMeasure heq
    have hgauss : HasGaussianLaw id TauCeti.Probability.rademacherMeasure := by
      rw [hmeas]
      exact IsGaussian.hasGaussianLaw_id
    exact not_hasGaussianLaw_rademacherMeasure hgauss

end Witnesses

end ProbabilityTheory
