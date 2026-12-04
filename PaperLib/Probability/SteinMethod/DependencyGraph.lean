module

public import PaperLib.Probability.Independence.DependencyGraph
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.Probability.SteinMethod.NormalEquation.Regularity
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Local Dependency Neighborhoods and Stein Wasserstein Normal Approximation

This module develops local dependency neighborhoods
(`ProbabilityTheory.IsPairDependencyNeighborhood`) for real-valued random families, bridges from
`ProbabilityTheory.IsStrongDependencyGraph` and mutual independence `ProbabilityTheory.iIndepFun`,
local-dependence second-moment and fourth-moment quadratic-variance inequalities, and the
Baldi–Rinott–Stein / Chen–Shao / Ross `1`-Wasserstein normal approximation bound under bounded
neighborhood degree.

## Main declarations

* `ProbabilityTheory.IsPairDependencyNeighborhood`,
  `ProbabilityTheory.isPairDependencyNeighborhood_iff`: symmetric closed dependency neighborhoods
  satisfying singleton-complement and pair-complement independence.
* `ProbabilityTheory.dependencyNeighborhood`,
  `ProbabilityTheory.IsStrongDependencyGraph.isPairDependencyNeighborhood`,
  `ProbabilityTheory.IsStrongDependencyGraph.isPairDependencyNeighborhood_of_adj`,
  `ProbabilityTheory.isPairDependencyNeighborhood_singleton_of_iIndepFun`: bridges from strong
  dependency graphs and mutually independent families.
* `ProbabilityTheory.IsPairDependencyNeighborhood.integral_sum_sq_eq`,
  `ProbabilityTheory.IsPairDependencyNeighborhood.integral_sum_centered_mul_sq_le`,
  `ProbabilityTheory.IsPairDependencyNeighborhood.integral_sum_neighborhood_mul_sub_sq_le`:
  local-dependence variance identity and fourth-moment quadratic-variance bounds.
* `IsPairDependencyNeighborhood.wassersteinEDist_one_sum_div_gaussianReal_le`,
  `IsPairDependencyNeighborhood.wassersteinEDist_one_sum_div_gaussianReal_le_ross`,
  `wassersteinEDist_one_sum_div_gaussianReal_le_of_iIndepFun`:
  `1`-Wasserstein normal approximation bounds under local dependence and mutual independence.
* `ProbabilityTheory.exists_nontrivial_localDependency_wasserstein_bound`,
  `ProbabilityTheory.exists_singleton_indep_not_isPairDependencyNeighborhood`: intended-domain
  non-vacuity witness and four-variable parity counterexample separating singleton-complement
  independence from pair-complement independence.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Local Dependency Neighborhoods and Graph Bridges -/

section Neighborhoods

variable {ι Ω : Type*} [MeasurableSpace Ω] {N : ι → Finset ι} {X : ι → Ω → ℝ} {P : Measure Ω}

/-- Symmetric closed dependency neighborhoods `(N i)` for a real random family `X : ι → Ω → ℝ`
under `P`: each `X i` is measurable, `i ∈ N i`, `j ∈ N i ↔ i ∈ N j`, each `X i` is independent of
`(X k)_{k ∉ N i}`, and each pair `(X i, X j)` is independent of `(X k)_{k ∉ N i ∧ k ∉ N j}`
(Baldi & Rinott 1989; Chen & Shao 2004; Ross 2011). -/
def IsPairDependencyNeighborhood (N : ι → Finset ι) (X : ι → Ω → ℝ)
    (P : Measure Ω := by volume_tac) : Prop :=
  (∀ i, Measurable (X i)) ∧ (∀ i, i ∈ N i) ∧ (∀ i j, j ∈ N i ↔ i ∈ N j) ∧
  (∀ i, IndepFun (X i) (fun ω (k : {k : ι // k ∉ N i}) ↦ X k.1 ω) P) ∧
  (∀ i j, IndepFun (fun ω ↦ (X i ω, X j ω))
    (fun ω (k : {k : ι // k ∉ N i ∧ k ∉ N j}) ↦ X k.1 ω) P)

/-- Definitional unfolding of `ProbabilityTheory.IsPairDependencyNeighborhood`. -/
theorem isPairDependencyNeighborhood_def (N : ι → Finset ι) (X : ι → Ω → ℝ) (P : Measure Ω) :
    IsPairDependencyNeighborhood N X P =
      ((∀ i, Measurable (X i)) ∧ (∀ i, i ∈ N i) ∧ (∀ i j, j ∈ N i ↔ i ∈ N j) ∧
        (∀ i, IndepFun (X i) (fun ω (k : {k : ι // k ∉ N i}) ↦ X k.1 ω) P) ∧
        (∀ i j, IndepFun (fun ω ↦ (X i ω, X j ω))
          (fun ω (k : {k : ι // k ∉ N i ∧ k ∉ N j}) ↦ X k.1 ω) P)) := by rfl

@[simp, grind =]
theorem isPairDependencyNeighborhood_iff :
    IsPairDependencyNeighborhood N X P ↔
      (∀ i, Measurable (X i)) ∧ (∀ i, i ∈ N i) ∧ (∀ i j, j ∈ N i ↔ i ∈ N j) ∧
        (∀ i, IndepFun (X i) (fun ω (k : {k : ι // k ∉ N i}) ↦ X k.1 ω) P) ∧
        (∀ i j, IndepFun (fun ω ↦ (X i ω, X j ω))
          (fun ω (k : {k : ι // k ∉ N i ∧ k ∉ N j}) ↦ X k.1 ω) P) := by rfl

theorem IsPairDependencyNeighborhood.measurable (h : IsPairDependencyNeighborhood N X P)
    (i : ι) : Measurable (X i) := h.1 i

theorem IsPairDependencyNeighborhood.mem_self (h : IsPairDependencyNeighborhood N X P)
    (i : ι) : i ∈ N i := h.2.1 i

theorem IsPairDependencyNeighborhood.mem_comm (h : IsPairDependencyNeighborhood N X P)
    {i j : ι} : j ∈ N i ↔ i ∈ N j := h.2.2.1 i j

theorem IsPairDependencyNeighborhood.nonempty (h : IsPairDependencyNeighborhood N X P)
    (i : ι) : (N i).Nonempty := ⟨i, h.mem_self i⟩

theorem IsPairDependencyNeighborhood.card_pos (h : IsPairDependencyNeighborhood N X P)
    (i : ι) : 1 ≤ (N i).card := Finset.one_le_card.mpr (h.nonempty i)

theorem IsPairDependencyNeighborhood.indepFun_compl (h : IsPairDependencyNeighborhood N X P)
    (i : ι) : IndepFun (X i) (fun ω (k : {k : ι // k ∉ N i}) ↦ X k.1 ω) P := h.2.2.2.1 i

theorem IsPairDependencyNeighborhood.indepFun_pair_compl (h : IsPairDependencyNeighborhood N X P)
    (i j : ι) : IndepFun (fun ω ↦ (X i ω, X j ω))
      (fun ω (k : {k : ι // k ∉ N i ∧ k ∉ N j}) ↦ X k.1 ω) P := h.2.2.2.2 i j

/-- Each `X i` is independent of `X j` whenever `j ∉ N i`. -/
theorem IsPairDependencyNeighborhood.indepFun_of_notMem (h : IsPairDependencyNeighborhood N X P)
    {i j : ι} (hij : j ∉ N i) : IndepFun (X i) (X j) P := by
  have hg : Measurable (fun f : ({k : ι // k ∉ N i} → ℝ) ↦ f ⟨j, hij⟩) :=
    measurable_pi_apply (⟨j, hij⟩ : {k : ι // k ∉ N i})
  simpa [Function.comp_def] using (h.indepFun_compl i).comp measurable_id hg

/-- Any pair `(X i, X j)` is independent of `(X k, X l)` when `k, l ∉ N i` and `k, l ∉ N j`. -/
theorem IsPairDependencyNeighborhood.indepFun_pair_of_notMem
    (h : IsPairDependencyNeighborhood N X P) {i j k l : ι}
    (hk : k ∉ N i ∧ k ∉ N j) (hl : l ∉ N i ∧ l ∉ N j) :
    IndepFun (fun ω ↦ (X i ω, X j ω)) (fun ω ↦ (X k ω, X l ω)) P := by
  have hg : Measurable (fun f : ({m : ι // m ∉ N i ∧ m ∉ N j} → ℝ) ↦ (f ⟨k, hk⟩, f ⟨l, hl⟩)) :=
    (measurable_pi_apply (⟨k, hk⟩ : {m : ι // m ∉ N i ∧ m ∉ N j})).prodMk
      (measurable_pi_apply (⟨l, hl⟩ : {m : ι // m ∉ N i ∧ m ∉ N j}))
  simpa [Function.comp_def] using (h.indepFun_pair_compl i j).comp measurable_id hg

/-- `X i` is independent of any finite partial sum `∑ j ∈ s, X j` supported outside `N i`. -/
theorem IsPairDependencyNeighborhood.indepFun_sum_of_forall_notMem
    (h : IsPairDependencyNeighborhood N X P) {i : ι} {s : Finset ι} (hs : ∀ j ∈ s, j ∉ N i) :
    IndepFun (X i) (fun ω ↦ ∑ j ∈ s, X j ω) P := by
  have hmeas : Measurable (fun g : ({k : ι // k ∉ N i} → ℝ) ↦
      ∑ j ∈ s.attach, g ⟨j.1, hs j.1 j.2⟩) :=
    Finset.measurable_sum s.attach fun j _ ↦
      measurable_pi_apply (⟨j.1, hs j.1 j.2⟩ : {k : ι // k ∉ N i})
  have heq : (fun ω ↦ ∑ j ∈ s, X j ω) =
      (fun g : ({k : ι // k ∉ N i} → ℝ) ↦ ∑ j ∈ s.attach, g ⟨j.1, hs j.1 j.2⟩) ∘
        (fun ω (k : {k : ι // k ∉ N i}) ↦ X k.1 ω) :=
    funext fun ω ↦ (Finset.sum_attach s fun j ↦ X j ω).symm
  simpa [Function.comp_def] using heq ▸ (h.indepFun_compl i).comp measurable_id hmeas

/-- Coordinatewise postcomposition by measurable real maps preserves
`IsPairDependencyNeighborhood`. -/
theorem IsPairDependencyNeighborhood.comp (h : IsPairDependencyNeighborhood N X P)
    {φ : ι → ℝ → ℝ} (hφ : ∀ i, Measurable (φ i)) :
    IsPairDependencyNeighborhood N (fun i ω ↦ φ i (X i ω)) P := by
  refine ⟨fun i ↦ (hφ i).comp (h.measurable i), h.mem_self, fun _ _ ↦ h.mem_comm,
    fun i ↦ ?_, fun i j ↦ ?_⟩
  · have hg : Measurable (fun (g : {k : ι // k ∉ N i} → ℝ) (k : {k : ι // k ∉ N i}) ↦
        φ k.1 (g k)) :=
      Measurable.of_eval fun k ↦ (hφ k.1).comp (measurable_pi_apply k)
    simpa [Function.comp_def] using (h.indepFun_compl i).comp (hφ i) hg
  · have hf : Measurable (fun p : ℝ × ℝ ↦ (φ i p.1, φ j p.2)) :=
      ((hφ i).comp measurable_fst).prodMk ((hφ j).comp measurable_snd)
    have hg : Measurable (fun (g : {k : ι // k ∉ N i ∧ k ∉ N j} → ℝ)
        (k : {k : ι // k ∉ N i ∧ k ∉ N j}) ↦ φ k.1 (g k)) :=
      Measurable.of_eval fun k ↦ (hφ k.1).comp (measurable_pi_apply k)
    simpa [Function.comp_def] using (h.indepFun_pair_compl i j).comp hf hg

/-- Coordinatewise scalar multiplication preserves `IsPairDependencyNeighborhood`. -/
theorem IsPairDependencyNeighborhood.const_mul (h : IsPairDependencyNeighborhood N X P)
    (c : ι → ℝ) : IsPairDependencyNeighborhood N (fun i ω ↦ c i * X i ω) P :=
  h.comp fun _ ↦ measurable_const.mul measurable_id

/-- Coordinatewise centering/translation preserves `IsPairDependencyNeighborhood`. -/
theorem IsPairDependencyNeighborhood.sub_const (h : IsPairDependencyNeighborhood N X P)
    (m : ι → ℝ) : IsPairDependencyNeighborhood N (fun i ω ↦ X i ω - m i) P :=
  h.comp fun _ ↦ measurable_id.sub measurable_const

/-- Enlarging neighborhoods monotonically to a symmetric family `N'` preserves
`IsPairDependencyNeighborhood`. -/
theorem IsPairDependencyNeighborhood.mono {N' : ι → Finset ι}
    (h : IsPairDependencyNeighborhood N X P) (hsub : ∀ i, N i ⊆ N' i)
    (hsym : ∀ i j, j ∈ N' i ↔ i ∈ N' j) : IsPairDependencyNeighborhood N' X P := by
  refine ⟨h.measurable, fun i ↦ hsub i (h.mem_self i), hsym, fun i ↦ ?_, fun i j ↦ ?_⟩
  · have hg : Measurable (fun (g : {k : ι // k ∉ N i} → ℝ) (k : {k : ι // k ∉ N' i}) ↦
        g ⟨k.1, fun hk ↦ k.2 (hsub i hk)⟩) :=
      Measurable.of_eval fun k ↦
        measurable_pi_apply (⟨k.1, fun hk ↦ k.2 (hsub i hk)⟩ : {k : ι // k ∉ N i})
    simpa [Function.comp_def] using (h.indepFun_compl i).comp measurable_id hg
  · have hg : Measurable (fun (g : {k : ι // k ∉ N i ∧ k ∉ N j} → ℝ)
        (k : {k : ι // k ∉ N' i ∧ k ∉ N' j}) ↦
        g ⟨k.1, ⟨fun h1 ↦ k.2.1 (hsub i h1), fun h2 ↦ k.2.2 (hsub j h2)⟩⟩) :=
      Measurable.of_eval fun k ↦ measurable_pi_apply
        (⟨k.1, ⟨fun h1 ↦ k.2.1 (hsub i h1), fun h2 ↦ k.2.2 (hsub j h2)⟩⟩ :
          {k : ι // k ∉ N i ∧ k ∉ N j})
    simpa [Function.comp_def] using (h.indepFun_pair_compl i j).comp measurable_id hg

/-- Closed dependency neighborhood `{j : ι | j = i ∨ G.Adj i j}` of vertex `i` in `G`. -/
noncomputable def dependencyNeighborhood [Fintype ι] (G : SimpleGraph ι) (i : ι) : Finset ι :=
  @Finset.filter ι (fun j ↦ j = i ∨ G.Adj i j) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `ProbabilityTheory.dependencyNeighborhood`. -/
theorem dependencyNeighborhood_def [Fintype ι] (G : SimpleGraph ι) (i : ι) :
    dependencyNeighborhood G i =
      @Finset.filter ι (fun j ↦ j = i ∨ G.Adj i j) (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
theorem mem_dependencyNeighborhood [Fintype ι] {G : SimpleGraph ι} {i j : ι} :
    j ∈ dependencyNeighborhood G i ↔ j = i ∨ G.Adj i j := by simp [dependencyNeighborhood]

/-- Any random field `Y` with strong dependency graph `G` on a probability space induces
`IsPairDependencyNeighborhood N (fun i ω ↦ φ i (Y i ω)) P` for every symmetric closed-neighborhood
cover `N : ι → Finset ι` containing `G`-neighbors, even on infinite index types `ι`. -/
theorem IsStrongDependencyGraph.isPairDependencyNeighborhood_of_adj {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {G : SimpleGraph ι} {Y : ∀ i, Ω → α i} [IsProbabilityMeasure P]
    (h : IsStrongDependencyGraph G Y P) (hrefl : ∀ i, i ∈ N i) (hsym : ∀ i j, j ∈ N i ↔ i ∈ N j)
    (hadj : ∀ i j, G.Adj i j → j ∈ N i) {φ : ∀ i, α i → ℝ} (hφ : ∀ i, Measurable (φ i)) :
    IsPairDependencyNeighborhood N (fun i ω ↦ φ i (Y i ω)) P := by
  let Z : ι → Ω → ℝ := fun i ω ↦ φ i (Y i ω)
  have hZ : IsStrongDependencyGraph G Z P := h.comp hφ
  refine ⟨hZ.measurable, hrefl, hsym, fun i ↦ ?_, fun i j ↦ ?_⟩
  · have hind := hZ.indep_blockSigma (U := {i}) (W := {k : ι | k ∉ N i})
      (Set.disjoint_singleton_left.mpr fun hi ↦ hi (hrefl i))
      (fun u hu w hw hg ↦ hw (hadj i w (Set.mem_singleton_iff.mp hu ▸ hg)))
    have hm1 : Measurable[TauCeti.Probability.blockSigma Z {i}] (Z i) :=
      TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (Set.mem_singleton i)
    have hk : ∀ k : {k : ι // k ∉ N i},
        Measurable[TauCeti.Probability.blockSigma Z {k : ι | k ∉ N i}] (fun ω ↦ Z k.1 ω) :=
      fun k ↦ TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) k.2
    have hm2 : Measurable[TauCeti.Probability.blockSigma Z {k : ι | k ∉ N i}]
        (fun ω (k : {k : ι // k ∉ N i}) ↦ Z k.1 ω) := by
      let : MeasurableSpace Ω := TauCeti.Probability.blockSigma Z {k : ι | k ∉ N i}
      exact measurable_pi_iff.mpr hk
    exact (IndepFun_iff_Indep _ _ _).mpr (indep_of_indep_of_le hind hm1.comap_le hm2.comap_le)
  · let W : Set ι := {k : ι | k ∉ N i ∧ k ∉ N j}
    have hdisj : Disjoint ({i, j} : Set ι) W := by
      rw [Set.disjoint_left]; rintro u (rfl | rfl) hw; exacts [hw.1 (hrefl u), hw.2 (hrefl u)]
    have hno : ∀ u ∈ ({i, j} : Set ι), ∀ w ∈ W, ¬ G.Adj u w := by
      rintro u (rfl | rfl) w hw hg; exacts [hw.1 (hadj u w hg), hw.2 (hadj u w hg)]
    have hind := hZ.indep_blockSigma hdisj hno
    have hm1 : Measurable[TauCeti.Probability.blockSigma Z {i, j}] (fun ω ↦ (Z i ω, Z j ω)) :=
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (Set.mem_insert i {j})).prodMk
        (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z)
          (Set.mem_insert_of_mem i (Set.mem_singleton j)))
    have hk : ∀ k : {k : ι // k ∉ N i ∧ k ∉ N j},
        Measurable[TauCeti.Probability.blockSigma Z W] (fun ω ↦ Z k.1 ω) :=
      fun k ↦ TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) k.2
    have hm2 : Measurable[TauCeti.Probability.blockSigma Z W]
        (fun ω (k : {k : ι // k ∉ N i ∧ k ∉ N j}) ↦ Z k.1 ω) := by
      let : MeasurableSpace Ω := TauCeti.Probability.blockSigma Z W
      exact measurable_pi_iff.mpr hk
    exact (IndepFun_iff_Indep _ _ _).mpr (indep_of_indep_of_le hind hm1.comap_le hm2.comap_le)

/-- On a finite index type `ι`, any random field `Y` with strong dependency graph `G` induces
`IsPairDependencyNeighborhood (dependencyNeighborhood G) (fun i ω ↦ φ i (Y i ω)) P`. -/
theorem IsStrongDependencyGraph.isPairDependencyNeighborhood [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {G : SimpleGraph ι} {Y : ∀ i, Ω → α i}
    (h : IsStrongDependencyGraph G Y P) {φ : ∀ i, α i → ℝ} (hφ : ∀ i, Measurable (φ i)) :
    IsPairDependencyNeighborhood (dependencyNeighborhood G) (fun i ω ↦ φ i (Y i ω)) P := by
  classical
  let Z : ι → Ω → ℝ := fun i ω ↦ φ i (Y i ω)
  have hZ : IsStrongDependencyGraph G Z P := h.comp hφ
  refine ⟨hZ.measurable, fun i ↦ by simp,
    fun i j ↦ by simp only [mem_dependencyNeighborhood, eq_comm, SimpleGraph.adj_comm],
    fun i ↦ ?_, fun i j ↦ ?_⟩
  · let B : Finset ι := Finset.univ.filter (· ∉ dependencyNeighborhood G i)
    have hadj : ∀ a ∈ ({i} : Finset ι), ∀ b ∈ B, ¬ G.Adj a b := fun a ha b hb hg ↦
      (Finset.mem_filter.mp hb).2
        (mem_dependencyNeighborhood.mpr (Or.inr (Finset.mem_singleton.mp ha ▸ hg)))
    have hA : Measurable (fun g : ({i} : Finset ι) → ℝ ↦ g ⟨i, Finset.mem_singleton_self i⟩) :=
      measurable_pi_apply (⟨i, Finset.mem_singleton_self i⟩ : ({i} : Finset ι))
    have hB : Measurable (fun (g : B → ℝ)
        (k : {k : ι // k ∉ dependencyNeighborhood G i}) ↦
        g ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ k.1, k.2⟩⟩) :=
      Measurable.of_eval fun k ↦
        measurable_pi_apply (⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ k.1, k.2⟩⟩ : B)
    simpa [Function.comp_def] using
      (hZ.indepFun_finset (Finset.disjoint_singleton_left.mpr (by simp [B])) hadj).comp hA hB
  · let B : Finset ι := Finset.univ.filter
      (fun k ↦ k ∉ dependencyNeighborhood G i ∧ k ∉ dependencyNeighborhood G j)
    have hAB : Disjoint ({i, j} : Finset ι) B := by
      rw [Finset.disjoint_left]; intro a ha hb
      rcases Finset.mem_insert.mp ha with rfl | hj
      · exact (Finset.mem_filter.mp hb).2.1 (by simp)
      · exact (Finset.mem_filter.mp hb).2.2 (by simp [Finset.mem_singleton.mp hj])
    have hadj : ∀ a ∈ ({i, j} : Finset ι), ∀ b ∈ B, ¬ G.Adj a b := by
      intro a ha b hb hg
      rcases Finset.mem_insert.mp ha with rfl | hj
      · exact (Finset.mem_filter.mp hb).2.1 (mem_dependencyNeighborhood.mpr (Or.inr hg))
      · exact (Finset.mem_filter.mp hb).2.2
          (mem_dependencyNeighborhood.mpr (Or.inr (Finset.mem_singleton.mp hj ▸ hg)))
    have hA : Measurable (fun g : ({i, j} : Finset ι) → ℝ ↦
        (g ⟨i, Finset.mem_insert_self i {j}⟩,
          g ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩)) :=
      (measurable_pi_apply (⟨i, Finset.mem_insert_self i {j}⟩ : ({i, j} : Finset ι))).prodMk
        (measurable_pi_apply
          (⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩ : ({i, j} : Finset ι)))
    have hB : Measurable (fun (g : B → ℝ)
        (k : {k : ι // k ∉ dependencyNeighborhood G i ∧ k ∉ dependencyNeighborhood G j}) ↦
        g ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ k.1, k.2⟩⟩) :=
      Measurable.of_eval fun k ↦
        measurable_pi_apply (⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ k.1, k.2⟩⟩ : B)
    simpa [Function.comp_def] using (hZ.indepFun_finset hAB hadj).comp hA hB

/-- Mutually independent measurable real random variables satisfy `IsPairDependencyNeighborhood`
with singleton neighborhoods `i ↦ {i}` (`D = 1`). -/
theorem isPairDependencyNeighborhood_singleton_of_iIndepFun [IsProbabilityMeasure P]
    (hmeas : ∀ i, Measurable (X i)) (hind : iIndepFun X P) :
    IsPairDependencyNeighborhood (fun i ↦ ({i} : Finset ι)) X P :=
  (isStrongDependencyGraph_bot_iff.mpr ⟨hmeas, hind⟩).isPairDependencyNeighborhood_of_adj
    (fun i ↦ Finset.mem_singleton_self i) (fun _ _ ↦ by simp [eq_comm])
    (fun _ _ hadj ↦ False.elim hadj) (fun _ ↦ measurable_id)

end Neighborhoods

/-! ### 2. Local-Dependence Variance and Fourth-Moment Quadratic Variance Bounds -/

section MomentBounds

variable {ι Ω : Type*} [MeasurableSpace Ω]

private lemma integrable_pow_four_of_memLp_four {P : Measure Ω} {Z : Ω → ℝ} (hZ : MemLp Z 4 P) :
    Integrable (fun ω ↦ (Z ω) ^ 4) P := by
  have h1 : Integrable (fun ω ↦ |Z ω| ^ (4 : ℝ)) P := by
    simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs] using
      hZ.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
  refine h1.congr (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [Real.rpow_ofNat, show |Z ω| ^ 4 = (|Z ω| ^ 2) ^ 2 by ring, sq_abs]
  ring

private lemma integrable_abs_cube_of_memLp_four {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ_meas : Measurable Z) (hZ : MemLp Z 4 P) :
    Integrable (fun ω ↦ |Z ω| ^ 3) P := by
  refine ((integrable_const (1 : ℝ)).add (integrable_pow_four_of_memLp_four hZ)).mono'
    (hZ_meas.norm.pow_const 3).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  have hu : 0 ≤ |Z ω| := abs_nonneg _
  have hu4 : |Z ω| ^ 4 = (Z ω) ^ 4 := by
    rw [show |Z ω| ^ 4 = (|Z ω| ^ 2) ^ 2 by ring, sq_abs]; ring
  rw [Real.norm_of_nonneg (pow_nonneg hu 3), Pi.add_apply, ← hu4]
  have h1 : 0 ≤ (|Z ω| - 1) ^ 2 * (|Z ω| ^ 2 + |Z ω|) := mul_nonneg (sq_nonneg _) (by positivity)
  nlinarith [sq_nonneg (|Z ω| - 1)]

private lemma memLp_two_mul_of_memLp_four {P : Measure Ω} {A B : Ω → ℝ}
    (hAm : Measurable A) (hBm : Measurable B) (hA : MemLp A 4 P) (hB : MemLp B 4 P) :
    MemLp (fun ω ↦ A ω * B ω) 2 P := by
  refine memLp_two_iff_integrable_sq (hAm.mul hBm).aestronglyMeasurable |>.mpr ?_
  refine (((integrable_pow_four_of_memLp_four hA).add
    (integrable_pow_four_of_memLp_four hB)).div_const 2).mono'
    ((hAm.mul hBm).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Pi.add_apply, Pi.mul_apply]
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg ((A ω) ^ 2 - (B ω) ^ 2)]

private lemma sum_sum_symm_eq [Fintype ι] {N : ι → Finset ι} (hsym : ∀ i j, j ∈ N i ↔ i ∈ N j)
    (f : ι → ℝ) : (∑ i, ∑ j ∈ N i, f j) = ∑ j, ((N j).card : ℝ) * f j := by
  classical
  calc (∑ i, ∑ j ∈ N i, f j)
      = ∑ i, ∑ j, if j ∈ N i then f j else 0 := Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = ∑ j, ∑ i, if i ∈ N j then f j else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by simp [hsym i j]
    _ = ∑ j, ((N j).card : ℝ) * f j := Finset.sum_congr rfl fun j _ ↦ by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
          nsmul_eq_mul]

/-- Local-dependence variance decomposition: if `X` is centered in `L²(P)` with local dependency
neighborhoods `N`, then `E[(∑ i, X i)²] = ∑ i, ∑ j ∈ N i, E[X i * X j]`. -/
theorem IsPairDependencyNeighborhood.integral_sum_sq_eq [Fintype ι] {N : ι → Finset ι}
    {X : ι → Ω → ℝ} {P : Measure Ω}
    (h : IsPairDependencyNeighborhood N X P) (h2 : ∀ i, MemLp (X i) 2 P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) :
    ∫ ω, (∑ i, X i ω) ^ 2 ∂P = ∑ i, ∑ j ∈ N i, ∫ ω, X i ω * X j ω ∂P := by
  have hint_mul : ∀ i j, Integrable (fun ω ↦ X i ω * X j ω) P :=
    fun i j ↦ (h2 i).integrable_mul (h2 j)
  rw [show (fun ω ↦ (∑ i, X i ω) ^ 2) = fun ω ↦ ∑ i, ∑ j, X i ω * X j ω by
      ext ω; rw [sq, Finset.sum_mul_sum],
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_mul i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint_mul i j]
  refine (Finset.sum_subset (Finset.subset_univ (N i)) fun j _ hj ↦ ?_).symm
  rw [(h.indepFun_of_notMem hj).integral_fun_mul_eq_mul_integral
    (h.measurable i).aestronglyMeasurable (h.measurable j).aestronglyMeasurable,
    hmean i, zero_mul]

/-- Weighted fourth-moment quadratic-variance bound for centered neighborhood products: for any
finite edge set `E : Finset (ι × ι)` with `∀ p ∈ E, p.2 ∈ N p.1`, real weights `w`, and degree
bound `∀ i, (N i).card ≤ D`,
`E[(∑ p ∈ E, w p (X p.1 X p.2 - E[X p.1 X p.2]))²] ≤ 2 D² ∑ p ∈ E, w p² (E[X p.1⁴] + E[X p.2⁴])`
(Baldi & Rinott 1989; Chen & Shao 2004; Ross 2011). -/
theorem IsPairDependencyNeighborhood.integral_sum_centered_mul_sq_le
    {N : ι → Finset ι} {X : ι → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsPairDependencyNeighborhood N X P) {E : Finset (ι × ι)} (hE : ∀ p ∈ E, p.2 ∈ N p.1)
    (w : ι × ι → ℝ) (h4 : ∀ i, MemLp (X i) 4 P) {D : ℕ} (hD : ∀ i, (N i).card ≤ D) :
    ∫ ω, (∑ p ∈ E, w p * (X p.1 ω * X p.2 ω - ∫ ω', X p.1 ω' * X p.2 ω' ∂P)) ^ 2 ∂P ≤
      2 * (D : ℝ) ^ 2 *
        ∑ p ∈ E, w p ^ 2 * (∫ ω, (X p.1 ω) ^ 4 ∂P + ∫ ω, (X p.2 ω) ^ 4 ∂P) := by
  classical
  have h4_int : ∀ i, Integrable (fun ω ↦ (X i ω) ^ 4) P := fun i ↦
    integrable_pow_four_of_memLp_four (h4 i)
  let μ : ι × ι → ℝ := fun p ↦ ∫ ω, X p.1 ω * X p.2 ω ∂P
  let Y : ι × ι → Ω → ℝ := fun p ω ↦ X p.1 ω * X p.2 ω - μ p
  have hmul2 : ∀ p : ι × ι, MemLp (fun ω ↦ X p.1 ω * X p.2 ω) 2 P := fun p ↦
    memLp_two_mul_of_memLp_four (h.measurable p.1) (h.measurable p.2) (h4 p.1) (h4 p.2)
  have hY2 : ∀ p, MemLp (Y p) 2 P := fun p ↦ (hmul2 p).sub (memLp_const (μ p))
  have hY_meas : ∀ p, Measurable (Y p) := fun p ↦
    ((h.measurable p.1).mul (h.measurable p.2)).sub measurable_const
  have hYY_int : ∀ p q, Integrable (fun ω ↦ (w p * Y p ω) * (w q * Y q ω)) P := fun p q ↦
    ((hY2 p).const_mul (w p)).integrable_mul ((hY2 q).const_mul (w q))
  let ov : (ι × ι) → (ι × ι) → Prop := fun p q ↦
    q.1 ∈ N p.1 ∨ q.1 ∈ N p.2 ∨ q.2 ∈ N p.1 ∨ q.2 ∈ N p.2
  have hov_symm : ∀ p q, ov p q ↔ ov q p := fun p q ↦ by
    dsimp only [ov]
    rw [h.mem_comm (i := p.1) (j := q.1), h.mem_comm (i := p.2) (j := q.1),
      h.mem_comm (i := p.1) (j := q.2), h.mem_comm (i := p.2) (j := q.2)]
    tauto
  have hzero_of_not_ov : ∀ p q, ¬ ov p q →
      ∫ ω, (w p * Y p ω) * (w q * Y q ω) ∂P = 0 := fun p q hnov ↦ by
    dsimp only [ov] at hnov; push Not at hnov; rcases hnov with ⟨hq11, hq12, hq21, hq22⟩
    have hf1 : Measurable (fun z : ℝ × ℝ ↦ w p * (z.1 * z.2 - μ p)) :=
      measurable_const.mul ((measurable_fst.mul measurable_snd).sub measurable_const)
    have hf2 : Measurable (fun z : ℝ × ℝ ↦ w q * (z.1 * z.2 - μ q)) :=
      measurable_const.mul ((measurable_fst.mul measurable_snd).sub measurable_const)
    have hindY : IndepFun (fun ω ↦ w p * Y p ω) (fun ω ↦ w q * Y q ω) P := by
      simpa [Function.comp_def, Y] using
        (h.indepFun_pair_of_notMem ⟨hq11, hq12⟩ ⟨hq21, hq22⟩).comp hf1 hf2
    have hmeanY : ∫ ω, Y p ω ∂P = 0 := by
      dsimp only [Y, μ]
      rw [integral_sub ((hmul2 p).integrable one_le_two) (integrable_const _), integral_const]
      simp [probReal_univ]
    rw [hindY.integral_fun_mul_eq_mul_integral
      (measurable_const.mul (hY_meas p)).aestronglyMeasurable
      (measurable_const.mul (hY_meas q)).aestronglyMeasurable,
      integral_const_mul, hmeanY, mul_zero, zero_mul]
  have hcard_ov : ∀ p ∈ E, ((E.filter (ov p)).card : ℝ) ≤ 4 * (D : ℝ) ^ 2 := fun p _ ↦ by
    let F : Finset ι → Finset (ι × ι) := fun s ↦ s.biUnion fun a ↦ (N a).image fun b ↦ (a, b)
    have hF : ∀ s : Finset ι, s.card ≤ D → (F s).card ≤ D ^ 2 := fun s hs ↦ by
      calc (F s).card ≤ ∑ a ∈ s, ((N a).image fun b ↦ (a, b)).card := Finset.card_biUnion_le
        _ ≤ ∑ _a ∈ s, D := Finset.sum_le_sum fun a _ ↦ Finset.card_image_le.trans (hD a)
        _ = s.card * D := by simp
        _ ≤ D ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right D hs
    have hsub : E.filter (ov p) ⊆ (F (N p.1) ∪ F (N p.2)) ∪
        ((F (N p.1)).image Prod.swap ∪ (F (N p.2)).image Prod.swap) := fun q hq ↦ by
      rcases Finset.mem_filter.mp hq with ⟨hqE, hov_pq⟩
      have hq12 : q.2 ∈ N q.1 := hE q hqE
      have hq21 : q.1 ∈ N q.2 := h.mem_comm.mp hq12
      rcases hov_pq with h1 | h2 | h3 | h4
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨q.1, h1, Finset.mem_image.mpr ⟨q.2, hq12, Prod.eta q⟩⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨q.1, h2, Finset.mem_image.mpr ⟨q.2, hq12, Prod.eta q⟩⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨(q.2, q.1), Finset.mem_biUnion.mpr ⟨q.2, h3, Finset.mem_image.mpr ⟨q.1, hq21, rfl⟩⟩,
            Prod.eta q⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(q.2, q.1), Finset.mem_biUnion.mpr ⟨q.2, h4, Finset.mem_image.mpr ⟨q.1, hq21, rfl⟩⟩,
            Prod.eta q⟩))
    have hnat : (E.filter (ov p)).card ≤ 4 * D ^ 2 := by
      calc (E.filter (ov p)).card ≤ _ := Finset.card_le_card hsub
        _ ≤ (F (N p.1) ∪ F (N p.2)).card +
            ((F (N p.1)).image Prod.swap ∪ (F (N p.2)).image Prod.swap).card :=
            Finset.card_union_le _ _
        _ ≤ (D ^ 2 + D ^ 2) + (D ^ 2 + D ^ 2) := Nat.add_le_add
            ((Finset.card_union_le _ _).trans (Nat.add_le_add (hF _ (hD p.1)) (hF _ (hD p.2))))
            ((Finset.card_union_le _ _).trans (Nat.add_le_add
              (Finset.card_image_le.trans (hF _ (hD p.1)))
              (Finset.card_image_le.trans (hF _ (hD p.2)))))
        _ = 4 * D ^ 2 := by ring
    exact_mod_cast hnat
  let V : ι × ι → ℝ := fun p ↦ w p ^ 2 * ∫ ω, (Y p ω) ^ 2 ∂P
  have hpair_le : ∀ p q, ∫ ω, (w p * Y p ω) * (w q * Y q ω) ∂P ≤ (V p + V q) / 2 := fun p q ↦ by
    have hp2 : Integrable (fun ω ↦ w p ^ 2 * (Y p ω) ^ 2) P :=
      (hY2 p).integrable_sq.const_mul (w p ^ 2)
    have hq2 : Integrable (fun ω ↦ w q ^ 2 * (Y q ω) ^ 2) P :=
      (hY2 q).integrable_sq.const_mul (w q ^ 2)
    have hpq : Integrable (fun ω ↦ (w p ^ 2 * (Y p ω) ^ 2 + w q ^ 2 * (Y q ω) ^ 2) / 2) P :=
      (Integrable.add hp2 hq2).div_const 2
    refine (integral_mono (hYY_int p q) hpq fun ω ↦ ?_).trans_eq ?_
    · dsimp only; nlinarith [sq_nonneg (w p * Y p ω - w q * Y q ω)]
    · rw [integral_div, integral_add hp2 hq2, integral_const_mul, integral_const_mul]
  have hexpand : ∫ ω, (∑ p ∈ E, w p * Y p ω) ^ 2 ∂P =
      ∑ p ∈ E, ∑ q ∈ E.filter (ov p), ∫ ω, (w p * Y p ω) * (w q * Y q ω) ∂P := by
    rw [show (fun ω ↦ (∑ p ∈ E, w p * Y p ω) ^ 2) =
        fun ω ↦ ∑ p ∈ E, ∑ q ∈ E, (w p * Y p ω) * (w q * Y q ω) by
          ext ω; rw [sq, Finset.sum_mul_sum],
      integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hYY_int p q]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [integral_finsetSum _ fun q _ ↦ hYY_int p q]
    exact (Finset.sum_subset (Finset.filter_subset (ov p) E) fun q hqE hqf ↦
      hzero_of_not_ov p q fun hov_pq ↦ hqf (Finset.mem_filter.mpr ⟨hqE, hov_pq⟩)).symm
  have hsym_sum : (∑ p ∈ E, ∑ q ∈ E.filter (ov p), V q) =
      ∑ p ∈ E, ∑ _q ∈ E.filter (ov p), V p := by
    calc (∑ p ∈ E, ∑ q ∈ E.filter (ov p), V q)
        = ∑ p ∈ E, ∑ q ∈ E, if ov p q then V q else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_filter _ _
      _ = ∑ q ∈ E, ∑ p ∈ E, if ov q p then V q else 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ by simp [hov_symm p q]
      _ = ∑ q ∈ E, ∑ _p ∈ E.filter (ov q), V q :=
          Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_filter _ _).symm
  have hV_bound : ∀ p, V p ≤ w p ^ 2 *
      ((∫ ω, (X p.1 ω) ^ 4 ∂P + ∫ ω, (X p.2 ω) ^ 4 ∂P) / 2) := fun p ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg (w p))
    have hmul_sq : Integrable (fun ω ↦ (X p.1 ω * X p.2 ω) ^ 2) P := (hmul2 p).integrable_sq
    have hmul_int : Integrable (fun ω ↦ X p.1 ω * X p.2 ω) P := (hmul2 p).integrable one_le_two
    have hlin_int : Integrable (fun ω ↦ 2 * μ p * (X p.1 ω * X p.2 ω)) P :=
      hmul_int.const_mul (2 * μ p)
    have hvar : ∫ ω, (Y p ω) ^ 2 ∂P ≤ ∫ ω, (X p.1 ω * X p.2 ω) ^ 2 ∂P := by
      have hpt : (fun ω ↦ (Y p ω) ^ 2) = fun ω ↦
          ((X p.1 ω * X p.2 ω) ^ 2 - 2 * μ p * (X p.1 ω * X p.2 ω)) + (μ p) ^ 2 := by
        ext ω; dsimp only [Y]; ring
      rw [hpt, integral_add (f := fun ω ↦ (X p.1 ω * X p.2 ω) ^ 2 - 2 * μ p * (X p.1 ω * X p.2 ω))
          (g := fun _ ↦ (μ p) ^ 2) (hmul_sq.sub hlin_int) (integrable_const _),
        integral_sub (f := fun ω ↦ (X p.1 ω * X p.2 ω) ^ 2)
          (g := fun ω ↦ 2 * μ p * (X p.1 ω * X p.2 ω)) hmul_sq hlin_int,
        integral_const_mul, integral_const]
      simp only [probReal_univ, one_smul]
      change _ - 2 * μ p * μ p + (μ p) ^ 2 ≤ _; nlinarith [sq_nonneg (μ p)]
    have h4_avg : Integrable (fun ω ↦ ((X p.1 ω) ^ 4 + (X p.2 ω) ^ 4) / 2) P :=
      (Integrable.add (h4_int p.1) (h4_int p.2)).div_const 2
    refine hvar.trans ((integral_mono hmul_sq h4_avg fun ω ↦ ?_).trans_eq
      (by rw [integral_div, integral_add (f := fun ω ↦ (X p.1 ω) ^ 4)
        (g := fun ω ↦ (X p.2 ω) ^ 4) (h4_int p.1) (h4_int p.2)]))
    dsimp only; nlinarith [sq_nonneg ((X p.1 ω) ^ 2 - (X p.2 ω) ^ 2)]
  calc ∫ ω, (∑ p ∈ E, w p * Y p ω) ^ 2 ∂P
      ≤ ∑ p ∈ E, ∑ q ∈ E.filter (ov p), (V p + V q) / 2 :=
        hexpand ▸ Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ hpair_le p q
    _ = ∑ p ∈ E, ((E.filter (ov p)).card : ℝ) * V p := by
        have h1 : (∑ p ∈ E, ∑ q ∈ E.filter (ov p), (V p + V q) / 2) =
            ((∑ p ∈ E, ∑ _q ∈ E.filter (ov p), V p) +
              ∑ p ∈ E, ∑ q ∈ E.filter (ov p), V q) / 2 := by
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          exact Finset.sum_congr rfl fun p _ ↦ by rw [← Finset.sum_add_distrib, Finset.sum_div]
        rw [h1, hsym_sum, add_self_div_two]
        exact Finset.sum_congr rfl fun p _ ↦ by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ E, (4 * (D : ℝ) ^ 2) *
          (w p ^ 2 * ((∫ ω, (X p.1 ω) ^ 4 ∂P + ∫ ω, (X p.2 ω) ^ 4 ∂P) / 2)) :=
        Finset.sum_le_sum fun p hp ↦ (mul_le_mul_of_nonneg_right (hcard_ov p hp)
          (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))).trans
          (mul_le_mul_of_nonneg_left (hV_bound p) (by positivity))
    _ = 2 * (D : ℝ) ^ 2 *
          ∑ p ∈ E, w p ^ 2 * (∫ ω, (X p.1 ω) ^ 4 ∂P + ∫ ω, (X p.2 ω) ^ 4 ∂P) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Unweighted fourth-moment quadratic-variance bound over all neighborhood pairs:
`E[(∑ i, ∑ j ∈ N i, (X i * X j - E[X i * X j]))²] ≤ 4 D³ ∑ i, E[X i⁴]`. -/
theorem IsPairDependencyNeighborhood.integral_sum_neighborhood_mul_sub_sq_le [Fintype ι]
    {N : ι → Finset ι} {X : ι → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsPairDependencyNeighborhood N X P) (h4 : ∀ i, MemLp (X i) 4 P) {D : ℕ}
    (hD : ∀ i, (N i).card ≤ D) :
    ∫ ω, (∑ i, ∑ j ∈ N i, (X i ω * X j ω - ∫ ω', X i ω' * X j ω' ∂P)) ^ 2 ∂P ≤
      4 * (D : ℝ) ^ 3 * ∑ i, ∫ ω, (X i ω) ^ 4 ∂P := by
  classical
  let E : Finset (ι × ι) := Finset.univ.biUnion fun i ↦ (N i).image fun j ↦ (i, j)
  have hE : ∀ p ∈ E, p.2 ∈ N p.1 := fun p hp ↦ by
    rcases Finset.mem_biUnion.mp hp with ⟨i, _, hj⟩
    rcases Finset.mem_image.mp hj with ⟨j, hjN, rfl⟩; exact hjN
  have hsum_E : ∀ g : ι × ι → ℝ, (∑ p ∈ E, g p) = ∑ i, ∑ j ∈ N i, g (i, j) := fun g ↦ by
    rw [Finset.sum_biUnion]
    · exact Finset.sum_congr rfl fun i _ ↦
        Finset.sum_image fun _ _ _ _ hp ↦ (Prod.mk.inj hp).2
    · intro i₁ _ i₂ _ hne s hs1 hs2 p hp
      rcases Finset.mem_image.mp (hs1 hp) with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp (hs2 hp) with ⟨_, _, hp2⟩
      exact False.elim (hne (Prod.mk.inj hp2).1.symm)
  have hmain := h.integral_sum_centered_mul_sq_le hE (fun _ ↦ 1) h4 hD
  simp only [one_mul, one_pow, hsum_E] at hmain
  refine hmain.trans ?_
  let m4 : ι → ℝ := fun i ↦ ∫ ω, (X i ω) ^ 4 ∂P
  have hm4_nn : ∀ i, 0 ≤ m4 i := fun i ↦ integral_nonneg fun ω ↦ by
    dsimp only; rw [show (X i ω) ^ 4 = ((X i ω) ^ 2) ^ 2 by ring]; exact sq_nonneg _
  have hsum4 : (∑ i, ∑ j ∈ N i, (m4 i + m4 j)) ≤ 2 * (D : ℝ) * ∑ i, m4 i := by
    have hsplit : (∑ i, ∑ j ∈ N i, (m4 i + m4 j)) =
        (∑ i, ((N i).card : ℝ) * m4 i) + ∑ j, ((N j).card : ℝ) * m4 j := by
      rw [show (∑ i, ∑ j ∈ N i, (m4 i + m4 j)) =
          (∑ i, ∑ _j ∈ N i, m4 i) + ∑ i, ∑ j ∈ N i, m4 j by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_add_distrib,
        sum_sum_symm_eq (fun _ _ ↦ h.mem_comm) m4]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_const, nsmul_eq_mul]
    have hle : (∑ i, ((N i).card : ℝ) * m4 i) ≤ (D : ℝ) * ∑ i, m4 i := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hD i)) (hm4_nn i)
    linarith
  exact (mul_le_mul_of_nonneg_left hsum4 (by positivity)).trans_eq (by ring)

end MomentBounds

/-! ### 3. Stein `1`-Wasserstein Normal Approximation under Local Dependence -/

section WassersteinBound

private lemma abs_sub_sub_mul_deriv_le_mul_sq {f : ℝ → ℝ} {C : ℝ}
    (hf : ContDiff ℝ 1 f) (hC : ∀ u v, |deriv f u - deriv f v| ≤ C * |u - v|) (x y : ℝ) :
    |f y - f x - (y - x) * deriv f x| ≤ (C / 2) * (y - x) ^ 2 := by
  have hbound (ε : ℝ) (hε : |ε| = 1) :
      ε * (f y - f x - (y - x) * deriv f x) ≤ (C / 2) * (y - x) ^ 2 := by
    let ψ : ℝ → ℝ := fun u ↦ (C / 2) * (u - x) ^ 2 - ε * (f u - f x - (u - x) * deriv f x)
    have hψ : ∀ u, HasDerivAt ψ (C * (u - x) - ε * (deriv f u - deriv f x)) u := fun u ↦
      (((((hasDerivAt_id' u).sub_const x).pow 2).const_mul (C / 2)).congr_deriv (by ring)).sub
        (((((hf.differentiable_one u).hasDerivAt.sub_const (f x)).sub
          (((hasDerivAt_id' u).sub_const x).mul_const (deriv f x))).congr_deriv (by ring)).const_mul
          ε)
    rcases le_total x y with hxy | hyx
    · have h0 := monotoneOn_of_deriv_nonneg (convex_Ici x)
        (Differentiable.continuous fun s ↦ (hψ s).differentiableAt).continuousOn
        (fun s _ ↦ (hψ s).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [interior_Ici] at hs; rw [(hψ s).deriv]
          have h1 := hC s x; rw [abs_of_pos (sub_pos.mpr hs)] at h1
          have h2 : |ε * (deriv f s - deriv f x)| ≤ C * (s - x) := by rwa [abs_mul, hε, one_mul]
          linarith [le_abs_self (ε * (deriv f s - deriv f x))]) self_mem_Ici hxy hxy
      dsimp only [ψ] at h0; linarith
    · have h0 := antitoneOn_of_deriv_nonpos (convex_Iic x)
        (Differentiable.continuous fun s ↦ (hψ s).differentiableAt).continuousOn
        (fun s _ ↦ (hψ s).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [interior_Iic] at hs; rw [(hψ s).deriv]
          have h1 := hC s x; rw [abs_of_neg (sub_neg.mpr hs)] at h1
          have h2 : |ε * (deriv f s - deriv f x)| ≤ -(C * (s - x)) := by
            rw [abs_mul, hε, one_mul]; linarith
          linarith [neg_abs_le (ε * (deriv f s - deriv f x))]) hyx self_mem_Iic hyx
      dsimp only [ψ] at h0; linarith
  exact abs_le.mpr ⟨by linarith [hbound (-1) (by norm_num)], by linarith [hbound 1 (by norm_num)]⟩

private lemma wassersteinEDist_one_map_gaussianReal_le_of_forall_lipschitzWith {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ}
    (hW : Measurable W) (hW_int : Integrable W P) {C : ℝ}
    (hC : ∀ h : ℝ → ℝ, LipschitzWith 1 h →
      |∫ x, h (W x) ∂P - ∫ z, h z ∂gaussianReal 0 1| ≤ C) :
    TauCeti.wassersteinEDist 1 (P.map W) (gaussianReal 0 1) ≤ ENNReal.ofReal C := by
  have hprob_W : IsProbabilityMeasure (P.map W) :=
    ⟨by rw [Measure.map_apply hW MeasurableSet.univ]; simp⟩
  have hmom_W : TauCeti.HasFiniteMoment 1 (P.map W) := by
    rw [TauCeti.hasFiniteMoment_map_iff_memLp_edist hW.aemeasurable 0]
    exact (memLp_congr_eNorm (measurable_edist_left.comp hW).aestronglyMeasurable
      hW_int.aestronglyMeasurable
      (.of_forall fun x ↦ by simp [eDist_eq_eNorm_sub])).2 (memLp_one_iff_integrable.mpr hW_int)
  have hγ_int : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  have hmom_γ : TauCeti.HasFiniteMoment 1 (gaussianReal 0 1) := by
    rw [TauCeti.hasFiniteMoment_iff_memLp_edist (x := (0 : ℝ))
      measurable_edist_right.aestronglyMeasurable]
    exact (memLp_congr_eNorm measurable_edist_right.aestronglyMeasurable
      hγ_int.aestronglyMeasurable
      (.of_forall fun x ↦ by simp [edist_comm, eDist_eq_eNorm_sub])).2
      (memLp_one_iff_integrable.mpr hγ_int)
  rw [TauCeti.wassersteinEDist_one_eq_iSup hmom_W hmom_γ]
  refine iSup₂_le fun h hh ↦ ENNReal.ofReal_le_ofReal ?_
  rw [integral_map hW.aemeasurable hh.continuous.aestronglyMeasurable]
  exact (le_abs_self _).trans (hC h hh)

private lemma normalSteinSol_lipschitzWith_one_bounds {g : ℝ → ℝ} (hg : LipschitzWith 1 g) :
    ContDiff ℝ 1 (normalSteinSol g) ∧ Measurable (normalSteinSol g) ∧
      Measurable (deriv (normalSteinSol g)) ∧ (∀ u, |normalSteinSol g u| ≤ 1) ∧
      (∀ u, |deriv (normalSteinSol g) u| ≤ sqrt (2 / π)) ∧
      (∀ u v, |deriv (normalSteinSol g) u - deriv (normalSteinSol g) v| ≤ 2 * |u - v|) := by
  have hc1 := contDiff_one_normalSteinSol_of_lipschitzWith hg
  exact ⟨hc1, hc1.continuous.measurable, (hc1.continuous_deriv le_rfl).measurable,
    fun u ↦ by simpa only [NNReal.coe_one] using abs_normalSteinSol_le_of_lipschitzWith hg u,
    fun u ↦ by simpa only [NNReal.coe_one, mul_one] using
      abs_deriv_normalSteinSol_le_sqrt_two_div_pi_of_lipschitzWith hg u,
    fun u v ↦ by simpa only [NNReal.coe_one, mul_one] using
      abs_deriv_normalSteinSol_sub_le_of_lipschitzWith hg u v⟩

private lemma integral_sub_gaussianReal_eq_normalSteinSol {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ} (hW : Measurable W)
    (hW_int : Integrable W P) {g : ℝ → ℝ} (hg : LipschitzWith 1 g) :
    ∫ x, g (W x) ∂P - ∫ z, g z ∂gaussianReal 0 1 =
      ∫ x, deriv (normalSteinSol g) (W x) ∂P - ∫ x, W x * normalSteinSol g (W x) ∂P := by
  let f : ℝ → ℝ := normalSteinSol g
  obtain ⟨_, hf_meas, hdf_meas, hf_bdd, hdf_bdd, _⟩ := normalSteinSol_lipschitzWith_one_bounds hg
  have hgW_int : Integrable (fun x ↦ g (W x)) P := by
    refine ((integrable_const |g 0|).add (hW_int.norm.const_mul 1)).mono'
      (hg.continuous.measurable.comp hW).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    have hlip := hg.dist_le_mul (W x) 0
    simp only [Real.dist_eq, sub_zero, NNReal.coe_one, one_mul, Pi.add_apply, Real.norm_eq_abs]
      at hlip ⊢
    linarith [abs_sub_abs_le_abs_sub (g (W x)) (g 0)]
  have hdfW_int : Integrable (fun x ↦ deriv f (W x)) P :=
    Integrable.of_bound (hdf_meas.comp hW).aestronglyMeasurable (sqrt (2 / π))
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hdf_bdd (W x))
  have hWf_int : Integrable (fun x ↦ W x * f (W x)) P :=
    (hW_int.norm.const_mul 1).mono' (hW.mul (hf_meas.comp hW)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, one_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hf_bdd (W x)))
  calc ∫ x, g (W x) ∂P - ∫ z, g z ∂gaussianReal 0 1
      = ∫ x, (g (W x) - ∫ z, g z ∂gaussianReal 0 1) ∂P := by
        rw [integral_sub hgW_int (integrable_const _), integral_const]; simp [probReal_univ]
    _ = ∫ x, (deriv f (W x) - W x * f (W x)) ∂P :=
        integral_congr_ae (Eventually.of_forall fun x ↦
          (normalSteinOp_normalSteinSol_of_lipschitzWith hg (W x)).symm)
    _ = ∫ x, deriv f (W x) ∂P - ∫ x, W x * f (W x) ∂P := integral_sub hdfW_int hWf_int

private lemma sum_abs_mul_sum_sq_le_cube {ι : Type*} [Fintype ι] {N : ι → Finset ι}
    (hsym : ∀ i j, j ∈ N i ↔ i ∈ N j) {D : ℕ} (hD : ∀ i, (N i).card ≤ D) (y : ι → ℝ) :
    (∑ i, |y i| * (∑ j ∈ N i, y j) ^ 2) ≤ (D : ℝ) ^ 2 * ∑ i, |y i| ^ 3 := by
  have hcs : ∀ i, (∑ j ∈ N i, y j) ^ 2 ≤ (D : ℝ) * ∑ j ∈ N i, |y j| ^ 2 := fun i ↦ by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (N i) (fun _ ↦ (1 : ℝ)) y
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    refine h1.trans ?_
    simp_rw [sq_abs]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hD i))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hyoung : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a * b ^ 2 ≤ (a ^ 3 + 2 * b ^ 3) / 3 := fun a b ha hb ↦ by
    have h1 : 0 ≤ (a + 2 * b) * (a - b) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  calc (∑ i, |y i| * (∑ j ∈ N i, y j) ^ 2)
      ≤ ∑ i, |y i| * ((D : ℝ) * ∑ j ∈ N i, |y j| ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hcs i) (abs_nonneg _)
    _ = (D : ℝ) * ∑ i, ∑ j ∈ N i, |y i| * |y j| ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [← mul_assoc, mul_comm |y i| (D : ℝ), mul_assoc, Finset.mul_sum]
    _ ≤ (D : ℝ) * ∑ i, ∑ j ∈ N i, (|y i| ^ 3 + 2 * |y j| ^ 3) / 3 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          hyoung _ _ (abs_nonneg _) (abs_nonneg _)) (Nat.cast_nonneg D)
    _ ≤ (D : ℝ) * ((D : ℝ) * ∑ i, |y i| ^ 3) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg D)
        have hsplit : (∑ i, ∑ j ∈ N i, (|y i| ^ 3 + 2 * |y j| ^ 3) / 3) =
            ((∑ i, ((N i).card : ℝ) * |y i| ^ 3) +
              2 * ∑ j, ((N j).card : ℝ) * |y j| ^ 3) / 3 := by
          have h1 : (∑ i, ∑ j ∈ N i, (|y i| ^ 3 + 2 * |y j| ^ 3) / 3) =
              ((∑ i, ∑ _j ∈ N i, |y i| ^ 3) + 2 * ∑ i, ∑ j ∈ N i, |y j| ^ 3) / 3 := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.mul_sum]
          rw [h1, sum_sum_symm_eq hsym fun j ↦ |y j| ^ 3]
          congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_const, nsmul_eq_mul]
        have hle : (∑ i, ((N i).card : ℝ) * |y i| ^ 3) ≤ (D : ℝ) * ∑ i, |y i| ^ 3 := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (hD i)) (pow_nonneg (abs_nonneg _) 3)
        linarith
    _ = (D : ℝ) ^ 2 * ∑ i, |y i| ^ 3 := by ring

private lemma integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Ω → ℝ} (hU2 : MemLp U 2 P) :
    ∫ ω, |U ω| ∂P ≤ sqrt (∫ ω, (U ω) ^ 2 ∂P) := by
  have hU_abs : Integrable (fun ω ↦ |U ω|) P := by
    simpa only [Real.norm_eq_abs] using (hU2.integrable one_le_two).norm
  have hU_sq : Integrable (fun ω ↦ (U ω) ^ 2) P := hU2.integrable_sq
  set m := ∫ ω, |U ω| ∂P
  have hlin : Integrable (fun ω ↦ 2 * m * |U ω|) P := hU_abs.const_mul (2 * m)
  have hnn : 0 ≤ ∫ ω, (|U ω| - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hpt : (fun ω ↦ (|U ω| - m) ^ 2) =
      fun ω ↦ ((U ω) ^ 2 - 2 * m * |U ω|) + m ^ 2 := by
    ext ω; rw [← sq_abs (U ω)]; ring
  rw [hpt, integral_add (f := fun ω ↦ (U ω) ^ 2 - 2 * m * |U ω|) (g := fun _ ↦ m ^ 2)
      (hU_sq.sub hlin) (integrable_const _),
    integral_sub (f := fun ω ↦ (U ω) ^ 2) (g := fun ω ↦ 2 * m * |U ω|) hU_sq hlin,
    integral_const_mul, integral_const] at hnn
  simp only [probReal_univ, one_smul] at hnn
  exact le_sqrt_of_sq_le (by change 0 ≤ (∫ ω, (U ω) ^ 2 ∂P) - 2 * m * m + m ^ 2 at hnn; nlinarith)

private lemma wassersteinEDist_one_sum_gaussianReal_le_of_var_one {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {N : ι → Finset ι} {Y : ι → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsPairDependencyNeighborhood N Y P) (h4 : ∀ i, MemLp (Y i) 4 P)
    (hmean : ∀ i, ∫ ω, Y i ω ∂P = 0) {D : ℕ} (hD : ∀ i, (N i).card ≤ D)
    (hvar1 : ∫ ω, (∑ i, Y i ω) ^ 2 ∂P = 1) :
    TauCeti.wassersteinEDist 1 (P.map (fun ω ↦ ∑ i, Y i ω)) (gaussianReal 0 1) ≤
      ENNReal.ofReal ((D : ℝ) ^ 2 * ∑ i, ∫ ω, |Y i ω| ^ 3 ∂P +
        sqrt 8 * (D : ℝ) ^ ((3 : ℝ) / 2) / sqrt π *
          sqrt (∑ i, ∫ ω, (Y i ω) ^ 4 ∂P)) := by
  classical
  have h2 : ∀ i, MemLp (Y i) 2 P := fun i ↦ (h4 i).mono_exponent (by norm_num)
  have h1_int : ∀ i, Integrable (Y i) P := fun i ↦ (h2 i).integrable one_le_two
  have h3_int : ∀ i, Integrable (fun ω ↦ |Y i ω| ^ 3) P := fun i ↦
    integrable_abs_cube_of_memLp_four (h.measurable i) (h4 i)
  let W : Ω → ℝ := fun ω ↦ ∑ i, Y i ω
  have hW_meas : Measurable W := Finset.measurable_sum Finset.univ fun i _ ↦ h.measurable i
  refine wassersteinEDist_one_map_gaussianReal_le_of_forall_lipschitzWith hW_meas
    (integrable_finsetSum Finset.univ fun i _ ↦ h1_int i) fun g hg ↦ ?_
  set f : ℝ → ℝ := normalSteinSol g
  obtain ⟨hf_c1, hf_meas, hdf_meas, hf_bdd, hdf_bdd, hdf_lip⟩ :=
    normalSteinSol_lipschitzWith_one_bounds hg
  let Z : ι → Ω → ℝ := fun i ω ↦ ∑ j ∈ N i, Y j ω
  let Wc : ι → Ω → ℝ := fun i ω ↦ ∑ j ∈ Finset.univ.filter (· ∉ N i), Y j ω
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦ Finset.measurable_sum _ fun j _ ↦ h.measurable j
  have hWc_meas : ∀ i, Measurable (Wc i) := fun i ↦ Finset.measurable_sum _ fun j _ ↦ h.measurable j
  have hYZ_int : ∀ i, Integrable (fun ω ↦ Y i ω * Z i ω) P := fun i ↦
    (h2 i).integrable_mul (memLp_finsetSum (N i) fun j _ ↦ h2 j)
  let R : ι → Ω → ℝ := fun i ω ↦ f (Wc i ω) - f (W ω) + Z i ω * deriv f (W ω)
  have hR_bdd : ∀ i ω, |R i ω| ≤ (Z i ω) ^ 2 := fun i ω ↦ by
    have hstep := abs_sub_sub_mul_deriv_le_mul_sq hf_c1 hdf_lip (W ω) (Wc i ω)
    have hsplit : W ω = Wc i ω + Z i ω := by
      dsimp only [W, Wc, Z]
      have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ j ∈ N i)
        (fun j ↦ Y j ω)).symm
      rwa [show Finset.univ.filter (fun j ↦ j ∈ N i) = N i by ext; simp, add_comm] at h1
    rw [show Wc i ω - W ω = -Z i ω by linarith] at hstep
    have h1 : R i ω = f (Wc i ω) - f (W ω) - (-Z i ω) * deriv f (W ω) := by dsimp only [R]; ring
    have h2 : (2 : ℝ) / 2 * (-Z i ω) ^ 2 = (Z i ω) ^ 2 := by ring
    rw [h1]; exact h2 ▸ hstep
  have hcube_sum_int : Integrable (fun ω ↦ (D : ℝ) ^ 2 * ∑ k, |Y k ω| ^ 3) P :=
    (integrable_finsetSum Finset.univ fun k _ ↦ h3_int k).const_mul _
  have hYR_int : ∀ i, Integrable (fun ω ↦ Y i ω * R i ω) P := fun i ↦
    hcube_sum_int.mono' ((h.measurable i).mul
      (((hf_meas.comp (hWc_meas i)).sub (hf_meas.comp hW_meas)).add
        ((hZ_meas i).mul (hdf_meas.comp hW_meas)))).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact ((mul_le_mul_of_nonneg_left (hR_bdd i ω) (abs_nonneg _)).trans
          (Finset.single_le_sum (f := fun j ↦ |Y j ω| * (Z j ω) ^ 2)
            (fun _ _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
            (Finset.mem_univ i))).trans
          (sum_abs_mul_sum_sq_le_cube (fun _ _ ↦ h.mem_comm) hD fun k ↦ Y k ω))
  have hYf_int : ∀ i (V : Ω → ℝ), Measurable V → Integrable (fun ω ↦ Y i ω * f (V ω)) P :=
    fun i V hV ↦ ((h1_int i).norm.const_mul 1).mono'
      ((h.measurable i).mul (hf_meas.comp hV)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, one_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hf_bdd (V ω)))
  have hdfYZ_int : ∀ i, Integrable (fun ω ↦ deriv f (W ω) * (Y i ω * Z i ω)) P := fun i ↦
    ((hYZ_int i).norm.const_mul (sqrt (2 / π))).mono'
      ((hdf_meas.comp hW_meas).mul ((h.measurable i).mul (hZ_meas i))).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hdf_bdd (W ω)) (abs_nonneg _))
  have hWf_eq : ∫ ω, W ω * f (W ω) ∂P =
      (∫ ω, deriv f (W ω) * (∑ i, Y i ω * Z i ω) ∂P) - ∫ ω, ∑ i, Y i ω * R i ω ∂P := by
    rw [show (fun ω ↦ W ω * f (W ω)) = fun ω ↦ ∑ i, Y i ω * f (W ω) by
        ext ω; simp [W, Finset.sum_mul],
      integral_finsetSum _ fun i _ ↦ hYf_int i W hW_meas]
    have hterm : ∀ i, ∫ ω, Y i ω * f (W ω) ∂P =
        ∫ ω, deriv f (W ω) * (Y i ω * Z i ω) ∂P - ∫ ω, Y i ω * R i ω ∂P := fun i ↦ by
      have hind : IndepFun (Y i) (fun ω ↦ f (Wc i ω)) P := by
        simpa only [Function.comp_def, id_eq, Wc] using
          (h.indepFun_sum_of_forall_notMem fun _ hj ↦ (Finset.mem_filter.mp hj).2).comp
            measurable_id hf_meas
      have hzero : ∫ ω, Y i ω * f (Wc i ω) ∂P = 0 := by
        rw [hind.integral_fun_mul_eq_mul_integral (h.measurable i).aestronglyMeasurable
          (hf_meas.comp (hWc_meas i)).aestronglyMeasurable, hmean i, zero_mul]
      rw [← sub_zero (∫ ω, Y i ω * f (W ω) ∂P), ← hzero,
        ← integral_sub (hYf_int i W hW_meas) (hYf_int i (Wc i) (hWc_meas i)),
        show (fun ω ↦ Y i ω * f (W ω) - Y i ω * f (Wc i ω)) =
          fun ω ↦ deriv f (W ω) * (Y i ω * Z i ω) - Y i ω * R i ω by ext ω; dsimp only [R]; ring,
        integral_sub (hdfYZ_int i) (hYR_int i)]
    simp_rw [hterm, Finset.sum_sub_distrib, ← integral_finsetSum _ fun i _ ↦ hdfYZ_int i,
      ← integral_finsetSum _ fun i _ ↦ hYR_int i]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp only; rw [Finset.mul_sum])
  have hdfW_int : Integrable (fun ω ↦ deriv f (W ω)) P :=
    Integrable.of_bound (hdf_meas.comp hW_meas).aestronglyMeasurable (sqrt (2 / π))
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hdf_bdd (W ω))
  have hdf_sum_int : Integrable (fun ω ↦ deriv f (W ω) * ∑ i, Y i ω * Z i ω) P :=
    (integrable_finsetSum _ fun i _ ↦ hdfYZ_int i).congr
      (Eventually.of_forall fun ω ↦ (Finset.mul_sum _ _ _).symm)
  let U : Ω → ℝ := fun ω ↦ ∑ i, ∑ j ∈ N i, (Y i ω * Y j ω - ∫ ω', Y i ω' * Y j ω' ∂P)
  have hU_eq : ∀ ω, (1 : ℝ) - (∑ i, Y i ω * Z i ω) = -U ω := fun ω ↦ by
    have h1 := hvar1.symm.trans (h.integral_sum_sq_eq h2 hmean)
    have h2 : (∑ i, Y i ω * Z i ω) = ∑ i, ∑ j ∈ N i, Y i ω * Y j ω :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp only [Z]; rw [Finset.mul_sum]
    dsimp only [U]; simp_rw [Finset.sum_sub_distrib]; linarith
  have hU2 : MemLp U 2 P := memLp_finsetSum _ fun i _ ↦ memLp_finsetSum _ fun j _ ↦
    (memLp_two_mul_of_memLp_four (h.measurable i) (h.measurable j) (h4 i) (h4 j)).sub
      (memLp_const _)
  have hdecomp : ∫ ω, g (W ω) ∂P - ∫ z, g z ∂gaussianReal 0 1 =
      (∫ ω, deriv f (W ω) * (1 - ∑ i, Y i ω * Z i ω) ∂P) + ∫ ω, ∑ i, Y i ω * R i ω ∂P := by
    rw [integral_sub_gaussianReal_eq_normalSteinSol hW_meas
      (integrable_finsetSum _ fun i _ ↦ h1_int i) hg, hWf_eq]
    have h1 : ∫ ω, deriv f (W ω) ∂P - ∫ ω, deriv f (W ω) * (∑ i, Y i ω * Z i ω) ∂P =
        ∫ ω, deriv f (W ω) * (1 - ∑ i, Y i ω * Z i ω) ∂P := by
      rw [← integral_sub hdfW_int hdf_sum_int]
      exact integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp only; ring)
    linarith
  have hterm2_le : |∫ ω, ∑ i, Y i ω * R i ω ∂P| ≤
      (D : ℝ) ^ 2 * ∑ i, ∫ ω, |Y i ω| ^ 3 ∂P := by
    refine ((Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
      (integral_mono (integrable_finsetSum _ fun i _ ↦ hYR_int i).norm hcube_sum_int fun ω ↦
        (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans
          (sum_abs_mul_sum_sq_le_cube (fun _ _ ↦ h.mem_comm) hD fun k ↦ Y k ω)))).trans_eq
      (by rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ h3_int i])
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hR_bdd i ω) (abs_nonneg _)
  have hterm1_le : |∫ ω, deriv f (W ω) * (1 - ∑ i, Y i ω * Z i ω) ∂P| ≤
      sqrt 8 * (D : ℝ) ^ ((3 : ℝ) / 2) / sqrt π * sqrt (∑ i, ∫ ω, (Y i ω) ^ 4 ∂P) := by
    have hD_rpow : sqrt ((D : ℝ) ^ 3) = (D : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [sqrt_eq_rpow, ← rpow_natCast (D : ℝ) 3, ← rpow_mul (Nat.cast_nonneg D)]; norm_num
    calc |∫ ω, deriv f (W ω) * (1 - ∑ i, Y i ω * Z i ω) ∂P|
        ≤ ∫ ω, sqrt (2 / π) * |U ω| ∂P :=
          (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
            (integral_mono ((hdfW_int.sub hdf_sum_int).congr
              (Eventually.of_forall fun ω ↦ by simp only [Pi.sub_apply]; ring)).norm
              ((hU2.integrable one_le_two).norm.const_mul _) fun ω ↦ by
                simp only [Real.norm_eq_abs, abs_mul, hU_eq ω, abs_neg]
                exact mul_le_mul_of_nonneg_right (hdf_bdd (W ω)) (abs_nonneg _))
      _ ≤ sqrt (2 / π) * sqrt (4 * (D : ℝ) ^ 3 * ∑ i, ∫ ω, (Y i ω) ^ 4 ∂P) := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left ((integral_abs_le_sqrt_integral_sq hU2).trans
            (sqrt_le_sqrt (h.integral_sum_neighborhood_mul_sub_sq_le h4 hD))) (sqrt_nonneg _)
      _ = sqrt 8 * (D : ℝ) ^ ((3 : ℝ) / 2) / sqrt π * sqrt (∑ i, ∫ ω, (Y i ω) ^ 4 ∂P) := by
          rw [sqrt_div zero_le_two, sqrt_mul (by positivity : (0 : ℝ) ≤ 4 * (D : ℝ) ^ 3),
            sqrt_mul (by positivity : (0 : ℝ) ≤ 4), show (8 : ℝ) = 2 * 4 by norm_num,
            sqrt_mul zero_le_two, hD_rpow]; ring
  rw [hdecomp]
  exact (abs_add_le _ _).trans ((add_le_add hterm1_le hterm2_le).trans_eq (add_comm _ _))

/-- **Stein Dependency-Graph `1`-Wasserstein Normal Approximation Theorem**: for a centered real
random family `X : ι → Ω → ℝ` on a finite index set `ι` with local dependency neighborhoods `N` of
size `≤ D`, finite fourth moments `MemLp (X i) 4 P`, and sum variance `σ² = E[(∑ i, X i)²]` with
`0 < σ`,
`W₁(Law((∑ i, X i) / σ), N(0, 1)) ≤ D² / σ³ ∑ i E[|X i|³] + √8 D^(3/2) / (√π σ²) √(∑ i E[X i⁴])`
(Baldi & Rinott 1989; Chen & Shao 2004; Ross 2011). -/
theorem IsPairDependencyNeighborhood.wassersteinEDist_one_sum_div_gaussianReal_le
    {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {N : ι → Finset ι} {X : ι → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (h : IsPairDependencyNeighborhood N X P)
    (h4 : ∀ i, MemLp (X i) 4 P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) {D : ℕ}
    (hD : ∀ i, (N i).card ≤ D) {σ : ℝ} (hσ : 0 < σ)
    (hvar : ∫ ω, (∑ i, X i ω) ^ 2 ∂P = σ ^ 2) :
    TauCeti.wassersteinEDist 1 (P.map (fun ω ↦ (∑ i, X i ω) / σ)) (gaussianReal 0 1) ≤
      ENNReal.ofReal ((D : ℝ) ^ 2 / σ ^ 3 * ∑ i, ∫ ω, |X i ω| ^ 3 ∂P +
        sqrt 8 * (D : ℝ) ^ ((3 : ℝ) / 2) / (sqrt π * σ ^ 2) *
          sqrt (∑ i, ∫ ω, (X i ω) ^ 4 ∂P)) := by
  let Y : ι → Ω → ℝ := fun i ω ↦ σ⁻¹ * X i ω
  have hY_var : ∫ ω, (∑ i, Y i ω) ^ 2 ∂P = 1 := by
    rw [show (fun ω ↦ (∑ i, Y i ω) ^ 2) = fun ω ↦ σ⁻¹ ^ 2 * (∑ i, X i ω) ^ 2 by
      ext ω; dsimp only [Y]; rw [← Finset.mul_sum, mul_pow], integral_const_mul, hvar]
    field_simp [hσ.ne']
  rw [show P.map (fun ω ↦ (∑ i, X i ω) / σ) = P.map (fun ω ↦ ∑ i, Y i ω) by
    congr 1; ext ω; dsimp only [Y]; rw [← Finset.mul_sum, div_eq_inv_mul]]
  refine (wassersteinEDist_one_sum_gaussianReal_le_of_var_one (h.const_mul fun _ ↦ σ⁻¹)
    (fun i ↦ (h4 i).const_mul σ⁻¹) (fun i ↦ by rw [integral_const_mul, hmean i, mul_zero])
    hD hY_var).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  have h3 : (∑ i, ∫ ω, |Y i ω| ^ 3 ∂P) = σ⁻¹ ^ 3 * ∑ i, ∫ ω, |X i ω| ^ 3 ∂P := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (fun ω ↦ |Y i ω| ^ 3) = fun ω ↦ σ⁻¹ ^ 3 * |X i ω| ^ 3 by
      ext ω; dsimp only [Y]; rw [abs_mul, abs_of_pos (inv_pos.mpr hσ), mul_pow], integral_const_mul]
  have h4_eq : sqrt (∑ i, ∫ ω, (Y i ω) ^ 4 ∂P) = σ⁻¹ ^ 2 * sqrt (∑ i, ∫ ω, (X i ω) ^ 4 ∂P) := by
    rw [show (∑ i, ∫ ω, (Y i ω) ^ 4 ∂P) = (σ⁻¹ ^ 2) ^ 2 * ∑ i, ∫ ω, (X i ω) ^ 4 ∂P by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show (fun ω ↦ (Y i ω) ^ 4) = fun ω ↦ (σ⁻¹ ^ 2) ^ 2 * (X i ω) ^ 4 by
        ext ω; dsimp only [Y]; ring, integral_const_mul],
      sqrt_mul (sq_nonneg _), sqrt_sq (by positivity)]
  rw [h3, h4_eq]; field_simp [hσ.ne', (sqrt_pos.mpr pi_pos).ne']

/-- Ross / Chen–Shao constant specialization of the local-dependence `1`-Wasserstein normal
approximation bound with prefactor `√26` on the fourth-moment term. -/
theorem IsPairDependencyNeighborhood.wassersteinEDist_one_sum_div_gaussianReal_le_ross
    {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {N : ι → Finset ι} {X : ι → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (h : IsPairDependencyNeighborhood N X P)
    (h4 : ∀ i, MemLp (X i) 4 P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) {D : ℕ}
    (hD : ∀ i, (N i).card ≤ D) {σ : ℝ} (hσ : 0 < σ)
    (hvar : ∫ ω, (∑ i, X i ω) ^ 2 ∂P = σ ^ 2) :
    TauCeti.wassersteinEDist 1 (P.map (fun ω ↦ (∑ i, X i ω) / σ)) (gaussianReal 0 1) ≤
      ENNReal.ofReal ((D : ℝ) ^ 2 / σ ^ 3 * ∑ i, ∫ ω, |X i ω| ^ 3 ∂P +
        sqrt 26 * (D : ℝ) ^ ((3 : ℝ) / 2) / (sqrt π * σ ^ 2) *
          sqrt (∑ i, ∫ ω, (X i ω) ^ 4 ∂P)) := by
  refine (h.wassersteinEDist_one_sum_div_gaussianReal_le h4 hmean hD hσ hvar).trans
    (ENNReal.ofReal_le_ofReal (add_le_add_right ?_ _))
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (by norm_num)) (rpow_nonneg (Nat.cast_nonneg D) _))
    (by positivity)) (sqrt_nonneg _)

/-- `D = 1` specialization of the Stein `1`-Wasserstein normal approximation bound for mutually
independent centered `L⁴` random variables. -/
theorem wassersteinEDist_one_sum_div_gaussianReal_le_of_iIndepFun
    {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {X : ι → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hmeas : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (h4 : ∀ i, MemLp (X i) 4 P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) {σ : ℝ} (hσ : 0 < σ)
    (hvar : ∫ ω, (∑ i, X i ω) ^ 2 ∂P = σ ^ 2) :
    TauCeti.wassersteinEDist 1 (P.map (fun ω ↦ (∑ i, X i ω) / σ)) (gaussianReal 0 1) ≤
      ENNReal.ofReal ((∑ i, ∫ ω, |X i ω| ^ 3 ∂P) / σ ^ 3 +
        sqrt 8 / (sqrt π * σ ^ 2) * sqrt (∑ i, ∫ ω, (X i ω) ^ 4 ∂P)) := by
  refine ((isPairDependencyNeighborhood_singleton_of_iIndepFun hmeas hind
    |>.wassersteinEDist_one_sum_div_gaussianReal_le h4 hmean (D := 1)
    (fun i ↦ (Finset.card_singleton i).le) hσ hvar)).trans_eq ?_
  congr 1; rw [Nat.cast_one, one_pow, one_rpow]; ring

end WassersteinBound

/-! ### 4. Intended-Domain Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

private def rademacherVal (b : Bool) : ℝ := if b then 1 else -1

private lemma indepFun_uniform_of_bijective {Ω α β : Type*} [Fintype Ω] [Nonempty Ω]
    [Finite α] [Finite β] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β]
    {u : Ω → α} {v : Ω → β} (hbij : Function.Bijective (fun ω ↦ (u ω, v ω))) :
    IndepFun u v ((Fintype.card Ω : ℝ≥0∞)⁻¹ • (Measure.count : Measure Ω)) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  let e : Ω ≃ α × β := Equiv.ofBijective (fun ω ↦ (u ω, v ω)) hbij
  have hcardΩ : Fintype.card Ω = Fintype.card α * Fintype.card β :=
    (Fintype.card_congr e).trans (Fintype.card_prod α β)
  let fΩ (A : Set Ω) : Finset Ω := Finset.univ.filter (· ∈ A)
  let fα (s : Set α) : Finset α := Finset.univ.filter (· ∈ s)
  let fβ (t : Set β) : Finset β := Finset.univ.filter (· ∈ t)
  have hpre : ∀ (s : Set α) (t : Set β),
      (fΩ (u ⁻¹' s ∩ v ⁻¹' t)).card = (fα s).card * (fβ t).card := fun s t ↦ by
    have heq : fΩ (u ⁻¹' s ∩ v ⁻¹' t) = (fα s ×ˢ fβ t).map e.symm.toEmbedding := by
      ext ω
      simp only [fΩ, fα, fβ, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
        Set.mem_preimage, Finset.mem_map, Finset.mem_product, Equiv.toEmbedding_apply]
      refine ⟨fun h ↦ ⟨(u ω, v ω), ⟨h.1, h.2⟩, e.symm_apply_apply ω⟩, ?_⟩
      rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      obtain ⟨hu, hv⟩ := Prod.mk.inj (e.apply_symm_apply (a, b))
      exact ⟨hu.symm ▸ ha, hv.symm ▸ hb⟩
    rw [heq, Finset.card_map, Finset.card_product]
  have hcnt : ∀ A : Set Ω,
      ((Fintype.card Ω : ℝ≥0∞)⁻¹ • (Measure.count : Measure Ω)) A =
        (Fintype.card Ω : ℝ≥0∞)⁻¹ * ((fΩ A).card : ℝ≥0∞) := fun A ↦ by
    rw [smul_apply, smul_eq_mul, Measure.count_apply_finite A (Set.toFinite A)]
    congr 2; exact congrArg Finset.card (by ext x; simp [fΩ])
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t _ _
  have hu : (fΩ (u ⁻¹' s)).card = (fα s).card * Fintype.card β := by
    have h1 : u ⁻¹' s = u ⁻¹' s ∩ v ⁻¹' Set.univ := by simp
    rw [h1, hpre]; simp [fβ]
  have hv : (fΩ (v ⁻¹' t)).card = Fintype.card α * (fβ t).card := by
    have h1 : v ⁻¹' t = u ⁻¹' Set.univ ∩ v ⁻¹' t := by simp
    rw [h1, hpre]; simp [fα]
  rw [hcnt, hcnt, hcnt, hpre, hu, hv, hcardΩ]; push_cast
  have hne : ((Fintype.card α : ℝ≥0∞) * Fintype.card β) ≠ 0 := by
    exact_mod_cast hcardΩ ▸ Fintype.card_ne_zero
  have hfin : ((Fintype.card α : ℝ≥0∞) * Fintype.card β) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)
  set c : ℝ≥0∞ := (Fintype.card α : ℝ≥0∞) * Fintype.card β
  calc c⁻¹ * (((fα s).card : ℝ≥0∞) * (fβ t).card)
      = (c⁻¹ * c) * (c⁻¹ * (((fα s).card : ℝ≥0∞) * (fβ t).card)) := by
        rw [ENNReal.inv_mul_cancel hne hfin, one_mul]
    _ = (c⁻¹ * (((fα s).card : ℝ≥0∞) * Fintype.card β)) *
        (c⁻¹ * ((Fintype.card α : ℝ≥0∞) * (fβ t).card)) := by
        dsimp only [c]; ring

private lemma isProbabilityMeasure_uniform (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] :
    IsProbabilityMeasure ((Fintype.card Ω : ℝ≥0∞)⁻¹ • (Measure.count : Measure Ω)) :=
  ⟨by rw [smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    ENat.toENNReal_coe, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)]⟩

private lemma integral_uniform_eq_sum {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (f : Ω → ℝ) :
    (∫ ω, f ω ∂((Fintype.card Ω : ℝ≥0∞)⁻¹ • (Measure.count : Measure Ω))) =
      (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, f ω := by
  rw [integral_smul_measure, integral_fintype (μ := Measure.count) Integrable.of_finite,
    smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]

/-- Intended-domain non-vacuity witness: there exist a finite probability space `(Ω, P)`, a
genuinely dependent (`¬ iIndepFun X P`) centered `L⁴(P)` family `X : Fin 3 → Ω → ℝ` with symmetric
local dependency neighborhoods `N`, and `σ = 3 > 0` satisfying every hypothesis of
`IsPairDependencyNeighborhood.wassersteinEDist_one_sum_div_gaussianReal_le` with a finite
`1`-Wasserstein bound. -/
theorem exists_nontrivial_localDependency_wasserstein_bound :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (N : Fin 3 → Finset (Fin 3)) (X : Fin 3 → Ω → ℝ) (σ : ℝ),
      IsPairDependencyNeighborhood N X P ∧ ¬ iIndepFun X P ∧
      (∀ i, MemLp (X i) 4 P) ∧ (∀ i, ∫ ω, X i ω ∂P = 0) ∧ 0 < σ ∧
      ∫ ω, (∑ i, X i ω) ^ 2 ∂P = σ ^ 2 ∧
      TauCeti.wassersteinEDist 1 (P.map (fun ω ↦ (∑ i, X i ω) / σ)) (gaussianReal 0 1) < ⊤ := by
  let Ω := Bool × Bool × Bool
  let P : Measure Ω := (Fintype.card Ω : ℝ≥0∞)⁻¹ • Measure.count
  have hprob : IsProbabilityMeasure P := isProbabilityMeasure_uniform Ω
  let Y : Fin 3 → Ω → Bool := ![fun ω ↦ ω.1, fun ω ↦ ω.2.1, fun ω ↦ ω.2.2]
  have hY_meas : ∀ i, Measurable (Y i) := fun _ ↦ measurable_of_countable _
  have hY_indep : iIndepFun Y P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    have h01 : IndepFun (Y 0) (fun ω : Ω ↦ (Y 1 ω, Y 2 ω)) P :=
      indepFun_uniform_of_bijective (by decide)
    have h12 : IndepFun (Y 1) (Y 2) P :=
      (indepFun_uniform_of_bijective (u := fun ω : Ω ↦ (ω.1, ω.2.1)) (v := fun ω ↦ ω.2.2)
        (by decide)).comp (measurable_of_countable Prod.snd) (measurable_of_countable id)
    by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
      by_cases h2 : (2 : Fin 3) ∈ S
    · rw [show S = ({0, 1, 2} : Finset (Fin 3)) by ext i; fin_cases i <;> simp [h0, h1, h2],
        show (⋂ i ∈ ({0, 1, 2} : Finset (Fin 3)), Y i ⁻¹' sets i) =
          Y 0 ⁻¹' sets 0 ∩ (fun ω ↦ (Y 1 ω, Y 2 ω)) ⁻¹' (sets 1 ×ˢ sets 2) by ext ω; simp,
        h01.measure_inter_preimage_eq_mul _ _ (.of_discrete) (.of_discrete),
        show (fun ω ↦ (Y 1 ω, Y 2 ω)) ⁻¹' (sets 1 ×ˢ sets 2) =
          Y 1 ⁻¹' sets 1 ∩ Y 2 ⁻¹' sets 2 by ext ω; simp,
        h12.measure_inter_preimage_eq_mul _ _ (.of_discrete) (.of_discrete),
        Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
    · rw [show S = ({0, 1} : Finset (Fin 3)) by ext i; fin_cases i <;> simp [h0, h1, h2],
        show (⋂ i ∈ ({0, 1} : Finset (Fin 3)), Y i ⁻¹' sets i) =
          Y 0 ⁻¹' sets 0 ∩ (fun ω ↦ (Y 1 ω, Y 2 ω)) ⁻¹' (sets 1 ×ˢ Set.univ) by ext ω; simp,
        h01.measure_inter_preimage_eq_mul _ _ (.of_discrete) (.of_discrete),
        Finset.prod_pair (by decide)]
      congr 2; ext ω; simp
    · rw [show S = ({0, 2} : Finset (Fin 3)) by ext i; fin_cases i <;> simp [h0, h1, h2],
        show (⋂ i ∈ ({0, 2} : Finset (Fin 3)), Y i ⁻¹' sets i) =
          Y 0 ⁻¹' sets 0 ∩ (fun ω ↦ (Y 1 ω, Y 2 ω)) ⁻¹' (Set.univ ×ˢ sets 2) by ext ω; simp,
        h01.measure_inter_preimage_eq_mul _ _ (.of_discrete) (.of_discrete),
        Finset.prod_pair (by decide)]
      congr 2; ext ω; simp
    · rw [show S = ({0} : Finset (Fin 3)) by ext i; fin_cases i <;> simp [h0, h1, h2]]; simp
    · rw [show S = ({1, 2} : Finset (Fin 3)) by ext i; fin_cases i <;> simp [h0, h1, h2],
        show (⋂ i ∈ ({1, 2} : Finset (Fin 3)), Y i ⁻¹' sets i) =
          Y 1 ⁻¹' sets 1 ∩ Y 2 ⁻¹' sets 2 by ext ω; simp,
        h12.measure_inter_preimage_eq_mul _ _ (.of_discrete) (.of_discrete),
        Finset.prod_pair (by decide)]
    · rw [show S = ({1} : Finset (Fin 3)) by ext i; fin_cases i <;> simp [h0, h1, h2]]; simp
    · rw [show S = ({2} : Finset (Fin 3)) by ext i; fin_cases i <;> simp [h0, h1, h2]]; simp
    · rw [show S = (∅ : Finset (Fin 3)) by ext i; fin_cases i <;> simp [h0, h1, h2]]; simp
  let G : SimpleGraph (Fin 3) := SimpleGraph.fromRel (fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2))
  let S : Fin 3 → Finset (Fin 3) := ![{0, 1}, {1, 2}, {2}]
  let X : Fin 3 → Ω → ℝ := ![fun ω ↦ rademacherVal ω.1 + rademacherVal ω.2.1,
    fun ω ↦ rademacherVal ω.2.1 + rademacherVal ω.2.2, fun ω ↦ rademacherVal ω.2.2]
  let ψ : ∀ v : Fin 3, (∀ i : S v, Bool) → ℝ := fun v g ↦
    match v with
    | 0 => rademacherVal (g ⟨0, by decide⟩) + rademacherVal (g ⟨1, by decide⟩)
    | 1 => rademacherVal (g ⟨1, by decide⟩) + rademacherVal (g ⟨2, by decide⟩)
    | 2 => rademacherVal (g ⟨2, by decide⟩)
  have hstrong : IsStrongDependencyGraph G X P :=
    isStrongDependencyGraph_blockFactor hY_meas hY_indep S ψ
      (fun _ ↦ measurable_of_countable _)
      (fun v ω ↦ by fin_cases v <;> rfl) G
      (fun u v hne hnd ↦ by
        fin_cases u <;> fin_cases v <;> simp_all [G, S, SimpleGraph.fromRel_adj])
  have hloc : IsPairDependencyNeighborhood (dependencyNeighborhood G) X P := by
    simpa using hstrong.isPairDependencyNeighborhood (φ := fun _ ↦ id) (fun _ ↦ measurable_id)
  have hmeas : ∀ i, Measurable (X i) := hloc.measurable
  have h4 : ∀ i, MemLp (X i) 4 P := fun i ↦
    (memLp_top_of_bound (hmeas i).aestronglyMeasurable 2
      (Eventually.of_forall fun ω ↦ by
        fin_cases i <;> rcases ω with ⟨b1, b2, b3⟩ <;>
          cases b1 <;> cases b2 <;> cases b3 <;> norm_num [X, rademacherVal])).mono_exponent le_top
  have hmean : ∀ i, ∫ ω, X i ω ∂P = 0 := fun i ↦ by
    rw [integral_uniform_eq_sum]
    fin_cases i <;> norm_num [Ω, X, rademacherVal, Fintype.sum_prod_type, Fintype.sum_bool]
  have hnot_indep : ¬ iIndepFun X P := fun hind ↦ by
    have h01 := (hind.indepFun (show (0 : Fin 3) ≠ 1 by decide)).integral_fun_mul_eq_mul_integral
      (hmeas 0).aestronglyMeasurable (hmeas 1).aestronglyMeasurable
    rw [hmean 0, zero_mul, integral_uniform_eq_sum] at h01
    norm_num [Ω, X, rademacherVal, Fintype.sum_prod_type, Fintype.sum_bool] at h01
  have hvar : ∫ ω, (∑ i, X i ω) ^ 2 ∂P = (3 : ℝ) ^ 2 := by
    rw [integral_uniform_eq_sum]
    norm_num [Ω, X, rademacherVal, Fin.sum_univ_three, Fintype.sum_prod_type, Fintype.sum_bool]
  refine ⟨Ω, inferInstance, P, hprob, dependencyNeighborhood G, X, 3, hloc, hnot_indep, h4, hmean,
    by positivity, hvar,
    (hloc.wassersteinEDist_one_sum_div_gaussianReal_le h4 hmean (D := 3)
      (fun i ↦ (Finset.card_le_univ (dependencyNeighborhood G i)).trans (by decide))
      (by positivity) hvar).trans_lt ENNReal.ofReal_lt_top⟩

/-- Four-variable parity counterexample separating singleton-complement independence from
pair-complement independence: `(ε₁, ε₂, ε₃, ε₁ ε₂ ε₃)` on `{-1, +1}³` with `N 0 = N 1 = {0, 1}`
and `N 2 = N 3 = {2, 3}` satisfies measurability, `i ∈ N i`, `j ∈ N i ↔ i ∈ N j`, and singleton
independence `X i ⟂ (X k)_{k ∉ N i}` for every `i`, yet `¬ IsPairDependencyNeighborhood N X P`. -/
theorem exists_singleton_indep_not_isPairDependencyNeighborhood :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (N : Fin 4 → Finset (Fin 4)) (X : Fin 4 → Ω → ℝ),
      (∀ i, Measurable (X i)) ∧ (∀ i, i ∈ N i) ∧ (∀ i j, j ∈ N i ↔ i ∈ N j) ∧
      (∀ i, IndepFun (X i) (fun ω (k : {k : Fin 4 // k ∉ N i}) ↦ X k.1 ω) P) ∧
      ¬ IsPairDependencyNeighborhood N X P := by
  let Ω := Bool × Bool × Bool
  let P : Measure Ω := (Fintype.card Ω : ℝ≥0∞)⁻¹ • Measure.count
  have hprob : IsProbabilityMeasure P := isProbabilityMeasure_uniform Ω
  let N : Fin 4 → Finset (Fin 4) := ![{0, 1}, {0, 1}, {2, 3}, {2, 3}]
  let B : Fin 4 → Ω → Bool := ![fun ω ↦ ω.1, fun ω ↦ ω.2.1, fun ω ↦ ω.2.2,
    fun ω ↦ bne (bne ω.1 ω.2.1) ω.2.2]
  let X : Fin 4 → Ω → ℝ := fun i ω ↦ rademacherVal (B i ω)
  have hmeas : ∀ i, Measurable (X i) := fun _ ↦ measurable_of_countable _
  have hsingle_pair : ∀ (i a b : Fin 4),
      Function.Bijective (fun ω : Ω ↦ (B i ω, (B a ω, B b ω))) →
      (∀ k : Fin 4, k ∉ N i → k = a ∨ k = b) →
      IndepFun (X i) (fun ω (k : {k : Fin 4 // k ∉ N i}) ↦ X k.1 ω) P :=
    fun i a b hbij hcov ↦ by
      have hb : IndepFun (B i) (fun ω : Ω ↦ (B a ω, B b ω)) P :=
        indepFun_uniform_of_bijective hbij
      let g : Bool × Bool → ({k : Fin 4 // k ∉ N i} → ℝ) := fun p k ↦
        if k.1 = a then rademacherVal p.1 else rademacherVal p.2
      have hg : Measurable g := Measurable.of_eval fun k ↦ by
        by_cases hk : k.1 = a
        · simp only [g, hk, ↓reduceIte]
          exact (measurable_of_countable rademacherVal).comp measurable_fst
        · simp only [g, hk, ↓reduceIte]
          exact (measurable_of_countable rademacherVal).comp measurable_snd
      have heq : (fun ω (k : {k : Fin 4 // k ∉ N i}) ↦ X k.1 ω) =
          fun ω ↦ g (B a ω, B b ω) := by
        ext ω k; dsimp only [g, X]
        rcases hcov k.1 k.2 with hka | hkb
        · simp only [hka, ↓reduceIte]
        · by_cases hka : k.1 = a
          · simp only [hka, ↓reduceIte]
          · simp only [hka, ↓reduceIte]; rw [hkb]
      rw [heq]
      simpa [Function.comp_def, X] using hb.comp (measurable_of_countable rademacherVal) hg
  have hsingle : ∀ i, IndepFun (X i) (fun ω (k : {k : Fin 4 // k ∉ N i}) ↦ X k.1 ω) P := by
    intro i; fin_cases i
    · exact hsingle_pair 0 2 3 (by decide) (by decide)
    · exact hsingle_pair 1 2 3 (by decide) (by decide)
    · exact hsingle_pair 2 0 1 (by decide) (by decide)
    · exact hsingle_pair 3 0 1 (by decide) (by decide)
  have hnot : ¬ IsPairDependencyNeighborhood N X P := fun hloc ↦ by
    have hpair := hloc.indepFun_pair_of_notMem (i := 0) (j := 1) (k := 2) (l := 3)
      (by decide) (by decide)
    have hmul : IndepFun (fun ω ↦ X 0 ω * X 1 ω) (fun ω ↦ X 2 ω * X 3 ω) P := by
      simpa [Function.comp_def] using
        hpair.comp (measurable_fst.mul measurable_snd) (measurable_fst.mul measurable_snd)
    have heq := hmul.integral_fun_mul_eq_mul_integral
      (measurable_of_countable _).aestronglyMeasurable
      (measurable_of_countable _).aestronglyMeasurable
    rw [integral_uniform_eq_sum, integral_uniform_eq_sum, integral_uniform_eq_sum] at heq
    norm_num [Ω, X, B, rademacherVal, Fintype.sum_prod_type, Fintype.sum_bool] at heq
  exact ⟨Ω, inferInstance, P, hprob, N, X, hmeas, by decide, by decide, hsingle, hnot⟩

end Witnesses

end ProbabilityTheory
