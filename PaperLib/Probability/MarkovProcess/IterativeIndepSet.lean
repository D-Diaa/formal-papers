module

public import PaperLib.Combinatorics.SimpleGraph.IndepHitting
public import PaperLib.Probability.MonteCarlo.DiscreteRejection.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Iterative Maximal Feasible Independent Set Markov Process

This module develops the finite-state discrete-time Markov transition process and geometric
rejection sampler for generating maximal feasible independent sets (and maximum independent sets)
of a finite simple graph `G : SimpleGraph V` subject to a forbidden vertex set `F : Set V`, an
exclusion relation `R : V → V → Prop`, and vertex weights `w : V → ℝ`.

## Main declarations

* `ProbabilityTheory.imfisAdmissibleFinset`, `ProbabilityTheory.imfisAdmissibleFinset_def`,
  `ProbabilityTheory.mem_imfisAdmissibleFinset_iff`,
  `ProbabilityTheory.disjoint_imfisAdmissibleFinset`,
  `ProbabilityTheory.card_imfisAdmissibleFinset_lt_of_insert`.
* `ProbabilityTheory.imfisStepPMF`, `ProbabilityTheory.imfisStepPMF_def`,
  `ProbabilityTheory.imfisStepPMF_of_eq_empty`, `ProbabilityTheory.imfisStepPMF_apply_insert`,
  `ProbabilityTheory.imfisStepPMF_toReal_apply_insert`,
  `ProbabilityTheory.imfisStepPMF_apply_of_not_insert`,
  `ProbabilityTheory.imfisStepPMF_add_const`.
* `ProbabilityTheory.imfisStatePMF`, `ProbabilityTheory.imfisLimitPMF`,
  `ProbabilityTheory.imfisStatePMF_eq_imfisLimitPMF_of_le`,
  `ProbabilityTheory.imfisStatePMF_card_toReal_eq_sum_bijections`,
  `ProbabilityTheory.imfisLimitPMF_toReal_eq_sum_bijections`.
* `ProbabilityTheory.imisStepPMF`, `ProbabilityTheory.imisStatePMF`,
  `ProbabilityTheory.imisLimitPMF`, `ProbabilityTheory.imisStepPMF_toReal_apply_insert`.
* `ProbabilityTheory.imfisRejectionTrialPMF`, `ProbabilityTheory.imfisRejectionPMF`,
  `ProbabilityTheory.imfisRejectionPMF_toReal_apply`.
* `ProbabilityTheory.exists_imisLimitPMF_cycleGraph_four_witness`,
  `ProbabilityTheory.exists_imfisRejectionPMF_cycleGraph_four_witness`.
-/

public section

open scoped BigOperators ENNReal

namespace ProbabilityTheory

section AdmissibleSet

variable {V : Type*}

/-- The finset of vertices admissible for extending `S` in the iterative maximal feasible
independent set process on `G` with forbidden set `F` and exclusion relation `R`: all vertices
outside `G.setClosedNeighborSet S`, outside `F`, and outside `{w | R u w} \
(G.closedNeighborSet u ∪ F)` for every `u ∈ S`. -/
noncomputable def imfisAdmissibleFinset [Fintype V] (G : SimpleGraph V) (F : Set V)
    (R : V → V → Prop) (S : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦
    v ∉ G.setClosedNeighborSet (S : Set V) ∧ v ∉ F ∧
      ∀ u ∈ S, v ∉ ({w | R u w} \ (G.closedNeighborSet u ∪ F))

/-- Definitional expansion of `ProbabilityTheory.imfisAdmissibleFinset`. -/
theorem imfisAdmissibleFinset_def [Fintype V] (G : SimpleGraph V) (F : Set V)
    (R : V → V → Prop) (S : Finset V)
    [DecidablePred fun v ↦
      v ∉ G.setClosedNeighborSet (S : Set V) ∧ v ∉ F ∧
        ∀ u ∈ S, v ∉ ({w | R u w} \ (G.closedNeighborSet u ∪ F))] :
    imfisAdmissibleFinset G F R S =
      Finset.univ.filter fun v ↦
        v ∉ G.setClosedNeighborSet (S : Set V) ∧ v ∉ F ∧
          ∀ u ∈ S, v ∉ ({w | R u w} \ (G.closedNeighborSet u ∪ F)) := by
  classical
  ext v; simp [imfisAdmissibleFinset]

/-- Membership characterization of `ProbabilityTheory.imfisAdmissibleFinset` in terms of
closed-neighborhood exclusion, forbidden set `F`, and restricted `R`-exclusion. -/
theorem mem_imfisAdmissibleFinset_iff_diff [Fintype V] (G : SimpleGraph V) (F : Set V)
    (R : V → V → Prop) (S : Finset V) (v : V) :
    v ∈ imfisAdmissibleFinset G F R S ↔
      v ∉ G.setClosedNeighborSet (S : Set V) ∧ v ∉ F ∧
        ∀ u ∈ S, v ∉ ({w | R u w} \ (G.closedNeighborSet u ∪ F)) := by
  classical
  simp [imfisAdmissibleFinset]

/-- Membership characterization of `ProbabilityTheory.imfisAdmissibleFinset` in terms of
`G.setClosedNeighborSet`, `F`, and `R`. -/
theorem mem_imfisAdmissibleFinset_iff_closedNeighborSet [Fintype V] (G : SimpleGraph V)
    (F : Set V) (R : V → V → Prop) (S : Finset V) (v : V) :
    v ∈ imfisAdmissibleFinset G F R S ↔
      v ∉ G.setClosedNeighborSet (S : Set V) ∧ v ∉ F ∧ ∀ u ∈ S, ¬ R u v := by
  rw [mem_imfisAdmissibleFinset_iff_diff]
  refine ⟨fun ⟨hN, hF, hR⟩ ↦ ⟨hN, hF, fun u hu huv ↦ hR u hu ⟨huv, ?_⟩⟩,
    fun ⟨hN, hF, hR⟩ ↦ ⟨hN, hF, fun u hu hmem ↦ hR u hu hmem.1⟩⟩
  rintro (hNu | hvF)
  · exact hN ((G.mem_setClosedNeighborSet (S : Set V) v).mpr
      ((G.mem_closedNeighborSet u v).mp hNu |>.elim (fun h ↦ Or.inl (h ▸ hu))
        fun hadj ↦ Or.inr ⟨u, hu, hadj⟩))
  · exact hF hvF

/-- Simplified membership characterization of `ProbabilityTheory.imfisAdmissibleFinset`. -/
@[simp, grind =]
theorem mem_imfisAdmissibleFinset_iff [Fintype V] (G : SimpleGraph V) (F : Set V)
    (R : V → V → Prop) (S : Finset V) (v : V) :
    v ∈ imfisAdmissibleFinset G F R S ↔
      v ∉ S ∧ (∀ u ∈ S, ¬ G.Adj u v) ∧ v ∉ F ∧ ∀ u ∈ S, ¬ R u v := by
  rw [mem_imfisAdmissibleFinset_iff_closedNeighborSet, SimpleGraph.mem_setClosedNeighborSet]
  simp only [Finset.mem_coe, not_or, not_exists, not_and]
  rw [and_assoc]

/-- Admissible vertices lie outside `S`. -/
theorem notMem_of_mem_imfisAdmissibleFinset [Fintype V] {G : SimpleGraph V} {F : Set V}
    {R : V → V → Prop} {S : Finset V} {v : V} (hv : v ∈ imfisAdmissibleFinset G F R S) :
    v ∉ S :=
  ((mem_imfisAdmissibleFinset_iff G F R S v).mp hv).1

/-- The admissible finset `imfisAdmissibleFinset G F R S` is disjoint from `S`. -/
theorem disjoint_imfisAdmissibleFinset [Fintype V] (G : SimpleGraph V) (F : Set V)
    (R : V → V → Prop) (S : Finset V) : Disjoint (imfisAdmissibleFinset G F R S) S :=
  Finset.disjoint_left.mpr fun _ hv ↦ notMem_of_mem_imfisAdmissibleFinset hv

/-- Enlarging `S` shrinks `imfisAdmissibleFinset G F R S`. -/
theorem imfisAdmissibleFinset_mono [Fintype V] (G : SimpleGraph V) (F : Set V)
    (R : V → V → Prop) {S₁ S₂ : Finset V} (hsub : S₁ ⊆ S₂) :
    imfisAdmissibleFinset G F R S₂ ⊆ imfisAdmissibleFinset G F R S₁ := by
  intro v hv
  simp only [mem_imfisAdmissibleFinset_iff] at hv ⊢
  exact ⟨fun h ↦ hv.1 (hsub h), fun u hu ↦ hv.2.1 u (hsub hu), hv.2.2.1,
    fun u hu ↦ hv.2.2.2 u (hsub hu)⟩

/-- Inserting a vertex `v` into `S` restricts the admissible set into the `v`-erased old
admissible set. -/
theorem imfisAdmissibleFinset_insert_subset_erase [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (F : Set V) (R : V → V → Prop) (S : Finset V) (v : V) :
    imfisAdmissibleFinset G F R (insert v S) ⊆ (imfisAdmissibleFinset G F R S).erase v := by
  intro u hu
  rw [Finset.mem_erase]
  exact ⟨fun h ↦ notMem_of_mem_imfisAdmissibleFinset hu (h ▸ Finset.mem_insert_self u S),
    imfisAdmissibleFinset_mono G F R (Finset.subset_insert v S) hu⟩

/-- Inserting an admissible vertex `v` strictly decreases the cardinality of
`imfisAdmissibleFinset`. -/
theorem card_imfisAdmissibleFinset_lt_of_insert [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (F : Set V) (R : V → V → Prop) (S : Finset V) {v : V}
    (hv : v ∈ imfisAdmissibleFinset G F R S) :
    (imfisAdmissibleFinset G F R (insert v S)).card < (imfisAdmissibleFinset G F R S).card :=
  (Finset.card_le_card (imfisAdmissibleFinset_insert_subset_erase G F R S v)).trans_lt
    (Finset.card_erase_lt_of_mem hv)

/-- From the empty set, the admissible vertices are precisely the vertices outside `F`. -/
theorem mem_imfisAdmissibleFinset_empty_iff [Fintype V] (G : SimpleGraph V) (F : Set V)
    (R : V → V → Prop) (v : V) : v ∈ imfisAdmissibleFinset G F R ∅ ↔ v ∉ F := by
  simp

/-- When `F = ∅` and `R = Eq`, `imfisAdmissibleFinset G ∅ Eq S` is the complement of the closed
neighborhood `G.finsetClosedNeighborFinset S`. -/
theorem imfisAdmissibleFinset_empty_eq_sdiff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) :
    imfisAdmissibleFinset G ∅ Eq S = Finset.univ \ G.finsetClosedNeighborFinset S := by
  ext v
  simp only [mem_imfisAdmissibleFinset_iff, Set.mem_empty_iff_false, not_false_eq_true, true_and,
    Finset.mem_sdiff, Finset.mem_univ, SimpleGraph.mem_finsetClosedNeighborFinset, not_or,
    not_exists, not_and]
  exact ⟨fun ⟨hvS, hadj, _⟩ ↦ ⟨hvS, fun u hu hadj' ↦ hadj u hu hadj'⟩,
    fun ⟨hvS, hadj⟩ ↦ ⟨hvS, hadj, fun u hu h ↦ hvS (h ▸ hu)⟩⟩

/-- Any inclusion-maximal independent set of `G` has empty admissible set. -/
theorem imfisAdmissibleFinset_eq_empty_of_isMaximalIndepSet [Fintype V] (G : SimpleGraph V)
    (F : Set V) (R : V → V → Prop) {S : Finset V}
    (hmax : Maximal G.IsIndepSet (S : Set V)) : imfisAdmissibleFinset G F R S = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  have hvm := (mem_imfisAdmissibleFinset_iff G F R S v).mp hv
  have hins : G.IsIndepSet (insert v (S : Set V)) := by
    rintro a (rfl | ha) b (rfl | hb) hab hadj
    · exact (hab rfl).elim
    · exact hvm.2.1 b hb hadj.symm
    · exact hvm.2.1 a ha hadj
    · exact hmax.1 ha hb hab hadj
  exact hvm.1 (hmax.2 hins (Set.subset_insert v _) (Set.mem_insert v _))

/-- Any maximum independent set of `G` has empty admissible set. -/
theorem imfisAdmissibleFinset_eq_empty_of_isMaximumIndepSet [Fintype V] (G : SimpleGraph V)
    (F : Set V) (R : V → V → Prop) {S : Finset V} (hmax : G.IsMaximumIndepSet S) :
    imfisAdmissibleFinset G F R S = ∅ :=
  imfisAdmissibleFinset_eq_empty_of_isMaximalIndepSet G F R (hmax.isMaximalIndepSet S)

private lemma isIndepSet_insert_of_mem_admissible [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {F : Set V} {R : V → V → Prop} {S : Finset V} {v : V}
    (hInd : G.IsIndepSet (S : Set V)) (hv : v ∈ imfisAdmissibleFinset G F R S) :
    G.IsIndepSet ((insert v S : Finset V) : Set V) := by
  have hvm := (mem_imfisAdmissibleFinset_iff G F R S v).mp hv
  rintro a ha b hb hab hadj
  simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact (hab rfl).elim
  · exact hvm.2.1 b hb hadj.symm
  · exact hvm.2.1 a ha hadj
  · exact hInd ha hb hab hadj

private lemma pairwise_not_rel_insert_of_mem_admissible [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {F : Set V} {R : V → V → Prop} (hR : Equivalence R) {S : Finset V}
    {v : V} (hPair : (S : Set V).Pairwise fun a b ↦ ¬ R a b)
    (hv : v ∈ imfisAdmissibleFinset G F R S) :
    ((insert v S : Finset V) : Set V).Pairwise fun a b ↦ ¬ R a b := by
  have hvm := (mem_imfisAdmissibleFinset_iff G F R S v).mp hv
  rintro a ha b hb hab hRab
  simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact hab rfl
  · exact hvm.2.2.2 b hb (hR.symm hRab)
  · exact hvm.2.2.2 a ha hRab
  · exact hPair ha hb hab hRab

/-- Under an equivalence relation `R`, a feasible independent set `S` has empty admissible set if
and only if no strictly larger feasible independent set contains `S`. -/
theorem imfisAdmissibleFinset_eq_empty_iff_maximal [Fintype V] {G : SimpleGraph V} {F : Set V}
    {R : V → V → Prop} (hR : Equivalence R) {S : Finset V}
    (hInd : G.IsIndepSet (S : Set V)) (hF : ∀ v ∈ S, v ∉ F)
    (hPair : (S : Set V).Pairwise fun u v ↦ ¬ R u v) :
    imfisAdmissibleFinset G F R S = ∅ ↔
      ∀ T : Finset V, G.IsIndepSet (T : Set V) → (∀ v ∈ T, v ∉ F) →
        ((T : Set V).Pairwise fun u v ↦ ¬ R u v) → S ⊆ T → T = S := by
  classical
  constructor
  · intro hemp T hTind hTF hTpair hST
    refine Finset.Subset.antisymm (fun v hvT ↦ ?_) hST
    by_contra hvS
    have hvA : v ∈ imfisAdmissibleFinset G F R S := by
      rw [mem_imfisAdmissibleFinset_iff]
      refine ⟨hvS, fun u huS hadj ↦ ?_, hTF v hvT, fun u huS hRuv ↦ ?_⟩
      · exact hTind (hST huS) hvT (fun h ↦ hvS (h ▸ huS)) hadj
      · exact hTpair (hST huS) hvT (fun h ↦ hvS (h ▸ huS)) hRuv
    rw [hemp] at hvA; exact Finset.notMem_empty v hvA
  · intro hmax
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    have hvm := (mem_imfisAdmissibleFinset_iff G F R S v).mp hv
    have heq := hmax (insert v S) (isIndepSet_insert_of_mem_admissible hInd hv)
      (fun u hu ↦ (Finset.mem_insert.mp hu).elim (· ▸ hvm.2.2.1) (hF u))
      (pairwise_not_rel_insert_of_mem_admissible hR hPair hv) (Finset.subset_insert v S)
    exact hvm.1 (heq ▸ Finset.mem_insert_self v S)

/-- Every vertex `v` of a feasible independent set `S` is admissible relative to `S.erase v`. -/
theorem mem_imfisAdmissibleFinset_erase [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {F : Set V} {R : V → V → Prop} {S : Finset V} (hInd : G.IsIndepSet (S : Set V))
    (hF : ∀ x ∈ S, x ∉ F) (hPair : (S : Set V).Pairwise fun u v ↦ ¬ R u v) {v : V}
    (hv : v ∈ S) : v ∈ imfisAdmissibleFinset G F R (S.erase v) := by
  rw [mem_imfisAdmissibleFinset_iff]
  refine ⟨Finset.notMem_erase v S, fun u hu hadj ↦ ?_, hF v hv, fun u hu hRuv ↦ ?_⟩
  · obtain ⟨huv, huS⟩ := Finset.mem_erase.mp hu; exact hInd huS hv huv hadj
  · obtain ⟨huv, huS⟩ := Finset.mem_erase.mp hu; exact hPair huS hv huv hRuv

end AdmissibleSet

section StepPMF

variable {V : Type*}

private lemma imfisBoltzmann_sum_pos {A : Finset V} (hA : A.Nonempty) (w : V → ℝ) :
    0 < ∑ u ∈ A, Real.exp (-w u) :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hA

private lemma imfisBoltzmann_sum_eq_one [DecidableEq V] {A : Finset V} (hA : A.Nonempty)
    (w : V → ℝ) :
    ∑ v ∈ A, (if v ∈ A then
      ENNReal.ofReal (Real.exp (-w v) / ∑ u ∈ A, Real.exp (-w u)) else 0) = 1 := by
  have hpos := imfisBoltzmann_sum_pos hA w
  have hcongr : ∑ v ∈ A, (if v ∈ A then
      ENNReal.ofReal (Real.exp (-w v) / ∑ u ∈ A, Real.exp (-w u)) else 0) =
      ∑ v ∈ A, ENNReal.ofReal (Real.exp (-w v) / ∑ u ∈ A, Real.exp (-w u)) :=
    Finset.sum_congr rfl fun v hv ↦ ite_eq_left hv
  rw [hcongr, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), ← Finset.sum_div,
    div_self hpos.ne', ENNReal.ofReal_one]

/-- Single-step transition probability mass function of the iterative maximal feasible independent
set Markov chain from state `S`: if `imfisAdmissibleFinset G F R S` is nonempty, draws a vertex
`v` in that admissible set with probability proportional to `Real.exp (-w v)` and transitions to
`insert v S`; otherwise stays at `S` with probability `1`. -/
noncomputable def imfisStepPMF [Fintype V] (G : SimpleGraph V) (F : Set V) (R : V → V → Prop)
    (w : V → ℝ) (S : Finset V) : PMF (Finset V) := by
  classical
  exact if hA : (imfisAdmissibleFinset G F R S).Nonempty then
    (PMF.ofFinset
      (fun v ↦ if v ∈ imfisAdmissibleFinset G F R S then
        ENNReal.ofReal (Real.exp (-w v) / ∑ u ∈ imfisAdmissibleFinset G F R S, Real.exp (-w u))
        else 0)
      (imfisAdmissibleFinset G F R S)
      (imfisBoltzmann_sum_eq_one hA w)
      (fun _ hv ↦ ite_eq_right hv)).map (fun v ↦ insert v S)
  else PMF.pure S

/-- Definitional pointwise expansion of `ProbabilityTheory.imfisStepPMF`. -/
theorem imfisStepPMF_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (F : Set V)
    (R : V → V → Prop) (w : V → ℝ) (S T : Finset V) :
    imfisStepPMF G F R w S T =
      if (imfisAdmissibleFinset G F R S).Nonempty then
        ∑ v ∈ imfisAdmissibleFinset G F R S,
          if T = insert v S then
            ENNReal.ofReal
              (Real.exp (-w v) / ∑ u ∈ imfisAdmissibleFinset G F R S, Real.exp (-w u))
          else 0
      else PMF.pure S T := by
  classical
  dsimp [imfisStepPMF]
  by_cases hA : (imfisAdmissibleFinset G F R S).Nonempty
  · rw [dite_eq_left hA, ite_eq_left hA, PMF.map_apply, tsum_fintype]
    trans ∑ v : V, if v ∈ imfisAdmissibleFinset G F R S then
        if T = insert v S then ENNReal.ofReal
          (Real.exp (-w v) / ∑ u ∈ imfisAdmissibleFinset G F R S, Real.exp (-w u))
        else 0
      else 0
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [PMF.ofFinset_apply]
      by_cases hv : v ∈ imfisAdmissibleFinset G F R S
      · rw [ite_eq_left hv, ite_eq_left hv]; congr!
      · rw [ite_eq_right hv, ite_eq_right hv]; split_ifs <;> rfl
    · rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun v : V ↦ v ∈ imfisAdmissibleFinset G F R S) =
          imfisAdmissibleFinset G F R S := by ext v; simp
      rw [hfilt]
  · rw [dite_eq_right hA, ite_eq_right hA]
    simp only [PMF.pure_apply]

/-- When the admissible finset at `S` is empty, `imfisStepPMF` is the Dirac mass `PMF.pure S`. -/
@[simp]
theorem imfisStepPMF_of_eq_empty [Fintype V] (G : SimpleGraph V) (F : Set V)
    (R : V → V → Prop) (w : V → ℝ) (S : Finset V)
    (hA : imfisAdmissibleFinset G F R S = ∅) :
    imfisStepPMF G F R w S = PMF.pure S := by
  classical
  dsimp [imfisStepPMF]
  rw [dite_eq_right (Finset.not_nonempty_iff_eq_empty.mpr hA)]

/-- Exact `ℝ≥0∞` transition probability from `S` to `insert v S` for `v` admissible. -/
@[simp, grind =]
theorem imfisStepPMF_apply_insert [Fintype V] [DecidableEq V] (G : SimpleGraph V) (F : Set V)
    (R : V → V → Prop) (w : V → ℝ) (S : Finset V) {v : V}
    (hv : v ∈ imfisAdmissibleFinset G F R S) :
    imfisStepPMF G F R w S (insert v S) =
      ENNReal.ofReal
        (Real.exp (-w v) / ∑ u ∈ imfisAdmissibleFinset G F R S, Real.exp (-w u)) := by
  rw [imfisStepPMF_def, ite_eq_left ⟨v, hv⟩, Finset.sum_eq_single v]
  · simp
  · intro u hu huv
    rw [ite_eq_right]
    intro heq
    exact huv ((Finset.mem_insert.mp (heq ▸ Finset.mem_insert_self u S)).resolve_right
      (notMem_of_mem_imfisAdmissibleFinset hu))
  · exact fun hnv ↦ absurd hv hnv

/-- Exact real-valued transition probability from `S` to `insert v S` for `v` admissible. -/
theorem imfisStepPMF_toReal_apply_insert [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (F : Set V) (R : V → V → Prop) (w : V → ℝ) (S : Finset V) {v : V}
    (hv : v ∈ imfisAdmissibleFinset G F R S) :
    (imfisStepPMF G F R w S (insert v S)).toReal =
      Real.exp (-w v) / ∑ u ∈ imfisAdmissibleFinset G F R S, Real.exp (-w u) := by
  rw [imfisStepPMF_apply_insert G F R w S hv, ENNReal.toReal_ofReal (by positivity)]

/-- When `imfisAdmissibleFinset G F R S` is nonempty, `imfisStepPMF` assigns zero mass to every
`T` not of the form `insert v S` with `v` admissible. -/
theorem imfisStepPMF_apply_of_not_insert [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (F : Set V) (R : V → V → Prop) (w : V → ℝ) (S T : Finset V)
    (hA : (imfisAdmissibleFinset G F R S).Nonempty)
    (hT : ∀ v ∈ imfisAdmissibleFinset G F R S, T ≠ insert v S) :
    imfisStepPMF G F R w S T = 0 := by
  rw [imfisStepPMF_def, ite_eq_left hA]
  exact Finset.sum_eq_zero fun v hv ↦ ite_eq_right (hT v hv)

/-- Shifting vertex weights by a constant `c` preserves `imfisStepPMF`. -/
theorem imfisStepPMF_add_const [Fintype V] (G : SimpleGraph V) (F : Set V) (R : V → V → Prop)
    (w : V → ℝ) (c : ℝ) (S : Finset V) :
    imfisStepPMF G F R (fun v ↦ w v + c) S = imfisStepPMF G F R w S := by
  classical
  ext T
  rw [imfisStepPMF_def, imfisStepPMF_def]
  by_cases hA : (imfisAdmissibleFinset G F R S).Nonempty
  · rw [ite_eq_left hA, ite_eq_left hA]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs
    · congr 1
      have hexp : ∀ u : V, Real.exp (-(w u + c)) = Real.exp (-w u) * Real.exp (-c) :=
        fun u ↦ by rw [neg_add, Real.exp_add]
      simp_rw [hexp, ← Finset.sum_mul]
      exact mul_div_mul_right _ _ (Real.exp_ne_zero (-c))
    · rfl
  · rw [ite_eq_right hA, ite_eq_right hA]

/-- Support characterization of `imfisStepPMF` when the admissible finset is nonempty. -/
theorem mem_support_imfisStepPMF_iff_of_nonempty [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (F : Set V) (R : V → V → Prop) (w : V → ℝ) (S T : Finset V)
    (hA : (imfisAdmissibleFinset G F R S).Nonempty) :
    T ∈ (imfisStepPMF G F R w S).support ↔
      ∃ v ∈ imfisAdmissibleFinset G F R S, T = insert v S := by
  rw [PMF.mem_support_iff]
  constructor
  · intro hne; by_contra hno; push Not at hno
    exact hne (imfisStepPMF_apply_of_not_insert G F R w S T hA hno)
  · rintro ⟨v, hv, rfl⟩
    rw [imfisStepPMF_apply_insert G F R w S hv]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr
      (div_pos (Real.exp_pos _) (imfisBoltzmann_sum_pos hA w)))

/-- Support characterization of `imfisStepPMF` when the admissible finset is empty. -/
theorem mem_support_imfisStepPMF_iff_of_eq_empty [Fintype V] (G : SimpleGraph V) (F : Set V)
    (R : V → V → Prop) (w : V → ℝ) (S T : Finset V)
    (hA : imfisAdmissibleFinset G F R S = ∅) :
    T ∈ (imfisStepPMF G F R w S).support ↔ T = S := by
  rw [imfisStepPMF_of_eq_empty G F R w S hA, PMF.support_pure, Set.mem_singleton_iff]

/-- Every state in the support of `imfisStepPMF G F R w S` contains `S`. -/
theorem subset_of_mem_support_imfisStepPMF [Fintype V] {G : SimpleGraph V} {F : Set V}
    {R : V → V → Prop} {w : V → ℝ} {S T : Finset V}
    (hT : T ∈ (imfisStepPMF G F R w S).support) : S ⊆ T := by
  classical
  by_cases hA : (imfisAdmissibleFinset G F R S).Nonempty
  · obtain ⟨v, _, rfl⟩ := (mem_support_imfisStepPMF_iff_of_nonempty G F R w S T hA).mp hT
    exact Finset.subset_insert v S
  · rw [(mem_support_imfisStepPMF_iff_of_eq_empty G F R w S T
      (Finset.not_nonempty_iff_eq_empty.mp hA)).mp hT]

/-- When `imfisAdmissibleFinset G F R S` is nonempty, every state in `(imfisStepPMF G F R w
S).support` has cardinality `S.card + 1`. -/
theorem card_of_mem_support_imfisStepPMF_of_nonempty [Fintype V] {G : SimpleGraph V} {F : Set V}
    {R : V → V → Prop} {w : V → ℝ} {S T : Finset V}
    (hA : (imfisAdmissibleFinset G F R S).Nonempty)
    (hT : T ∈ (imfisStepPMF G F R w S).support) : T.card = S.card + 1 := by
  classical
  obtain ⟨v, hv, rfl⟩ := (mem_support_imfisStepPMF_iff_of_nonempty G F R w S T hA).mp hT
  exact Finset.card_insert_of_notMem (notMem_of_mem_imfisAdmissibleFinset hv)

/-- Independence invariant for `imfisStepPMF`: if `S` is independent in `G`, then every state in
`(imfisStepPMF G F R w S).support` is independent in `G`. -/
theorem isIndepSet_of_mem_support_imfisStepPMF [Fintype V] {G : SimpleGraph V} {F : Set V}
    {R : V → V → Prop} {w : V → ℝ} {S T : Finset V} (hInd : G.IsIndepSet (S : Set V))
    (hT : T ∈ (imfisStepPMF G F R w S).support) : G.IsIndepSet (T : Set V) := by
  classical
  by_cases hA : (imfisAdmissibleFinset G F R S).Nonempty
  · obtain ⟨v, hv, rfl⟩ := (mem_support_imfisStepPMF_iff_of_nonempty G F R w S T hA).mp hT
    exact isIndepSet_insert_of_mem_admissible hInd hv
  · rwa [(mem_support_imfisStepPMF_iff_of_eq_empty G F R w S T
      (Finset.not_nonempty_iff_eq_empty.mp hA)).mp hT]

/-- Forbidden-set invariant for `imfisStepPMF`: if `S` is disjoint from `F`, then every state in
`(imfisStepPMF G F R w S).support` is disjoint from `F`. -/
theorem notMem_forbidden_of_mem_support_imfisStepPMF [Fintype V] {G : SimpleGraph V} {F : Set V}
    {R : V → V → Prop} {w : V → ℝ} {S T : Finset V} (hF : ∀ v ∈ S, v ∉ F)
    (hT : T ∈ (imfisStepPMF G F R w S).support) : ∀ v ∈ T, v ∉ F := by
  classical
  by_cases hA : (imfisAdmissibleFinset G F R S).Nonempty
  · obtain ⟨v, hv, rfl⟩ := (mem_support_imfisStepPMF_iff_of_nonempty G F R w S T hA).mp hT
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | huS
    · exact ((mem_imfisAdmissibleFinset_iff G F R S u).mp hv).2.2.1
    · exact hF u huS
  · rwa [(mem_support_imfisStepPMF_iff_of_eq_empty G F R w S T
      (Finset.not_nonempty_iff_eq_empty.mp hA)).mp hT]

/-- Pairwise non-equivalence invariant for `imfisStepPMF` under an equivalence relation `R`. -/
theorem pairwise_not_rel_of_mem_support_imfisStepPMF [Fintype V] {G : SimpleGraph V} {F : Set V}
    {R : V → V → Prop} (hR : Equivalence R) {w : V → ℝ} {S T : Finset V}
    (hPair : (S : Set V).Pairwise fun u v ↦ ¬ R u v)
    (hT : T ∈ (imfisStepPMF G F R w S).support) : (T : Set V).Pairwise fun u v ↦ ¬ R u v := by
  classical
  by_cases hA : (imfisAdmissibleFinset G F R S).Nonempty
  · obtain ⟨v, hv, rfl⟩ := (mem_support_imfisStepPMF_iff_of_nonempty G F R w S T hA).mp hT
    exact pairwise_not_rel_insert_of_mem_admissible hR hPair hv
  · rwa [(mem_support_imfisStepPMF_iff_of_eq_empty G F R w S T
      (Finset.not_nonempty_iff_eq_empty.mp hA)).mp hT]

end StepPMF

section StateAndLimitPMF

variable {V : Type*}

/-- State distribution after `r` steps of the iterative maximal feasible independent set Markov
chain starting from `∅`. -/
noncomputable def imfisStatePMF [Fintype V] (G : SimpleGraph V) (F : Set V)
    (R : V → V → Prop) (w : V → ℝ) : ℕ → PMF (Finset V)
  | 0 => PMF.pure ∅
  | r + 1 => (imfisStatePMF G F R w r).bind (imfisStepPMF G F R w)

/-- Base case `r = 0` of `ProbabilityTheory.imfisStatePMF`. -/
@[simp, grind =]
theorem imfisStatePMF_zero [Fintype V] (G : SimpleGraph V) (F : Set V) (R : V → V → Prop)
    (w : V → ℝ) : imfisStatePMF G F R w 0 = PMF.pure ∅ := by rfl

/-- One-step recurrence of `ProbabilityTheory.imfisStatePMF`. -/
theorem imfisStatePMF_succ [Fintype V] (G : SimpleGraph V) (F : Set V) (R : V → V → Prop)
    (w : V → ℝ) (r : ℕ) :
    imfisStatePMF G F R w (r + 1) = (imfisStatePMF G F R w r).bind (imfisStepPMF G F R w) := by
  rfl

/-- Stationary limit distribution of the iterative maximal feasible independent set Markov chain,
obtained after `Fintype.card V` steps. -/
noncomputable def imfisLimitPMF [Fintype V] (G : SimpleGraph V) (F : Set V)
    (R : V → V → Prop) (w : V → ℝ) : PMF (Finset V) :=
  imfisStatePMF G F R w (Fintype.card V)

/-- Definitional expansion of `ProbabilityTheory.imfisLimitPMF`. -/
theorem imfisLimitPMF_def [Fintype V] (G : SimpleGraph V) (F : Set V) (R : V → V → Prop)
    (w : V → ℝ) : imfisLimitPMF G F R w = imfisStatePMF G F R w (Fintype.card V) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.imfisLimitPMF`. -/
theorem imfisLimitPMF_apply [Fintype V] (G : SimpleGraph V) (F : Set V) (R : V → V → Prop)
    (w : V → ℝ) (S : Finset V) :
    imfisLimitPMF G F R w S = imfisStatePMF G F R w (Fintype.card V) S := by rfl

/-- Shifting vertex weights by a constant `c` preserves `imfisStatePMF`. -/
theorem imfisStatePMF_add_const [Fintype V] (G : SimpleGraph V) (F : Set V) (R : V → V → Prop)
    (w : V → ℝ) (c : ℝ) (r : ℕ) :
    imfisStatePMF G F R (fun v ↦ w v + c) r = imfisStatePMF G F R w r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [imfisStatePMF_succ, imfisStatePMF_succ, ih]
    congr 1; funext S; exact imfisStepPMF_add_const G F R w c S

/-- Shifting vertex weights by a constant `c` preserves `imfisLimitPMF`. -/
theorem imfisLimitPMF_add_const [Fintype V] (G : SimpleGraph V) (F : Set V) (R : V → V → Prop)
    (w : V → ℝ) (c : ℝ) :
    imfisLimitPMF G F R (fun v ↦ w v + c) = imfisLimitPMF G F R w :=
  imfisStatePMF_add_const G F R w c (Fintype.card V)

/-- Every state in `(imfisStatePMF G F R w r).support` has cardinality at most `r`. -/
theorem card_le_of_mem_support_imfisStatePMF [Fintype V] {G : SimpleGraph V} {F : Set V}
    {R : V → V → Prop} {w : V → ℝ} {r : ℕ} {S : Finset V}
    (hS : S ∈ (imfisStatePMF G F R w r).support) : S.card ≤ r := by
  induction r generalizing S with
  | zero =>
    rw [imfisStatePMF_zero, PMF.support_pure, Set.mem_singleton_iff] at hS; simp [hS]
  | succ r ih =>
    rw [imfisStatePMF_succ, PMF.mem_support_bind_iff] at hS
    obtain ⟨T, hT, hTS⟩ := hS
    have hTcard := ih hT
    classical
    by_cases hA : (imfisAdmissibleFinset G F R T).Nonempty
    · rw [card_of_mem_support_imfisStepPMF_of_nonempty hA hTS]; omega
    · rw [(mem_support_imfisStepPMF_iff_of_eq_empty G F R w T S
        (Finset.not_nonempty_iff_eq_empty.mp hA)).mp hTS]
      omega

/-- Any state in `(imfisStatePMF G F R w r).support` of cardinality strictly less than `r` has
empty admissible set. -/
theorem imfisAdmissibleFinset_eq_empty_of_mem_support_imfisStatePMF_of_card_lt [Fintype V]
    {G : SimpleGraph V} {F : Set V} {R : V → V → Prop} {w : V → ℝ} {r : ℕ} {S : Finset V}
    (hS : S ∈ (imfisStatePMF G F R w r).support) (hcard : S.card < r) :
    imfisAdmissibleFinset G F R S = ∅ := by
  induction r generalizing S with
  | zero => omega
  | succ r ih =>
    rw [imfisStatePMF_succ, PMF.mem_support_bind_iff] at hS
    obtain ⟨T, hT, hTS⟩ := hS
    classical
    by_cases hA : (imfisAdmissibleFinset G F R T).Nonempty
    · rw [card_of_mem_support_imfisStepPMF_of_nonempty hA hTS] at hcard
      exact absurd (ih hT (by omega)) (Finset.nonempty_iff_ne_empty.mp hA)
    · have hemp : imfisAdmissibleFinset G F R T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
      rwa [(mem_support_imfisStepPMF_iff_of_eq_empty G F R w T S hemp).mp hTS]

/-- Every state in the support of `imfisLimitPMF G F R w` has empty admissible set. -/
theorem imfisAdmissibleFinset_eq_empty_of_mem_support_imfisLimitPMF [Fintype V]
    {G : SimpleGraph V} {F : Set V} {R : V → V → Prop} {w : V → ℝ} {S : Finset V}
    (hS : S ∈ (imfisLimitPMF G F R w).support) : imfisAdmissibleFinset G F R S = ∅ := by
  rcases lt_or_eq_of_le S.card_le_univ with hlt | heq
  · exact imfisAdmissibleFinset_eq_empty_of_mem_support_imfisStatePMF_of_card_lt hS hlt
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    exact notMem_of_mem_imfisAdmissibleFinset hv ((Finset.card_eq_iff_eq_univ S).mp heq ▸
      Finset.mem_univ v)

/-- The chain stabilizes at step `Fintype.card V`: step `Fintype.card V + 1` agrees with
`imfisLimitPMF`. -/
theorem imfisStatePMF_succ_eq_imfisLimitPMF [Fintype V] (G : SimpleGraph V) (F : Set V)
    (R : V → V → Prop) (w : V → ℝ) :
    imfisStatePMF G F R w (Fintype.card V + 1) = imfisLimitPMF G F R w := by
  rw [imfisStatePMF_succ, imfisLimitPMF_def]
  ext S
  rw [PMF.bind_apply, tsum_eq_single S]
  · by_cases hsupp : S ∈ (imfisStatePMF G F R w (Fintype.card V)).support
    · have hemp := imfisAdmissibleFinset_eq_empty_of_mem_support_imfisLimitPMF hsupp
      rw [imfisStepPMF_of_eq_empty G F R w S hemp, PMF.pure_apply, ite_eq_left rfl, mul_one]
    · rw [(PMF.apply_eq_zero_iff _ S).mpr hsupp, zero_mul]
  · intro T hTS
    by_cases hsupp : T ∈ (imfisStatePMF G F R w (Fintype.card V)).support
    · have hemp := imfisAdmissibleFinset_eq_empty_of_mem_support_imfisLimitPMF hsupp
      rw [imfisStepPMF_of_eq_empty G F R w T hemp, PMF.pure_apply, ite_eq_right hTS.symm,
        mul_zero]
    · rw [(PMF.apply_eq_zero_iff _ T).mpr hsupp, zero_mul]

/-- Stabilization theorem: for all `r ≥ Fintype.card V`, `imfisStatePMF G F R w r` equals
`imfisLimitPMF G F R w`. -/
theorem imfisStatePMF_eq_imfisLimitPMF_of_le [Fintype V] (G : SimpleGraph V) (F : Set V)
    (R : V → V → Prop) (w : V → ℝ) {r : ℕ} (hr : Fintype.card V ≤ r) :
    imfisStatePMF G F R w r = imfisLimitPMF G F R w := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
  induction m with
  | zero => rw [Nat.add_zero, imfisLimitPMF_def]
  | succ m ih =>
    rw [← Nat.add_assoc, imfisStatePMF_succ, ih (Nat.le_add_right _ _)]
    conv_lhs => rw [imfisLimitPMF_def, ← imfisStatePMF_succ]
    exact imfisStatePMF_succ_eq_imfisLimitPMF G F R w

/-- Every state in `(imfisStatePMF G F R w r).support` is an independent set of `G`. -/
theorem isIndepSet_of_mem_support_imfisStatePMF [Fintype V] {G : SimpleGraph V} {F : Set V}
    {R : V → V → Prop} {w : V → ℝ} {r : ℕ} {S : Finset V}
    (hS : S ∈ (imfisStatePMF G F R w r).support) : G.IsIndepSet (S : Set V) := by
  induction r generalizing S with
  | zero =>
    rw [imfisStatePMF_zero, PMF.support_pure, Set.mem_singleton_iff] at hS
    simp [hS, SimpleGraph.IsIndepSet]
  | succ r ih =>
    rw [imfisStatePMF_succ, PMF.mem_support_bind_iff] at hS
    obtain ⟨T, hT, hTS⟩ := hS
    exact isIndepSet_of_mem_support_imfisStepPMF (ih hT) hTS

/-- Every state in `(imfisStatePMF G F R w r).support` is disjoint from `F`. -/
theorem notMem_forbidden_of_mem_support_imfisStatePMF [Fintype V] {G : SimpleGraph V}
    {F : Set V} {R : V → V → Prop} {w : V → ℝ} {r : ℕ} {S : Finset V}
    (hS : S ∈ (imfisStatePMF G F R w r).support) : ∀ v ∈ S, v ∉ F := by
  induction r generalizing S with
  | zero =>
    rw [imfisStatePMF_zero, PMF.support_pure, Set.mem_singleton_iff] at hS; simp [hS]
  | succ r ih =>
    rw [imfisStatePMF_succ, PMF.mem_support_bind_iff] at hS
    obtain ⟨T, hT, hTS⟩ := hS
    exact notMem_forbidden_of_mem_support_imfisStepPMF (ih hT) hTS

/-- Under an equivalence relation `R`, every state in `(imfisStatePMF G F R w r).support` has
pairwise `R`-inequivalent elements. -/
theorem pairwise_not_rel_of_mem_support_imfisStatePMF [Fintype V] {G : SimpleGraph V}
    {F : Set V} {R : V → V → Prop} (hR : Equivalence R) {w : V → ℝ} {r : ℕ} {S : Finset V}
    (hS : S ∈ (imfisStatePMF G F R w r).support) : (S : Set V).Pairwise fun u v ↦ ¬ R u v := by
  induction r generalizing S with
  | zero =>
    rw [imfisStatePMF_zero, PMF.support_pure, Set.mem_singleton_iff] at hS; simp [hS]
  | succ r ih =>
    rw [imfisStatePMF_succ, PMF.mem_support_bind_iff] at hS
    obtain ⟨T, hT, hTS⟩ := hS
    exact pairwise_not_rel_of_mem_support_imfisStepPMF hR (ih hT) hTS

/-- Under an equivalence relation `R`, every state in `(imfisLimitPMF G F R w).support` is a
maximal feasible independent set. -/
theorem mem_support_imfisLimitPMF_maximal [Fintype V] {G : SimpleGraph V} {F : Set V}
    {R : V → V → Prop} (hR : Equivalence R) {w : V → ℝ} {S : Finset V}
    (hS : S ∈ (imfisLimitPMF G F R w).support) :
    G.IsIndepSet (S : Set V) ∧ (∀ v ∈ S, v ∉ F) ∧
      ((S : Set V).Pairwise fun u v ↦ ¬ R u v) ∧ imfisAdmissibleFinset G F R S = ∅ :=
  ⟨isIndepSet_of_mem_support_imfisStatePMF hS,
    notMem_forbidden_of_mem_support_imfisStatePMF hS,
    pairwise_not_rel_of_mem_support_imfisStatePMF hR hS,
    imfisAdmissibleFinset_eq_empty_of_mem_support_imfisLimitPMF hS⟩

/-- Once a state `S` has empty admissible set, its probability stabilizes for all `r ≥ S.card`. -/
theorem imfisStatePMF_eq_of_admissible_empty [Fintype V] (G : SimpleGraph V) (F : Set V)
    (R : V → V → Prop) (w : V → ℝ) {S : Finset V} (hemp : imfisAdmissibleFinset G F R S = ∅) :
    ∀ {r : ℕ}, S.card ≤ r → imfisStatePMF G F R w r S = imfisStatePMF G F R w S.card S := by
  intro r hr
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc, imfisStatePMF_succ, PMF.bind_apply, tsum_eq_single S]
    · rw [imfisStepPMF_of_eq_empty G F R w S hemp, PMF.pure_apply, ite_eq_left rfl, mul_one,
        ih (Nat.le_add_right _ _)]
    · intro T hTS
      by_cases hsupp : T ∈ (imfisStatePMF G F R w (S.card + m)).support
      · classical
        by_cases hA : (imfisAdmissibleFinset G F R T).Nonempty
        · by_cases hST : S ∈ (imfisStepPMF G F R w T).support
          · have hTcard := card_le_of_mem_support_imfisStatePMF hsupp
            have hScard := card_of_mem_support_imfisStepPMF_of_nonempty hA hST
            exact absurd (imfisAdmissibleFinset_eq_empty_of_mem_support_imfisStatePMF_of_card_lt
              hsupp (by omega)) (Finset.nonempty_iff_ne_empty.mp hA)
          · rw [(PMF.apply_eq_zero_iff _ S).mpr hST, mul_zero]
        · rw [imfisStepPMF_of_eq_empty G F R w T (Finset.not_nonempty_iff_eq_empty.mp hA),
            PMF.pure_apply, ite_eq_right hTS.symm, mul_zero]
      · rw [(PMF.apply_eq_zero_iff _ T).mpr hsupp, zero_mul]

/-- Any state `S` with empty admissible set has `imfisLimitPMF G F R w S` equal to
`imfisStatePMF G F R w S.card S`. -/
theorem imfisLimitPMF_apply_of_admissible_empty [Fintype V] (G : SimpleGraph V) (F : Set V)
    (R : V → V → Prop) (w : V → ℝ) {S : Finset V} (hemp : imfisAdmissibleFinset G F R S = ∅) :
    imfisLimitPMF G F R w S = imfisStatePMF G F R w S.card S :=
  imfisStatePMF_eq_of_admissible_empty G F R w hemp S.card_le_univ

private lemma fin_snoc_injective_and_image [DecidableEq V] {r : ℕ} {S : Finset V} {v : V}
    (hv : v ∈ S) {π' : Fin r → V} (hinj : Function.Injective π')
    (him : Finset.univ.image π' = S.erase v) :
    Function.Injective (Fin.snoc π' v) ∧ Finset.univ.image (Fin.snoc π' v) = S := by
  constructor
  · intro i j hij
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j' =>
        rw [Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact absurd hij.symm (Finset.ne_of_mem_erase
          (him ▸ Finset.mem_image_of_mem π' (Finset.mem_univ j')))
    | cast i' =>
      induction j using Fin.lastCases with
      | last =>
        rw [Fin.snoc_castSucc, Fin.snoc_last] at hij
        exact absurd hij (Finset.ne_of_mem_erase
          (him ▸ Finset.mem_image_of_mem π' (Finset.mem_univ i')))
      | cast j' =>
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij
        exact congrArg Fin.castSucc (hinj hij)
  · ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      refine Fin.lastCases (by simpa using hv) (fun i' ↦ ?_) i
      rw [Fin.snoc_castSucc]
      exact Finset.erase_subset v S (him ▸ Finset.mem_image_of_mem π' (Finset.mem_univ i'))
    · intro hx
      by_cases hxv : x = v
      · exact ⟨Fin.last r, by simp [hxv]⟩
      · obtain ⟨i', hi'⟩ := Finset.mem_image.mp (him ▸ Finset.mem_erase.mpr ⟨hxv, hx⟩)
        exact ⟨Fin.castSucc i', by simpa [Fin.snoc_castSucc] using hi'⟩

private lemma fin_init_injective_and_image [DecidableEq V] {r : ℕ} {S : Finset V}
    {π : Fin (r + 1) → V} (hinj : Function.Injective π) (him : Finset.univ.image π = S) :
    Function.Injective (Fin.init π) ∧
      Finset.univ.image (Fin.init π) = S.erase (π (Fin.last r)) := by
  refine ⟨fun i j hij ↦ Fin.castSucc_injective r (hinj hij), ?_⟩
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, Fin.init_def]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨fun heq ↦ (Fin.castSucc_lt_last i).ne (hinj heq),
      him ▸ Finset.mem_image_of_mem π (Finset.mem_univ i.castSucc)⟩
  · rintro ⟨hne, hxS⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (him ▸ hxS)
    exact Fin.lastCases (fun h ↦ (h rfl).elim) (fun i _ ↦ ⟨i, rfl⟩) j hne

private lemma image_filter_lt_snoc_castSucc [DecidableEq V] {r : ℕ} (π' : Fin r → V) (v : V)
    (i : Fin r) :
    Finset.image (Fin.snoc π' v) (Finset.univ.filter (· < Fin.castSucc i)) =
      Finset.image π' (Finset.univ.filter (· < i)) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine Fin.lastCases (fun hlt ↦ absurd hlt (not_lt.mpr (Fin.le_last i.castSucc)))
      (fun j' hlt ↦ ⟨j', Fin.castSucc_lt_castSucc_iff.mp hlt, by simp⟩) j hj
  · rintro ⟨j, hj, rfl⟩
    exact ⟨Fin.castSucc j, Fin.castSucc_lt_castSucc_iff.mpr hj, by simp⟩

private lemma image_filter_lt_snoc_last [DecidableEq V] {r : ℕ} (π' : Fin r → V) (v : V) :
    Finset.image (Fin.snoc π' v) (Finset.univ.filter (· < Fin.last r)) =
      Finset.univ.image π' := by
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, hj, hx⟩ ↦ hx ▸ Fin.lastCases (fun h ↦ (lt_irrefl _ h).elim)
    (fun j' _ ↦ ⟨j', by simp⟩) j hj, fun ⟨j, hj⟩ ↦ ⟨Fin.castSucc j, Fin.castSucc_lt_last j,
      by simpa using hj⟩⟩

/-- Exact trajectory-sum formula at step `k = S.card`: for any feasible independent set `S` of
cardinality `k`, `(imfisStatePMF G F R w k S).toReal` equals the sum over all orderings `π` of `S`
of the sequential Boltzmann transition product. -/
theorem imfisStatePMF_card_toReal_eq_sum_bijections [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (F : Set V) (R : V → V → Prop) (w : V → ℝ)
    {S : Finset V} {k : ℕ} (hk : S.card = k)
    (hInd : G.IsIndepSet (S : Set V)) (hF : ∀ v ∈ S, v ∉ F)
    (hPair : (S : Set V).Pairwise fun u v ↦ ¬ R u v) :
    (imfisStatePMF G F R w k S).toReal =
      ∑ π ∈ (Finset.univ : Finset (Fin k → V)).filter
          (fun π ↦ Function.Injective π ∧ Finset.univ.image π = S),
        ∏ i : Fin k,
          Real.exp (-w (π i)) /
            ∑ u ∈ imfisAdmissibleFinset G F R (Finset.image π (Finset.univ.filter (· < i))),
              Real.exp (-w u) := by
  induction k generalizing S with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.mp hk
    subst hS
    rw [imfisStatePMF_zero, PMF.pure_apply, ite_eq_left rfl, ENNReal.toReal_one]
    have hfilt : (Finset.univ : Finset (Fin 0 → V)).filter
        (fun π ↦ Function.Injective π ∧ Finset.univ.image π = (∅ : Finset V)) =
        {Fin.elim0} := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim _ _,
        fun h ↦ h ▸ ⟨Function.injective_of_subsingleton _, by simp⟩⟩
    rw [hfilt, Finset.sum_singleton]; simp
  | succ r ih =>
    have hbind : (imfisStatePMF G F R w (r + 1) S).toReal =
        ∑ v ∈ S, (imfisStatePMF G F R w r (S.erase v)).toReal *
          (imfisStepPMF G F R w (S.erase v) S).toReal := by
      rw [imfisStatePMF_succ, PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum (fun T _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ T)
          (PMF.apply_ne_top _ S))]
      simp_rw [ENNReal.toReal_mul]
      have hsub : ∀ T : Finset V,
          (imfisStatePMF G F R w r T).toReal * (imfisStepPMF G F R w T S).toReal ≠ 0 →
            ∃ v ∈ S, T = S.erase v := by
        intro T hne
        have hTsupp : T ∈ (imfisStatePMF G F R w r).support :=
          (PMF.mem_support_iff _ T).mpr fun h0 ↦ hne (by simp [h0])
        have hSsupp : S ∈ (imfisStepPMF G F R w T).support :=
          (PMF.mem_support_iff _ S).mpr fun h0 ↦ hne (by simp [h0])
        have hTle : T.card ≤ r := card_le_of_mem_support_imfisStatePMF hTsupp
        by_cases hA : (imfisAdmissibleFinset G F R T).Nonempty
        · obtain ⟨v, hvA, rfl⟩ :=
            (mem_support_imfisStepPMF_iff_of_nonempty G F R w T S hA).mp hSsupp
          exact ⟨v, Finset.mem_insert_self v T,
            (Finset.erase_insert (notMem_of_mem_imfisAdmissibleFinset hvA)).symm⟩
        · have hTS := (mem_support_imfisStepPMF_iff_of_eq_empty G F R w T S
            (Finset.not_nonempty_iff_eq_empty.mp hA)).mp hSsupp
          rw [← hTS, hk] at hTle; omega
      rw [← Finset.sum_subset (Finset.subset_univ (S.image (fun v ↦ S.erase v)))]
      · rw [Finset.sum_image]
        intro v₁ hv₁ v₂ _ heq
        by_contra h12
        dsimp only at heq
        have hmem : v₁ ∈ S.erase v₂ := Finset.mem_erase.mpr ⟨h12, hv₁⟩
        rw [← heq] at hmem
        exact Finset.notMem_erase v₁ S hmem
      · intro T _ hTnot
        by_contra hne
        obtain ⟨v, hvS, rfl⟩ := hsub T hne
        exact hTnot (Finset.mem_image.mpr ⟨v, hvS, rfl⟩)
    have hstep_sum : ∀ v ∈ S,
        (imfisStatePMF G F R w r (S.erase v)).toReal *
          (imfisStepPMF G F R w (S.erase v) S).toReal =
        ∑ π' ∈ (Finset.univ : Finset (Fin r → V)).filter
            (fun π' ↦ Function.Injective π' ∧ Finset.univ.image π' = S.erase v),
          (∏ i : Fin r, Real.exp (-w (π' i)) /
              ∑ u ∈ imfisAdmissibleFinset G F R (Finset.image π' (Finset.univ.filter (· < i))),
                Real.exp (-w u)) *
            (Real.exp (-w v) /
              ∑ u ∈ imfisAdmissibleFinset G F R (S.erase v), Real.exp (-w u)) := by
      intro v hv
      have hstep := imfisStepPMF_toReal_apply_insert G F R w (S.erase v)
        (mem_imfisAdmissibleFinset_erase hInd hF hPair hv)
      rw [Finset.insert_erase hv] at hstep
      rw [ih (by rw [Finset.card_erase_of_mem hv, hk, Nat.add_sub_cancel])
        (hInd.mono (Finset.coe_subset.mpr (Finset.erase_subset v S)))
        (fun x hx ↦ hF x (Finset.erase_subset v S hx))
        (hPair.mono (Finset.coe_subset.mpr (Finset.erase_subset v S))), hstep, Finset.sum_mul]
    rw [hbind]
    simp_rw [Finset.sum_congr rfl hstep_sum]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ Fin.snoc p.2 p.1) ?_ ?_ ?_ ?_
    · rintro ⟨v, π'⟩ hp
      rw [Finset.mem_sigma, Finset.mem_filter] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fin_snoc_injective_and_image hp.1 hp.2.2.1 hp.2.2.2⟩
    · rintro ⟨v₁, π₁⟩ _ ⟨v₂, π₂⟩ _ heq
      have hv_eq : v₁ = v₂ := by simpa [Fin.snoc_last] using congrFun heq (Fin.last r)
      subst hv_eq
      have hπ_eq : π₁ = π₂ := by simpa [Fin.init_snoc] using congrArg Fin.init heq
      subst hπ_eq; rfl
    · intro π hπ
      rw [Finset.mem_filter] at hπ
      have hv : π (Fin.last r) ∈ S :=
        hπ.2.2 ▸ Finset.mem_image_of_mem π (Finset.mem_univ (Fin.last r))
      exact ⟨⟨π (Fin.last r), Fin.init π⟩, Finset.mem_sigma.mpr ⟨hv,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fin_init_injective_and_image hπ.2.1 hπ.2.2⟩⟩, Fin.snoc_init_self π⟩
    · rintro ⟨v, π'⟩ hp
      rw [Finset.mem_sigma, Finset.mem_filter] at hp
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Fin.snoc_castSucc, image_filter_lt_snoc_castSucc]
      · rw [Fin.snoc_last, image_filter_lt_snoc_last, hp.2.2.2]

/-- Exact trajectory-sum formula for `imfisLimitPMF`: for any maximal feasible independent set
`S` of cardinality `k`, `(imfisLimitPMF G F R w S).toReal` equals the trajectory sum over all
orderings `π` of `S`. -/
theorem imfisLimitPMF_toReal_eq_sum_bijections [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (F : Set V) (R : V → V → Prop) (w : V → ℝ)
    {S : Finset V} {k : ℕ} (hk : S.card = k)
    (hInd : G.IsIndepSet (S : Set V)) (hF : ∀ v ∈ S, v ∉ F)
    (hPair : (S : Set V).Pairwise fun u v ↦ ¬ R u v)
    (hmax : imfisAdmissibleFinset G F R S = ∅) :
    (imfisLimitPMF G F R w S).toReal =
      ∑ π ∈ (Finset.univ : Finset (Fin k → V)).filter
          (fun π ↦ Function.Injective π ∧ Finset.univ.image π = S),
        ∏ i : Fin k,
          Real.exp (-w (π i)) /
            ∑ u ∈ imfisAdmissibleFinset G F R (Finset.image π (Finset.univ.filter (· < i))),
              Real.exp (-w u) := by
  rw [imfisLimitPMF_apply_of_admissible_empty G F R w hmax, hk]
  exact imfisStatePMF_card_toReal_eq_sum_bijections G F R w hk hInd hF hPair

private lemma exists_ordering_of_card_eq [DecidableEq V] {S : Finset V} {k : ℕ}
    (hk : S.card = k) :
    ∃ π : Fin k → V, Function.Injective π ∧ Finset.univ.image π = S := by
  let e : Fin k ≃ S := (Fintype.equivFinOfCardEq (by simpa using hk)).symm
  refine ⟨fun i ↦ (e i).1, fun i j h ↦ e.injective (Subtype.ext h), ?_⟩
  ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩

/-- Every feasible independent set `S` has strictly positive probability at step `S.card`. -/
theorem imfisStatePMF_card_pos_of_feasible [Fintype V] (G : SimpleGraph V)
    (F : Set V) (R : V → V → Prop) (w : V → ℝ) {S : Finset V} {k : ℕ} (hk : S.card = k)
    (hInd : G.IsIndepSet (S : Set V)) (hF : ∀ v ∈ S, v ∉ F)
    (hPair : (S : Set V).Pairwise fun u v ↦ ¬ R u v) :
    0 < (imfisStatePMF G F R w k S).toReal := by
  classical
  rw [imfisStatePMF_card_toReal_eq_sum_bijections G F R w hk hInd hF hPair]
  obtain ⟨π₀, hinj₀, him₀⟩ := exists_ordering_of_card_eq hk
  refine Finset.sum_pos' (fun π _ ↦ Finset.prod_nonneg fun i _ ↦ by positivity)
    ⟨π₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj₀, him₀⟩, Finset.prod_pos fun i _ ↦ ?_⟩
  have hmem : π₀ i ∈ S := him₀ ▸ Finset.mem_image_of_mem π₀ (Finset.mem_univ i)
  have hsub : Finset.image π₀ (Finset.univ.filter (· < i)) ⊆ S := fun u hu ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    exact him₀ ▸ Finset.mem_image_of_mem π₀ (Finset.mem_univ j)
  have hnot : π₀ i ∉ Finset.image π₀ (Finset.univ.filter (· < i)) := fun h ↦ by
    obtain ⟨j, hj, hij⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hj).2.ne (hinj₀ hij)
  have hadm : π₀ i ∈ imfisAdmissibleFinset G F R
      (Finset.image π₀ (Finset.univ.filter (· < i))) := by
    rw [mem_imfisAdmissibleFinset_iff]
    refine ⟨hnot, fun u hu hadj ↦ hInd (hsub hu) hmem (fun h ↦ hnot (h ▸ hu)) hadj,
      hF (π₀ i) hmem, fun u hu hR ↦ hPair (hsub hu) hmem (fun h ↦ hnot (h ▸ hu)) hR⟩
  exact div_pos (Real.exp_pos _) (imfisBoltzmann_sum_pos ⟨π₀ i, hadm⟩ w)

/-- Every maximal feasible independent set `S` has strictly positive limit probability and lies in
`(imfisLimitPMF G F R w).support`. -/
theorem imfisLimitPMF_pos_of_feasible_maximal [Fintype V] (G : SimpleGraph V) (F : Set V)
    (R : V → V → Prop) (w : V → ℝ) {S : Finset V}
    (hInd : G.IsIndepSet (S : Set V)) (hF : ∀ v ∈ S, v ∉ F)
    (hPair : (S : Set V).Pairwise fun u v ↦ ¬ R u v)
    (hmax : imfisAdmissibleFinset G F R S = ∅) :
    S ∈ (imfisLimitPMF G F R w).support ∧ 0 < (imfisLimitPMF G F R w S).toReal := by
  have hpos : 0 < (imfisLimitPMF G F R w S).toReal := by
    rw [imfisLimitPMF_apply_of_admissible_empty G F R w hmax]
    exact imfisStatePMF_card_pos_of_feasible G F R w rfl hInd hF hPair
  exact ⟨(PMF.mem_support_iff _ S).mpr fun h0 ↦ by simp [h0] at hpos, hpos⟩

/-- Under an equivalence relation `R`, `(imfisLimitPMF G F R w).support` consists precisely of all
maximal feasible independent sets of `G`. -/
theorem mem_support_imfisLimitPMF_iff [Fintype V] {G : SimpleGraph V} {F : Set V}
    {R : V → V → Prop} (hR : Equivalence R) (w : V → ℝ) (S : Finset V) :
    S ∈ (imfisLimitPMF G F R w).support ↔
      G.IsIndepSet (S : Set V) ∧ (∀ v ∈ S, v ∉ F) ∧
        ((S : Set V).Pairwise fun u v ↦ ¬ R u v) ∧ imfisAdmissibleFinset G F R S = ∅ :=
  ⟨fun h ↦ mem_support_imfisLimitPMF_maximal hR h, fun ⟨hInd, hF, hPair, hmax⟩ ↦
    (imfisLimitPMF_pos_of_feasible_maximal G F R w hInd hF hPair hmax).1⟩

end StateAndLimitPMF

section IMISSpecialization

variable {V : Type*}

/-- Uniform iterative maximal independent set transition (`F = ∅`, `R = Eq`, `w = 0`). -/
noncomputable def imisStepPMF [Fintype V] (G : SimpleGraph V) (S : Finset V) : PMF (Finset V) :=
  imfisStepPMF G ∅ Eq 0 S

/-- Definitional expansion of `ProbabilityTheory.imisStepPMF`. -/
theorem imisStepPMF_def [Fintype V] (G : SimpleGraph V) :
    imisStepPMF G = imfisStepPMF G ∅ Eq 0 := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.imisStepPMF`. -/
@[simp, grind =]
theorem imisStepPMF_apply [Fintype V] (G : SimpleGraph V) (S T : Finset V) :
    imisStepPMF G S T = imfisStepPMF G ∅ Eq 0 S T := by rfl

/-- Uniform iterative maximal independent set state distribution after `r` steps. -/
noncomputable def imisStatePMF [Fintype V] (G : SimpleGraph V) : ℕ → PMF (Finset V) :=
  imfisStatePMF G ∅ Eq 0

/-- Definitional expansion of `ProbabilityTheory.imisStatePMF`. -/
theorem imisStatePMF_def [Fintype V] (G : SimpleGraph V) :
    imisStatePMF G = imfisStatePMF G ∅ Eq 0 := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.imisStatePMF`. -/
@[simp, grind =]
theorem imisStatePMF_apply [Fintype V] (G : SimpleGraph V) (r : ℕ) (S : Finset V) :
    imisStatePMF G r S = imfisStatePMF G ∅ Eq 0 r S := by rfl

/-- Base case `r = 0` of `ProbabilityTheory.imisStatePMF`. -/
theorem imisStatePMF_zero [Fintype V] (G : SimpleGraph V) :
    imisStatePMF G 0 = PMF.pure ∅ := by rfl

/-- One-step recurrence of `ProbabilityTheory.imisStatePMF`. -/
theorem imisStatePMF_succ [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    imisStatePMF G (r + 1) = (imisStatePMF G r).bind (imisStepPMF G) := by rfl

/-- Uniform iterative maximal independent set limit distribution at step `Fintype.card V`. -/
noncomputable def imisLimitPMF [Fintype V] (G : SimpleGraph V) : PMF (Finset V) :=
  imfisLimitPMF G ∅ Eq 0

/-- Definitional expansion of `ProbabilityTheory.imisLimitPMF`. -/
theorem imisLimitPMF_def [Fintype V] (G : SimpleGraph V) :
    imisLimitPMF G = imfisLimitPMF G ∅ Eq 0 := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.imisLimitPMF`. -/
@[simp, grind =]
theorem imisLimitPMF_apply [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    imisLimitPMF G S = imfisLimitPMF G ∅ Eq 0 S := by rfl

/-- Exact real-valued transition probability of `imisStepPMF` to `insert v S` for
`v ∉ G.finsetClosedNeighborFinset S`. -/
theorem imisStepPMF_toReal_apply_insert [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) {v : V} (hv : v ∈ Finset.univ \ G.finsetClosedNeighborFinset S) :
    (imisStepPMF G S (insert v S)).toReal =
      1 / ((Finset.univ \ G.finsetClosedNeighborFinset S).card : ℝ) := by
  have hv' : v ∈ imfisAdmissibleFinset G ∅ Eq S := by rwa [imfisAdmissibleFinset_empty_eq_sdiff]
  rw [imisStepPMF_apply, imfisStepPMF_toReal_apply_insert G ∅ Eq 0 S hv',
    imfisAdmissibleFinset_empty_eq_sdiff]
  simp

/-- Stabilization theorem for `imisStatePMF`: for all `r ≥ Fintype.card V`, `imisStatePMF G r`
equals `imisLimitPMF G`. -/
theorem imisStatePMF_eq_imisLimitPMF_of_le [Fintype V] (G : SimpleGraph V) {r : ℕ}
    (hr : Fintype.card V ≤ r) : imisStatePMF G r = imisLimitPMF G :=
  imfisStatePMF_eq_imfisLimitPMF_of_le G ∅ Eq 0 hr

/-- Support characterization of `imisLimitPMF`: `(imisLimitPMF G).support` is precisely the family
of inclusion-maximal independent sets of `G`. -/
theorem mem_support_imisLimitPMF_iff [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    S ∈ (imisLimitPMF G).support ↔ Maximal G.IsIndepSet (S : Set V) := by
  change S ∈ (imfisLimitPMF G ∅ Eq 0).support ↔ Maximal G.IsIndepSet (S : Set V)
  rw [mem_support_imfisLimitPMF_iff eq_equivalence]
  constructor
  · rintro ⟨hInd, -, -, hemp⟩
    refine ⟨hInd, fun T hT hST w hwT ↦ ?_⟩
    by_contra hwS
    have hwA : w ∈ imfisAdmissibleFinset G ∅ Eq S := by
      rw [mem_imfisAdmissibleFinset_iff]
      refine ⟨hwS, fun u huS hadj ↦ hT (hST huS) hwT (fun h ↦ hwS (h ▸ huS)) hadj,
        Set.notMem_empty w, fun u huS heq ↦ hwS (heq ▸ huS)⟩
    rw [hemp] at hwA; exact Finset.notMem_empty w hwA
  · intro hmax
    exact ⟨hmax.1, fun v _ ↦ Set.notMem_empty v, fun _ _ _ _ huv ↦ huv,
      imfisAdmissibleFinset_eq_empty_of_isMaximalIndepSet G ∅ Eq hmax⟩

/-- Exact trajectory-sum formula for `imisStatePMF` at step `k = S.card`. -/
theorem imisStatePMF_card_toReal_eq_sum_bijections [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {S : Finset V} {k : ℕ} (hk : S.card = k) (hInd : G.IsIndepSet (S : Set V)) :
    (imisStatePMF G k S).toReal =
      ∑ π ∈ (Finset.univ : Finset (Fin k → V)).filter
          (fun π ↦ Function.Injective π ∧ Finset.univ.image π = S),
        ∏ i : Fin k,
          (1 : ℝ) / ((Finset.univ \ G.finsetClosedNeighborFinset
            (Finset.image π (Finset.univ.filter (· < i)))).card : ℝ) := by
  rw [imisStatePMF_apply, imfisStatePMF_card_toReal_eq_sum_bijections G ∅ Eq 0 hk hInd
    (fun v _ ↦ Set.notMem_empty v) (fun _ _ _ _ huv ↦ huv)]
  refine Finset.sum_congr rfl fun π _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  rw [imfisAdmissibleFinset_empty_eq_sdiff]; simp

/-- Exact trajectory-sum formula for `imisLimitPMF` on any maximal independent set `S`. -/
theorem imisLimitPMF_toReal_eq_sum_bijections [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {S : Finset V} {k : ℕ} (hk : S.card = k) (hmax : Maximal G.IsIndepSet (S : Set V)) :
    (imisLimitPMF G S).toReal =
      ∑ π ∈ (Finset.univ : Finset (Fin k → V)).filter
          (fun π ↦ Function.Injective π ∧ Finset.univ.image π = S),
        ∏ i : Fin k,
          (1 : ℝ) / ((Finset.univ \ G.finsetClosedNeighborFinset
            (Finset.image π (Finset.univ.filter (· < i)))).card : ℝ) := by
  rw [imisLimitPMF_apply, imfisLimitPMF_toReal_eq_sum_bijections G ∅ Eq 0 hk hmax.1
    (fun v _ ↦ Set.notMem_empty v) (fun _ _ _ _ huv ↦ huv)
    (imfisAdmissibleFinset_eq_empty_of_isMaximalIndepSet G ∅ Eq hmax)]
  refine Finset.sum_congr rfl fun π _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  rw [imfisAdmissibleFinset_empty_eq_sdiff]; simp

end IMISSpecialization

section RejectionSampling

variable {V : Type*}

/-- Single rejection-sampling trial wrapping `imfisLimitPMF`: returns `some S` if
`S.card = G.indepNum` and `none` otherwise. -/
noncomputable def imfisRejectionTrialPMF [Fintype V] (G : SimpleGraph V) (F : Set V)
    (R : V → V → Prop) (w : V → ℝ) : PMF (Option (Finset V)) :=
  PMF.acceptPredOptionPMF (imfisLimitPMF G F R w) (fun S ↦ S.card = G.indepNum)

/-- Definitional expansion of `ProbabilityTheory.imfisRejectionTrialPMF`. -/
theorem imfisRejectionTrialPMF_def [Fintype V] (G : SimpleGraph V) (F : Set V)
    (R : V → V → Prop) (w : V → ℝ) :
    imfisRejectionTrialPMF G F R w =
      (imfisLimitPMF G F R w).map fun S ↦ if S.card = G.indepNum then some S else none := by rfl

/-- Acceptance outcome probability of `ProbabilityTheory.imfisRejectionTrialPMF`. -/
@[simp, grind =]
theorem imfisRejectionTrialPMF_apply_some [Fintype V] (G : SimpleGraph V) (F : Set V)
    (R : V → V → Prop) (w : V → ℝ) (S : Finset V) :
    imfisRejectionTrialPMF G F R w (some S) =
      if S.card = G.indepNum then imfisLimitPMF G F R w S else 0 :=
  PMF.acceptPredOptionPMF_apply_some _ _ S

/-- Rejection probability `none` of `ProbabilityTheory.imfisRejectionTrialPMF`. -/
theorem imfisRejectionTrialPMF_apply_none [Fintype V] (G : SimpleGraph V) (F : Set V)
    (R : V → V → Prop) (w : V → ℝ) :
    imfisRejectionTrialPMF G F R w none =
      ∑ S : Finset V, if S.card = G.indepNum then 0 else imfisLimitPMF G F R w S := by
  rw [imfisRejectionTrialPMF, PMF.acceptPredOptionPMF_apply_none, tsum_fintype]

/-- Exact rejection-sampled distribution on feasible maximum independent sets via `PMF.retryPMF`,
defined whenever `imfisRejectionTrialPMF G F R w none < 1`. -/
noncomputable def imfisRejectionPMF [Fintype V] (G : SimpleGraph V) (F : Set V)
    (R : V → V → Prop) (w : V → ℝ) (hacc : imfisRejectionTrialPMF G F R w none < 1) :
    PMF (Finset V) :=
  PMF.retryPMF (imfisRejectionTrialPMF G F R w) hacc

/-- Definitional expansion of `ProbabilityTheory.imfisRejectionPMF`. -/
theorem imfisRejectionPMF_def [Fintype V] (G : SimpleGraph V) (F : Set V) (R : V → V → Prop)
    (w : V → ℝ) (hacc : imfisRejectionTrialPMF G F R w none < 1) :
    imfisRejectionPMF G F R w hacc = PMF.retryPMF (imfisRejectionTrialPMF G F R w) hacc := by rfl

/-- Pointwise `ℝ≥0∞` evaluation of `ProbabilityTheory.imfisRejectionPMF`. -/
theorem imfisRejectionPMF_apply [Fintype V] (G : SimpleGraph V) (F : Set V) (R : V → V → Prop)
    (w : V → ℝ) (hacc : imfisRejectionTrialPMF G F R w none < 1) (S : Finset V) :
    imfisRejectionPMF G F R w hacc S =
      (if S.card = G.indepNum then imfisLimitPMF G F R w S else 0) /
        (1 - imfisRejectionTrialPMF G F R w none) := by
  rw [imfisRejectionPMF_def, PMF.retryPMF_apply, imfisRejectionTrialPMF_apply_some]

/-- Pointwise real-valued evaluation of `ProbabilityTheory.imfisRejectionPMF`. -/
@[simp, grind =]
theorem imfisRejectionPMF_toReal_apply [Fintype V] (G : SimpleGraph V) (F : Set V)
    (R : V → V → Prop) (w : V → ℝ) (hacc : imfisRejectionTrialPMF G F R w none < 1)
    (S : Finset V) :
    (imfisRejectionPMF G F R w hacc S).toReal =
      (if S.card = G.indepNum then (imfisLimitPMF G F R w S).toReal else 0) /
        (1 - (imfisRejectionTrialPMF G F R w none).toReal) := by
  rw [imfisRejectionPMF_def, PMF.retryPMF_toReal_apply, imfisRejectionTrialPMF_apply_some]
  split_ifs <;> simp

/-- Simplified real-valued evaluation of `imfisRejectionPMF` at a maximum-cardinality set `S`. -/
theorem imfisRejectionPMF_toReal_apply_of_card_eq [Fintype V] (G : SimpleGraph V) (F : Set V)
    (R : V → V → Prop) (w : V → ℝ) (hacc : imfisRejectionTrialPMF G F R w none < 1)
    {S : Finset V} (hS : S.card = G.indepNum) :
    (imfisRejectionPMF G F R w hacc S).toReal =
      (imfisLimitPMF G F R w S).toReal /
        (1 - (imfisRejectionTrialPMF G F R w none).toReal) := by
  simp [hS]

/-- Simplified real-valued evaluation of `imfisRejectionPMF` at a non-maximum-cardinality `S`. -/
theorem imfisRejectionPMF_toReal_apply_of_card_ne [Fintype V] (G : SimpleGraph V) (F : Set V)
    (R : V → V → Prop) (w : V → ℝ) (hacc : imfisRejectionTrialPMF G F R w none < 1)
    {S : Finset V} (hS : S.card ≠ G.indepNum) :
    (imfisRejectionPMF G F R w hacc S).toReal = 0 := by
  simp [hS]

/-- Existence of at least one feasible maximum independent set guarantees strict positive
acceptance probability (`imfisRejectionTrialPMF G F R w none < 1`). -/
theorem imfisRejectionTrialPMF_none_lt_one_of_exists_feasible_maxIndep [Fintype V]
    (G : SimpleGraph V) (F : Set V) (R : V → V → Prop) (w : V → ℝ)
    (hex : ∃ I : Finset V, G.IsMaximumIndepSet I ∧ (∀ v ∈ I, v ∉ F) ∧
      (I : Set V).Pairwise fun u v ↦ ¬ R u v) :
    imfisRejectionTrialPMF G F R w none < 1 := by
  obtain ⟨I, hmax, hF, hPair⟩ := hex
  have hsupp := (imfisLimitPMF_pos_of_feasible_maximal G F R w hmax.isIndepSet hF hPair
    (imfisAdmissibleFinset_eq_empty_of_isMaximumIndepSet G F R hmax)).1
  have hpos : 0 < imfisRejectionTrialPMF G F R w (some I) := by
    rw [imfisRejectionTrialPMF_apply_some,
      ite_eq_left (G.maximumIndepSet_card_eq_indepNum I hmax)]
    exact pos_iff_ne_zero.mpr ((PMF.mem_support_iff _ I).mp hsupp)
  have hle :
      imfisRejectionTrialPMF G F R w (some I) ≤ 1 - imfisRejectionTrialPMF G F R w none := by
    rw [← PMF.tsum_apply_some_eq_one_sub_none]
    exact le_tsum (fun S ↦ imfisRejectionTrialPMF G F R w (some S)) I
  exact tsub_pos_iff_lt.mp (lt_of_lt_of_le hpos hle)

/-- For unweighted IMIS (`F = ∅`, `R = Eq`), acceptance probability is always strictly
positive. -/
theorem imisRejectionTrialPMF_none_lt_one [Fintype V] (G : SimpleGraph V) (w : V → ℝ) :
    imfisRejectionTrialPMF G ∅ Eq w none < 1 := by
  obtain ⟨I, hmax⟩ := G.maximumIndepSet_exists
  exact imfisRejectionTrialPMF_none_lt_one_of_exists_feasible_maxIndep G ∅ Eq w
    ⟨I, hmax, fun v _ ↦ Set.notMem_empty v, fun _ _ _ _ huv ↦ huv⟩

/-- `imfisRejectionPMF` equals filtering `imfisLimitPMF` onto sets of cardinality `G.indepNum`. -/
theorem imfisRejectionPMF_eq_filter [Fintype V] (G : SimpleGraph V) (F : Set V) (R : V → V → Prop)
    (w : V → ℝ) (hacc : imfisRejectionTrialPMF G F R w none < 1) :
    ∃ hsupp : ∃ S ∈ {S : Finset V | S.card = G.indepNum}, S ∈ (imfisLimitPMF G F R w).support,
      imfisRejectionPMF G F R w hacc =
        (imfisLimitPMF G F R w).filter {S : Finset V | S.card = G.indepNum} hsupp := by
  have hsum : 0 < ∑' S : Finset V,
      (if S.card = G.indepNum then imfisLimitPMF G F R w S else 0) := by
    have hnone : ∑' S : Finset V,
        (if S.card = G.indepNum then imfisLimitPMF G F R w S else 0) =
        1 - imfisRejectionTrialPMF G F R w none := by
      rw [← PMF.tsum_apply_some_eq_one_sub_none]
      exact (tsum_congr fun S ↦ imfisRejectionTrialPMF_apply_some G F R w S).symm
    rw [hnone]; exact tsub_pos_of_lt hacc
  obtain ⟨S, hS⟩ := CompleteLattice.summable.tsum_ne_zero_iff.mp (ne_of_gt hsum)
  have hcard : S.card = G.indepNum := by by_contra hne; simp [hne] at hS
  have hSsupp : S ∈ (imfisLimitPMF G F R w).support := by
    rw [PMF.mem_support_iff]; simpa [hcard] using hS
  exact ⟨⟨S, hcard, hSsupp⟩, (PMF.retryPMF_acceptPredOptionPMF_eq_map_filter
    (imfisLimitPMF G F R w) (fun S ↦ S.card = G.indepNum) ⟨S, hcard, hSsupp⟩).choose_spec⟩

/-- Under an equivalence relation `R`, `(imfisRejectionPMF G F R w hacc).support` consists
precisely of all feasible maximum independent sets of `G`. -/
theorem mem_support_imfisRejectionPMF_iff [Fintype V] {G : SimpleGraph V} {F : Set V}
    {R : V → V → Prop} (hR : Equivalence R) (w : V → ℝ)
    (hacc : imfisRejectionTrialPMF G F R w none < 1) (S : Finset V) :
    S ∈ (imfisRejectionPMF G F R w hacc).support ↔
      G.IsMaximumIndepSet S ∧ (∀ v ∈ S, v ∉ F) ∧
        ((S : Set V).Pairwise fun u v ↦ ¬ R u v) := by
  rw [imfisRejectionPMF_def, PMF.mem_support_retryPMF_iff, PMF.mem_support_iff,
    imfisRejectionTrialPMF_apply_some]
  constructor
  · intro hne
    have hcard : S.card = G.indepNum := by by_contra h; simp [h] at hne
    have hsupp : S ∈ (imfisLimitPMF G F R w).support := by
      rw [PMF.mem_support_iff]; simpa [hcard] using hne
    obtain ⟨hInd, hF, hPair, _⟩ := mem_support_imfisLimitPMF_maximal hR hsupp
    exact ⟨SimpleGraph.isMaximumIndepSet_iff_isNIndepSet_indepNum.mpr ⟨hInd, hcard⟩, hF, hPair⟩
  · rintro ⟨hmax, hF, hPair⟩
    have hsupp := (imfisLimitPMF_pos_of_feasible_maximal G F R w hmax.isIndepSet hF hPair
      (imfisAdmissibleFinset_eq_empty_of_isMaximumIndepSet G F R hmax)).1
    rw [ite_eq_left (SimpleGraph.isMaximumIndepSet_iff_isNIndepSet_indepNum.mp hmax).2]
    exact (PMF.mem_support_iff _ S).mp hsupp

/-- For unweighted IMIS (`F = ∅`, `R = Eq`), the support of `imfisRejectionPMF` is precisely the
set of all maximum independent sets of `G`. -/
theorem mem_support_imisRejectionPMF_iff [Fintype V] (G : SimpleGraph V) (w : V → ℝ)
    (S : Finset V) :
    S ∈ (imfisRejectionPMF G ∅ Eq w (imisRejectionTrialPMF_none_lt_one G w)).support ↔
      G.IsMaximumIndepSet S := by
  rw [mem_support_imfisRejectionPMF_iff eq_equivalence]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun v _ ↦ Set.notMem_empty v, fun _ _ _ _ huv ↦ huv⟩⟩

end RejectionSampling

section Witnesses

private lemma pmf_sum_toReal_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ x : α, (p x).toReal = 1 := by
  have hts : ∑ x : α, p x = ∑' x : α, p x := (tsum_fintype fun x ↦ p x).symm
  rw [← ENNReal.toReal_sum (fun x _ ↦ p.apply_ne_top x), hts, p.tsum_coe, ENNReal.toReal_one]

private lemma pmf_eq_zero_of_add_eq_one {α : Type*} [Fintype α] (p : PMF α)
    (h1 : ∑ y : α, (p y).toReal = 1) (a b : α) (hab : a ≠ b)
    (hsum : (p a).toReal + (p b).toReal = 1) {x : α} (hxa : x ≠ a) (hxb : x ≠ b) :
    p x = 0 := by
  classical
  by_contra hne
  have hpos : 0 < (p x).toReal := ENNReal.toReal_pos hne (p.apply_ne_top x)
  have hle : ∑ y ∈ ({a, b, x} : Finset α), (p y).toReal ≤ 1 := by
    rw [← h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ ↦ ENNReal.toReal_nonneg
  rw [Finset.sum_insert (by simp [hab, hxa.symm]), Finset.sum_insert (by simp [hxb.symm]),
    Finset.sum_singleton] at hle
  linarith

private lemma finset_image_fin2_zero (π : Fin 2 → Fin 4) :
    Finset.image π (Finset.univ.filter (· < (0 : Fin 2))) = ∅ := by
  ext x; simp

private lemma finset_image_fin2_one (π : Fin 2 → Fin 4) :
    Finset.image π (Finset.univ.filter (· < (1 : Fin 2))) = {π 0} := by
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun ⟨j, hj, hx⟩ ↦ by fin_cases j <;> simp_all, fun hx ↦ ⟨0, by decide, hx.symm⟩⟩

private lemma cycleGraph_four_imis_prod (a b : Fin 4) :
    (∏ i : Fin 2, (1 : ℝ) / ((Finset.univ \ (SimpleGraph.cycleGraph 4).finsetClosedNeighborFinset
      (Finset.image ![a, b] (Finset.univ.filter (· < i)))).card : ℝ)) = 1 / 4 := by
  rw [Fin.prod_univ_two, finset_image_fin2_zero, finset_image_fin2_one]
  simp only [Matrix.cons_val_zero, ← imfisAdmissibleFinset_empty_eq_sdiff]
  have he0 : imfisAdmissibleFinset (SimpleGraph.cycleGraph 4) ∅ Eq ∅ = Finset.univ := by
    ext v; simp
  have he1 : imfisAdmissibleFinset (SimpleGraph.cycleGraph 4) ∅ Eq {a} = {a + 2} := by
    ext v
    simp only [mem_imfisAdmissibleFinset_iff, Set.mem_empty_iff_false, not_false_eq_true,
      Finset.mem_singleton, forall_eq, true_and]
    revert v a; decide
  rw [he0, he1, Finset.card_univ, Fintype.card_fin, Finset.card_singleton]
  norm_num

/-- Non-vacuity witness for uniform IMIS on `cycleGraph 4`: both maximum independent sets
`{0, 2}` and `{1, 3}` are generated with exact probability `1 / 2`, zero rejection probability,
and exact rejection-sampled probabilities `1 / 2`. -/
theorem exists_imisLimitPMF_cycleGraph_four_witness :
    (imisLimitPMF (SimpleGraph.cycleGraph 4) {0, 2}).toReal = 1 / 2 ∧
      (imisLimitPMF (SimpleGraph.cycleGraph 4) {1, 3}).toReal = 1 / 2 ∧
      (imfisRejectionTrialPMF (SimpleGraph.cycleGraph 4) ∅ Eq 0 none).toReal = 0 ∧
      (imfisRejectionPMF (SimpleGraph.cycleGraph 4) ∅ Eq 0
        (imisRejectionTrialPMF_none_lt_one (SimpleGraph.cycleGraph 4) 0) {0, 2}).toReal =
          1 / 2 := by
  have hmax : ∀ S ∈ ({({0, 2} : Finset (Fin 4)), {1, 3}} : Finset (Finset (Fin 4))),
      Maximal (SimpleGraph.cycleGraph 4).IsIndepSet (S : Set (Fin 4)) := fun S hS ↦ by
    rw [← SimpleGraph.mem_maximalIndepFinsets_iff]
    exact (SimpleGraph.cycleGraph 4).maxIndepFinsets_subset_maximalIndepFinsets
      (by rw [SimpleGraph.maxIndepFinsets_cycleGraph_four]; exact hS)
  have h02 : (imisLimitPMF (SimpleGraph.cycleGraph 4) {0, 2}).toReal = 1 / 2 := by
    rw [imisLimitPMF_toReal_eq_sum_bijections (SimpleGraph.cycleGraph 4)
      (by decide : ({0, 2} : Finset (Fin 4)).card = 2) (hmax _ (by simp))]
    have hfilt : (Finset.univ : Finset (Fin 2 → Fin 4)).filter
        (fun π ↦ Function.Injective π ∧ Finset.univ.image π = ({0, 2} : Finset (Fin 4))) =
        {![0, 2], ![2, 0]} := by decide
    rw [hfilt, Finset.sum_pair (by decide), cycleGraph_four_imis_prod, cycleGraph_four_imis_prod]
    norm_num
  have h13 : (imisLimitPMF (SimpleGraph.cycleGraph 4) {1, 3}).toReal = 1 / 2 := by
    rw [imisLimitPMF_toReal_eq_sum_bijections (SimpleGraph.cycleGraph 4)
      (by decide : ({1, 3} : Finset (Fin 4)).card = 2) (hmax _ (by simp))]
    have hfilt : (Finset.univ : Finset (Fin 2 → Fin 4)).filter
        (fun π ↦ Function.Injective π ∧ Finset.univ.image π = ({1, 3} : Finset (Fin 4))) =
        {![1, 3], ![3, 1]} := by decide
    rw [hfilt, Finset.sum_pair (by decide), cycleGraph_four_imis_prod, cycleGraph_four_imis_prod]
    norm_num
  have hnone : (imfisRejectionTrialPMF (SimpleGraph.cycleGraph 4) ∅ Eq 0 none).toReal = 0 := by
    rw [imfisRejectionTrialPMF_apply_none,
      ENNReal.toReal_sum (fun S _ ↦ by split_ifs <;> simp [PMF.apply_ne_top])]
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    split_ifs with hcard
    · simp
    · have hS0 : imfisLimitPMF (SimpleGraph.cycleGraph 4) ∅ Eq 0 S = 0 := by
        change imisLimitPMF (SimpleGraph.cycleGraph 4) S = 0
        exact pmf_eq_zero_of_add_eq_one (imisLimitPMF (SimpleGraph.cycleGraph 4))
          (pmf_sum_toReal_eq_one _) {0, 2} {1, 3} (by decide) (by rw [h02, h13]; norm_num)
          (fun h ↦ hcard (by rw [h, SimpleGraph.cycleGraph_four_indepNum]; decide))
          (fun h ↦ hcard (by rw [h, SimpleGraph.cycleGraph_four_indepNum]; decide))
      simp [hS0]
  refine ⟨h02, h13, hnone, ?_⟩
  simp only [imfisRejectionPMF_toReal_apply, SimpleGraph.cycleGraph_four_indepNum,
    (by decide : ({0, 2} : Finset (Fin 4)).card = 2), ↓reduceIte, hnone]
  change (imisLimitPMF (SimpleGraph.cycleGraph 4) {0, 2}).toReal / (1 - 0) = 1 / 2
  rw [h02]; norm_num

/-- Non-vacuity witness on `cycleGraph 4` with nonempty forbidden set `F = {1}` and nonzero
weight `w v = if v = 0 then 0 else Real.log 2`: `imfisLimitPMF` produces `{0, 2}` with
probability `3 / 4` and `{3}` with probability `1 / 4`, yielding rejection probability `1 / 4 < 1`
and exact normalized `imfisRejectionPMF` mass `1` on `{0, 2}`. -/
theorem exists_imfisRejectionPMF_cycleGraph_four_witness :
    ∃ (F : Set (Fin 4)) (w : Fin 4 → ℝ)
      (hacc : imfisRejectionTrialPMF (SimpleGraph.cycleGraph 4) F Eq w none < 1),
      (imfisLimitPMF (SimpleGraph.cycleGraph 4) F Eq w {0, 2}).toReal = 3 / 4 ∧
      (imfisLimitPMF (SimpleGraph.cycleGraph 4) F Eq w {3}).toReal = 1 / 4 ∧
      (imfisRejectionTrialPMF (SimpleGraph.cycleGraph 4) F Eq w none).toReal = 1 / 4 ∧
      (imfisRejectionPMF (SimpleGraph.cycleGraph 4) F Eq w hacc {0, 2}).toReal = 1 := by
  let F : Set (Fin 4) := {1}
  let w : Fin 4 → ℝ := fun v ↦ if v = 0 then 0 else Real.log 2
  have hexp0 : Real.exp (-w 0) = 1 := by simp [w]
  have hexp2 : Real.exp (-w 2) = 1 / 2 := by
    simp [w, (by decide : (2 : Fin 4) ≠ 0), Real.exp_neg,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hexp3 : Real.exp (-w 3) = 1 / 2 := by
    simp [w, (by decide : (3 : Fin 4) ≠ 0), Real.exp_neg,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hAe : imfisAdmissibleFinset (SimpleGraph.cycleGraph 4) F Eq ∅ = {0, 2, 3} := by
    ext v
    simp only [mem_imfisAdmissibleFinset_iff, Finset.notMem_empty, not_false_eq_true,
      IsEmpty.forall_iff, true_and, Set.mem_singleton_iff, F, Finset.mem_insert,
      Finset.mem_singleton]
    revert v; decide
  have hA0 : imfisAdmissibleFinset (SimpleGraph.cycleGraph 4) F Eq {0} = {2} := by
    ext v
    simp only [mem_imfisAdmissibleFinset_iff, Finset.mem_singleton, forall_eq,
      Set.mem_singleton_iff, F]
    revert v; decide
  have hA2 : imfisAdmissibleFinset (SimpleGraph.cycleGraph 4) F Eq {2} = {0} := by
    ext v
    simp only [mem_imfisAdmissibleFinset_iff, Finset.mem_singleton, forall_eq,
      Set.mem_singleton_iff, F]
    revert v; decide
  have hA3 : imfisAdmissibleFinset (SimpleGraph.cycleGraph 4) F Eq {3} = ∅ := by
    ext v
    simp only [mem_imfisAdmissibleFinset_iff, Finset.mem_singleton, forall_eq,
      Set.mem_singleton_iff, F, Finset.notMem_empty, iff_false]
    revert v; decide
  have hA02 : imfisAdmissibleFinset (SimpleGraph.cycleGraph 4) F Eq {0, 2} = ∅ := by
    ext v
    simp only [mem_imfisAdmissibleFinset_iff, Finset.mem_insert, Finset.mem_singleton,
      Set.mem_singleton_iff, F, Finset.notMem_empty, iff_false]
    revert v; decide
  have hsum_e : ∑ u ∈ imfisAdmissibleFinset (SimpleGraph.cycleGraph 4) F Eq ∅,
      Real.exp (-w u) = 2 := by
    rw [hAe, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, hexp0, hexp2, hexp3]; norm_num
  have h02_real : (imfisLimitPMF (SimpleGraph.cycleGraph 4) F Eq w {0, 2}).toReal = 3 / 4 := by
    rw [imfisLimitPMF_toReal_eq_sum_bijections (SimpleGraph.cycleGraph 4) F Eq w
      (by decide : ({0, 2} : Finset (Fin 4)).card = 2) (by decide)
      (fun v hv ↦ by revert v; decide) (fun _ _ _ _ huv ↦ huv) hA02]
    have hfilt : (Finset.univ : Finset (Fin 2 → Fin 4)).filter
        (fun π ↦ Function.Injective π ∧ Finset.univ.image π = ({0, 2} : Finset (Fin 4))) =
        {![0, 2], ![2, 0]} := by decide
    rw [hfilt, Finset.sum_pair (by decide), Fin.prod_univ_two, Fin.prod_univ_two,
      finset_image_fin2_zero, finset_image_fin2_one, finset_image_fin2_zero,
      finset_image_fin2_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hsum_e,
      hexp0, hexp2, hA0, hA2, Finset.sum_singleton]
    norm_num
  have h3_real : (imfisLimitPMF (SimpleGraph.cycleGraph 4) F Eq w {3}).toReal = 1 / 4 := by
    rw [imfisLimitPMF_toReal_eq_sum_bijections (SimpleGraph.cycleGraph 4) F Eq w
      (by decide : ({3} : Finset (Fin 4)).card = 1) (by decide)
      (fun v hv ↦ by revert v; decide) (fun _ _ _ _ huv ↦ huv) hA3]
    have hfilt : (Finset.univ : Finset (Fin 1 → Fin 4)).filter
        (fun π ↦ Function.Injective π ∧ Finset.univ.image π = ({3} : Finset (Fin 4))) =
        {![3]} := by decide
    rw [hfilt, Finset.sum_singleton, Fin.prod_univ_one]
    have hf0 : Finset.image (![3] : Fin 1 → Fin 4)
        (Finset.univ.filter (· < (0 : Fin 1))) = ∅ := by
      ext x; simp
    rw [hf0, hsum_e]; simp [hexp3]; norm_num
  have hacc : imfisRejectionTrialPMF (SimpleGraph.cycleGraph 4) F Eq w none < 1 :=
    imfisRejectionTrialPMF_none_lt_one_of_exists_feasible_maxIndep _ _ _ _
      ⟨{0, 2}, ((SimpleGraph.cycleGraph 4).mem_maxIndepFinsets_iff _).mp
        (by rw [SimpleGraph.maxIndepFinsets_cycleGraph_four]; simp),
        fun v hv ↦ by revert v; decide, fun _ _ _ _ huv ↦ huv⟩
  have hnone_real :
      (imfisRejectionTrialPMF (SimpleGraph.cycleGraph 4) F Eq w none).toReal = 1 / 4 := by
    have hother : ∀ S : Finset (Fin 4), S ≠ {0, 2} → S ≠ {3} →
        imfisLimitPMF (SimpleGraph.cycleGraph 4) F Eq w S = 0 := fun S h1 h2 ↦
      pmf_eq_zero_of_add_eq_one (imfisLimitPMF (SimpleGraph.cycleGraph 4) F Eq w)
        (pmf_sum_toReal_eq_one _) {0, 2} {3} (by decide) (by rw [h02_real, h3_real]; norm_num)
        h1 h2
    rw [imfisRejectionTrialPMF_apply_none,
      ENNReal.toReal_sum (fun S _ ↦ by split_ifs <;> simp [PMF.apply_ne_top]),
      Finset.sum_eq_single {3}]
    · simp [SimpleGraph.cycleGraph_four_indepNum, h3_real]
    · intro S _ hS3
      by_cases hS02 : S = {0, 2}
      · subst hS02; simp [SimpleGraph.cycleGraph_four_indepNum]
      · simp [hother S hS02 hS3]
    · intro h3mem; exact absurd (Finset.mem_univ _) h3mem
  refine ⟨F, w, hacc, h02_real, h3_real, hnone_real, ?_⟩
  simp only [imfisRejectionPMF_toReal_apply, SimpleGraph.cycleGraph_four_indepNum,
    (by decide : ({0, 2} : Finset (Fin 4)).card = 2), ↓reduceIte, h02_real, hnone_real]
  norm_num

end Witnesses

end ProbabilityTheory
