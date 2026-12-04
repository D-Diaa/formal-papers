module

public import PaperLib.Probability.Combinatorics.LovaszLocalLemma

/-!
# Conditional Distribution Upper Bounds for the Lovász Local Lemma

This module establishes the Haeupler–Saha–Srinivasan and Guo–Jerrum–Liu upper bounds on the joint
and conditional probabilities of an event $E$ under the avoidance event $\bigcap_{j \in J} A_j^c$ of
Spencer's asymmetric Lovász Local Lemma:

1. **Subset avoidance comparison**: for any event dependency digraph $D$ of $(A_i)_{i \in \iota}$,
   weights $x_i \in [0, 1)$ satisfying the asymmetric Local Lemma condition on $J$, and any subset
   $S \subseteq J$,
   $(\prod_{b \in S} (1 - x_b)) P(\bigcap_{j \in J \setminus S} A_j^c) \le
   P(\bigcap_{j \in J} A_j^c)$ (`asymmetric_lovasz_local_lemma_sdiff_le` with `[DecidableEq ι]`
   and decidability-free `asymmetric_lovasz_local_lemma_biInter_notMem_le`).
2. **Joint and conditional Local Lemma distribution upper bounds**: whenever $E$ is independent of
   $\bigcap_{j \in J \setminus S} A_j^c$ (or $\sigma(\{E\})$ is independent of
   $\sigma(\{A_j : j \in J \setminus S\})$),
   $P(E \cap \bigcap_{j \in J} A_j^c) \le
   P(E) (\prod_{b \in S} (1 - x_b))^{-1} P(\bigcap_{j \in J} A_j^c)$ and
   $(P[\cdot \mid \bigcap_{j \in J} A_j^c]).\mathrm{real}\;E \le
   P(E) (\prod_{b \in S} (1 - x_b))^{-1}$.
3. **Coordinate-support (`blockSigma`) and symmetric constant-weight specializations**:
   `asymmetric_lovasz_local_lemma_inter_compl_le_of_blockSigma`,
   `asymmetric_lovasz_local_lemma_cond_le_of_blockSigma`,
   `symmetric_lovasz_local_lemma_cond_le`, and
   `symmetric_lovasz_local_lemma_cond_le_of_blockSigma`, together with concrete non-degenerate and
   sharpness witnesses on finite homogeneous Bernoulli product spaces.

## Main declarations

- `ProbabilityTheory.asymmetric_lovasz_local_lemma_sdiff_le`,
  `ProbabilityTheory.asymmetric_lovasz_local_lemma_biInter_notMem_le`: subset avoidance lower
  bounds relating $\bigcap_{j \in J \setminus S} A_j^c$ and $\bigcap_{j \in J} A_j^c$.
- `ProbabilityTheory.asymmetric_lovasz_local_lemma_inter_compl_le`,
  `ProbabilityTheory.asymmetric_lovasz_local_lemma_cond_le`,
  `ProbabilityTheory.asymmetric_lovasz_local_lemma_inter_compl_le_of_indep`,
  `ProbabilityTheory.asymmetric_lovasz_local_lemma_cond_le_of_indep`: joint and conditional Local
  Lemma distribution upper bounds under event or $\sigma$-algebra independence.
- `ProbabilityTheory.asymmetric_lovasz_local_lemma_inter_compl_le_of_blockSigma`,
  `ProbabilityTheory.asymmetric_lovasz_local_lemma_cond_le_of_blockSigma`,
  `ProbabilityTheory.symmetric_lovasz_local_lemma_cond_le`,
  `ProbabilityTheory.symmetric_lovasz_local_lemma_cond_le_of_blockSigma`: coordinate-support and
  constant-weight Local Lemma distribution upper bounds.
- `ProbabilityTheory.exists_fin_four_lovasz_local_lemma_cond_le_lt_one`,
  `ProbabilityTheory.exists_fin_three_lovasz_local_lemma_cond_gt`: concrete non-degenerate and
  sharpness witnesses on fair Bernoulli product spaces.
-/

public section

open Finset MeasureTheory

namespace ProbabilityTheory

section SubsetAvoidance

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma measureReal_biInter_compl_insert_eq [DecidableEq ι] {A : ι → Set Ω}
    (hA : ∀ i, MeasurableSet (A i)) (a : ι) (S : Finset ι) :
    P.real (⋂ j ∈ insert a S, (A j)ᶜ) =
      P.real (⋂ j ∈ S, (A j)ᶜ) - P.real (A a ∩ ⋂ j ∈ S, (A j)ᶜ) := by
  let E : Set Ω := ⋂ j ∈ S, (A j)ᶜ
  have hE : MeasurableSet E := MeasurableSet.biInter S.countable_toSet fun j _ ↦ (hA j).compl
  have h1 : (⋂ j ∈ insert a S, (A j)ᶜ) = E \ (A a ∩ E) := by
    ext ω
    simp only [E, Set.mem_iInter, Finset.mem_insert, Set.mem_compl_iff, Set.mem_sdiff,
      Set.mem_inter_iff]
    grind
  rw [h1, measureReal_sdiff Set.inter_subset_right ((hA a).inter hE)]

/-- **Subset avoidance comparison (`Finset.sdiff` form)**: under the hypotheses of the asymmetric
Lovász Local Lemma on $J$, every subset $S \subseteq J$ satisfies
$(\prod_{b \in S} (1 - x_b)) P(\bigcap_{j \in J \setminus S} A_j^c) \le
P(\bigcap_{j \in J} A_j^c)$. -/
theorem asymmetric_lovasz_local_lemma_sdiff_le [DecidableEq ι] {D : Digraph ι} {A : ι → Set Ω}
    (hD : IsEventDependencyDigraph D A P) {J : Finset ι} {x : ι → ℝ}
    (hx : ∀ i ∈ J, 0 ≤ x i ∧ x i < 1)
    (hA : ∀ i ∈ J, P.real (A i) ≤ x i * ∏ j ∈ D.outNeighborFinsetIn J i, (1 - x j))
    {S : Finset ι} (hSJ : S ⊆ J) :
    (∏ b ∈ S, (1 - x b)) * P.real (⋂ j ∈ J \ S, (A j)ᶜ) ≤ P.real (⋂ j ∈ J, (A j)ᶜ) := by
  have hstep : ∀ T : Finset ι, T ⊆ S →
      (∏ b ∈ T, (1 - x b)) * P.real (⋂ j ∈ J \ S, (A j)ᶜ) ≤
        P.real (⋂ j ∈ (J \ S) ∪ T, (A j)ᶜ) := by
    intro T
    induction T using Finset.induction with
    | empty => intro _; simp
    | insert a U haU ih =>
      intro haUS
      have haS : a ∈ S := haUS (Finset.mem_insert_self a U)
      have haJ : a ∈ J := hSJ haS
      have hUS : U ⊆ S := (Finset.subset_insert a U).trans haUS
      have hsubJ : (J \ S) ∪ U ⊆ J := Finset.union_subset Finset.sdiff_subset (hUS.trans hSJ)
      have ha_notMem : a ∉ (J \ S) ∪ U :=
        Finset.notMem_union.mpr ⟨fun h ↦ (Finset.mem_sdiff.mp h).2 haS, haU⟩
      have hind := asymmetric_lovasz_local_lemma_inductive hD hx hA hsubJ haJ ha_notMem
      rw [Finset.union_insert, Finset.prod_insert haU,
        measureReal_biInter_compl_insert_eq hD.measurableSet a ((J \ S) ∪ U)]
      have hmul := mul_le_mul_of_nonneg_left (ih hUS) (sub_nonneg.mpr (hx a haJ).2.le)
      linarith
  simpa [Finset.sdiff_union_of_subset hSJ] using hstep S Finset.Subset.rfl

/-- **Subset avoidance comparison (decidability-free form)**: under the hypotheses of the
asymmetric Lovász Local Lemma on $J$, every subset $S \subseteq J$ satisfies
$(\prod_{b \in S} (1 - x_b)) P(\bigcap_{j \in J, j \notin S} A_j^c) \le P(\bigcap_{j \in J} A_j^c)$
without requiring `[DecidableEq ι]`. -/
theorem asymmetric_lovasz_local_lemma_biInter_notMem_le {D : Digraph ι} {A : ι → Set Ω}
    (hD : IsEventDependencyDigraph D A P) {J : Finset ι} {x : ι → ℝ}
    (hx : ∀ i ∈ J, 0 ≤ x i ∧ x i < 1)
    (hA : ∀ i ∈ J, P.real (A i) ≤ x i * ∏ j ∈ D.outNeighborFinsetIn J i, (1 - x j))
    {S : Finset ι} (hSJ : S ⊆ J) :
    (∏ b ∈ S, (1 - x b)) * P.real (⋂ j ∈ J, ⋂ (_ : j ∉ S), (A j)ᶜ) ≤
      P.real (⋂ j ∈ J, (A j)ᶜ) := by
  classical
  have heq : (⋂ j ∈ J, ⋂ (_ : j ∉ S), (A j)ᶜ) = ⋂ j ∈ J \ S, (A j)ᶜ := by ext ω; simp
  rw [heq]
  exact asymmetric_lovasz_local_lemma_sdiff_le hD hx hA hSJ

end SubsetAvoidance

section ConditionalDistribution

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
private lemma indepSet_biInter_notMem_of_indep {A : ι → Set Ω} {J S : Finset ι} {E : Set Ω}
    (hind : Indep (MeasurableSpace.generateFrom {E})
      (MeasurableSpace.generateFrom (A '' {j | j ∈ J ∧ j ∉ S})) P) :
    IndepSet E (⋂ j ∈ J, ⋂ (_ : j ∉ S), (A j)ᶜ) P := by
  refine hind.indepSet_of_measurableSet
    (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton E)) ?_
  refine MeasurableSet.biInter J.countable_toSet fun j hj ↦ ?_
  by_cases hjS : j ∈ S
  · simp [hjS]
  · simp only [hjS, not_false_eq_true, Set.iInter_true]
    exact (MeasurableSpace.measurableSet_generateFrom
      (@Set.mem_image_of_mem _ _ A j {k | k ∈ J ∧ k ∉ S} ⟨hj, hjS⟩)).compl

/-- **Joint Local Lemma distribution upper bound (`IndepSet` form)**: if $(D, A, x)$ satisfies the
asymmetric Lovász Local Lemma hypotheses on $J$, $S \subseteq J$, and $E$ is independent under $P$
of $\bigcap_{j \in J, j \notin S} A_j^c$, then
$P(E \cap \bigcap_{j \in J} A_j^c) \le
P(E) (\prod_{b \in S} (1 - x_b))^{-1} P(\bigcap_{j \in J} A_j^c)$. -/
theorem asymmetric_lovasz_local_lemma_inter_compl_le {D : Digraph ι} {A : ι → Set Ω}
    (hD : IsEventDependencyDigraph D A P) {J : Finset ι} {x : ι → ℝ}
    (hx : ∀ i ∈ J, 0 ≤ x i ∧ x i < 1)
    (hA : ∀ i ∈ J, P.real (A i) ≤ x i * ∏ j ∈ D.outNeighborFinsetIn J i, (1 - x j))
    {E : Set Ω} {S : Finset ι} (hSJ : S ⊆ J)
    (hind : IndepSet E (⋂ j ∈ J, ⋂ (_ : j ∉ S), (A j)ᶜ) P) :
    P.real (E ∩ ⋂ j ∈ J, (A j)ᶜ) ≤
      P.real E * (∏ b ∈ S, (1 - x b))⁻¹ * P.real (⋂ j ∈ J, (A j)ᶜ) := by
  let W : Set Ω := ⋂ j ∈ J, ⋂ (_ : j ∉ S), (A j)ᶜ
  have hsub : (E ∩ ⋂ j ∈ J, (A j)ᶜ) ⊆ E ∩ W :=
    Set.inter_subset_inter_right E fun ω hω ↦
      Set.mem_iInter₂.mpr fun j hj ↦ Set.mem_iInter.mpr fun _ ↦ Set.mem_iInter₂.mp hω j hj
  have hmul : P.real (E ∩ W) = P.real E * P.real W := by
    rw [measureReal_def, hind.measure_inter_eq_mul, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def]
  have hprod_pos : 0 < ∏ b ∈ S, (1 - x b) :=
    Finset.prod_pos fun b hb ↦ sub_pos.mpr (hx b (hSJ hb)).2
  have hW_le : P.real W ≤ (∏ b ∈ S, (1 - x b))⁻¹ * P.real (⋂ j ∈ J, (A j)ᶜ) :=
    (le_inv_mul_iff₀ hprod_pos).mpr (asymmetric_lovasz_local_lemma_biInter_notMem_le hD hx hA hSJ)
  calc
    P.real (E ∩ ⋂ j ∈ J, (A j)ᶜ) ≤ P.real (E ∩ W) := measureReal_mono hsub
    _ = P.real E * P.real W := hmul
    _ ≤ P.real E * ((∏ b ∈ S, (1 - x b))⁻¹ * P.real (⋂ j ∈ J, (A j)ᶜ)) :=
      mul_le_mul_of_nonneg_left hW_le measureReal_nonneg
    _ = P.real E * (∏ b ∈ S, (1 - x b))⁻¹ * P.real (⋂ j ∈ J, (A j)ᶜ) := by ring

/-- **Haeupler–Saha–Srinivasan / Guo–Jerrum–Liu conditional Local Lemma upper bound
(`IndepSet` form)**: if $(D, A, x)$ satisfies the asymmetric Lovász Local Lemma hypotheses on $J$,
$S \subseteq J$, and $E$ is independent under $P$ of $\bigcap_{j \in J, j \notin S} A_j^c$, then
$(P[\cdot \mid \bigcap_{j \in J} A_j^c]).\mathrm{real}\;E \le
P(E) (\prod_{b \in S} (1 - x_b))^{-1}$. -/
theorem asymmetric_lovasz_local_lemma_cond_le {D : Digraph ι} {A : ι → Set Ω}
    (hD : IsEventDependencyDigraph D A P) {J : Finset ι} {x : ι → ℝ}
    (hx : ∀ i ∈ J, 0 ≤ x i ∧ x i < 1)
    (hA : ∀ i ∈ J, P.real (A i) ≤ x i * ∏ j ∈ D.outNeighborFinsetIn J i, (1 - x j))
    {E : Set Ω} {S : Finset ι} (hSJ : S ⊆ J)
    (hind : IndepSet E (⋂ j ∈ J, ⋂ (_ : j ∉ S), (A j)ᶜ) P) :
    (P[|⋂ j ∈ J, (A j)ᶜ]).real E ≤ P.real E * (∏ b ∈ S, (1 - x b))⁻¹ := by
  have hpos : 0 < P.real (⋂ j ∈ J, (A j)ᶜ) := asymmetric_lovasz_local_lemma_pos hD hx hA
  have hmeas : MeasurableSet (⋂ j ∈ J, (A j)ᶜ) :=
    MeasurableSet.biInter J.countable_toSet fun j _ ↦ (hD.measurableSet j).compl
  rw [measureReal_def, cond_apply hmeas, ENNReal.toReal_mul, ENNReal.toReal_inv, Set.inter_comm,
    ← measureReal_def, ← measureReal_def, inv_mul_le_iff₀ hpos, mul_comm]
  exact asymmetric_lovasz_local_lemma_inter_compl_le hD hx hA hSJ hind

/-- **Joint Local Lemma distribution upper bound ($\sigma$-algebra `Indep` form)**: if $(D, A, x)$
satisfies the asymmetric Lovász Local Lemma hypotheses on $J$, $S \subseteq J$, and $\sigma(\{E\})$
is independent under $P$ of $\sigma(\{A_j : j \in J \wedge j \notin S\})$, then
$P(E \cap \bigcap_{j \in J} A_j^c) \le
P(E) (\prod_{b \in S} (1 - x_b))^{-1} P(\bigcap_{j \in J} A_j^c)$. -/
theorem asymmetric_lovasz_local_lemma_inter_compl_le_of_indep {D : Digraph ι} {A : ι → Set Ω}
    (hD : IsEventDependencyDigraph D A P) {J : Finset ι} {x : ι → ℝ}
    (hx : ∀ i ∈ J, 0 ≤ x i ∧ x i < 1)
    (hA : ∀ i ∈ J, P.real (A i) ≤ x i * ∏ j ∈ D.outNeighborFinsetIn J i, (1 - x j))
    {E : Set Ω} {S : Finset ι} (hSJ : S ⊆ J)
    (hind : Indep (MeasurableSpace.generateFrom {E})
      (MeasurableSpace.generateFrom (A '' {j | j ∈ J ∧ j ∉ S})) P) :
    P.real (E ∩ ⋂ j ∈ J, (A j)ᶜ) ≤
      P.real E * (∏ b ∈ S, (1 - x b))⁻¹ * P.real (⋂ j ∈ J, (A j)ᶜ) :=
  asymmetric_lovasz_local_lemma_inter_compl_le hD hx hA hSJ
    (indepSet_biInter_notMem_of_indep hind)

/-- **Conditional Local Lemma distribution upper bound ($\sigma$-algebra `Indep` form)**: if
$(D, A, x)$ satisfies the asymmetric Lovász Local Lemma hypotheses on $J$, $S \subseteq J$, and
$\sigma(\{E\})$ is independent under $P$ of $\sigma(\{A_j : j \in J \wedge j \notin S\})$, then
$(P[\cdot \mid \bigcap_{j \in J} A_j^c]).\mathrm{real}\;E \le
P(E) (\prod_{b \in S} (1 - x_b))^{-1}$. -/
theorem asymmetric_lovasz_local_lemma_cond_le_of_indep {D : Digraph ι} {A : ι → Set Ω}
    (hD : IsEventDependencyDigraph D A P) {J : Finset ι} {x : ι → ℝ}
    (hx : ∀ i ∈ J, 0 ≤ x i ∧ x i < 1)
    (hA : ∀ i ∈ J, P.real (A i) ≤ x i * ∏ j ∈ D.outNeighborFinsetIn J i, (1 - x j))
    {E : Set Ω} {S : Finset ι} (hSJ : S ⊆ J)
    (hind : Indep (MeasurableSpace.generateFrom {E})
      (MeasurableSpace.generateFrom (A '' {j | j ∈ J ∧ j ∉ S})) P) :
    (P[|⋂ j ∈ J, (A j)ᶜ]).real E ≤ P.real E * (∏ b ∈ S, (1 - x b))⁻¹ :=
  asymmetric_lovasz_local_lemma_cond_le hD hx hA hSJ (indepSet_biInter_notMem_of_indep hind)

/-- **Symmetric constant-weight conditional Local Lemma upper bound**: if $(D, A)$ admits an event
dependency digraph under $P$, $c \in [0, 1)$,
$P(A_i) \le c (1 - c)^{|N_D^+(J, i)|}$ for every $i \in J$, $S \subseteq J$, and $E$ is independent
of $\bigcap_{j \in J, j \notin S} A_j^c$, then
$(P[\cdot \mid \bigcap_{j \in J} A_j^c]).\mathrm{real}\;E \le P(E) ((1 - c)^{|S|})^{-1}$. -/
theorem symmetric_lovasz_local_lemma_cond_le {D : Digraph ι} {A : ι → Set Ω}
    (hD : IsEventDependencyDigraph D A P) {J : Finset ι} {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hA : ∀ i ∈ J, P.real (A i) ≤ c * (1 - c) ^ (D.outNeighborFinsetIn J i).card)
    {E : Set Ω} {S : Finset ι} (hSJ : S ⊆ J)
    (hind : IndepSet E (⋂ j ∈ J, ⋂ (_ : j ∉ S), (A j)ᶜ) P) :
    (P[|⋂ j ∈ J, (A j)ᶜ]).real E ≤ P.real E * ((1 - c) ^ S.card)⁻¹ := by
  simpa [Finset.prod_const] using asymmetric_lovasz_local_lemma_cond_le hD
    (x := fun _ ↦ c) (fun _ _ ↦ ⟨hc0, hc1⟩)
    (fun i hi ↦ by simpa [Finset.prod_const] using hA i hi) hSJ hind

end ConditionalDistribution

section BlockSigmaDistribution

open TauCeti.Probability (blockSigma indep_blockSigma_of_disjoint blockSigma_mono)

variable {Ω ι V : Type*} [MeasurableSpace Ω]

private lemma indep_generateFrom_compl_of_blockSigma {β : V → Type*}
    [∀ v, MeasurableSpace (β v)] {Ξ : ∀ v, Ω → β v} {P : Measure Ω}
    (hΞ_meas : ∀ v, Measurable (Ξ v)) (hΞ_indep : iIndepFun Ξ P)
    {supp : ι → Set V} {A : ι → Set Ω}
    (hA_supp : ∀ i, MeasurableSet[blockSigma Ξ (supp i)] (A i))
    {E : Set Ω} {E_supp : Set V}
    (hE_supp : MeasurableSet[blockSigma Ξ E_supp] E)
    {J S : Finset ι} (hS : ∀ j ∈ J, ¬ Disjoint E_supp (supp j) → j ∈ S) :
    Indep (MeasurableSpace.generateFrom {E})
      (MeasurableSpace.generateFrom (A '' {j | j ∈ J ∧ j ∉ S})) P := by
  have hdisj : Disjoint E_supp (⋃ j ∈ {j : ι | j ∈ J ∧ j ∉ S}, supp j) :=
    Set.disjoint_iUnion₂_right.mpr fun j hj ↦ by_contra fun hnd ↦ hj.2 (hS j hj.1 hnd)
  refine indep_of_indep_of_le
    (indep_blockSigma_of_disjoint hΞ_indep hΞ_meas hdisj)
    (MeasurableSpace.generateFrom_singleton_le hE_supp) ?_
  rw [MeasurableSpace.generateFrom_le_iff]
  rintro _ ⟨j, hj, rfl⟩
  exact blockSigma_mono (Set.subset_biUnion_of_mem hj) (A j) (hA_supp j)

/-- **Coordinate-support joint Local Lemma distribution upper bound**: if $\Xi = (\Xi_v)_{v \in V}$
is a mutually independent family of measurable random variables, each $A_i$ is measurable with
respect to `blockSigma Ξ (supp i)`, $E$ is measurable with respect to `blockSigma Ξ E_supp`, every
distinct overlapping pair `(supp i, supp j)` has an arc $(i, j)$ in $D$, and $S \subseteq J$
contains every $j \in J$ whose support meets `E_supp`, then
$P(E \cap \bigcap_{j \in J} A_j^c) \le
P(E) (\prod_{b \in S} (1 - x_b))^{-1} P(\bigcap_{j \in J} A_j^c)$. -/
theorem asymmetric_lovasz_local_lemma_inter_compl_le_of_blockSigma {β : V → Type*}
    [∀ v, MeasurableSpace (β v)] {Ξ : ∀ v, Ω → β v} {P : Measure Ω}
    (hΞ_meas : ∀ v, Measurable (Ξ v)) (hΞ_indep : iIndepFun Ξ P)
    {supp : ι → Set V} {A : ι → Set Ω}
    (hA_supp : ∀ i, MeasurableSet[blockSigma Ξ (supp i)] (A i))
    {D : Digraph ι} (hD : ∀ i j, j ≠ i → ¬ Disjoint (supp i) (supp j) → D.Adj i j)
    {J : Finset ι} {x : ι → ℝ} (hx : ∀ i ∈ J, 0 ≤ x i ∧ x i < 1)
    (hA : ∀ i ∈ J, P.real (A i) ≤ x i * ∏ j ∈ D.outNeighborFinsetIn J i, (1 - x j))
    {E : Set Ω} {E_supp : Set V}
    (hE_supp : MeasurableSet[blockSigma Ξ E_supp] E)
    {S : Finset ι} (hSJ : S ⊆ J) (hS : ∀ j ∈ J, ¬ Disjoint E_supp (supp j) → j ∈ S) :
    P.real (E ∩ ⋂ j ∈ J, (A j)ᶜ) ≤
      P.real E * (∏ b ∈ S, (1 - x b))⁻¹ * P.real (⋂ j ∈ J, (A j)ᶜ) := by
  have : IsProbabilityMeasure P := hΞ_indep.iIndep.isProbabilityMeasure
  exact asymmetric_lovasz_local_lemma_inter_compl_le_of_indep
    (isEventDependencyDigraph_of_blockSigma hΞ_meas hΞ_indep supp hA_supp hD) hx hA hSJ
    (indep_generateFrom_compl_of_blockSigma hΞ_meas hΞ_indep hA_supp hE_supp hS)

/-- **Coordinate-support conditional Local Lemma upper bound**: under mutually independent
coordinates $\Xi = (\Xi_v)_{v \in V}$, if each $A_i$ is measurable with respect to
`blockSigma Ξ (supp i)`, $E$ is measurable with respect to `blockSigma Ξ E_supp`, every distinct
overlapping pair `(supp i, supp j)` has an arc $(i, j)$ in $D$, $(D, A, x)$ satisfies the
asymmetric Local Lemma condition on $J$, and $S \subseteq J$ contains every $j \in J$ whose support
meets `E_supp`, then there exists $\omega$ avoiding all $(A_j)_{j \in J}$ and
$(P[\cdot \mid \bigcap_{j \in J} A_j^c]).\mathrm{real}\;E \le
P(E) (\prod_{b \in S} (1 - x_b))^{-1}$. -/
theorem asymmetric_lovasz_local_lemma_cond_le_of_blockSigma {β : V → Type*}
    [∀ v, MeasurableSpace (β v)] {Ξ : ∀ v, Ω → β v} {P : Measure Ω}
    (hΞ_meas : ∀ v, Measurable (Ξ v)) (hΞ_indep : iIndepFun Ξ P)
    {supp : ι → Set V} {A : ι → Set Ω}
    (hA_supp : ∀ i, MeasurableSet[blockSigma Ξ (supp i)] (A i))
    {D : Digraph ι} (hD : ∀ i j, j ≠ i → ¬ Disjoint (supp i) (supp j) → D.Adj i j)
    {J : Finset ι} {x : ι → ℝ} (hx : ∀ i ∈ J, 0 ≤ x i ∧ x i < 1)
    (hA : ∀ i ∈ J, P.real (A i) ≤ x i * ∏ j ∈ D.outNeighborFinsetIn J i, (1 - x j))
    {E : Set Ω} {E_supp : Set V}
    (hE_supp : MeasurableSet[blockSigma Ξ E_supp] E)
    {S : Finset ι} (hSJ : S ⊆ J) (hS : ∀ j ∈ J, ¬ Disjoint E_supp (supp j) → j ∈ S) :
    (∃ ω, ∀ j ∈ J, ω ∉ A j) ∧
      (P[|⋂ j ∈ J, (A j)ᶜ]).real E ≤ P.real E * (∏ b ∈ S, (1 - x b))⁻¹ := by
  have : IsProbabilityMeasure P := hΞ_indep.iIndep.isProbabilityMeasure
  have hDep := isEventDependencyDigraph_of_blockSigma hΞ_meas hΞ_indep supp hA_supp hD
  exact ⟨exists_forall_notMem_of_asymmetric_lovasz_local_lemma hDep hx hA,
    asymmetric_lovasz_local_lemma_cond_le_of_indep hDep hx hA hSJ
      (indep_generateFrom_compl_of_blockSigma hΞ_meas hΞ_indep hA_supp hE_supp hS)⟩

/-- **Coordinate-support symmetric Local Lemma conditional upper bound**: constant-weight
specialization $x_i = c \in [0, 1)$ of `asymmetric_lovasz_local_lemma_cond_le_of_blockSigma` giving
sample existence and
$(P[\cdot \mid \bigcap_{j \in J} A_j^c]).\mathrm{real}\;E \le P(E) ((1 - c)^{|S|})^{-1}$. -/
theorem symmetric_lovasz_local_lemma_cond_le_of_blockSigma {β : V → Type*}
    [∀ v, MeasurableSpace (β v)] {Ξ : ∀ v, Ω → β v} {P : Measure Ω}
    (hΞ_meas : ∀ v, Measurable (Ξ v)) (hΞ_indep : iIndepFun Ξ P)
    {supp : ι → Set V} {A : ι → Set Ω}
    (hA_supp : ∀ i, MeasurableSet[blockSigma Ξ (supp i)] (A i))
    {D : Digraph ι} (hD : ∀ i j, j ≠ i → ¬ Disjoint (supp i) (supp j) → D.Adj i j)
    {J : Finset ι} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hA : ∀ i ∈ J, P.real (A i) ≤ c * (1 - c) ^ (D.outNeighborFinsetIn J i).card)
    {E : Set Ω} {E_supp : Set V}
    (hE_supp : MeasurableSet[blockSigma Ξ E_supp] E)
    {S : Finset ι} (hSJ : S ⊆ J) (hS : ∀ j ∈ J, ¬ Disjoint E_supp (supp j) → j ∈ S) :
    (∃ ω, ∀ j ∈ J, ω ∉ A j) ∧
      (P[|⋂ j ∈ J, (A j)ᶜ]).real E ≤ P.real E * ((1 - c) ^ S.card)⁻¹ := by
  simpa [Finset.prod_const] using asymmetric_lovasz_local_lemma_cond_le_of_blockSigma
    hΞ_meas hΞ_indep hA_supp hD (x := fun _ ↦ c) (fun _ _ ↦ ⟨hc0, hc1⟩)
    (fun i hi ↦ by simpa [Finset.prod_const] using hA i hi) hE_supp hSJ hS

end BlockSigmaDistribution

section DistributionWitnesses

open TauCeti.Probability (blockSigma measurable_blockSigma_of_mem)

private lemma bernoulliHomMeasure_half_real_eq_card {n : ℕ} (p : (Fin n → Bool) → Prop)
    [DecidablePred p] :
    (bernoulliHomMeasure (Fin n) ⟨1 / 2, by norm_num, by norm_num⟩).real {ω | p ω} =
      ((Finset.univ.filter p).card : ℝ) * (1 / 2 : ℝ) ^ n := by
  rw [bernoulliHomMeasure_def, bernoulliProdMeasure_real_apply, tsum_fintype]
  have hterm : ∀ ω : Fin n → Bool,
      (∏ i : Fin n, if ω i then ((⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) : ℝ)
        else 1 - ((⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) : ℝ)) =
        (1 / 2 : ℝ) ^ n := by
    intro ω
    have h1 : ∀ i : Fin n,
        (if ω i then ((⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) : ℝ)
          else 1 - ((⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) : ℝ)) = 1 / 2 := by
      intro i; split_ifs <;> norm_num
    simp_rw [h1]
    simp [Finset.prod_const]
  simp_rw [hterm, Set.indicator_apply, Set.mem_ofPred_eq]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- Concrete non-degenerate witness on `Fin 4 → Bool` under fair `bernoulliHomMeasure (Fin 4)`:
for two overlapping bad events $A_0, A_1$ on $J = \{0, 1\}$, a target event $E$ of probability
$1 / 4$, and the proper neighborhood $S = \{0\} \subsetneq J$, the coordinate-support Local Lemma
bound yields a nontrivial strict-sub-unit conditional upper bound
$0 < (P[\cdot \mid A_0^c \cap A_1^c]).\mathrm{real}\;E \le
P(E) (\prod_{b \in S} (1 - x_b))^{-1} < 1$. -/
theorem exists_fin_four_lovasz_local_lemma_cond_le_lt_one :
    ∃ (D : Digraph (Fin 2)) (A : Fin 2 → Set (Fin 4 → Bool)) (x : Fin 2 → ℝ)
      (E : Set (Fin 4 → Bool)) (S : Finset (Fin 2)),
      let P := bernoulliHomMeasure (Fin 4) ⟨1 / 2, by norm_num, by norm_num⟩
      S.Nonempty ∧ S ⊂ Finset.univ ∧
      IsEventDependencyDigraph D A P ∧
      (∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ x i ∧ x i < 1) ∧
      (∀ i ∈ (Finset.univ : Finset (Fin 2)),
        P.real (A i) ≤ x i * ∏ j ∈ D.outNeighborFinsetIn Finset.univ i, (1 - x j)) ∧
      0 < (P[|⋂ j ∈ (Finset.univ : Finset (Fin 2)), (A j)ᶜ]).real E ∧
      (P[|⋂ j ∈ (Finset.univ : Finset (Fin 2)), (A j)ᶜ]).real E ≤
        P.real E * (∏ b ∈ S, (1 - x b))⁻¹ ∧
      P.real E * (∏ b ∈ S, (1 - x b))⁻¹ < 1 := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let P : Measure (Fin 4 → Bool) := bernoulliHomMeasure (Fin 4) half
  let Ξ : Fin 4 → (Fin 4 → Bool) → Bool := fun v ω ↦ ω v
  let A : Fin 2 → Set (Fin 4 → Bool) :=
    ![{ω | ω 0 = true ∧ ω 1 = true}, {ω | ω 1 = true ∧ ω 2 = true}]
  let supp : Fin 2 → Set (Fin 4) := ![{0, 1}, {1, 2}]
  let D : Digraph (Fin 2) := ⟨fun i j ↦ i ≠ j⟩
  let x : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let E : Set (Fin 4 → Bool) := {ω | ω 0 = true ∧ ω 3 = true}
  let E_supp : Set (Fin 4) := {0, 3}
  let S : Finset (Fin 2) := {0}
  have hΞ_meas : ∀ v, Measurable (Ξ v) := fun v ↦ measurable_pi_apply v
  have hΞ_indep : iIndepFun Ξ P := by
    dsimp only [P]; rw [bernoulliHomMeasure_def]; exact iIndepFun_eval_bernoulliProdMeasure _
  have hA_supp : ∀ i, MeasurableSet[blockSigma Ξ (supp i)] (A i) := by
    intro i
    fin_cases i <;>
      exact ((measurableSet_singleton true).preimage
        (measurable_blockSigma_of_mem (Z := Ξ) (by simp [supp]))).inter
        ((measurableSet_singleton true).preimage
          (measurable_blockSigma_of_mem (Z := Ξ) (by simp [supp])))
  have hE_supp : MeasurableSet[blockSigma Ξ E_supp] E :=
    ((measurableSet_singleton true).preimage
      (measurable_blockSigma_of_mem (Z := Ξ) (by simp [E_supp]))).inter
      ((measurableSet_singleton true).preimage
        (measurable_blockSigma_of_mem (Z := Ξ) (by simp [E_supp])))
  have hD_adj : ∀ i j, j ≠ i → ¬ Disjoint (supp i) (supp j) → D.Adj i j :=
    fun _ _ hne _ ↦ hne.symm
  have hx : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ x i ∧ x i < 1 :=
    fun _ _ ↦ ⟨by norm_num [x], by norm_num [x]⟩
  have hA : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
      P.real (A i) ≤ x i * ∏ j ∈ D.outNeighborFinsetIn Finset.univ i, (1 - x j) := by
    intro i _
    fin_cases i
    · simp only [Fin.zero_eta]
      have hP0 : P.real (A 0) = 1 / 4 := by
        change (bernoulliHomMeasure (Fin 4) half).real {ω | ω 0 = true ∧ ω 1 = true} = 1 / 4
        rw [bernoulliHomMeasure_half_real_eq_card]
        have hc : (Finset.univ.filter fun ω : Fin 4 → Bool ↦ ω 0 = true ∧ ω 1 = true).card = 4 := by
          decide
        rw [hc]; norm_num
      have hout0 : D.outNeighborFinsetIn Finset.univ 0 = {1} := by
        ext j; simp [D]; omega
      rw [hP0, hout0]; norm_num [x]
    · simp only [Fin.mk_one]
      have hP1 : P.real (A 1) = 1 / 4 := by
        change (bernoulliHomMeasure (Fin 4) half).real {ω | ω 1 = true ∧ ω 2 = true} = 1 / 4
        rw [bernoulliHomMeasure_half_real_eq_card]
        have hc : (Finset.univ.filter fun ω : Fin 4 → Bool ↦ ω 1 = true ∧ ω 2 = true).card = 4 := by
          decide
        rw [hc]; norm_num
      have hout1 : D.outNeighborFinsetIn Finset.univ 1 = {0} := by
        ext j; simp [D]; omega
      rw [hP1, hout1]; norm_num [x]
  have hS_cov : ∀ j ∈ (Finset.univ : Finset (Fin 2)), ¬ Disjoint E_supp (supp j) → j ∈ S := by
    intro j _ hnd
    fin_cases j
    · simp [S]
    · exfalso; apply hnd
      rw [Set.disjoint_iff]
      intro v hv; rcases hv with ⟨hv1, hv2⟩
      fin_cases v <;> simp_all [E_supp, supp]
  have hDep := isEventDependencyDigraph_of_blockSigma hΞ_meas hΞ_indep supp hA_supp hD_adj
  have hcond := (asymmetric_lovasz_local_lemma_cond_le_of_blockSigma hΞ_meas hΞ_indep hA_supp
    hD_adj hx hA hE_supp (Finset.subset_univ S) hS_cov).2
  have hPE : P.real E = 1 / 4 := by
    change (bernoulliHomMeasure (Fin 4) half).real {ω | ω 0 = true ∧ ω 3 = true} = 1 / 4
    rw [bernoulliHomMeasure_half_real_eq_card]
    have hc : (Finset.univ.filter fun ω : Fin 4 → Bool ↦ ω 0 = true ∧ ω 3 = true).card = 4 := by
      decide
    rw [hc]; norm_num
  have hW_meas : MeasurableSet (⋂ j ∈ (Finset.univ : Finset (Fin 2)), (A j)ᶜ) :=
    MeasurableSet.biInter Finset.univ.countable_toSet fun j _ ↦ (hDep.measurableSet j).compl
  have hcond_pos : 0 < (P[|⋂ j ∈ (Finset.univ : Finset (Fin 2)), (A j)ᶜ]).real E := by
    rw [measureReal_def, cond_apply hW_meas, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ← measureReal_def, ← measureReal_def]
    have hW_pos : 0 < P.real (⋂ j ∈ (Finset.univ : Finset (Fin 2)), (A j)ᶜ) :=
      asymmetric_lovasz_local_lemma_pos hDep hx hA
    have hEW_eq : (⋂ j ∈ (Finset.univ : Finset (Fin 2)), (A j)ᶜ) ∩ E =
        {ω : Fin 4 → Bool |
          ¬(ω 0 = true ∧ ω 1 = true) ∧ ¬(ω 1 = true ∧ ω 2 = true) ∧
            ω 0 = true ∧ ω 3 = true} := by
      ext ω; simp [Fin.forall_fin_two, A, E]; tauto
    have hEW_val : P.real ((⋂ j ∈ (Finset.univ : Finset (Fin 2)), (A j)ᶜ) ∩ E) = 1 / 8 := by
      rw [hEW_eq]
      change (bernoulliHomMeasure (Fin 4) half).real _ = 1 / 8
      rw [bernoulliHomMeasure_half_real_eq_card]
      have hc : (Finset.univ.filter fun ω : Fin 4 → Bool ↦
          ¬(ω 0 = true ∧ ω 1 = true) ∧ ¬(ω 1 = true ∧ ω 2 = true) ∧
            ω 0 = true ∧ ω 3 = true).card = 2 := by
        decide
      rw [hc]; norm_num
    rw [hEW_val]
    positivity
  refine ⟨D, A, x, E, S, by simp [S], ?_, hDep, hx, hA, hcond_pos, hcond, ?_⟩
  · rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ S, fun h ↦ ?_⟩
    have h1 : (1 : Fin 2) ∈ S := h ▸ Finset.mem_univ 1
    simp [S] at h1
  · rw [hPE]; norm_num [S, x]

/-- Sharpness witness on `Fin 3 → Bool` under fair `bernoulliHomMeasure (Fin 3)`:
if a non-empty subset $S = \{0\} \subsetneq J = \{0, 1\}$ omits even a single bad event $1 \in J$
whose coordinate support overlaps that of $E$, then $(D, A, x)$ can satisfy all hypotheses of the
asymmetric Lovász Local Lemma on $J$ while
$(P[\cdot \mid A_0^c \cap A_1^c]).\mathrm{real}\;E > P(E) (\prod_{b \in S} (1 - x_b))^{-1}$. -/
theorem exists_fin_three_lovasz_local_lemma_cond_gt :
    ∃ (D : Digraph (Fin 2)) (A : Fin 2 → Set (Fin 3 → Bool)) (x : Fin 2 → ℝ)
      (E : Set (Fin 3 → Bool)) (S : Finset (Fin 2)),
      let P := bernoulliHomMeasure (Fin 3) ⟨1 / 2, by norm_num, by norm_num⟩
      S.Nonempty ∧ S ⊂ Finset.univ ∧
      IsEventDependencyDigraph D A P ∧
      (∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ x i ∧ x i < 1) ∧
      (∀ i ∈ (Finset.univ : Finset (Fin 2)),
        P.real (A i) ≤ x i * ∏ j ∈ D.outNeighborFinsetIn Finset.univ i, (1 - x j)) ∧
      P.real E * (∏ b ∈ S, (1 - x b))⁻¹ <
        (P[|⋂ j ∈ (Finset.univ : Finset (Fin 2)), (A j)ᶜ]).real E := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let P : Measure (Fin 3 → Bool) := bernoulliHomMeasure (Fin 3) half
  let A : Fin 2 → Set (Fin 3 → Bool) :=
    ![{ω | ω 0 = true ∧ ω 1 = true ∧ ω 2 = true}, {ω | ω 1 = true ∧ ω 2 = false}]
  let D : Digraph (Fin 2) := ⟨fun i j ↦ i ≠ j⟩
  let x : Fin 2 → ℝ := ![1 / 4, 1 / 3]
  let E : Set (Fin 3 → Bool) := {ω | ω 1 = false}
  let S : Finset (Fin 2) := {0}
  have hA_meas : ∀ i, MeasurableSet (A i) := fun _ ↦ DiscreteMeasurableSpace.forall_measurableSet _
  have hD_eq : D = (⊤ : Digraph (Fin 2)).loopless := by
    ext i j; simp [D, Digraph.loopless_adj]
  have hDep : IsEventDependencyDigraph D A P := by
    rw [hD_eq]
    exact isEventDependencyDigraph_loopless_iff.mpr (isEventDependencyDigraph_top P hA_meas)
  have hx : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ x i ∧ x i < 1 := by
    intro i _; fin_cases i <;> constructor <;> norm_num [x]
  have hA : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
      P.real (A i) ≤ x i * ∏ j ∈ D.outNeighborFinsetIn Finset.univ i, (1 - x j) := by
    intro i _
    fin_cases i
    · simp only [Fin.zero_eta]
      have hP0 : P.real (A 0) = 1 / 8 := by
        change (bernoulliHomMeasure (Fin 3) half).real
          {ω | ω 0 = true ∧ ω 1 = true ∧ ω 2 = true} = 1 / 8
        rw [bernoulliHomMeasure_half_real_eq_card]
        have hc : (Finset.univ.filter fun ω : Fin 3 → Bool ↦
            ω 0 = true ∧ ω 1 = true ∧ ω 2 = true).card = 1 := by
          decide
        rw [hc]; norm_num
      have hout0 : D.outNeighborFinsetIn Finset.univ 0 = {1} := by
        ext j; simp [D]; omega
      rw [hP0, hout0]; norm_num [x]
    · simp only [Fin.mk_one]
      have hP1 : P.real (A 1) = 1 / 4 := by
        change (bernoulliHomMeasure (Fin 3) half).real {ω | ω 1 = true ∧ ω 2 = false} = 1 / 4
        rw [bernoulliHomMeasure_half_real_eq_card]
        have hc : (Finset.univ.filter fun ω : Fin 3 → Bool ↦
            ω 1 = true ∧ ω 2 = false).card = 2 := by
          decide
        rw [hc]; norm_num
      have hout1 : D.outNeighborFinsetIn Finset.univ 1 = {0} := by
        ext j; simp [D]; omega
      rw [hP1, hout1]; norm_num [x]
  have hPE : P.real E = 1 / 2 := by
    change (bernoulliHomMeasure (Fin 3) half).real {ω | ω 1 = false} = 1 / 2
    rw [bernoulliHomMeasure_half_real_eq_card]
    have hc : (Finset.univ.filter fun ω : Fin 3 → Bool ↦ ω 1 = false).card = 4 := by decide
    rw [hc]; norm_num
  have hW_meas : MeasurableSet (⋂ j ∈ (Finset.univ : Finset (Fin 2)), (A j)ᶜ) :=
    MeasurableSet.biInter Finset.univ.countable_toSet fun j _ ↦ (hA_meas j).compl
  have hW_eq : (⋂ j ∈ (Finset.univ : Finset (Fin 2)), (A j)ᶜ) =
      {ω : Fin 3 → Bool |
        ¬(ω 0 = true ∧ ω 1 = true ∧ ω 2 = true) ∧ ¬(ω 1 = true ∧ ω 2 = false)} := by
    ext ω; simp [Fin.forall_fin_two, A]
  have hW_val : P.real (⋂ j ∈ (Finset.univ : Finset (Fin 2)), (A j)ᶜ) = 5 / 8 := by
    rw [hW_eq]
    change (bernoulliHomMeasure (Fin 3) half).real _ = 5 / 8
    rw [bernoulliHomMeasure_half_real_eq_card]
    have hc : (Finset.univ.filter fun ω : Fin 3 → Bool ↦
        ¬(ω 0 = true ∧ ω 1 = true ∧ ω 2 = true) ∧ ¬(ω 1 = true ∧ ω 2 = false)).card = 5 := by
      decide
    rw [hc]; norm_num
  have hWE_eq : (⋂ j ∈ (Finset.univ : Finset (Fin 2)), (A j)ᶜ) ∩ E = E := by
    ext ω; simp [Fin.forall_fin_two, A, E]; grind
  have hcond_val : (P[|⋂ j ∈ (Finset.univ : Finset (Fin 2)), (A j)ᶜ]).real E = 4 / 5 := by
    rw [measureReal_def, cond_apply hW_meas, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ← measureReal_def, ← measureReal_def, hWE_eq, hW_val, hPE]
    norm_num
  refine ⟨D, A, x, E, S, by simp [S], ?_, hDep, hx, hA, ?_⟩
  · rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ S, fun h ↦ ?_⟩
    have h1 : (1 : Fin 2) ∈ S := h ▸ Finset.mem_univ 1
    simp [S] at h1
  · rw [hPE, hcond_val]; norm_num [S, x]

end DistributionWitnesses

end ProbabilityTheory
