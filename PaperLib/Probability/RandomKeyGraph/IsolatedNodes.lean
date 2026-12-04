/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomKeyGraph.RatioAsymptotics
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Isolated Vertices and the First/Second Moment Zero–One Law in Random Key Graphs

This module establishes the exact first-moment and negative-correlation second-moment bounds on the
count of isolated vertices in uniform random key graphs $\mathbb{K}(\mathrm{Fin}\,n,
\mathrm{Fin}\,P_n, K_n)$, proving the **Zero–One Law for the Absence of Isolated Vertices** and the
resulting **Zero-Law for Connectivity**:

1. **Absence of isolated vertices and connectivity decomposition**
   (`SimpleGraph.HasNoIsolatedVertices`, `SimpleGraph.Connected.hasNoIsolatedVertices`,
   `SimpleGraph.randomKeyGraphMeasure_real_connected_le_hasNoIsolatedVertices`,
   `SimpleGraph.one_sub_randomKeyGraphMeasure_real_connected_eq`): on $|V| \ge 2$, every connected
   graph has no isolated vertices, splitting $1 - \mathbb{P}[\mathrm{Connected}]$ into
   $\mathbb{P}[\neg\mathrm{Connected} \wedge \mathrm{HasNoIsolatedVertices}] +
   (1 - \mathbb{P}[\mathrm{HasNoIsolatedVertices}])$.
2. **Exact single-vertex and pair-isolation bounds & Paley–Zygmund inequality**
   (`SimpleGraph.randomKeyGraphMeasure_real_vertexDegree_eq_zero`,
   `SimpleGraph.randomKeyGraphMeasure_real_vertexDegree_eq_zero_pair_le`,
   `SimpleGraph.one_sub_randomKeyGraphMeasure_real_hasNoIsolatedVertices_bounds`): proves
   $\mathbb{P}[\deg(v) = 0] = q(K, |W|)^{|V| - 1}$, negative correlation
   $\mathbb{P}[\deg(u) = 0 \wedge \deg(v) = 0] \le q(K, |W|)^{2 |V| - 3}$ ($u \ne v$), and the
   two-sided first/second-moment sandwich for $1 - \mathbb{P}[\mathrm{HasNoIsolatedVertices}]$.
3. **Zero–one law for absence of isolated vertices and zero-law for connectivity**
   (`SimpleGraph.tendsto_randomKeyGraphMeasure_hasNoIsolatedVertices_one`,
   `SimpleGraph.tendsto_randomKeyGraphMeasure_hasNoIsolatedVertices_zero`,
   `SimpleGraph.tendsto_randomKeyGraphMeasure_connected_zero`): proves both directions for all
   key-ring scalings $1 \le K_n \le P_n$ as $\alpha_n \to \pm\infty$.

## Main declarations

* `SimpleGraph.HasNoIsolatedVertices`, `SimpleGraph.Connected.hasNoIsolatedVertices`.
* `SimpleGraph.randomKeyGraphMeasure_real_connected_le_hasNoIsolatedVertices`,
  `SimpleGraph.one_sub_randomKeyGraphMeasure_real_connected_eq`.
* `SimpleGraph.randomKeyGraphMeasure_real_vertexDegree_eq_zero`,
  `SimpleGraph.randomKeyGraphMeasure_real_vertexDegree_eq_zero_pair_le`,
  `SimpleGraph.one_sub_randomKeyGraphMeasure_real_hasNoIsolatedVertices_bounds`.
* `SimpleGraph.tendsto_randomKeyGraphMeasure_hasNoIsolatedVertices_one`,
  `SimpleGraph.tendsto_randomKeyGraphMeasure_hasNoIsolatedVertices_zero`,
  `SimpleGraph.tendsto_randomKeyGraphMeasure_connected_zero`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators Finset ProbabilityTheory

namespace SimpleGraph

open PaperLib.SimpleGraph (vertexDegree vertexDegree_eq_degree measurable_vertexDegree)

section ConnectivityAndIsolation

/-- A simple graph on a finite vertex type `V` **has no isolated vertices** if every vertex has
degree at least `1` (`1 ≤ vertexDegree G v`). -/
def HasNoIsolatedVertices {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ v : V, 1 ≤ vertexDegree G v

/-- Definitional unfolding of `SimpleGraph.HasNoIsolatedVertices`. -/
theorem hasNoIsolatedVertices_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.HasNoIsolatedVertices = ∀ v : V, 1 ≤ vertexDegree G v := rfl

/-- On any finite vertex set with `2 ≤ Fintype.card V`, every connected graph has no isolated
vertices. -/
theorem Connected.hasNoIsolatedVertices {V : Type*} [Fintype V]
    (hV : 2 ≤ Fintype.card V) {G : SimpleGraph V} (hG : G.Connected) :
    G.HasNoIsolatedVertices := by
  classical
  intro v
  have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, huv⟩ := exists_ne v
  obtain ⟨p⟩ := hG v u
  cases p with
  | nil => exact (huv rfl).elim
  | @cons _ w _ hadj _ =>
    rw [vertexDegree_eq_degree, ← card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset v w).mpr hadj⟩

/-- `HasNoIsolatedVertices` is upward closed under graph inclusion `G₁ ≤ G₂`. -/
theorem isUpperSet_hasNoIsolatedVertices (V : Type*) [Fintype V] :
    IsUpperSet {G : SimpleGraph V | G.HasNoIsolatedVertices} := by
  classical
  intro G₁ G₂ hle hG₁ v
  have hsub : G₁.neighborFinset v ⊆ G₂.neighborFinset v := fun w hw ↦
    (G₂.mem_neighborFinset v w).mpr (hle ((G₁.mem_neighborFinset v w).mp hw))
  have h1 := hG₁ v
  rw [vertexDegree_eq_degree, ← card_neighborFinset_eq_degree] at h1 ⊢
  exact h1.trans (Finset.card_le_card hsub)

/-- For `2 ≤ |V|` and `K ≤ |W|`, connectivity probability is bounded above by the probability of
having no isolated vertices. -/
theorem randomKeyGraphMeasure_real_connected_le_hasNoIsolatedVertices {V W : Type*}
    [Fintype V] [Fintype W] (hV : 2 ≤ Fintype.card V) {K : ℕ} (hK : K ≤ Fintype.card W) :
    (randomKeyGraphMeasure V W K).real {G : SimpleGraph V | G.Connected} ≤
      (randomKeyGraphMeasure V W K).real {G : SimpleGraph V | G.HasNoIsolatedVertices} := by
  let _ := isProbabilityMeasure_randomKeyGraphMeasure V hK
  exact measureReal_mono (fun _ hG ↦ hG.hasNoIsolatedVertices hV) (measure_ne_top _ _)

/-- Exact probability decomposition for `2 ≤ |V|` and `K ≤ |W|`:
`1 - ℙ[Connected] = ℙ[¬ Connected ∧ HasNoIsolatedVertices] + (1 - ℙ[HasNoIsolatedVertices])`. -/
theorem one_sub_randomKeyGraphMeasure_real_connected_eq {V W : Type*}
    [Fintype V] [Fintype W] (hV : 2 ≤ Fintype.card V) {K : ℕ} (hK : K ≤ Fintype.card W) :
    1 - (randomKeyGraphMeasure V W K).real {G : SimpleGraph V | G.Connected} =
      (randomKeyGraphMeasure V W K).real
        {G : SimpleGraph V | ¬ G.Connected ∧ G.HasNoIsolatedVertices} +
      (1 - (randomKeyGraphMeasure V W K).real {G : SimpleGraph V | G.HasNoIsolatedVertices}) := by
  let _ := isProbabilityMeasure_randomKeyGraphMeasure V hK
  let C : Set (SimpleGraph V) := {G | G.Connected}
  let I : Set (SimpleGraph V) := {G | G.HasNoIsolatedVertices}
  have hsub : C ⊆ I := fun _ hG ↦ hG.hasNoIsolatedVertices hV
  have hpart : Cᶜ = (Cᶜ ∩ I) ∪ Iᶜ := by
    ext G
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_inter_iff]
    exact ⟨fun hnc ↦ (Classical.em (G ∈ I)).elim (fun hi ↦ Or.inl ⟨hnc, hi⟩) Or.inr,
      fun h ↦ h.elim And.left fun hni hc ↦ hni (hsub hc)⟩
  have hdisj : (Cᶜ ∩ I) ∩ Iᶜ = ∅ := by ext G; exact ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ h2 h1, False.elim⟩
  have hc1 := probReal_compl_eq_one_sub (μ := randomKeyGraphMeasure V W K)
    (s := C) (Set.toFinite _).measurableSet
  have hc2 := probReal_compl_eq_one_sub (μ := randomKeyGraphMeasure V W K)
    (s := I) (Set.toFinite _).measurableSet
  have hun := measureReal_union_add_inter (μ := randomKeyGraphMeasure V W K)
    (s := Cᶜ ∩ I) (t := Iᶜ) (Set.toFinite _).measurableSet
  rw [hdisj, measureReal_empty, add_zero, ← hpart] at hun
  have hci : Cᶜ ∩ I = {G : SimpleGraph V | ¬ G.Connected ∧ G.HasNoIsolatedVertices} := rfl
  rw [hci] at hun
  dsimp only [C, I] at hc1 hc2 hun
  linarith

end ConnectivityAndIsolation

section MomentBounds

/-- Exact probability that a fixed vertex `v` is isolated in $\mathbb{K}(V, W, K)$ (`K ≤ |W|`):
`(keyRingDisjointProb K |W|) ^ (|V| - 1)`. -/
theorem randomKeyGraphMeasure_real_vertexDegree_eq_zero {V W : Type*} [Fintype V] [Fintype W]
    {K : ℕ} (hK : K ≤ Fintype.card W) (v : V) :
    (randomKeyGraphMeasure V W K).real {G : SimpleGraph V | vertexDegree G v = 0} =
      (keyRingDisjointProb K (Fintype.card W)) ^ (Fintype.card V - 1) := by
  have hlaw := (hasLaw_vertexDegree_randomKeyGraphMeasure hK v).2
  have heq : {G : SimpleGraph V | vertexDegree G v = 0} =
      (fun G : SimpleGraph V ↦ vertexDegree G v) ⁻¹' {0} := rfl
  rw [heq, ← map_measureReal_apply (measurable_vertexDegree v) (measurableSet_singleton 0), hlaw,
    binomial_real_singleton]
  simp [coe_keyRingEdgeUnitProb]

private lemma pair_isolated_cylinder_le {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {K : ℕ}
    (hV : 2 ≤ Fintype.card V) (hK : K ≤ Fintype.card W) {u v : V} (huv : u ≠ v)
    {A B : Finset W} (hAK : A.card = K) (hBK : B.card = K) (hdAB : Disjoint A B) :
    (keyRingAssignmentMeasure V W K).real
        (Set.univ.pi fun x : V ↦
          if x = u then {A}
          else if x = v then {B}
          else {C : Finset W | Disjoint (A ∪ B) C}) ≤
      (keyRingLaw W K).real {A} * (keyRingLaw W K).real {B} *
        (keyRingDisjointProb K (Fintype.card W)) ^ (2 * Fintype.card V - 4) := by
  classical
  let _ := isProbabilityMeasure_keyRingLaw hK
  rw [keyRingAssignmentMeasure_real_pi hK,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u)]
  simp only [ite_true]
  have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  rw [← Finset.mul_prod_erase _ _ hv_mem]
  simp only [huv.symm, ite_false, ite_true, ← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg measureReal_nonneg measureReal_nonneg)
  let R := (Finset.univ.erase u).erase v
  have hR_card : R.card = Fintype.card V - 2 := by
    simp [R, hv_mem]
    omega
  have hcongr : ∀ x ∈ R,
      (keyRingLaw W K).real
        (if x = u then {A} else if x = v then {B} else {C | Disjoint (A ∪ B) C}) =
      ((Fintype.card W - 2 * K).choose K : ℝ) / ((Fintype.card W).choose K : ℝ) := by
    intro x hx
    have hxv : x ≠ v := Finset.ne_of_mem_erase hx
    have hxu : x ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
    simp only [hxu, hxv, ite_false, keyRingLaw_real_disjoint hK (A ∪ B),
      Finset.card_union_of_disjoint hdAB, hAK, hBK, two_mul]
  change (∏ x ∈ R, _) ≤ _
  rw [Finset.prod_congr rfl hcongr, Finset.prod_const, hR_card]
  calc (((Fintype.card W - 2 * K).choose K : ℝ) / ((Fintype.card W).choose K : ℝ)) ^
        (Fintype.card V - 2)
      ≤ ((keyRingDisjointProb K (Fintype.card W)) ^ (2 : ℕ)) ^ (Fintype.card V - 2) :=
        pow_le_pow_left₀ (by positivity) (choose_sub_two_mul_div_choose_le_sq hK) _
    _ = (keyRingDisjointProb K (Fintype.card W)) ^ (2 * Fintype.card V - 4) := by
        rw [← pow_mul]
        congr 1
        omega

/-- **Negative-Correlation Pair-Isolation Bound**: for distinct vertices `u ≠ v` (`2 ≤ |V|`,
`K ≤ |W|`), `(randomKeyGraphMeasure V W K).real {G | vertexDegree G u = 0 ∧ vertexDegree G v = 0} ≤
(keyRingDisjointProb K |W|) ^ (2 * |V| - 3)`. -/
theorem randomKeyGraphMeasure_real_vertexDegree_eq_zero_pair_le {V W : Type*}
    [Fintype V] [Fintype W] (hV : 2 ≤ Fintype.card V) {K : ℕ} (hK : K ≤ Fintype.card W)
    {u v : V} (huv : u ≠ v) :
    (randomKeyGraphMeasure V W K).real
        {G : SimpleGraph V | vertexDegree G u = 0 ∧ vertexDegree G v = 0} ≤
      (keyRingDisjointProb K (Fintype.card W)) ^ (2 * Fintype.card V - 3) := by
  classical
  let _ := isProbabilityMeasure_keyRingAssignmentMeasure V hK
  let _ := isProbabilityMeasure_keyRingLaw hK
  rw [randomKeyGraphMeasure_real_apply K (Set.toFinite _).measurableSet]
  let Pcards := (Finset.univ : Finset W).powersetCard K
  let Dpairs := (Pcards ×ˢ Pcards).filter fun p ↦ Disjoint p.1 p.2
  let cyl : Finset W × Finset W → Set (V → Finset W) := fun p ↦
    Set.univ.pi fun x : V ↦
      if x = u then {p.1}
      else if x = v then {p.2}
      else {C : Finset W | Disjoint (p.1 ∪ p.2) C}
  have hall0 : (keyRingAssignmentMeasure V W K).real
      {S : V → Finset W | ∀ x : V, (S x).card = K}ᶜ = 0 := by
    rw [probReal_compl_eq_one_sub (Set.toFinite _).measurableSet,
      keyRingAssignmentMeasure_real_forall_card_eq hK, sub_self]
  let E : Set (V → Finset W) :=
    (keyRingGraph (V := V) (W := W)) ⁻¹'
      {G : SimpleGraph V | vertexDegree G u = 0 ∧ vertexDegree G v = 0}
  have hsub : E ∩ {S | ∀ x : V, (S x).card = K} ⊆ ⋃ p ∈ Dpairs, cyl p := by
    rintro S ⟨⟨hdu, hdv⟩, hall⟩
    simp only [vertexDegree_eq_degree, ← card_neighborFinset_eq_degree,
      Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, mem_neighborFinset,
      keyRingGraph_adj, not_and, not_not] at hdu hdv
    refine Set.mem_biUnion (x := (S u, S v)) (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hall u⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hall v⟩⟩, hdu v huv⟩) fun x _ ↦ ?_
    dsimp only
    split_ifs with hxu hxv
    · subst hxu; rfl
    · subst hxv; rfl
    · exact Finset.disjoint_union_left.mpr ⟨hdu x (Ne.symm hxu), hdv x (Ne.symm hxv)⟩
  have hE_le : (keyRingAssignmentMeasure V W K).real E ≤
      (keyRingAssignmentMeasure V W K).real (⋃ p ∈ Dpairs, cyl p) := by
    let C : Set (V → Finset W) := {S | ∀ x, (S x).card = K}
    have hd0 : (keyRingAssignmentMeasure V W K).real (E \ C) = 0 :=
      le_antisymm
        ((measureReal_mono (fun _ (h : _ ∈ E \ C) ↦ h.2) (measure_ne_top _ _)).trans hall0.le)
        measureReal_nonneg
    have hadd := measureReal_union_add_inter (μ := keyRingAssignmentMeasure V W K)
      (s := E ∩ C) (t := E \ C) (Set.toFinite _).measurableSet
    have hdisj : (E ∩ C) ∩ (E \ C) = ∅ := by ext S; exact ⟨fun ⟨⟨_, h1⟩, _, h2⟩ ↦ h2 h1, False.elim⟩
    rw [Set.inter_union_sdiff E C, hdisj, measureReal_empty, add_zero, hd0, add_zero] at hadd
    exact hadd.trans_le (measureReal_mono hsub (measure_ne_top _ _))
  have hsum_dpairs :
      ∑ p ∈ Dpairs, (keyRingLaw W K).real {p.1} * (keyRingLaw W K).real {p.2} =
        keyRingDisjointProb K (Fintype.card W) := by
    rw [Finset.sum_filter, Finset.sum_product]
    have hinner : ∀ A ∈ Pcards,
        (∑ B ∈ Pcards, if Disjoint A B then
          (keyRingLaw W K).real {A} * (keyRingLaw W K).real {B} else 0) =
          (keyRingLaw W K).real {A} * keyRingDisjointProb K (Fintype.card W) := by
      intro A hA
      have hAK : A.card = K := (Finset.mem_powersetCard.mp hA).2
      have hrew : (∑ B ∈ Pcards, if Disjoint A B then
          (keyRingLaw W K).real {A} * (keyRingLaw W K).real {B} else 0) =
          (keyRingLaw W K).real {A} *
            ∑ B ∈ Pcards.filter (Disjoint A), (keyRingLaw W K).real {B} := by
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun B _ ↦ ?_
        split_ifs <;> ring
      have hdisj_sum : ∑ B ∈ Pcards.filter (Disjoint A), (keyRingLaw W K).real {B} =
          keyRingDisjointProb K (Fintype.card W) := by
        have hsing : ∀ B ∈ Pcards.filter (Disjoint A),
            (keyRingLaw W K).real {B} = ((Fintype.card W).choose K : ℝ)⁻¹ := fun B hB ↦ by
          have hBK : B.card = K := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).2
          simp [keyRingLaw_real_singleton, hBK]
        have hcard_f : Pcards.filter (Disjoint A) = (Finset.univ \ A).powersetCard K := by
          ext B
          simp only [Pcards, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
            true_and, Finset.subset_sdiff, disjoint_comm, and_comm]
        rw [Finset.sum_congr rfl hsing, Finset.sum_const, hcard_f, Finset.card_powersetCard,
          Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, hAK,
          nsmul_eq_mul, ← div_eq_mul_inv, ← keyRingDisjointProb_def]
      rw [hrew, hdisj_sum]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, sum_keyRingLaw_real_powersetCard hK,
      one_mul]
  calc (keyRingAssignmentMeasure V W K).real E
      ≤ (keyRingAssignmentMeasure V W K).real (⋃ p ∈ Dpairs, cyl p) := hE_le
    _ ≤ ∑ p ∈ Dpairs, (keyRingAssignmentMeasure V W K).real (cyl p) :=
        measureReal_biUnion_finset_le Dpairs cyl
    _ ≤ ∑ p ∈ Dpairs, (keyRingLaw W K).real {p.1} * (keyRingLaw W K).real {p.2} *
          (keyRingDisjointProb K (Fintype.card W)) ^ (2 * Fintype.card V - 4) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        obtain ⟨hp_prod, hd⟩ := Finset.mem_filter.mp hp
        obtain ⟨hA, hB⟩ := Finset.mem_product.mp hp_prod
        exact pair_isolated_cylinder_le hV hK huv (Finset.mem_powersetCard.mp hA).2
          (Finset.mem_powersetCard.mp hB).2 hd
    _ = (∑ p ∈ Dpairs, (keyRingLaw W K).real {p.1} * (keyRingLaw W K).real {p.2}) *
          (keyRingDisjointProb K (Fintype.card W)) ^ (2 * Fintype.card V - 4) :=
        (Finset.sum_mul _ _ _).symm
    _ = (keyRingDisjointProb K (Fintype.card W)) ^ (2 * Fintype.card V - 3) := by
        rw [hsum_dpairs, ← pow_succ', show 2 * Fintype.card V - 4 + 1 = 2 * Fintype.card V - 3 by
          omega]

private lemma finite_measureReal_paley_zygmund {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ]
    (X : α → ℝ) (hX : ∀ a, 0 ≤ X a) {m₁ m₂ : ℝ}
    (hm₁ : m₁ = ∑ a : α, μ.real {a} * X a) (hm₁_pos : 0 < m₁)
    (hm₂ : ∑ a : α, μ.real {a} * (X a) ^ (2 : ℕ) ≤ m₂) :
    m₁ ^ (2 : ℕ) / m₂ ≤ μ.real {a : α | 0 < X a} := by
  classical
  let S : Finset α := Finset.univ.filter fun a ↦ 0 < X a
  have hS_prob : μ.real {a : α | 0 < X a} = ∑ a ∈ S, μ.real {a} := by
    have heq : {a : α | 0 < X a} = (S : Set α) := by ext a; simp [S]
    rw [heq, ← sum_measureReal_singleton]
  have hm₁_S : m₁ = ∑ a ∈ S, Real.sqrt (μ.real {a}) * (Real.sqrt (μ.real {a}) * X a) := by
    rw [hm₁]
    have hsplit : (∑ a : α, μ.real {a} * X a) = ∑ a ∈ S, μ.real {a} * X a := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun a _ ha ↦ ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha
      have h0 : X a = 0 := le_antisymm ha (hX a)
      simp [h0]
    rw [hsplit]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← mul_assoc, Real.mul_self_sqrt measureReal_nonneg]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun a ↦ Real.sqrt (μ.real {a})) (fun a ↦ Real.sqrt (μ.real {a}) * X a)
  rw [← hm₁_S] at hcs
  have hsq1 : (∑ a ∈ S, (Real.sqrt (μ.real {a})) ^ (2 : ℕ)) = μ.real {a : α | 0 < X a} := by
    rw [hS_prob]
    exact Finset.sum_congr rfl fun a _ ↦ Real.sq_sqrt measureReal_nonneg
  have hsq2 : (∑ a ∈ S, (Real.sqrt (μ.real {a}) * X a) ^ (2 : ℕ)) ≤ m₂ := by
    calc (∑ a ∈ S, (Real.sqrt (μ.real {a}) * X a) ^ (2 : ℕ))
        = ∑ a ∈ S, μ.real {a} * (X a) ^ (2 : ℕ) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [mul_pow, Real.sq_sqrt measureReal_nonneg]
      _ ≤ ∑ a : α, μ.real {a} * (X a) ^ (2 : ℕ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ by positivity
      _ ≤ m₂ := hm₂
  rw [hsq1] at hcs
  have hm₂_pos : 0 < m₂ := by
    by_contra hm₂_le
    have h0 : m₁ ^ (2 : ℕ) ≤ 0 := by
      have := hcs.trans (mul_le_mul_of_nonneg_left hsq2 measureReal_nonneg)
      nlinarith [ (measureReal_nonneg : 0 ≤ μ.real {a : α | 0 < X a}) ]
    nlinarith [pow_pos hm₁_pos 2]
  rw [div_le_iff₀ hm₂_pos]
  calc m₁ ^ (2 : ℕ)
      ≤ μ.real {a : α | 0 < X a} * ∑ a ∈ S, (Real.sqrt (μ.real {a}) * X a) ^ (2 : ℕ) := hcs
    _ ≤ μ.real {a : α | 0 < X a} * m₂ := mul_le_mul_of_nonneg_left hsq2 measureReal_nonneg

/-- **Two-Sided First/Second-Moment Bounds on Isolated Vertices**: for `2 ≤ |V|`, `1 ≤ K ≤ |W|`,
and `2 * K ≤ |W|`, letting `q = keyRingDisjointProb K |W|` and `M = |V| * q ^ (|V| - 1)`:
`1 / (1 / M + 1 / q) ≤ 1 - ℙ[HasNoIsolatedVertices] ≤ M` (and the upper bound holds unconditionally
for all `K ≤ |W|`). -/
theorem one_sub_randomKeyGraphMeasure_real_hasNoIsolatedVertices_bounds {V W : Type*}
    [Fintype V] [Fintype W] (hV : 2 ≤ Fintype.card V) {K : ℕ}
    (hK : K ≤ Fintype.card W) :
    let q := keyRingDisjointProb K (Fintype.card W)
    let M := (Fintype.card V : ℝ) * q ^ (Fintype.card V - 1)
    1 - (randomKeyGraphMeasure V W K).real {G : SimpleGraph V | G.HasNoIsolatedVertices} ≤ M ∧
      (2 * K ≤ Fintype.card W →
        1 / (1 / M + 1 / q) ≤
            1 - (randomKeyGraphMeasure V W K).real
              {G : SimpleGraph V | G.HasNoIsolatedVertices}) := by
  classical
  let μ := randomKeyGraphMeasure V W K
  let _ := isProbabilityMeasure_randomKeyGraphMeasure V hK
  set q := keyRingDisjointProb K (Fintype.card W)
  set M := (Fintype.card V : ℝ) * q ^ (Fintype.card V - 1)
  have hcompl : 1 - μ.real {G : SimpleGraph V | G.HasNoIsolatedVertices} =
      μ.real {G : SimpleGraph V | ∃ v : V, vertexDegree G v = 0} := by
    rw [← probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
    congr 1
    ext G
    simp [HasNoIsolatedVertices]
  rw [hcompl]
  refine ⟨?_, fun h2K ↦ ?_⟩
  · have hun : {G : SimpleGraph V | ∃ v : V, vertexDegree G v = 0} =
        ⋃ v ∈ (Finset.univ : Finset V), {G : SimpleGraph V | vertexDegree G v = 0} := by
      ext G; simp
    rw [hun]
    calc μ.real (⋃ v ∈ (Finset.univ : Finset V), {G | vertexDegree G v = 0})
        ≤ ∑ v ∈ (Finset.univ : Finset V), μ.real {G | vertexDegree G v = 0} :=
          measureReal_biUnion_finset_le _ _
      _ = ∑ _v ∈ (Finset.univ : Finset V), q ^ (Fintype.card V - 1) :=
          Finset.sum_congr rfl fun v _ ↦ randomKeyGraphMeasure_real_vertexDegree_eq_zero hK v
      _ = M := by simp [M, nsmul_eq_mul]
  · have hq_pos : 0 < q := (keyRingDisjointProb_pos_iff hK).mpr h2K
    have hM_pos : 0 < M := mul_pos (Nat.cast_pos.mpr (by omega)) (pow_pos hq_pos _)
    let X : SimpleGraph V → ℝ := fun G ↦
      ((Finset.univ.filter fun v : V ↦ vertexDegree G v = 0).card : ℝ)
    have hX_pos_set : {G : SimpleGraph V | ∃ v : V, vertexDegree G v = 0} =
        {G : SimpleGraph V | 0 < X G} := by
      ext G
      simp [X, Finset.card_pos, Finset.Nonempty]
    have hm₁ : M = ∑ G : SimpleGraph V, μ.real {G} * X G := by
      have hX_sum : ∀ G : SimpleGraph V,
          X G = ∑ v : V, if vertexDegree G v = 0 then (1 : ℝ) else 0 := fun G ↦ by
        dsimp only [X]
        rw [Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
      calc M = ∑ v : V, μ.real {G : SimpleGraph V | vertexDegree G v = 0} := by
            rw [Finset.sum_congr rfl fun v _ ↦
              randomKeyGraphMeasure_real_vertexDegree_eq_zero hK v,
              Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = ∑ v : V, ∑ G : SimpleGraph V,
              if vertexDegree G v = 0 then μ.real {G} else 0 := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            have heq : {G : SimpleGraph V | vertexDegree G v = 0} =
                (((Finset.univ : Finset (SimpleGraph V)).filter
                  fun G ↦ vertexDegree G v = 0) : Set _) := by ext G; simp
            rw [heq, ← sum_measureReal_singleton, Finset.sum_filter]
        _ = ∑ G : SimpleGraph V, μ.real {G} * X G := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun G _ ↦ ?_
            rw [hX_sum G, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            split_ifs <;> ring
    have hm₂ : ∑ G : SimpleGraph V, μ.real {G} * (X G) ^ (2 : ℕ) ≤ M + M ^ (2 : ℕ) / q := by
      have hX2 : ∀ G : SimpleGraph V,
          (X G) ^ (2 : ℕ) = ∑ u : V, ∑ v : V,
            if vertexDegree G u = 0 ∧ vertexDegree G v = 0 then (1 : ℝ) else 0 := fun G ↦ by
        have h1 : X G = ∑ u : V, if vertexDegree G u = 0 then (1 : ℝ) else 0 := by
          dsimp only [X]
          rw [Finset.card_filter, Nat.cast_sum]
          exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> simp
        rw [sq, h1, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hu : vertexDegree G u = 0 <;> by_cases hv : vertexDegree G v = 0 <;>
          simp [hu, hv]
      have hswap : (∑ G : SimpleGraph V, μ.real {G} * (X G) ^ (2 : ℕ)) =
          ∑ u : V, ∑ v : V,
            μ.real {G : SimpleGraph V | vertexDegree G u = 0 ∧ vertexDegree G v = 0} := by
        calc (∑ G : SimpleGraph V, μ.real {G} * (X G) ^ (2 : ℕ))
            = ∑ G : SimpleGraph V, ∑ u : V, ∑ v : V,
                if vertexDegree G u = 0 ∧ vertexDegree G v = 0 then μ.real {G} else 0 := by
              refine Finset.sum_congr rfl fun G _ ↦ ?_
              rw [hX2 G, Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              split_ifs <;> ring
          _ = ∑ u : V, ∑ v : V, ∑ G : SimpleGraph V,
                if vertexDegree G u = 0 ∧ vertexDegree G v = 0 then μ.real {G} else 0 := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ u : V, ∑ v : V,
                μ.real {G : SimpleGraph V | vertexDegree G u = 0 ∧ vertexDegree G v = 0} := by
              refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
              have heq : {G : SimpleGraph V | vertexDegree G u = 0 ∧ vertexDegree G v = 0} =
                  (((Finset.univ : Finset (SimpleGraph V)).filter
                    fun G ↦ vertexDegree G u = 0 ∧ vertexDegree G v = 0) : Set _) := by ext G; simp
              rw [heq, ← sum_measureReal_singleton, Finset.sum_filter]
      rw [hswap]
      have hinner : ∀ u : V,
          (∑ v : V, μ.real {G | vertexDegree G u = 0 ∧ vertexDegree G v = 0}) ≤
            q ^ (Fintype.card V - 1) +
              ((Fintype.card V - 1 : ℕ) : ℝ) * q ^ (2 * Fintype.card V - 3) := by
        intro u
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
        have hdiag : μ.real {G | vertexDegree G u = 0 ∧ vertexDegree G u = 0} =
            q ^ (Fintype.card V - 1) := by
          simpa using randomKeyGraphMeasure_real_vertexDegree_eq_zero hK u
        have hoff : (∑ v ∈ Finset.univ.erase u,
            μ.real {G | vertexDegree G u = 0 ∧ vertexDegree G v = 0}) ≤
            ((Fintype.card V - 1 : ℕ) : ℝ) * q ^ (2 * Fintype.card V - 3) := by
          refine (Finset.sum_le_sum fun v hv ↦
            randomKeyGraphMeasure_real_vertexDegree_eq_zero_pair_le hV hK
              (Finset.ne_of_mem_erase hv).symm).trans_eq ?_
          simp [q, nsmul_eq_mul]
        linarith
      calc (∑ u : V, ∑ v : V, μ.real {G | vertexDegree G u = 0 ∧ vertexDegree G v = 0})
          ≤ ∑ _ ∈ (Finset.univ : Finset V),
              (q ^ (Fintype.card V - 1) +
                ((Fintype.card V - 1 : ℕ) : ℝ) * q ^ (2 * Fintype.card V - 3)) :=
            Finset.sum_le_sum fun u _ ↦ hinner u
        _ = M + (Fintype.card V : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ) *
              q ^ (2 * Fintype.card V - 3) := by
            rw [Finset.sum_add_distrib]; simp [M, nsmul_eq_mul]; ring
        _ ≤ M + M ^ (2 : ℕ) / q := by
            have hsub_le : ((Fintype.card V - 1 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by
              exact_mod_cast Nat.sub_le _ 1
            have hpow_eq : M ^ (2 : ℕ) / q =
                (Fintype.card V : ℝ) ^ (2 : ℕ) * q ^ (2 * Fintype.card V - 3) := by
              dsimp only [M]
              rw [mul_pow, ← pow_mul, mul_div_assoc]
              congr 1
              rw [div_eq_iff hq_pos.ne', ← pow_succ]
              congr 1
              omega
            rw [hpow_eq]
            have hprod_le : (Fintype.card V : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ) ≤
                (Fintype.card V : ℝ) ^ (2 : ℕ) := by nlinarith
            have hnn : 0 ≤ q ^ (2 * Fintype.card V - 3) := by positivity
            linarith [mul_le_mul_of_nonneg_right hprod_le hnn]
    rw [hX_pos_set]
    have hpz := finite_measureReal_paley_zygmund μ X (fun _ ↦ by positivity) hm₁ hM_pos hm₂
    have hrew : 1 / (1 / M + 1 / q) = M ^ (2 : ℕ) / (M + M ^ (2 : ℕ) / q) := by
      field_simp [hM_pos.ne', hq_pos.ne']
    rwa [hrew]

end MomentBounds

section ZeroOneLawIsolatedNodes

/-- **One-Law for the Absence of Isolated Vertices**: for any key-ring scaling `(K, P)` whose
deviation sequence satisfies `keyDeviationSeq K P → +∞`,
`(randomKeyGraphMeasure (Fin n) (Fin (P n)) (K n)).real {G | G.HasNoIsolatedVertices} → 1`. -/
theorem tendsto_randomKeyGraphMeasure_hasNoIsolatedVertices_one {K P : ℕ → ℕ}
    (hS : IsKeyScaling K P) (hα : Tendsto (keyDeviationSeq K P) atTop atTop) :
    Tendsto (fun n : ℕ ↦
      (randomKeyGraphMeasure (Fin n) (Fin (P n)) (K n)).real
        {G : SimpleGraph (Fin n) | G.HasNoIsolatedVertices}) atTop (nhds 1) := by
  have hcompl_zero : Tendsto (fun n : ℕ ↦
      1 - (randomKeyGraphMeasure (Fin n) (Fin (P n)) (K n)).real
        {G : SimpleGraph (Fin n) | G.HasNoIsolatedVertices}) atTop (nhds 0) := by
    have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
      have hreal : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      exact hreal.comp tendsto_natCast_atTop_atTop
    have hexp_zero : Tendsto (fun n : ℕ ↦
        Real.exp (Real.log (n : ℝ) / (n : ℝ) - keyDeviationSeq K P n / 2)) atTop (nhds 0) := by
      rw [Real.tendsto_exp_comp_nhds_zero]
      have hhalf : Tendsto (fun n : ℕ ↦ keyDeviationSeq K P n / 2) atTop atTop :=
        hα.atTop_div_const two_pos
      refine Filter.tendsto_atBot.mpr fun B ↦ ?_
      filter_upwards [hlog_div.eventually (Iio_mem_nhds zero_lt_one),
        hhalf.eventually (eventually_ge_atTop (1 - B))] with n h1 h2
      linarith
    refine squeeze_zero' ?_ ?_ hexp_zero
    · filter_upwards [eventually_ge_atTop 2] with n hn2
      obtain ⟨_, hKP⟩ := hS n (by omega)
      let _ := isProbabilityMeasure_randomKeyGraphMeasure (Fin n)
        (W := Fin (P n)) (K := K n) (by simpa using hKP)
      have hle : (randomKeyGraphMeasure (Fin n) (Fin (P n)) (K n)).real
          {G : SimpleGraph (Fin n) | G.HasNoIsolatedVertices} ≤ 1 := by
        rw [← probReal_univ (μ := randomKeyGraphMeasure (Fin n) (Fin (P n)) (K n))]
        exact measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)
      linarith
    · filter_upwards [eventually_ge_atTop 2, hα.eventually (eventually_ge_atTop 0)] with n hn2 hα0
      obtain ⟨hK1, hKP⟩ := hS n (by omega)
      have hub := (one_sub_randomKeyGraphMeasure_real_hasNoIsolatedVertices_bounds
        (V := Fin n) (W := Fin (P n)) (by simpa using hn2) (by simpa using hKP)).1
      simp only [Fintype.card_fin] at hub
      by_cases h2K : P n < 2 * K n
      · rw [keyRingDisjointProb_eq_zero_of_lt h2K, zero_pow (by omega), mul_zero] at hub
        exact hub.trans (Real.exp_pos _).le
      · push Not at h2K
        have hq_exp : keyRingDisjointProb (K n) (P n) ≤
            Real.exp (-((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ))) := by
          have := (one_sub_keyRingDisjointProb_bounds hK1 h2K).1
          linarith
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hpow_le : (keyRingDisjointProb (K n) (P n)) ^ (n - 1) ≤
            Real.exp (-(((n - 1 : ℕ) : ℝ) * ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ)))) := by
          calc (keyRingDisjointProb (K n) (P n)) ^ (n - 1)
              ≤ (Real.exp (-((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ)))) ^ (n - 1) :=
                pow_le_pow_left₀ (keyRingDisjointProb_nonneg _ _) hq_exp _
            _ = Real.exp (-(((n - 1 : ℕ) : ℝ) * ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ)))) := by
                rw [← Real.exp_nat_mul]; ring_nf
        have hmul_le : (n : ℝ) * (keyRingDisjointProb (K n) (P n)) ^ (n - 1) ≤
            Real.exp (Real.log (n : ℝ) -
              ((n - 1 : ℕ) : ℝ) * ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ))) := by
          calc (n : ℝ) * (keyRingDisjointProb (K n) (P n)) ^ (n - 1)
              ≤ Real.exp (Real.log (n : ℝ)) *
                  Real.exp (-(((n - 1 : ℕ) : ℝ) * ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ)))) := by
                rw [Real.exp_log hn_pos]
                exact mul_le_mul_of_nonneg_left hpow_le hn_pos.le
            _ = Real.exp (Real.log (n : ℝ) -
                  ((n - 1 : ℕ) : ℝ) * ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ))) := by
                rw [← Real.exp_add]; ring_nf
        refine hub.trans (hmul_le.trans (Real.exp_le_exp.mpr ?_))
        rw [sq_div_eq_log_add_keyDeviationSeq (by omega), Nat.cast_sub (by omega), Nat.cast_one]
        have h1n : (1 / 2 : ℝ) ≤ 1 - 1 / (n : ℝ) := by
          have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          have : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hn2R
          linarith
        have hrew : ((n : ℝ) - 1) * ((Real.log (n : ℝ) + keyDeviationSeq K P n) / (n : ℝ)) =
            Real.log (n : ℝ) - Real.log (n : ℝ) / (n : ℝ) +
              (1 - 1 / (n : ℝ)) * keyDeviationSeq K P n := by
          field_simp [hn_pos.ne']
        rw [hrew]
        nlinarith
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hcompl_zero
  simpa using hsub

private lemma tendsto_mul_keyRingDisjointProb_pow_atTop {K P : ℕ → ℕ}
    (hS : IsKeyScaling K P) (hα : Tendsto (keyDeviationSeq K P) atTop atBot)
    (hlin0 : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (P n : ℝ)) atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (keyRingDisjointProb (K n) (P n)) ^ (n - 1)) atTop atTop := by
  have hlog2_div : Tendsto (fun n : ℕ ↦ 6 * ((Real.log (n : ℝ)) ^ (2 : ℕ) / (n : ℝ)))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ (Real.log x) ^ (2 : ℕ) / x) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    simpa using (tendsto_const_nhds (x := (6 : ℝ))).mul (h1.comp tendsto_natCast_atTop_atTop)
  have hexp_top : Tendsto (fun n : ℕ ↦
      Real.exp (-keyDeviationSeq K P n - 6 * ((Real.log (n : ℝ)) ^ (2 : ℕ) / (n : ℝ))))
      atTop atTop := by
    refine Real.tendsto_exp_atTop.comp ?_
    have hneg_top : Tendsto (fun n : ℕ ↦ -keyDeviationSeq K P n) atTop atTop :=
      tendsto_neg_atBot_atTop.comp hα
    refine Filter.tendsto_atTop.mpr fun B ↦ ?_
    filter_upwards [hneg_top.eventually (eventually_ge_atTop (B + 1)),
      hlog2_div.eventually (Iio_mem_nhds zero_lt_one)] with n h1 h2
    linarith
  refine tendsto_atTop_mono' atTop ?_ hexp_top
  filter_upwards [eventually_ge_atTop 2, hα.eventually (eventually_le_atBot 0),
    hlin0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))] with n hn2 hα_le hKP_lt
  obtain ⟨hK1, hKP⟩ := hS n (by omega)
  have hP_pos : (0 : ℝ) < (P n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h3K : 3 * (K n : ℝ) < (P n : ℝ) := by
    have := (div_lt_iff₀ hP_pos).mp hKP_lt; linarith
  have hKnn : (0 : ℝ) ≤ (K n : ℝ) := Nat.cast_nonneg _
  have h2K : 2 * K n ≤ P n :=
    le_of_lt (by exact_mod_cast (show 2 * (K n : ℝ) < (P n : ℝ) by linarith))
  have hPK_pos : 0 < (P n : ℝ) - (K n : ℝ) := by linarith
  set x : ℝ := (K n : ℝ) / ((P n : ℝ) - (K n : ℝ))
  have hx_nn : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) hPK_pos.le
  have hx_half : x ≤ 1 / 2 := (div_le_iff₀ hPK_pos).mpr (by linarith)
  have hexp_1x : Real.exp (-x - 2 * x ^ (2 : ℕ)) ≤ 1 - x := by
    have hpoly : 1 ≤ (1 - x) * (1 + x + 2 * x ^ (2 : ℕ)) := by nlinarith
    have hexp := Real.add_one_le_exp (x + 2 * x ^ (2 : ℕ))
    have h1 : 1 ≤ (1 - x) * Real.exp (x + 2 * x ^ (2 : ℕ)) :=
      hpoly.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-x - 2 * x ^ (2 : ℕ))).le
    have hrew : (1 - x) * Real.exp (x + 2 * x ^ (2 : ℕ)) * Real.exp (-x - 2 * x ^ (2 : ℕ)) =
        1 - x := by rw [mul_assoc, ← Real.exp_add]; simp
    linarith
  have hq_ge : Real.exp (-(K n : ℝ) * x - 2 * (K n : ℝ) * x ^ (2 : ℕ)) ≤
      keyRingDisjointProb (K n) (P n) := by
    have hlo := (choose_sub_div_choose_bounds hK1 hK1 (by omega : K n + K n ≤ P n)).1
    rw [← keyRingDisjointProb_def] at hlo
    calc Real.exp (-(K n : ℝ) * x - 2 * (K n : ℝ) * x ^ (2 : ℕ))
        = (Real.exp (-x - 2 * x ^ (2 : ℕ))) ^ (K n) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ (1 - x) ^ (K n) := pow_le_pow_left₀ (Real.exp_pos _).le hexp_1x _
      _ ≤ keyRingDisjointProb (K n) (P n) := hlo
  have hM_ge : Real.exp (Real.log (n : ℝ) -
      ((n - 1 : ℕ) : ℝ) * ((K n : ℝ) * x + 2 * (K n : ℝ) * x ^ (2 : ℕ))) ≤
      (n : ℝ) * (keyRingDisjointProb (K n) (P n)) ^ (n - 1) := by
    calc Real.exp (Real.log (n : ℝ) -
          ((n - 1 : ℕ) : ℝ) * ((K n : ℝ) * x + 2 * (K n : ℝ) * x ^ (2 : ℕ)))
        = Real.exp (Real.log (n : ℝ)) *
            (Real.exp (-(K n : ℝ) * x - 2 * (K n : ℝ) * x ^ (2 : ℕ))) ^ (n - 1) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (Real.log (n : ℝ)) * (keyRingDisjointProb (K n) (P n)) ^ (n - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hq_ge _)
            (Real.exp_pos _).le
      _ = (n : ℝ) * (keyRingDisjointProb (K n) (P n)) ^ (n - 1) := by rw [Real.exp_log hn_pos]
  refine (Real.exp_le_exp.mpr ?_).trans hM_ge
  have hx_le : x ≤ (3 / 2 : ℝ) * ((K n : ℝ) / (P n : ℝ)) := by
    dsimp only [x]
    rw [div_le_iff₀ hPK_pos]
    have h23 : (2 / 3 : ℝ) * (P n : ℝ) ≤ (P n : ℝ) - (K n : ℝ) := by linarith
    have hm := mul_le_mul_of_nonneg_left h23
      (show 0 ≤ (3 / 2 : ℝ) * ((K n : ℝ) / (P n : ℝ)) by positivity)
    have hrew : (3 / 2 : ℝ) * ((K n : ℝ) / (P n : ℝ)) * ((2 / 3 : ℝ) * (P n : ℝ)) =
        (K n : ℝ) := by field_simp [hP_pos.ne']
    linarith
  have herr : ((n - 1 : ℕ) : ℝ) * ((K n : ℝ) * x + 2 * (K n : ℝ) * x ^ (2 : ℕ)) ≤
      (n : ℝ) * ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ)) +
        6 * ((Real.log (n : ℝ)) ^ (2 : ℕ) / (n : ℝ)) := by
    have hkx : (K n : ℝ) * x = (K n : ℝ) ^ (2 : ℕ) / (P n : ℝ) +
        (K n : ℝ) ^ (2 : ℕ) / (P n : ℝ) * x := by
      dsimp only [x]; field_simp [hP_pos.ne', hPK_pos.ne']; ring
    have hsq_le_log : (K n : ℝ) ^ (2 : ℕ) / (P n : ℝ) ≤ Real.log (n : ℝ) / (n : ℝ) := by
      rw [sq_div_eq_log_add_keyDeviationSeq (by omega)]
      exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
    have hkp_le_log : (K n : ℝ) / (P n : ℝ) ≤ Real.log (n : ℝ) / (n : ℝ) := by
      refine (div_le_div_of_nonneg_right ?_ hP_pos.le).trans hsq_le_log
      have : (1 : ℝ) ≤ (K n : ℝ) := by exact_mod_cast hK1
      nlinarith
    have hx_log : x ≤ (3 / 2 : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) :=
      hx_le.trans (mul_le_mul_of_nonneg_left hkp_le_log (by norm_num))
    have hterm1 : (K n : ℝ) * x + 2 * (K n : ℝ) * x ^ (2 : ℕ) ≤
        (K n : ℝ) ^ (2 : ℕ) / (P n : ℝ) +
          6 * ((Real.log (n : ℝ)) ^ (2 : ℕ) / (n : ℝ) ^ (2 : ℕ)) := by
      have hkx2 : 2 * (K n : ℝ) * x ^ (2 : ℕ) ≤
          (9 / 2 : ℝ) * ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ)) * x := by
        have h1 : 2 * (K n : ℝ) * x ≤ (3 : ℝ) * ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hx_le (show 0 ≤ 2 * (K n : ℝ) by positivity)
          linarith [show 2 * (K n : ℝ) * ((3 / 2 : ℝ) * ((K n : ℝ) / (P n : ℝ))) =
            3 * ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ)) by ring]
        have := mul_le_mul_of_nonneg_right h1 hx_nn
        nlinarith [mul_nonneg (show 0 ≤ (K n : ℝ) ^ (2 : ℕ) / (P n : ℝ) by positivity) hx_nn]
      have hprod_log : ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ)) * x ≤
          (3 / 2 : ℝ) * ((Real.log (n : ℝ)) ^ (2 : ℕ) / (n : ℝ) ^ (2 : ℕ)) := by
        have := mul_le_mul hsq_le_log hx_log hx_nn (div_nonneg (Real.log_nonneg
          (by exact_mod_cast (show 1 ≤ n by omega))) hn_pos.le)
        linarith [show (Real.log (n : ℝ) / (n : ℝ)) *
            ((3 / 2 : ℝ) * (Real.log (n : ℝ) / (n : ℝ))) =
            (3 / 2 : ℝ) * ((Real.log (n : ℝ)) ^ (2 : ℕ) / (n : ℝ) ^ (2 : ℕ)) by ring]
      nlinarith [show 0 ≤ (Real.log (n : ℝ)) ^ (2 : ℕ) / (n : ℝ) ^ (2 : ℕ) by positivity]
    have hsub_le_n : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    calc ((n - 1 : ℕ) : ℝ) * ((K n : ℝ) * x + 2 * (K n : ℝ) * x ^ (2 : ℕ))
        ≤ (n : ℝ) * ((K n : ℝ) * x + 2 * (K n : ℝ) * x ^ (2 : ℕ)) :=
          mul_le_mul_of_nonneg_right hsub_le_n (by positivity)
      _ ≤ (n : ℝ) * ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ) +
            6 * ((Real.log (n : ℝ)) ^ (2 : ℕ) / (n : ℝ) ^ (2 : ℕ))) :=
          mul_le_mul_of_nonneg_left hterm1 hn_pos.le
      _ = (n : ℝ) * ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ)) +
            6 * ((Real.log (n : ℝ)) ^ (2 : ℕ) / (n : ℝ)) := by field_simp [hn_pos.ne']
  rw [keyDeviationSeq_def]
  linarith

/-- **Zero-Law for the Absence of Isolated Vertices**: for any key-ring scaling `(K, P)` whose
deviation sequence satisfies `keyDeviationSeq K P → -∞`,
`(randomKeyGraphMeasure (Fin n) (Fin (P n)) (K n)).real {G | G.HasNoIsolatedVertices} → 0`. -/
theorem tendsto_randomKeyGraphMeasure_hasNoIsolatedVertices_zero {K P : ℕ → ℕ}
    (hS : IsKeyScaling K P) (hα : Tendsto (keyDeviationSeq K P) atTop atBot) :
    Tendsto (fun n : ℕ ↦
      (randomKeyGraphMeasure (Fin n) (Fin (P n)) (K n)).real
        {G : SimpleGraph (Fin n) | G.HasNoIsolatedVertices}) atTop (nhds 0) := by
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    have hreal : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact hreal.comp tendsto_natCast_atTop_atTop
  have hsq0 : Tendsto (fun n : ℕ ↦ (K n : ℝ) ^ (2 : ℕ) / (P n : ℝ)) atTop (nhds 0) := by
    refine squeeze_zero' (by filter_upwards with n; positivity) ?_ hlog_div
    filter_upwards [eventually_ge_atTop 1, hα.eventually (eventually_le_atBot 0)] with n hn1 hα_le
    rw [sq_div_eq_log_add_keyDeviationSeq hn1]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
  have hlin0 : Tendsto (fun n : ℕ ↦ (K n : ℝ) / (P n : ℝ)) atTop (nhds 0) := by
    refine squeeze_zero' (by filter_upwards with n; positivity) ?_ hsq0
    filter_upwards [eventually_ge_atTop 1] with n hn1
    obtain ⟨hK1, _⟩ := hS n hn1
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have : (1 : ℝ) ≤ (K n : ℝ) := by exact_mod_cast hK1
    nlinarith
  have hq1 : Tendsto (fun n : ℕ ↦ keyRingDisjointProb (K n) (P n)) atTop (nhds 1) :=
    (tendsto_keyRingDisjointProb_one_iff hS).mpr hsq0
  let M : ℕ → ℝ := fun n ↦ (n : ℝ) * (keyRingDisjointProb (K n) (P n)) ^ (n - 1)
  have hM_top : Tendsto M atTop atTop := tendsto_mul_keyRingDisjointProb_pow_atTop hS hα hlin0
  have hpz_one : Tendsto (fun n : ℕ ↦
      1 / (1 / M n + 1 / keyRingDisjointProb (K n) (P n))) atTop (nhds 1) := by
    have hinvM : Tendsto (fun n : ℕ ↦ 1 / M n) atTop (nhds 0) := by
      simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hM_top
    have hinvq : Tendsto (fun n : ℕ ↦ 1 / keyRingDisjointProb (K n) (P n)) atTop (nhds 1) := by
      simpa [one_div] using hq1.inv₀ one_ne_zero
    have hden : Tendsto (fun n : ℕ ↦ 1 / M n + 1 / keyRingDisjointProb (K n) (P n))
        atTop (nhds (0 + 1)) := hinvM.add hinvq
    rw [zero_add] at hden
    simpa [one_div] using hden.inv₀ one_ne_zero
  have hcompl_one : Tendsto (fun n : ℕ ↦
      1 - (randomKeyGraphMeasure (Fin n) (Fin (P n)) (K n)).real
        {G : SimpleGraph (Fin n) | G.HasNoIsolatedVertices}) atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hpz_one tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 2,
        hlin0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn2 hlt
      obtain ⟨hK1, hKP⟩ := hS n (by omega)
      have hP_pos : (0 : ℝ) < (P n : ℝ) := Nat.cast_pos.mpr (by omega)
      have h2K : 2 * K n ≤ P n := by
        have := (div_lt_iff₀ hP_pos).mp hlt
        exact le_of_lt (by exact_mod_cast (show 2 * (K n : ℝ) < (P n : ℝ) by linarith))
      have hlb := (one_sub_randomKeyGraphMeasure_real_hasNoIsolatedVertices_bounds
        (V := Fin n) (W := Fin (P n)) (by simpa using hn2) (by simpa using hKP)).2
        (by simpa using h2K)
      simpa [Fintype.card_fin, M] using hlb
    · filter_upwards with n
      linarith [(measureReal_nonneg : 0 ≤
        (randomKeyGraphMeasure (Fin n) (Fin (P n)) (K n)).real
          {G : SimpleGraph (Fin n) | G.HasNoIsolatedVertices})]
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hcompl_one
  simpa using hsub

/-- **Zero-Law for Connectivity in Random Key Graphs**: for any key-ring scaling `(K, P)` with
`keyDeviationSeq K P → -∞`,
`(randomKeyGraphMeasure (Fin n) (Fin (P n)) (K n)).real {G | G.Connected} → 0`. -/
theorem tendsto_randomKeyGraphMeasure_connected_zero {K P : ℕ → ℕ}
    (hS : IsKeyScaling K P) (hα : Tendsto (keyDeviationSeq K P) atTop atBot) :
    Tendsto (fun n : ℕ ↦
      (randomKeyGraphMeasure (Fin n) (Fin (P n)) (K n)).real
        {G : SimpleGraph (Fin n) | G.Connected}) atTop (nhds 0) := by
  refine squeeze_zero' (by filter_upwards with n; exact measureReal_nonneg) ?_
    (tendsto_randomKeyGraphMeasure_hasNoIsolatedVertices_zero hS hα)
  filter_upwards [eventually_ge_atTop 2] with n hn2
  exact randomKeyGraphMeasure_real_connected_le_hasNoIsolatedVertices
    (by simpa using hn2) (by simpa using (hS n (by omega)).2)

end ZeroOneLawIsolatedNodes

end SimpleGraph
