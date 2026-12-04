module

public import PaperLib.Combinatorics.GraphFactor.ParityFactor

import PaperLib.Combinatorics.GraphFactor.AmahashiBlowup
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Kano–Matsumura Characterization of the $k$-Strong Parity Property

This module establishes the Kano–Matsumura characterization of finite graphs with the
$k$-strong parity property via deleted-vertex component counts and vertex degrees.

First, we prove the necessity bound
$c(G - S) + k|S| \le \sum_{v \in S} d_G(v) + 1$
for every vertex subset $S \subseteq V(G)$ of any finite graph $G$ with the $k$-strong parity
property, without requiring $k$ to be even or $G$ to be connected. Next, for every even integer
$k \ge 2$, we reduce the existence of a $k$-strong parity subgraph for an even-cardinality set
$X \subseteq V(G)$ to the existence of a $(0, h)$-parity factor for the complementary capacity
$h(w) = d_G(w) - k + \mathbf{1}_{w \in X}$ and deduce sufficiency from the Amahashi blow-up
theorem (`SimpleGraph.hasZeroHParityFactor_of_forall_finset_oddHComponentsCard_le`). Finally, we
package the full characterization in $\mathbb{N}$ and $\mathbb{Z}$ for both `Finset` and `Set`
delimiters, extract nonempty violating sets for connected graphs failing the $k$-strong parity
property, and record nontrivial positive and negative witnesses.

## Main declarations

- `SimpleGraph.HasKStrongParityProperty.componentsCard_add_mul_card_le`,
  `SimpleGraph.HasKStrongParityProperty.componentsCard_add_mul_le`,
  `SimpleGraph.HasKStrongParityProperty.componentsCard_le_sum_degree_sub_mul_card_add_one`,
  `SimpleGraph.HasKStrongParityProperty.componentsCard_le_sum_degree_sub_mul_add_one`:
  necessity of the Kano–Matsumura inequality for any `k : ℕ` and any finite graph `G`.
- `SimpleGraph.le_degree_of_forall_componentsCard_le`,
  `SimpleGraph.kStrongParityCap`,
  `SimpleGraph.isKStrongParitySubgraph_sdiff_of_isZeroHParityFactor`,
  `SimpleGraph.even_sum_kStrongParityCap`,
  `SimpleGraph.oddHComponentsCard_modEq_sum`,
  `SimpleGraph.oddHComponentsCard_kStrongParityCap_le_sum`:
  minimum-degree consequence, complementary capacity $h(w) = d_G(w) - k + \mathbf{1}_{w \in X}$,
  parity congruence between $h$-odd components and $\sum_{v \in S} h(v)$, and reduction to
  $(0, h)$-parity factors.
- `SimpleGraph.hasKStrongParityProperty_of_forall_finset_componentsCard_add_mul_le`,
  `SimpleGraph.hasKStrongParityProperty_iff_forall_finset_componentsCard_add_mul_le`,
  `SimpleGraph.hasKStrongParityProperty_iff_forall_finset_componentsCard_le`,
  `SimpleGraph.hasKStrongParityProperty_iff_forall_componentsCard_le`:
  the Kano–Matsumura characterization of `SimpleGraph.HasKStrongParityProperty`.
- `SimpleGraph.exists_nonempty_finset_componentsCard_add_mul_ge_of_not_hasKStrongParityProperty`,
  `SimpleGraph.exists_nonempty_finset_componentsCard_ge_of_not_hasKStrongParityProperty`,
  `SimpleGraph.exists_nonempty_finset_componentsCard_ge_sub_mul_of_not_hasKStrongParityProperty`,
  `SimpleGraph.exists_nonempty_finset_componentsCard_ge_mul_of_not_hasKStrongParityProperty`:
  nonempty violating-subset extraction for connected graphs without the $k$-strong parity
  property.
- Concrete `[Nontrivial]` positive and negative witnesses on `Fin 6` and `Fin 4`.
-/

@[expose] public section

namespace SimpleGraph

section Helpers

variable {V : Type*}

private theorem deleteVerts_top_coe_adj {G : SimpleGraph V} {S : Set V}
    {a b : ((⊤ : G.Subgraph).deleteVerts S).verts} :
    ((⊤ : G.Subgraph).deleteVerts S).coe.Adj a b ↔ G.Adj a.1 b.1 := by
  change ((⊤ : G.Subgraph).deleteVerts S).Adj a.1 b.1 ↔ G.Adj a.1 b.1
  rw [Subgraph.deleteVerts_adj]
  exact ⟨fun ⟨_, _, _, _, hadj⟩ ↦ hadj,
    fun hadj ↦ ⟨Set.mem_univ _, a.2.2, Set.mem_univ _, b.2.2, hadj⟩⟩

private theorem degree_add_degree_sdiff_eq [Fintype V] {G F : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel F.Adj] [DecidableRel (G \ F).Adj]
    (hFG : F ≤ G) (v : V) : F.degree v + (G \ F).degree v = G.degree v := by
  classical
  have hsub : F.neighborFinset v ⊆ G.neighborFinset v := fun w hw ↦
    (G.mem_neighborFinset v w).mpr (hFG ((F.mem_neighborFinset v w).mp hw))
  rw [← G.card_neighborFinset_eq_degree, ← F.card_neighborFinset_eq_degree,
    ← (G \ F).card_neighborFinset_eq_degree, neighborFinset_sdiff, add_comm]
  exact Finset.card_sdiff_add_card_eq_card hsub

private noncomputable def compVerts [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (C : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent) : Finset V := by
  classical exact C.supp.toFinset.image Subtype.val

private theorem mem_compVerts_iff [Fintype V] {G : SimpleGraph V} {S : Finset V}
    {C : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent} {v : V} :
    v ∈ compVerts G S C ↔
      ∃ h : v ∈ ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts, ⟨v, h⟩ ∈ C.supp := by
  classical
  unfold compVerts
  simp only [Finset.mem_image, Set.mem_toFinset]
  constructor
  · rintro ⟨⟨u, hu⟩, hmem, rfl⟩; exact ⟨hu, hmem⟩
  · rintro ⟨hv, hmem⟩; exact ⟨⟨v, hv⟩, hmem, rfl⟩

private theorem notMem_of_mem_compVerts [Fintype V] {G : SimpleGraph V} {S : Finset V}
    {C : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent} {v : V}
    (hv : v ∈ compVerts G S C) : v ∉ S := by
  obtain ⟨h, -⟩ := mem_compVerts_iff.mp hv
  exact h.2

private theorem compVerts_nonempty [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (C : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent) :
    (compVerts G S C).Nonempty := by
  obtain ⟨u, hu⟩ := C.nonempty_supp
  exact ⟨u.1, mem_compVerts_iff.mpr ⟨u.2, hu⟩⟩

private theorem eq_of_mem_compVerts [Fintype V] {G : SimpleGraph V} {S : Finset V}
    {C₁ C₂ : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent} {v : V}
    (h₁ : v ∈ compVerts G S C₁) (h₂ : v ∈ compVerts G S C₂) : C₁ = C₂ := by
  obtain ⟨hv₁, hmem₁⟩ := mem_compVerts_iff.mp h₁
  obtain ⟨hv₂, hmem₂⟩ := mem_compVerts_iff.mp h₂
  exact ConnectedComponent.eq_of_common_vertex hmem₁ hmem₂

private theorem disjoint_compVerts [Fintype V] {G : SimpleGraph V} {S : Finset V}
    {C₁ C₂ : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent}
    (hne : C₁ ≠ C₂) : Disjoint (compVerts G S C₁) (compVerts G S C₂) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (eq_of_mem_compVerts h₁ h₂)

private theorem biUnion_compVerts_eq_compl [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V)
    [Fintype ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent] :
    (Finset.univ.biUnion (compVerts G S)) = Sᶜ := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_compl]
  constructor
  · rintro ⟨C, hvC⟩; exact notMem_of_mem_compVerts hvC
  · intro hvS
    let u : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts := ⟨v, ⟨Set.mem_univ v, hvS⟩⟩
    exact ⟨((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.connectedComponentMk u,
      mem_compVerts_iff.mpr ⟨u.2, (ConnectedComponent.mem_supp_iff _ u).mpr rfl⟩⟩

private theorem mem_compVerts_of_adj [Fintype V] {G : SimpleGraph V} {S : Finset V}
    {C : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent} {u w : V}
    (hu : u ∈ compVerts G S C) (hadj : G.Adj u w) (hw : w ∉ S) : w ∈ compVerts G S C := by
  obtain ⟨huV, huC⟩ := mem_compVerts_iff.mp hu
  have hwV : w ∈ ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts := ⟨Set.mem_univ w, hw⟩
  refine mem_compVerts_iff.mpr ⟨hwV, ?_⟩
  rw [ConnectedComponent.mem_supp_iff] at huC ⊢
  have hcoe : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.Adj ⟨u, huV⟩ ⟨w, hwV⟩ :=
    deleteVerts_top_coe_adj.mpr hadj
  exact (ConnectedComponent.sound hcoe.reachable).symm.trans huC

private theorem compHSum_eq_sum_compVerts [Fintype V] (G : SimpleGraph V) (h : V → ℕ)
    (S : Finset V) (C : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent) :
    G.compHSum h C = ∑ w ∈ compVerts G S C, h w := by
  classical
  rw [G.compHSum_eq_sum h C]
  unfold compVerts
  rw [Finset.sum_image (fun _ _ _ _ heq ↦ Subtype.ext heq)]

private theorem sum_compHSum_add_sum_eq_sum [Fintype V] (G : SimpleGraph V) (h : V → ℕ)
    (S : Finset V)
    [Fintype ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent] :
    (∑ C : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent, G.compHSum h C) +
      (∑ v ∈ S, h v) = ∑ w : V, h w := by
  classical
  have hsum_compl :
      (∑ C : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent, G.compHSum h C) =
        ∑ w ∈ Sᶜ, h w := by
    rw [← biUnion_compVerts_eq_compl G S,
      Finset.sum_biUnion (fun C₁ _ C₂ _ hne ↦ disjoint_compVerts hne)]
    exact Finset.sum_congr rfl fun C _ ↦ compHSum_eq_sum_compVerts G h S C
  rw [hsum_compl]
  exact Finset.sum_compl_add_sum S h

private theorem even_sum_inter_compVerts_card [Fintype V] [DecidableEq V] {J : SimpleGraph V}
    [DecidableRel J.Adj] (A : Finset V) :
    Even (∑ u ∈ A, (J.neighborFinset u ∩ A).card) := by
  classical
  let H : SimpleGraph (A : Set V) := J.induce (A : Set V)
  have hdeg : ∀ u : (A : Set V), H.degree u = (J.neighborFinset u.1 ∩ A).card := fun u ↦ by
    rw [← H.card_neighborFinset_eq_degree]
    have himg : (H.neighborFinset u).image Subtype.val = J.neighborFinset u.1 ∩ A := by
      ext w
      simp only [Finset.mem_image, mem_neighborFinset, Finset.mem_inter, Subtype.exists]
      constructor
      · rintro ⟨w', hw'A, hadj, rfl⟩; exact ⟨hadj, hw'A⟩
      · rintro ⟨hadj, hwA⟩; exact ⟨w, hwA, hadj, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
  have hsum : (∑ u ∈ A, (J.neighborFinset u ∩ A).card) = ∑ u : (A : Set V), H.degree u := by
    rw [← Finset.sum_coe_sort A fun u ↦ (J.neighborFinset u ∩ A).card]
    exact Fintype.sum_equiv (Equiv.refl _) _ _ fun u ↦ (hdeg u).symm
  rw [hsum, H.sum_degrees_eq_twice_card_edges]
  exact even_two_mul _

private theorem sum_degree_compVerts_eq_add_cross [Fintype V] [DecidableEq V]
    {G J : SimpleGraph V} [DecidableRel J.Adj] (hJG : J ≤ G) (S : Finset V)
    (C : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent) :
    (∑ u ∈ compVerts G S C, J.degree u) =
      (∑ u ∈ compVerts G S C, (J.neighborFinset u ∩ compVerts G S C).card) +
        (∑ u ∈ compVerts G S C, (J.neighborFinset u ∩ S).card) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hdisj : Disjoint (J.neighborFinset u ∩ compVerts G S C) (J.neighborFinset u ∩ S) :=
    Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦
      notMem_of_mem_compVerts (Finset.mem_inter.mp hw₁).2 (Finset.mem_inter.mp hw₂).2
  have hunion :
      (J.neighborFinset u ∩ compVerts G S C) ∪ (J.neighborFinset u ∩ S) = J.neighborFinset u := by
    ext w
    simp only [Finset.mem_union, Finset.mem_inter, mem_neighborFinset]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hadj
      by_cases hw : w ∈ S
      · exact Or.inr ⟨hadj, hw⟩
      · exact Or.inl ⟨hadj, mem_compVerts_of_adj hu (hJG hadj) hw⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, J.card_neighborFinset_eq_degree]

private theorem sum_cross_le_sum_degree [Fintype V] [DecidableEq V] (G J : SimpleGraph V)
    [DecidableRel J.Adj] (S : Finset V)
    [Fintype ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent] :
    (∑ C : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent,
        ∑ u ∈ compVerts G S C, (J.neighborFinset u ∩ S).card) ≤ ∑ v ∈ S, J.degree v := by
  have hbi :
      (∑ C : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent,
          ∑ u ∈ compVerts G S C, (J.neighborFinset u ∩ S).card) =
        ∑ u ∈ Sᶜ, (J.neighborFinset u ∩ S).card := by
    rw [← biUnion_compVerts_eq_compl G S,
      Finset.sum_biUnion (fun C₁ _ C₂ _ hne ↦ disjoint_compVerts hne)]
  have hcard : ∀ u : V, (J.neighborFinset u ∩ S).card = ∑ v ∈ S, if J.Adj u v then 1 else 0 :=
    fun u ↦ by
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext v
      simp [Finset.mem_inter, Finset.mem_filter, mem_neighborFinset, and_comm]
  have hswap :
      (∑ u ∈ Sᶜ, (J.neighborFinset u ∩ S).card) = ∑ v ∈ S, (J.neighborFinset v ∩ Sᶜ).card := by
    simp_rw [hcard]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext u
    simp [Finset.mem_inter, Finset.mem_filter, mem_neighborFinset, J.adj_comm, and_comm]
  rw [hbi, hswap]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  rw [← J.card_neighborFinset_eq_degree]
  exact Finset.card_le_card Finset.inter_subset_left

private theorem odd_iff_odd_of_add_eq_even {a b c : ℕ} (h : a + b = c) (hc : Even c) :
    Odd a ↔ Odd b := by
  obtain ⟨r, hr⟩ := hc
  constructor <;> rintro ⟨m, hm⟩
  · exact ⟨r - m - 1, by omega⟩
  · exact ⟨r - m - 1, by omega⟩

private theorem modEq_two_of_odd_iff_odd {a b : ℕ} (h : Odd a ↔ Odd b) : a ≡ b [MOD 2] := by
  rw [Nat.odd_iff, Nat.odd_iff] at h
  rw [Nat.ModEq]
  omega

end Helpers

section Necessity

variable {V : Type*}

/-- **Necessity of the Kano–Matsumura condition** (generalized without assuming `Even k` or
`G.Connected`): if a finite graph `G` has the `k`-strong parity property, then every vertex finset
`S` satisfies `G.componentsCard S + k * S.card ≤ (∑ v ∈ S, G.degree v) + 1`. -/
theorem HasKStrongParityProperty.componentsCard_add_mul_card_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hG : G.HasKStrongParityProperty k) (S : Finset V) :
    G.componentsCard (S : Set V) + k * S.card ≤ (∑ v ∈ S, G.degree v) + 1 := by
  classical
  let GS := ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe
  have : Finite GS.ConnectedComponent := Finite.of_surjective _ Quot.mk_surjective
  have : Fintype GS.ConnectedComponent := Fintype.ofFinite _
  let rep : GS.ConnectedComponent → V := fun C ↦ (compVerts_nonempty G S C).choose
  have hrep_mem : ∀ C, rep C ∈ compVerts G S C := fun C ↦ (compVerts_nonempty G S C).choose_spec
  have hrep_inj : Function.Injective rep := fun C₁ C₂ heq ↦
    eq_of_mem_compVerts (hrep_mem C₁) (heq ▸ hrep_mem C₂)
  let compEven : Finset GS.ConnectedComponent :=
    Finset.univ.filter fun C ↦ Even (∑ w ∈ compVerts G S C, G.degree w)
  have hpick : ∃ T : Finset GS.ConnectedComponent,
      Even T.card ∧ ∃ A : Finset GS.ConnectedComponent,
        (Finset.univ : Finset GS.ConnectedComponent).card ≤ A.card + 1 ∧
          ∀ C ∈ A, C ∈ T ↔ Even (∑ w ∈ compVerts G S C, G.degree w) := by
    by_cases hev : Even compEven.card
    · exact ⟨compEven, hev, Finset.univ, Nat.le_succ _,
        fun C _ ↦ by simp [compEven]⟩
    · have hne : compEven.Nonempty := by
        refine Finset.nonempty_iff_ne_empty.mpr fun hempty ↦ hev ?_
        rw [hempty]; exact ⟨0, rfl⟩
      obtain ⟨C₀, hC₀⟩ := hne
      have hcard_erase : (compEven.erase C₀).card + 1 = compEven.card :=
        Finset.card_erase_add_one hC₀
      have hev' : Even (compEven.erase C₀).card := by
        obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hev
        exact ⟨m, by omega⟩
      refine ⟨compEven.erase C₀, hev', Finset.univ.erase C₀, ?_, fun C hC ↦ ?_⟩
      · rw [Finset.card_erase_add_one (Finset.mem_univ C₀)]
      · have hneC : C ≠ C₀ := (Finset.mem_erase.mp hC).1
        simp [compEven, hneC]
  obtain ⟨T, hTeven, A, hAcard, hAiff⟩ := hpick
  let X : Finset V := T.image rep
  have hXeven : Even X.card := by
    rw [Finset.card_image_of_injective T hrep_inj]; exact hTeven
  obtain ⟨F, hF⟩ := (hasKStrongParityProperty_iff_forall_finset.mp hG) X hXeven
  have hFdeg := isKStrongParitySubgraph_iff_degree.mp hF
  let J : SimpleGraph V := G \ F
  have hJG : J ≤ G := sdiff_le
  have hdeg_split : ∀ w, F.degree w + J.degree w = G.degree w := fun w ↦
    degree_add_degree_sdiff_eq hF.le w
  have hrep_iff_mem : ∀ C w, w ∈ compVerts G S C → (w ∈ X ↔ C ∈ T ∧ w = rep C) := by
    intro C w hw
    simp only [X, Finset.mem_image]
    constructor
    · rintro ⟨C', hC'T, rfl⟩
      have hEq : C' = C := eq_of_mem_compVerts (hrep_mem C') hw
      exact ⟨hEq ▸ hC'T, hEq ▸ rfl⟩
    · rintro ⟨hCT, rfl⟩
      exact ⟨C, hCT, rfl⟩
  have hFsum_odd : ∀ C, Odd (∑ w ∈ compVerts G S C, F.degree w) ↔ C ∈ T := by
    intro C
    have hfilt : (compVerts G S C).filter (fun w ↦ Odd (F.degree w)) =
        if C ∈ T then {rep C} else ∅ := by
      ext w
      split_ifs with hCT
      · simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hwC, hodd⟩
          have hwX : w ∈ X := by
            by_contra hnotX
            have h0 := (hFdeg.2.2 w (by simpa using hnotX)).2
            rw [Nat.ModEq, Nat.zero_mod] at h0
            rw [Nat.odd_iff] at hodd
            omega
          exact ((hrep_iff_mem C w hwC).mp hwX).2
        · rintro rfl
          refine ⟨hrep_mem C, ?_⟩
          have h1 := hFdeg.2.1 (rep C) (Finset.mem_coe.mpr (Finset.mem_image_of_mem rep hCT))
          rw [Nat.ModEq] at h1
          exact Nat.odd_iff.mpr (by omega)
      · simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hwC hodd
        have hnotX : w ∉ X := fun hwX ↦ hCT ((hrep_iff_mem C w hwC).mp hwX).1
        have h0 := (hFdeg.2.2 w (by simpa using hnotX)).2
        rw [Nat.ModEq, Nat.zero_mod] at h0
        rw [Nat.odd_iff] at hodd
        omega
    rw [Finset.odd_sum_iff_odd_card_odd, hfilt]
    split_ifs with hCT <;> simp [hCT]
  have hcross_pos : ∀ C ∈ A, 1 ≤ ∑ u ∈ compVerts G S C, (J.neighborFinset u ∩ S).card := by
    intro C hCA
    have hsum_eq :
        (∑ w ∈ compVerts G S C, F.degree w) + (∑ w ∈ compVerts G S C, J.degree w) =
          ∑ w ∈ compVerts G S C, G.degree w := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun w _ ↦ hdeg_split w
    have hJodd : Odd (∑ w ∈ compVerts G S C, J.degree w) := by
      have hGiff : Odd (∑ w ∈ compVerts G S C, F.degree w) ↔
          Even (∑ w ∈ compVerts G S C, G.degree w) :=
        (hFsum_odd C).trans (hAiff C hCA)
      by_cases hGev : Even (∑ w ∈ compVerts G S C, G.degree w)
      · obtain ⟨a, ha⟩ := hGiff.mpr hGev
        obtain ⟨b, hb⟩ := hGev
        exact ⟨b - a - 1, by omega⟩
      · have hFev : Even (∑ w ∈ compVerts G S C, F.degree w) :=
          Nat.not_odd_iff_even.mp (mt hGiff.mp hGev)
        obtain ⟨a, ha⟩ := hFev
        obtain ⟨b, hb⟩ := Nat.not_even_iff_odd.mp hGev
        exact ⟨b - a, by omega⟩
    have hdecomp := sum_degree_compVerts_eq_add_cross hJG S C
    have hint_ev := even_sum_inter_compVerts_card (J := J) (compVerts G S C)
    obtain ⟨a, ha⟩ := hint_ev
    obtain ⟨b, hb⟩ := hJodd
    omega
  have hcomp_bound : G.componentsCard (S : Set V) ≤ (∑ v ∈ S, J.degree v) + 1 := by
    have hcard_comp :
        G.componentsCard (S : Set V) = (Finset.univ : Finset GS.ConnectedComponent).card := by
      rw [componentsCard_eq_natCard_deleteVerts, Nat.card_eq_fintype_card, Finset.card_univ]
    have hA_le_cross :
        A.card ≤ ∑ C : GS.ConnectedComponent,
          ∑ u ∈ compVerts G S C, (J.neighborFinset u ∩ S).card := by
      calc
        A.card = ∑ _C ∈ A, 1 := by simp
        _ ≤ ∑ C ∈ A, ∑ u ∈ compVerts G S C, (J.neighborFinset u ∩ S).card :=
          Finset.sum_le_sum hcross_pos
        _ ≤ ∑ C ∈ (Finset.univ : Finset GS.ConnectedComponent),
              ∑ u ∈ compVerts G S C, (J.neighborFinset u ∩ S).card :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have hA_le_deg : A.card ≤ ∑ v ∈ S, J.degree v :=
      hA_le_cross.trans (sum_cross_le_sum_degree G J S)
    omega
  have hS_F_ge : k * S.card ≤ ∑ v ∈ S, F.degree v := by
    calc
      k * S.card = ∑ _v ∈ S, k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ S, F.degree v := Finset.sum_le_sum fun v hv ↦ by
        have hvnotX : v ∉ (X : Set V) := by
          simp only [X, Finset.coe_image, Set.mem_image, Finset.mem_coe, not_exists, not_and]
          intro C _ hrep
          exact notMem_of_mem_compVerts (hrep ▸ hrep_mem C) hv
        exact (hFdeg.2.2 v hvnotX).1
  have hS_split : (∑ v ∈ S, F.degree v) + (∑ v ∈ S, J.degree v) = ∑ v ∈ S, G.degree v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ hdeg_split v
  omega

/-- Set-level form of the Kano–Matsumura necessity inequality in `ℕ`. -/
theorem HasKStrongParityProperty.componentsCard_add_mul_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hG : G.HasKStrongParityProperty k) (S : Set V) :
    G.componentsCard S + k * S.ncard ≤ (∑ v ∈ (Set.toFinite S).toFinset, G.degree v) + 1 := by
  have hfin := Set.toFinite S
  have hcoe : (hfin.toFinset : Set V) = S := Set.Finite.coe_toFinset hfin
  have hcard : S.ncard = hfin.toFinset.card := Set.ncard_eq_toFinset_card S hfin
  simpa [hcoe, hcard] using hG.componentsCard_add_mul_card_le hfin.toFinset

/-- Integer-valued form of the Kano–Matsumura necessity inequality for `S : Finset V`. -/
theorem HasKStrongParityProperty.componentsCard_le_sum_degree_sub_mul_card_add_one [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hG : G.HasKStrongParityProperty k)
    (S : Finset V) :
    (G.componentsCard (S : Set V) : ℤ) ≤
      (∑ v ∈ S, (G.degree v : ℤ)) - (k : ℤ) * (S.card : ℤ) + 1 := by
  have h := hG.componentsCard_add_mul_card_le S
  have hcast : ((∑ v ∈ S, G.degree v : ℕ) : ℤ) = ∑ v ∈ S, (G.degree v : ℤ) := Nat.cast_sum _ _
  omega

/-- Integer-valued form of the Kano–Matsumura necessity inequality for `S : Set V`. -/
theorem HasKStrongParityProperty.componentsCard_le_sum_degree_sub_mul_add_one [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hG : G.HasKStrongParityProperty k)
    (S : Set V) :
    (G.componentsCard S : ℤ) ≤
      (∑ v ∈ (Set.toFinite S).toFinset, (G.degree v : ℤ)) - (k : ℤ) * (S.ncard : ℤ) + 1 := by
  have h := hG.componentsCard_add_mul_le S
  have hcast : ((∑ v ∈ (Set.toFinite S).toFinset, G.degree v : ℕ) : ℤ) =
      ∑ v ∈ (Set.toFinite S).toFinset, (G.degree v : ℤ) := Nat.cast_sum _ _
  omega

end Necessity

section Reduction

variable {V : Type*}

/-- If `k ≥ 2` and a finite graph `G` satisfies the Kano–Matsumura inequality for every vertex
finset, then every vertex of `G` has degree at least `k`. -/
theorem le_degree_of_forall_componentsCard_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk2 : 2 ≤ k)
    (hcond : ∀ S : Finset V,
      G.componentsCard (S : Set V) + k * S.card ≤ (∑ v ∈ S, G.degree v) + 1)
    (v : V) : k ≤ G.degree v := by
  have hsing := hcond {v}
  simp only [Finset.coe_singleton, Finset.card_singleton, mul_one, Finset.sum_singleton] at hsing
  by_cases hv : ({v} : Set V) = Set.univ
  · have hdeg0 : G.degree v = 0 := by
      rw [G.degree_eq_zero]
      intro w hadj
      have hw : w ∈ ({v} : Set V) := hv ▸ Set.mem_univ w
      exact G.ne_of_adj hadj (Set.mem_singleton_iff.mp hw).symm
    rw [hv, G.componentsCard_univ, hdeg0] at hsing
    omega
  · have hpos : 0 < G.componentsCard ({v} : Set V) := componentsCard_pos_of_ne_univ hv
    omega

/-- The complementary capacity `h(w) = d_G(w) - k + 1_{w ∈ X}` reducing `k`-strong parity
subgraphs for `X` to `(0, h)`-parity factors of `G`. -/
noncomputable def kStrongParityCap [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (X : Finset V) (w : V) : ℕ := by
  classical exact G.degree w - k + if w ∈ X then 1 else 0

theorem kStrongParityCap_eq_ite [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (X : Finset V) (w : V) :
    G.kStrongParityCap k X w = G.degree w - k + if w ∈ X then 1 else 0 := by
  classical
  unfold kStrongParityCap
  split_ifs <;> rfl

@[simp, grind =]
theorem kStrongParityCap_of_mem [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) {X : Finset V} {w : V} (hw : w ∈ X) :
    G.kStrongParityCap k X w = G.degree w - k + 1 := by
  classical
  rw [kStrongParityCap_eq_ite]
  simp [hw]

@[simp, grind =]
theorem kStrongParityCap_of_notMem [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) {X : Finset V} {w : V} (hw : w ∉ X) :
    G.kStrongParityCap k X w = G.degree w - k := by
  classical
  rw [kStrongParityCap_eq_ite]
  simp [hw]

/-- For every vertex `w`, `G.degree w - k ≤ G.kStrongParityCap k X w`. -/
theorem sub_le_kStrongParityCap [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (X : Finset V) (w : V) : G.degree w - k ≤ G.kStrongParityCap k X w := by
  by_cases hw : w ∈ X
  · rw [kStrongParityCap_of_mem G k hw]; omega
  · rw [kStrongParityCap_of_notMem G k hw]

/-- Complementing a `(0, G.kStrongParityCap k X)`-parity factor `J` of `G` yields a `k`-strong
parity subgraph `G \ J` for `X` whenever `k` is even and every vertex of `G` has degree at least
`k`. -/
theorem isKStrongParitySubgraph_sdiff_of_isZeroHParityFactor [Fintype V] {G J : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {X : Finset V} (hk : Even k) (hdeg : ∀ w, k ≤ G.degree w)
    (hJ : J.IsZeroHParityFactor (G.kStrongParityCap k X) G) :
    (G \ J).IsKStrongParitySubgraph k (X : Set V) G := by
  classical
  have hJdeg := isZeroHParityFactor_iff_degree.mp hJ
  rw [isKStrongParitySubgraph_iff_degree]
  refine ⟨sdiff_le, fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · have huX : u ∈ X := Finset.mem_coe.mp hu
    have hsplit : J.degree u + (G \ J).degree u = G.degree u :=
      degree_add_degree_sdiff_eq hJ.le u
    have hmod := (hJdeg.2 u).2
    rw [kStrongParityCap_of_mem G k huX, Nat.ModEq] at hmod
    have hdk : k ≤ G.degree u := hdeg u
    obtain ⟨r, rfl⟩ := hk
    rw [Nat.ModEq]
    omega
  · have hvX : v ∉ X := fun hv' ↦ hv (Finset.mem_coe.mpr hv')
    have hsplit : J.degree v + (G \ J).degree v = G.degree v :=
      degree_add_degree_sdiff_eq hJ.le v
    have ⟨hle, hmod⟩ := hJdeg.2 v
    rw [kStrongParityCap_of_notMem G k hvX] at hle hmod
    rw [Nat.ModEq] at hmod
    have hdk : k ≤ G.degree v := hdeg v
    obtain ⟨r, rfl⟩ := hk
    refine ⟨by omega, ?_⟩
    rw [Nat.ModEq, Nat.zero_mod]
    omega

/-- When `k` and `X.card` are even and every vertex of `G` has degree at least `k`, the total sum
of the complementary capacities `G.kStrongParityCap k X` is even. -/
theorem even_sum_kStrongParityCap [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} {X : Finset V} (hk : Even k) (hX : Even X.card) (hdeg : ∀ w, k ≤ G.degree w) :
    Even (∑ w : V, G.kStrongParityCap k X w) := by
  classical
  have hpt : ∀ w : V, G.kStrongParityCap k X w + k = G.degree w + if w ∈ X then 1 else 0 := by
    intro w
    rw [kStrongParityCap_eq_ite]
    have hdk : k ≤ G.degree w := hdeg w
    omega
  have hsum :
      (∑ w : V, G.kStrongParityCap k X w) + Fintype.card V * k =
        (∑ w : V, G.degree w) + X.card := by
    have h1 : (∑ w : V, (G.kStrongParityCap k X w + k)) =
        (∑ w : V, (G.degree w + if w ∈ X then 1 else 0)) :=
      Finset.sum_congr rfl fun w _ ↦ hpt w
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, Finset.sum_boole, Nat.cast_id] at h1
    simpa using h1
  have hhand : ∑ w : V, G.degree w = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  obtain ⟨r, hr⟩ := hk
  obtain ⟨m, hm⟩ := hX
  refine ⟨G.edgeFinset.card + m - Fintype.card V * r, ?_⟩
  have hmul : Fintype.card V * k = 2 * (Fintype.card V * r) := by rw [hr]; ring
  omega

/-- Parity congruence between the number of `h`-odd components of `G - S` and `∑ v ∈ S, h v`
whenever the total vertex weight `∑ w, h w` is even. -/
theorem oddHComponentsCard_modEq_sum [Fintype V] (G : SimpleGraph V) {h : V → ℕ}
    (heven : Even (∑ w : V, h w)) (S : Finset V) :
    G.oddHComponentsCard h (S : Set V) ≡ ∑ v ∈ S, h v [MOD 2] := by
  classical
  let GS := ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe
  have : Finite GS.ConnectedComponent := Finite.of_surjective _ Quot.mk_surjective
  have : Fintype GS.ConnectedComponent := Fintype.ofFinite _
  have hsum_eq := sum_compHSum_add_sum_eq_sum G h S
  have hodd_sum : Odd (∑ C : GS.ConnectedComponent, G.compHSum h C) ↔ Odd (∑ v ∈ S, h v) :=
    odd_iff_odd_of_add_eq_even hsum_eq heven
  have hcard_eq :
      (Finset.univ.filter fun C : GS.ConnectedComponent ↦ Odd (G.compHSum h C)).card =
        G.oddHComponentsCard h (S : Set V) := by
    rw [G.oddHComponentsCard_def h (S : Set V), Set.ncard_eq_toFinset_card']
    congr 1
    ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset]
    exact (G.mem_oddHComponents_iff h (S : Set V) C).symm
  have hodd_card : Odd (G.oddHComponentsCard h (S : Set V)) ↔ Odd (∑ v ∈ S, h v) := by
    rw [← hcard_eq, ← Finset.odd_sum_iff_odd_card_odd]
    exact hodd_sum
  exact modEq_two_of_odd_iff_odd hodd_card

/-- Under the Kano–Matsumura inequality with `k ≥ 2` even and `X.card` even, the complementary
capacity `G.kStrongParityCap k X` satisfies the `(0, h)`-parity factor condition
`G.oddHComponentsCard h S ≤ ∑ v ∈ S, h v` for every vertex finset `S`. -/
theorem oddHComponentsCard_kStrongParityCap_le_sum [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {X : Finset V} (hk : Even k) (hk2 : 2 ≤ k) (hX : Even X.card)
    (hcond : ∀ S : Finset V,
      G.componentsCard (S : Set V) + k * S.card ≤ (∑ v ∈ S, G.degree v) + 1)
    (S : Finset V) :
    G.oddHComponentsCard (G.kStrongParityCap k X) (S : Set V) ≤
      ∑ v ∈ S, G.kStrongParityCap k X v := by
  have hdeg : ∀ w, k ≤ G.degree w := le_degree_of_forall_componentsCard_le hk2 hcond
  have heven := even_sum_kStrongParityCap hk hX hdeg
  have hmod := oddHComponentsCard_modEq_sum G heven S
  have hdeg_le : ∑ v ∈ S, G.degree v ≤ (∑ v ∈ S, G.kStrongParityCap k X v) + k * S.card := by
    calc
      ∑ v ∈ S, G.degree v ≤ ∑ v ∈ S, (G.kStrongParityCap k X v + k) :=
        Finset.sum_le_sum fun v _ ↦ by
          have h1 := sub_le_kStrongParityCap G k X v
          have h2 := hdeg v
          omega
      _ = (∑ v ∈ S, G.kStrongParityCap k X v) + k * S.card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
  have hodd_le := G.oddHComponentsCard_le_componentsCard (G.kStrongParityCap k X) (S : Set V)
  have hS := hcond S
  rw [Nat.ModEq] at hmod
  omega

end Reduction

section Characterization

variable {V : Type*}

/-- **Sufficiency of the Kano–Matsumura condition**: if `k ≥ 2` is even and a finite graph `G`
satisfies `G.componentsCard S + k * S.card ≤ (∑ v ∈ S, G.degree v) + 1` for every vertex finset
`S`, then `G` has the `k`-strong parity property. -/
theorem hasKStrongParityProperty_of_forall_finset_componentsCard_add_mul_le [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k)
    (hcond : ∀ S : Finset V,
      G.componentsCard (S : Set V) + k * S.card ≤ (∑ v ∈ S, G.degree v) + 1) :
    G.HasKStrongParityProperty k := by
  rw [hasKStrongParityProperty_iff_forall_finset]
  intro X hX
  obtain ⟨J, hJ⟩ := hasZeroHParityFactor_of_forall_finset_oddHComponentsCard_le
    (oddHComponentsCard_kStrongParityCap_le_sum hk hk2 hX hcond)
  exact ⟨G \ J, isKStrongParitySubgraph_sdiff_of_isZeroHParityFactor hk
    (le_degree_of_forall_componentsCard_le hk2 hcond) hJ⟩

/-- **Kano–Matsumura characterization** (`Finset` form in `ℕ`): for an even integer `k ≥ 2`, a
finite graph `G` has the `k`-strong parity property if and only if
`G.componentsCard S + k * S.card ≤ (∑ v ∈ S, G.degree v) + 1` for every `S : Finset V`. -/
theorem hasKStrongParityProperty_iff_forall_finset_componentsCard_add_mul_le [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k) :
    G.HasKStrongParityProperty k ↔
      ∀ S : Finset V,
        G.componentsCard (S : Set V) + k * S.card ≤ (∑ v ∈ S, G.degree v) + 1 :=
  ⟨fun hG S ↦ hG.componentsCard_add_mul_card_le S,
    hasKStrongParityProperty_of_forall_finset_componentsCard_add_mul_le hk hk2⟩

/-- **Kano–Matsumura characterization** (`Finset` form in `ℤ`): for an even integer `k ≥ 2`, a
finite graph `G` has the `k`-strong parity property if and only if
`G.componentsCard S ≤ (∑ v ∈ S, G.degree v) - k * S.card + 1` in `ℤ` for every `S : Finset V`. -/
theorem hasKStrongParityProperty_iff_forall_finset_componentsCard_le [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k) :
    G.HasKStrongParityProperty k ↔
      ∀ S : Finset V,
        (G.componentsCard (S : Set V) : ℤ) ≤
          (∑ v ∈ S, (G.degree v : ℤ)) - (k : ℤ) * (S.card : ℤ) + 1 := by
  rw [hasKStrongParityProperty_iff_forall_finset_componentsCard_add_mul_le hk hk2]
  refine forall_congr' fun S ↦ ?_
  have hcast : ((∑ v ∈ S, G.degree v : ℕ) : ℤ) = ∑ v ∈ S, (G.degree v : ℤ) := Nat.cast_sum _ _
  omega

/-- **Kano–Matsumura characterization** (`Set` form in `ℤ`): for an even integer `k ≥ 2`, a finite
graph `G` has the `k`-strong parity property if and only if
`G.componentsCard S ≤ (∑ v ∈ S, G.degree v) - k * S.ncard + 1` in `ℤ` for every `S : Set V`. -/
theorem hasKStrongParityProperty_iff_forall_componentsCard_le [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k) :
    G.HasKStrongParityProperty k ↔
      ∀ S : Set V,
        (G.componentsCard S : ℤ) ≤
          (∑ v ∈ (Set.toFinite S).toFinset, (G.degree v : ℤ)) - (k : ℤ) * (S.ncard : ℤ) + 1 := by
  rw [hasKStrongParityProperty_iff_forall_finset_componentsCard_le hk hk2]
  constructor
  · intro h S
    have hfin := Set.toFinite S
    have hcoe : (hfin.toFinset : Set V) = S := Set.Finite.coe_toFinset hfin
    have hcard : S.ncard = hfin.toFinset.card := Set.ncard_eq_toFinset_card S hfin
    simpa [hcoe, hcard] using h hfin.toFinset
  · intro h S
    have hfin := Set.toFinite (S : Set V)
    have htofin : hfin.toFinset = S := by ext v; simp
    have hcard : (S : Set V).ncard = S.card := Set.ncard_coe_finset S
    simpa [htofin, hcard] using h (S : Set V)

end Characterization

section Contrapositive

variable {V : Type*}

/-- If `k ≥ 2` is even and a finite connected graph `G` lacks the `k`-strong parity property, then
there exists a nonempty vertex finset `S` with
`(∑ v ∈ S, G.degree v) + 2 ≤ G.componentsCard S + k * S.card`. -/
theorem exists_nonempty_finset_componentsCard_add_mul_ge_of_not_hasKStrongParityProperty
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hconn : G.Connected) (hk : Even k) (hk2 : 2 ≤ k)
    (hnot : ¬ G.HasKStrongParityProperty k) :
    ∃ S : Finset V, S.Nonempty ∧
      (∑ v ∈ S, G.degree v) + 2 ≤ G.componentsCard (S : Set V) + k * S.card := by
  rw [hasKStrongParityProperty_iff_forall_finset_componentsCard_add_mul_le hk hk2] at hnot
  push Not at hnot
  obtain ⟨S, hS⟩ := hnot
  refine ⟨S, ?_, by omega⟩
  refine Finset.nonempty_iff_ne_empty.mpr fun hempty ↦ ?_
  subst hempty
  have h1 : G.componentsCard ∅ = 1 := componentsCard_empty_of_connected hconn
  simp only [Finset.coe_empty, Finset.card_empty, mul_zero, add_zero, Finset.sum_empty,
    zero_add] at hS
  omega

/-- Integer-valued violating-set extraction for a connected graph lacking the `k`-strong parity
property: there exists a nonempty `S : Finset V` with
`(∑ v ∈ S, G.degree v) - k * S.card + 2 ≤ G.componentsCard S`. -/
theorem exists_nonempty_finset_componentsCard_ge_of_not_hasKStrongParityProperty
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hconn : G.Connected) (hk : Even k) (hk2 : 2 ≤ k)
    (hnot : ¬ G.HasKStrongParityProperty k) :
    ∃ S : Finset V, S.Nonempty ∧
      (∑ v ∈ S, (G.degree v : ℤ)) - (k : ℤ) * (S.card : ℤ) + 2 ≤
        (G.componentsCard (S : Set V) : ℤ) := by
  obtain ⟨S, hne, hS⟩ :=
    exists_nonempty_finset_componentsCard_add_mul_ge_of_not_hasKStrongParityProperty
      hconn hk hk2 hnot
  have hcast : ((∑ v ∈ S, G.degree v : ℕ) : ℤ) = ∑ v ∈ S, (G.degree v : ℤ) := Nat.cast_sum _ _
  exact ⟨S, hne, by omega⟩

/-- Minimum-degree violating-set extraction in `ℕ`: if `k ≥ 2` is even, `k ≤ δ`, every vertex of a
finite connected graph `G` has degree at least `δ`, and `G` lacks the `k`-strong parity property,
then there exists a nonempty `S : Finset V` with `(δ - k) * S.card + 2 ≤ G.componentsCard S`. -/
theorem exists_nonempty_finset_componentsCard_ge_sub_mul_of_not_hasKStrongParityProperty
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k δ : ℕ}
    (hconn : G.Connected) (hk : Even k) (hk2 : 2 ≤ k) (hkδ : k ≤ δ)
    (hdeg : ∀ v, δ ≤ G.degree v) (hnot : ¬ G.HasKStrongParityProperty k) :
    ∃ S : Finset V, S.Nonempty ∧
      (δ - k) * S.card + 2 ≤ G.componentsCard (S : Set V) := by
  obtain ⟨S, hne, hS⟩ :=
    exists_nonempty_finset_componentsCard_add_mul_ge_of_not_hasKStrongParityProperty
      hconn hk hk2 hnot
  have hsum : δ * S.card ≤ ∑ v ∈ S, G.degree v := by
    calc
      δ * S.card = ∑ _v ∈ S, δ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ S, G.degree v := Finset.sum_le_sum fun v _ ↦ hdeg v
  have hmul : (δ - k) * S.card + k * S.card = δ * S.card := by
    rw [← add_mul, Nat.sub_add_cancel hkδ]
  exact ⟨S, hne, by omega⟩

/-- Minimum-degree violating-set extraction in `ℤ`: if `k ≥ 2` is even, every vertex of a finite
connected graph `G` has degree at least `δ`, and `G` lacks the `k`-strong parity property, then
there exists a nonempty `S : Finset V` with `(δ - k) * S.card + 2 ≤ G.componentsCard S` in `ℤ`. -/
theorem exists_nonempty_finset_componentsCard_ge_mul_of_not_hasKStrongParityProperty
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k δ : ℕ}
    (hconn : G.Connected) (hk : Even k) (hk2 : 2 ≤ k)
    (hdeg : ∀ v, δ ≤ G.degree v) (hnot : ¬ G.HasKStrongParityProperty k) :
    ∃ S : Finset V, S.Nonempty ∧
      ((δ : ℤ) - (k : ℤ)) * (S.card : ℤ) + 2 ≤ (G.componentsCard (S : Set V) : ℤ) := by
  obtain ⟨S, hne, hS⟩ :=
    exists_nonempty_finset_componentsCard_ge_of_not_hasKStrongParityProperty hconn hk hk2 hnot
  have hsum : (δ : ℤ) * (S.card : ℤ) ≤ ∑ v ∈ S, (G.degree v : ℤ) := by
    calc
      (δ : ℤ) * (S.card : ℤ) = ∑ _v ∈ S, (δ : ℤ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ S, (G.degree v : ℤ) := Finset.sum_le_sum fun v _ ↦ Int.ofNat_le.mpr (hdeg v)
  have hsub : ((δ : ℤ) - (k : ℤ)) * (S.card : ℤ) =
      (δ : ℤ) * (S.card : ℤ) - (k : ℤ) * (S.card : ℤ) := sub_mul _ _ _
  exact ⟨S, hne, by omega⟩

end Contrapositive

section Witnesses

/-- Positive witness via the Kano–Matsumura characterization: the complete graph $K_6$ on `Fin 6`
has the `4`-strong parity property. -/
theorem hasKStrongParityProperty_four_top_fin_six :
    (⊤ : SimpleGraph (Fin 6)).HasKStrongParityProperty 4 := by
  refine hasKStrongParityProperty_of_forall_finset_componentsCard_add_mul_le
    (by decide : Even 4) (by decide : 2 ≤ 4) fun S ↦ ?_
  have hcomp_le : (⊤ : SimpleGraph (Fin 6)).componentsCard (S : Set (Fin 6)) ≤ 1 := by
    rw [componentsCard_def]
    rcases isEmpty_or_nonempty
        ((⊤ : SimpleGraph (Fin 6)).induce (S : Set (Fin 6))ᶜ).ConnectedComponent with hE | hNE
    · rw [Nat.card_eq_zero.mpr (Or.inl hE)]; exact Nat.zero_le 1
    · have hsub : Subsingleton
          ((⊤ : SimpleGraph (Fin 6)).induce (S : Set (Fin 6))ᶜ).ConnectedComponent := by
        refine ⟨fun C D ↦ ?_⟩
        obtain ⟨u, hu⟩ := C.nonempty_supp
        obtain ⟨v, hv⟩ := D.nonempty_supp
        rw [← (ConnectedComponent.mem_supp_iff C u).mp hu,
          ← (ConnectedComponent.mem_supp_iff D v).mp hv]
        by_cases huv : u = v
        · rw [huv]
        · have hadj : ((⊤ : SimpleGraph (Fin 6)).induce (S : Set (Fin 6))ᶜ).Adj u v :=
            Subtype.val_injective.ne huv
          exact ConnectedComponent.sound hadj.reachable
      have : Unique ((⊤ : SimpleGraph (Fin 6)).induce (S : Set (Fin 6))ᶜ).ConnectedComponent :=
        { default := hNE.some, uniq := fun C ↦ hsub.elim C _ }
      rw [Nat.card_unique]
  have hdeg : ∀ v : Fin 6, (⊤ : SimpleGraph (Fin 6)).degree v = 5 := fun v ↦ by
    rw [← (⊤ : SimpleGraph (Fin 6)).card_neighborFinset_eq_degree, neighborFinset_top,
      Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
  have hsum : ∑ v ∈ S, (⊤ : SimpleGraph (Fin 6)).degree v = 5 * S.card := by
    simp [hdeg, mul_comm]
  omega

private theorem two_le_componentsCard_of_ne {V : Type*} [Finite V] {G : SimpleGraph V} {S : Set V}
    {a b : (Sᶜ : Set V)}
    (hne : (G.induce Sᶜ).connectedComponentMk a ≠ (G.induce Sᶜ).connectedComponentMk b) :
    2 ≤ G.componentsCard S := by
  let f : Fin 2 → (G.induce Sᶜ).ConnectedComponent := fun i ↦
    if i = 0 then (G.induce Sᶜ).connectedComponentMk a else (G.induce Sᶜ).connectedComponentMk b
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hne
    · exact absurd hij.symm hne
    · rfl
  have : Finite (G.induce Sᶜ).ConnectedComponent := Finite.of_surjective _ Quot.mk_surjective
  rw [componentsCard_def]
  simpa using Nat.card_le_card_of_injective f hf_inj

/-- Negative connected witness: the `4`-cycle on `Fin 4` is `2`-regular and connected yet fails
the `2`-strong parity property, witnessed by `S = {0, 2}`. -/
theorem not_hasKStrongParityProperty_two_cycle_fin_four :
    ¬ ({ Adj := fun i j : Fin 4 ↦ (i.val + j.val) % 2 = 1
         symm.symm := fun _ _ h ↦ by omega
         loopless.irrefl := fun _ h ↦ by omega } :
      SimpleGraph (Fin 4)).HasKStrongParityProperty 2 := by
  classical
  let C4 : SimpleGraph (Fin 4) :=
    { Adj := fun i j ↦ (i.val + j.val) % 2 = 1
      symm.symm := fun _ _ h ↦ by omega
      loopless.irrefl := fun _ h ↦ by omega }
  intro hC4
  change C4.HasKStrongParityProperty 2 at hC4
  let S : Finset (Fin 4) := {0, 2}
  have hineq := hC4.componentsCard_add_mul_card_le S
  have hdeg0 : C4.degree 0 = 2 := by
    have hnf : C4.neighborFinset 0 = {1, 3} := by
      ext w; fin_cases w <;> simp [C4, mem_neighborFinset]
    rw [← C4.card_neighborFinset_eq_degree, hnf]; decide
  have hdeg2 : C4.degree 2 = 2 := by
    have hnf : C4.neighborFinset 2 = {1, 3} := by
      ext w; fin_cases w <;> simp [C4, mem_neighborFinset]
    rw [← C4.card_neighborFinset_eq_degree, hnf]; decide
  have hsum : ∑ v ∈ S, C4.degree v = 4 := by
    have h02 : (0 : Fin 4) ≠ 2 := by decide
    simp only [S, Finset.sum_pair h02, hdeg0, hdeg2]
  have hScard : S.card = 2 := by decide
  have hcomp_ge : 2 ≤ C4.componentsCard (S : Set (Fin 4)) := by
    let G' := C4.induce (S : Set (Fin 4))ᶜ
    let v1 : ((S : Set (Fin 4))ᶜ : Set (Fin 4)) := ⟨1, by decide⟩
    let v3 : ((S : Set (Fin 4))ᶜ : Set (Fin 4)) := ⟨3, by decide⟩
    have hwalk : ∀ {a b}, G'.Walk a b → a = v1 → b = v1 := by
      intro a b p ha
      cases p with
      | nil => exact ha
      | @cons _ w _ hadj _ =>
        subst ha
        have hw : w.1 = 1 ∨ w.1 = 3 := by
          have hmem : w.1 ∉ S := w.2
          fin_cases w <;> simp [S] at hmem ⊢
        rcases hw with hw1 | hw3
        · exact absurd hadj (by simp [G', C4, v1, hw1])
        · exact absurd hadj (by simp [G', C4, v1, hw3])
    refine two_le_componentsCard_of_ne (a := v1) (b := v3) fun heq ↦ ?_
    obtain ⟨p⟩ := ConnectedComponent.exact heq
    exact (by decide : v3 ≠ v1) (hwalk p rfl)
  omega

/-- Negative disconnected witness: two disjoint triangles on `Fin 6` have minimum degree `2` yet
fail the `2`-strong parity property directly at `S = ∅`. -/
theorem not_hasKStrongParityProperty_two_twoTriangles :
    ¬ ({ Adj := fun i j : Fin 6 ↦ i ≠ j ∧ i.val / 3 = j.val / 3
         symm.symm := fun _ _ ⟨hne, hq⟩ ↦ ⟨hne.symm, hq.symm⟩
         loopless.irrefl := fun _ ⟨hne, _⟩ ↦ hne rfl } :
      SimpleGraph (Fin 6)).HasKStrongParityProperty 2 := by
  classical
  let G : SimpleGraph (Fin 6) :=
    { Adj := fun i j ↦ i ≠ j ∧ i.val / 3 = j.val / 3
      symm.symm := fun _ _ ⟨hne, hq⟩ ↦ ⟨hne.symm, hq.symm⟩
      loopless.irrefl := fun _ ⟨hne, _⟩ ↦ hne rfl }
  intro hG
  change G.HasKStrongParityProperty 2 at hG
  have hineq := hG.componentsCard_add_mul_card_le ∅
  simp only [Finset.coe_empty, Finset.card_empty, mul_zero, add_zero, Finset.sum_empty,
    zero_add] at hineq
  let G' := G.induce (∅ : Set (Fin 6))ᶜ
  let v0 : ((∅ : Set (Fin 6))ᶜ : Set (Fin 6)) := ⟨0, Set.notMem_empty 0⟩
  let v3 : ((∅ : Set (Fin 6))ᶜ : Set (Fin 6)) := ⟨3, Set.notMem_empty 3⟩
  have hwalk_div : ∀ {a b : ((∅ : Set (Fin 6))ᶜ : Set (Fin 6))},
      G'.Walk a b → a.1.val / 3 = b.1.val / 3 := by
    intro a b p
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact hadj.2.trans ih
  have hge : 2 ≤ G.componentsCard ∅ := by
    refine two_le_componentsCard_of_ne (a := v0) (b := v3) fun heq ↦ ?_
    obtain ⟨p⟩ := ConnectedComponent.exact heq
    have hdiv := hwalk_div p
    simp [v0, v3] at hdiv
  omega

end Witnesses

end SimpleGraph
