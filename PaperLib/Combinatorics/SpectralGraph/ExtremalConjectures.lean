/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ExtremalGraphTheory.BookGraph
public import PaperLib.Combinatorics.SpectralGraph.SquareSumConjecture
public import PaperLib.Combinatorics.SpectralGraph.SubdividedBipartite
public import PaperLib.Combinatorics.SpectralGraph.SpectralTuran

/-!
# Canonical Spectral Extremal Conjectures for Clique-Free and Odd-Cycle-Forbidding Graphs

Formalizes three canonical open conjectures in spectral extremal graph theory together with their
universe-polymorphic characterizations, unconditional base cases, and sharpness bounds under
standard Lean axioms:

1. **Bollobás–Nikiforov Conjecture** (`SimpleGraph.BollobasNikiforovConjectureFor`, linked to
   `SimpleGraph.BollobasNikiforovConjecture` from `SquareSumConjecture`; Bollobás and Nikiforov,
   *J. Combin. Theory Ser. B* 97 (2007), 859–865, Conjecture 1): for every $K_{r+1}$-free graph
   $G$ of order $n \ge r + 1$ with $m$ edges, $\lambda_1(G)^2 + \lambda_2(G)^2 \le (1 - 1 / r)
   \cdot 2m$. Includes the equivalence with `SimpleGraph.BollobasNikiforovConjecture`, the
   unconditional base case $r = 1$, and the sharpness theorem showing that $K_r$ violates the bound
   when the order condition $n \ge r + 1$ is dropped.
2. **Odd-Cycle Subdivision Spectral Conjecture** (`SimpleGraph.OddCycleSubdivisionConjectureAt`,
   `SimpleGraph.OddCycleSubdivisionConjecture`; Li and Peng, *Electron. J. Combin.* 29(4) (2022),
   P4.10, Conjecture 5.1): for every non-bipartite finite simple graph $G$ forbidding
   $\{C_3, C_5, \ldots, C_{2k+1}\}$, $\rho(G) \le \rho(Q_{k, |E(G)|})$, with equality if and only
   if $|E(G)|$ is odd and $G[\mathrm{supp}(G)] \cong S_{2k-1}(K_{2, (|E(G)| - 2k + 1)/2})$.
3. **Spectral Booksize Conjecture** (`SimpleGraph.SpectralBookSizeConjecture`; Li and Peng,
   *Electron. J. Combin.* 29(4) (2022), P4.10, Conjecture 5.2): existence of $c > 0$ such that
   every graph $G$ with $\rho(G) \ge \sqrt{|E(G)|}$ whose non-isolated subgraph
   $G[\mathrm{supp}(G)]$ is not complete bipartite satisfies $\mathrm{bk}(G) \ge c \sqrt{|E(G)|}$,
   together with the sharpness bound $c \le 1 / \sqrt{3}$ certified by $K_3$.

## Main declarations

- **Support-isomorphism helper**: `SimpleGraph.HasNoIsolatedVertices.induceSupportIso`.
- **Bollobás–Nikiforov conjecture**: `SimpleGraph.BollobasNikiforovConjectureFor`,
  `SimpleGraph.bollobasNikiforovConjectureFor_def`,
  `SimpleGraph.bollobasNikiforovConjectureFor_iff_fin`,
  `SimpleGraph.bollobasNikiforovConjecture_iff_forall_for`,
  `SimpleGraph.bollobasNikiforovConjectureFor_iff`,
  `SimpleGraph.bollobasNikiforovConjectureFor_one`,
  `SimpleGraph.not_bollobasNikiforov_bound_completeGraph`.
- **Odd-cycle subdivision spectral conjecture**:
  `SimpleGraph.OddCycleSubdivisionConjectureAt`, `SimpleGraph.oddCycleSubdivisionConjectureAt_def`,
  `SimpleGraph.oddCycleSubdivisionConjectureAt_iff_fin`,
  `SimpleGraph.OddCycleSubdivisionConjecture`, `SimpleGraph.oddCycleSubdivisionConjecture_def`,
  `SimpleGraph.oddCycleSubdivisionConjecture_iff`,
  `SimpleGraph.oddCycleSubdivisionConjectureAt_iff`,
  `SimpleGraph.OddCycleSubdivisionConjectureAt.eq_iff_of_hasNoIsolatedVertices`.
- **Spectral booksize conjecture**: `SimpleGraph.SpectralBookSizeConjecture`,
  `SimpleGraph.spectralBookSizeConjecture_def`, `SimpleGraph.spectralBookSizeConjecture_iff_fin`,
  `SimpleGraph.spectralBookSizeConjecture_iff`,
  `SimpleGraph.le_one_div_sqrt_three_of_spectralBookSize_witness`.
-/

public section

open Finset

namespace SimpleGraph

/-! ### 1. Non-Isolated Support Isomorphism Helper -/

/-- Canonical graph isomorphism `G ≃g G.induce G.support` when `G` has no isolated vertices. -/
def HasNoIsolatedVertices.induceSupportIso {V : Type*} {G : SimpleGraph V}
    (h : G.HasNoIsolatedVertices) : G ≃g G.induce G.support where
  toFun v := ⟨v, h v⟩
  invFun v := v.1
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp] theorem HasNoIsolatedVertices.induceSupportIso_apply_coe {V : Type*} {G : SimpleGraph V}
    (h : G.HasNoIsolatedVertices) (v : V) : (h.induceSupportIso v).1 = v := by rfl

@[simp] theorem HasNoIsolatedVertices.induceSupportIso_symm_apply {V : Type*} {G : SimpleGraph V}
    (h : G.HasNoIsolatedVertices) (v : G.support) : h.induceSupportIso.symm v = v.1 := by rfl

private def induceSupportIsoOfIso {U W : Type*} {G₁ : SimpleGraph U} {G₂ : SimpleGraph W}
    (iso : G₁ ≃g G₂) : G₁.induce G₁.support ≃g G₂.induce G₂.support where
  toFun u := ⟨iso u.1, by
    obtain ⟨v, hv⟩ := u.2
    exact ⟨iso v, iso.map_adj_iff.mpr hv⟩⟩
  invFun w := ⟨iso.symm w.1, by
    obtain ⟨z, hz⟩ := w.2
    exact ⟨iso.symm z, iso.symm.map_adj_iff.mpr hz⟩⟩
  left_inv u := Subtype.ext (iso.left_inv u.1)
  right_inv w := Subtype.ext (iso.right_inv w.1)
  map_rel_iff' := iso.map_adj_iff

/-! ### 2. Bollobás–Nikiforov Conjecture -/

/-- **Bollobás–Nikiforov Conjecture** at clique parameter $r$ (Bollobás and Nikiforov,
*J. Combin. Theory Ser. B* 97 (2007), 859–865, Conjecture 1): for every $K_{r+1}$-free graph $G$ on
$n \ge \max(2, r + 1)$ vertices with $m$ edges,
$\lambda_1(G)^2 + \lambda_2(G)^2 \le (1 - 1 / r) \cdot 2m$. -/
def BollobasNikiforovConjectureFor (r : ℕ) : Prop :=
  ∀ (n : ℕ) (hn2 : 2 ≤ n), r + 1 ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.CliqueFree (r + 1) →
      G.adjEigenvalues ⟨0, by simp; omega⟩ ^ 2 + G.adjEigenvalues ⟨1, by simp; omega⟩ ^ 2 ≤
        (1 - 1 / (r : ℝ)) * (2 * (#G.edgeFinset : ℝ))

/-- Definitional expansion of `SimpleGraph.BollobasNikiforovConjectureFor`. -/
theorem bollobasNikiforovConjectureFor_def (r : ℕ) :
    BollobasNikiforovConjectureFor r =
      ∀ (n : ℕ) (hn2 : 2 ≤ n), r + 1 ≤ n →
        ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.CliqueFree (r + 1) →
          G.adjEigenvalues ⟨0, by simp; omega⟩ ^ 2 + G.adjEigenvalues ⟨1, by simp; omega⟩ ^ 2 ≤
            (1 - 1 / (r : ℝ)) * (2 * (#G.edgeFinset : ℝ)) := by rfl

@[simp, grind =]
theorem bollobasNikiforovConjectureFor_iff_fin (r : ℕ) :
    BollobasNikiforovConjectureFor r ↔
      ∀ (n : ℕ) (hn2 : 2 ≤ n), r + 1 ≤ n →
        ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.CliqueFree (r + 1) →
          G.adjEigenvalues ⟨0, by simp; omega⟩ ^ 2 + G.adjEigenvalues ⟨1, by simp; omega⟩ ^ 2 ≤
            (1 - 1 / (r : ℝ)) * (2 * (#G.edgeFinset : ℝ)) := by rfl

/-- The canonical non-complete clique-number formulation `SimpleGraph.BollobasNikiforovConjecture`
is equivalent to `∀ r ≥ 2, SimpleGraph.BollobasNikiforovConjectureFor r`. -/
theorem bollobasNikiforovConjecture_iff_forall_for :
    BollobasNikiforovConjecture ↔ ∀ r : ℕ, 2 ≤ r → BollobasNikiforovConjectureFor r := by
  classical
  refine ⟨fun h r hr n hn2 hrn G _ hcf ↦ ?_, fun h n G _ ↦ ?_⟩
  · have hne : G ≠ ⊤ := by
      rintro rfl
      let s : Finset (Fin n) := Finset.univ.filter fun i ↦ i.1 < r + 1
      have hs_card : s.card = r + 1 := by
        have hbij : s = Finset.image (fun j : Fin (r + 1) ↦ ⟨j.1, by omega⟩) Finset.univ := by
          ext i
          simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Fin.ext_iff]
          exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ by rw [← hj]; exact j.isLt⟩
        rw [hbij, Finset.card_image_of_injective _ fun a b hab ↦ Fin.ext (Fin.mk.inj hab),
          Finset.card_univ, Fintype.card_fin]
      exact hcf s ⟨fun _ _ _ _ hab ↦ by simpa [top_adj] using hab, hs_card⟩
    have hat := (bollobasNikiforovAt_iff G).mp (h.at G) hne
    rcases Nat.eq_zero_or_pos #G.edgeFinset with hm0 | hm_pos
    · have hsum : ∑ i : Fin (Fintype.card (Fin n)), G.adjEigenvalues i ^ 2 = 0 := by
        rw [G.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset, hm0]; norm_num
      have hzero : ∀ i : Fin (Fintype.card (Fin n)), G.adjEigenvalues i = 0 := fun i ↦
        sq_eq_zero_iff.mp (le_antisymm ((Finset.single_le_sum (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ i)).trans hsum.le) (sq_nonneg _))
      rw [hzero, hzero, hm0]; norm_num
    · have hω_lo : 2 ≤ G.cliqueNum := two_le_cliqueNum_of_card_edgeFinset_pos hm_pos
      have hω_hi : G.cliqueNum ≤ r := by
        by_contra! hgt
        obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
        obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (n := r + 1) (by rw [hs.card_eq]; omega)
        exact hcf t ⟨hs.isClique.subset hts, ht⟩
      have hω_le_r : (1 : ℝ) / (r : ℝ) ≤ 1 / (G.cliqueNum : ℝ) :=
        one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < G.cliqueNum))
          (by exact_mod_cast hω_hi)
      have hm_pos_r : (0 : ℝ) < (#G.edgeFinset : ℝ) := Nat.cast_pos.mpr hm_pos
      have hnorm : G.adjSqSum 2 ≤ 2 * (1 - 1 / (r : ℝ)) * (#G.edgeFinset : ℝ) := by
        rw [adjNormalizedSqSum_def, div_le_iff₀ hm_pos_r] at hat
        nlinarith
      rw [G.adjSqSum_two (by simpa using hn2)] at hnorm
      nlinarith
  · rw [bollobasNikiforovAt_iff]
    intro hne
    have hn2 : 2 ≤ n := by
      by_contra! hlt
      exact hne (G.eq_top_iff_forall_ne_adj.mpr fun u v huv ↦ absurd (Fin.ext (by omega)) huv)
    rcases Nat.eq_zero_or_pos #G.edgeFinset with hm0 | hm_pos
    · rw [G.adjNormalizedSqSum_of_card_edgeFinset_eq_zero hm0]
      have hcn : 1 ≤ G.cliqueNum := by
        have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
        exact Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite
      have hdiv : 1 / (G.cliqueNum : ℝ) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast hcn)]
        exact_mod_cast hcn
      linarith
    · let r := G.cliqueNum
      have hr2 : 2 ≤ r := two_le_cliqueNum_of_card_edgeFinset_pos hm_pos
      have hcf : G.CliqueFree (r + 1) := cliqueFree_cliqueNum_add_one G
      have hr_lt : r < n := by
        have hle := G.cliqueNum_le_natCard
        rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hle
        refine lt_of_le_of_ne hle fun heq ↦ hne ?_
        rwa [← G.cliqueNum_eq_natCard, Nat.card_eq_fintype_card, Fintype.card_fin]
      have hbound := h r hr2 n hn2 hr_lt G hcf
      rw [adjNormalizedSqSum_def, G.adjSqSum_two (by simpa using hn2),
        div_le_iff₀ (Nat.cast_pos.mpr hm_pos)]
      nlinarith

private lemma cliqueFree_of_embedding {U W : Type*} {G₁ : SimpleGraph U} {G₂ : SimpleGraph W}
    {k : ℕ} (f : G₁ ↪g G₂) (h : G₂.CliqueFree k) : G₁.CliqueFree k := by
  classical
  intro s ⟨hcl, hcard⟩
  refine h (s.map f.toEmbedding) ⟨?_, by simp [hcard]⟩
  intro x hx y hy hxy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
  exact f.map_adj_iff.mpr (hcl ha hb (fun hab ↦ hxy (congrArg f hab)))

/-- Universe-polymorphic characterization of `SimpleGraph.BollobasNikiforovConjectureFor` over
arbitrary `Fintype` vertex types. -/
theorem bollobasNikiforovConjectureFor_iff.{u} (r : ℕ) :
    BollobasNikiforovConjectureFor r ↔
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (hn2 : 2 ≤ Fintype.card V),
        r + 1 ≤ Fintype.card V → ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
          G.CliqueFree (r + 1) →
            G.adjEigenvalues ⟨0, by omega⟩ ^ 2 + G.adjEigenvalues ⟨1, by omega⟩ ^ 2 ≤
              (1 - 1 / (r : ℝ)) * (2 * (#G.edgeFinset : ℝ)) := by
  refine ⟨fun h V _ _ hn2 hr G _ hcf ↦ ?_, fun h n hn2 hr G _ hcf ↦ ?_⟩
  · let e := Fintype.equivFin V
    let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
    let iso : G' ≃g G := Iso.comap e.symm G
    have hcf' : G'.CliqueFree (r + 1) := cliqueFree_of_embedding iso.toEmbedding hcf
    have hfin := h (Fintype.card V) hn2 hr G' hcf'
    have hev := iso.adjEigenvalues_eq
    have he0 : G'.adjEigenvalues ⟨0, by simp; omega⟩ = G.adjEigenvalues ⟨0, by omega⟩ :=
      congrFun hev ⟨0, by simp; omega⟩
    have he1 : G'.adjEigenvalues ⟨1, by simp; omega⟩ = G.adjEigenvalues ⟨1, by omega⟩ :=
      congrFun hev ⟨1, by simp; omega⟩
    have hedg : #G'.edgeFinset = #G.edgeFinset := by
      rw [edgeFinset_card, edgeFinset_card]
      exact Fintype.card_congr iso.mapEdgeSet
    rwa [he0, he1, hedg] at hfin
  · let G' : SimpleGraph (ULift.{u} (Fin n)) := G.comap Equiv.ulift.{u}
    let iso : G' ≃g G := Iso.comap Equiv.ulift.{u} G
    have hcard : Fintype.card (ULift.{u} (Fin n)) = n := by simp
    have hcf' : G'.CliqueFree (r + 1) := cliqueFree_of_embedding iso.toEmbedding hcf
    have hu := h (ULift.{u} (Fin n)) (by omega) (by omega) G' hcf'
    have hev := iso.adjEigenvalues_eq
    have he0 : G'.adjEigenvalues ⟨0, by omega⟩ = G.adjEigenvalues ⟨0, by simp; omega⟩ :=
      congrFun hev ⟨0, by omega⟩
    have he1 : G'.adjEigenvalues ⟨1, by omega⟩ = G.adjEigenvalues ⟨1, by simp; omega⟩ :=
      congrFun hev ⟨1, by omega⟩
    have hedg : #G'.edgeFinset = #G.edgeFinset := by
      rw [edgeFinset_card, edgeFinset_card]
      exact Fintype.card_congr iso.mapEdgeSet
    rwa [he0, he1, hedg] at hu

/-- Unconditional base case $r = 1$ of `SimpleGraph.BollobasNikiforovConjectureFor`: every
$K_2$-free graph is edgeless, so $\lambda_1^2 + \lambda_2^2 = 0$. -/
theorem bollobasNikiforovConjectureFor_one : BollobasNikiforovConjectureFor 1 := by
  intro n hn2 _ G _ hcf
  have hedg0 : #G.edgeFinset = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e
    induction e with
    | h u v =>
      rw [mem_edgeFinset, mem_edgeSet]
      intro hadj
      exact hcf {u, v} ⟨by simp [SimpleGraph.isClique_iff, hadj],
        Finset.card_pair (G.ne_of_adj hadj)⟩
  have hsq := G.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset
  rw [hedg0, Nat.cast_zero, mul_zero] at hsq
  have hall0 : ∀ i : Fin (Fintype.card (Fin n)), G.adjEigenvalues i ^ 2 = 0 :=
    fun i ↦ le_antisymm
      ((Finset.single_le_sum (f := fun j ↦ G.adjEigenvalues j ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans hsq.le)
      (sq_nonneg _)
  rw [hall0, hall0, hedg0]
  norm_num

/-- Sharpness of the order hypothesis $r + 1 \le |V|$ in the Bollobás–Nikiforov bound: for every
$r \ge 2$, the complete graph $K_r$ on $r$ vertices is $K_{r+1}$-free, yet satisfies
$\lambda_1(K_r)^2 + \lambda_2(K_r)^2 = (r - 1)^2 + 1 > (1 - 1 / r) \cdot 2 |E(K_r)|$. -/
theorem not_bollobasNikiforov_bound_completeGraph {r : ℕ} (hr : 2 ≤ r) :
    (completeGraph (Fin r)).CliqueFree (r + 1) ∧
      (1 - 1 / (r : ℝ)) * (2 * (#(completeGraph (Fin r)).edgeFinset : ℝ)) <
        (completeGraph (Fin r)).adjEigenvalues ⟨0, by simp; omega⟩ ^ 2 +
          (completeGraph (Fin r)).adjEigenvalues ⟨1, by simp; omega⟩ ^ 2 := by
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  have hcf : (completeGraph (Fin r)).CliqueFree (r + 1) := by
    intro s hs
    have hle : s.card ≤ Fintype.card (Fin r) := s.card_le_univ
    have hcard := hs.card_eq
    simp only [Fintype.card_fin] at hle
    omega
  refine ⟨hcf, ?_⟩
  let G := completeGraph (Fin r)
  let i₀ : Fin (Fintype.card (Fin r)) := ⟨0, by simp; omega⟩
  let i₁ : Fin (Fintype.card (Fin r)) := ⟨1, by simp; omega⟩
  have hi₁_mem : i₁ ∈ Finset.univ.erase i₀ := by
    simp [i₀, i₁, Fin.ext_iff]
  have hl0 : G.adjEigenvalues i₀ = (r : ℝ) - 1 := by
    have htop : G.adjSpectralRadius = (Fintype.card (Fin r) : ℝ) - 1 := adjSpectralRadius_top
    rw [← G.adjSpectralRadius_eq_adjEigenvalues_zero]
    simpa [i₀] using htop
  have htwo_m : 2 * (#G.edgeFinset : ℝ) = (r : ℝ) * ((r : ℝ) - 1) := by
    have hdeg : ∀ v : Fin r, G.degree v = r - 1 := fun v ↦ by
      change (⊤ : SimpleGraph (Fin r)).degree v = r - 1
      simp
    have hhand := G.sum_degrees_eq_twice_card_edges
    simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hhand
    have hcast : ((r * (r - 1) : ℕ) : ℝ) = ((2 * #G.edgeFinset : ℕ) : ℝ) :=
      congrArg Nat.cast hhand
    have hr1 : 1 ≤ r := by omega
    push_cast [hr1] at hcast
    linarith
  have hsum1 : ∑ i ∈ Finset.univ.erase i₀, G.adjEigenvalues i = -((r : ℝ) - 1) := by
    have h0 := G.sum_adjEigenvalues_eq_zero
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hl0] at h0
    linarith
  have hsum2 : ∑ i ∈ Finset.univ.erase i₀, G.adjEigenvalues i ^ 2 = (r : ℝ) - 1 := by
    have hsq := G.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hl0, htwo_m] at hsq
    nlinarith
  have hcard_er : ((Finset.univ.erase i₀).card : ℝ) = (r : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    have hr1 : 1 ≤ r := by omega
    simpa using Nat.cast_sub (R := ℝ) hr1
  have hsum_add_one_sq : ∑ i ∈ Finset.univ.erase i₀, (G.adjEigenvalues i + 1) ^ 2 = 0 := by
    have hexp : ∑ i ∈ Finset.univ.erase i₀, (G.adjEigenvalues i + 1) ^ 2 =
        (∑ i ∈ Finset.univ.erase i₀, G.adjEigenvalues i ^ 2) +
          2 * (∑ i ∈ Finset.univ.erase i₀, G.adjEigenvalues i) +
          ((Finset.univ.erase i₀).card : ℝ) := by
      have h1 : ∀ i : Fin (Fintype.card (Fin r)),
          (G.adjEigenvalues i + 1) ^ 2 =
            G.adjEigenvalues i ^ 2 + 2 * G.adjEigenvalues i + 1 := fun _ ↦ by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
        mul_one]
    rw [hexp, hsum2, hsum1, hcard_er]
    ring
  have hl1_sq : (G.adjEigenvalues i₁ + 1) ^ 2 = 0 :=
    le_antisymm
      ((Finset.single_le_sum (f := fun j ↦ (G.adjEigenvalues j + 1) ^ 2)
        (fun _ _ ↦ sq_nonneg _) hi₁_mem).trans hsum_add_one_sq.le)
      (sq_nonneg _)
  have hl1 : G.adjEigenvalues i₁ = -1 := by nlinarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hrhs : (1 - 1 / (r : ℝ)) * (2 * (#G.edgeFinset : ℝ)) = ((r : ℝ) - 1) ^ 2 := by
    rw [htwo_m]
    field_simp
  change (1 - 1 / (r : ℝ)) * (2 * (#G.edgeFinset : ℝ)) <
    G.adjEigenvalues i₀ ^ 2 + G.adjEigenvalues i₁ ^ 2
  rw [hrhs, hl0, hl1]
  linarith

/-! ### 3. Odd-Cycle Subdivision Spectral Conjecture -/

/-- **Odd-Cycle Subdivision Spectral Conjecture** at odd-cycle threshold $k \ge 1$
(Li and Peng, *Electron. J. Combin.* 29(4) (2022), P4.10, Conjecture 5.1): for every finite simple
graph $G$ forbidding $\{C_3, C_5, \ldots, C_{2k+1}\}$ that is not bipartite, the adjacency spectral
radius satisfies $\rho(G) \le \rho(Q_{k, |E(G)|})$, with equality if and only if $|E(G)|$ is odd
and the non-isolated subgraph $G[\mathrm{supp}(G)]$ is isomorphic to
$S_{2k-1}(K_{2, (|E(G)| - 2k + 1)/2})$. -/
def OddCycleSubdivisionConjectureAt (k : ℕ) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ j : ℕ, 1 ≤ j → j ≤ k → (cycleGraph (2 * j + 1)).Free G) →
    ¬ G.IsBipartite →
      G.adjSpectralRadius ≤ subdivTargetSpectralRadius k #G.edgeFinset ∧
        (G.adjSpectralRadius = subdivTargetSpectralRadius k #G.edgeFinset ↔
          Odd #G.edgeFinset ∧
            Nonempty (G.induce G.support ≃g subdivCompleteBipartite (2 * k - 1) 2
              ((#G.edgeFinset - 2 * k + 1) / 2)))

/-- Definitional expansion of `SimpleGraph.OddCycleSubdivisionConjectureAt`. -/
theorem oddCycleSubdivisionConjectureAt_def (k : ℕ) :
    OddCycleSubdivisionConjectureAt k =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (∀ j : ℕ, 1 ≤ j → j ≤ k → (cycleGraph (2 * j + 1)).Free G) →
        ¬ G.IsBipartite →
          G.adjSpectralRadius ≤ subdivTargetSpectralRadius k #G.edgeFinset ∧
            (G.adjSpectralRadius = subdivTargetSpectralRadius k #G.edgeFinset ↔
              Odd #G.edgeFinset ∧
                Nonempty (G.induce G.support ≃g subdivCompleteBipartite (2 * k - 1) 2
                  ((#G.edgeFinset - 2 * k + 1) / 2))) := by rfl

@[simp, grind =]
theorem oddCycleSubdivisionConjectureAt_iff_fin (k : ℕ) :
    OddCycleSubdivisionConjectureAt k ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (∀ j : ℕ, 1 ≤ j → j ≤ k → (cycleGraph (2 * j + 1)).Free G) →
        ¬ G.IsBipartite →
          G.adjSpectralRadius ≤ subdivTargetSpectralRadius k #G.edgeFinset ∧
            (G.adjSpectralRadius = subdivTargetSpectralRadius k #G.edgeFinset ↔
              Odd #G.edgeFinset ∧
                Nonempty (G.induce G.support ≃g subdivCompleteBipartite (2 * k - 1) 2
                  ((#G.edgeFinset - 2 * k + 1) / 2))) := by rfl

/-- **Odd-Cycle Subdivision Spectral Conjecture** across all $k \ge 1$
(Li and Peng, *Electron. J. Combin.* 29(4) (2022), P4.10, Conjecture 5.1). -/
def OddCycleSubdivisionConjecture : Prop :=
  ∀ k : ℕ, 1 ≤ k → OddCycleSubdivisionConjectureAt k

/-- Definitional expansion of `SimpleGraph.OddCycleSubdivisionConjecture`. -/
theorem oddCycleSubdivisionConjecture_def :
    OddCycleSubdivisionConjecture = ∀ k : ℕ, 1 ≤ k → OddCycleSubdivisionConjectureAt k := by rfl

@[simp, grind =]
theorem oddCycleSubdivisionConjecture_iff :
    OddCycleSubdivisionConjecture ↔ ∀ k : ℕ, 1 ≤ k → OddCycleSubdivisionConjectureAt k := by rfl

private lemma iso_transfer_oddCycle_hyps {k : ℕ} {U W : Type*} {G₁ : SimpleGraph U}
    {G₂ : SimpleGraph W} (iso : G₁ ≃g G₂) :
    ((∀ j : ℕ, 1 ≤ j → j ≤ k → (cycleGraph (2 * j + 1)).Free G₁) ↔
      (∀ j : ℕ, 1 ≤ j → j ≤ k → (cycleGraph (2 * j + 1)).Free G₂)) ∧
    (G₁.IsBipartite ↔ G₂.IsBipartite) :=
  ⟨⟨fun h j hj1 hjk ⟨f⟩ ↦ h j hj1 hjk ⟨iso.symm.toCopy.comp f⟩,
      fun h j hj1 hjk ⟨f⟩ ↦ h j hj1 hjk ⟨iso.toCopy.comp f⟩⟩,
    ⟨fun ⟨c⟩ ↦ ⟨c.comp iso.symm.toHom⟩, fun ⟨c⟩ ↦ ⟨c.comp iso.toHom⟩⟩⟩

/-- Universe-polymorphic characterization of `SimpleGraph.OddCycleSubdivisionConjectureAt` over
arbitrary `Fintype` vertex types. -/
theorem oddCycleSubdivisionConjectureAt_iff.{u} (k : ℕ) :
    OddCycleSubdivisionConjectureAt k ↔
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ j : ℕ, 1 ≤ j → j ≤ k → (cycleGraph (2 * j + 1)).Free G) →
        ¬ G.IsBipartite →
          G.adjSpectralRadius ≤ subdivTargetSpectralRadius k #G.edgeFinset ∧
            (G.adjSpectralRadius = subdivTargetSpectralRadius k #G.edgeFinset ↔
              Odd #G.edgeFinset ∧
                Nonempty (G.induce G.support ≃g subdivCompleteBipartite (2 * k - 1) 2
                  ((#G.edgeFinset - 2 * k + 1) / 2))) := by
  refine ⟨fun h V _ _ G _ hfree hnb ↦ ?_, fun h n G _ hfree hnb ↦ ?_⟩
  · let e := Fintype.equivFin V
    let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
    let iso : G' ≃g G := Iso.comap e.symm G
    obtain ⟨hfr_iff, hbip_iff⟩ := iso_transfer_oddCycle_hyps (k := k) iso
    obtain ⟨hle, heq⟩ := h (Fintype.card V) G' (hfr_iff.mpr hfree) (mt hbip_iff.mp hnb)
    have hedg : #G'.edgeFinset = #G.edgeFinset := by
      rw [edgeFinset_card, edgeFinset_card]
      exact Fintype.card_congr iso.mapEdgeSet
    have hrad : G'.adjSpectralRadius = G.adjSpectralRadius := iso.adjSpectralRadius_eq
    rw [hedg, hrad] at hle heq
    refine ⟨hle, heq.trans ?_⟩
    exact and_congr_right fun _ ↦
      ⟨fun ⟨φ⟩ ↦ ⟨(induceSupportIsoOfIso iso).symm.trans φ⟩,
        fun ⟨φ⟩ ↦ ⟨(induceSupportIsoOfIso iso).trans φ⟩⟩
  · let G' : SimpleGraph (ULift.{u} (Fin n)) := G.comap Equiv.ulift.{u}
    let iso : G' ≃g G := Iso.comap Equiv.ulift.{u} G
    obtain ⟨hfr_iff, hbip_iff⟩ := iso_transfer_oddCycle_hyps (k := k) iso
    obtain ⟨hle, heq⟩ := h (ULift.{u} (Fin n)) G' (hfr_iff.mpr hfree) (mt hbip_iff.mp hnb)
    have hedg : #G'.edgeFinset = #G.edgeFinset := by
      rw [edgeFinset_card, edgeFinset_card]
      exact Fintype.card_congr iso.mapEdgeSet
    have hrad : G'.adjSpectralRadius = G.adjSpectralRadius := iso.adjSpectralRadius_eq
    rw [hedg, hrad] at hle heq
    refine ⟨hle, heq.trans ?_⟩
    exact and_congr_right fun _ ↦
      ⟨fun ⟨φ⟩ ↦ ⟨(induceSupportIsoOfIso iso).symm.trans φ⟩,
        fun ⟨φ⟩ ↦ ⟨(induceSupportIsoOfIso iso).trans φ⟩⟩

/-- Direct equality characterization under `SimpleGraph.OddCycleSubdivisionConjectureAt` when $G$
has no isolated vertices: equality holds if and only if $|E(G)|$ is odd and
$G \cong S_{2k-1}(K_{2, (|E(G)| - 2k + 1)/2})$. -/
theorem OddCycleSubdivisionConjectureAt.eq_iff_of_hasNoIsolatedVertices.{u} {k : ℕ}
    (hk : OddCycleSubdivisionConjectureAt k) {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hfree : ∀ j : ℕ, 1 ≤ j → j ≤ k → (cycleGraph (2 * j + 1)).Free G)
    (hnb : ¬ G.IsBipartite) (hno : G.HasNoIsolatedVertices) :
    G.adjSpectralRadius = subdivTargetSpectralRadius k #G.edgeFinset ↔
      Odd #G.edgeFinset ∧
        Nonempty (G ≃g subdivCompleteBipartite (2 * k - 1) 2
          ((#G.edgeFinset - 2 * k + 1) / 2)) := by
  classical
  have heq := ((oddCycleSubdivisionConjectureAt_iff.{u} k).mp hk V G hfree hnb).2
  exact heq.trans (and_congr_right fun _ ↦
    ⟨fun ⟨φ⟩ ↦ ⟨hno.induceSupportIso.trans φ⟩, fun ⟨φ⟩ ↦ ⟨hno.induceSupportIso.symm.trans φ⟩⟩)

/-! ### 4. Spectral Booksize Conjecture -/

/-- **Spectral Booksize Conjecture** (Li and Peng, *Electron. J. Combin.* 29(4) (2022), P4.10,
Conjecture 5.2): there exists an absolute constant $c > 0$ such that every finite simple graph $G$
with $\rho(G) \ge \sqrt{|E(G)|}$ whose non-isolated subgraph $G[\mathrm{supp}(G)]$ is not complete
bipartite satisfies $\mathrm{bk}(G) \ge c \sqrt{|E(G)|}$. -/
def SpectralBookSizeConjecture : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      Real.sqrt (#G.edgeFinset : ℝ) ≤ G.adjSpectralRadius →
      ¬ (G.induce G.support).IsCompleteBipartite →
        c * Real.sqrt (#G.edgeFinset : ℝ) ≤ (G.bookSize : ℝ)

/-- Definitional expansion of `SimpleGraph.SpectralBookSizeConjecture`. -/
theorem spectralBookSizeConjecture_def :
    SpectralBookSizeConjecture =
      ∃ c : ℝ, 0 < c ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          Real.sqrt (#G.edgeFinset : ℝ) ≤ G.adjSpectralRadius →
          ¬ (G.induce G.support).IsCompleteBipartite →
            c * Real.sqrt (#G.edgeFinset : ℝ) ≤ (G.bookSize : ℝ) := by rfl

@[simp, grind =]
theorem spectralBookSizeConjecture_iff_fin :
    SpectralBookSizeConjecture ↔
      ∃ c : ℝ, 0 < c ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          Real.sqrt (#G.edgeFinset : ℝ) ≤ G.adjSpectralRadius →
          ¬ (G.induce G.support).IsCompleteBipartite →
            c * Real.sqrt (#G.edgeFinset : ℝ) ≤ (G.bookSize : ℝ) := by rfl

/-- Universe-polymorphic characterization of `SimpleGraph.SpectralBookSizeConjecture` over arbitrary
`Fintype` vertex types. -/
theorem spectralBookSizeConjecture_iff.{u} :
    SpectralBookSizeConjecture ↔
      ∃ c : ℝ, 0 < c ∧
        ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
          Real.sqrt (#G.edgeFinset : ℝ) ≤ G.adjSpectralRadius →
          ¬ (G.induce G.support).IsCompleteBipartite →
            c * Real.sqrt (#G.edgeFinset : ℝ) ≤ (G.bookSize : ℝ) := by
  refine ⟨fun ⟨c, hc, h⟩ ↦ ⟨c, hc, fun V _ _ G _ hrad hncb ↦ ?_⟩,
    fun ⟨c, hc, h⟩ ↦ ⟨c, hc, fun n G _ hrad hncb ↦ ?_⟩⟩
  · let e := Fintype.equivFin V
    let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
    let iso : G' ≃g G := Iso.comap e.symm G
    have hedg : #G'.edgeFinset = #G.edgeFinset := by
      rw [edgeFinset_card, edgeFinset_card]
      exact Fintype.card_congr iso.mapEdgeSet
    have hncb' : ¬ (G'.induce G'.support).IsCompleteBipartite :=
      mt (induceSupportIsoOfIso iso).isCompleteBipartite_iff.mp hncb
    have hfin := h (Fintype.card V) G' (by rwa [hedg, iso.adjSpectralRadius_eq]) hncb'
    rwa [hedg, iso.bookSize_eq] at hfin
  · let G' : SimpleGraph (ULift.{u} (Fin n)) := G.comap Equiv.ulift.{u}
    let iso : G' ≃g G := Iso.comap Equiv.ulift.{u} G
    have hedg : #G'.edgeFinset = #G.edgeFinset := by
      rw [edgeFinset_card, edgeFinset_card]
      exact Fintype.card_congr iso.mapEdgeSet
    have hncb' : ¬ (G'.induce G'.support).IsCompleteBipartite :=
      mt (induceSupportIsoOfIso iso).isCompleteBipartite_iff.mp hncb
    have hu := h (ULift.{u} (Fin n)) G' (by rwa [hedg, iso.adjSpectralRadius_eq]) hncb'
    rwa [hedg, iso.bookSize_eq] at hu

/-- Any constant $c$ witnessing `SimpleGraph.SpectralBookSizeConjecture` must satisfy
$c \le 1 / \sqrt{3}$, as certified by $K_3$ (`#E = 3`, $\rho(K_3) = 2 \ge \sqrt{3}$,
$\mathrm{bk}(K_3) = 1$). -/
theorem le_one_div_sqrt_three_of_spectralBookSize_witness {c : ℝ}
    (hc : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      Real.sqrt (#G.edgeFinset : ℝ) ≤ G.adjSpectralRadius →
      ¬ (G.induce G.support).IsCompleteBipartite →
        c * Real.sqrt (#G.edgeFinset : ℝ) ≤ (G.bookSize : ℝ)) :
    c ≤ 1 / Real.sqrt 3 := by
  let K₃ := completeGraph (Fin 3)
  have hedg : #K₃.edgeFinset = 3 := by decide
  have hrad : Real.sqrt (#K₃.edgeFinset : ℝ) ≤ K₃.adjSpectralRadius := by
    rw [hedg, adjSpectralRadius_completeGraph_fin_three]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hncb : ¬ (K₃.induce K₃.support).IsCompleteBipartite := by
    intro hcb
    have hcf := hcb.cliqueFree_three
    let emb : K₃ ↪g K₃.induce K₃.support :=
      { toFun := fun v ↦ ⟨v, ⟨⟨(v.1 + 1) % 3, by omega⟩, by fin_cases v <;> decide⟩⟩
        inj' := fun a b h ↦ Subtype.mk.inj h
        map_rel_iff' := Iff.rfl }
    have hcfK₃ : K₃.CliqueFree 3 := cliqueFree_of_embedding emb hcf
    exact hcfK₃ Finset.univ ⟨by decide, by decide⟩
  have hbk : K₃.bookSize = 1 := by decide
  have hineq := hc 3 K₃ hrad hncb
  rw [hedg, hbk, Nat.cast_ofNat, Nat.cast_one] at hineq
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rwa [le_div_iff₀ hsqrt_pos]

end SimpleGraph
