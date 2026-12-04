module

public import PaperLib.Combinatorics.SpectralGraph.GroundedSpectrum.EigenvectorPerturbation

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Edge-Isoperimetric Cheeger Inequality, Fiedler Vertex Deletion, and Regular Spectral Expanders

This module connects the induced ungrounded algebraic connectivity $\lambda_2(G[V \setminus S])$ to
global combinatorial expansion and adjacency-spectrum parameters of $G$:

1. **Edge-isoperimetric number**: `PaperLib.SimpleGraph.edgeIsoperimetricNumber G`
   ($i(G) = \min_{1 \le |A| \le |V|/2} |\partial_G A| / |A|$ on nontrivial graphs, $0$ on
   subsingletons), nonnegativity, cut lower bound $i(G) |A| \le |\partial_G A|$ whenever
   $2 |A| \le |V|$, and singleton upper bound $i(G) \le d_G(v)$ (hence $i(G) \le \delta(G)$) for
   $|V| \ge 2$.
2. **Discrete coarea and Mohar–Alon–Milman unnormalized Cheeger inequality**: exact finite-support
   coarea lower bound for nonnegative vertex functions, threshold-median truncation of a unit
   Fiedler eigenvector, and the unnormalized Laplacian Cheeger bound
   $$i(G)^2 \;\le\; 2 \Delta(G) \lambda_2(G), \qquad
     \frac{i(G)^2}{2 \Delta(G)} \;\le\; \lambda_2(G).$$
3. **Fiedler's vertex-deletion inequality**: extending a zero-mean unit Fiedler eigenvector of
   $G[V \setminus S]$ by zero on $S$ preserves zero sum and unit norm on $V$, proving
   $$\lambda_2(G) - \max_{u \notin S} \alpha_u \;\le\; \lambda_2(G[V \setminus S])
     \quad\text{and}\quad
     \lambda_2(G) - |S| \;\le\; \lambda_2(G[V \setminus S]).$$
4. **Regular spectral-expander grounded-Laplacian bounds**: for any $d$-regular graph $G$ whose
   centered adjacency Rayleigh quotient obeys $u^\top A(G) u \le \mu \|u\|_2^2$ for $\sum u = 0$,
   $d - \mu \le \lambda_2(G)$, yielding explicit grounded-Laplacian bounds when $G[V \setminus S]$
   is connected (and automatically ensuring connectedness of $G[V \setminus S]$ whenever
   $|S| < d - \mu$).

## Main definitions

- `PaperLib.SimpleGraph.halfSets`: nonempty vertex subsets $A \subseteq V$ with $2|A| \le |V|$.
- `PaperLib.SimpleGraph.edgeIsoperimetricNumber`: the edge-isoperimetric (Cheeger) number $i(G)$.

## Main results

- `PaperLib.SimpleGraph.halfSets_def`, `PaperLib.SimpleGraph.mem_halfSets`,
  `PaperLib.SimpleGraph.halfSets_nonempty`
- `PaperLib.SimpleGraph.edgeIsoperimetricNumber_def`,
  `PaperLib.SimpleGraph.edgeIsoperimetricNumber_nonneg`,
  `PaperLib.SimpleGraph.edgeIsoperimetricNumber_mul_card_le`,
  `PaperLib.SimpleGraph.edgeIsoperimetricNumber_le_degree`,
  `PaperLib.SimpleGraph.edgeIsoperimetricNumber_le_minDegree`
- `PaperLib.SimpleGraph.two_mul_sum_le_sum_adj_abs_sub_of_cut_ge`,
  `PaperLib.SimpleGraph.exists_median_threshold`,
  `PaperLib.SimpleGraph.edgeIsoperimetricNumber_sq_le_two_mul_maxDegree_mul_algebraicConnectivity`,
  `PaperLib.SimpleGraph.edgeIsoperimetricNumber_sq_div_two_mul_maxDegree_le_algebraicConnectivity`
- `PaperLib.SimpleGraph.algebraicConnectivity_sub_groundedDegree_le_induce`,
  `PaperLib.SimpleGraph.algebraicConnectivity_sub_card_le_induce`,
  `PaperLib.SimpleGraph.connected_induce_of_card_lt_algebraicConnectivity`
- `PaperLib.SimpleGraph.degree_sub_le_algebraicConnectivity_of_regular`,
  `PaperLib.SimpleGraph.groundedMinEigenvalue_singleton_of_regular_spectral_gap`

## References

- Bojan Mohar, *Isoperimetric numbers of graphs*, Journal of Combinatorial Theory, Series B 47
  (1989), 274–291, DOI: `10.1016/0095-8956(89)90029-4`.
- Noga Alon and Vitali D. Milman, *$\lambda_1$, isoperimetric inequalities for graphs, and
  superconcentrators*, Journal of Combinatorial Theory, Series B 38 (1985), 73–88,
  DOI: `10.1016/0095-8956(85)90092-9`.
- Noga Alon, *Eigenvalues and expanders*, Combinatorica 6 (1986), 83–96,
  DOI: `10.1007/bf02579166`.
- Miroslav Fiedler, *Algebraic connectivity of graphs*, Czechoslovak Mathematical Journal 23
  (1973), 298–305, DOI: `10.21136/cmj.1973.101168`.
- Andries E. Brouwer and Willem H. Haemers, *Spectra of Graphs*, Springer (2011),
  DOI: `10.1007/978-1-4614-1939-6`.
-/

public section

open Finset Matrix _root_.SimpleGraph
open scoped BigOperators Matrix

namespace PaperLib.SimpleGraph

/-! ### 1. Edge-Isoperimetric Number (Cheeger Constant) -/

section HalfSets

/-- Collection of nonempty vertex subsets $A \subseteq V$ satisfying $2 |A| \le |V|$. -/
def halfSets (V : Type*) [Fintype V] : Finset (Finset V) :=
  (Finset.univ : Finset (Finset V)).filter fun A ↦ A.Nonempty ∧ 2 * A.card ≤ Fintype.card V

/-- Definitional expansion of `PaperLib.SimpleGraph.halfSets`. -/
theorem halfSets_def (V : Type*) [Fintype V] :
    halfSets V = (Finset.univ : Finset (Finset V)).filter
      fun A ↦ A.Nonempty ∧ 2 * A.card ≤ Fintype.card V := by
  unfold halfSets; rfl

/-- Membership characterization for `PaperLib.SimpleGraph.halfSets`. -/
@[simp]
theorem mem_halfSets {V : Type*} [Fintype V] {A : Finset V} :
    A ∈ halfSets V ↔ A.Nonempty ∧ 2 * A.card ≤ Fintype.card V := by
  simp [halfSets_def]

/-- On any nontrivial finite vertex type (`|V| ≥ 2`), every singleton belongs to `halfSets V`, so
`halfSets V` is nonempty. -/
theorem halfSets_nonempty {V : Type*} [Fintype V] [Nontrivial V] : (halfSets V).Nonempty := by
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card
  exact ⟨{v₀}, mem_halfSets.mpr ⟨Finset.singleton_nonempty v₀, by simpa using hcard⟩⟩

end HalfSets

section Isoperimetric

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Edge-isoperimetric number** $i(G) = \min_{1 \le |A| \le |V|/2} |\partial_G A| / |A|$ on
nontrivial vertex sets (evaluating to $0$ when $|V| \le 1$). -/
noncomputable def edgeIsoperimetricNumber : ℝ :=
  if h : (halfSets V).Nonempty then
    (halfSets V).inf' h fun A ↦ (edgeBoundaryCard G A : ℝ) / (A.card : ℝ)
  else 0

/-- Definitional expansion of `PaperLib.SimpleGraph.edgeIsoperimetricNumber`. -/
theorem edgeIsoperimetricNumber_def :
    edgeIsoperimetricNumber G =
      if h : (halfSets V).Nonempty then
        (halfSets V).inf' h fun A ↦ (edgeBoundaryCard G A : ℝ) / (A.card : ℝ)
      else 0 := by
  unfold edgeIsoperimetricNumber; rfl

/-- The edge-isoperimetric number $i(G)$ is nonnegative for every finite graph. -/
theorem edgeIsoperimetricNumber_nonneg : 0 ≤ edgeIsoperimetricNumber G := by
  rw [edgeIsoperimetricNumber_def]
  split_ifs with h
  · exact Finset.le_inf' h _ fun A _ ↦ by positivity
  · exact le_rfl

/-- Cut lower bound: for every subset $A \subseteq V$ satisfying $2 |A| \le |V|$,
$i(G) |A| \le |\partial_G A|$. -/
theorem edgeIsoperimetricNumber_mul_card_le {A : Finset V} (hA : 2 * A.card ≤ Fintype.card V) :
    edgeIsoperimetricNumber G * (A.card : ℝ) ≤ (edgeBoundaryCard G A : ℝ) := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp
  · have hmem : A ∈ halfSets V := mem_halfSets.mpr ⟨hAne, hA⟩
    have hne : (halfSets V).Nonempty := ⟨A, hmem⟩
    have hinf : edgeIsoperimetricNumber G ≤ (edgeBoundaryCard G A : ℝ) / (A.card : ℝ) := by
      rw [edgeIsoperimetricNumber_def]
      simp only [hne, ↓reduceDIte]
      exact Finset.inf'_le _ hmem
    have hpos : (0 : ℝ) < A.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hAne)
    exact (le_div_iff₀ hpos).mp hinf

/-- On any nontrivial finite vertex type (`|V| ≥ 2`), $i(G) \le d_G(v)$ for every vertex $v$. -/
theorem edgeIsoperimetricNumber_le_degree [Nontrivial V] (v : V) :
    edgeIsoperimetricNumber G ≤ (G.degree v : ℝ) := by
  have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hle := edgeIsoperimetricNumber_mul_card_le G (A := {v}) (by simpa using hcard)
  simpa using hle

/-- On any nontrivial finite vertex type (`|V| ≥ 2`), $i(G) \le \delta(G)$ (`G.minDegree`). -/
theorem edgeIsoperimetricNumber_le_minDegree [Nontrivial V] :
    edgeIsoperimetricNumber G ≤ (G.minDegree : ℝ) := by
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  rw [hv]
  exact edgeIsoperimetricNumber_le_degree G v

end Isoperimetric

/-! ### 2. Discrete Coarea and Unnormalized Laplacian Cheeger Inequality -/

section UnnormalizedCheeger

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Discrete Coarea Lower Bound**: if $\phi : V \to \mathbb{R}$ is nonnegative and $c \ge 0$
satisfies $c |A| \le |\partial_G A|$ for every nonempty subset $A \subseteq \{v : 0 < \phi(v)\}$,
then $2 c \sum_v \phi(v) \le \sum_{u, w} \mathbf{1}_{u \sim_G w} |\phi(u) - \phi(w)|$. -/
theorem two_mul_sum_le_sum_adj_abs_sub_of_cut_ge (c : ℝ) :
    ∀ {φ : V → ℝ}, (∀ v, 0 ≤ φ v) →
      (∀ A : Finset V, A.Nonempty → (∀ v ∈ A, 0 < φ v) →
        c * (A.card : ℝ) ≤ (edgeBoundaryCard G A : ℝ)) →
      2 * c * ∑ v : V, φ v ≤
        ∑ u : V, ∑ w : V, if G.Adj u w then |φ u - φ w| else 0 := by
  have hind : ∀ n : ℕ, ∀ {φ : V → ℝ}, #(Finset.univ.filter fun v ↦ 0 < φ v) = n →
      (∀ v, 0 ≤ φ v) →
      (∀ A : Finset V, A.Nonempty → (∀ v ∈ A, 0 < φ v) →
        c * (A.card : ℝ) ≤ (edgeBoundaryCard G A : ℝ)) →
      2 * c * ∑ v : V, φ v ≤
        ∑ u : V, ∑ w : V, if G.Adj u w then |φ u - φ w| else 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro φ hn hφ_nn hcut
      let A : Finset V := Finset.univ.filter fun v ↦ 0 < φ v
      rcases A.eq_empty_or_nonempty with hA_emp | hA_ne
      · have hφ0 : ∀ v, φ v = 0 := fun v ↦ by
          have hnot : v ∉ A := hA_emp ▸ Finset.notMem_empty v
          have hle : ¬0 < φ v := fun hp ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hp⟩)
          exact le_antisymm (le_of_not_gt hle) (hφ_nn v)
        simp [hφ0]
      · obtain ⟨vmin, hvminA, hvmin_le⟩ := Finset.exists_min_image A φ hA_ne
        let m : ℝ := φ vmin
        have hm_pos : 0 < m := (Finset.mem_filter.mp hvminA).2
        let ψ : V → ℝ := fun v ↦ if v ∈ A then φ v - m else 0
        have hψ_nn : ∀ v, 0 ≤ ψ v := fun v ↦ by
          by_cases hv : v ∈ A
          · simp only [ψ, hv, ↓reduceIte, sub_nonneg]
            exact hvmin_le v hv
          · simp [ψ, hv]
        have hφ_decomp : ∀ v, φ v = ψ v + (if v ∈ A then m else 0) := fun v ↦ by
          by_cases hv : v ∈ A
          · simp [ψ, hv]
          · have hle : ¬0 < φ v := fun hp ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hp⟩)
            have h0 : φ v = 0 := le_antisymm (le_of_not_gt hle) (hφ_nn v)
            simp [ψ, hv, h0]
        have hsupp_ssub : (Finset.univ.filter fun v ↦ 0 < ψ v) ⊂ A := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨vmin, hvminA, ?_⟩
            simp [ψ, hvminA, m]
          · intro v hv
            by_contra hvA
            have hp := (Finset.mem_filter.mp hv).2
            simp [ψ, hvA] at hp
        have hk_lt : #(Finset.univ.filter fun v ↦ 0 < ψ v) < n := by
          rw [← hn]
          exact Finset.card_lt_card hsupp_ssub
        have hcut_ψ : ∀ B : Finset V, B.Nonempty → (∀ v ∈ B, 0 < ψ v) →
            c * (B.card : ℝ) ≤ (edgeBoundaryCard G B : ℝ) := fun B hB hBψ ↦
          hcut B hB fun v hv ↦
            (Finset.mem_filter.mp (hsupp_ssub.subset
              (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hBψ v hv⟩))).2
        have hih := ih _ hk_lt rfl hψ_nn hcut_ψ
        have habs_split : ∀ u w : V,
            |φ u - φ w| = |ψ u - ψ w| +
              m * |(if u ∈ A then (1 : ℝ) else 0) - (if w ∈ A then 1 else 0)| := by
          intro u w
          rw [hφ_decomp u, hφ_decomp w]
          by_cases hu : u ∈ A <;> by_cases hw : w ∈ A
          · simp [hu, hw]
          · have hψw : ψ w = 0 := by simp [ψ, hw]
            have hψu : 0 ≤ ψ u := hψ_nn u
            simp only [hu, hw, ↓reduceIte, hψw, add_zero, sub_zero, abs_one, mul_one]
            rw [abs_of_nonneg (by linarith), abs_of_nonneg hψu]
          · have hψu : ψ u = 0 := by simp [ψ, hu]
            have hψw : 0 ≤ ψ w := hψ_nn w
            simp only [hu, hw, ↓reduceIte, hψu, add_zero, zero_sub, abs_neg, abs_one, mul_one]
            rw [abs_of_nonneg (by linarith), abs_of_nonneg hψw]
          · simp [hu, hw]
        have hcut_sum : ∑ u : V, ∑ w : V,
            (if G.Adj u w then
              |(if u ∈ A then (1 : ℝ) else 0) - (if w ∈ A then 1 else 0)| else 0) =
            2 * (edgeBoundaryCard G A : ℝ) := by
          rw [← Fintype.sum_prod_type']
          have hpair : ∀ p : V × V,
              (if G.Adj p.1 p.2 then
                |(if p.1 ∈ A then (1 : ℝ) else 0) - (if p.2 ∈ A then 1 else 0)| else 0) =
                (if p ∈ (A ×ˢ Aᶜ).filter (fun q ↦ G.Adj q.1 q.2) then (1 : ℝ) else 0) +
                (if p ∈ (Aᶜ ×ˢ A).filter (fun q ↦ G.Adj q.1 q.2) then (1 : ℝ) else 0) := by
            rintro ⟨u, w⟩
            by_cases hadj : G.Adj u w <;> by_cases hu : u ∈ A <;> by_cases hw : w ∈ A <;>
              simp [hadj, hu, hw]
          have hswap : #((Aᶜ ×ˢ A).filter fun q : V × V ↦ G.Adj q.1 q.2) =
              edgeBoundaryCard G A := by
            have heq_set : (Aᶜ ×ˢ A) = (Aᶜ ×ˢ Aᶜᶜ) := by rw [compl_compl]
            rw [heq_set, ← edgeBoundaryCard_def, edgeBoundaryCard_compl]
          simp_rw [hpair, Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
            Finset.univ_inter]
          rw [← edgeBoundaryCard_def, hswap]
          ring
        have hrhs : (∑ u : V, ∑ w : V, if G.Adj u w then |φ u - φ w| else 0) =
            (∑ u : V, ∑ w : V, if G.Adj u w then |ψ u - ψ w| else 0) +
              m * (2 * (edgeBoundaryCard G A : ℝ)) := by
          have hterm : ∀ u w : V, (if G.Adj u w then |φ u - φ w| else 0) =
              (if G.Adj u w then |ψ u - ψ w| else 0) +
                m * (if G.Adj u w then
                  |(if u ∈ A then (1 : ℝ) else 0) - (if w ∈ A then 1 else 0)| else 0) := by
            intro u w
            by_cases hadj : G.Adj u w
            · simp [hadj, habs_split u w]
            · simp [hadj]
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [hcut_sum]
        have hlhs : ∑ v : V, φ v = (∑ v : V, ψ v) + m * (A.card : ℝ) := by
          have hsum_A : (∑ v : V, if v ∈ A then m else 0) = m * (A.card : ℝ) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
              Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          calc ∑ v : V, φ v
              = ∑ v : V, (ψ v + if v ∈ A then m else 0) :=
                Finset.sum_congr rfl fun v _ ↦ hφ_decomp v
            _ = (∑ v : V, ψ v) + m * (A.card : ℝ) := by
                rw [Finset.sum_add_distrib, hsum_A]
        have hA_cut : c * (A.card : ℝ) ≤ (edgeBoundaryCard G A : ℝ) :=
          hcut A hA_ne fun v hv ↦ (Finset.mem_filter.mp hv).2
        have hm_cut : 2 * c * (m * (A.card : ℝ)) ≤ m * (2 * (edgeBoundaryCard G A : ℝ)) := by
          nlinarith
        rw [hlhs, hrhs]
        linarith
  intro φ hnn hcut
  exact hind _ rfl hnn hcut

omit [DecidableEq V] in
/-- Existence of a finite-type median threshold $m$: for any $f : V \to \mathbb{R}$ on a nonempty
finite type $V$, there exists $m \in \mathbb{R}$ with $2 \cdot \#\{v : m < f(v)\} \le |V|$ and
$2 \cdot \#\{v : f(v) < m\} \le |V|$. -/
theorem exists_median_threshold [Nonempty V] (f : V → ℝ) :
    ∃ m : ℝ, 2 * #(Finset.univ.filter fun v ↦ m < f v) ≤ Fintype.card V ∧
      2 * #(Finset.univ.filter fun v ↦ f v < m) ≤ Fintype.card V := by
  classical
  let T : Finset V := Finset.univ.filter fun v ↦
    2 * #(Finset.univ.filter fun u ↦ f v < f u) ≤ Fintype.card V
  obtain ⟨vmax, _, hvmax⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hT_ne : T.Nonempty := by
    refine ⟨vmax, Finset.mem_filter.mpr ⟨Finset.mem_univ vmax, ?_⟩⟩
    have hemp : (Finset.univ.filter fun u ↦ f vmax < f u) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      exact not_lt_of_ge (hvmax u (Finset.mem_univ u)) (Finset.mem_filter.mp hu).2
    simp [hemp]
  obtain ⟨vmed, hvmedT, hvmed_min⟩ := Finset.exists_min_image T f hT_ne
  refine ⟨f vmed, (Finset.mem_filter.mp hvmedT).2, ?_⟩
  by_contra hlt
  push Not at hlt
  let Lset : Finset V := Finset.univ.filter fun u ↦ f u < f vmed
  have hltL : Fintype.card V < 2 * Lset.card := hlt
  have hL_le : Lset.card ≤ Fintype.card V := Lset.card_le_univ
  have hL_ne : Lset.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v', hv'L, hv'_max⟩ := Finset.exists_max_image Lset f hL_ne
  have hfv' : f v' < f vmed := (Finset.mem_filter.mp hv'L).2
  have hsub : (Finset.univ.filter fun u ↦ f v' < f u) ⊆ Lsetᶜ := by
    intro u hu
    rw [Finset.mem_compl]
    intro huL
    exact not_lt_of_ge (hv'_max u huL) (Finset.mem_filter.mp hu).2
  have hcard_le : #(Finset.univ.filter fun u ↦ f v' < f u) ≤ (Lsetᶜ).card :=
    Finset.card_le_card hsub
  rw [Finset.card_compl] at hcard_le
  have hv'_memT : v' ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ v', by omega⟩
  exact not_le_of_gt hfv' (hvmed_min v' hv'_memT)

private lemma truncated_rayleigh_and_degree_bounds
    {h : V → ℝ} {t : ℝ}
    (hh_eig : G.lapMatrix ℝ *ᵥ h = G.algebraicConnectivity • h)
    (ht_nonpos : t ≤ 0) :
    let g : V → ℝ := fun v ↦ max (h v - t) 0
    let pairs : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2
    (∑ p ∈ pairs, (g p.1 + g p.2) ^ 2 ≤ 4 * (G.maxDegree : ℝ) * ∑ v : V, g v ^ 2) ∧
      (∑ p ∈ pairs, (g p.1 - g p.2) ^ 2 ≤ 2 * G.algebraicConnectivity * ∑ v : V, g v ^ 2) := by
  intro g pairs
  have hg_nn : ∀ v, 0 ≤ g v := fun v ↦ le_max_right _ _
  have hsum_plus : ∑ p ∈ pairs, (g p.1 + g p.2) ^ 2 ≤
      4 * (G.maxDegree : ℝ) * ∑ v : V, g v ^ 2 := by
    have hstep : ∑ p ∈ pairs, (g p.1 + g p.2) ^ 2 ≤
        ∑ p ∈ pairs, (2 * g p.1 ^ 2 + 2 * g p.2 ^ 2) :=
      Finset.sum_le_sum fun p _ ↦ by
        have hsq : 0 ≤ (g p.1 - g p.2) ^ 2 := sq_nonneg _
        linarith
    have hsymm_sum : ∑ p ∈ pairs, (2 * g p.1 ^ 2 + 2 * g p.2 ^ 2) =
        4 * ∑ u : V, (G.degree u : ℝ) * g u ^ 2 := by
      have h1 : ∑ p ∈ pairs, g p.1 ^ 2 = ∑ u : V, (G.degree u : ℝ) * g u ^ 2 := by
        dsimp only [pairs]
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        dsimp only
        have heq_sum : (∑ y : V, if G.Adj u y then g u ^ 2 else 0) =
            (∑ y : V, if G.Adj u y then (1 : ℝ) else 0) * g u ^ 2 := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> ring
        rw [heq_sum, G.degree_eq_sum_if_adj (R := ℝ)]
      have h2 : ∑ p ∈ pairs, g p.2 ^ 2 = ∑ w : V, (G.degree w : ℝ) * g w ^ 2 := by
        simp only [pairs, Finset.sum_filter]
        rw [Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have hadj_sw : (∑ u : V, if G.Adj u w then g w ^ 2 else 0) =
            (∑ u : V, if G.Adj w u then 1 else 0) * g w ^ 2 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          by_cases hwu : G.Adj w u
          · simp [hwu, hwu.symm]
          · have huw : ¬G.Adj u w := fun hw ↦ hwu hw.symm
            simp [hwu, huw]
        rw [hadj_sw, G.degree_eq_sum_if_adj (R := ℝ)]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2]
      ring
    have hdeg_le : ∑ u : V, (G.degree u : ℝ) * g u ^ 2 ≤
        (G.maxDegree : ℝ) * ∑ u : V, g u ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun u _ ↦
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (G.degree_le_maxDegree u)) (sq_nonneg _)
    linarith
  have hsum_minus : ∑ p ∈ pairs, (g p.1 - g p.2) ^ 2 ≤
      2 * G.algebraicConnectivity * ∑ v : V, g v ^ 2 := by
    have hlip : ∀ u w : V, (g u - g w) ^ 2 ≤ (g u - g w) * (h u - h w) := fun u w ↦ by
      simp only [g]
      rcases le_total (h u - t) 0 with hu | hu <;>
        rcases le_total (h w - t) 0 with hw | hw
      · simp [max_eq_right hu, max_eq_right hw]
      · rw [max_eq_right hu, max_eq_left hw]; nlinarith
      · rw [max_eq_left hu, max_eq_right hw]; nlinarith
      · rw [max_eq_left hu, max_eq_left hw]; nlinarith
    have hquad_gh : (∑ p ∈ pairs, (g p.1 - g p.2) * (h p.1 - h p.2)) =
        2 * (g ⬝ᵥ (G.lapMatrix ℝ *ᵥ h)) := by
      have hexp : g ⬝ᵥ (G.lapMatrix ℝ *ᵥ h) =
          ∑ u : V, g u * ∑ w ∈ G.neighborFinset u, (h u - h w) := by
        simp only [dotProduct, G.lapMatrix_mulVec_apply']
      have hpair_gh : ∑ p ∈ pairs, (g p.1 - g p.2) * (h p.1 - h p.2) =
          (∑ p ∈ pairs, g p.1 * (h p.1 - h p.2)) +
            (∑ p ∈ pairs, g p.2 * (h p.2 - h p.1)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ ↦ by ring
      have hp1 : ∑ p ∈ pairs, g p.1 * (h p.1 - h p.2) =
          ∑ u : V, g u * ∑ w ∈ G.neighborFinset u, (h u - h w) := by
        dsimp only [pairs]
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        dsimp only
        rw [Finset.mul_sum, ← Finset.sum_filter]
        have hnb : Finset.univ.filter (fun w ↦ G.Adj u w) = G.neighborFinset u := by
          ext w; simp [mem_neighborFinset]
        rw [hnb]
      have hp2 : ∑ p ∈ pairs, g p.2 * (h p.2 - h p.1) =
          ∑ p ∈ pairs, g p.1 * (h p.1 - h p.2) := by
        refine Finset.sum_bij (fun p _ ↦ (p.2, p.1))
          (fun ⟨_, _⟩ hp ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.symm⟩)
          (fun ⟨_, _⟩ _ ⟨_, _⟩ _ he ↦ Prod.ext (Prod.mk.inj he).2 (Prod.mk.inj he).1)
          (fun ⟨u, w⟩ hp ↦ ⟨(w, u), Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.symm⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hpair_gh, hp2, hp1, hexp]
      ring
    have hgh_le : g ⬝ᵥ h ≤ ∑ v : V, g v ^ 2 := by
      refine Finset.sum_le_sum fun v _ ↦ ?_
      rcases le_total (h v - t) 0 with hv | hv
      · simp [g, max_eq_right hv]
      · have hgv : g v = h v - t := max_eq_left hv
        nlinarith [hg_nn v]
    have hac_nn : 0 ≤ G.algebraicConnectivity := algebraicConnectivity_nonneg G
    calc ∑ p ∈ pairs, (g p.1 - g p.2) ^ 2
        ≤ ∑ p ∈ pairs, (g p.1 - g p.2) * (h p.1 - h p.2) :=
          Finset.sum_le_sum fun p _ ↦ hlip p.1 p.2
      _ = 2 * (g ⬝ᵥ (G.lapMatrix ℝ *ᵥ h)) := hquad_gh
      _ = 2 * (G.algebraicConnectivity * (g ⬝ᵥ h)) := by
          rw [hh_eig, dotProduct_smul, smul_eq_mul]
      _ ≤ 2 * (G.algebraicConnectivity * ∑ v : V, g v ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgh_le hac_nn) zero_le_two
      _ = 2 * G.algebraicConnectivity * ∑ v : V, g v ^ 2 := by ring
  exact ⟨hsum_plus, hsum_minus⟩

/-- **Mohar–Alon–Milman Unnormalized Laplacian Cheeger Inequality (Product Form)**: for every
finite simple graph $G$,
$$i(G)^2 \;\le\; 2 \Delta(G) \lambda_2(G).$$ -/
theorem edgeIsoperimetricNumber_sq_le_two_mul_maxDegree_mul_algebraicConnectivity :
    edgeIsoperimetricNumber G ^ 2 ≤
      2 * (G.maxDegree : ℝ) * G.algebraicConnectivity := by
  by_cases hnt : Nontrivial V
  · obtain ⟨f₀, hf₀_norm, hf₀_sum, hf₀_eig⟩ := exists_unit_eigenvector_algebraicConnectivity G
    obtain ⟨m₀, hm₀_gt, hm₀_lt⟩ := exists_median_threshold f₀
    have hexists_h : ∃ (h : V → ℝ) (t : ℝ),
        (∑ v : V, h v ^ 2) = 1 ∧ (∑ v : V, h v) = 0 ∧
        G.lapMatrix ℝ *ᵥ h = G.algebraicConnectivity • h ∧
        t ≤ 0 ∧ 2 * #(Finset.univ.filter fun v ↦ t < h v) ≤ Fintype.card V := by
      rcases le_or_gt m₀ 0 with hm₀ | hm₀
      · exact ⟨f₀, m₀, hf₀_norm, hf₀_sum, hf₀_eig, hm₀, hm₀_gt⟩
      · refine ⟨-f₀, -m₀, by simpa using hf₀_norm, by simp [hf₀_sum],
          by rw [mulVec_neg, hf₀_eig, smul_neg], by linarith, ?_⟩
        have heq_set : (Finset.univ.filter fun v ↦ -m₀ < (-f₀) v) =
            (Finset.univ.filter fun v ↦ f₀ v < m₀) := by
          ext v; simp [neg_lt_neg_iff]
        rwa [heq_set]
    obtain ⟨h, t, hh_norm, hh_sum, hh_eig, ht_nonpos, ht_card⟩ := hexists_h
    let g : V → ℝ := fun v ↦ max (h v - t) 0
    have hg_nn : ∀ v, 0 ≤ g v := fun v ↦ le_max_right _ _
    have hg_pos : 0 < ∑ v : V, g v ^ 2 := by
      by_contra hle
      push Not at hle
      have hg0 : ∀ v, g v = 0 := fun v ↦ by
        have hv2 : g v ^ 2 ≤ 0 :=
          (Finset.single_le_sum (fun u _ ↦ sq_nonneg (g u)) (Finset.mem_univ v)).trans hle
        exact sq_eq_zero_iff.mp (le_antisymm hv2 (sq_nonneg _))
      have hh_nonpos : ∀ v, h v ≤ 0 := fun v ↦ by
        have h1 : h v - t ≤ g v := le_max_left _ _
        linarith [hg0 v]
      have hh0 : ∀ v, h v = 0 := fun v ↦ by
        by_contra hne
        have hlt : h v < 0 := lt_of_le_of_ne (hh_nonpos v) hne
        have hsum_neg : ∑ u : V, h u < 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
          have her : ∑ u ∈ Finset.univ.erase v, h u ≤ 0 :=
            Finset.sum_nonpos fun u _ ↦ hh_nonpos u
          linarith
        linarith
      simp [hh0] at hh_norm
    let φ : V → ℝ := fun v ↦ g v ^ 2
    have hcoarea := two_mul_sum_le_sum_adj_abs_sub_of_cut_ge G (edgeIsoperimetricNumber G)
      (φ := φ) (fun v ↦ sq_nonneg (g v)) (fun A _ hApos ↦ by
        have hsub : A ⊆ Finset.univ.filter (fun v ↦ t < h v) := by
          intro v hv
          have hp : 0 < g v ^ 2 := hApos v hv
          have hgv : 0 < g v := by
            by_contra hng
            push Not at hng
            have hz : g v = 0 := le_antisymm hng (hg_nn v)
            simp [hz] at hp
          have hht : 0 < h v - t := by
            by_contra hle
            push Not at hle
            have hz : g v = 0 := max_eq_right hle
            linarith
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, by linarith⟩
        exact edgeIsoperimetricNumber_mul_card_le G
          ((Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)).trans ht_card))
    let pairs : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2
    have hcs : (∑ u : V, ∑ w : V, if G.Adj u w then |φ u - φ w| else 0) ^ 2 ≤
        (∑ p ∈ pairs, (g p.1 - g p.2) ^ 2) * (∑ p ∈ pairs, (g p.1 + g p.2) ^ 2) := by
      have hlhs_eq : (∑ u : V, ∑ w : V, if G.Adj u w then |φ u - φ w| else 0) =
          ∑ p ∈ pairs, |g p.1 - g p.2| * (g p.1 + g p.2) := by
        rw [← Fintype.sum_prod_type', Finset.sum_filter]
        refine Finset.sum_congr rfl fun ⟨u, w⟩ _ ↦ ?_
        by_cases hadj : G.Adj u w
        · have hdiff : |g u ^ 2 - g w ^ 2| = |g u - g w| * (g u + g w) := by
            have hfac : g u ^ 2 - g w ^ 2 = (g u - g w) * (g u + g w) := by ring
            rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (hg_nn u) (hg_nn w))]
          simp [φ, hadj, hdiff]
        · simp [hadj]
      rw [hlhs_eq]
      simpa [sq_abs] using
        Finset.sum_mul_sq_le_sq_mul_sq pairs (fun p ↦ |g p.1 - g p.2|) (fun p ↦ g p.1 + g p.2)
    have ⟨hsum_plus, hsum_minus⟩ := truncated_rayleigh_and_degree_bounds G hh_eig ht_nonpos
    have hlhs_nn : 0 ≤ 2 * edgeIsoperimetricNumber G * ∑ v : V, g v ^ 2 :=
      mul_nonneg (mul_nonneg zero_le_two (edgeIsoperimetricNumber_nonneg G)) hg_pos.le
    have hsq_all : (2 * edgeIsoperimetricNumber G * ∑ v : V, g v ^ 2) ^ 2 ≤
        (2 * G.algebraicConnectivity * ∑ v : V, g v ^ 2) *
          (4 * (G.maxDegree : ℝ) * ∑ v : V, g v ^ 2) := by
      refine (pow_le_pow_left₀ hlhs_nn hcoarea 2).trans (hcs.trans ?_)
      exact mul_le_mul hsum_minus hsum_plus
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (mul_nonneg (mul_nonneg zero_le_two (algebraicConnectivity_nonneg G)) hg_pos.le)
    have hpos4 : 0 < 4 * (∑ v : V, g v ^ 2) ^ 2 := by positivity
    nlinarith
  · have hno : ¬(halfSets V).Nonempty := by
      rintro ⟨A, hA⟩
      obtain ⟨hAne, hAcard⟩ := mem_halfSets.mp hA
      have h1 : 1 ≤ A.card := Finset.Nonempty.card_pos hAne
      have h2 : 2 ≤ Fintype.card V := by omega
      exact hnt (Fintype.one_lt_card_iff_nontrivial.mp h2)
    have hi0 : edgeIsoperimetricNumber G = 0 := by
      rw [edgeIsoperimetricNumber_def]; simp [hno]
    rw [hi0, zero_pow (by decide)]
    exact mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (algebraicConnectivity_nonneg G)

/-- **Mohar–Alon–Milman Unnormalized Laplacian Cheeger Inequality (Quotient Form)**: for every
finite simple graph $G$,
$$\frac{i(G)^2}{2 \Delta(G)} \;\le\; \lambda_2(G).$$ -/
theorem edgeIsoperimetricNumber_sq_div_two_mul_maxDegree_le_algebraicConnectivity :
    edgeIsoperimetricNumber G ^ 2 / (2 * (G.maxDegree : ℝ)) ≤ G.algebraicConnectivity := by
  by_cases hdeg : G.maxDegree = 0
  · simp only [hdeg, Nat.cast_zero, mul_zero, div_zero]
    exact algebraicConnectivity_nonneg G
  · have hpos : (0 : ℝ) < 2 * (G.maxDegree : ℝ) := by
      have hm : 0 < G.maxDegree := Nat.pos_of_ne_zero hdeg
      positivity
    rw [div_le_iff₀ hpos, mul_comm]
    exact edgeIsoperimetricNumber_sq_le_two_mul_maxDegree_mul_algebraicConnectivity G

end UnnormalizedCheeger

/-! ### 3. Fiedler's Vertex-Deletion Inequality and Regular Expander Bridge -/

section FiedlerAndRegular

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Sharp Fiedler Vertex-Deletion Inequality**: if $|V \setminus S| \ge 2$ and $\alpha_{\max}$
bounds all grounded degrees $\alpha_u = |N_G(u) \cap S|$ for $u \notin S$, then
$$\lambda_2(G) - \alpha_{\max} \;\le\; \lambda_2(G[V \setminus S]).$$ -/
theorem algebraicConnectivity_sub_groundedDegree_le_induce {S : Finset V}
    [Nontrivial {v : V // v ∉ S}] {αmax : ℝ}
    (hα : ∀ u : {v : V // v ∉ S}, (groundedDegree G S u.1 : ℝ) ≤ αmax) :
    G.algebraicConnectivity - αmax ≤ (G.induce {v : V | v ∉ S}).algebraicConnectivity := by
  let H := G.induce {v : V | v ∉ S}
  obtain ⟨u, hu_norm, hu_sum, hu_eig⟩ := exists_unit_eigenvector_algebraicConnectivity H
  let uExt : V → ℝ := fun v ↦ if hv : v ∉ S then u ⟨v, hv⟩ else 0
  have hsumV : ∀ f : V → ℝ, (∀ v ∈ S, f v = 0) →
      ∑ v : V, f v = ∑ x : {v : V // v ∉ S}, f x.1 := fun f hf ↦ by
    rw [← Finset.sum_compl_add_sum S, Finset.sum_eq_zero (fun v hv ↦ hf v hv), add_zero]
    exact Finset.sum_bij (fun v hv ↦ ⟨v, Finset.mem_compl.mp hv⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun b _ ↦ ⟨b.1, Finset.mem_compl.mpr b.2, rfl⟩)
      (fun _ _ ↦ rfl)
  have huExt_sub : ∀ x : {v : V // v ∉ S}, uExt x.1 = u x := fun x ↦ by simp [uExt, x.2]
  have huExt_S : ∀ v ∈ S, uExt v = 0 := fun v hv ↦ by simp [uExt, hv]
  have huExt_sum0 : ∑ v : V, uExt v = 0 := by
    rw [hsumV uExt huExt_S]
    exact (Finset.sum_congr rfl fun x _ ↦ huExt_sub x).trans hu_sum
  have huExt_norm1 : ∑ v : V, uExt v ^ 2 = 1 := by
    rw [hsumV (fun v ↦ uExt v ^ 2) (fun v hv ↦ by simp [huExt_S v hv])]
    exact (Finset.sum_congr rfl fun x _ ↦ by rw [huExt_sub x]).trans hu_norm
  have hquad_eq : uExt ⬝ᵥ (G.lapMatrix ℝ *ᵥ uExt) =
      u ⬝ᵥ (dirichletLapMatrix ℝ G S *ᵥ u) := by
    rw [dotProduct, dotProduct, hsumV _ (fun v hv ↦ by rw [huExt_S v hv, zero_mul])]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [huExt_sub x]
    congr 1
    simp only [mulVec, dotProduct]
    rw [hsumV (fun w ↦ G.lapMatrix ℝ x.1 w * uExt w)
      (fun v hv ↦ by rw [huExt_S v hv, mul_zero])]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [huExt_sub y, dirichletLapMatrix_apply]
  have hfiedler := algebraicConnectivity_mul_sum_sq_le_lapMatrix G huExt_sum0
  rw [huExt_norm1, mul_one, hquad_eq, dotProduct_dirichletLapMatrix_mulVec G S u,
    hu_eig, dotProduct_smul, smul_eq_mul] at hfiedler
  have hu_dot1 : u ⬝ᵥ u = 1 := by simpa [dotProduct, sq] using hu_norm
  rw [hu_dot1, mul_one] at hfiedler
  have hdiag_le : ∑ x : {v : V // v ∉ S}, (groundedDegree G S x.1 : ℝ) * u x ^ 2 ≤ αmax := by
    calc ∑ x : {v : V // v ∉ S}, (groundedDegree G S x.1 : ℝ) * u x ^ 2
        ≤ ∑ x : {v : V // v ∉ S}, αmax * u x ^ 2 :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right (hα x) (sq_nonneg _)
      _ = αmax * ∑ x, u x ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = αmax := by rw [hu_norm, mul_one]
  linarith

omit [DecidableRel G.Adj] in
/-- **Fiedler's Vertex-Deletion Algebraic-Connectivity Bound**: deleting any vertex subset $S$ with
$|V \setminus S| \ge 2$ decreases algebraic connectivity by at most $|S|$:
$$\lambda_2(G) - |S| \;\le\; \lambda_2(G[V \setminus S]).$$ -/
theorem algebraicConnectivity_sub_card_le_induce (S : Finset V)
    [Nontrivial {v : V // v ∉ S}] :
    G.algebraicConnectivity - (S.card : ℝ) ≤
      (G.induce {v : V | v ∉ S}).algebraicConnectivity :=
  by
    classical
    exact algebraicConnectivity_sub_groundedDegree_le_induce G fun u ↦
      Nat.cast_le.mpr (groundedDegree_le_card G S u.1)

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- If $|V \setminus S| \ge 2$ and $|S| < \lambda_2(G)$, then the ungrounded subgraph
$G[V \setminus S]$ is automatically connected. -/
theorem connected_induce_of_card_lt_algebraicConnectivity {S : Finset V}
    [Nontrivial {v : V // v ∉ S}] (hlt : (S.card : ℝ) < G.algebraicConnectivity) :
    (G.induce {v : V | v ∉ S}).Connected := by
  classical
  rw [← algebraicConnectivity_pos_iff_connected]
  have hle := algebraicConnectivity_sub_card_le_induce G S
  linarith

omit [DecidableEq V] in
/-- **Regular Graph Adjacency-to-Laplacian Spectral Bridge**: if $G$ is $d$-regular on a nontrivial
vertex set and every zero-sum vector $u$ satisfies $u \bulletᵥ (A(G) *ᵥ u) \le \mu \|u\|_2^2$, then
$d - \mu \le \lambda_2(G)$. -/
theorem degree_sub_le_algebraicConnectivity_of_regular [Nontrivial V] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) {μ : ℝ}
    (hadj : ∀ u : V → ℝ, ∑ v : V, u v = 0 → u ⬝ᵥ (G.adjMatrix ℝ *ᵥ u) ≤ μ * ∑ v : V, u v ^ 2) :
    (d : ℝ) - μ ≤ G.algebraicConnectivity := by
  classical
  obtain ⟨u, hu_norm, hu_sum, hu_eig⟩ := exists_unit_eigenvector_algebraicConnectivity G
  have hu_dot1 : u ⬝ᵥ u = 1 := by simpa [dotProduct, sq] using hu_norm
  have hlap : u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) = G.algebraicConnectivity := by
    rw [hu_eig, dotProduct_smul, smul_eq_mul, hu_dot1, mul_one]
  have hdeg : u ⬝ᵥ (G.degMatrix ℝ *ᵥ u) = (d : ℝ) := by
    rw [G.dotProduct_mulVec_degMatrix]
    have hconst : ∀ v : V, (G.degree v : ℝ) * u v * u v = (d : ℝ) * u v ^ 2 := fun v ↦ by
      rw [hreg.degree_eq v]
      ring
    simp_rw [hconst, ← Finset.mul_sum, hu_norm, mul_one]
  have hdiff : u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) =
      u ⬝ᵥ (G.degMatrix ℝ *ᵥ u) - u ⬝ᵥ (G.adjMatrix ℝ *ᵥ u) := by
    rw [lapMatrix, sub_mulVec, dotProduct_sub]
  have hadj_u := hadj u hu_sum
  rw [hu_norm, mul_one] at hadj_u
  linarith

/-- **Deterministic Spectral-Expander Grounded-Laplacian Sandwich**: for any $d$-regular graph $G$
on $|V| \ge 3$ vertices whose centered adjacency Rayleigh quotient is bounded above by $\mu$ with
$1 < (d : \mathbb{R}) - \mu$, grounding any single vertex $s \in V$ yields a connected ungrounded
subgraph and satisfies
$$\frac{d}{|V| - 1} \left(1 - \frac{2 \sqrt{d}}{(d : \mathbb{R}) - \mu - 1}\right)
  \;\le\; \lambda(L_g(G, \{s\})) \;\le\; \frac{d}{|V| - 1}.$$ -/
theorem groundedMinEigenvalue_singleton_of_regular_spectral_gap {d : ℕ}
    (hV : 3 ≤ Fintype.card V) (hreg : G.IsRegularOfDegree d) {μ : ℝ}
    (hgap : 1 < (d : ℝ) - μ)
    (hadj : ∀ u : V → ℝ, ∑ v : V, u v = 0 → u ⬝ᵥ (G.adjMatrix ℝ *ᵥ u) ≤ μ * ∑ v : V, u v ^ 2)
    (s : V) :
    (d : ℝ) / (Fintype.card V - 1 : ℝ) *
        (1 - 2 * Real.sqrt (d : ℝ) / ((d : ℝ) - μ - 1)) ≤
      groundedMinEigenvalue G {s} ∧
      groundedMinEigenvalue G {s} ≤ (d : ℝ) / (Fintype.card V - 1 : ℝ) := by
  have _instV : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have _instSub : Nontrivial {v : V // v ∉ ({s} : Finset V)} := by
    have hcard_sub : 2 ≤ Fintype.card {v : V // v ∉ ({s} : Finset V)} := by
      have hmap : (Finset.univ : Finset {v : V // v ∉ ({s} : Finset V)}).map
          ⟨Subtype.val, Subtype.val_injective⟩ = ({s} : Finset V)ᶜ := by ext v; simp
      have hc : Fintype.card {v : V // v ∉ ({s} : Finset V)} = Fintype.card V - 1 := by
        rw [← Finset.card_univ, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hmap,
          Finset.card_compl, Finset.card_singleton]
      omega
    exact Fintype.one_lt_card_iff_nontrivial.mp hcard_sub
  have hac_G : (d : ℝ) - μ ≤ G.algebraicConnectivity :=
    degree_sub_le_algebraicConnectivity_of_regular G hreg hadj
  have h1_lt : (({s} : Finset V).card : ℝ) < G.algebraicConnectivity := by
    simp only [Finset.card_singleton, Nat.cast_one]
    linarith
  have hconn : (G.induce {v : V | v ∉ ({s} : Finset V)}).Connected :=
    connected_induce_of_card_lt_algebraicConnectivity G h1_lt
  have hac_ind : (d : ℝ) - μ - 1 ≤
      (G.induce {v : V | v ∉ ({s} : Finset V)}).algebraicConnectivity := by
    have hdel := algebraicConnectivity_sub_card_le_induce G {s}
    simp only [Finset.card_singleton, Nat.cast_one] at hdel
    linarith
  have ⟨hlo, hhi⟩ := groundedMinEigenvalue_perturbation_sandwich G (S := {s}) hconn
  simp only [edgeBoundaryCard_singleton, hreg.degree_eq s, Finset.card_singleton,
    Nat.cast_one, one_mul] at hlo hhi
  refine ⟨?_, hhi⟩
  have hden_pos : 0 < (d : ℝ) - μ - 1 := by linarith
  have hdiv_le : 2 * Real.sqrt (d : ℝ) /
      (G.induce {v : V | v ∉ ({s} : Finset V)}).algebraicConnectivity ≤
      2 * Real.sqrt (d : ℝ) / ((d : ℝ) - μ - 1) :=
    div_le_div_of_nonneg_left (by positivity) hden_pos hac_ind
  have hpos_n1 : (0 : ℝ) < Fintype.card V - 1 := by
    have hle1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast (by omega : 1 ≤ Fintype.card V)
    have hgt1 : (1 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 1 < Fintype.card V)
    linarith
  have hcoef_nn : 0 ≤ (d : ℝ) / (Fintype.card V - 1 : ℝ) :=
    div_nonneg (Nat.cast_nonneg d) hpos_n1.le
  exact (mul_le_mul_of_nonneg_left (by linarith) hcoef_nn).trans hlo

end FiedlerAndRegular

/-! ### 4. Concrete Non-Vacuity Witness -/

section Witness

/-- Concrete `[Nontrivial]` witness on $K_4$ (`⊤ : SimpleGraph (Fin 4)`): $i(K_4) = 2$,
$\Delta(K_4) = 3$, and both Cheeger's inequality ($4 / 6 \le \lambda_2(K_4)$) and Fiedler's
vertex-deletion inequality hold. -/
private theorem witness_cheegerInterlacing_fin_four_top :
    let K4 : SimpleGraph (Fin 4) := ⊤
    0 < edgeIsoperimetricNumber K4 ∧
      edgeIsoperimetricNumber K4 ^ 2 / (2 * (K4.maxDegree : ℝ)) ≤ K4.algebraicConnectivity ∧
      K4.algebraicConnectivity - 1 ≤
        (K4.induce {v : Fin 4 | v ∉ ({0} : Finset (Fin 4))}).algebraicConnectivity := by
  intro K4
  have _instSub : Nontrivial {v : Fin 4 // v ∉ ({0} : Finset (Fin 4))} :=
    ⟨⟨1, by decide⟩, ⟨2, by decide⟩, fun h ↦ by cases h⟩
  have hiso_pos : 0 < edgeIsoperimetricNumber K4 := by
    have hne4 : (halfSets (Fin 4)).Nonempty := halfSets_nonempty
    rw [edgeIsoperimetricNumber_def]
    simp only [hne4, ↓reduceDIte]
    refine (Finset.lt_inf'_iff hne4).mpr fun A hA ↦ ?_
    obtain ⟨hAne, hAcard⟩ := mem_halfSets.mp hA
    obtain ⟨u, hu⟩ := hAne
    have hc4 : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
    rw [hc4] at hAcard
    have hAc_ne : Aᶜ.Nonempty := by
      have hc : Aᶜ.card = 4 - A.card := by rw [Finset.card_compl, hc4]
      exact Finset.card_pos.mp (by omega)
    obtain ⟨w, hw⟩ := hAc_ne
    have huw : u ≠ w := fun h ↦ Finset.mem_compl.mp hw (h ▸ hu)
    have hbnd_pos : 0 < edgeBoundaryCard K4 A := by
      rw [edgeBoundaryCard_def]
      exact Finset.card_pos.mpr ⟨(u, w), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hu, hw⟩, by simpa [K4] using huw⟩⟩
    have hA_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨u, hu⟩)
    exact div_pos (Nat.cast_pos.mpr hbnd_pos) hA_pos
  have hfiedler := algebraicConnectivity_sub_card_le_induce K4 ({0} : Finset (Fin 4))
  simp only [Finset.card_singleton, Nat.cast_one] at hfiedler
  exact ⟨hiso_pos,
    edgeIsoperimetricNumber_sq_div_two_mul_maxDegree_le_algebraicConnectivity K4,
    hfiedler⟩

end Witness

end PaperLib.SimpleGraph
