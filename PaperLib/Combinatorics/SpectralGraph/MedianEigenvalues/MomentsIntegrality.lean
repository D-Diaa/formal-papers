module

public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree
public import PaperLib.Combinatorics.SimpleGraph.Spectrum

import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum
import PaperLib.Combinatorics.SpectralGraph.FourCycleTrace
import PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

/-!
# Spectral Moments, Extremal Eigenvalue Multiplicity, and Eigenvalue-Product Integrality

This module develops three foundational spectral-combinatorial tools for bounding interior and
median adjacency eigenvalues of finite simple graphs:

1. **Adjacency spectral moments in average-degree form**: exact second-moment identity
   `∑ i, λᵢ(G)² = d̄(G) · |V|`, nonnegativity and triangle-freeness characterization of the third
   moment `∑ i, λᵢ(G)³`, fourth-moment lower bounds `∑ v, (2 d(v)² - d(v)) ≤ ∑ i, λᵢ(G)⁴` and
   `(2 d̄(G)² - d̄(G)) · |V| ≤ ∑ i, λᵢ(G)⁴` (via Cauchy–Schwarz), and maximum-degree upper bounds on
   `|λᵢ(G)|` and `d̄(G)`.
2. **Extremal eigenvalue multiplicity bounds**: for any finite simple graph `G` with
   `G.maxDegree ≤ d` and any `μ : ℝ` with `|μ| = d`, every connected component supporting a nonzero
   `μ`-eigenvector is `d`-regular of order at least `d + 1` with constant eigenvector modulus, so
   the multiplicity of `μ` satisfies `mult(μ, G) * (d + 1) ≤ |V|` (and strictly `< |V| / 2` on
   nonempty graphs when `2 ≤ d`).
3. **Eigenvalue-product integrality**: if a monic integer polynomial `P : ℤ[X]` splits over `ℝ` as
   `∏ i, (X - μᵢ)`, then for every integer `c : ℤ` the product of `(c - μᵢ)` over indices with
   `μᵢ ≠ c` is a nonzero integer and hence has absolute value at least `1`. Specializing to
   `(G.adjMatrix ℤ).charpoly` and `((G.adjMatrix ℤ) ^ 2).charpoly` yields integrality and `≥ 1`
   modulus lower bounds for shifted adjacency eigenvalue products and squared-eigenvalue products.

## Main declarations

- **Spectral moments and degree bounds (`PaperLib.SimpleGraph`)**:
  `PaperLib.SimpleGraph.sum_adjEigenvalues_sq_eq_averageDegree_mul_card`,
  `PaperLib.SimpleGraph.sum_adjEigenvalues_cube_nonneg`,
  `PaperLib.SimpleGraph.sum_adjEigenvalues_cube_eq_zero_iff_cliqueFree_three`,
  `PaperLib.SimpleGraph.sum_two_mul_degree_sq_sub_degree_le_sum_adjEigenvalues_pow_four`,
  `PaperLib.SimpleGraph.two_mul_averageDegree_sq_sub_mul_card_le_sum_adjEigenvalues_pow_four`,
  `PaperLib.SimpleGraph.abs_adjEigenvalues_le_of_maxDegree_le`,
  `PaperLib.SimpleGraph.averageDegree_le_of_maxDegree_le`.
- **Extremal eigenvalue multiplicity (`PaperLib.SimpleGraph`)**:
  `PaperLib.SimpleGraph.card_filter_adjEigenvalues_eq_mul_succ_le_card`,
  `PaperLib.SimpleGraph.card_filter_adjEigenvalues_eq_natCast_mul_succ_le_card`,
  `PaperLib.SimpleGraph.card_filter_adjEigenvalues_eq_neg_natCast_mul_succ_le_card`,
  `PaperLib.SimpleGraph.two_mul_card_filter_adjEigenvalues_eq_lt_card`,
  `PaperLib.SimpleGraph.two_mul_card_filter_adjEigenvalues_eq_neg_lt_card`.
- **Eigenvalue-product integrality (`PaperLib.Polynomial`, `PaperLib.SimpleGraph`)**:
  `PaperLib.Polynomial.exists_int_ne_zero_prod_sub_of_monic_map_eq_prod`,
  `PaperLib.Polynomial.one_le_prod_abs_sub_of_monic_map_eq_prod`,
  `PaperLib.SimpleGraph.exists_int_ne_zero_prod_add_adjEigenvalues`,
  `PaperLib.SimpleGraph.one_le_prod_abs_add_adjEigenvalues`,
  `PaperLib.SimpleGraph.charpoly_adjMatrix_sq_real_eq_prod`,
  `PaperLib.SimpleGraph.exists_int_ne_zero_prod_sub_adjEigenvalues_sq`,
  `PaperLib.SimpleGraph.one_le_prod_abs_sub_adjEigenvalues_sq`,
  `PaperLib.SimpleGraph.one_le_prod_abs_sub_adjEigenvalues_sq_of_abs_ne_sqrt`.
- **Concrete `[Nontrivial]` benchmarks (`PaperLib.SimpleGraph`)**:
  `PaperLib.SimpleGraph.card_filter_adjEigenvalues_eq_two_top_fin_three`,
  `PaperLib.SimpleGraph.sum_adjEigenvalues_cube_top_fin_three`,
  `PaperLib.SimpleGraph.sum_adjEigenvalues_cube_cycleGraph_four`,
  `PaperLib.SimpleGraph.sum_adjEigenvalues_pow_four_top_fin_three`.

## References

- A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2011,
  `doi:10.1007/978-1-4614-1939-6`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  `doi:10.1017/cbo9781139020411`.
- B. Mohar, "Median eigenvalues and the HOMO–LUMO index of graphs," *J. Combin. Theory Ser. B*
  112 (2015), 78–92, `doi:10.1016/j.jctb.2014.12.001`.
- K. Guo and B. Mohar, "Large regular bipartite graphs with median eigenvalue 1," *Linear Algebra
  Appl.* 449 (2014), 68–75, `doi:10.1016/j.laa.2014.02.016`.
- D. Ye, Y. Yang, B. Mandal, and D. J. Klein, "Graph invertibility and median eigenvalues," *Linear
  Algebra Appl.* 513 (2017), 304–323, `doi:10.1016/j.laa.2016.10.020`.
-/

public section

open scoped Finset Matrix Polynomial
open _root_.SimpleGraph _root_.Polynomial

/-! ### 1. Spectral Moments in Average-Degree Form -/

namespace PaperLib.SimpleGraph

section SpectralMoments

variable {V : Type*} [Fintype V]

/-- If `G.maxDegree ≤ d`, then the average degree of `G` satisfies `G.averageDegree ≤ d`. -/
theorem averageDegree_le_of_maxDegree_le (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hd : G.maxDegree ≤ d) :
    G.averageDegree ≤ (d : ℝ) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · rw [G.averageDegree_eq_sum_degrees_div, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
    calc
      ∑ v : V, (G.degree v : ℝ)
          ≤ ∑ _v : V, (d : ℝ) :=
            Finset.sum_le_sum fun v _ ↦ Nat.cast_le.mpr ((G.degree_le_maxDegree v).trans hd)
      _ = (d : ℝ) * (Fintype.card V : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

variable [DecidableEq V]

/-- For every finite simple graph `G`, the second adjacency spectral moment equals
`G.averageDegree * Fintype.card V`. -/
theorem sum_adjEigenvalues_sq_eq_averageDegree_mul_card (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ 2 =
      G.averageDegree * (Fintype.card V : ℝ) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · rw [G.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset,
      G.averageDegree_mul_card_eq_two_mul_card_edgeFinset]

/-- The third adjacency spectral moment of any finite simple graph is nonnegative. -/
theorem sum_adjEigenvalues_cube_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ 3 := by
  rw [G.sum_adjEigenvalues_cube_eq_six_mul_triangleCount]
  positivity

/-- The third adjacency spectral moment of a finite simple graph vanishes if and only if `G` is
triangle-free (`G.CliqueFree 3`). -/
theorem sum_adjEigenvalues_cube_eq_zero_iff_cliqueFree_three (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ 3 = 0) ↔ G.CliqueFree 3 := by
  rw [G.sum_adjEigenvalues_cube_eq_six_mul_triangleCount, ← G.triangleCount_eq_zero_iff]
  exact ⟨fun h ↦ by exact_mod_cast (mul_eq_zero.mp h).resolve_left (by norm_num),
    fun h ↦ by simp [h]⟩

/-- Degree-sequence lower bound on the fourth adjacency spectral moment:
`∑ v : V, (2 * d(v)^2 - d(v)) ≤ ∑ i, λᵢ(G)^4`. -/
theorem sum_two_mul_degree_sq_sub_degree_le_sum_adjEigenvalues_pow_four (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ v : V, (2 * (G.degree v : ℝ) ^ 2 - (G.degree v : ℝ)) ≤
      ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ 4 := by
  have hdeg : ∑ v : V, (G.degree v : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hrew :
      ∑ v : V, (2 * (G.degree v : ℝ) ^ 2 - (G.degree v : ℝ)) =
        2 * ∑ v : V, (G.degree v : ℝ) ^ 2 - 2 * (#G.edgeFinset : ℝ) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hdeg]
  have hc4 : (0 : ℝ) ≤ 8 * (G.cycleCount 4 : ℝ) := by positivity
  linarith [G.sum_adjEigenvalues_pow_four_eq, hrew, hc4]

/-- Average-degree lower bound on the fourth adjacency spectral moment:
`(2 * G.averageDegree ^ 2 - G.averageDegree) * |V| ≤ ∑ i, λᵢ(G)^4`. -/
theorem two_mul_averageDegree_sq_sub_mul_card_le_sum_adjEigenvalues_pow_four (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (2 * G.averageDegree ^ 2 - G.averageDegree) * (Fintype.card V : ℝ) ≤
      ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ 4 := by
  refine le_trans ?_ (sum_two_mul_degree_sq_sub_degree_le_sum_adjEigenvalues_pow_four G)
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hsum_deg : G.averageDegree * (Fintype.card V : ℝ) = ∑ v : V, (G.degree v : ℝ) :=
      G.averageDegree_mul_card_eq_sum_degrees
    have hcs :
        (∑ v : V, (G.degree v : ℝ)) ^ 2 ≤
          (Fintype.card V : ℝ) * ∑ v : V, (G.degree v : ℝ) ^ 2 := by
      simpa only [Finset.card_univ] using
        (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V))
          (f := fun v : V ↦ (G.degree v : ℝ)))
    have hsq_avg :
        G.averageDegree ^ 2 * (Fintype.card V : ℝ) ≤ ∑ v : V, (G.degree v : ℝ) ^ 2 := by
      have hmul :
          (G.averageDegree ^ 2 * (Fintype.card V : ℝ)) * (Fintype.card V : ℝ) ≤
            (∑ v : V, (G.degree v : ℝ) ^ 2) * (Fintype.card V : ℝ) := by
        calc
          (G.averageDegree ^ 2 * (Fintype.card V : ℝ)) * (Fintype.card V : ℝ)
              = (G.averageDegree * (Fintype.card V : ℝ)) ^ 2 := by ring
          _ = (∑ v : V, (G.degree v : ℝ)) ^ 2 := by rw [hsum_deg]
          _ ≤ (Fintype.card V : ℝ) * ∑ v : V, (G.degree v : ℝ) ^ 2 := hcs
          _ = (∑ v : V, (G.degree v : ℝ) ^ 2) * (Fintype.card V : ℝ) := mul_comm _ _
      exact le_of_mul_le_mul_right hmul hcard_pos
    have hrew :
        ∑ v : V, (2 * (G.degree v : ℝ) ^ 2 - (G.degree v : ℝ)) =
          2 * ∑ v : V, (G.degree v : ℝ) ^ 2 - ∑ v : V, (G.degree v : ℝ) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith

/-- If `G.maxDegree ≤ d`, then every real adjacency eigenvalue of `G` satisfies
`|G.adjEigenvalues i| ≤ d`. -/
theorem abs_adjEigenvalues_le_of_maxDegree_le (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hd : G.maxDegree ≤ d) (i : Fin (Fintype.card V)) :
    |G.adjEigenvalues i| ≤ (d : ℝ) :=
  (G.abs_adjEigenvalues_le_adjSpectralRadius i).trans
    (G.adjSpectralRadius_le_maxDegree.trans (Nat.cast_le.mpr hd))

end SpectralMoments

/-! ### 2. Extremal Eigenvalue Multiplicity Bound -/

section ExtremalMultiplicity

private lemma neighbor_mem_supp_of_mem_supp {V : Type*} {G : SimpleGraph V}
    {c : G.ConnectedComponent} {u v : V} (hu : u ∈ c.supp) (huv : G.Adj u v) :
    v ∈ c.supp := by
  rw [ConnectedComponent.mem_supp_iff] at hu ⊢
  exact (ConnectedComponent.connectedComponentMk_eq_of_adj huv).symm.trans hu

private lemma extremal_eigenvector_step {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} {μ : ℝ} (hμ : |μ| = (d : ℝ)) (hd : G.maxDegree ≤ d)
    {z : V → ℝ} (hz : G.adjMatrix ℝ *ᵥ z = μ • z) {M : ℝ} (hM : 0 < M)
    (u : V) (hu_eq : |z u| = M) (hnb : ∀ v ∈ G.neighborFinset u, |z v| ≤ M) :
    G.degree u = d ∧ ∀ v ∈ G.neighborFinset u, |z v| = M := by
  have hrow : ∑ v ∈ G.neighborFinset u, z v = μ * z u := by
    simpa only [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] using congrFun hz u
  have h1 : (d : ℝ) * M ≤ ∑ v ∈ G.neighborFinset u, |z v| := by
    calc
      (d : ℝ) * M = |μ| * |z u| := by rw [hμ, hu_eq]
      _ = |μ * z u| := (abs_mul μ (z u)).symm
      _ = |∑ v ∈ G.neighborFinset u, z v| := by rw [hrow]
      _ ≤ ∑ v ∈ G.neighborFinset u, |z v| := Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ v ∈ G.neighborFinset u, |z v| ≤ (G.degree u : ℝ) * M := by
    calc
      ∑ v ∈ G.neighborFinset u, |z v|
          ≤ ∑ _v ∈ G.neighborFinset u, M := Finset.sum_le_sum hnb
      _ = (G.degree u : ℝ) * M := by
          rw [Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree]
  have hdeg_le : G.degree u ≤ d := (G.degree_le_maxDegree u).trans hd
  have h3 : (G.degree u : ℝ) * M ≤ (d : ℝ) * M :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdeg_le) hM.le
  have hdeg_mul_eq : (G.degree u : ℝ) * M = (d : ℝ) * M :=
    le_antisymm h3 (h1.trans h2)
  have hdeg_eq_real : (G.degree u : ℝ) = (d : ℝ) :=
    mul_right_cancel₀ hM.ne' hdeg_mul_eq
  have hsum_eq : ∑ v ∈ G.neighborFinset u, |z v| = ∑ _v ∈ G.neighborFinset u, M := by
    rw [Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree]
    exact le_antisymm h2 (hdeg_mul_eq ▸ h1)
  have hdiff0 : ∑ v ∈ G.neighborFinset u, (M - |z v|) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
  have hall_eq : ∀ v ∈ G.neighborFinset u, |z v| = M := by
    intro v hv
    have hv0 := (Finset.sum_eq_zero_iff_of_nonneg fun w hw ↦
      sub_nonneg.mpr (hnb w hw)).mp hdiff0 v hv
    linarith
  exact ⟨Nat.cast_inj.mp hdeg_eq_real, hall_eq⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma extremal_eigenvector_component_const {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} {μ : ℝ} (hμ : |μ| = (d : ℝ)) (hd : G.maxDegree ≤ d) {z : V → ℝ}
    (hz : G.adjMatrix ℝ *ᵥ z = μ • z) (c : G.ConnectedComponent)
    (hex : ∃ w ∈ c.supp, z w ≠ 0) :
    d + 1 ≤ #c.supp.toFinset ∧ ∀ w ∈ c.supp, z w ≠ 0 := by
  classical
  obtain ⟨w₀, hw₀_supp, hw₀_ne⟩ := hex
  have hS_ne : c.supp.toFinset.Nonempty := ⟨w₀, Set.mem_toFinset.mpr hw₀_supp⟩
  obtain ⟨u₀, hu₀_mem, hu₀_max⟩ :=
    Finset.exists_max_image c.supp.toFinset (fun v ↦ |z v|) hS_ne
  have hu₀_supp : u₀ ∈ c.supp := Set.mem_toFinset.mp hu₀_mem
  set M : ℝ := |z u₀|
  have hM_pos : 0 < M :=
    (abs_pos.mpr hw₀_ne).trans_le (hu₀_max w₀ (Set.mem_toFinset.mpr hw₀_supp))
  have hnb_bound : ∀ u ∈ c.supp, ∀ v ∈ G.neighborFinset u, |z v| ≤ M := by
    intro u hu v hv
    have hv_supp : v ∈ c.supp :=
      neighbor_mem_supp_of_mem_supp hu ((G.mem_neighborFinset u v).mp hv)
    exact hu₀_max v (Set.mem_toFinset.mpr hv_supp)
  have hstep₀ := extremal_eigenvector_step hμ hd hz hM_pos u₀ rfl (hnb_bound u₀ hu₀_supp)
  have hcard : d + 1 ≤ #c.supp.toFinset := by
    have hsub : insert u₀ (G.neighborFinset u₀) ⊆ c.supp.toFinset := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv_nb
      · exact hu₀_mem
      · exact Set.mem_toFinset.mpr
          (neighbor_mem_supp_of_mem_supp hu₀_supp ((G.mem_neighborFinset u₀ v).mp hv_nb))
    calc
      d + 1 = #(G.neighborFinset u₀) + 1 := by
          rw [G.card_neighborFinset_eq_degree, hstep₀.1]
      _ = #(insert u₀ (G.neighborFinset u₀)) :=
          (Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u₀)).symm
      _ ≤ #c.supp.toFinset := Finset.card_le_card hsub
  have hwalk_const : ∀ {u w : V}, G.Walk u w → u ∈ c.supp → |z u| = M → |z w| = M := by
    intro u w p
    induction p with
    | nil =>
      intro _ hu_eq
      exact hu_eq
    | @cons x y _w hxy _q ih =>
      intro hx_supp hx_eq
      have hstep := extremal_eigenvector_step hμ hd hz hM_pos x hx_eq (hnb_bound x hx_supp)
      have hy_eq : |z y| = M := hstep.2 y ((G.mem_neighborFinset x y).mpr hxy)
      exact ih (neighbor_mem_supp_of_mem_supp hx_supp hxy) hy_eq
  refine ⟨hcard, fun w hw_supp ↦ ?_⟩
  have hr : G.Reachable u₀ w := by
    rw [ConnectedComponent.mem_supp_iff] at hu₀_supp hw_supp
    exact ConnectedComponent.exact (hu₀_supp.trans hw_supp.symm)
  obtain ⟨p⟩ := hr
  have hw_abs : |z w| = M := hwalk_const p hu₀_supp rfl
  exact abs_ne_zero.mp (hw_abs ▸ hM_pos.ne')

private lemma finrank_ker_extremal_mul_succ_le_card (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} {μ : ℝ} (hμ : |μ| = (d : ℝ)) (hd : G.maxDegree ≤ d) :
    Module.finrank ℝ (G.eigenspace μ) * (d + 1) ≤ Fintype.card V := by
  classical
  set K := G.eigenspace μ
  let goodFinset : Finset G.ConnectedComponent :=
    Finset.univ.filter fun c : G.ConnectedComponent ↦ d + 1 ≤ #c.supp.toFinset
  let Good := {c : G.ConnectedComponent // c ∈ goodFinset}
  let evalGood : K →ₗ[ℝ] (Good → ℝ) :=
    { toFun := fun z c ↦ z.1 c.1.exists_rep.choose
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective evalGood := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz_ker
    rw [LinearMap.mem_ker] at hz_ker
    ext v
    change z.1 v = 0
    by_contra hzv
    have hz_eig : G.adjMatrix ℝ *ᵥ z.1 = μ • z.1 := (G.mem_eigenspace_iff μ z.1).mp z.2
    let c : G.ConnectedComponent := G.connectedComponentMk v
    have hv_supp : v ∈ c.supp := (c.mem_supp_iff v).mpr rfl
    have hcomp := extremal_eigenvector_component_const hμ hd hz_eig c ⟨v, hv_supp, hzv⟩
    have hc_good : c ∈ goodFinset := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcomp.1⟩
    have hrep_supp : c.exists_rep.choose ∈ c.supp :=
      (c.mem_supp_iff c.exists_rep.choose).mpr c.exists_rep.choose_spec
    have hrep_zero : z.1 c.exists_rep.choose = 0 := congrFun hz_ker ⟨c, hc_good⟩
    exact hcomp.2 c.exists_rep.choose hrep_supp hrep_zero
  have hfinrank_le : Module.finrank ℝ K ≤ #goodFinset := by
    calc
      Module.finrank ℝ K
          ≤ Module.finrank ℝ (Good → ℝ) := LinearMap.finrank_le_finrank_of_injective hinj
      _ = Fintype.card Good := Module.finrank_fintype_fun_eq_card ℝ
      _ = #goodFinset := Fintype.card_coe goodFinset
  have hdisj :
      (goodFinset : Set G.ConnectedComponent).PairwiseDisjoint
        (fun c : G.ConnectedComponent ↦ c.supp.toFinset) := by
    intro c₁ _ c₂ _ hne
    change Disjoint c₁.supp.toFinset c₂.supp.toFinset
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    rw [Set.mem_toFinset, ConnectedComponent.mem_supp_iff] at hw₁ hw₂
    exact hne (hw₁.symm.trans hw₂)
  have hgood_mul_le : #goodFinset * (d + 1) ≤ Fintype.card V := by
    calc
      #goodFinset * (d + 1)
          = ∑ _c ∈ goodFinset, (d + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ c ∈ goodFinset, #c.supp.toFinset :=
          Finset.sum_le_sum fun c hc ↦ (Finset.mem_filter.mp hc).2
      _ = #(goodFinset.biUnion fun c ↦ c.supp.toFinset) := (Finset.card_biUnion hdisj).symm
      _ ≤ Fintype.card V := Finset.card_le_univ _
  exact (Nat.mul_le_mul_right (d + 1) hfinrank_le).trans hgood_mul_le

/-- **Extremal adjacency eigenvalue multiplicity bound**: if `G.maxDegree ≤ d` and `|μ| = d`, then
the multiplicity of `μ` as an adjacency eigenvalue of `G` satisfies
`mult(μ, G) * (d + 1) ≤ Fintype.card V`. -/
theorem card_filter_adjEigenvalues_eq_mul_succ_le_card (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} {μ : ℝ} (hμ : |μ| = (d : ℝ)) (hd : G.maxDegree ≤ d) :
    #(Finset.univ.filter fun i ↦ G.adjEigenvalues i = μ) * (d + 1) ≤ Fintype.card V := by
  rcases Nat.eq_zero_or_pos d with rfl | _hd_pos
  · simpa using (Finset.card_le_univ (Finset.univ.filter fun i ↦ G.adjEigenvalues i = μ))
  · have hmult :
        #(Finset.univ.filter fun i ↦ G.adjEigenvalues i = μ) =
          Module.finrank ℝ (G.eigenspace μ) := by
      rw [← G.eigenvalueMultiplicity_eq_card_filter_adjEigenvalues μ,
        G.finrank_eigenspace_eq_eigenvalueMultiplicity μ]
    rw [hmult]
    exact finrank_ker_extremal_mul_succ_le_card G hμ hd

/-- Specialization of `PaperLib.SimpleGraph.card_filter_adjEigenvalues_eq_mul_succ_le_card` to
`μ = d`: if `G.maxDegree ≤ d`, then the multiplicity of `(d : ℝ)` satisfies
`mult(d, G) * (d + 1) ≤ Fintype.card V`. -/
theorem card_filter_adjEigenvalues_eq_natCast_mul_succ_le_card (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : G.maxDegree ≤ d) :
    #(Finset.univ.filter fun i ↦ G.adjEigenvalues i = (d : ℝ)) * (d + 1) ≤ Fintype.card V :=
  card_filter_adjEigenvalues_eq_mul_succ_le_card G (abs_of_nonneg (Nat.cast_nonneg d)) hd

/-- Specialization of `PaperLib.SimpleGraph.card_filter_adjEigenvalues_eq_mul_succ_le_card` to
`μ = -d`: if `G.maxDegree ≤ d`, then the multiplicity of `-(d : ℝ)` satisfies
`mult(-d, G) * (d + 1) ≤ Fintype.card V`. -/
theorem card_filter_adjEigenvalues_eq_neg_natCast_mul_succ_le_card (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : G.maxDegree ≤ d) :
    #(Finset.univ.filter fun i ↦ G.adjEigenvalues i = -(d : ℝ)) * (d + 1) ≤ Fintype.card V :=
  card_filter_adjEigenvalues_eq_mul_succ_le_card G
    (by rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg d)]) hd

/-- On a nonempty finite simple graph `G` with `2 ≤ d` and `G.maxDegree ≤ d`, the multiplicity of
`(d : ℝ)` is strictly less than half the number of vertices:
`2 * mult(d, G) < Fintype.card V`. -/
theorem two_mul_card_filter_adjEigenvalues_eq_lt_card [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd2 : 2 ≤ d) (hd : G.maxDegree ≤ d) :
    2 * #(Finset.univ.filter fun i ↦ G.adjEigenvalues i = (d : ℝ)) < Fintype.card V := by
  have hn : 0 < Fintype.card V := Fintype.card_pos
  have hle := card_filter_adjEigenvalues_eq_natCast_mul_succ_le_card G hd
  have h3 :
      #(Finset.univ.filter fun i ↦ G.adjEigenvalues i = (d : ℝ)) * 3 ≤
        #(Finset.univ.filter fun i ↦ G.adjEigenvalues i = (d : ℝ)) * (d + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-- On a nonempty finite simple graph `G` with `2 ≤ d` and `G.maxDegree ≤ d`, the multiplicity of
`-(d : ℝ)` is strictly less than half the number of vertices:
`2 * mult(-d, G) < Fintype.card V`. -/
theorem two_mul_card_filter_adjEigenvalues_eq_neg_lt_card [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd2 : 2 ≤ d) (hd : G.maxDegree ≤ d) :
    2 * #(Finset.univ.filter fun i ↦ G.adjEigenvalues i = -(d : ℝ)) < Fintype.card V := by
  have hn : 0 < Fintype.card V := Fintype.card_pos
  have hle := card_filter_adjEigenvalues_eq_neg_natCast_mul_succ_le_card G hd
  have h3 :
      #(Finset.univ.filter fun i ↦ G.adjEigenvalues i = -(d : ℝ)) * 3 ≤
        #(Finset.univ.filter fun i ↦ G.adjEigenvalues i = -(d : ℝ)) * (d + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

end ExtremalMultiplicity

end PaperLib.SimpleGraph

/-! ### 3. Eigenvalue-Product Integrality -/

namespace PaperLib.Polynomial

/-- **Monic integer polynomial non-root product integrality**: if `P : ℤ[X]` is monic and splits
over `ℝ` as `∏ i : ι, (X - C (μ i))`, then for every integer `c : ℤ` there exists a nonzero integer
`z : ℤ` such that `∏_{μ i ≠ c} (c - μ i) = z`. -/
theorem exists_int_ne_zero_prod_sub_of_monic_map_eq_prod {ι : Type*} [Fintype ι] {P : ℤ[X]}
    (hP : P.Monic) {μ : ι → ℝ}
    (hsplit : P.map (Int.castRingHom ℝ) = ∏ i : ι, (X - C (μ i)))
    (c : ℤ) :
    ∃ z : ℤ, z ≠ 0 ∧
      ∏ i ∈ Finset.univ.filter (fun i ↦ μ i ≠ (c : ℝ)), ((c : ℝ) - μ i) = (z : ℝ) := by
  set S := Finset.univ.filter (fun i : ι ↦ μ i = (c : ℝ))
  set T := Finset.univ.filter (fun i : ι ↦ μ i ≠ (c : ℝ))
  let M : ℤ[X] := (X - C c) ^ #S
  have hM : M.Monic := (monic_X_sub_C c).pow #S
  have hM_map :
      M.map (Int.castRingHom ℝ) = ∏ i ∈ S, (X - C (μ i)) := by
    have hconst :
        ∏ i ∈ S, (X - C (μ i)) =
          ∏ _i ∈ S, (X - C (c : ℝ)) :=
      Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    rw [hconst, Finset.prod_const]
    simp [M]
  set QR : ℝ[X] := ∏ i ∈ T, (X - C (μ i))
  have hP_fac : P.map (Int.castRingHom ℝ) = M.map (Int.castRingHom ℝ) * QR := by
    rw [hsplit, hM_map]
    simpa only [S, T, QR] using
      (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : ι ↦ μ i = (c : ℝ))
        (fun i : ι ↦ X - C (μ i))).symm
  have hmod_zero : P %ₘ M = 0 := by
    apply _root_.Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective
    rw [_root_.Polynomial.map_modByMonic _ hM, _root_.Polynomial.map_zero,
      _root_.Polynomial.modByMonic_eq_zero_iff_dvd (hM.map _)]
    exact ⟨QR, hP_fac⟩
  let Q : ℤ[X] := P /ₘ M
  have hMQ : M * Q = P := by
    have hdiv := _root_.Polynomial.modByMonic_add_div P M
    rwa [hmod_zero, zero_add] at hdiv
  have hM_ne : M.map (Int.castRingHom ℝ) ≠ 0 :=
    left_ne_zero_of_mul (hP_fac ▸ (hP.map (Int.castRingHom ℝ)).ne_zero)
  have hQ_map : Q.map (Int.castRingHom ℝ) = QR := by
    have hMQ_map : M.map (Int.castRingHom ℝ) * Q.map (Int.castRingHom ℝ) =
        M.map (Int.castRingHom ℝ) * QR := by
      rw [← _root_.Polynomial.map_mul, hMQ, hP_fac]
    exact mul_left_cancel₀ hM_ne hMQ_map
  have heval_eq : ∏ i ∈ T, ((c : ℝ) - μ i) = ((Q.eval c : ℤ) : ℝ) := by
    have heval : (Q.map (Int.castRingHom ℝ)).eval (c : ℝ) =
        ∏ i ∈ T, ((c : ℝ) - μ i) := by
      rw [hQ_map, _root_.Polynomial.eval_prod]
      exact Finset.prod_congr rfl fun i _ ↦ by simp
    have hlhs : (Q.map (Int.castRingHom ℝ)).eval (c : ℝ) = ((Q.eval c : ℤ) : ℝ) := by simp
    exact heval.symm.trans hlhs
  refine ⟨Q.eval c, ?_, heval_eq⟩
  intro hz0
  rw [hz0, Int.cast_zero] at heval_eq
  have hprod_ne : ∏ i ∈ T, ((c : ℝ) - μ i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi ↦
      sub_ne_zero.mpr (Finset.mem_filter.mp hi).2.symm
  exact hprod_ne heval_eq

/-- Modulus lower bound from
`PaperLib.Polynomial.exists_int_ne_zero_prod_sub_of_monic_map_eq_prod`: if `P : ℤ[X]` is monic and
splits over `ℝ` as `∏ i : ι, (X - C (μ i))`, then for every `c : ℤ`,
`1 ≤ ∏_{μ i ≠ c} |c - μ i|`. -/
theorem one_le_prod_abs_sub_of_monic_map_eq_prod {ι : Type*} [Fintype ι] {P : ℤ[X]}
    (hP : P.Monic) {μ : ι → ℝ}
    (hsplit : P.map (Int.castRingHom ℝ) = ∏ i : ι, (X - C (μ i)))
    (c : ℤ) :
    1 ≤ ∏ i ∈ Finset.univ.filter (fun i ↦ μ i ≠ (c : ℝ)), |(c : ℝ) - μ i| := by
  obtain ⟨z, hz_ne, hprod⟩ := exists_int_ne_zero_prod_sub_of_monic_map_eq_prod hP hsplit c
  rw [← Finset.abs_prod, hprod, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs hz_ne

end PaperLib.Polynomial

namespace PaperLib.SimpleGraph

section EigenvalueProductIntegrality

private lemma map_adjMatrix_intCastRingHom {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix ℤ).map (Int.castRingHom ℝ) = G.adjMatrix ℝ := by
  ext i j
  simp only [Matrix.map_apply, adjMatrix_apply]
  split_ifs <;> simp

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma map_charpoly_adjMatrix_int (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((G.adjMatrix ℤ).charpoly).map (Int.castRingHom ℝ) =
      ∏ i : Fin (Fintype.card V), (X - C (G.adjEigenvalues i)) := by
  rw [← Matrix.charpoly_map, map_adjMatrix_intCastRingHom, G.charpoly_adjMatrix_real_eq_prod]

/-- For every finite simple graph `G` and integer `c : ℤ`, the product of `c + λᵢ(G)` over all
indices with `λᵢ(G) ≠ -c` equals a nonzero integer. -/
theorem exists_int_ne_zero_prod_add_adjEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : ℤ) :
    ∃ z : ℤ, z ≠ 0 ∧
      ∏ i ∈ Finset.univ.filter (fun i ↦ G.adjEigenvalues i ≠ -(c : ℝ)),
        ((c : ℝ) + G.adjEigenvalues i) = (z : ℝ) := by
  obtain ⟨z₀, hz₀_ne, hprod₀⟩ :=
    PaperLib.Polynomial.exists_int_ne_zero_prod_sub_of_monic_map_eq_prod
      (Matrix.charpoly_monic (G.adjMatrix ℤ)) (map_charpoly_adjMatrix_int G) (-c)
  set T := Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ G.adjEigenvalues i ≠ -(c : ℝ))
  have hT_eq :
      Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ G.adjEigenvalues i ≠ ((-c : ℤ) : ℝ)) =
        T := by
    ext i
    simp [T]
  rw [hT_eq] at hprod₀
  have hneg_prod :
      ∏ i ∈ T, ((-c : ℤ) - G.adjEigenvalues i) =
        (-1 : ℝ) ^ #T * ∏ i ∈ T, ((c : ℝ) + G.adjEigenvalues i) := by
    have hpow : (-1 : ℝ) ^ #T = ∏ _i ∈ T, (-1 : ℝ) := by simp
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    push_cast
    ring
  refine ⟨(-1 : ℤ) ^ #T * z₀, mul_ne_zero (pow_ne_zero #T (by decide)) hz₀_ne, ?_⟩
  push_cast
  calc
    ∏ i ∈ T, ((c : ℝ) + G.adjEigenvalues i)
        = (-1 : ℝ) ^ #T * ((-1 : ℝ) ^ #T * ∏ i ∈ T, ((c : ℝ) + G.adjEigenvalues i)) := by
            rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    _ = (-1 : ℝ) ^ #T * (z₀ : ℝ) := by rw [← hneg_prod, hprod₀]

/-- For every finite simple graph `G` and integer `c : ℤ`,
`1 ≤ ∏_{λᵢ(G) ≠ -c} |c + λᵢ(G)|`. -/
theorem one_le_prod_abs_add_adjEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℤ) :
    1 ≤ ∏ i ∈ Finset.univ.filter (fun i ↦ G.adjEigenvalues i ≠ -(c : ℝ)),
      |(c : ℝ) + G.adjEigenvalues i| := by
  obtain ⟨z, hz_ne, hprod⟩ := exists_int_ne_zero_prod_add_adjEigenvalues G c
  rw [← Finset.abs_prod, hprod, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs hz_ne

/-- Linear factorization of the characteristic polynomial of `(G.adjMatrix ℝ) ^ 2` into the
squared real adjacency eigenvalues `G.adjEigenvalues i ^ 2`. -/
theorem charpoly_adjMatrix_sq_real_eq_prod (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((G.adjMatrix ℝ) ^ 2).charpoly =
      ∏ i : Fin (Fintype.card V), (X - C (G.adjEigenvalues i ^ 2)) := by
  have hsplits : (G.adjMatrix ℝ).charpoly.Splits := by
    rw [G.charpoly_adjMatrix_real_eq_prod]
    exact Splits.prod fun i _ ↦ Splits.X_sub_C _
  have h := Matrix.charpoly_aeval_eq_prod_roots_charpoly_of_splits hsplits (X ^ 2)
  rw [map_pow, aeval_X, G.roots_charpoly_adjMatrix_real, Multiset.map_map] at h
  rw [Finset.prod_eq_multiset_prod]
  simpa only [Function.comp_def, eval_pow, eval_X] using h

private lemma map_charpoly_adjMatrix_sq_int (G : SimpleGraph V) [DecidableRel G.Adj] :
    (((G.adjMatrix ℤ) ^ 2).charpoly).map (Int.castRingHom ℝ) =
      ∏ i : Fin (Fintype.card V), (X - C (G.adjEigenvalues i ^ 2)) := by
  have hsq_map :
      ((G.adjMatrix ℤ) ^ 2).map (Int.castRingHom ℝ) = (G.adjMatrix ℝ) ^ 2 := by
    change (RingHom.mapMatrix (Int.castRingHom ℝ)) ((G.adjMatrix ℤ) ^ 2) = _
    rw [map_pow, RingHom.mapMatrix_apply, map_adjMatrix_intCastRingHom]
  rw [← Matrix.charpoly_map, hsq_map, charpoly_adjMatrix_sq_real_eq_prod G]

/-- For every finite simple graph `G` and integer `m : ℤ`, the product of `m - λᵢ(G)²` over all
indices with `λᵢ(G)² ≠ m` equals a nonzero integer. -/
theorem exists_int_ne_zero_prod_sub_adjEigenvalues_sq (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ℤ) :
    ∃ z : ℤ, z ≠ 0 ∧
      ∏ i ∈ Finset.univ.filter (fun i ↦ G.adjEigenvalues i ^ 2 ≠ (m : ℝ)),
        ((m : ℝ) - G.adjEigenvalues i ^ 2) = (z : ℝ) :=
  PaperLib.Polynomial.exists_int_ne_zero_prod_sub_of_monic_map_eq_prod
    (Matrix.charpoly_monic ((G.adjMatrix ℤ) ^ 2)) (map_charpoly_adjMatrix_sq_int G) m

/-- For every finite simple graph `G` and integer `m : ℤ`,
`1 ≤ ∏_{λᵢ(G)² ≠ m} |m - λᵢ(G)²|`. -/
theorem one_le_prod_abs_sub_adjEigenvalues_sq (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℤ) :
    1 ≤ ∏ i ∈ Finset.univ.filter (fun i ↦ G.adjEigenvalues i ^ 2 ≠ (m : ℝ)),
      |(m : ℝ) - G.adjEigenvalues i ^ 2| :=
  PaperLib.Polynomial.one_le_prod_abs_sub_of_monic_map_eq_prod
    (Matrix.charpoly_monic ((G.adjMatrix ℤ) ^ 2)) (map_charpoly_adjMatrix_sq_int G) m

/-- For every finite simple graph `G` and natural number `m : ℕ`, the product of `|m - λᵢ(G)²|`
over all indices with `|λᵢ(G)| ≠ √m` is at least `1`. -/
theorem one_le_prod_abs_sub_adjEigenvalues_sq_of_abs_ne_sqrt (G : SimpleGraph V)
    [DecidableRel G.Adj] (m : ℕ) :
    1 ≤ ∏ i ∈ Finset.univ.filter (fun i ↦ |G.adjEigenvalues i| ≠ Real.sqrt m),
      |(m : ℝ) - G.adjEigenvalues i ^ 2| := by
  have hfilt :
      Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ |G.adjEigenvalues i| ≠ Real.sqrt m) =
        Finset.univ.filter (fun i : Fin (Fintype.card V) ↦
          G.adjEigenvalues i ^ 2 ≠ ((m : ℤ) : ℝ)) := by
    refine Finset.filter_congr fun i _ ↦ not_iff_not.mpr ?_
    rw [Int.cast_natCast, ← sq_eq_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _), sq_abs,
      Real.sq_sqrt (Nat.cast_nonneg m)]
  rw [hfilt]
  simpa only [Int.cast_natCast] using one_le_prod_abs_sub_adjEigenvalues_sq G (m : ℤ)

end EigenvalueProductIntegrality

/-! ### 4. Concrete `[Nontrivial]` Benchmarks -/

section Benchmarks

/-- Sharpness witness for
`PaperLib.SimpleGraph.card_filter_adjEigenvalues_eq_natCast_mul_succ_le_card` on
`K₃ = (⊤ : SimpleGraph (Fin 3))`: the maximum degree `2` occurs as an adjacency eigenvalue with
multiplicity `1`, attaining `1 * (2 + 1) = 3 = Fintype.card (Fin 3)`. -/
theorem card_filter_adjEigenvalues_eq_two_top_fin_three :
    #(Finset.univ.filter fun i ↦ (⊤ : SimpleGraph (Fin 3)).adjEigenvalues i = 2) = 1 := by
  have hmax : (⊤ : SimpleGraph (Fin 3)).maxDegree ≤ 2 := by decide
  have hle_mul :
      #(Finset.univ.filter fun i ↦ (⊤ : SimpleGraph (Fin 3)).adjEigenvalues i = ((2 : ℕ) : ℝ)) *
        (2 + 1) ≤ 3 :=
    (card_filter_adjEigenvalues_eq_natCast_mul_succ_le_card (⊤ : SimpleGraph (Fin 3)) hmax).trans_eq
      (Fintype.card_fin 3)
  have hle : #(Finset.univ.filter fun i ↦ (⊤ : SimpleGraph (Fin 3)).adjEigenvalues i = 2) ≤ 1 := by
    norm_num at hle_mul
    omega
  have hmem :
      (⟨0, by simp⟩ : Fin (Fintype.card (Fin 3))) ∈
        Finset.univ.filter (fun i ↦ (⊤ : SimpleGraph (Fin 3)).adjEigenvalues i = 2) := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← (⊤ : SimpleGraph (Fin 3)).adjSpectralRadius_eq_adjEigenvalues_zero,
      adjSpectralRadius_top, Fintype.card_fin]
    norm_num
  have hpos : 1 ≤ #(Finset.univ.filter fun i ↦ (⊤ : SimpleGraph (Fin 3)).adjEigenvalues i = 2) :=
    Finset.card_pos.mpr ⟨_, hmem⟩
  omega

/-- On `K₃ = (⊤ : SimpleGraph (Fin 3))`, the third adjacency spectral moment equals `6`. -/
theorem sum_adjEigenvalues_cube_top_fin_three :
    ∑ i : Fin (Fintype.card (Fin 3)), (⊤ : SimpleGraph (Fin 3)).adjEigenvalues i ^ 3 = 6 := by
  rw [sum_adjEigenvalues_cube_eq_six_mul_triangleCount,
    show (⊤ : SimpleGraph (Fin 3)).triangleCount = 1 from triangleCount_completeGraph_fin_three]
  norm_num

/-- On the triangle-free `4`-cycle `cycleGraph 4`, the third adjacency spectral moment vanishes. -/
theorem sum_adjEigenvalues_cube_cycleGraph_four :
    ∑ i : Fin (Fintype.card (Fin 4)), (cycleGraph 4).adjEigenvalues i ^ 3 = 0 := by
  rw [sum_adjEigenvalues_cube_eq_six_mul_triangleCount, triangleCount_cycleGraph_four]
  norm_num

/-- Sharpness witness for
`PaperLib.SimpleGraph.two_mul_averageDegree_sq_sub_mul_card_le_sum_adjEigenvalues_pow_four` on
`K₃ = (⊤ : SimpleGraph (Fin 3))`: both the fourth adjacency spectral moment and
`(2 * d̄(K₃)² - d̄(K₃)) * |Fin 3|` equal `18`. -/
theorem sum_adjEigenvalues_pow_four_top_fin_three :
    ∑ i : Fin (Fintype.card (Fin 3)), (⊤ : SimpleGraph (Fin 3)).adjEigenvalues i ^ 4 = 18 ∧
      (2 * (⊤ : SimpleGraph (Fin 3)).averageDegree ^ 2 -
          (⊤ : SimpleGraph (Fin 3)).averageDegree) * (Fintype.card (Fin 3) : ℝ) = 18 := by
  refine ⟨?_, ?_⟩
  · rw [← (⊤ : SimpleGraph (Fin 3)).trace_adjMatrix_pow_eq_sum_adjEigenvalues_pow 4,
      (⊤ : SimpleGraph (Fin 3)).trace_adjMatrix_pow_four_eq_add_sum_sq_degree_sub,
      cycleCount_four_top, Fintype.card_fin]
    have hedge : #(⊤ : SimpleGraph (Fin 3)).edgeFinset = 3 := by decide
    have hdeg : ∀ v : Fin 3, (⊤ : SimpleGraph (Fin 3)).degree v = 2 := by decide
    rw [hedge]
    simp only [hdeg]
    norm_num
  · rw [averageDegree_top, Fintype.card_fin]
    norm_num

end Benchmarks

end PaperLib.SimpleGraph
