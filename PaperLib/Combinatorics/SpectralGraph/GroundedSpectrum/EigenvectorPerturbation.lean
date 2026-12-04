module

public import PaperLib.Combinatorics.SpectralGraph.GroundedSpectrum.EigenvalueBounds
public import PaperLib.Combinatorics.SpectralGraph.BoxProduct

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Eigenvector Uniformity Perturbation Bounds and Asymptotic Eigenvalue Tightness

Viewing the vertex-grounded Laplacian $L_g(G, S) = L(G[V \setminus S]) + \mathrm{diag}(\alpha)$ as a
nonnegative diagonal perturbation of the induced Laplacian $\bar{L} = L(G[V \setminus S])$,
this module bounds how far the Perron–Frobenius eigenvector $x$ of $\lambda(L_g(G, S))$ can deviate
from the constant vector $\mathbf{1}$, and deduces asymptotic tightness criteria for the cut-ratio
approximation $|\partial_G S| / (|V| - |S|)$:

1. **Mean-deviation orthogonal decomposition**: `PaperLib.SimpleGraph.eigenvectorMean x` ($\gamma$)
   and `PaperLib.SimpleGraph.eigenvectorDeviation x` ($d = x - \gamma \mathbf{1}$), proving
   $\sum_i d_i = 0$, $\bar{L} x = \bar{L} d$, and the residual identity
   $\bar{L} d = (\lambda I - \Delta) x$.
2. **Algebraic-connectivity resolvent and norm bounds**: using the variational Fiedler bound
   $\lambda_2(\bar{L}) \|d\|_2^2 \le d^\top \bar{L} d$ and Cauchy–Schwarz,
   $$\lambda_2(\bar{L})^2 \sum_{i \notin S} d_i^2 \;\le\;
     \sum_{i \notin S} (\lambda - \alpha_i)^2 x_i^2 \;\le\; 2 |S| |\partial_G S|,$$
   together with the intermediate estimates $(|V| - |S|) \lambda^2 \le |S| |\partial_G S|$ and
   $\sum_{i \notin S} \alpha_i^2 \le |S| |\partial_G S|$.
3. **Spread lower bound and $L^\infty$ minimum-component theorem**: for any $x$ with
   $\max_i x_i = 1$ and $x_{\min} = \inf_i x_i$,
   $$\frac{1}{2} (1 - x_{\min})^2 \;\le\; (1 - \gamma)^2 + (\gamma - x_{\min})^2 \;\le\;
     \sum_{i \notin S} d_i^2,$$
   yielding when $|V \setminus S| \ge 2$ and $G[V \setminus S]$ is connected:
   $$x_{\min} \;\ge\; 1 - \frac{2 \sqrt{|S| |\partial_G S|}}{\lambda_2(G[V \setminus S])}, \qquad
     \frac{|\partial_G S|}{|V| - |S|}
       \left(1 - \frac{2 \sqrt{|S| |\partial_G S|}}{\lambda_2(G[V \setminus S])}\right) \;\le\;
     \lambda(L_g(G, S)) \;\le\; \frac{|\partial_G S|}{|V| - |S|}.$$
4. **Asymptotic tightness regimes**: along any sequence of graphs $(G_n, S_n)$ with connected
   nontrivial ungrounded subgraphs,
   - a uniform strict bound $2 \sqrt{|S_n| |\partial_{G_n} S_n|} / \lambda_2(\bar{L}_n) \le 1 - c$
     ($c > 0$) yields $c \cdot \frac{|\partial_{G_n} S_n|}{|V_n| - |S_n|} \le \lambda_n \le
     \frac{|\partial_{G_n} S_n|}{|V_n| - |S_n|}$;
   - convergence $\sqrt{|S_n| |\partial_{G_n} S_n|} / \lambda_2(\bar{L}_n) \to 0$ yields exact
     first-order asymptotic equivalence $(1 - o(1)) \frac{|\partial_{G_n} S_n|}{|V_n| - |S_n|} \le
     \lambda_n \le \frac{|\partial_{G_n} S_n|}{|V_n| - |S_n|}$.

## Main declarations

- `PaperLib.SimpleGraph.eigenvectorMean`, `PaperLib.SimpleGraph.eigenvectorMean_def`,
  `PaperLib.SimpleGraph.eigenvectorDeviation`, `PaperLib.SimpleGraph.eigenvectorDeviation_def`,
  `PaperLib.SimpleGraph.sum_eigenvectorDeviation_eq_zero`,
  `PaperLib.SimpleGraph.lapMatrix_mulVec_const_eq_zero`,
  `PaperLib.SimpleGraph.lapMatrix_induce_mulVec_eigenvectorDeviation`
- `PaperLib.SimpleGraph.algebraicConnectivity_sq_mul_sum_deviation_sq_le`,
  `PaperLib.SimpleGraph.card_compl_mul_groundedMinEigenvalue_sq_le`,
  `PaperLib.SimpleGraph.sum_groundedDegree_sq_le`,
  `PaperLib.SimpleGraph.sum_eigenvalue_sub_groundedDegree_sq_mul_le`,
  `PaperLib.SimpleGraph.half_one_sub_inf_sq_le_sum_deviation_sq`
- `PaperLib.SimpleGraph.one_sub_two_sqrt_div_algebraicConnectivity_le_inf`,
  `PaperLib.SimpleGraph.groundedMinEigenvalue_perturbation_sandwich`,
  `PaperLib.SimpleGraph.eventually_const_mul_le_groundedMinEigenvalue_of_ratio_le`,
  `PaperLib.SimpleGraph.tendsto_groundedMinEigenvalue_ratio_of_tendsto_zero`

## References

- Chandler Davis and W. M. Kahan, *The Rotation of Eigenvectors by a Perturbation. III*,
  SIAM Journal on Numerical Analysis 7 (1970), 1–46. DOI: 10.1137/0707001.
- Ulla Miekkala, *Graph properties for splitting with grounded Laplacian matrices*, BIT 33 (1993),
  485–495. DOI: 10.1007/bf01990530.
- Roger A. Horn and Charles R. Johnson, *Matrix Analysis*, Cambridge University Press, 1985.
  DOI: 10.1017/cbo9780511810817.
- Andries E. Brouwer and Willem H. Haemers, *Spectra of Graphs*, Springer, 2011.
  DOI: 10.1007/978-1-4614-1939-6.
-/

public section

open Filter Finset Matrix _root_.SimpleGraph
open scoped BigOperators Matrix Topology

namespace PaperLib.SimpleGraph

private lemma card_subtype_notMem_pert {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    Fintype.card {v : V // v ∉ S} = Fintype.card V - S.card := by
  have hmap : (Finset.univ : Finset {v : V // v ∉ S}).map ⟨Subtype.val, Subtype.val_injective⟩ =
      Sᶜ := by ext v; simp
  rw [← Finset.card_univ, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hmap,
    Finset.card_compl]

private lemma card_compl_real_pos_pert {V : Type*} [Fintype V] (S : Finset V)
    [Nonempty {v : V // v ∉ S}] :
    (0 : ℝ) < Fintype.card V - S.card := by
  classical
  rw [← Nat.cast_sub S.card_le_univ, ← card_subtype_notMem_pert S]
  exact Nat.cast_pos.mpr Fintype.card_pos

/-! ### 1. Orthogonal Mean-Deviation Decomposition -/

section Decomposition

variable {U : Type*} [Fintype U]

/-- Arithmetic mean $\gamma = |U|^{-1} \sum_{u \in U} x_u$ of a vector $x : U \to \mathbb{R}$. -/
noncomputable def eigenvectorMean (x : U → ℝ) : ℝ :=
  (∑ u : U, x u) / (Fintype.card U : ℝ)

/-- Definitional expansion of `PaperLib.SimpleGraph.eigenvectorMean`. -/
theorem eigenvectorMean_def (x : U → ℝ) :
    eigenvectorMean x = (∑ u : U, x u) / (Fintype.card U : ℝ) := by
  unfold eigenvectorMean; rfl

/-- Zero-sum deviation component $d_u = x_u - \gamma$ orthogonal to $\mathbf{1}$. -/
noncomputable def eigenvectorDeviation (x : U → ℝ) (u : U) : ℝ :=
  x u - eigenvectorMean x

/-- Definitional expansion of `PaperLib.SimpleGraph.eigenvectorDeviation`. -/
theorem eigenvectorDeviation_def (x : U → ℝ) (u : U) :
    eigenvectorDeviation x u = x u - eigenvectorMean x := by
  unfold eigenvectorDeviation; rfl

/-- On a nonempty finite index type, `eigenvectorDeviation x` sums to zero (`d ⊥ 1`). -/
theorem sum_eigenvectorDeviation_eq_zero [Nonempty U] (x : U → ℝ) :
    ∑ u : U, eigenvectorDeviation x u = 0 := by
  have hcard : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [eigenvectorDeviation_def, eigenvectorMean_def, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hcard, sub_self]

/-- Every combinatorial graph Laplacian annihilates constant vectors: $L(H)(c \mathbf{1}) = 0$. -/
theorem lapMatrix_mulVec_const_eq_zero [DecidableEq U] (H : SimpleGraph U)
    [DecidableRel H.Adj] (c : ℝ) :
    H.lapMatrix ℝ *ᵥ (fun _ ↦ c) = 0 := by
  rw [H.lapMatrix_mulVec_eq_zero_iff_forall_adj]
  intro _ _ _
  rfl

end Decomposition

/-! ### 2. Resolvent Inequality, Perturbation Norm Bounds, and Spread Estimate -/

section PerturbationBounds

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Residual Laplacian equation on $G[V \setminus S]$: for any eigenvector $x$ of $L_g(G, S)$ with
eigenvalue $\mu$, $L(G[V \setminus S]) d = (\mu I - \mathrm{diag}(\alpha)) x$. -/
theorem lapMatrix_induce_mulVec_eigenvectorDeviation {S : Finset V}
    {x : {v : V // v ∉ S} → ℝ} {μ : ℝ}
    (heig : dirichletLapMatrix ℝ G S *ᵥ x = μ • x) :
    (G.induce {v : V | v ∉ S}).lapMatrix ℝ *ᵥ eigenvectorDeviation x =
      fun u ↦ (μ - (groundedDegree G S u.1 : ℝ)) * x u := by
  have hdev : eigenvectorDeviation x = x - fun _ ↦ eigenvectorMean x := by
    ext u; exact eigenvectorDeviation_def x u
  have hconst0 := lapMatrix_mulVec_const_eq_zero (G.induce {v : V | v ∉ S}) (eigenvectorMean x)
  rw [hdev, mulVec_sub]
  change (G.induce {v : V | v ∉ S}).lapMatrix ℝ *ᵥ x -
    (G.induce {v : V | v ∉ S}).lapMatrix ℝ *ᵥ (fun _ ↦ eigenvectorMean x) = _
  rw [hconst0, sub_zero]
  have hdecomp := congrArg (· *ᵥ x) (dirichletLapMatrix_eq_lapMatrix_induce_add_diagonal ℝ G S)
  simp only [add_mulVec] at hdecomp
  ext u
  have hu := congrFun (hdecomp.symm.trans heig) u
  simp only [Pi.add_apply, mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hu
  change ((G.induce {v : V | v ∉ S}).lapMatrix ℝ *ᵥ x) u =
    (μ - (groundedDegree G S u.1 : ℝ)) * x u
  linarith

/-- Squared resolvent bound via algebraic connectivity and Cauchy–Schwarz:
$\lambda_2(G[V \setminus S])^2 \sum_{u \notin S} d_u^2 \le
\sum_{u \notin S} (\mu - \alpha_u)^2 x_u^2$. -/
theorem algebraicConnectivity_sq_mul_sum_deviation_sq_le {S : Finset V}
    [Nonempty {v : V // v ∉ S}]
    {x : {v : V // v ∉ S} → ℝ} {μ : ℝ}
    (heig : dirichletLapMatrix ℝ G S *ᵥ x = μ • x) :
    (G.induce {v : V | v ∉ S}).algebraicConnectivity ^ 2 *
        (∑ u : {v : V // v ∉ S}, eigenvectorDeviation x u ^ 2) ≤
      ∑ u : {v : V // v ∉ S}, ((μ - (groundedDegree G S u.1 : ℝ)) * x u) ^ 2 := by
  let H := G.induce {v : V | v ∉ S}
  let d := eigenvectorDeviation x
  let r : {v : V // v ∉ S} → ℝ := fun u ↦ (μ - (groundedDegree G S u.1 : ℝ)) * x u
  have hsum0 : ∑ u : {v : V // v ∉ S}, d u = 0 := sum_eigenvectorDeviation_eq_zero x
  have hfiedler : H.algebraicConnectivity * ∑ u, d u ^ 2 ≤ d ⬝ᵥ (H.lapMatrix ℝ *ᵥ d) :=
    algebraicConnectivity_mul_sum_sq_le_lapMatrix H hsum0
  rw [lapMatrix_induce_mulVec_eigenvectorDeviation G heig] at hfiedler
  have hac_nonneg : 0 ≤ H.algebraicConnectivity := algebraicConnectivity_nonneg H
  have hd_nonneg : 0 ≤ ∑ u, d u ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hlhs_nonneg : 0 ≤ H.algebraicConnectivity * ∑ u, d u ^ 2 :=
    mul_nonneg hac_nonneg hd_nonneg
  have hcs : (d ⬝ᵥ r) ^ 2 ≤ (∑ u, d u ^ 2) * (∑ u, r u ^ 2) := by
    simpa [dotProduct] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset {v : V // v ∉ S}) d r
  have hsq_le : (H.algebraicConnectivity * ∑ u, d u ^ 2) ^ 2 ≤
      (∑ u, d u ^ 2) * (∑ u, r u ^ 2) :=
    (pow_le_pow_left₀ hlhs_nonneg hfiedler 2).trans hcs
  by_cases hd0 : ∑ u, d u ^ 2 = 0
  · rw [hd0, mul_zero]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · have hd_pos : 0 < ∑ u, d u ^ 2 := lt_of_le_of_ne hd_nonneg (Ne.symm hd0)
    have hmul : (∑ u, d u ^ 2) * (H.algebraicConnectivity ^ 2 * ∑ u, d u ^ 2) ≤
        (∑ u, d u ^ 2) * ∑ u, r u ^ 2 := by
      calc (∑ u, d u ^ 2) * (H.algebraicConnectivity ^ 2 * ∑ u, d u ^ 2)
          = (H.algebraicConnectivity * ∑ u, d u ^ 2) ^ 2 := by ring
        _ ≤ (∑ u, d u ^ 2) * ∑ u, r u ^ 2 := hsq_le
    exact le_of_mul_le_mul_left hmul hd_pos

/-- Intermediate eigenvalue-square estimate:
$(|V| - |S|) \lambda(L_g(G, S))^2 \le |\partial_G S|^2 / (|V| - |S|) \le |S| |\partial_G S|$. -/
theorem card_compl_mul_groundedMinEigenvalue_sq_le (S : Finset V)
    [Nonempty {v : V // v ∉ S}] :
    (Fintype.card V - S.card : ℝ) * groundedMinEigenvalue G S ^ 2 ≤
      (S.card : ℝ) * (edgeBoundaryCard G S : ℝ) := by
  have hpos_compl : (0 : ℝ) < Fintype.card V - S.card := card_compl_real_pos_pert S
  have hlam_nonneg : 0 ≤ groundedMinEigenvalue G S := groundedMinEigenvalue_nonneg G S
  have hlam_hi : (Fintype.card V - S.card : ℝ) * groundedMinEigenvalue G S ≤
      (edgeBoundaryCard G S : ℝ) := by
    have hdiv := groundedMinEigenvalue_le_edgeBoundaryCard_div_compl G S
    exact (le_div_iff₀ hpos_compl).mp hdiv |> fun h ↦ by linarith
  have hlam_card : groundedMinEigenvalue G S ≤ (S.card : ℝ) := groundedMinEigenvalue_le_card G S
  calc (Fintype.card V - S.card : ℝ) * groundedMinEigenvalue G S ^ 2
      = groundedMinEigenvalue G S *
          ((Fintype.card V - S.card : ℝ) * groundedMinEigenvalue G S) := by ring
    _ ≤ (S.card : ℝ) * (edgeBoundaryCard G S : ℝ) :=
        mul_le_mul hlam_card hlam_hi
          (mul_nonneg hpos_compl.le hlam_nonneg) (Nat.cast_nonneg _)

/-- Grounded degree second-moment bound:
$\sum_{u \notin S} \alpha_u^2 \le |S| \sum_{u \notin S} \alpha_u = |S| |\partial_G S|$. -/
theorem sum_groundedDegree_sq_le (S : Finset V) :
    ∑ u : {v : V // v ∉ S}, (groundedDegree G S u.1 : ℝ) ^ 2 ≤
      (S.card : ℝ) * (edgeBoundaryCard G S : ℝ) := by
  rw [edgeBoundaryCard_eq_sum_groundedDegree G S, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (groundedDegree_le_card G S u.1))
    (Nat.cast_nonneg _)

/-- Residual norm bound: for any vector $0 \le x \le 1$,
$\sum_{u \notin S} ((\lambda(L_g) - \alpha_u) x_u)^2 \le 2 |S| |\partial_G S|$. -/
theorem sum_eigenvalue_sub_groundedDegree_sq_mul_le (S : Finset V)
    [Nonempty {v : V // v ∉ S}]
    {x : {v : V // v ∉ S} → ℝ} (hx_nonneg : ∀ u, 0 ≤ x u) (hx_le : ∀ u, x u ≤ 1) :
    ∑ u : {v : V // v ∉ S},
        ((groundedMinEigenvalue G S - (groundedDegree G S u.1 : ℝ)) * x u) ^ 2 ≤
      2 * (S.card : ℝ) * (edgeBoundaryCard G S : ℝ) := by
  let lam := groundedMinEigenvalue G S
  have hcard_compl : (Fintype.card {v : V // v ∉ S} : ℝ) = (Fintype.card V - S.card : ℝ) := by
    rw [card_subtype_notMem_pert S, Nat.cast_sub S.card_le_univ]
  have hx_sq : ∀ u, x u ^ 2 ≤ 1 := fun u ↦ by nlinarith [hx_nonneg u, hx_le u]
  have hstep1 : ∑ u : {v : V // v ∉ S}, ((lam - (groundedDegree G S u.1 : ℝ)) * x u) ^ 2 ≤
      ∑ u : {v : V // v ∉ S}, (lam - (groundedDegree G S u.1 : ℝ)) ^ 2 := by
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (hx_sq u)
  have hexpand : ∑ u : {v : V // v ∉ S}, (lam - (groundedDegree G S u.1 : ℝ)) ^ 2 =
      (Fintype.card V - S.card : ℝ) * lam ^ 2 -
        2 * lam * (edgeBoundaryCard G S : ℝ) +
        ∑ u : {v : V // v ∉ S}, (groundedDegree G S u.1 : ℝ) ^ 2 := by
    have hterm : ∀ u : {v : V // v ∉ S}, (lam - (groundedDegree G S u.1 : ℝ)) ^ 2 =
        lam ^ 2 - 2 * lam * (groundedDegree G S u.1 : ℝ) +
          (groundedDegree G S u.1 : ℝ) ^ 2 := fun _ ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hcard_compl]
    rw [edgeBoundaryCard_eq_sum_groundedDegree G S, Nat.cast_sum]
  have hlam_sq := card_compl_mul_groundedMinEigenvalue_sq_le G S
  have hdeg_sq := sum_groundedDegree_sq_le G S
  have hcross_nonneg : 0 ≤ 2 * lam * (edgeBoundaryCard G S : ℝ) :=
    mul_nonneg (mul_nonneg zero_le_two (groundedMinEigenvalue_nonneg G S)) (Nat.cast_nonneg _)
  linarith

/-- Variance/spread lower bound: for any vector $x \le 1$ attaining $\max_u x_u = 1$ with minimum
$x_{\min} = \inf'_u x_u$ and mean $\gamma$,
$\frac{1}{2} (1 - x_{\min})^2 \le (1 - \gamma)^2 + (\gamma - x_{\min})^2 \le \sum_u d_u^2$. -/
theorem half_one_sub_inf_sq_le_sum_deviation_sq {U : Type*} [Fintype U]
    [Nonempty U] {x : U → ℝ} (hx_le : ∀ u, x u ≤ 1) (hx_max : ∃ u, x u = 1) :
    let xmin := Finset.univ.inf' Finset.univ_nonempty x
    let γ := eigenvectorMean x
    (1 / 2 : ℝ) * (1 - xmin) ^ 2 ≤ (1 - γ) ^ 2 + (γ - xmin) ^ 2 ∧
      (1 - γ) ^ 2 + (γ - xmin) ^ 2 ≤ ∑ u : U, eigenvectorDeviation x u ^ 2 := by
  intro xmin γ
  have halg : (1 / 2 : ℝ) * (1 - xmin) ^ 2 ≤ (1 - γ) ^ 2 + (γ - xmin) ^ 2 := by
    have hsq : 0 ≤ ((1 - γ) - (γ - xmin)) ^ 2 := sq_nonneg _
    linarith
  refine ⟨halg, ?_⟩
  obtain ⟨umax, humax⟩ := hx_max
  obtain ⟨umin, _, humin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
  have hxmin_eq : x umin = xmin := humin.symm
  by_cases heq : umax = umin
  · have hxmin1 : xmin = 1 := by rw [← hxmin_eq, ← heq, humax]
    have hx_const : ∀ u, x u = 1 := fun u ↦
      le_antisymm (hx_le u) (hxmin1 ▸ Finset.inf'_le x (Finset.mem_univ u))
    have hγ1 : γ = 1 := by
      have hcard : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp [γ, eigenvectorMean_def, hx_const, hcard]
    rw [hxmin1, hγ1]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · classical
    have hpair : ({umax, umin} : Finset U) ⊆ Finset.univ := Finset.subset_univ _
    have hsum_pair : ∑ u ∈ ({umax, umin} : Finset U), eigenvectorDeviation x u ^ 2 ≤
        ∑ u : U, eigenvectorDeviation x u ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    rw [Finset.sum_pair heq] at hsum_pair
    have hd_max : eigenvectorDeviation x umax ^ 2 = (1 - γ) ^ 2 := by
      rw [eigenvectorDeviation_def, humax]
    have hd_min : eigenvectorDeviation x umin ^ 2 = (γ - xmin) ^ 2 := by
      rw [eigenvectorDeviation_def, hxmin_eq]
      ring
    linarith

end PerturbationBounds

/-! ### 3. Main $L^\infty$ Eigenvector Bound and Asymptotic Tightness -/

section MainPerturbationAndTightness

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Eigenvector Minimum-Component Perturbation Bound**: when $|V \setminus S| \ge 2$
(`[Nontrivial {v : V // v ∉ S}]`) and $G[V \setminus S]$ is connected, every nonnegative
$L^\infty$-unit eigenvector $x$ of $\lambda(L_g(G, S))$ satisfies
$$1 - \frac{2 \sqrt{|S| |\partial_G S|}}{\lambda_2(G[V \setminus S])} \;\le\;
  \inf_{u \notin S} x_u.$$ -/
theorem one_sub_two_sqrt_div_algebraicConnectivity_le_inf {S : Finset V}
    [Nontrivial {v : V // v ∉ S}]
    (hconn : (G.induce {v : V | v ∉ S}).Connected)
    {x : {v : V // v ∉ S} → ℝ}
    (hx_nonneg : ∀ u, 0 ≤ x u) (hx_le : ∀ u, x u ≤ 1) (hx_max : ∃ u, x u = 1)
    (hx_eig : dirichletLapMatrix ℝ G S *ᵥ x = groundedMinEigenvalue G S • x) :
    1 - 2 * Real.sqrt ((S.card : ℝ) * (edgeBoundaryCard G S : ℝ)) /
        (G.induce {v : V | v ∉ S}).algebraicConnectivity ≤
      Finset.univ.inf' Finset.univ_nonempty x := by
  let H := G.induce {v : V | v ∉ S}
  let xmin := Finset.univ.inf' Finset.univ_nonempty x
  have hac_pos : 0 < H.algebraicConnectivity :=
    (algebraicConnectivity_pos_iff_connected H).mpr hconn
  have ⟨hspread1, hspread2⟩ := half_one_sub_inf_sq_le_sum_deviation_sq hx_le hx_max
  have hres := algebraicConnectivity_sq_mul_sum_deviation_sq_le G hx_eig
  have hnorm := sum_eigenvalue_sub_groundedDegree_sq_mul_le G S hx_nonneg hx_le
  have hcomb : H.algebraicConnectivity ^ 2 * ((1 - xmin) ^ 2) ≤
      4 * ((S.card : ℝ) * (edgeBoundaryCard G S : ℝ)) := by
    have h1 : H.algebraicConnectivity ^ 2 * ((1 / 2 : ℝ) * (1 - xmin) ^ 2) ≤
        H.algebraicConnectivity ^ 2 * ∑ u, eigenvectorDeviation x u ^ 2 :=
      mul_le_mul_of_nonneg_left (hspread1.trans hspread2) (sq_nonneg _)
    have h2 := h1.trans (hres.trans hnorm)
    linarith
  have hxmin_le_one : xmin ≤ 1 := by
    obtain ⟨u₀⟩ := (inferInstance : Nonempty {v : V // v ∉ S})
    exact (Finset.inf'_le x (Finset.mem_univ u₀)).trans (hx_le u₀)
  have hlhs_nonneg : 0 ≤ H.algebraicConnectivity * (1 - xmin) :=
    mul_nonneg hac_pos.le (by linarith)
  have hprod_nonneg : 0 ≤ (S.card : ℝ) * (edgeBoundaryCard G S : ℝ) := by positivity
  have hsq_eq : (2 * Real.sqrt ((S.card : ℝ) * (edgeBoundaryCard G S : ℝ))) ^ 2 =
      4 * ((S.card : ℝ) * (edgeBoundaryCard G S : ℝ)) := by
    rw [mul_pow, Real.sq_sqrt hprod_nonneg]
    ring
  have hsq_lhs : (H.algebraicConnectivity * (1 - xmin)) ^ 2 ≤
      (2 * Real.sqrt ((S.card : ℝ) * (edgeBoundaryCard G S : ℝ))) ^ 2 := by
    rw [hsq_eq]
    calc (H.algebraicConnectivity * (1 - xmin)) ^ 2
        = H.algebraicConnectivity ^ 2 * ((1 - xmin) ^ 2) := by ring
      _ ≤ 4 * ((S.card : ℝ) * (edgeBoundaryCard G S : ℝ)) := hcomb
  have hlin : H.algebraicConnectivity * (1 - xmin) ≤
      2 * Real.sqrt ((S.card : ℝ) * (edgeBoundaryCard G S : ℝ)) := by
    have hsqrt := Real.sqrt_le_sqrt hsq_lhs
    rwa [Real.sqrt_sq hlhs_nonneg, Real.sqrt_sq (by positivity)] at hsqrt
  have hdiv : 1 - xmin ≤
      2 * Real.sqrt ((S.card : ℝ) * (edgeBoundaryCard G S : ℝ)) / H.algebraicConnectivity :=
    (le_div_iff₀ hac_pos).mpr (by linarith)
  linarith

/-- **Direct Perturbation Eigenvalue Sandwich**: without mentioning any eigenvector, whenever
$|V \setminus S| \ge 2$ and $G[V \setminus S]$ is connected,
$$\frac{|\partial_G S|}{|V| - |S|}
    \left(1 - \frac{2 \sqrt{|S| |\partial_G S|}}{\lambda_2(G[V \setminus S])}\right)
  \;\le\; \lambda(L_g(G, S)) \;\le\; \frac{|\partial_G S|}{|V| - |S|}.$$ -/
theorem groundedMinEigenvalue_perturbation_sandwich {S : Finset V}
    [Nontrivial {v : V // v ∉ S}]
    (hconn : (G.induce {v : V | v ∉ S}).Connected) :
    (edgeBoundaryCard G S : ℝ) / (Fintype.card V - S.card : ℝ) *
        (1 - 2 * Real.sqrt ((S.card : ℝ) * (edgeBoundaryCard G S : ℝ)) /
          (G.induce {v : V | v ∉ S}).algebraicConnectivity) ≤
      groundedMinEigenvalue G S ∧
      groundedMinEigenvalue G S ≤
        (edgeBoundaryCard G S : ℝ) / (Fintype.card V - S.card : ℝ) := by
  obtain ⟨x, hx_nonneg, hx_le, hx_max, hx_eig⟩ :=
    exists_nonneg_linfty_eigenvector_groundedMinEigenvalue G S
  have hxmin := one_sub_two_sqrt_div_algebraicConnectivity_le_inf G hconn
    hx_nonneg hx_le hx_max hx_eig
  have hlo := edgeBoundaryCard_div_compl_mul_inf_le_groundedMinEigenvalue G S hx_le hx_eig
  have hpos_compl : (0 : ℝ) < Fintype.card V - S.card := card_compl_real_pos_pert S
  have hcoef_nonneg : 0 ≤ (edgeBoundaryCard G S : ℝ) / (Fintype.card V - S.card : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hpos_compl.le
  exact ⟨(mul_le_mul_of_nonneg_left hxmin hcoef_nonneg).trans hlo,
    groundedMinEigenvalue_le_edgeBoundaryCard_div_compl G S⟩

end MainPerturbationAndTightness

section AsymptoticTightness

/-- **Asymptotic Tightness (Order-of-Magnitude Regime)**: if eventually $|V_n \setminus S_n| \ge 2$,
$G_n[V_n \setminus S_n]$ is connected, and
$2 \sqrt{|S_n| |\partial_{G_n} S_n|} / \lambda_2(G_n[V_n \setminus S_n]) \le 1 - c$, then
eventually
$c \frac{|\partial_{G_n} S_n|}{|V_n| - |S_n|} \le \lambda(L_g(G_n, S_n)) \le
\frac{|\partial_{G_n} S_n|}{|V_n| - |S_n|}$. -/
theorem eventually_const_mul_le_groundedMinEigenvalue_of_ratio_le
    {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (G : ∀ n, SimpleGraph (V n)) [∀ n, DecidableRel (G n).Adj]
    (S : ∀ n, Finset (V n)) {c : ℝ}
    (hnt : ∀ᶠ n in atTop, Nontrivial {v : V n // v ∉ S n})
    (hconn : ∀ᶠ n in atTop, ((G n).induce {v : V n | v ∉ S n}).Connected)
    (hratio : ∀ᶠ n in atTop,
      2 * Real.sqrt (((S n).card : ℝ) * (edgeBoundaryCard (G n) (S n) : ℝ)) /
        ((G n).induce {v : V n | v ∉ S n}).algebraicConnectivity ≤ 1 - c) :
    ∀ᶠ n in atTop,
      c * ((edgeBoundaryCard (G n) (S n) : ℝ) / (Fintype.card (V n) - (S n).card : ℝ)) ≤
        groundedMinEigenvalue (G n) (S n) ∧
      groundedMinEigenvalue (G n) (S n) ≤
        (edgeBoundaryCard (G n) (S n) : ℝ) / (Fintype.card (V n) - (S n).card : ℝ) := by
  filter_upwards [hnt, hconn, hratio] with n hnt_n hconn_n hrat_n
  have _inst : Nonempty {v : V n // v ∉ S n} := hnt_n.to_nonempty
  have ⟨hlo, hhi⟩ := @groundedMinEigenvalue_perturbation_sandwich (V n) _ _ (G n) _ (S n)
    hnt_n hconn_n
  have hpos_compl : (0 : ℝ) < Fintype.card (V n) - (S n).card := card_compl_real_pos_pert (S n)
  have hcoef : 0 ≤ (edgeBoundaryCard (G n) (S n) : ℝ) / (Fintype.card (V n) - (S n).card : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hpos_compl.le
  refine ⟨?_, hhi⟩
  have hsub : c ≤ 1 - 2 * Real.sqrt (((S n).card : ℝ) * (edgeBoundaryCard (G n) (S n) : ℝ)) /
      ((G n).induce {v : V n | v ∉ S n}).algebraicConnectivity := by linarith
  calc c * ((edgeBoundaryCard (G n) (S n) : ℝ) / (Fintype.card (V n) - (S n).card : ℝ))
      = ((edgeBoundaryCard (G n) (S n) : ℝ) / (Fintype.card (V n) - (S n).card : ℝ)) * c :=
        mul_comm _ _
    _ ≤ ((edgeBoundaryCard (G n) (S n) : ℝ) / (Fintype.card (V n) - (S n).card : ℝ)) *
          (1 - 2 * Real.sqrt (((S n).card : ℝ) * (edgeBoundaryCard (G n) (S n) : ℝ)) /
            ((G n).induce {v : V n | v ∉ S n}).algebraicConnectivity) :=
        mul_le_mul_of_nonneg_left hsub hcoef
    _ ≤ groundedMinEigenvalue (G n) (S n) := hlo

/-- **Asymptotic Tightness (Exact First-Order $(1 - o(1))$ Regime)**: if eventually
$|V_n \setminus S_n| \ge 2$, $G_n[V_n \setminus S_n]$ is connected, $|\partial_{G_n} S_n| > 0$,
and $\sqrt{|S_n| |\partial_{G_n} S_n|} / \lambda_2(G_n[V_n \setminus S_n]) \to 0$, then
$$\frac{\lambda(L_g(G_n, S_n))}{|\partial_{G_n} S_n| / (|V_n| - |S_n|)} \;\longrightarrow\; 1.$$ -/
theorem tendsto_groundedMinEigenvalue_ratio_of_tendsto_zero
    {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (G : ∀ n, SimpleGraph (V n)) [∀ n, DecidableRel (G n).Adj]
    (S : ∀ n, Finset (V n))
    (hnt : ∀ᶠ n in atTop, Nontrivial {v : V n // v ∉ S n})
    (hconn : ∀ᶠ n in atTop, ((G n).induce {v : V n | v ∉ S n}).Connected)
    (hbnd : ∀ᶠ n in atTop, 0 < edgeBoundaryCard (G n) (S n))
    (htend : Tendsto (fun n ↦
      Real.sqrt (((S n).card : ℝ) * (edgeBoundaryCard (G n) (S n) : ℝ)) /
        ((G n).induce {v : V n | v ∉ S n}).algebraicConnectivity) atTop (𝓝 0)) :
    Tendsto (fun n ↦
      groundedMinEigenvalue (G n) (S n) /
        ((edgeBoundaryCard (G n) (S n) : ℝ) / (Fintype.card (V n) - (S n).card : ℝ)))
      atTop (𝓝 1) := by
  have hlow_tend : Tendsto (fun n ↦
      1 - 2 * (Real.sqrt (((S n).card : ℝ) * (edgeBoundaryCard (G n) (S n) : ℝ)) /
        ((G n).induce {v : V n | v ∉ S n}).algebraicConnectivity)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (htend.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend tendsto_const_nhds ?_ ?_
  · filter_upwards [hnt, hconn, hbnd] with n hnt_n hconn_n hbnd_n
    have _inst : Nonempty {v : V n // v ∉ S n} := hnt_n.to_nonempty
    have ⟨hlo, _⟩ := @groundedMinEigenvalue_perturbation_sandwich (V n) _ _ (G n) _ (S n)
      hnt_n hconn_n
    have hpos_compl : (0 : ℝ) < Fintype.card (V n) - (S n).card := card_compl_real_pos_pert (S n)
    have hq_pos : 0 < (edgeBoundaryCard (G n) (S n) : ℝ) /
        (Fintype.card (V n) - (S n).card : ℝ) :=
      div_pos (Nat.cast_pos.mpr hbnd_n) hpos_compl
    rw [le_div_iff₀ hq_pos, mul_comm, ← mul_div_assoc]
    exact hlo
  · filter_upwards [hnt, hconn, hbnd] with n hnt_n hconn_n hbnd_n
    have _inst : Nonempty {v : V n // v ∉ S n} := hnt_n.to_nonempty
    have ⟨_, hhi⟩ := @groundedMinEigenvalue_perturbation_sandwich (V n) _ _ (G n) _ (S n)
      hnt_n hconn_n
    have hpos_compl : (0 : ℝ) < Fintype.card (V n) - (S n).card := card_compl_real_pos_pert (S n)
    have hq_pos : 0 < (edgeBoundaryCard (G n) (S n) : ℝ) /
        (Fintype.card (V n) - (S n).card : ℝ) :=
      div_pos (Nat.cast_pos.mpr hbnd_n) hpos_compl
    exact (div_le_one hq_pos).mpr hhi

end AsymptoticTightness

/-! ### 4. Concrete Non-Vacuity Witness -/

section Witness

/-- Concrete `[Nontrivial]` witness on $K_4$ (`⊤ : SimpleGraph (Fin 4)`) with $S = \{0\}$:
$|V \setminus S| = 3 \ge 2$, $G[V \setminus S] \cong K_3$ is connected, and the perturbation
sandwich holds with $\lambda(L_g(K_4, \{0\})) = 1 = |\partial S| / (4 - 1)$. -/
private theorem witness_eigenvectorPerturbation_fin_four :
    let K4 : SimpleGraph (Fin 4) := ⊤
    let S : Finset (Fin 4) := {0}
    have _inst : Nontrivial {v : Fin 4 // v ∉ S} :=
      ⟨⟨1, by decide⟩, ⟨2, by decide⟩, fun h ↦ by cases h⟩
    groundedMinEigenvalue K4 S = 1 ∧
      (edgeBoundaryCard K4 S : ℝ) / (Fintype.card (Fin 4) - S.card : ℝ) = 1 ∧
      (K4.induce {v : Fin 4 | v ∉ S}).Connected := by
  intro K4 S _inst
  have _hne : Nonempty {v : Fin 4 // v ∉ S} := ⟨⟨1, by decide⟩⟩
  have hconn : (K4.induce {v : Fin 4 | v ∉ S}).Connected := by
    refine _root_.SimpleGraph.Connected.mk fun ⟨u, _⟩ ⟨w, _⟩ ↦ ?_
    by_cases h : u = w
    · subst h; exact Reachable.rfl
    · exact Adj.reachable (by simpa [K4] using h)
  have hall : ∀ s ∈ S, ∀ v ∉ S, K4.Adj s v := by
    intro s hs v hv
    rw [Finset.mem_singleton.mp hs]
    change (0 : Fin 4) ≠ v; exact fun h0 ↦ hv (h0 ▸ Finset.mem_singleton_self 0)
  have hlam : groundedMinEigenvalue K4 S = 1 := by
    simpa [S] using (groundedMinEigenvalue_eq_card_iff K4 S).mpr hall
  have hbnd : edgeBoundaryCard K4 S = 3 := by decide
  refine ⟨hlam, ?_, hconn⟩
  rw [hbnd]
  simp [S]
  norm_num

end Witness

end PaperLib.SimpleGraph
