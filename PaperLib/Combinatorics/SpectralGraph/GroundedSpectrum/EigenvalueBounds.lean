module

public import PaperLib.Combinatorics.SpectralGraph.GroundedSpectrum.Basic

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smallest Eigenvalue, Perron–Frobenius Eigenvectors, and Cut-Ratio Sandwich Bounds

For a finite simple graph $G = (V, E)$ and a subset $S \subseteq V$ of grounded vertices, this
module develops the variational and Perron–Frobenius theory of the smallest eigenvalue
$\lambda(L_g(G, S))$ (`PaperLib.SimpleGraph.groundedMinEigenvalue G S`) of the vertex-grounded
Laplacian:

1. **Variational foundations and nonnegativity**: `PaperLib.SimpleGraph.groundedMinEigenvalue G S`,
   unconditional nonnegativity $0 \le \lambda(L_g(G, S))$, strict positivity when $L_g(G, S)$ is
   positive definite on a nonempty ungrounded set, Rayleigh lower/upper bounds, and PSD equality
   characterization ($u^\top L_g u = \lambda \|u\|_2^2 \iff L_g u = \lambda u$).
2. **Symmetric Z-matrix Perron–Frobenius theory**: entrywise absolute-value quadratic contraction
   $|u|^\top L_g |u| \le u^\top L_g u$, unconditional existence of a nonnegative $L^\infty$-unit
   eigenvector ($0 \le x \le 1$, $\max_i x_i = 1$, $L_g x = \lambda x$) on any nonempty ungrounded
   set, strict positivity of every nonzero nonnegative eigenvector when $G[V \setminus S]$ is
   connected, eigenvalue identification $\mu = \lambda(L_g)$ for any nonnegative eigenvector, and
   simplicity/uniqueness of the $L^\infty$-unit nonnegative eigenvector when $G[V \setminus S]$ is
   connected.
3. **Cut-ratio bottleneck sandwich**: for every nonempty $X \subseteq V \setminus S$ and every
   nonnegative $L^\infty$-unit eigenvector $x$ for $\lambda(L_g(G, S))$ with minimum entry
   $x_{\min} = \inf_{v \notin S} x_v$,
   $$\frac{|\partial_G S|}{|V| - |S|} x_{\min} \;\le\; \lambda(L_g(G, S)) \;\le\;
     \frac{|\partial_G X|}{|X|}, \qquad
     \lambda(L_g(G, S)) \;\le\; \frac{|\partial_G S|}{|V| - |S|}.$$
4. **Single-grounded-node and universal grounding bounds**: specialization to $S = \{s\}$ in terms
   of $d_G(s) / (|V| - 1)$, universal bound $\lambda(L_g(G, S)) \le |S|$, exact equality
   characterization $\lambda(L_g(G, S)) = |S| \iff \forall s \in S, \forall v \notin S, s \sim_G v$,
   and uniqueness vs non-uniqueness of $x_{\min} = 1$.

## Main declarations

- `PaperLib.SimpleGraph.groundedMinEigenvalue`, `PaperLib.SimpleGraph.groundedMinEigenvalue_def`,
  `PaperLib.SimpleGraph.groundedMinEigenvalue_nonneg`,
  `PaperLib.SimpleGraph.groundedMinEigenvalue_pos_of_posDef`,
  `PaperLib.SimpleGraph.Connected.groundedMinEigenvalue_pos`,
  `PaperLib.SimpleGraph.groundedMinEigenvalue_mul_dotProduct_le`,
  `PaperLib.SimpleGraph.groundedMinEigenvalue_le_rayleigh`,
  `PaperLib.SimpleGraph.dirichletLapMatrix_mulVec_eq_smul_of_rayleigh_eq`
- `PaperLib.SimpleGraph.abs_dotProduct_dirichletLapMatrix_le`,
  `PaperLib.SimpleGraph.exists_nonneg_linfty_eigenvector_groundedMinEigenvalue`,
  `PaperLib.SimpleGraph.pos_of_nonneg_eigenvector_dirichletLapMatrix`,
  `PaperLib.SimpleGraph.eq_groundedMinEigenvalue_of_nonneg_eigenvector`,
  `PaperLib.SimpleGraph.eq_smul_of_eigenvector_groundedMinEigenvalue`,
  `PaperLib.SimpleGraph.unique_nonneg_linfty_eigenvector_groundedMinEigenvalue`
- `PaperLib.SimpleGraph.groundedMinEigenvalue_le_edgeBoundaryCard_div_card`,
  `PaperLib.SimpleGraph.groundedMinEigenvalue_le_edgeBoundaryCard_div_compl`,
  `PaperLib.SimpleGraph.edgeBoundaryCard_div_compl_mul_le_groundedMinEigenvalue`,
  `PaperLib.SimpleGraph.edgeBoundaryCard_div_compl_mul_inf_le_groundedMinEigenvalue`,
  `PaperLib.SimpleGraph.groundedMinEigenvalue_sandwich`,
  `PaperLib.SimpleGraph.groundedMinEigenvalue_singleton_sandwich`
- `PaperLib.SimpleGraph.groundedMinEigenvalue_le_card`,
  `PaperLib.SimpleGraph.groundedMinEigenvalue_eq_card_iff`,
  `PaperLib.SimpleGraph.ones_eigenvector_of_forall_adj_grounded`,
  `PaperLib.SimpleGraph.eq_ones_of_forall_adj_grounded_of_connected`

## References

- Ulla Miekkala, *Graph properties for splitting with grounded Laplacian matrices*, BIT 33 (1993),
  485–495. DOI: 10.1007/bf01990530.
- Miroslav Fiedler, *Algebraic connectivity of graphs*, Czechoslovak Mathematical Journal 23
  (1973), 298–305. DOI: 10.21136/cmj.1973.101168.
- Andries E. Brouwer and Willem H. Haemers, *Spectra of Graphs*, Springer, 2011.
  DOI: 10.1007/978-1-4614-1939-6.
- Chris Godsil and Gordon Royle, *Algebraic Graph Theory*, Springer, 2001.
  DOI: 10.1007/978-1-4613-0163-9.
- Abraham Berman and Robert J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*,
  Academic Press, 1979. DOI: 10.1016/c2013-0-10361-3.
-/

public section

open Finset Matrix _root_.SimpleGraph
open scoped BigOperators Matrix

namespace PaperLib.SimpleGraph

private lemma card_subtype_notMem {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    Fintype.card {v : V // v ∉ S} = Fintype.card V - S.card := by
  have hmap : (Finset.univ : Finset {v : V // v ∉ S}).map ⟨Subtype.val, Subtype.val_injective⟩ =
      Sᶜ := by ext v; simp
  rw [← Finset.card_univ, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hmap,
    Finset.card_compl]

private lemma card_compl_real_pos {V : Type*} [Fintype V] (S : Finset V)
    [Nonempty {v : V // v ∉ S}] :
    (0 : ℝ) < Fintype.card V - S.card := by
  classical
  rw [← Nat.cast_sub S.card_le_univ, ← card_subtype_notMem S]
  exact Nat.cast_pos.mpr Fintype.card_pos

/-! ### 1. Smallest Eigenvalue and Variational Foundations -/

section Variational

variable {V : Type*} [Fintype V] [DecidableEq V]

section FixedGraph

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Smallest eigenvalue $\lambda(L_g(G, S)) = \lambda_{\min}(L_g(G, S))$ of the real vertex-grounded
Laplacian $L_g(G, S)$. -/
noncomputable def groundedMinEigenvalue (S : Finset V) : ℝ :=
  (isSymm_dirichletLapMatrix ℝ G S).minEigenvalue

/-- Definitional expansion of `PaperLib.SimpleGraph.groundedMinEigenvalue`. -/
theorem groundedMinEigenvalue_def (S : Finset V) :
    groundedMinEigenvalue G S = (isSymm_dirichletLapMatrix ℝ G S).minEigenvalue := by
  unfold groundedMinEigenvalue; rfl

/-- Rayleigh lower bound: $\lambda(L_g(G, S)) (z \bulletᵥ z) \le z \bulletᵥ (L_g(G, S) *ᵥ z)$. -/
theorem groundedMinEigenvalue_mul_dotProduct_le (S : Finset V) (z : {v : V // v ∉ S} → ℝ) :
    groundedMinEigenvalue G S * (z ⬝ᵥ z) ≤ z ⬝ᵥ (dirichletLapMatrix ℝ G S *ᵥ z) := by
  rw [groundedMinEigenvalue_def]
  exact (isSymm_dirichletLapMatrix ℝ G S).minEigenvalue_mul_dotProduct_le z

/-- Rayleigh quotient upper bound: for every nonzero test vector $z$,
$\lambda(L_g(G, S)) \le (z \bulletᵥ (L_g(G, S) *ᵥ z)) / (z \bulletᵥ z)$. -/
theorem groundedMinEigenvalue_le_rayleigh (S : Finset V) {z : {v : V // v ∉ S} → ℝ}
    (hz : z ≠ 0) :
    groundedMinEigenvalue G S ≤
      (z ⬝ᵥ (dirichletLapMatrix ℝ G S *ᵥ z)) / (z ⬝ᵥ z) := by
  have hz_pos : 0 < z ⬝ᵥ z := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    refine Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (z j))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  exact (le_div_iff₀ hz_pos).mpr (groundedMinEigenvalue_mul_dotProduct_le G S z)

/-- The smallest grounded Laplacian eigenvalue is nonnegative for every graph and grounded set. -/
theorem groundedMinEigenvalue_nonneg (S : Finset V) :
    0 ≤ groundedMinEigenvalue G S := by
  by_cases hne : Nonempty {v : V // v ∉ S}
  · obtain ⟨u, hu_dot, hu_eig⟩ :=
      (isSymm_dirichletLapMatrix ℝ G S).exists_unit_eigenvector_minEigenvalue
    have hpsd := (posSemidef_dirichletLapMatrix G S).dotProduct_mulVec_nonneg u
    rw [star_trivial, hu_eig, dotProduct_smul, smul_eq_mul, hu_dot, mul_one,
      ← groundedMinEigenvalue_def] at hpsd
    exact hpsd
  · rw [not_nonempty_iff] at hne
    rw [groundedMinEigenvalue_def, IsSymm.minEigenvalue_def, Set.range_eq_empty, Real.sInf_empty]

/-- Strict positivity of $\lambda(L_g(G, S))$ whenever $V \setminus S \ne \emptyset$ and $L_g(G, S)$
is positive definite. -/
theorem groundedMinEigenvalue_pos_of_posDef (S : Finset V) [Nonempty {v : V // v ∉ S}]
    (hpos : (dirichletLapMatrix ℝ G S).PosDef) :
    0 < groundedMinEigenvalue G S := by
  rw [groundedMinEigenvalue_def]
  exact hpos.isSymm_minEigenvalue_pos

end FixedGraph

/-- In any connected graph with a nonempty proper grounded set $S$, $\lambda(L_g(G, S)) > 0$. -/
theorem Connected.groundedMinEigenvalue_pos {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {S : Finset V} (hS : S.Nonempty) [Nonempty {v : V // v ∉ S}] :
    0 < groundedMinEigenvalue G S :=
  groundedMinEigenvalue_pos_of_posDef G S (Connected.posDef_dirichletLapMatrix hG hS)

section FixedGraphRayleigh

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Variational minimizer characterization: any vector $u$ attaining equality in the Rayleigh lower
bound $u \bulletᵥ (L_g *ᵥ u) = \lambda(L_g) (u \bulletᵥ u)$ is an eigenvector of $L_g$ with
eigenvalue $\lambda(L_g)$. -/
theorem dirichletLapMatrix_mulVec_eq_smul_of_rayleigh_eq (S : Finset V)
    {u : {v : V // v ∉ S} → ℝ}
    (heq : u ⬝ᵥ (dirichletLapMatrix ℝ G S *ᵥ u) = groundedMinEigenvalue G S * (u ⬝ᵥ u)) :
    dirichletLapMatrix ℝ G S *ᵥ u = groundedMinEigenvalue G S • u := by
  let L := dirichletLapMatrix ℝ G S
  let lam := groundedMinEigenvalue G S
  let P : Matrix {v : V // v ∉ S} {v : V // v ∉ S} ℝ := L - lam • 1
  have hPsymm : P.IsSymm :=
    (isSymm_dirichletLapMatrix ℝ G S).sub (isSymm_one.smul lam)
  have hPquad : ∀ z : {v : V // v ∉ S} → ℝ, 0 ≤ z ⬝ᵥ (P *ᵥ z) := fun z ↦ by
    have hray := groundedMinEigenvalue_mul_dotProduct_le G S z
    have hexp : z ⬝ᵥ (P *ᵥ z) = z ⬝ᵥ (L *ᵥ z) - lam * (z ⬝ᵥ z) := by
      simp [P, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    linarith
  have hu0 : u ⬝ᵥ (P *ᵥ u) = 0 := by
    have hexp : u ⬝ᵥ (P *ᵥ u) = u ⬝ᵥ (L *ᵥ u) - lam * (u ⬝ᵥ u) := by
      simp [P, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    linarith
  let w := P *ᵥ u
  have hw0 : w ⬝ᵥ w = 0 := by
    by_contra hne
    have hw_pos : 0 < w ⬝ᵥ w := lt_of_le_of_ne
      (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w i)) (Ne.symm hne)
    have hpoly : ∀ t : ℝ, 0 ≤ -2 * t * (w ⬝ᵥ w) + t ^ 2 * (w ⬝ᵥ (P *ᵥ w)) := fun t ↦ by
      have hnonneg := hPquad (u - t • w)
      have hsymm : w ⬝ᵥ u = u ⬝ᵥ w := dotProduct_comm w u
      have hcross : u ⬝ᵥ (P *ᵥ w) = w ⬝ᵥ w := by
        rw [← hPsymm.dotProduct_mulVec_comm]
      have hexp : (u - t • w) ⬝ᵥ (P *ᵥ (u - t • w)) =
          u ⬝ᵥ (P *ᵥ u) - 2 * t * (w ⬝ᵥ w) + t ^ 2 * (w ⬝ᵥ (P *ᵥ w)) := by
        rw [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
          dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hcross]
        have hwu : w ⬝ᵥ (P *ᵥ u) = w ⬝ᵥ w := rfl
        rw [hwu]
        ring
      rw [hu0] at hexp
      linarith
    by_cases hPw : w ⬝ᵥ (P *ᵥ w) ≤ 0
    · have h1 := hpoly 1
      linarith
    · push Not at hPw
      have ht := hpoly ((w ⬝ᵥ w) / (w ⬝ᵥ (P *ᵥ w)))
      have hval : -2 * ((w ⬝ᵥ w) / (w ⬝ᵥ (P *ᵥ w))) * (w ⬝ᵥ w) +
          ((w ⬝ᵥ w) / (w ⬝ᵥ (P *ᵥ w))) ^ 2 * (w ⬝ᵥ (P *ᵥ w)) =
          -((w ⬝ᵥ w) ^ 2 / (w ⬝ᵥ (P *ᵥ w))) := by
        field_simp [ne_of_gt hPw]
        ring
      rw [hval] at ht
      have hpos_div : 0 < (w ⬝ᵥ w) ^ 2 / (w ⬝ᵥ (P *ᵥ w)) := by positivity
      linarith
  have hw_eq : w = 0 := by
    ext i
    have hle : w i * w i ≤ w ⬝ᵥ w :=
      Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (w j)) (Finset.mem_univ i)
    exact mul_self_eq_zero.mp (le_antisymm (hle.trans_eq hw0) (mul_self_nonneg (w i)))
  have hsub : L *ᵥ u - lam • u = 0 := by
    simpa [w, P, sub_mulVec, smul_mulVec, one_mulVec] using hw_eq
  exact sub_eq_zero.mp hsub

end FixedGraphRayleigh

end Variational

/-! ### 2. Symmetric Z-Matrix Perron–Frobenius Eigenvector Theory -/

section PerronFrobenius

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Replacing every coordinate of $u$ by $|u_i|$ does not increase the grounded Laplacian quadratic
form, because all off-diagonal entries of $L_g(G, S)$ are nonpositive. -/
theorem abs_dotProduct_dirichletLapMatrix_le (S : Finset V) (u : {v : V // v ∉ S} → ℝ) :
    (fun i ↦ |u i|) ⬝ᵥ (dirichletLapMatrix ℝ G S *ᵥ fun i ↦ |u i|) ≤
      u ⬝ᵥ (dirichletLapMatrix ℝ G S *ᵥ u) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    have hsq : |u i| * (dirichletLapMatrix ℝ G S i i * |u i|) =
        dirichletLapMatrix ℝ G S i i * (|u i| ^ 2) := by ring
    have hsq2 : u i * (dirichletLapMatrix ℝ G S i i * u i) =
        dirichletLapMatrix ℝ G S i i * (u i ^ 2) := by ring
    rw [hsq, hsq2, sq_abs]
  · have hZ : dirichletLapMatrix ℝ G S i j ≤ 0 :=
      Matrix.isZMatrix_iff.mp (isZMatrix_dirichletLapMatrix G S) hij
    have habs : u i * u j ≤ |u i| * |u j| := by
      rw [← abs_mul]
      exact le_abs_self (u i * u j)
    nlinarith

/-- On any nonempty ungrounded vertex set, $L_g(G, S)$ admits an entrywise nonnegative eigenvector
$x$ for $\lambda(L_g(G, S))$ normalized in $L^\infty$ so that $0 \le x_i \le 1$ for all $i$ and
$x_{i_{\max}} = 1$ at some maximizing vertex $i_{\max} \notin S$. -/
theorem exists_nonneg_linfty_eigenvector_groundedMinEigenvalue (S : Finset V)
    [Nonempty {v : V // v ∉ S}] :
    ∃ x : {v : V // v ∉ S} → ℝ,
      (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ 1) ∧ (∃ imax, x imax = 1) ∧
        dirichletLapMatrix ℝ G S *ᵥ x = groundedMinEigenvalue G S • x := by
  obtain ⟨u, hu_dot, hu_eig⟩ :=
    (isSymm_dirichletLapMatrix ℝ G S).exists_unit_eigenvector_minEigenvalue
  let w : {v : V // v ∉ S} → ℝ := fun i ↦ |u i|
  have hw_dot : w ⬝ᵥ w = u ⬝ᵥ u := by
    simp only [dotProduct, w]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← sq, ← sq, sq_abs]
  have hu_ray : u ⬝ᵥ (dirichletLapMatrix ℝ G S *ᵥ u) =
      groundedMinEigenvalue G S * (u ⬝ᵥ u) := by
    rw [hu_eig, dotProduct_smul, smul_eq_mul, ← groundedMinEigenvalue_def]
  have hw_ray : w ⬝ᵥ (dirichletLapMatrix ℝ G S *ᵥ w) =
      groundedMinEigenvalue G S * (w ⬝ᵥ w) := by
    apply le_antisymm
    · calc w ⬝ᵥ (dirichletLapMatrix ℝ G S *ᵥ w)
          ≤ u ⬝ᵥ (dirichletLapMatrix ℝ G S *ᵥ u) :=
            abs_dotProduct_dirichletLapMatrix_le G S u
        _ = groundedMinEigenvalue G S * (w ⬝ᵥ w) := by rw [hu_ray, hw_dot]
    · exact groundedMinEigenvalue_mul_dotProduct_le G S w
  have hw_eig : dirichletLapMatrix ℝ G S *ᵥ w = groundedMinEigenvalue G S • w :=
    dirichletLapMatrix_mulVec_eq_smul_of_rayleigh_eq G S hw_ray
  obtain ⟨imax, _, himax⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  have himax_pos : 0 < w imax := by
    by_contra hle
    push Not at hle
    have hw_zero : ∀ i, w i = 0 := fun i ↦
      le_antisymm ((himax i (Finset.mem_univ i)).trans hle) (abs_nonneg (u i))
    have h0 : w ⬝ᵥ w = 0 := by simp [dotProduct, hw_zero]
    linarith
  let x : {v : V // v ∉ S} → ℝ := (w imax)⁻¹ • w
  refine ⟨x, fun i ↦ mul_nonneg (inv_nonneg.mpr himax_pos.le) (abs_nonneg _),
    fun i ↦ ?_, ⟨imax, inv_mul_cancel₀ (ne_of_gt himax_pos)⟩, ?_⟩
  · change (w imax)⁻¹ * w i ≤ 1
    rw [inv_mul_le_iff₀ himax_pos, mul_one]
    exact himax i (Finset.mem_univ i)
  · dsimp only [x]
    rw [mulVec_smul, hw_eig, smul_comm]

/-- When the induced subgraph $G[V \setminus S]$ is connected, every nonzero nonnegative eigenvector
of $L_g(G, S)$ is strictly positive in every coordinate. -/
theorem pos_of_nonneg_eigenvector_dirichletLapMatrix {S : Finset V}
    (hconn : (G.induce {v : V | v ∉ S}).Connected)
    {x : {v : V // v ∉ S} → ℝ} (hx_nonneg : ∀ i, 0 ≤ x i) (hx_ne : x ≠ 0)
    {μ : ℝ} (heig : dirichletLapMatrix ℝ G S *ᵥ x = μ • x) :
    ∀ i, 0 < x i := by
  obtain ⟨i₀, hi₀_ne⟩ := Function.ne_iff.mp hx_ne
  have hi₀_pos : 0 < x i₀ := lt_of_le_of_ne (hx_nonneg i₀) (Ne.symm hi₀_ne)
  have hstep : ∀ {a b : {v : V // v ∉ S}}, G.Adj a.1 b.1 → 0 < x a → 0 < x b := by
    intro a b hab hxa
    rcases lt_or_eq_of_le (hx_nonneg b) with hxb | hxb0
    · exact hxb
    · exfalso
      have hrow := congrFun heig b
      simp only [Pi.smul_apply, smul_eq_mul, ← hxb0, mul_zero] at hrow
      simp only [mulVec, dotProduct] at hrow
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), ← hxb0, mul_zero, zero_add] at hrow
      have hba_ne : b ≠ a := fun h ↦ G.ne_of_adj hab (congrArg Subtype.val h.symm)
      have ha_mem : a ∈ (Finset.univ : Finset {v : V // v ∉ S}).erase b :=
        Finset.mem_erase.mpr ⟨hba_ne.symm, Finset.mem_univ a⟩
      have hterm_nonpos : ∀ w ∈ (Finset.univ : Finset {v : V // v ∉ S}).erase b,
          dirichletLapMatrix ℝ G S b w * x w ≤ 0 := by
        intro w hw
        have hbw : b ≠ w := (Finset.mem_erase.mp hw).1.symm
        have hZ := Matrix.isZMatrix_iff.mp (isZMatrix_dirichletLapMatrix G S) hbw
        exact mul_nonpos_of_nonpos_of_nonneg hZ (hx_nonneg w)
      have hsum_le : ∑ w ∈ Finset.univ.erase b, dirichletLapMatrix ℝ G S b w * x w ≤
          dirichletLapMatrix ℝ G S b a * x a := by
        rw [← Finset.add_sum_erase _ _ ha_mem]
        have her : ∑ w ∈ (Finset.univ.erase b).erase a,
            dirichletLapMatrix ℝ G S b w * x w ≤ 0 :=
          Finset.sum_nonpos fun w hw ↦ hterm_nonpos w (Finset.mem_of_mem_erase hw)
        linarith
      have hba_adj : G.Adj b.1 a.1 := hab.symm
      rw [dirichletLapMatrix_apply_of_ne ℝ G S hba_ne] at hsum_le
      simp only [hba_adj, ↓reduceIte, neg_one_mul] at hsum_le
      linarith
  have hwalk : ∀ {a b : {v : V // v ∉ S}} (p : (G.induce {v : V | v ∉ S}).Walk a b),
      0 < x a → 0 < x b := by
    intro a b p
    induction p with
    | nil => exact id
    | cons hadj _ ih => exact fun ha ↦ ih (hstep hadj ha)
  intro j
  obtain ⟨p⟩ := hconn i₀ j
  exact hwalk p hi₀_pos

/-- When $G[V \setminus S]$ is connected, any eigenvalue admitting a nonzero nonnegative eigenvector
must equal $\lambda(L_g(G, S))$. -/
theorem eq_groundedMinEigenvalue_of_nonneg_eigenvector {S : Finset V}
    (hconn : (G.induce {v : V | v ∉ S}).Connected)
    {x : {v : V // v ∉ S} → ℝ} (hx_nonneg : ∀ i, 0 ≤ x i) (hx_ne : x ≠ 0)
    {μ : ℝ} (heig : dirichletLapMatrix ℝ G S *ᵥ x = μ • x) :
    μ = groundedMinEigenvalue G S := by
  have _inst : Nonempty {v : V // v ∉ S} := hconn.nonempty
  obtain ⟨y, hy_nonneg, _, ⟨imax, hy_imax⟩, hy_eig⟩ :=
    exists_nonneg_linfty_eigenvector_groundedMinEigenvalue G S
  have hx_pos : ∀ i, 0 < x i :=
    pos_of_nonneg_eigenvector_dirichletLapMatrix G hconn hx_nonneg hx_ne heig
  have hxy_pos : 0 < x ⬝ᵥ y := by
    refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (hx_pos i).le (hy_nonneg i))
      ⟨imax, Finset.mem_univ imax, ?_⟩
    rw [hy_imax, mul_one]
    exact hx_pos imax
  have hsymm : (dirichletLapMatrix ℝ G S *ᵥ x) ⬝ᵥ y =
      x ⬝ᵥ (dirichletLapMatrix ℝ G S *ᵥ y) := by
    rw [dotProduct_comm, (isSymm_dirichletLapMatrix ℝ G S).dotProduct_mulVec_comm,
      dotProduct_comm]
  rw [heig, hy_eig, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hsymm
  exact mul_right_cancel₀ (ne_of_gt hxy_pos) hsymm

/-- Simplicity of $\lambda(L_g(G, S))$ when $G[V \setminus S]$ is connected: every eigenvector $u$
for $\lambda(L_g(G, S))$ is a scalar multiple of any strictly positive eigenvector $x$. -/
theorem eq_smul_of_eigenvector_groundedMinEigenvalue {S : Finset V}
    (hconn : (G.induce {v : V | v ∉ S}).Connected)
    {x : {v : V // v ∉ S} → ℝ} (hx_pos : ∀ i, 0 < x i)
    (hx_eig : dirichletLapMatrix ℝ G S *ᵥ x = groundedMinEigenvalue G S • x)
    (u : {v : V // v ∉ S} → ℝ)
    (hu_eig : dirichletLapMatrix ℝ G S *ᵥ u = groundedMinEigenvalue G S • u) :
    ∃ c : ℝ, u = c • x := by
  obtain ⟨i₀⟩ := hconn.nonempty
  let c : ℝ := u i₀ / x i₀
  refine ⟨c, ?_⟩
  let z : {v : V // v ∉ S} → ℝ := u - c • x
  have hz_eig : dirichletLapMatrix ℝ G S *ᵥ z = groundedMinEigenvalue G S • z := by
    dsimp only [z]
    rw [mulVec_sub, mulVec_smul, hu_eig, hx_eig, smul_sub, smul_comm]
  have hz_zero_at : z i₀ = 0 := by
    simp [z, c, div_mul_cancel₀ _ (ne_of_gt (hx_pos i₀))]
  have hz_eq_zero : z = 0 := by
    by_contra hzne
    let wz : {v : V // v ∉ S} → ℝ := fun i ↦ |z i|
    have hwz_dot : wz ⬝ᵥ wz = z ⬝ᵥ z := by
      simp only [dotProduct, wz]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← sq, ← sq, sq_abs]
    have hz_ray : z ⬝ᵥ (dirichletLapMatrix ℝ G S *ᵥ z) =
        groundedMinEigenvalue G S * (z ⬝ᵥ z) := by
      rw [hz_eig, dotProduct_smul, smul_eq_mul]
    have hwz_ray :
        wz ⬝ᵥ (dirichletLapMatrix ℝ G S *ᵥ wz) = groundedMinEigenvalue G S * (wz ⬝ᵥ wz) := by
      apply le_antisymm
      · calc wz ⬝ᵥ (dirichletLapMatrix ℝ G S *ᵥ wz)
            ≤ z ⬝ᵥ (dirichletLapMatrix ℝ G S *ᵥ z) :=
              abs_dotProduct_dirichletLapMatrix_le G S z
          _ = groundedMinEigenvalue G S * (wz ⬝ᵥ wz) := by rw [hz_ray, hwz_dot]
      · exact groundedMinEigenvalue_mul_dotProduct_le G S wz
    have hwz_eig : dirichletLapMatrix ℝ G S *ᵥ wz = groundedMinEigenvalue G S • wz :=
      dirichletLapMatrix_mulVec_eq_smul_of_rayleigh_eq G S hwz_ray
    have hwz_ne : wz ≠ 0 := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hzne
      exact fun h0 ↦ hj (abs_eq_zero.mp (congrFun h0 j))
    have hwz_pos := pos_of_nonneg_eigenvector_dirichletLapMatrix G hconn
      (fun i ↦ abs_nonneg (z i)) hwz_ne hwz_eig i₀
    have hwz0 : wz i₀ = 0 := by simp [wz, hz_zero_at]
    linarith
  exact sub_eq_zero.mp hz_eq_zero

/-- Uniqueness of the nonnegative $L^\infty$-unit eigenvector for $\lambda(L_g(G, S))$ when
$G[V \setminus S]$ is connected. -/
theorem unique_nonneg_linfty_eigenvector_groundedMinEigenvalue {S : Finset V}
    (hconn : (G.induce {v : V | v ∉ S}).Connected)
    {x y : {v : V // v ∉ S} → ℝ}
    (hx_nonneg : ∀ i, 0 ≤ x i) (hx_le : ∀ i, x i ≤ 1) (hx_max : ∃ i, x i = 1)
    (hx_eig : dirichletLapMatrix ℝ G S *ᵥ x = groundedMinEigenvalue G S • x)
    (hy_nonneg : ∀ i, 0 ≤ y i) (hy_le : ∀ i, y i ≤ 1) (hy_max : ∃ i, y i = 1)
    (hy_eig : dirichletLapMatrix ℝ G S *ᵥ y = groundedMinEigenvalue G S • y) :
    x = y := by
  obtain ⟨ix, hix⟩ := hx_max
  obtain ⟨iy, hiy⟩ := hy_max
  have hx_ne : x ≠ 0 := fun h0 ↦ by have h := congrFun h0 ix; simp [hix] at h
  have hx_pos := pos_of_nonneg_eigenvector_dirichletLapMatrix G hconn hx_nonneg hx_ne hx_eig
  obtain ⟨c, rfl⟩ := eq_smul_of_eigenvector_groundedMinEigenvalue G hconn hx_pos hx_eig y hy_eig
  have hc_pos : 0 < c := by
    have hpos_y : 0 < c * x iy := by simpa using (by linarith : 0 < (c • x) iy)
    exact pos_of_mul_pos_left hpos_y (hx_pos iy).le
  have hc_le : c ≤ 1 := by
    have hle := hy_le ix
    simp only [Pi.smul_apply, smul_eq_mul, hix, mul_one] at hle
    exact hle
  have hc_ge : 1 ≤ c := by
    have hle := mul_le_mul_of_nonneg_left (hx_le iy) hc_pos.le
    have heq : c * x iy = 1 := by simpa using hiy
    linarith
  have hc1 : c = 1 := le_antisymm hc_le hc_ge
  rw [hc1, one_smul]

end PerronFrobenius

/-! ### 3. Cut-Ratio Bottleneck Sandwich and Single-Node Bounds -/

section SandwichBounds

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Subset cut-ratio upper bound: for every nonempty subset $X \subseteq V \setminus S$,
$\lambda(L_g(G, S)) \le |\partial_G X| / |X|$. -/
theorem groundedMinEigenvalue_le_edgeBoundaryCard_div_card (S : Finset V)
    {X : Finset {v : V // v ∉ S}} (hX : X.Nonempty) :
    groundedMinEigenvalue G S ≤
      (edgeBoundaryCard G (X.map ⟨Subtype.val, Subtype.val_injective⟩) : ℝ) / (X.card : ℝ) := by
  let z : {v : V // v ∉ S} → ℝ := fun u ↦ if u ∈ X then 1 else 0
  have hz_dot : z ⬝ᵥ z = (X.card : ℝ) := by
    simp only [dotProduct, z]
    have hsq : ∀ u : {v : V // v ∉ S},
        (if u ∈ X then (1 : ℝ) else 0) * (if u ∈ X then 1 else 0) =
          if u ∈ X then 1 else 0 := fun u ↦ by split_ifs <;> ring
    simp [hsq]
  have hXpos : (0 : ℝ) < X.card := Nat.cast_pos.mpr hX.card_pos
  have hray := groundedMinEigenvalue_mul_dotProduct_le G S z
  rw [hz_dot, indicator_dotProduct_dirichletLapMatrix_mulVec G S X] at hray
  exact (le_div_iff₀ hXpos).mpr hray

/-- Global grounded-boundary upper bound: when $V \setminus S$ is nonempty,
$\lambda(L_g(G, S)) \le |\partial_G S| / (|V| - |S|)$. -/
theorem groundedMinEigenvalue_le_edgeBoundaryCard_div_compl (S : Finset V)
    [Nonempty {v : V // v ∉ S}] :
    groundedMinEigenvalue G S ≤
      (edgeBoundaryCard G S : ℝ) / (Fintype.card V - S.card : ℝ) := by
  have hbound := groundedMinEigenvalue_le_edgeBoundaryCard_div_card G S
    (X := (Finset.univ : Finset {v : V // v ∉ S})) Finset.univ_nonempty
  have hmap : (Finset.univ : Finset {v : V // v ∉ S}).map ⟨Subtype.val, Subtype.val_injective⟩ =
      Sᶜ := by
    ext v
    simp
  rw [hmap, edgeBoundaryCard_compl G S, Finset.card_univ, card_subtype_notMem S,
    Nat.cast_sub S.card_le_univ] at hbound
  exact hbound

/-- Eigenvector minimum-component lower bound: for any nonnegative eigenvector $x \le 1$ of
$L_g(G, S)$ with eigenvalue $\lambda(L_g(G, S))$ and any lower bound $m \le x_i$ across
$i \notin S$, $(|\partial_G S| / (|V| - |S|)) \cdot m \le \lambda(L_g(G, S))$. -/
theorem edgeBoundaryCard_div_compl_mul_le_groundedMinEigenvalue (S : Finset V)
    [Nonempty {v : V // v ∉ S}]
    {x : {v : V // v ∉ S} → ℝ} (hx_le : ∀ i, x i ≤ 1)
    (hx_eig : dirichletLapMatrix ℝ G S *ᵥ x = groundedMinEigenvalue G S • x)
    {m : ℝ} (hm : ∀ i, m ≤ x i) :
    (edgeBoundaryCard G S : ℝ) / (Fintype.card V - S.card : ℝ) * m ≤
      groundedMinEigenvalue G S := by
  have hpos_card : (0 : ℝ) < Fintype.card V - S.card := card_compl_real_pos S
  have hsymm : (1 : {v : V // v ∉ S} → ℝ) ⬝ᵥ (dirichletLapMatrix ℝ G S *ᵥ x) =
      (dirichletLapMatrix ℝ G S *ᵥ 1) ⬝ᵥ x := by
    rw [(isSymm_dirichletLapMatrix ℝ G S).dotProduct_mulVec_comm, dotProduct_comm]
  have hrhs : (1 : {v : V // v ∉ S} → ℝ) ⬝ᵥ (dirichletLapMatrix ℝ G S *ᵥ x) ≤
      groundedMinEigenvalue G S * (Fintype.card V - S.card : ℝ) := by
    rw [hx_eig, dotProduct_smul, smul_eq_mul]
    have hsum_le : (1 : {v : V // v ∉ S} → ℝ) ⬝ᵥ x ≤ (Fintype.card V - S.card : ℝ) := by
      calc (1 : {v : V // v ∉ S} → ℝ) ⬝ᵥ x
          = ∑ i : {v : V // v ∉ S}, x i := by simp [dotProduct]
        _ ≤ ∑ _i : {v : V // v ∉ S}, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hx_le i
        _ = (Fintype.card {v : V // v ∉ S} : ℝ) := by simp
        _ = (Fintype.card V - S.card : ℝ) := by
            rw [card_subtype_notMem S, Nat.cast_sub S.card_le_univ]
    exact mul_le_mul_of_nonneg_left hsum_le (groundedMinEigenvalue_nonneg G S)
  have hlhs : (edgeBoundaryCard G S : ℝ) * m ≤ (dirichletLapMatrix ℝ G S *ᵥ 1) ⬝ᵥ x := by
    have hones : ∀ i : {v : V // v ∉ S},
        (dirichletLapMatrix ℝ G S *ᵥ 1) i = (groundedDegree G S i.1 : ℝ) := fun i ↦ by
      simp only [mulVec, dotProduct, Pi.one_apply, mul_one]
      exact sum_row_dirichletLapMatrix ℝ G S i
    calc (edgeBoundaryCard G S : ℝ) * m
        = (∑ i : {v : V // v ∉ S}, (groundedDegree G S i.1 : ℝ)) * m := by
            rw [edgeBoundaryCard_eq_sum_groundedDegree G S, Nat.cast_sum]
      _ = ∑ i : {v : V // v ∉ S}, (groundedDegree G S i.1 : ℝ) * m := Finset.sum_mul _ _ _
      _ ≤ ∑ i : {v : V // v ∉ S}, (groundedDegree G S i.1 : ℝ) * x i :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hm i) (Nat.cast_nonneg _)
      _ = (dirichletLapMatrix ℝ G S *ᵥ 1) ⬝ᵥ x := by simp [dotProduct, hones]
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos_card]
  linarith

/-- Infimum-form lower bound: for any eigenvector $x \le 1$ of $L_g(G, S)$ with eigenvalue
$\lambda(L_g(G, S))$,
$(|\partial_G S| / (|V| - |S|)) \cdot \inf'_{i \in \mathrm{univ}} x_i \le \lambda(L_g(G, S))$. -/
theorem edgeBoundaryCard_div_compl_mul_inf_le_groundedMinEigenvalue (S : Finset V)
    [Nonempty {v : V // v ∉ S}]
    {x : {v : V // v ∉ S} → ℝ} (hx_le : ∀ i, x i ≤ 1)
    (hx_eig : dirichletLapMatrix ℝ G S *ᵥ x = groundedMinEigenvalue G S • x) :
    (edgeBoundaryCard G S : ℝ) / (Fintype.card V - S.card : ℝ) *
        Finset.univ.inf' Finset.univ_nonempty x ≤
      groundedMinEigenvalue G S :=
  edgeBoundaryCard_div_compl_mul_le_groundedMinEigenvalue G S hx_le hx_eig
    (fun i ↦ Finset.inf'_le x (Finset.mem_univ i))

/-- Complete Rayleigh–Perron bottleneck sandwich for $\lambda(L_g(G, S))$: for any $L^\infty$-unit
eigenvector $x \le 1$ of $\lambda(L_g(G, S))$ and any nonempty subset $X \subseteq V \setminus S$,
$$\frac{|\partial_G S|}{|V| - |S|} x_{\min} \le \lambda(L_g(G, S)) \le \frac{|\partial_G X|}{|X|}
  \quad\text{and}\quad
  \lambda(L_g(G, S)) \le \frac{|\partial_G S|}{|V| - |S|}.$$ -/
theorem groundedMinEigenvalue_sandwich (S : Finset V) [Nonempty {v : V // v ∉ S}]
    {x : {v : V // v ∉ S} → ℝ} (hx_le : ∀ i, x i ≤ 1)
    (hx_eig : dirichletLapMatrix ℝ G S *ᵥ x = groundedMinEigenvalue G S • x)
    {X : Finset {v : V // v ∉ S}} (hX : X.Nonempty) :
    (edgeBoundaryCard G S : ℝ) / (Fintype.card V - S.card : ℝ) *
        Finset.univ.inf' Finset.univ_nonempty x ≤ groundedMinEigenvalue G S ∧
      groundedMinEigenvalue G S ≤
        (edgeBoundaryCard G (X.map ⟨Subtype.val, Subtype.val_injective⟩) : ℝ) / (X.card : ℝ) ∧
      groundedMinEigenvalue G S ≤
        (edgeBoundaryCard G S : ℝ) / (Fintype.card V - S.card : ℝ) :=
  ⟨edgeBoundaryCard_div_compl_mul_inf_le_groundedMinEigenvalue G S hx_le hx_eig,
    groundedMinEigenvalue_le_edgeBoundaryCard_div_card G S hX,
    groundedMinEigenvalue_le_edgeBoundaryCard_div_compl G S⟩

/-- Single-grounded-node specialization ($S = \{s\}$):
$(d_G(s) / (|V| - 1)) x_{\min} \le \lambda(L_g(G, \{s\})) \le d_G(s) / (|V| - 1)$. -/
theorem groundedMinEigenvalue_singleton_sandwich (s : V) [Nonempty {v : V // v ∉ ({s} : Finset V)}]
    {x : {v : V // v ∉ ({s} : Finset V)} → ℝ} (hx_le : ∀ i, x i ≤ 1)
    (hx_eig : dirichletLapMatrix ℝ G {s} *ᵥ x = groundedMinEigenvalue G {s} • x) :
    (G.degree s : ℝ) / (Fintype.card V - 1 : ℝ) *
        Finset.univ.inf' Finset.univ_nonempty x ≤ groundedMinEigenvalue G {s} ∧
      groundedMinEigenvalue G {s} ≤ (G.degree s : ℝ) / (Fintype.card V - 1 : ℝ) := by
  have hlo := edgeBoundaryCard_div_compl_mul_inf_le_groundedMinEigenvalue G {s} hx_le hx_eig
  have hhi := groundedMinEigenvalue_le_edgeBoundaryCard_div_compl G {s}
  simp only [edgeBoundaryCard_singleton, Finset.card_singleton, Nat.cast_one] at hlo hhi
  exact ⟨hlo, hhi⟩

end SandwichBounds

/-! ### 4. Universal Grounded-Cardinality Bound and Equality Characterization -/

section UniversalCardBound

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Universal upper bound: on a nonempty ungrounded vertex set, $\lambda(L_g(G, S)) \le |S|$. -/
theorem groundedMinEigenvalue_le_card (S : Finset V) [Nonempty {v : V // v ∉ S}] :
    groundedMinEigenvalue G S ≤ (S.card : ℝ) := by
  have hpos_compl : (0 : ℝ) < Fintype.card V - S.card := card_compl_real_pos S
  calc groundedMinEigenvalue G S
      ≤ (edgeBoundaryCard G S : ℝ) / (Fintype.card V - S.card : ℝ) :=
        groundedMinEigenvalue_le_edgeBoundaryCard_div_compl G S
    _ ≤ (S.card : ℝ) := by
        rw [div_le_iff₀ hpos_compl]
        have hnat := edgeBoundaryCard_le_card_mul_card_compl G S
        have hcast : (edgeBoundaryCard G S : ℝ) ≤
            (S.card : ℝ) * (Fintype.card V - S.card : ℝ) := by
          rw [← Nat.cast_sub S.card_le_univ, ← Nat.cast_mul]
          exact Nat.cast_le.mpr hnat
        exact hcast

/-- When every grounded vertex connects to every ungrounded vertex, the vector $\mathbf{1}$
is an eigenvector of $L_g(G, S)$ with eigenvalue $|S|$. -/
theorem ones_eigenvector_of_forall_adj_grounded {S : Finset V}
    (hall : ∀ s ∈ S, ∀ v ∉ S, G.Adj s v) :
    dirichletLapMatrix ℝ G S *ᵥ 1 = (S.card : ℝ) • (1 : {v : V // v ∉ S} → ℝ) := by
  ext u
  simp only [mulVec, dotProduct, Pi.one_apply, mul_one, Pi.smul_apply, smul_eq_mul]
  rw [sum_row_dirichletLapMatrix ℝ G S u]
  have hdeg : groundedDegree G S u.1 = S.card := by
    rw [groundedDegree_def]
    have hsub : S ⊆ G.neighborFinset u.1 := fun s hs ↦
      (G.mem_neighborFinset u.1 s).mpr (hall s hs u.1 u.2).symm
    rw [Finset.inter_eq_right.mpr hsub]
  rw [hdeg]

/-- Exact characterization of equality $\lambda(L_g(G, S)) = |S|$: on a nonempty ungrounded vertex
set, $\lambda(L_g(G, S)) = |S|$ if and only if every grounded node in $S$ is adjacent to every
ungrounded node in $V \setminus S$. -/
theorem groundedMinEigenvalue_eq_card_iff (S : Finset V) [Nonempty {v : V // v ∉ S}] :
    groundedMinEigenvalue G S = (S.card : ℝ) ↔
      ∀ s ∈ S, ∀ v ∉ S, G.Adj s v := by
  constructor
  · intro heq
    have hpos_compl : (0 : ℝ) < Fintype.card V - S.card := card_compl_real_pos S
    have hhi := groundedMinEigenvalue_le_edgeBoundaryCard_div_compl G S
    rw [heq, le_div_iff₀ hpos_compl] at hhi
    have hge_nat : S.card * (Fintype.card V - S.card) ≤ edgeBoundaryCard G S := by
      exact_mod_cast (by rw [Nat.cast_mul, Nat.cast_sub S.card_le_univ]; exact hhi :
        ((S.card * (Fintype.card V - S.card) : ℕ) : ℝ) ≤ edgeBoundaryCard G S)
    have hcard_eq : #((S ×ˢ Sᶜ).filter fun p : V × V ↦ G.Adj p.1 p.2) = #(S ×ˢ Sᶜ) := by
      rw [← edgeBoundaryCard_def, Finset.card_product, Finset.card_compl]
      exact le_antisymm (edgeBoundaryCard_le_card_mul_card_compl G S) hge_nat
    have hfull := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq hcard_eq.symm)
    intro s hs v hv
    have hmem : (s, v) ∈ S ×ˢ Sᶜ := Finset.mem_product.mpr ⟨hs, Finset.mem_compl.mpr hv⟩
    rw [← hfull] at hmem
    exact (Finset.mem_filter.mp hmem).2
  · intro hall
    apply le_antisymm (groundedMinEigenvalue_le_card G S)
    rw [groundedMinEigenvalue_def]
    refine (isSymm_dirichletLapMatrix ℝ G S).le_minEigenvalue_of_forall_dotProduct_le fun z ↦ ?_
    rw [dotProduct_dirichletLapMatrix_mulVec G S z]
    have hpsd : 0 ≤ z ⬝ᵥ ((G.induce {u : V | u ∉ S}).lapMatrix ℝ *ᵥ z) :=
      (posSemidef_lapMatrix ℝ (G.induce {u : V | u ∉ S})).dotProduct_mulVec_nonneg z
    have hdeg : ∀ u : {v : V // v ∉ S}, groundedDegree G S u.1 = S.card := fun u ↦ by
      rw [groundedDegree_def]
      have hsub : S ⊆ G.neighborFinset u.1 := fun s hs ↦
        (G.mem_neighborFinset u.1 s).mpr (hall s hs u.1 u.2).symm
      exact congrArg Finset.card (Finset.inter_eq_right.mpr hsub)
    have hdiag : ∑ u : {v : V // v ∉ S}, (groundedDegree G S u.1 : ℝ) * (z u) ^ 2 =
        (S.card : ℝ) * (z ⬝ᵥ z) := by
      simp only [hdeg, ← Finset.mul_sum, dotProduct, sq]
    linarith

/-- When every grounded vertex connects to every ungrounded vertex AND $G[V \setminus S]$ is
connected, the unique nonnegative $L^\infty$-unit eigenvector for $\lambda(L_g(G, S)) = |S|$ is
$\mathbf{1}$ (so $x_{\min} = 1$). -/
theorem eq_ones_of_forall_adj_grounded_of_connected {S : Finset V}
    (hconn : (G.induce {v : V | v ∉ S}).Connected)
    (hall : ∀ s ∈ S, ∀ v ∉ S, G.Adj s v)
    {x : {v : V // v ∉ S} → ℝ}
    (hx_nonneg : ∀ i, 0 ≤ x i) (hx_le : ∀ i, x i ≤ 1) (hx_max : ∃ i, x i = 1)
    (hx_eig : dirichletLapMatrix ℝ G S *ᵥ x = groundedMinEigenvalue G S • x) :
    x = 1 := by
  have _inst : Nonempty {v : V // v ∉ S} := hconn.nonempty
  obtain ⟨u₀⟩ := hconn.nonempty
  have hlam : groundedMinEigenvalue G S = (S.card : ℝ) :=
    (groundedMinEigenvalue_eq_card_iff G S).mpr hall
  have hones_eig : dirichletLapMatrix ℝ G S *ᵥ 1 = groundedMinEigenvalue G S • 1 := by
    rw [hlam]
    exact ones_eigenvector_of_forall_adj_grounded G hall
  exact unique_nonneg_linfty_eigenvector_groundedMinEigenvalue G hconn
    hx_nonneg hx_le hx_max hx_eig
    (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) ⟨u₀, rfl⟩ hones_eig

end UniversalCardBound

/-! ### 5. Concrete Non-Vacuity Witness -/

section Witness

/-- Concrete `[Nontrivial]` witness on $K_3$ (`⊤ : SimpleGraph (Fin 3)`) with grounded vertex
$S = \{0\}$: the ungrounded subgraph $K_2$ is connected, every grounded node connects to every
ungrounded node, and $\lambda(L_g(K_3, \{0\})) = 1$. -/
private theorem witness_groundedMinEigenvalue_fin_three :
    let K3 : SimpleGraph (Fin 3) := ⊤
    let S : Finset (Fin 3) := {0}
    have _inst : Nontrivial {v : Fin 3 // v ∉ S} :=
      ⟨⟨1, by decide⟩, ⟨2, by decide⟩, fun h ↦ by cases h⟩
    groundedMinEigenvalue K3 S = 1 ∧
      (K3.induce {v : Fin 3 | v ∉ S}).Connected := by
  intro K3 S _inst
  have _hne : Nonempty {v : Fin 3 // v ∉ S} := ⟨⟨1, by decide⟩⟩
  have hall : ∀ s ∈ S, ∀ v ∉ S, K3.Adj s v := by
    intro s hs v hv
    rw [Finset.mem_singleton.mp hs]
    change (0 : Fin 3) ≠ v; exact fun h0 ↦ hv (h0 ▸ Finset.mem_singleton_self 0)
  have hlam : groundedMinEigenvalue K3 S = 1 := by
    have heq := (groundedMinEigenvalue_eq_card_iff K3 S).mpr hall
    simpa [S] using heq
  refine ⟨hlam, _root_.SimpleGraph.Connected.mk fun ⟨u, hu⟩ ⟨w, hw⟩ ↦ ?_⟩
  by_cases h : u = w
  · subst h; exact Reachable.rfl
  · exact Adj.reachable (by simpa [K3] using h)

end Witness

end PaperLib.SimpleGraph
