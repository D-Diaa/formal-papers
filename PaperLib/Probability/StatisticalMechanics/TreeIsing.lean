module

public import PaperLib.Probability.StatisticalMechanics.IsingModel
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Zero-Field Ising Correlations and Precision Matrices on Finite Trees

Exact finite-volume statistical mechanics of zero-field Ising models supported on finite graphs
and trees `G : SimpleGraph V`:

1. **Graph-supported Ising couplings and zero-field covariance**:
   `ProbabilityTheory.graphCouplingMatrix` embeds a pairwise interaction kernel
   `θ : V → V → ℝ` along the edges of `G : SimpleGraph V`, with zero-field spin expectation
   vanishing (`ProbabilityTheory.isingExpect_singleton_zero`) and positive-definite single-site
   spin covariance matrix (`ProbabilityTheory.posDef_isingSpinCovMatrix`).
2. **Leaf-peeling factorization and exact tree two-point correlations**:
   By induction on `Fintype.card V` peeling degree-one leaves on finite trees `G.IsTree`,
   `ProbabilityTheory.isingPartition_graphCouplingMatrix_eq_prod_cosh` evaluates the partition
   function $Z_G(\theta) = 2^{|V|} \prod_{e \in E(G)} \cosh(\theta_e)$,
   `ProbabilityTheory.isingExpect_mul_graphCouplingMatrix_eq_prod_tanh` establishes the exact
   path-product correlation $\langle \sigma_r \sigma_t \rangle = \prod_{e \in p} \tanh(\theta_e)$
   along the unique path $p$ between $r$ and $t$, and
   `ProbabilityTheory.isingExpect_mul_graphCouplingMatrix_const` specializes to
   $\langle \sigma_r \sigma_t \rangle = \tanh(\theta_0)^{\mathrm{dist}_G(r, t)}$ for uniform
   couplings $\theta_0$.
3. **Exact tree inverse covariance (precision) matrix and Schur complement identity**:
   `ProbabilityTheory.treePrecisionMatrix` defines the Bethe precision matrix
   $P \in \mathbb{R}^{V \times V}$, `ProbabilityTheory.isingSpinCovMatrix_mul_treePrecisionMatrix`
   proves $C P = I$ on every finite tree, and
   `ProbabilityTheory.treeCovariance_submatrix_mulVec_rescaled` deduces the exact neighborhood
   regression identity relating the principal covariance submatrix on $V \setminus \{r\}$
   and `ProbabilityTheory.treeRescaledParam` to the covariance column $C_{\cdot, r}$.
4. **Concrete finite-tree and non-tree cycle examples**:
   `ProbabilityTheory.fin4StarGraph` provides a concrete 4-vertex tree example verifying exact
   $\tanh$-power correlations and $C P = I$, while `⊤ : SimpleGraph (Fin 4)` ($K_4$) gives a
   concrete 3-regular non-tree counterexample where the tree correlation formula fails.

## Main declarations

- `ProbabilityTheory.graphCouplingMatrix`, `ProbabilityTheory.graphCouplingMatrix_def`,
  `ProbabilityTheory.graphCouplingMatrix_symm`, `ProbabilityTheory.graphCouplingMatrix_diag`.
- `ProbabilityTheory.isingExpect_singleton_zero`,
  `ProbabilityTheory.isingSpinCov_singleton_zero_eq`,
  `ProbabilityTheory.isingSpinCovMatrix`,
  `ProbabilityTheory.posDef_isingSpinCovMatrix`.
- `ProbabilityTheory.isingPartition_graphCouplingMatrix_eq_prod_cosh`,
  `ProbabilityTheory.isingExpect_mul_graphCouplingMatrix_eq_prod_tanh`,
  `ProbabilityTheory.isingExpect_mul_graphCouplingMatrix_const`.
- `ProbabilityTheory.treePrecisionMatrix`,
  `ProbabilityTheory.treePrecisionMatrix_symm`,
  `ProbabilityTheory.isingSpinCovMatrix_mul_treePrecisionMatrix`,
  `ProbabilityTheory.treeRescaledParam`,
  `ProbabilityTheory.treeCovariance_submatrix_mulVec_rescaled`.
- `ProbabilityTheory.fin4StarGraph`, `ProbabilityTheory.isTree_fin4StarGraph`,
  `ProbabilityTheory.fin4StarGraph_cov_mul_precision`,
  `ProbabilityTheory.completeFour_isingExpect_ne_tanh`.
-/

@[expose] public section

namespace ProbabilityTheory

open Finset Matrix SimpleGraph
open scoped BigOperators

/-! ### 1. Graph-Supported Ising Couplings and Zero-Field Covariance -/

section GraphIsingSetup

variable {V : Type*}

/-- Symmetric coupling matrix induced by a simple graph `G : SimpleGraph V` and pairwise weights
`θ : V → V → ℝ`, placing `θ u v` on adjacent pairs and `0` elsewhere. -/
noncomputable def graphCouplingMatrix (G : SimpleGraph V) (θ : V → V → ℝ) : Matrix V V ℝ := by
  classical
  exact Matrix.of fun u v ↦ if G.Adj u v then θ u v else 0

/-- Entrywise definitional formula for `graphCouplingMatrix`. -/
theorem graphCouplingMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] (θ : V → V → ℝ)
    (u v : V) :
    graphCouplingMatrix G θ u v = if G.Adj u v then θ u v else 0 := by
  classical
  simp only [graphCouplingMatrix, Matrix.of_apply]
  split_ifs <;> rfl

/-- Diagonal entries of `graphCouplingMatrix` vanish by irreflexivity of `G`. -/
@[simp, grind =]
theorem graphCouplingMatrix_diag (G : SimpleGraph V) (θ : V → V → ℝ) (u : V) :
    graphCouplingMatrix G θ u u = 0 := by
  classical
  simp [graphCouplingMatrix_def]

/-- When `θ` is symmetric on adjacent vertices, `graphCouplingMatrix G θ` is symmetric. -/
theorem graphCouplingMatrix_symm (G : SimpleGraph V) {θ : V → V → ℝ}
    (hθ : ∀ u v, G.Adj u v → θ u v = θ v u) (u v : V) :
    graphCouplingMatrix G θ u v = graphCouplingMatrix G θ v u := by
  classical
  rw [graphCouplingMatrix_def, graphCouplingMatrix_def]
  by_cases huv : G.Adj u v
  · simp [huv, huv.symm, hθ u v huv]
  · simp [huv, show ¬G.Adj v u from fun h ↦ huv h.symm]

/-- Undirected edge coupling weight extracted from a symmetric kernel `θ : V → V → ℝ`. -/
def symmEdgeCoupling {θ : V → V → ℝ} (hθ : ∀ u v, θ u v = θ v u) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨θ, hθ⟩ e

/-- Definitional unfolding of `symmEdgeCoupling`. -/
theorem symmEdgeCoupling_def {θ : V → V → ℝ} (hθ : ∀ u v, θ u v = θ v u) (e : Sym2 V) :
    symmEdgeCoupling hθ e = Sym2.lift ⟨θ, hθ⟩ e := rfl

/-- Evaluation of `symmEdgeCoupling` on an unordered pair `s(u, v)`. -/
@[simp, grind =]
theorem symmEdgeCoupling_mk {θ : V → V → ℝ} (hθ : ∀ u v, θ u v = θ v u) (u v : V) :
    symmEdgeCoupling hθ s(u, v) = θ u v := rfl

end GraphIsingSetup

section ZeroFieldCovariance

variable {V : Type*} [Fintype V]

/-- At zero external field, every single-site spin expectation vanishes by spin-flip symmetry. -/
@[simp]
theorem isingExpect_singleton_zero (β : ℝ) (J : Matrix V V ℝ) (r : V) :
    isingExpect β J 0 (fun ω ↦ isingSpin (ω r)) = 0 := by
  have hfn : (fun ω : V → Bool ↦ isingSpin (ω r)) = isingSpinProd {r} := by
    ext ω; simp
  rw [hfn]
  exact isingExpect_isingSpinProd_zero_eq_zero_of_odd β J (by simp)

/-- At zero external field, the single-site spin covariance `isingSpinCov β J 0 {r} {t}` equals
the uncentered two-point correlation $\langle \sigma_r \sigma_t \rangle_{\beta, J, 0}$. -/
@[simp]
theorem isingSpinCov_singleton_zero_eq (β : ℝ) (J : Matrix V V ℝ) (r t : V) :
    isingSpinCov β J 0 {r} {t} =
      isingExpect β J 0 (fun ω ↦ isingSpin (ω r) * isingSpin (ω t)) := by
  rw [isingSpinCov_def]
  have hprod : ∀ x : V, isingSpinProd {x} = fun ω ↦ isingSpin (ω x) := fun x ↦ by
    ext ω; simp
  rw [hprod r, hprod t, isingExpect_singleton_zero β J r, zero_mul, sub_zero]

/-- Zero-field, unit-inverse-temperature ($\beta = 1, h = 0$) single-site spin covariance matrix
$C_{r, t} = \mathrm{Cov}_{1, J, 0}(\{r\}, \{t\})$. -/
noncomputable def isingSpinCovMatrix (J : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun r t ↦ isingSpinCov 1 J 0 {r} {t}

/-- Entrywise definitional formula for `isingSpinCovMatrix`. -/
theorem isingSpinCovMatrix_def (J : Matrix V V ℝ) (r t : V) :
    isingSpinCovMatrix J r t = isingSpinCov 1 J 0 {r} {t} := rfl

/-- Entrywise evaluation of `isingSpinCovMatrix` as two-point spin expectation. -/
@[grind =]
theorem isingSpinCovMatrix_apply (J : Matrix V V ℝ) (r t : V) :
    isingSpinCovMatrix J r t =
      isingExpect 1 J 0 (fun ω ↦ isingSpin (ω r) * isingSpin (ω t)) :=
  isingSpinCov_singleton_zero_eq 1 J r t

/-- Every diagonal entry of `isingSpinCovMatrix` equals $1$. -/
@[simp]
theorem isingSpinCovMatrix_diag (J : Matrix V V ℝ) (r : V) :
    isingSpinCovMatrix J r r = 1 := by
  rw [isingSpinCovMatrix_apply, isingExpect_eq_sum]
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  have hterm : ∀ ω : V → Bool,
      isingBoltzmannWeight 1 J 0 ω * (isingSpin (ω r) * isingSpin (ω r)) =
        isingBoltzmannWeight 1 J 0 ω := fun ω ↦ by
    rw [← sq, isingSpin_sq, mul_one]
  rw [Finset.sum_congr rfl fun ω _ ↦ hterm ω, ← isingPartition_def,
    div_self (isingPartition_pos 1 J 0).ne']

/-- `isingSpinCovMatrix J` is symmetric for every coupling matrix `J`. -/
theorem isingSpinCovMatrix_symm (J : Matrix V V ℝ) : (isingSpinCovMatrix J).IsSymm := by
  ext r t
  simp only [Matrix.transpose_apply, isingSpinCovMatrix_apply, mul_comm]

/-- For every finite vertex type `V` and coupling matrix `J`, `isingSpinCovMatrix J` is strictly
positive definite. -/
theorem posDef_isingSpinCovMatrix (J : Matrix V V ℝ) :
    (isingSpinCovMatrix J).PosDef := by
  classical
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isingSpinCovMatrix_symm J) ?_
  intro v hv
  have hquad : star v ⬝ᵥ (isingSpinCovMatrix J *ᵥ v) =
      isingExpect 1 J 0 (fun ω ↦ (∑ r : V, v r * isingSpin (ω r)) ^ 2) := by
    symm
    rw [isingExpect_eq_sum, div_eq_mul_inv, Finset.sum_mul]
    have hsq : ∀ ω : V → Bool, (∑ r : V, v r * isingSpin (ω r)) ^ 2 =
        ∑ r : V, ∑ t : V, (v r * v t) * (isingSpin (ω r) * isingSpin (ω t)) := fun ω ↦ by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ by ring
    simp_rw [hsq, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [dotProduct, Matrix.mulVec, star_trivial, isingSpinCovMatrix_apply,
      isingExpect_eq_sum, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun ω _ ↦ by ring
  rw [hquad, isingExpect_eq_sum]
  refine div_pos ?_ (isingPartition_pos 1 J 0)
  obtain ⟨r₀, hr₀⟩ : ∃ r : V, v r ≠ 0 := Function.ne_iff.mp hv
  let ω₀ : V → Bool := fun _ ↦ true
  let ω₁ : V → Bool := Function.update ω₀ r₀ false
  have hdiff : (∑ r : V, v r * isingSpin (ω₀ r)) - (∑ r : V, v r * isingSpin (ω₁ r)) =
      2 * v r₀ := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single r₀]
    · simp [ω₀, ω₁]; ring
    · intro r _ hne
      simp [ω₀, ω₁, hne]
    · intro hmem; exact (hmem (Finset.mem_univ r₀)).elim
  have hne_zero : (∑ r : V, v r * isingSpin (ω₀ r)) ^ 2 ≠ 0 ∨
      (∑ r : V, v r * isingSpin (ω₁ r)) ^ 2 ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have h0 : ∑ r : V, v r * isingSpin (ω₀ r) = 0 := sq_eq_zero_iff.mp hboth.1
    have h1 : ∑ r : V, v r * isingSpin (ω₁ r) = 0 := sq_eq_zero_iff.mp hboth.2
    have : 2 * v r₀ = 0 := by linarith
    exact hr₀ (by linarith)
  have hterm_nn : ∀ ω : V → Bool,
      0 ≤ isingBoltzmannWeight 1 J 0 ω * (∑ r : V, v r * isingSpin (ω r)) ^ 2 := fun ω ↦
    mul_nonneg (isingBoltzmannWeight_pos 1 J 0 ω).le (sq_nonneg _)
  rcases hne_zero with hpos0 | hpos1
  · exact Finset.sum_pos' (fun ω _ ↦ hterm_nn ω) ⟨ω₀, Finset.mem_univ ω₀,
      mul_pos (isingBoltzmannWeight_pos 1 J 0 ω₀) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hpos0))⟩
  · exact Finset.sum_pos' (fun ω _ ↦ hterm_nn ω) ⟨ω₁, Finset.mem_univ ω₁,
      mul_pos (isingBoltzmannWeight_pos 1 J 0 ω₁) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hpos1))⟩

end ZeroFieldCovariance

/-! ### 2. Leaf-Peeling Reduction and Exact Tree Ising Correlations -/

section TreeIsingCorrelations

private def edgeSpinProd {V : Type*} (ω : V → Bool) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v ↦ isingSpin (ω u) * isingSpin (ω v), fun _u _v ↦ mul_comm _ _⟩ e

@[simp]
private lemma edgeSpinProd_mk {V : Type*} (ω : V → Bool) (u v : V) :
    edgeSpinProd ω s(u, v) = isingSpin (ω u) * isingSpin (ω v) := rfl

private lemma isingBoltzmannWeight_graphCoupling_eq_prod {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {θ : V → V → ℝ}
    (hθ : ∀ u v, θ u v = θ v u) (ω : V → Bool) :
    isingBoltzmannWeight 1 (graphCouplingMatrix G θ) 0 ω =
      ∏ e ∈ G.edgeFinset, Real.exp (symmEdgeCoupling hθ e * edgeSpinProd ω e) := by
  classical
  rw [isingBoltzmannWeight_def, isingHamiltonian_def]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
  have hsum : (∑ i : V, ∑ j : V,
      graphCouplingMatrix G θ i j * isingSpin (ω i) * isingSpin (ω j)) =
      2 * ∑ e ∈ G.edgeFinset, symmEdgeCoupling hθ e * edgeSpinProd ω e := by
    let f : V → V → ℝ := fun i j ↦ θ i j * (isingSpin (ω i) * isingSpin (ω j))
    have hdouble : (∑ i : V, ∑ j : V,
        graphCouplingMatrix G θ i j * isingSpin (ω i) * isingSpin (ω j)) =
        ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ G.Adj p.1 p.2),
          f p.1 p.2 := by
      rw [← Fintype.sum_prod_type', Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [graphCouplingMatrix_def]
      split_ifs with hadj
      · simp only [f]; ring
      · ring
    have hdart_bij : (∑ d : G.Dart, f d.toProd.1 d.toProd.2) =
        ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ G.Adj p.1 p.2),
          f p.1 p.2 := by
      refine Finset.sum_bij (fun d _ ↦ d.toProd)
        (fun d _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.adj⟩)
        (fun d₁ _ d₂ _ h ↦ Dart.ext _ _ h)
        (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    have hfiber : (∑ d : G.Dart, f d.toProd.1 d.toProd.2) =
        2 * ∑ e ∈ G.edgeFinset, symmEdgeCoupling hθ e * edgeSpinProd ω e := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset G.Dart))
        (t := G.edgeFinset) (g := Dart.edge)
        (fun d _ ↦ G.mem_edgeFinset.mpr d.adj), Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : G.Adj u v := G.mem_edgeFinset.mp he
        let d₀ : G.Dart := ⟨(u, v), hadj⟩
        have hset : (Finset.univ.filter fun d : G.Dart ↦ d.edge = s(u, v)) =
            {d₀, d₀.symm} := by
          ext d
          have hfib := Finset.ext_iff.mp d₀.edge_fiber d
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton] at hfib ⊢
          exact hfib
        rw [hset, Finset.sum_pair d₀.symm_ne.symm]
        simp only [d₀, Dart.symm_toProd, Prod.swap_prod_mk, symmEdgeCoupling_mk,
          edgeSpinProd_mk, f]
        rw [hθ v u]
        ring
    rw [hdouble, ← hdart_bij, hfiber]
  have hneg : -(1 : ℝ) * (-(1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
      graphCouplingMatrix G θ i j * isingSpin (ω i) * isingSpin (ω j)) =
      ∑ e ∈ G.edgeFinset, symmEdgeCoupling hθ e * edgeSpinProd ω e := by
    linarith [hsum]
  rw [hneg, Real.exp_sum]

private lemma sum_bool_exp_mul (c s : ℝ) (hs : s ^ 2 = 1) :
    (∑ b : Bool, Real.exp (c * (isingSpin b * s))) = 2 * Real.cosh c := by
  rw [Fintype.sum_bool]
  rcases sq_eq_one_iff.mp hs with rfl | rfl
  · simp [Real.cosh_eq]; ring
  · simp [Real.cosh_eq]; ring

private lemma sum_bool_spin_mul_exp_mul (c s : ℝ) (hs : s ^ 2 = 1) :
    (∑ b : Bool, isingSpin b * Real.exp (c * (isingSpin b * s))) =
      2 * Real.sinh c * s := by
  rw [Fintype.sum_bool]
  rcases sq_eq_one_iff.mp hs with rfl | rfl
  · simp [Real.sinh_eq]; ring
  · simp [Real.sinh_eq]; ring

private noncomputable def splitConfigEquiv {V : Type*} [DecidableEq V] (v : V) :
    (V → Bool) ≃ Bool × (({v}ᶜ : Set V) → Bool) where
  toFun ω := (ω v, fun x ↦ ω x.1)
  invFun p x := if h : x = v then p.1 else p.2 ⟨x, h⟩
  left_inv ω := by
    ext x
    by_cases h : x = v
    · subst h; simp
    · simp [h]
  right_inv p := by
    refine Prod.ext (by simp) ?_
    ext ⟨x, hx⟩
    simp [show x ≠ v from hx]

private lemma edgeFinset_insert_leaf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v u : V}
    (hadj : G.Adj v u) (huniq : ∀ w : V, G.Adj v w → w = u) :
    G.edgeFinset = insert s(v, u)
      ((G.induce {v}ᶜ).edgeFinset.map
        ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩) := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk,
      G.mem_edgeFinset]
    constructor
    · intro hab
      by_cases ha : a = v
      · subst ha
        obtain rfl := huniq b hab
        exact Or.inl rfl
      · by_cases hb : b = v
        · subst hb
          obtain rfl := huniq a hab.symm
          exact Or.inl Sym2.eq_swap
        · right
          refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
          rw [(G.induce {v}ᶜ).mem_edgeFinset]
          exact hab
    · rintro (heq | ⟨e', he', hmap⟩)
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hadj
        · exact hadj.symm
      · induction e' using Sym2.ind with
        | _ x y =>
          rw [(G.induce {v}ᶜ).mem_edgeFinset] at he'
          rw [Sym2.map_mk, Sym2.eq_iff] at hmap
          rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact he'
          · exact he'.symm

private lemma notMem_edgeFinset_map_leaf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v u : V) :
    s(v, u) ∉ (G.induce {v}ᶜ).edgeFinset.map
      ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩ := by
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
  intro e' _ heq
  induction e' using Sym2.ind with
  | _ x y =>
    have hmem : v ∈ Sym2.map Subtype.val s(x, y) := by
      rw [heq]; simp
    simp only [Sym2.map_mk, Sym2.mem_iff] at hmem
    rcases hmem with hx | hy
    · exact x.2 hx.symm
    · exact y.2 hy.symm

private lemma isingBoltzmannWeight_congr_equiv {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (G : SimpleGraph V) (θ : V → V → ℝ) (ω : V → Bool) :
    isingBoltzmannWeight 1 (graphCouplingMatrix (G.map e.toEmbedding)
      (fun x y ↦ θ (e.symm x) (e.symm y))) 0 (Equiv.piCongrLeft' (fun _ ↦ Bool) e ω) =
      isingBoltzmannWeight 1 (graphCouplingMatrix G θ) 0 ω := by
  classical
  rw [isingBoltzmannWeight_def, isingBoltzmannWeight_def, isingHamiltonian_def,
    isingHamiltonian_def]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
  congr 3
  symm
  refine Fintype.sum_equiv e
    (fun u ↦ ∑ v : V, graphCouplingMatrix G θ u v * isingSpin (ω u) * isingSpin (ω v))
    (fun x ↦ ∑ y : W, graphCouplingMatrix (G.map e.toEmbedding)
      (fun a b ↦ θ (e.symm a) (e.symm b)) x y *
      isingSpin (Equiv.piCongrLeft' (fun _ ↦ Bool) e ω x) *
      isingSpin (Equiv.piCongrLeft' (fun _ ↦ Bool) e ω y))
    fun u ↦ ?_
  refine Fintype.sum_equiv e
    (fun v ↦ graphCouplingMatrix G θ u v * isingSpin (ω u) * isingSpin (ω v))
    (fun y ↦ graphCouplingMatrix (G.map e.toEmbedding)
      (fun a b ↦ θ (e.symm a) (e.symm b)) (e u) y *
      isingSpin (Equiv.piCongrLeft' (fun _ ↦ Bool) e ω (e u)) *
      isingSpin (Equiv.piCongrLeft' (fun _ ↦ Bool) e ω y))
    fun v ↦ ?_
  simp only [Equiv.piCongrLeft'_apply, Equiv.symm_apply_apply]
  rw [graphCouplingMatrix_def, graphCouplingMatrix_def]
  simp only [SimpleGraph.map_adj]
  split_ifs with h1 h2 h2
  · simp [Equiv.symm_apply_apply]
  · exact (h2 ⟨u, v, h1, rfl, rfl⟩).elim
  · rcases h2 with ⟨u', v', huv', hu', hv'⟩
    rw [e.apply_eq_iff_eq.mp hu', e.apply_eq_iff_eq.mp hv'] at huv'
    exact (h1 huv').elim
  · rfl

private lemma isingPartition_congr_equiv {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (G : SimpleGraph V) (θ : V → V → ℝ) :
    isingPartition 1 (graphCouplingMatrix G θ) 0 =
      isingPartition 1 (graphCouplingMatrix (G.map e.toEmbedding)
        (fun x y ↦ θ (e.symm x) (e.symm y))) 0 := by
  classical
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  let _ : Fintype (W → Bool) := Fintype.ofFinite (W → Bool)
  let eCfg : (V → Bool) ≃ (W → Bool) := Equiv.piCongrLeft' (fun _ ↦ Bool) e
  rw [isingPartition_def, isingPartition_def]
  refine Fintype.sum_equiv eCfg _ _ fun ω ↦ (isingBoltzmannWeight_congr_equiv e G θ ω).symm

private lemma isingExpect_mul_congr_equiv {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (G : SimpleGraph V) (θ : V → V → ℝ) (r t : V) :
    isingExpect 1 (graphCouplingMatrix G θ) 0 (fun ω ↦ isingSpin (ω r) * isingSpin (ω t)) =
      isingExpect 1 (graphCouplingMatrix (G.map e.toEmbedding)
        (fun x y ↦ θ (e.symm x) (e.symm y))) 0
        (fun η ↦ isingSpin (η (e r)) * isingSpin (η (e t))) := by
  classical
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  let _ : Fintype (W → Bool) := Fintype.ofFinite (W → Bool)
  rw [isingExpect_eq_sum, isingExpect_eq_sum, isingPartition_congr_equiv e G θ]
  congr 1
  let eCfg : (V → Bool) ≃ (W → Bool) := Equiv.piCongrLeft' (fun _ ↦ Bool) e
  refine Fintype.sum_equiv eCfg _ _ fun ω ↦ ?_
  rw [isingBoltzmannWeight_congr_equiv e G θ ω]
  simp only [eCfg, Equiv.piCongrLeft'_apply, Equiv.symm_apply_apply]

/-- Exact finite-tree Ising partition function factorization:
$Z_G(\theta) = 2^{|V|} \prod_{e \in E(G)} \cosh(\theta_e)$ for every finite tree `G`. -/
theorem isingPartition_graphCouplingMatrix_eq_prod_cosh {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsTree) {θ : V → V → ℝ}
    (hθ : ∀ u v, θ u v = θ v u) :
    isingPartition 1 (graphCouplingMatrix G θ) 0 =
      (2 : ℝ) ^ Fintype.card V *
        ∏ e ∈ G.edgeFinset, Real.cosh (symmEdgeCoupling hθ e) := by
  classical
  have hmain : ∀ (n : ℕ) (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (hH : H.IsTree) (φ : W → W → ℝ) (hφ : ∀ u v, φ u v = φ v u),
      Fintype.card W = n →
      isingPartition 1 (graphCouplingMatrix H φ) 0 =
        (2 : ℝ) ^ Fintype.card W *
          ∏ e ∈ H.edgeFinset, Real.cosh (symmEdgeCoupling hφ e) := by
    intro n
    induction n with
    | zero =>
      intro W _ H _ hH φ hφ hcard
      have hempty : IsEmpty W := Fintype.card_eq_zero_iff.mp hcard
      exact (hempty.false hH.connected.nonempty.some).elim
    | succ m ih =>
      intro W _ H _ hH φ hφ hcard
      classical
      by_cases hm : m = 0
      · subst hm
        have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard)
        have hedg : H.edgeFinset = ∅ := by
          ext e
          induction e using Sym2.ind with
          | _ a b =>
            simp only [SimpleGraph.mem_edgeFinset, Finset.notMem_empty, iff_false]
            rw [Subsingleton.elim a b]
            exact H.loopless.irrefl b
        rw [isingPartition_def, hcard, pow_one, hedg, Finset.prod_empty, mul_one]
        let _ : Fintype (W → Bool) := Fintype.ofFinite (W → Bool)
        obtain ⟨w₀⟩ := hH.connected.nonempty
        have eW : (W → Bool) ≃ Bool :=
          ⟨fun ω ↦ ω w₀, fun b _ ↦ b,
            fun ω ↦ funext fun w ↦ by rw [Subsingleton.elim w w₀], fun _ ↦ rfl⟩
        rw [← Equiv.sum_comp eW.symm]
        have hw1 : ∀ b : Bool,
            isingBoltzmannWeight 1 (graphCouplingMatrix H φ) 0 (eW.symm b) = 1 := fun b ↦ by
          rw [isingBoltzmannWeight_graphCoupling_eq_prod H hφ, hedg, Finset.prod_empty]
        simp [hw1]
      · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
        have hnontriv : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨v, hv⟩ := hH.exists_vert_degree_one_of_nontrivial
        obtain ⟨u, hadj, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
        have huv : u ≠ v := hadj.symm.ne
        let W' : Type := ({v}ᶜ : Set W)
        let H' := H.induce {v}ᶜ
        have hH' : H'.IsTree :=
          ⟨hH.connected.induce_compl_singleton_of_degree_eq_one hv, hH.isAcyclic.induce _⟩
        have hcard' : Fintype.card W' = m := by
          have h1 := Fintype.card_subtype_compl (fun x : W ↦ x = v)
          simp only [Fintype.card_unique] at h1
          have hcongr : Fintype.card W' = Fintype.card {x : W // ¬x = v} :=
            Fintype.card_congr (Equiv.refl _)
          rw [hcongr, h1, hcard, Nat.add_sub_cancel]
        let φ' : W' → W' → ℝ := fun x y ↦ φ x.1 y.1
        have hφ' : ∀ x y, φ' x y = φ' y x := fun x y ↦ hφ x.1 y.1
        have hIH := ih W' H' hH' φ' hφ' hcard'
        rw [isingPartition_def]
        let _ : Fintype (W → Bool) := Fintype.ofFinite (W → Bool)
        let _ : Fintype (W' → Bool) := Fintype.ofFinite (W' → Bool)
        rw [← Equiv.sum_comp (splitConfigEquiv v).symm, Fintype.sum_prod_type]
        have hedge_split := edgeFinset_insert_leaf H hadj huniq
        have hnotMem := notMem_edgeFinset_map_leaf H v u
        have hterm : ∀ b : Bool, ∀ ω' : W' → Bool,
            isingBoltzmannWeight 1 (graphCouplingMatrix H φ) 0
              ((splitConfigEquiv v).symm (b, ω')) =
              Real.exp (φ v u * (isingSpin b * isingSpin (ω' ⟨u, huv⟩))) *
                isingBoltzmannWeight 1 (graphCouplingMatrix H' φ') 0 ω' := by
          intro b ω'
          rw [isingBoltzmannWeight_graphCoupling_eq_prod H hφ,
            isingBoltzmannWeight_graphCoupling_eq_prod H' hφ',
            hedge_split, Finset.prod_insert hnotMem, Finset.prod_map]
          congr 1
          · simp [splitConfigEquiv, huv]
          · refine Finset.prod_congr rfl fun e' _ ↦ ?_
            induction e' using Sym2.ind with
            | _ x y =>
              have hx : (x : W) ≠ v := x.2
              have hy : (y : W) ≠ v := y.2
              simp [splitConfigEquiv, hx, hy, φ']
        simp_rw [hterm]
        have hsum_comm : (∑ b : Bool, ∑ ω' : W' → Bool,
            Real.exp (φ v u * (isingSpin b * isingSpin (ω' ⟨u, huv⟩))) *
              isingBoltzmannWeight 1 (graphCouplingMatrix H' φ') 0 ω') =
            ∑ ω' : W' → Bool,
              (∑ b : Bool, Real.exp (φ v u * (isingSpin b * isingSpin (ω' ⟨u, huv⟩)))) *
                isingBoltzmannWeight 1 (graphCouplingMatrix H' φ') 0 ω' := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ω' _ ↦ by rw [← Finset.sum_mul]
        rw [hsum_comm]
        have hb_eval : ∀ ω' : W' → Bool,
            (∑ b : Bool, Real.exp (φ v u * (isingSpin b * isingSpin (ω' ⟨u, huv⟩)))) =
              2 * Real.cosh (φ v u) := fun ω' ↦
          sum_bool_exp_mul (φ v u) (isingSpin (ω' ⟨u, huv⟩)) (isingSpin_sq _)
        simp_rw [hb_eval]
        rw [← Finset.mul_sum]
        change 2 * Real.cosh (φ v u) * isingPartition 1 (graphCouplingMatrix H' φ') 0 = _
        rw [hIH, hcard, hcard', pow_succ', hedge_split, Finset.prod_insert hnotMem, Finset.prod_map]
        simp only [Function.Embedding.coeFn_mk]
        have hprod_eq : (∏ x ∈ H'.edgeFinset,
            Real.cosh (symmEdgeCoupling hφ (Sym2.map Subtype.val x))) =
            ∏ x ∈ H'.edgeFinset, Real.cosh (symmEdgeCoupling hφ' x) := by
          refine Finset.prod_congr rfl fun e' _ ↦ ?_
          induction e' using Sym2.ind with
          | _ x y => simp [φ']
        rw [hprod_eq, symmEdgeCoupling_mk]
        ring
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  have hG' : (G.map e.toEmbedding).IsTree := (Iso.map e G).isTree_iff.mp hG
  have hθ' : ∀ x y : Fin n, θ (e.symm x) (e.symm y) = θ (e.symm y) (e.symm x) :=
    fun x y ↦ hθ (e.symm x) (e.symm y)
  rw [isingPartition_congr_equiv e G θ, hmain n (Fin n) (G.map e.toEmbedding) hG' _ hθ'
    (Fintype.card_fin n), Fintype.card_congr e]
  congr 1
  have hmap_edg : (G.map e.toEmbedding).edgeFinset =
      G.edgeFinset.map ⟨Sym2.map e, Sym2.map.injective e.injective⟩ := by
    ext f
    induction f using Sym2.ind with
    | _ x y =>
      simp only [SimpleGraph.mem_edgeFinset, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · intro hmap
        rw [SimpleGraph.mem_edgeSet] at hmap
        rcases hmap with ⟨_, a, b, hab, rfl, rfl⟩
        exact ⟨s(a, b), hab, rfl⟩
      · rintro ⟨f', hf', heq⟩
        induction f' using Sym2.ind with
        | _ a b =>
          rw [Sym2.map_mk, Sym2.eq_iff] at heq
          rw [SimpleGraph.mem_edgeSet]
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨e.injective.ne hf'.ne, a, b, hf', rfl, rfl⟩
          · exact ⟨e.injective.ne hf'.symm.ne, b, a, hf'.symm, rfl, rfl⟩
  rw [hmap_edg, Finset.prod_map]
  refine Finset.prod_congr rfl fun f _ ↦ ?_
  induction f using Sym2.ind with
  | _ a b => simp

private lemma notMem_support_of_degree_one_ne {V : Type*} (G : SimpleGraph V)
    {v u : V} (huniq : ∀ w : V, G.Adj v w → w = u)
    {r t : V} {p : G.Walk r t} (hp : p.IsPath) (hr : r ≠ v) (ht : t ≠ v) :
    v ∉ p.support := by
  intro hv
  obtain ⟨p₁, p₂, hp_eq⟩ := Walk.mem_support_iff_exists_append.mp hv
  have hp₁_nil : ¬p₁.Nil := Walk.not_nil_of_ne hr
  have hp₂_nil : ¬p₂.Nil := Walk.not_nil_of_ne ht.symm
  have hadj₁ : G.Adj v p₁.penultimate := (p₁.adj_penultimate hp₁_nil).symm
  have hu₁ : p₁.penultimate = u := huniq _ hadj₁
  cases p₂ with
  | nil => exact (hp₂_nil Walk.Nil.nil).elim
  | @cons _ w _ hadj₂ p₂' =>
    have hu₂ : w = u := huniq _ hadj₂
    have hnodup := hp.support_nodup
    rw [hp_eq, Walk.support_append, Walk.support_cons, List.tail_cons,
      List.nodup_append] at hnodup
    have hu_mem₁ : u ∈ p₁.support := hu₁ ▸ p₁.getVert_mem_support (p₁.length - 1)
    have hu_mem₂ : u ∈ p₂'.support := hu₂ ▸ p₂'.start_mem_support
    exact hnodup.2.2 u hu_mem₁ u hu_mem₂ rfl

private lemma walk_induce_compl_edges_map {V : Type*} (G : SimpleGraph V) (v : V)
    {r t : V} (p : G.Walk r t) (hp_mem : ∀ z ∈ p.support, z ∈ ({v}ᶜ : Set V)) :
    (p.induce {v}ᶜ hp_mem).edges.map (Sym2.map Subtype.val) = p.edges := by
  induction p with
  | nil => simp
  | cons hadj p' ih =>
    simp [ih (fun z hz ↦ hp_mem z (List.mem_cons_of_mem _ hz))]

private lemma walk_isPath_induce {V : Type*} (G : SimpleGraph V) (s : Set V)
    {r t : V} {p : G.Walk r t} (hp : p.IsPath) (hp_mem : ∀ z ∈ p.support, z ∈ s) :
    (p.induce s hp_mem).IsPath := by
  rw [Walk.isPath_def]
  refine List.Nodup.of_map Subtype.val ?_
  simpa [Walk.support_induce] using hp.support_nodup

/-- Exact finite-tree Ising two-point correlation formula: for any finite tree `G`, symmetric
couplings `θ`, vertices `r, t`, and simple path `p` from `r` to `t`,
$\langle \sigma_r \sigma_t \rangle_{1, J_G, 0} = \prod_{e \in p} \tanh(\theta_e)$. -/
theorem isingExpect_mul_graphCouplingMatrix_eq_prod_tanh {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.IsTree) {θ : V → V → ℝ} (hθ : ∀ u v, θ u v = θ v u)
    {r t : V} (p : G.Walk r t) (hp : p.IsPath) :
    isingExpect 1 (graphCouplingMatrix G θ) 0 (fun ω ↦ isingSpin (ω r) * isingSpin (ω t)) =
      (p.edges.map (fun e ↦ Real.tanh (symmEdgeCoupling hθ e))).prod := by
  classical
  have hmain : ∀ (n : ℕ) (W : Type) [Fintype W] (H : SimpleGraph W) (hH : H.IsTree)
      (φ : W → W → ℝ) (hφ : ∀ u v, φ u v = φ v u)
      {a b : W} (q : H.Walk a b) (hq : q.IsPath),
      Fintype.card W = n →
      isingExpect 1 (graphCouplingMatrix H φ) 0 (fun ω ↦ isingSpin (ω a) * isingSpin (ω b)) =
        (q.edges.map (fun e ↦ Real.tanh (symmEdgeCoupling hφ e))).prod := by
    intro n
    induction n with
    | zero =>
      intro W _ H hH φ hφ a _ _ _ hcard
      have hempty : IsEmpty W := Fintype.card_eq_zero_iff.mp hcard
      exact (hempty.false a).elim
    | succ m ih =>
      intro W _ H hH φ hφ a b q hq hcard
      classical
      by_cases hab : a = b
      · subst hab
        cases q with
        | nil =>
          simp only [Walk.edges_nil, List.map_nil, List.prod_nil]
          rw [← isingSpinCovMatrix_apply]
          exact isingSpinCovMatrix_diag (graphCouplingMatrix H φ) a
        | cons _ p' =>
          have hnd := hq.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnd
          exact (hnd.1 p'.end_mem_support).elim
      · have hnontriv : Nontrivial W := ⟨⟨a, b, hab⟩⟩
        obtain ⟨v, hv⟩ := hH.exists_vert_degree_one_of_nontrivial
        obtain ⟨u, hadj, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
        have huv : u ≠ v := hadj.symm.ne
        let W' : Type := ({v}ᶜ : Set W)
        let H' := H.induce {v}ᶜ
        have hH' : H'.IsTree :=
          ⟨hH.connected.induce_compl_singleton_of_degree_eq_one hv, hH.isAcyclic.induce _⟩
        have hcard' : Fintype.card W' = m := by
          have h1 := Fintype.card_subtype_compl (fun x : W ↦ x = v)
          simp only [Fintype.card_unique] at h1
          have hcongr : Fintype.card W' = Fintype.card {x : W // ¬x = v} :=
            Fintype.card_congr (Equiv.refl _)
          rw [hcongr, h1, hcard, Nat.add_sub_cancel]
        let φ' : W' → W' → ℝ := fun x y ↦ φ x.1 y.1
        have hφ' : ∀ x y, φ' x y = φ' y x := fun x y ↦ hφ x.1 y.1
        let _ : Fintype (W → Bool) := Fintype.ofFinite (W → Bool)
        let _ : Fintype (W' → Bool) := Fintype.ofFinite (W' → Bool)
        have hedge_split := edgeFinset_insert_leaf H hadj huniq
        have hnotMem := notMem_edgeFinset_map_leaf H v u
        have hwt_split : ∀ (b₀ : Bool) (ω' : W' → Bool),
            isingBoltzmannWeight 1 (graphCouplingMatrix H φ) 0
              ((splitConfigEquiv v).symm (b₀, ω')) =
              Real.exp (φ v u * (isingSpin b₀ * isingSpin (ω' ⟨u, huv⟩))) *
                isingBoltzmannWeight 1 (graphCouplingMatrix H' φ') 0 ω' := by
          intro b₀ ω'
          rw [isingBoltzmannWeight_graphCoupling_eq_prod H hφ,
            isingBoltzmannWeight_graphCoupling_eq_prod H' hφ',
            hedge_split, Finset.prod_insert hnotMem, Finset.prod_map]
          congr 1
          · simp [splitConfigEquiv, huv]
          · refine Finset.prod_congr rfl fun e' _ ↦ ?_
            induction e' using Sym2.ind with
            | _ x y =>
              have hx : (x : W) ≠ v := x.2
              have hy : (y : W) ≠ v := y.2
              simp [splitConfigEquiv, hx, hy, φ']
        have hpart : isingPartition 1 (graphCouplingMatrix H φ) 0 =
            2 * Real.cosh (φ v u) * isingPartition 1 (graphCouplingMatrix H' φ') 0 := by
          rw [isingPartition_def, ← Equiv.sum_comp (splitConfigEquiv v).symm, Fintype.sum_prod_type]
          simp_rw [hwt_split]
          rw [Finset.sum_comm]
          have h1 : (∑ ω' : W' → Bool, ∑ b₀ : Bool,
              Real.exp (φ v u * (isingSpin b₀ * isingSpin (ω' ⟨u, huv⟩))) *
                isingBoltzmannWeight 1 (graphCouplingMatrix H' φ') 0 ω') =
              ∑ ω' : W' → Bool, (2 * Real.cosh (φ v u)) *
                isingBoltzmannWeight 1 (graphCouplingMatrix H' φ') 0 ω' := by
            refine Finset.sum_congr rfl fun ω' _ ↦ ?_
            rw [← Finset.sum_mul, sum_bool_exp_mul (φ v u) _ (isingSpin_sq _)]
          rw [h1, ← Finset.mul_sum]
          rfl
        by_cases ha : a = v
        · subst a
          have hbv : b ≠ v := Ne.symm hab
          cases q with
          | nil => exact (hab rfl).elim
          | @cons _ w _ hadj_aw q' =>
            have hwu : w = u := huniq w hadj_aw
            subst w
            have hq' : q'.IsPath := hq.of_cons
            have hnot_v : v ∉ q'.support := by
              have hnodup := hq.support_nodup
              rw [Walk.support_cons, List.nodup_cons] at hnodup
              exact hnodup.1
            have hmem' : ∀ z ∈ q'.support, z ∈ ({v}ᶜ : Set W) :=
              fun z hz hzv ↦ hnot_v (hzv ▸ hz)
            have hIH := ih W' H' hH' φ' hφ' (q'.induce {v}ᶜ hmem')
              (walk_isPath_induce H {v}ᶜ hq' hmem') hcard'
            rw [isingExpect_eq_sum]
            rw [← Equiv.sum_comp (splitConfigEquiv v).symm, Fintype.sum_prod_type]
            have hnum : (∑ b₀ : Bool, ∑ ω' : W' → Bool,
                isingBoltzmannWeight 1 (graphCouplingMatrix H φ) 0
                  ((splitConfigEquiv v).symm (b₀, ω')) *
                  (isingSpin ((splitConfigEquiv v).symm (b₀, ω') v) *
                    isingSpin ((splitConfigEquiv v).symm (b₀, ω') b))) =
                (2 * Real.sinh (φ v u)) * ∑ ω' : W' → Bool,
                  isingBoltzmannWeight 1 (graphCouplingMatrix H' φ') 0 ω' *
                    (isingSpin (ω' ⟨u, huv⟩) * isingSpin (ω' ⟨b, hbv⟩)) := by
              rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun ω' _ ↦ ?_
              have hsplit_term : ∀ b₀ : Bool,
                  isingBoltzmannWeight 1 (graphCouplingMatrix H φ) 0
                    ((splitConfigEquiv v).symm (b₀, ω')) *
                    (isingSpin ((splitConfigEquiv v).symm (b₀, ω') v) *
                      isingSpin ((splitConfigEquiv v).symm (b₀, ω') b)) =
                    (isingSpin b₀ *
                      Real.exp (φ v u * (isingSpin b₀ * isingSpin (ω' ⟨u, huv⟩)))) *
                      (isingBoltzmannWeight 1 (graphCouplingMatrix H' φ') 0 ω' *
                        isingSpin (ω' ⟨b, hbv⟩)) := fun b₀ ↦ by
                rw [hwt_split b₀ ω']
                simp only [splitConfigEquiv, Equiv.coe_fn_symm_mk, ↓reduceDIte, hbv]
                ring
              simp_rw [hsplit_term, ← Finset.sum_mul,
                sum_bool_spin_mul_exp_mul (φ v u) _ (isingSpin_sq _)]
              ring
            rw [hnum, hpart]
            have hdiv : ((2 * Real.sinh (φ v u)) * ∑ ω' : W' → Bool,
                isingBoltzmannWeight 1 (graphCouplingMatrix H' φ') 0 ω' *
                  (isingSpin (ω' ⟨u, huv⟩) * isingSpin (ω' ⟨b, hbv⟩))) /
                (2 * Real.cosh (φ v u) * isingPartition 1 (graphCouplingMatrix H' φ') 0) =
                Real.tanh (φ v u) * isingExpect 1 (graphCouplingMatrix H' φ') 0
                  (fun ω' ↦ isingSpin (ω' ⟨u, huv⟩) * isingSpin (ω' ⟨b, hbv⟩)) := by
              rw [isingExpect_eq_sum, Real.tanh_eq_sinh_div_cosh]
              ring
            rw [hdiv, hIH]
            simp only [Walk.edges_cons, List.map_cons, List.prod_cons, symmEdgeCoupling_mk]
            congr 1
            have hedges := walk_induce_compl_edges_map H v q' hmem'
            rw [← hedges, List.map_map]
            refine congrArg List.prod (List.map_congr_left fun e' _ ↦ ?_)
            induction e' using Sym2.ind with
            | _ x y => simp [φ']
        · by_cases hb : b = v
          · subst b
            have hrev : isingExpect 1 (graphCouplingMatrix H φ) 0
                (fun ω ↦ isingSpin (ω a) * isingSpin (ω v)) =
                isingExpect 1 (graphCouplingMatrix H φ) 0
                  (fun ω ↦ isingSpin (ω v) * isingSpin (ω a)) := by
              congr 1 with ω; ring
            rw [hrev]
            cases qrev : q.reverse with
            | nil =>
              have hrev_nil := congrArg Walk.reverse qrev
              rw [Walk.reverse_reverse, Walk.reverse_nil] at hrev_nil
              cases hrev_nil
              exact (hab rfl).elim
            | @cons _ w _ hadj_vw q' =>
              have hq_rev_path : q.reverse.IsPath := hq.reverse
              rw [qrev] at hq_rev_path
              have hwu : w = u := huniq w hadj_vw
              subst w
              have hq' : q'.IsPath := hq_rev_path.of_cons
              have hnot_v : v ∉ q'.support := by
                have hnodup := hq_rev_path.support_nodup
                rw [Walk.support_cons, List.nodup_cons] at hnodup
                exact hnodup.1
              have hmem' : ∀ z ∈ q'.support, z ∈ ({v}ᶜ : Set W) :=
                fun z hz hzv ↦ hnot_v (hzv ▸ hz)
              have hIH := ih W' H' hH' φ' hφ' (q'.induce {v}ᶜ hmem')
                (walk_isPath_induce H {v}ᶜ hq' hmem') hcard'
              rw [isingExpect_eq_sum, ← Equiv.sum_comp (splitConfigEquiv v).symm,
                Fintype.sum_prod_type]
              have hnum : (∑ b₀ : Bool, ∑ ω' : W' → Bool,
                  isingBoltzmannWeight 1 (graphCouplingMatrix H φ) 0
                    ((splitConfigEquiv v).symm (b₀, ω')) *
                    (isingSpin ((splitConfigEquiv v).symm (b₀, ω') v) *
                      isingSpin ((splitConfigEquiv v).symm (b₀, ω') a))) =
                  (2 * Real.sinh (φ v u)) * ∑ ω' : W' → Bool,
                    isingBoltzmannWeight 1 (graphCouplingMatrix H' φ') 0 ω' *
                      (isingSpin (ω' ⟨u, huv⟩) * isingSpin (ω' ⟨a, ha⟩)) := by
                rw [Finset.sum_comm, Finset.mul_sum]
                refine Finset.sum_congr rfl fun ω' _ ↦ ?_
                have hsplit_term : ∀ b₀ : Bool,
                    isingBoltzmannWeight 1 (graphCouplingMatrix H φ) 0
                      ((splitConfigEquiv v).symm (b₀, ω')) *
                      (isingSpin ((splitConfigEquiv v).symm (b₀, ω') v) *
                        isingSpin ((splitConfigEquiv v).symm (b₀, ω') a)) =
                      (isingSpin b₀ *
                        Real.exp (φ v u * (isingSpin b₀ * isingSpin (ω' ⟨u, huv⟩)))) *
                        (isingBoltzmannWeight 1 (graphCouplingMatrix H' φ') 0 ω' *
                          isingSpin (ω' ⟨a, ha⟩)) := fun b₀ ↦ by
                  rw [hwt_split b₀ ω']
                  simp only [splitConfigEquiv, Equiv.coe_fn_symm_mk, ↓reduceDIte, ha]
                  ring
                simp_rw [hsplit_term, ← Finset.sum_mul,
                  sum_bool_spin_mul_exp_mul (φ v u) _ (isingSpin_sq _)]
                ring
              rw [hnum, hpart]
              have hdiv : ((2 * Real.sinh (φ v u)) * ∑ ω' : W' → Bool,
                  isingBoltzmannWeight 1 (graphCouplingMatrix H' φ') 0 ω' *
                    (isingSpin (ω' ⟨u, huv⟩) * isingSpin (ω' ⟨a, ha⟩))) /
                  (2 * Real.cosh (φ v u) * isingPartition 1 (graphCouplingMatrix H' φ') 0) =
                  Real.tanh (φ v u) * isingExpect 1 (graphCouplingMatrix H' φ') 0
                    (fun ω' ↦ isingSpin (ω' ⟨u, huv⟩) * isingSpin (ω' ⟨a, ha⟩)) := by
                rw [isingExpect_eq_sum, Real.tanh_eq_sinh_div_cosh]
                ring
              rw [hdiv, hIH]
              have hedges_rev : q.edges.reverse = s(v, u) :: q'.edges := by
                rw [← Walk.edges_reverse, qrev, Walk.edges_cons]
              conv_rhs =>
                rw [← List.prod_reverse, ← List.map_reverse, hedges_rev, List.map_cons,
                  List.prod_cons, symmEdgeCoupling_mk]
              congr 1
              have hedges := walk_induce_compl_edges_map H v q' hmem'
              rw [← hedges, List.map_map]
              refine congrArg List.prod (List.map_congr_left fun e' _ ↦ ?_)
              induction e' using Sym2.ind with
              | _ x y => simp [φ']
          · have hnot_v : v ∉ q.support := notMem_support_of_degree_one_ne H huniq hq ha hb
            have hmem' : ∀ z ∈ q.support, z ∈ ({v}ᶜ : Set W) :=
              fun z hz hzv ↦ hnot_v (hzv ▸ hz)
            have hIH := ih W' H' hH' φ' hφ' (q.induce {v}ᶜ hmem')
              (walk_isPath_induce H {v}ᶜ hq hmem') hcard'
            rw [isingExpect_eq_sum, ← Equiv.sum_comp (splitConfigEquiv v).symm,
              Fintype.sum_prod_type]
            have hnum : (∑ b₀ : Bool, ∑ ω' : W' → Bool,
                isingBoltzmannWeight 1 (graphCouplingMatrix H φ) 0
                  ((splitConfigEquiv v).symm (b₀, ω')) *
                  (isingSpin ((splitConfigEquiv v).symm (b₀, ω') a) *
                    isingSpin ((splitConfigEquiv v).symm (b₀, ω') b))) =
                (2 * Real.cosh (φ v u)) * ∑ ω' : W' → Bool,
                  isingBoltzmannWeight 1 (graphCouplingMatrix H' φ') 0 ω' *
                    (isingSpin (ω' ⟨a, ha⟩) * isingSpin (ω' ⟨b, hb⟩)) := by
              rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun ω' _ ↦ ?_
              have hsplit_term : ∀ b₀ : Bool,
                  isingBoltzmannWeight 1 (graphCouplingMatrix H φ) 0
                    ((splitConfigEquiv v).symm (b₀, ω')) *
                    (isingSpin ((splitConfigEquiv v).symm (b₀, ω') a) *
                      isingSpin ((splitConfigEquiv v).symm (b₀, ω') b)) =
                    Real.exp (φ v u * (isingSpin b₀ * isingSpin (ω' ⟨u, huv⟩))) *
                      (isingBoltzmannWeight 1 (graphCouplingMatrix H' φ') 0 ω' *
                        (isingSpin (ω' ⟨a, ha⟩) * isingSpin (ω' ⟨b, hb⟩))) := fun b₀ ↦ by
                rw [hwt_split b₀ ω']
                simp only [splitConfigEquiv, Equiv.coe_fn_symm_mk, ha, hb, ↓reduceDIte]
                ring
              simp_rw [hsplit_term, ← Finset.sum_mul,
                sum_bool_exp_mul (φ v u) _ (isingSpin_sq _)]
            rw [hnum, hpart]
            have hdiv : ((2 * Real.cosh (φ v u)) * ∑ ω' : W' → Bool,
                isingBoltzmannWeight 1 (graphCouplingMatrix H' φ') 0 ω' *
                  (isingSpin (ω' ⟨a, ha⟩) * isingSpin (ω' ⟨b, hb⟩))) /
                (2 * Real.cosh (φ v u) * isingPartition 1 (graphCouplingMatrix H' φ') 0) =
                isingExpect 1 (graphCouplingMatrix H' φ') 0
                  (fun ω' ↦ isingSpin (ω' ⟨a, ha⟩) * isingSpin (ω' ⟨b, hb⟩)) := by
              rw [isingExpect_eq_sum]
              have h2 : (2 : ℝ) * Real.cosh (φ v u) ≠ 0 :=
                mul_ne_zero two_ne_zero (Real.cosh_pos _).ne'
              rw [mul_div_mul_left _ _ h2]
            rw [hdiv, hIH]
            have hedges := walk_induce_compl_edges_map H v q hmem'
            rw [← hedges, List.map_map]
            refine congrArg List.prod (List.map_congr_left fun e' _ ↦ ?_)
            induction e' using Sym2.ind with
            | _ x y => simp [φ']
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  have hG' : (G.map e.toEmbedding).IsTree := (Iso.map e G).isTree_iff.mp hG
  have hθ' : ∀ x y : Fin n, θ (e.symm x) (e.symm y) = θ (e.symm y) (e.symm x) :=
    fun x y ↦ hθ (e.symm x) (e.symm y)
  let p' : (G.map e.toEmbedding).Walk (e r) (e t) := p.map (Iso.map e G).toHom
  have hp' : p'.IsPath := hp.map e.injective
  rw [isingExpect_mul_congr_equiv e G θ r t,
    hmain n (Fin n) (G.map e.toEmbedding) hG' _ hθ' p' hp' (Fintype.card_fin n)]
  have hedges_p' : p'.edges = p.edges.map (Sym2.map e) := Walk.edges_map _ p
  rw [hedges_p', List.map_map]
  refine congrArg List.prod (List.map_congr_left fun f _ ↦ ?_)
  induction f using Sym2.ind with
  | _ x y => simp

/-- For a uniform-coupling finite tree `G` with coupling `θ₀`, the zero-field two-point spin
correlation between `r` and `t` equals $\tanh(\theta_0)^{\mathrm{dist}_G(r, t)}$. -/
theorem isingExpect_mul_graphCouplingMatrix_const {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.IsTree) (θ₀ : ℝ) (r t : V) :
    isingExpect 1 (graphCouplingMatrix G (fun _ _ ↦ θ₀)) 0
        (fun ω ↦ isingSpin (ω r) * isingSpin (ω t)) =
      Real.tanh θ₀ ^ G.dist r t := by
  obtain ⟨p, hp, hlen⟩ := (hG.connected r t).exists_path_of_dist
  have h_eq := isingExpect_mul_graphCouplingMatrix_eq_prod_tanh G hG
    (θ := fun _ _ ↦ θ₀) (fun _ _ ↦ rfl) p hp
  rw [h_eq]
  have hmap : p.edges.map
      (fun e ↦ Real.tanh (symmEdgeCoupling (θ := fun _ _ : V ↦ θ₀) (fun _ _ ↦ rfl) e)) =
      List.replicate p.edges.length (Real.tanh θ₀) := by
    induction p.edges with
    | nil => rfl
    | cons e es ih =>
      simp only [List.map_cons, List.length_cons, List.replicate_succ, List.cons.injEq]
      refine ⟨?_, ih⟩
      induction e using Sym2.ind with
      | _ x y => simp
  rw [hmap, List.prod_replicate, Walk.length_edges, hlen]

end TreeIsingCorrelations

/-! ### 3. Exact Tree Precision Matrix and Neighborhood Regression Identity -/

section TreePrecisionMatrix

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma one_sub_tanh_sq_pos (x : ℝ) : 0 < 1 - Real.tanh x ^ 2 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hcosh : 0 < Real.cosh x := Real.cosh_pos x
  have hid : 1 - (Real.sinh x / Real.cosh x) ^ 2 =
      (Real.cosh x ^ 2 - Real.sinh x ^ 2) / Real.cosh x ^ 2 := by
    field_simp [hcosh.ne']
  rw [hid, Real.cosh_sq_sub_sinh_sq]
  positivity

/-- Exact Bethe / tree Ising precision matrix $P \in \mathbb{R}^{V \times V}$ associated to a graph
`G : SimpleGraph V` and symmetric edge couplings `θ : V → V → ℝ`. -/
noncomputable def treePrecisionMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ : V → V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun r t ↦
    if r = t then
      1 - (G.degree r : ℝ) + ∑ u ∈ G.neighborFinset r, (1 - Real.tanh (θ r u) ^ 2)⁻¹
    else if G.Adj r t then
      -(Real.tanh (θ r t) / (1 - Real.tanh (θ r t) ^ 2))
    else 0

/-- Entrywise definitional formula for `treePrecisionMatrix`. -/
theorem treePrecisionMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ : V → V → ℝ) (r t : V) :
    treePrecisionMatrix G θ r t =
      if r = t then
        1 - (G.degree r : ℝ) + ∑ u ∈ G.neighborFinset r, (1 - Real.tanh (θ r u) ^ 2)⁻¹
      else if G.Adj r t then
        -(Real.tanh (θ r t) / (1 - Real.tanh (θ r t) ^ 2))
      else 0 := rfl

/-- Diagonal entries of `treePrecisionMatrix` are at least $1$ (hence strictly positive). -/
theorem one_le_treePrecisionMatrix_diag (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ : V → V → ℝ) (r : V) :
    1 ≤ treePrecisionMatrix G θ r r := by
  rw [treePrecisionMatrix_def]
  simp only [↓reduceIte]
  have hsum : (G.degree r : ℝ) ≤ ∑ u ∈ G.neighborFinset r, (1 - Real.tanh (θ r u) ^ 2)⁻¹ := by
    rw [← G.card_neighborFinset_eq_degree]
    have hconst : (∑ _u ∈ G.neighborFinset r, (1 : ℝ)) = (G.neighborFinset r).card := by
      simp
    rw [← hconst]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    have hpos := one_sub_tanh_sq_pos (θ r u)
    have hle : 1 - Real.tanh (θ r u) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.tanh (θ r u))]
    exact (one_le_inv₀ hpos).mpr hle
  linarith

/-- `treePrecisionMatrix G θ` is symmetric when `θ` is symmetric on adjacent vertices. -/
theorem treePrecisionMatrix_symm (G : SimpleGraph V) [DecidableRel G.Adj] {θ : V → V → ℝ}
    (hθ : ∀ u v, G.Adj u v → θ u v = θ v u) (r t : V) :
    treePrecisionMatrix G θ r t = treePrecisionMatrix G θ t r := by
  rw [treePrecisionMatrix_def, treePrecisionMatrix_def]
  by_cases hrt : r = t
  · subst hrt; simp
  · have htr : t ≠ r := Ne.symm hrt
    simp only [hrt, htr, ↓reduceIte]
    by_cases hadj : G.Adj r t
    · have hadj' : G.Adj t r := hadj.symm
      simp only [hadj, hadj', ↓reduceIte, hθ r t hadj]
    · have hadj' : ¬G.Adj t r := fun h ↦ hadj h.symm
      simp only [hadj, hadj', ↓reduceIte]

private lemma path_unique_first_edge_of_isTree {V : Type*} (G : SimpleGraph V) (hG : G.IsTree)
    {r s : V} (hrs : r ≠ s) (p : G.Walk r s) (hp : p.IsPath) :
    ∃ (u : V) (hadj : G.Adj r u) (q : G.Walk u s),
      q.IsPath ∧ p = Walk.cons hadj q ∧
      ∀ t ∈ G.neighborSet r, ∃ p_st : G.Walk s t, p_st.IsPath ∧
        ((t = u ∧ p_st.edges = q.edges.reverse) ∨
         (t ≠ u ∧ p_st.edges = q.edges.reverse ++ [s(r, u), s(r, t)])) := by
  cases p with
  | nil => exact (hrs rfl).elim
  | @cons _ u _ hadj q =>
    have hq : q.IsPath := hp.of_cons
    refine ⟨u, hadj, q, hq, rfl, fun t ht ↦ ?_⟩
    by_cases htu : t = u
    · subst htu
      exact ⟨q.reverse, hq.reverse, Or.inl ⟨rfl, Walk.edges_reverse q⟩⟩
    · have hadj_rt : G.Adj r t := (G.mem_neighborSet r t).mp ht
      have ht_not : t ∉ (Walk.cons hadj q).support := by
        intro ht_mem
        rw [Walk.support_cons, List.mem_cons] at ht_mem
        rcases ht_mem with rfl | ht_q
        · exact hadj_rt.ne rfl
        · obtain ⟨q₁, q₂, hq_eq⟩ := Walk.mem_support_iff_exists_append.mp ht_q
          have hp_eq : Walk.cons hadj q = (Walk.cons hadj q₁).append q₂ := by
            rw [hq_eq, Walk.cons_append]
          have hp_app : ((Walk.cons hadj q₁).append q₂).IsPath := hp_eq ▸ hp
          have hp₁ : (Walk.cons hadj q₁).IsPath := hp_app.of_append_left
          have hp₂ : hadj_rt.toWalk.IsPath := hadj_rt.isPath_toWalk
          have : Subsingleton (G.Path r t) :=
            SimpleGraph.isAcyclic_iff_subsingleton_path.mp hG.isAcyclic r t
          have huniq_walk : (⟨Walk.cons hadj q₁, hp₁⟩ : G.Path r t) = ⟨hadj_rt.toWalk, hp₂⟩ :=
            Subsingleton.elim _ _
          have hsnd : (Walk.cons hadj q₁).getVert 1 = hadj_rt.toWalk.getVert 1 :=
            congrArg (fun w : G.Path r t ↦ (w : G.Walk r t).getVert 1) huniq_walk
          have hu_eq : (Walk.cons hadj q₁).getVert 1 = u := by cases q₁ <;> rfl
          have ht_eq : hadj_rt.toWalk.getVert 1 = t := rfl
          exact htu (ht_eq ▸ hu_eq ▸ hsnd).symm
      refine ⟨(Walk.cons hadj_rt.symm (Walk.cons hadj q)).reverse,
        (hp.cons ht_not).reverse, Or.inr ⟨htu, ?_⟩⟩
      rw [Walk.edges_reverse, Walk.edges_cons, Walk.edges_cons]
      simp [List.reverse_cons, Sym2.eq_swap]

/-- Exact inverse-covariance (precision) identity $C P = I$ for any finite tree `G`:
`isingSpinCovMatrix (graphCouplingMatrix G θ) * treePrecisionMatrix G θ = 1`. -/
theorem isingSpinCovMatrix_mul_treePrecisionMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsTree) {θ : V → V → ℝ} (hθ : ∀ u v, θ u v = θ v u) :
    isingSpinCovMatrix (graphCouplingMatrix G θ) * treePrecisionMatrix G θ = 1 := by
  ext s r
  rw [Matrix.mul_apply, Matrix.one_apply]
  set J := graphCouplingMatrix G θ
  set C := isingSpinCovMatrix J
  set P := treePrecisionMatrix G θ
  have hcol_split : (∑ t : V, C s t * P t r) =
      C s r * P r r + ∑ t ∈ G.neighborFinset r, C s t * P t r := by
    have hsub : insert r (G.neighborFinset r) ⊆ (Finset.univ : Finset V) :=
      Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_insert (G.notMem_neighborFinset_self r)]
    · intro t _ ht_not
      simp only [Finset.mem_insert, G.mem_neighborFinset, not_or] at ht_not
      have hPt : P t r = 0 := by
        dsimp only [P]
        rw [treePrecisionMatrix_def]
        have h1 : t ≠ r := ht_not.1
        have h2 : ¬G.Adj t r := fun h ↦ ht_not.2 h.symm
        simp only [h1, h2, ↓reduceIte]
      rw [hPt, mul_zero]
  rw [hcol_split]
  by_cases hsr : s = r
  · subst hsr
    simp only [↓reduceIte]
    have hCss : C s s = 1 := isingSpinCovMatrix_diag J s
    rw [hCss, one_mul]
    have hterm : ∀ t ∈ G.neighborFinset s,
        C s t * P t s = -(Real.tanh (θ s t) ^ 2 / (1 - Real.tanh (θ s t) ^ 2)) := by
      intro t ht
      have hadj : G.Adj s t := (G.mem_neighborFinset s t).mp ht
      have hts : t ≠ s := hadj.symm.ne
      have hp : (Walk.cons hadj Walk.nil).IsPath :=
        Walk.IsPath.cons Walk.IsPath.nil (by simp [hts.symm])
      have hCst : C s t = Real.tanh (θ s t) := by
        dsimp only [C, J]
        rw [isingSpinCovMatrix_apply,
          isingExpect_mul_graphCouplingMatrix_eq_prod_tanh G hG hθ _ hp]
        simp
      have hPts : P t s = -(Real.tanh (θ s t) / (1 - Real.tanh (θ s t) ^ 2)) := by
        dsimp only [P]
        rw [treePrecisionMatrix_def]
        have hadj' : G.Adj t s := hadj.symm
        simp only [hts, hadj', ↓reduceIte, hθ t s]
      rw [hCst, hPts]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
    have hdiag_P : P s s = 1 + ∑ u ∈ G.neighborFinset s,
        Real.tanh (θ s u) ^ 2 / (1 - Real.tanh (θ s u) ^ 2) := by
      dsimp only [P]
      rw [treePrecisionMatrix_def]
      simp only [↓reduceIte, ← G.card_neighborFinset_eq_degree]
      have hid : ∀ u ∈ G.neighborFinset s,
          (1 - Real.tanh (θ s u) ^ 2)⁻¹ - 1 =
            Real.tanh (θ s u) ^ 2 / (1 - Real.tanh (θ s u) ^ 2) := fun u _ ↦ by
        have hpos := (one_sub_tanh_sq_pos (θ s u)).ne'
        field_simp [hpos]; ring
      have hconst : (∑ _u ∈ G.neighborFinset s, (1 : ℝ)) = (G.neighborFinset s).card := by
        simp
      rw [sub_eq_add_neg, add_assoc, add_comm (-(G.neighborFinset s).card : ℝ),
        ← sub_eq_add_neg, ← hconst, ← Finset.sum_sub_distrib, Finset.sum_congr rfl hid]
    rw [hdiag_P]
    ring
  · simp only [hsr, ↓reduceIte]
    obtain ⟨p, hp⟩ := hG.connected.exists_isPath r s
    obtain ⟨u, hadj_ru, q, hq, rfl, hpaths⟩ :=
      path_unique_first_edge_of_isTree G hG (Ne.symm hsr) p hp
    have hu_mem : u ∈ G.neighborFinset r := (G.mem_neighborFinset r u).mpr hadj_ru
    let α_q : ℝ := (q.edges.map (fun e ↦ Real.tanh (symmEdgeCoupling hθ e))).prod
    have hCsr : C s r = α_q * Real.tanh (θ r u) := by
      have hnot_r : r ∉ q.support := by
        have hnodup := hp.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnodup
        exact hnodup.1
      have hp_sr : (Walk.cons hadj_ru q).reverse.IsPath := (hq.cons hnot_r).reverse
      have hedges_sr : (Walk.cons hadj_ru q).reverse.edges = q.edges.reverse ++ [s(r, u)] := by
        rw [Walk.edges_reverse, Walk.edges_cons, List.reverse_cons]
      dsimp only [C, J]
      rw [isingSpinCovMatrix_apply,
        isingExpect_mul_graphCouplingMatrix_eq_prod_tanh G hG hθ _ hp_sr, hedges_sr,
        List.map_append, List.prod_append, List.map_reverse, List.prod_reverse]
      simp [α_q]
    have hterm : ∀ t ∈ G.neighborFinset r,
        C s t * P t r = α_q * (if t = u then
          -(Real.tanh (θ r u) / (1 - Real.tanh (θ r u) ^ 2))
        else
          -(Real.tanh (θ r u) * Real.tanh (θ r t) ^ 2 / (1 - Real.tanh (θ r t) ^ 2))) := by
      intro t ht
      have hadj_rt : G.Adj r t := (G.mem_neighborFinset r t).mp ht
      have htr : t ≠ r := hadj_rt.symm.ne
      obtain ⟨p_st, hp_st, hcases⟩ := hpaths t hadj_rt
      have hPtr : P t r = -(Real.tanh (θ r t) / (1 - Real.tanh (θ r t) ^ 2)) := by
        dsimp only [P]
        rw [treePrecisionMatrix_def]
        have hadj' : G.Adj t r := hadj_rt.symm
        simp only [htr, hadj', ↓reduceIte, hθ t r]
      rcases hcases with ⟨rfl, hedges_st⟩ | ⟨htu, hedges_st⟩
      · simp only [↓reduceIte]
        have hCst : C s t = α_q := by
          dsimp only [C, J]
          rw [isingSpinCovMatrix_apply,
            isingExpect_mul_graphCouplingMatrix_eq_prod_tanh G hG hθ p_st hp_st, hedges_st,
            List.map_reverse, List.prod_reverse]
        rw [hCst, hPtr]
      · simp only [htu, ↓reduceIte]
        have hCst : C s t = α_q * (Real.tanh (θ r u) * Real.tanh (θ r t)) := by
          dsimp only [C, J]
          rw [isingSpinCovMatrix_apply,
            isingExpect_mul_graphCouplingMatrix_eq_prod_tanh G hG hθ p_st hp_st, hedges_st,
            List.map_append, List.prod_append, List.map_reverse, List.prod_reverse]
          simp [α_q]
        rw [hCst, hPtr]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hCsr]
    have hsum_rest : (∑ t ∈ G.neighborFinset r,
        if t = u then -(Real.tanh (θ r u) / (1 - Real.tanh (θ r u) ^ 2))
        else -(Real.tanh (θ r u) * Real.tanh (θ r t) ^ 2 / (1 - Real.tanh (θ r t) ^ 2))) =
        -Real.tanh (θ r u) *
          (1 - (G.degree r : ℝ) + ∑ t ∈ G.neighborFinset r, (1 - Real.tanh (θ r t) ^ 2)⁻¹) := by
      have hsplit_u := Finset.add_sum_erase (G.neighborFinset r)
        (fun t ↦ if t = u then -(Real.tanh (θ r u) / (1 - Real.tanh (θ r u) ^ 2))
          else -(Real.tanh (θ r u) * Real.tanh (θ r t) ^ 2 / (1 - Real.tanh (θ r t) ^ 2))) hu_mem
      have herase : (∑ t ∈ (G.neighborFinset r).erase u,
          if t = u then -(Real.tanh (θ r u) / (1 - Real.tanh (θ r u) ^ 2))
          else -(Real.tanh (θ r u) * Real.tanh (θ r t) ^ 2 /
            (1 - Real.tanh (θ r t) ^ 2))) =
          -Real.tanh (θ r u) * ∑ t ∈ (G.neighborFinset r).erase u,
            ((1 - Real.tanh (θ r t) ^ 2)⁻¹ - 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have hne : t ≠ u := Finset.ne_of_mem_erase ht
        have hpos := (one_sub_tanh_sq_pos (θ r t)).ne'
        simp only [hne, ↓reduceIte]
        field_simp [hpos]; ring
      have hsum_P : (1 - (G.degree r : ℝ) +
          ∑ t ∈ G.neighborFinset r, (1 - Real.tanh (θ r t) ^ 2)⁻¹) =
          1 + ∑ t ∈ G.neighborFinset r, ((1 - Real.tanh (θ r t) ^ 2)⁻¹ - 1) := by
        have hconst : (∑ _t ∈ G.neighborFinset r, (1 : ℝ)) = (G.neighborFinset r).card := by
          simp
        rw [← G.card_neighborFinset_eq_degree, ← hconst]
        rw [sub_add_eq_add_sub, add_sub_assoc, ← Finset.sum_sub_distrib]
      have hsum_P_split := Finset.add_sum_erase (G.neighborFinset r)
        (fun t ↦ (1 - Real.tanh (θ r t) ^ 2)⁻¹ - 1) hu_mem
      have hu_ite : (if u = u then -(Real.tanh (θ r u) / (1 - Real.tanh (θ r u) ^ 2))
          else -(Real.tanh (θ r u) * Real.tanh (θ r u) ^ 2 / (1 - Real.tanh (θ r u) ^ 2))) =
          -(Real.tanh (θ r u) / (1 - Real.tanh (θ r u) ^ 2)) := by simp
      rw [← hsplit_u, hu_ite, herase, hsum_P, ← hsum_P_split]
      have hpos_u := (one_sub_tanh_sq_pos (θ r u)).ne'
      field_simp [hpos_u]; ring
    rw [hsum_rest]
    have hPrr : P r r =
        1 - (G.degree r : ℝ) + ∑ t ∈ G.neighborFinset r, (1 - Real.tanh (θ r t) ^ 2)⁻¹ := by
      dsimp only [P]
      rw [treePrecisionMatrix_def]
      simp only [↓reduceIte]
    rw [hPrr]
    ring

/-- Rescaled zero-gradient regression vector
$\tilde{\theta}^*_{\setminus r} \in \mathbb{R}^{V \setminus \{r\}}$ for node $r$ in a tree Ising
model: $\tilde{\theta}^*_{r t} = -P_{t, r} / P_{r, r}$ for $t \in \mathcal{N}_G(r)$ and $0$
otherwise. -/
noncomputable def treeRescaledParam (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ : V → V → ℝ) (r : V) (t : {u : V // u ≠ r}) : ℝ :=
  if G.Adj r t.1 then
    (1 - (G.degree r : ℝ) + ∑ u ∈ G.neighborFinset r, (1 - Real.tanh (θ r u) ^ 2)⁻¹)⁻¹ *
      (Real.tanh (θ r t.1) / (1 - Real.tanh (θ r t.1) ^ 2))
  else 0

omit [DecidableEq V] in
/-- Definitional formula for `treeRescaledParam`. -/
theorem treeRescaledParam_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ : V → V → ℝ) (r : V) (t : {u : V // u ≠ r}) :
    treeRescaledParam G θ r t =
      if G.Adj r t.1 then
        (1 - (G.degree r : ℝ) + ∑ u ∈ G.neighborFinset r, (1 - Real.tanh (θ r u) ^ 2)⁻¹)⁻¹ *
          (Real.tanh (θ r t.1) / (1 - Real.tanh (θ r t.1) ^ 2))
      else 0 := rfl

/-- Exact neighborhood regression identity $Q^*_r \tilde{\theta}^*_{\setminus r} = b_r$ on any
finite tree `G`: for every $s \neq r$,
$\sum_{t \neq r} C_{s, t} \tilde{\theta}^*_{r, t} = C_{s, r}$. -/
theorem treeCovariance_submatrix_mulVec_rescaled (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsTree) {θ : V → V → ℝ} (hθ : ∀ u v, θ u v = θ v u)
    (r : V) (s : {u : V // u ≠ r}) :
    (∑ t : {u : V // u ≠ r},
      isingSpinCovMatrix (graphCouplingMatrix G θ) s.1 t.1 *
        treeRescaledParam G θ r t) =
      isingSpinCovMatrix (graphCouplingMatrix G θ) s.1 r := by
  set C := isingSpinCovMatrix (graphCouplingMatrix G θ)
  set P := treePrecisionMatrix G θ
  have hCP : (C * P) s.1 r = 0 := by
    dsimp only [C, P]
    rw [isingSpinCovMatrix_mul_treePrecisionMatrix G hG hθ, Matrix.one_apply_ne s.2]
  rw [Matrix.mul_apply] at hCP
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset V) (fun t ↦ C s.1 t * P t r)
    (Finset.mem_univ r)
  have hPr_pos : 0 < P r r := lt_of_lt_of_le zero_lt_one (one_le_treePrecisionMatrix_diag G θ r)
  have herase_eq : (∑ t ∈ (Finset.univ : Finset V).erase r, C s.1 t * P t r) =
      -(P r r * ∑ t : {u : V // u ≠ r}, C s.1 t.1 * treeRescaledParam G θ r t) := by
    have hsum_eq : (∑ t ∈ (Finset.univ : Finset V).erase r, C s.1 t * P t r) =
        ∑ t : {u : V // u ≠ r}, C s.1 t.1 * P t.1 r := by
      refine Finset.sum_bij (fun t ht ↦ ⟨t, (Finset.mem_erase.mp ht).1⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun t₁ _ t₂ _ h ↦ Subtype.ext_iff.mp h)
        (fun t _ ↦ ⟨t.1, Finset.mem_erase.mpr ⟨t.2, Finset.mem_univ t.1⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsum_eq, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hPtr : P t.1 r =
        if G.Adj t.1 r then -(Real.tanh (θ t.1 r) / (1 - Real.tanh (θ t.1 r) ^ 2)) else 0 := by
      dsimp only [P]
      rw [treePrecisionMatrix_def]
      simp only [t.2, ↓reduceIte]
    rw [hPtr, treeRescaledParam_def]
    by_cases hadj : G.Adj r t.1
    · have hadj' : G.Adj t.1 r := hadj.symm
      simp only [hadj, hadj', ↓reduceIte, hθ t.1 r]
      have hPrr_def : P r r =
          1 - (G.degree r : ℝ) + ∑ u ∈ G.neighborFinset r, (1 - Real.tanh (θ r u) ^ 2)⁻¹ := by
        dsimp only [P]
        rw [treePrecisionMatrix_def]
        simp only [↓reduceIte]
      rw [← hPrr_def]
      field_simp [hPr_pos.ne']
    · have hadj' : ¬G.Adj t.1 r := fun h ↦ hadj h.symm
      simp only [hadj, hadj', ↓reduceIte]
      ring
  rw [← hsplit, herase_eq] at hCP
  have hmul : P r r * (∑ t : {u : V // u ≠ r}, C s.1 t.1 * treeRescaledParam G θ r t - C s.1 r) =
      0 := by linarith
  rcases mul_eq_zero.mp hmul with h0 | hdiff
  · linarith
  · exact sub_eq_zero.mp hdiff

end TreePrecisionMatrix

/-! ### 4. Concrete Finite-Tree and Non-Tree Cycle Witnesses -/

section ConcreteWitnesses

/-- Concrete 4-vertex star graph $K_{1, 3}$ with center vertex `0` and leaves `1, 2, 3`. -/
def fin4StarGraph : SimpleGraph (Fin 4) where
  Adj u v := (u = (0 : Fin 4) ∧ v ≠ 0) ∨ (v = (0 : Fin 4) ∧ u ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by rcases h with ⟨rfl, hne⟩ | ⟨rfl, hne⟩ <;> exact hne rfl⟩

/-- Decidable adjacency relation on `fin4StarGraph`. -/
instance instDecidableRelFin4StarGraphAdj : DecidableRel fin4StarGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u = (0 : Fin 4) ∧ v ≠ 0) ∨ (v = (0 : Fin 4) ∧ u ≠ 0)))

@[simp]
theorem fin4StarGraph_adj (u v : Fin 4) :
    fin4StarGraph.Adj u v ↔ (u = (0 : Fin 4) ∧ v ≠ 0) ∨ (v = (0 : Fin 4) ∧ u ≠ 0) := Iff.rfl

/-- `fin4StarGraph` is a finite tree on $4$ vertices. -/
theorem isTree_fin4StarGraph : fin4StarGraph.IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨Connected.mk fun u v ↦ ?_, ?_⟩
  · by_cases hu : u = 0
    · subst hu
      by_cases hv : v = 0
      · subst hv; exact Reachable.refl 0
      · exact Adj.reachable (Or.inl ⟨rfl, hv⟩)
    · have h0 : fin4StarGraph.Adj u 0 := Or.inr ⟨rfl, hu⟩
      by_cases hv : v = 0
      · subst hv; exact h0.reachable
      · exact h0.reachable.trans (Adj.reachable (Or.inl ⟨rfl, hv⟩))
  · have hedg : fin4StarGraph.edgeFinset.card = 3 := by decide
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, hedg,
      Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Concrete tree-Ising precision identity $C P = I$ on `fin4StarGraph` with coupling $1/5$. -/
theorem fin4StarGraph_cov_mul_precision :
    isingSpinCovMatrix (graphCouplingMatrix fin4StarGraph (fun _ _ ↦ (1 / 5 : ℝ))) *
      treePrecisionMatrix fin4StarGraph (fun _ _ ↦ (1 / 5 : ℝ)) = 1 :=
  isingSpinCovMatrix_mul_treePrecisionMatrix fin4StarGraph isTree_fin4StarGraph (fun _ _ ↦ rfl)

private lemma not_isTree_completeFour : ¬(⊤ : SimpleGraph (Fin 4)).IsTree := by
  intro htree
  have hle := htree.isAcyclic.ncard_edgeSet_add_one_le_card
  have hedg : (⊤ : SimpleGraph (Fin 4)).edgeFinset.card = 6 := by decide
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, hedg,
    Nat.card_eq_fintype_card, Fintype.card_fin] at hle
  omega

private lemma tanh_half_lt : Real.tanh (1 / 2 : ℝ) < 1 / 2 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_iff₀ (Real.cosh_pos _), Real.sinh_eq, Real.cosh_eq]
  have hexp_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hinv : Real.exp (-(1 / 2 : ℝ)) = (Real.exp (1 / 2 : ℝ))⁻¹ := Real.exp_neg _
  have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have hexp_lt3 : Real.exp 1 < 3 := by
    have h1 := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 4)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h1
    linarith [abs_le.mp h1]
  rw [hinv]
  field_simp [hexp_pos.ne']
  nlinarith

/-- On $K_4$ (`⊤ : SimpleGraph (Fin 4)`) with uniform coupling $1/2$, the graph is $3$-regular and
not a tree, while adjacent vertices `0` and `1` have graph distance $1$ yet exact Ising correlation
strictly larger than $\tanh(1/2)$. -/
theorem completeFour_isingExpect_ne_tanh :
    ¬(⊤ : SimpleGraph (Fin 4)).IsTree ∧
      (⊤ : SimpleGraph (Fin 4)).dist 0 1 = 1 ∧
      isingExpect 1 (graphCouplingMatrix (⊤ : SimpleGraph (Fin 4)) (fun _ _ ↦ (1 / 2 : ℝ))) 0
        (fun ω ↦ isingSpin (ω 0) * isingSpin (ω 1)) ≠
        Real.tanh (1 / 2 : ℝ) ^ (⊤ : SimpleGraph (Fin 4)).dist 0 1 := by
  have hadj01 : (⊤ : SimpleGraph (Fin 4)).Adj 0 1 := by decide
  have hdist : (⊤ : SimpleGraph (Fin 4)).dist 0 1 = 1 := by
    rw [← Nat.cast_inj (R := ℕ∞), hadj01.reachable.coe_dist_eq_edist,
      SimpleGraph.edist_eq_one_iff_adj.mpr hadj01]
    rfl
  refine ⟨not_isTree_completeFour, hdist, ?_⟩
  let _ : Fintype (Fin 4 → Bool) := Fintype.ofFinite (Fin 4 → Bool)
  rw [hdist, pow_one, isingExpect_eq_sum, isingPartition_def]
  have hterm : ∀ ω : Fin 4 → Bool,
      isingBoltzmannWeight 1
        (graphCouplingMatrix (⊤ : SimpleGraph (Fin 4)) (fun _ _ ↦ (1 / 2 : ℝ))) 0 ω =
        Real.exp ((isingSpin (ω 0) * isingSpin (ω 1) + isingSpin (ω 0) * isingSpin (ω 2) +
          isingSpin (ω 0) * isingSpin (ω 3) + isingSpin (ω 1) * isingSpin (ω 2) +
          isingSpin (ω 1) * isingSpin (ω 3) + isingSpin (ω 2) * isingSpin (ω 3)) / 2) := fun ω ↦ by
    rw [isingBoltzmannWeight_def, isingHamiltonian_def]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero, neg_one_mul,
      graphCouplingMatrix_def, top_adj]
    congr 1
    simp [Fin.sum_univ_four]
    ring
  have hgt_half : (1 / 2 : ℝ) <
      (∑ ω : Fin 4 → Bool,
        isingBoltzmannWeight 1
          (graphCouplingMatrix (⊤ : SimpleGraph (Fin 4)) (fun _ _ ↦ (1 / 2 : ℝ))) 0 ω *
          (isingSpin (ω 0) * isingSpin (ω 1))) /
      ∑ ω : Fin 4 → Bool,
        isingBoltzmannWeight 1
          (graphCouplingMatrix (⊤ : SimpleGraph (Fin 4)) (fun _ _ ↦ (1 / 2 : ℝ))) 0 ω := by
    have hpos_den : 0 < ∑ ω : Fin 4 → Bool, isingBoltzmannWeight 1
        (graphCouplingMatrix (⊤ : SimpleGraph (Fin 4)) (fun _ _ ↦ (1 / 2 : ℝ))) 0 ω :=
      Finset.sum_pos (fun ω _ ↦ isingBoltzmannWeight_pos _ _ _ ω) Finset.univ_nonempty
    rw [lt_div_iff₀ hpos_den]
    simp_rw [hterm]
    have hexp_pos3 : 8 < Real.exp 3 := by
      have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      have h1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
        have hsum := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 3
        norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
        exact hsum
      have hpow : (5 / 2 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := by gcongr
      linarith
    have hexp_neg1 : Real.exp (-1 : ℝ) < 1 / 2 := by
      rw [Real.exp_neg]
      have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
      exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
    let mk4 : Bool → Bool → Bool → Bool → Fin 4 → Bool := fun b0 b1 b2 b3 i ↦
      match i with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3
    let e4 : Bool × Bool × Bool × Bool ≃ (Fin 4 → Bool) :=
      { toFun := fun ⟨b0, b1, b2, b3⟩ ↦ mk4 b0 b1 b2 b3
        invFun := fun ω ↦ (ω 0, ω 1, ω 2, ω 3)
        left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
        right_inv := fun ω ↦ by ext i; fin_cases i <;> rfl }
    rw [← Equiv.sum_comp e4, ← Equiv.sum_comp e4]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, e4, Equiv.coe_fn_mk, mk4,
      isingSpin_true, isingSpin_false]
    norm_num [Real.exp_zero]
    linarith
  exact (lt_trans tanh_half_lt hgt_half).ne'

end ConcreteWitnesses

end ProbabilityTheory
