module

public import PaperLib.NumericalAnalysis.Quadrature.SimplexDesign.Basic
public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.GroupTheory.GroupAction.Transitive
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Fin

/-!
# Subgroup-Symmetrized Monomials, Coset Decomposition, and Permutation Orbit Multisets

Reusable infrastructure for permutation-subgroup actions on the standard probability
simplex $\Delta^{d-1} \subset \mathbb{R}^d = \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,d)$
and on exponent tuples $\mathbf{k} \in \mathbb{N}^d$:

1. **Permutation actions and duality**:
   `PaperLib.Quadrature.permActVec` ($\pi \cdot x$ with $(\pi \cdot x)_i = x_{\pi^{-1}(i)}$) and
   `PaperLib.Quadrature.permActExp` ($\pi(\mathbf{k}) = \mathbf{k} \circ \pi$), satisfying the
   monomial duality identity $M(\mathbf{k})(\pi \cdot x) = M(\pi(\mathbf{k}))(x)$.
2. **Subgroup-symmetrized monomials and coset decomposition**:
   `PaperLib.Quadrature.symmMonomial` ($F_G(\mathbf{k}) = \sum_{\pi \in G} M(\pi(\mathbf{k}))$),
   with total degree bounds, full-symmetry specialization
   $F_{\mathcal{S}_d}(m\delta_{i_0}) = (d - 1)!\,p_m$, exact simplex integration, left-coset
   invariance, and decomposition
   $F_{\mathcal{S}_d}(\mathbf{k}) = \sum_{\pi \in \mathcal{S}_d / G} F_G(\pi(\mathbf{k}))$.
3. **Permutation orbit multisets and transitive single-coordinate averages**:
   `PaperLib.Quadrature.orbitMultiset`, reduction of $G$-invariant empirical averages to
   generator vectors, and the orbit-stabilizer identity
   $F_G(m\delta_{i_0}) = \frac{|G|}{d} p_m$ for transitive subgroups $G \le \mathcal{S}_d$.

## Main declarations

* `PaperLib.Quadrature.permActVec`, `PaperLib.Quadrature.permActExp`,
  `PaperLib.Quadrature.prod_pow_permActVec`.
* `PaperLib.Quadrature.symmMonomial`, `PaperLib.Quadrature.simplexEval_symmMonomial`,
  `PaperLib.Quadrature.symmMonomial_top_isSymmetric`,
  `PaperLib.Quadrature.symmMonomial_top_single`,
  `PaperLib.Quadrature.integral_simplexEval_symmMonomial`.
* `PaperLib.Quadrature.symmMonomial_perm_of_mem`,
  `PaperLib.Quadrature.symmMonomial_perm_eq_of_mem_leftCoset`,
  `PaperLib.Quadrature.symmMonomial_top_eq_sum_quotient`.
* `PaperLib.Quadrature.orbitMultiset`,
  `PaperLib.Quadrature.avg_simplexEval_symmMonomial_orbitMultiset`,
  `PaperLib.Quadrature.avg_simplexEval_orbitMultiset_of_isSymmetric`,
  `PaperLib.Quadrature.card_dvd_card_subgroup_of_isPretransitive`,
  `PaperLib.Quadrature.symmMonomial_single_of_isPretransitive`.

## References

* C. F. Dunkl and Y. Xu, *Orthogonal Polynomials of Several Variables*, 2nd ed.,
  Cambridge University Press (2014), doi:10.1017/cbo9781107786134.
* P. Delsarte, J. M. Goethals, and J. J. Seidel, *Spherical codes and designs*,
  Geom. Dedicata **6** (1977), no. 3, 363–388, doi:10.1007/bf03187604.
* M. S. Baladram, *On Explicit Construction of Simplex t-designs*,
  Interdisciplinary Information Sciences **24** (2018), 181–184, doi:10.4036/iis.2018.s.02.
* J. Czartowski, *Comment and correction for "On Explicit Construction of Simplex t-designs"
  by M. S. Baladram*, arXiv:2505.05894 (2025).
-/

public section

noncomputable section

open Finset MeasureTheory MvPolynomial
open scoped BigOperators

namespace PaperLib.Quadrature

/-! ### 1. Permutation Actions on Vectors and Exponents -/

/-- Left action of a coordinate permutation $\pi \in \mathcal{S}_d$ on a point
$x \in \mathbb{R}^d = \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,d)$ given by
$(\pi \cdot x)_i = x_{\pi^{-1}(i)}$. -/
@[expose]
def permActVec {d : ℕ} (π : Equiv.Perm (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ x (π⁻¹ i))

/-- Definitional unfolding of `PaperLib.Quadrature.permActVec`. -/
theorem permActVec_def {d : ℕ} (π : Equiv.Perm (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    permActVec π x = (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ x (π⁻¹ i)) := by
  exact (rfl)

/-- Coordinate evaluation formula for `PaperLib.Quadrature.permActVec`. -/
@[simp, grind =]
theorem permActVec_apply {d : ℕ} (π : Equiv.Perm (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    permActVec π x i = x (π⁻¹ i) := by
  simp [permActVec_def]

/-- The identity permutation acts trivially on vectors. -/
@[simp]
theorem permActVec_one {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    permActVec (1 : Equiv.Perm (Fin d)) x = x := by
  ext i
  rw [permActVec_apply]
  change x ((1 : Equiv.Perm (Fin d))⁻¹ i) = x i
  rw [inv_one, Equiv.Perm.one_apply]

/-- Multiplicativity of `PaperLib.Quadrature.permActVec` as a left action:
$(\sigma \tau) \cdot x = \sigma \cdot (\tau \cdot x)$. -/
theorem permActVec_mul {d : ℕ} (σ τ : Equiv.Perm (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    permActVec (σ * τ) x = permActVec σ (permActVec τ x) := by
  ext i
  rw [permActVec_apply, permActVec_apply, permActVec_apply]
  change x (((σ * τ)⁻¹ : Equiv.Perm (Fin d)) i) = x ((τ⁻¹ : Equiv.Perm (Fin d)) (σ⁻¹ i))
  rw [mul_inv_rev, Equiv.Perm.mul_apply]

/-- Coordinate permutations preserve membership in `Convex.simplexHyperplane (Fin d)`. -/
theorem permActVec_mem_simplexHyperplane_iff {d : ℕ} (π : Equiv.Perm (Fin d))
    {x : EuclideanSpace ℝ (Fin d)} :
    permActVec π x ∈ Convex.simplexHyperplane (Fin d) ↔ x ∈ Convex.simplexHyperplane (Fin d) := by
  simp only [Convex.mem_simplexHyperplane_iff, permActVec_apply]
  have hsum : (∑ i : Fin d, x (π⁻¹ i)) = ∑ i : Fin d, x i :=
    Equiv.sum_comp (π⁻¹ : Equiv.Perm (Fin d)) fun i ↦ x i
  rw [hsum]

/-- Coordinate permutations preserve membership in `Convex.probSimplex (Fin d)`. -/
theorem permActVec_mem_probSimplex_iff {d : ℕ} (π : Equiv.Perm (Fin d))
    {x : EuclideanSpace ℝ (Fin d)} :
    permActVec π x ∈ Convex.probSimplex (Fin d) ↔ x ∈ Convex.probSimplex (Fin d) := by
  simp only [Convex.mem_probSimplex_iff, permActVec_apply]
  have hsum : (∑ i : Fin d, x (π⁻¹ i)) = ∑ i : Fin d, x i :=
    Equiv.sum_comp (π⁻¹ : Equiv.Perm (Fin d)) fun i ↦ x i
  rw [hsum]
  constructor
  · rintro ⟨hnonneg, hs⟩
    refine ⟨fun i ↦ ?_, hs⟩
    simpa using hnonneg (π i)
  · rintro ⟨hnonneg, hs⟩
    exact ⟨fun i ↦ hnonneg (π⁻¹ i), hs⟩

/-- Action of a coordinate permutation $\pi \in \mathcal{S}_d$ on an exponent sequence
$\mathbf{k} \in \mathbb{N}^d$ given by $\pi(\mathbf{k})_i = k_{\pi(i)}$. -/
@[expose]
def permActExp {d : ℕ} (π : Equiv.Perm (Fin d)) (k : Fin d → ℕ) : Fin d → ℕ :=
  fun i ↦ k (π i)

/-- Definitional unfolding of `PaperLib.Quadrature.permActExp`. -/
theorem permActExp_def {d : ℕ} (π : Equiv.Perm (Fin d)) (k : Fin d → ℕ) :
    permActExp π k = fun i ↦ k (π i) := by
  exact (rfl)

/-- Coordinate evaluation formula for `PaperLib.Quadrature.permActExp`. -/
@[simp, grind =]
theorem permActExp_apply {d : ℕ} (π : Equiv.Perm (Fin d)) (k : Fin d → ℕ) (i : Fin d) :
    permActExp π k i = k (π i) := by
  exact (rfl)

/-- The identity permutation acts trivially on exponent sequences. -/
@[simp]
theorem permActExp_one {d : ℕ} (k : Fin d → ℕ) :
    permActExp (1 : Equiv.Perm (Fin d)) k = k := by
  exact (rfl)

/-- Composition law for `PaperLib.Quadrature.permActExp`:
$(\sigma \tau)(\mathbf{k}) = \tau(\sigma(\mathbf{k}))$. -/
theorem permActExp_mul {d : ℕ} (σ τ : Equiv.Perm (Fin d)) (k : Fin d → ℕ) :
    permActExp (σ * τ) k = permActExp τ (permActExp σ k) := by
  exact (rfl)

/-- Permuting an exponent sequence preserves its total degree $\sum_{i=1}^d k_i$. -/
theorem sum_permActExp {d : ℕ} (π : Equiv.Perm (Fin d)) (k : Fin d → ℕ) :
    ∑ i : Fin d, permActExp π k i = ∑ i : Fin d, k i := by
  exact (Equiv.sum_comp π k)

/-- Monomial action duality on `EuclideanSpace ℝ (Fin d)`:
$\prod_i (\pi \cdot x)_i^{k_i} = \prod_i x_i^{k_{\pi(i)}}$. -/
theorem prod_pow_permActVec {d : ℕ} (π : Equiv.Perm (Fin d)) (k : Fin d → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (∏ i : Fin d, permActVec π x i ^ k i) = ∏ i : Fin d, x i ^ permActExp π k i := by
  simp only [permActVec_apply, permActExp_apply]
  refine Fintype.prod_equiv (π⁻¹ : Equiv.Perm (Fin d)) _ _ fun i ↦ ?_
  change x (π⁻¹ i) ^ k i = x (π⁻¹ i) ^ k (π (π⁻¹ i))
  have hpi : π (π⁻¹ i) = i := by simp
  rw [hpi]

/-- Monomial polynomial evaluation at a permuted point `permActVec π x`:
$M(\mathbf{k})(\pi \cdot x) = M(\pi(\mathbf{k}))(x)$. -/
theorem simplexEval_monomial_permActVec {d : ℕ} (π : Equiv.Perm (Fin d)) (k : Fin d → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    simplexEval (monomial (Finsupp.equivFunOnFinite.symm k) 1) (permActVec π x) =
      simplexEval (monomial (Finsupp.equivFunOnFinite.symm (permActExp π k)) 1) x := by
  rw [simplexEval_monomial, simplexEval_monomial, one_mul, one_mul]
  exact prod_pow_permActVec π k x

/-- Renaming variables by $\pi^{-1}$ corresponds to evaluating at `permActVec π x`. -/
theorem simplexEval_rename_inv {d : ℕ} (π : Equiv.Perm (Fin d))
    (P : MvPolynomial (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    simplexEval (MvPolynomial.rename (π⁻¹ : Equiv.Perm (Fin d)) P) x =
      simplexEval P (permActVec π x) := by
  simp only [simplexEval_apply, MvPolynomial.eval_rename]
  congr 1

/-- Renaming variables by $\pi$ corresponds to evaluating at `permActVec π⁻¹ x`. -/
theorem simplexEval_rename {d : ℕ} (π : Equiv.Perm (Fin d))
    (P : MvPolynomial (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    simplexEval (MvPolynomial.rename π P) x = simplexEval P (permActVec π⁻¹ x) := by
  have h := simplexEval_rename_inv (π⁻¹ : Equiv.Perm (Fin d)) P x
  simpa using h

/-! ### 2. Subgroup-Symmetrized Monomials $F_G(\mathbf{k})$ -/

/-- The $G$-symmetrized monomial polynomial
$F_G(\mathbf{k}) = \sum_{\pi \in G} M(\pi(\mathbf{k})) \in \mathbb{R}[x_1, \dots, x_d]$
associated with a subgroup $G \le \mathcal{S}_d$ and exponent sequence
$\mathbf{k} \in \mathbb{N}^d$. -/
def symmMonomial {d : ℕ} (G : Subgroup (Equiv.Perm (Fin d)))
    (k : Fin d → ℕ) : MvPolynomial (Fin d) ℝ :=
  let _ : Fintype G := Fintype.ofFinite G
  ∑ π : G, monomial (Finsupp.equivFunOnFinite.symm (permActExp π.1 k)) (1 : ℝ)

/-- Definitional unfolding of `PaperLib.Quadrature.symmMonomial`. -/
theorem symmMonomial_def {d : ℕ} (G : Subgroup (Equiv.Perm (Fin d))) (k : Fin d → ℕ) :
    symmMonomial G k =
      let _ : Fintype G := Fintype.ofFinite G
      ∑ π : G, monomial (Finsupp.equivFunOnFinite.symm (permActExp π.1 k)) (1 : ℝ) := by
  exact (rfl)

private lemma symmMonomial_eq_sum_univ {d : ℕ} (G : Subgroup (Equiv.Perm (Fin d)))
    (k : Fin d → ℕ) :
    let _ : Fintype G := Fintype.ofFinite G
    symmMonomial G k =
      ∑ π : G, monomial (Finsupp.equivFunOnFinite.symm (permActExp π.1 k)) (1 : ℝ) := by
  rw [symmMonomial_def]

/-- Evaluation of `PaperLib.Quadrature.symmMonomial G k` at $x \in \mathbb{R}^d$ via permuted
vectors. -/
theorem simplexEval_symmMonomial {d : ℕ} (G : Subgroup (Equiv.Perm (Fin d)))
    (k : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    simplexEval (symmMonomial G k) x =
      let _ : Fintype G := Fintype.ofFinite G
      ∑ π : G, ∏ i : Fin d, permActVec π.1 x i ^ k i := by
  let _ : Fintype G := Fintype.ofFinite G
  rw [symmMonomial_eq_sum_univ, simplexEval_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [simplexEval_monomial, one_mul, prod_pow_permActVec]
  rfl

/-- Evaluation of `PaperLib.Quadrature.symmMonomial G k` at $x \in \mathbb{R}^d$ via permuted
exponents. -/
theorem simplexEval_symmMonomial_eq_sum_exp {d : ℕ} (G : Subgroup (Equiv.Perm (Fin d)))
    (k : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    simplexEval (symmMonomial G k) x =
      let _ : Fintype G := Fintype.ofFinite G
      ∑ π : G, ∏ i : Fin d, x i ^ permActExp π.1 k i := by
  rw [simplexEval_symmMonomial]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  exact prod_pow_permActVec π.1 k x

/-- Evaluation of `PaperLib.Quadrature.symmMonomial G k` is invariant under $G$-permutations
of $x$. -/
theorem simplexEval_symmMonomial_permActVec {d : ℕ} (G : Subgroup (Equiv.Perm (Fin d)))
    (k : Fin d → ℕ) {π : Equiv.Perm (Fin d)} (hπ : π ∈ G)
    (x : EuclideanSpace ℝ (Fin d)) :
    simplexEval (symmMonomial G k) (permActVec π x) = simplexEval (symmMonomial G k) x := by
  let _ : Fintype G := Fintype.ofFinite G
  rw [simplexEval_symmMonomial, simplexEval_symmMonomial]
  refine Fintype.sum_equiv (Equiv.mulRight (⟨π, hπ⟩ : G)) _ _ fun γ ↦ ?_
  simp [permActVec_mul]

/-- The total degree of `symmMonomial G k` is at most $\sum_{i=1}^d k_i$. -/
theorem symmMonomial_totalDegree_le {d : ℕ} (G : Subgroup (Equiv.Perm (Fin d)))
    (k : Fin d → ℕ) :
    (symmMonomial G k).totalDegree ≤ ∑ i : Fin d, k i := by
  let _ : Fintype G := Fintype.ofFinite G
  rw [symmMonomial_eq_sum_univ]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ ↦ ?_)
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  rw [Function.id_def, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  exact (sum_permActExp π.1 k).le

/-- Evaluation of `symmMonomial G k` on the zero exponent sequence gives the cardinality $|G|$. -/
@[simp]
theorem symmMonomial_zero {d : ℕ} (G : Subgroup (Equiv.Perm (Fin d))) :
    symmMonomial G (0 : Fin d → ℕ) = (Nat.card G : MvPolynomial (Fin d) ℝ) := by
  let _ : Fintype G := Fintype.ofFinite G
  rw [symmMonomial_eq_sum_univ]
  have h0 : ∀ π : G, (monomial (Finsupp.equivFunOnFinite.symm (permActExp π.1 0)) (1 : ℝ) :
      MvPolynomial (Fin d) ℝ) = 1 := fun π ↦ by
    have he : Finsupp.equivFunOnFinite.symm (permActExp π.1 0) = 0 := by
      ext i
      simp
    rw [he, monomial_zero']
    rfl
  simp only [h0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Nat.card_eq_fintype_card]

/-- Reindexing `MvPolynomial.rename σ (symmMonomial G k)` along a permutation $\sigma$. -/
theorem rename_symmMonomial_eq {d : ℕ} (G : Subgroup (Equiv.Perm (Fin d)))
    (σ : Equiv.Perm (Fin d)) (k : Fin d → ℕ) :
    MvPolynomial.rename σ (symmMonomial G k) =
      let _ : Fintype G := Fintype.ofFinite G
      ∑ π : G,
        monomial (Finsupp.equivFunOnFinite.symm (permActExp (π.1 * σ⁻¹) k)) (1 : ℝ) := by
  let _ : Fintype G := Fintype.ofFinite G
  rw [symmMonomial_eq_sum_univ, map_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [MvPolynomial.rename_monomial]
  refine congrArg (fun m ↦ monomial m (1 : ℝ)) ?_
  ext i
  rw [Finsupp.mapDomain_equiv_apply]
  rfl

/-- The full symmetrization $F_{\mathcal{S}_d}(\mathbf{k})$ is a symmetric polynomial. -/
theorem symmMonomial_top_isSymmetric {d : ℕ} (k : Fin d → ℕ) :
    (symmMonomial (⊤ : Subgroup (Equiv.Perm (Fin d))) k).IsSymmetric := by
  intro σ
  let _ : Fintype (⊤ : Subgroup (Equiv.Perm (Fin d))) := Fintype.ofFinite _
  rw [rename_symmMonomial_eq, symmMonomial_eq_sum_univ]
  refine Fintype.sum_equiv (Equiv.mulRight (⟨σ⁻¹, Subgroup.mem_top _⟩ :
    (⊤ : Subgroup (Equiv.Perm (Fin d))))) _ _ fun π ↦ ?_
  rfl

/-- Helper: `symmMonomial ⊤ k` coincides with the full sum over `Equiv.Perm (Fin d)`. -/
private lemma symmMonomial_top_eq_sum_perm {d : ℕ} (k : Fin d → ℕ) :
    symmMonomial (⊤ : Subgroup (Equiv.Perm (Fin d))) k =
      ∑ π : Equiv.Perm (Fin d),
        monomial (Finsupp.equivFunOnFinite.symm (permActExp π k)) (1 : ℝ) := by
  let _ : Fintype (⊤ : Subgroup (Equiv.Perm (Fin d))) := Fintype.ofFinite _
  rw [symmMonomial_eq_sum_univ]
  exact Fintype.sum_equiv (Subgroup.topEquiv.toEquiv) _ _ fun _ ↦ rfl

/-- Single-variable power-sum formula for full symmetrization: for $d \ge 1$, $m \in \mathbb{N}$,
and any coordinate $i_0 : \mathrm{Fin}\,d$, letting $m\delta_{i_0}$ be the exponent sequence equal
to $m$ at $i_0$ and $0$ elsewhere, $F_{\mathcal{S}_d}(m\delta_{i_0}) = (d - 1)!\,p_m$. -/
theorem symmMonomial_top_single {d : ℕ} (hd : 1 ≤ d) (m : ℕ) (i₀ : Fin d) :
    symmMonomial (⊤ : Subgroup (Equiv.Perm (Fin d))) (fun j ↦ if j = i₀ then m else 0) =
      ((d - 1).factorial : ℝ) • MvPolynomial.psum (Fin d) ℝ m := by
  classical
  rw [symmMonomial_top_eq_sum_perm]
  have hterm (π : Equiv.Perm (Fin d)) :
      (monomial (Finsupp.equivFunOnFinite.symm
        (permActExp π (fun j ↦ if j = i₀ then m else 0))) (1 : ℝ)) =
      (X (π⁻¹ i₀) : MvPolynomial (Fin d) ℝ) ^ m := by
    have hexp : Finsupp.equivFunOnFinite.symm
        (permActExp π (fun j ↦ if j = i₀ then m else 0)) =
        Finsupp.single (π⁻¹ i₀) m := by
      ext j
      simp only [Finsupp.single_apply]
      change (if π j = i₀ then m else 0) = if π.symm i₀ = j then m else 0
      by_cases h : π j = i₀
      · have h' : π.symm i₀ = j := by rw [← h, Equiv.symm_apply_apply]
        simp [h, h']
      · have h' : π.symm i₀ ≠ j := fun h1 ↦ h (by rw [← h1, Equiv.apply_symm_apply])
        simp [h, h']
    rw [hexp, X_pow_eq_monomial]
  simp_rw [hterm]
  rw [← Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin d)))
    (fun π : Equiv.Perm (Fin d) ↦ (X (π i₀) : MvPolynomial (Fin d) ℝ) ^ m)
    (fun π : Equiv.Perm (Fin d) ↦ (X (π⁻¹ i₀) : MvPolynomial (Fin d) ℝ) ^ m)
    (fun _ ↦ rfl)]
  have hfib : (∑ π : Equiv.Perm (Fin d), (X (π i₀) : MvPolynomial (Fin d) ℝ) ^ m) =
      ∑ j : Fin d, ∑ _π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin d) ↦ π i₀ = j),
        (X j : MvPolynomial (Fin d) ℝ) ^ m := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Equiv.Perm (Fin d)))
      (fun π : Equiv.Perm (Fin d) ↦ π i₀) (fun π ↦ (X (π i₀) : MvPolynomial (Fin d) ℝ) ^ m)]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun π hπ ↦ ?_
    rw [(Finset.mem_filter.mp hπ).2]
  rw [hfib]
  have hcard_fib (j : Fin d) :
      (Finset.univ.filter (fun π : Equiv.Perm (Fin d) ↦ π i₀ = j)).card = (d - 1).factorial := by
    let _ : Fintype (MulAction.orbit (Equiv.Perm (Fin d)) i₀) := Fintype.ofFinite _
    have hmul := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (Equiv.Perm (Fin d)) i₀
    have horb : MulAction.orbit (Equiv.Perm (Fin d)) i₀ = Set.univ :=
      MulAction.orbit_eq_univ (Equiv.Perm (Fin d)) i₀
    have hcard_orb : Nat.card (MulAction.orbit (Equiv.Perm (Fin d)) i₀) = d := by
      rw [horb, Nat.card_eq_fintype_card, Fintype.card_setUniv, Fintype.card_fin]
    have hcard_grp : Fintype.card (Equiv.Perm (Fin d)) = d.factorial := by
      rw [Fintype.card_perm, Fintype.card_fin]
    have hstab_eq : Fintype.card (MulAction.stabilizer (Equiv.Perm (Fin d)) i₀) =
        (d - 1).factorial := by
      rw [← Nat.card_eq_fintype_card (α := MulAction.orbit (Equiv.Perm (Fin d)) i₀),
        hcard_orb, hcard_grp] at hmul
      obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd
      simp only [Nat.add_sub_cancel]
      have hfac : (d' + 1) * d'.factorial = (d' + 1).factorial := by
        rw [Nat.factorial_succ]
      nlinarith [hmul, hfac]
    have hfilt_eq :
        (Finset.univ.filter (fun π : Equiv.Perm (Fin d) ↦ π i₀ = j)).card =
          Fintype.card (MulAction.stabilizer (Equiv.Perm (Fin d)) i₀) := by
      let swap_ij : Equiv.Perm (Fin d) := Equiv.swap i₀ j
      have heq_card :
          (Finset.univ.filter (fun π : Equiv.Perm (Fin d) ↦ π i₀ = j)).card =
            (Finset.univ.filter (fun π : Equiv.Perm (Fin d) ↦ π i₀ = i₀)).card := by
        refine Finset.card_bij (fun π _ ↦ swap_ij * π) ?_ ?_ ?_
        · intro π hπ
          rw [Finset.mem_filter] at hπ ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          simp [swap_ij, hπ.2]
        · intro π₁ _ π₂ _ h
          exact mul_left_cancel h
        · intro π hπ
          rw [Finset.mem_filter] at hπ
          refine ⟨swap_ij * π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · simp [swap_ij, hπ.2]
          · simp [swap_ij, ← mul_assoc]
      rw [heq_card, Fintype.card_subtype]
      congr 1
    exact hfilt_eq.trans hstab_eq
  simp_rw [Finset.sum_const, hcard_fib, nsmul_eq_mul, ← Finset.mul_sum]
  rw [MvPolynomial.psum, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  simp

/-- Exact simplex integral of `symmMonomial G k` for $d \ge 1$ in terms of `multiBeta`. -/
theorem integral_simplexEval_symmMonomial {d : ℕ} (hd : 1 ≤ d)
    (G : Subgroup (Equiv.Perm (Fin d))) (k : Fin d → ℕ) :
    ∫ y, simplexEval (symmMonomial G k) y ∂(simplexProbMeasure d) =
      (Nat.card G : ℝ) * (((d - 1).factorial : ℝ) * multiBeta (fun i ↦ (k i : ℝ) + 1)) := by
  let _ : Fintype G := Fintype.ofFinite G
  have hfn : (fun y : EuclideanSpace ℝ (Fin d) ↦ simplexEval (symmMonomial G k) y) =
      fun y ↦ ∑ π : G, ∏ i : Fin d, y i ^ permActExp π.1 k i := by
    ext y
    exact simplexEval_symmMonomial_eq_sum_exp G k y
  rw [hfn, integral_finsetSum Finset.univ fun π _ ↦ ?_]
  · have hterm (π : G) :
        (∫ y, (∏ i : Fin d, y i ^ permActExp π.1 k i) ∂(simplexProbMeasure d)) =
          ((d - 1).factorial : ℝ) * multiBeta (fun i ↦ (k i : ℝ) + 1) := by
      rw [integral_simplexEval_prod_pow hd (permActExp π.1 k)]
      congr 1
      rw [multiBeta_def, multiBeta_def]
      congr 1
      · refine Fintype.prod_equiv π.1 _ _ fun i ↦ ?_
        simp [permActExp_apply]
      · congr 1
        refine Fintype.sum_equiv π.1 _ _ fun i ↦ ?_
        simp [permActExp_apply]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  · have hmon : (fun y : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, y i ^ permActExp π.1 k i) =
        simplexEval (monomial (Finsupp.equivFunOnFinite.symm (permActExp π.1 k)) 1) := by
      ext y
      rw [simplexEval_monomial, one_mul]
      rfl
    rw [hmon]
    exact integrable_simplexEval d _


/-! ### 3. Left-Coset Invariance and Coset Decomposition -/

/-- Left invariance of $F_G(\mathbf{k})$ under $G$: $F_G(\pi(\mathbf{k})) = F_G(\mathbf{k})$
for all $\pi \in G$. -/
theorem symmMonomial_perm_of_mem {d : ℕ} (G : Subgroup (Equiv.Perm (Fin d)))
    {π : Equiv.Perm (Fin d)} (hπ : π ∈ G) (k : Fin d → ℕ) :
    symmMonomial G (permActExp π k) = symmMonomial G k := by
  let _ : Fintype G := Fintype.ofFinite G
  rw [symmMonomial_eq_sum_univ, symmMonomial_eq_sum_univ]
  refine Fintype.sum_equiv (Equiv.mulLeft (⟨π, hπ⟩ : G)) _ _ fun γ ↦ ?_
  rfl

/-- Well-definedness of $F_G(\pi(\mathbf{k}))$ on left cosets of $G$: if $\pi_1 G = \pi_2 G$,
then $F_G(\pi_1(\mathbf{k})) = F_G(\pi_2(\mathbf{k}))$. -/
theorem symmMonomial_perm_eq_of_mem_leftCoset {d : ℕ} (G : Subgroup (Equiv.Perm (Fin d)))
    {π₁ π₂ : Equiv.Perm (Fin d)} (hrel : QuotientGroup.leftRel G π₁ π₂) (k : Fin d → ℕ) :
    symmMonomial G (permActExp π₁ k) = symmMonomial G (permActExp π₂ k) := by
  have hg : π₁⁻¹ * π₂ ∈ G := QuotientGroup.leftRel_apply.mp hrel
  have heq : permActExp π₂ k = permActExp (π₁⁻¹ * π₂) (permActExp π₁ k) := by
    rw [← permActExp_mul, mul_inv_cancel_left]
  rw [heq, symmMonomial_perm_of_mem G hg]

private noncomputable def leftCosetProdEquiv {d : ℕ} (G : Subgroup (Equiv.Perm (Fin d))) :
    (Equiv.Perm (Fin d) ⧸ G) × G ≃ Equiv.Perm (Fin d) where
  toFun p := Quotient.out p.1 * p.2.1
  invFun π :=
    (Quotient.mk'' π,
      ⟨(Quotient.out (Quotient.mk'' π))⁻¹ * π,
        QuotientGroup.leftRel_apply.mp
          (Quotient.exact' (Quotient.out_eq' (Quotient.mk'' π)))⟩)
  left_inv p := by
    rcases p with ⟨q, γ⟩
    have hq : Quotient.mk'' (Quotient.out q * γ.1) = q := by
      have hrel : QuotientGroup.leftRel G (Quotient.out q * γ.1) (Quotient.out q) := by
        rw [QuotientGroup.leftRel_apply]
        simp [mul_inv_rev, mul_assoc]
      exact (Quotient.sound' hrel).trans (Quotient.out_eq' q)
    ext1
    · exact hq
    · apply Subtype.ext
      change (Quotient.out (Quotient.mk'' (Quotient.out q * γ.1)))⁻¹ *
        (Quotient.out q * γ.1) = γ.1
      rw [hq, inv_mul_cancel_left]
  right_inv π := mul_inv_cancel_left _ _

/-- **Coset decomposition**: $F_{\mathcal{S}_d}(\mathbf{k})$ decomposes over the left cosets
$\mathcal{S}_d / G$ as $\sum_{\pi \in \mathcal{S}_d / G} F_G(\pi(\mathbf{k}))$. -/
theorem symmMonomial_top_eq_sum_quotient {d : ℕ} (G : Subgroup (Equiv.Perm (Fin d)))
    (k : Fin d → ℕ) :
    let _ : Fintype (Equiv.Perm (Fin d) ⧸ G) := Fintype.ofFinite _
    symmMonomial (⊤ : Subgroup (Equiv.Perm (Fin d))) k =
      ∑ q : Equiv.Perm (Fin d) ⧸ G,
        Quotient.liftOn' q (fun π ↦ symmMonomial G (permActExp π k))
          (fun _ _ hrel ↦ symmMonomial_perm_eq_of_mem_leftCoset G hrel k) := by
  let _ : Fintype (Equiv.Perm (Fin d) ⧸ G) := Fintype.ofFinite _
  let _ : Fintype G := Fintype.ofFinite G
  rw [symmMonomial_top_eq_sum_perm]
  rw [← Fintype.sum_equiv (leftCosetProdEquiv G) _ _ fun _ ↦ rfl, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hq : Quotient.liftOn' q (fun π ↦ symmMonomial G (permActExp π k))
      (fun _ _ hrel ↦ symmMonomial_perm_eq_of_mem_leftCoset G hrel k) =
      symmMonomial G (permActExp (Quotient.out q) k) := by
    have hmk : Quotient.mk'' (Quotient.out q) = q := Quotient.out_eq' q
    conv_lhs => rw [← hmk]
    rfl
  rw [hq, symmMonomial_eq_sum_univ]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  change (monomial (Finsupp.equivFunOnFinite.symm
    (permActExp (Quotient.out q * γ.1) k))) 1 = _
  rw [permActExp_mul]


/-! ### 4. Permutation Orbit Multisets and Transitive Power-Sum Formula -/

/-- The **$G$-orbit multiset** $\biguplus_{i=1}^s \biguplus_{\pi \in G} \{\pi \cdot x_i\}$ generated
by $s$ vectors $x_1, \dots, x_s \in \mathbb{R}^d$ under a subgroup $G \le \mathcal{S}_d$,
having total cardinality $s |G|$ counted with multiplicity. -/
def orbitMultiset {d s : ℕ} (G : Subgroup (Equiv.Perm (Fin d)))
    (x : Fin s → EuclideanSpace ℝ (Fin d)) : Multiset (EuclideanSpace ℝ (Fin d)) :=
  let _ : Fintype G := Fintype.ofFinite G
  Finset.univ.val.bind fun i : Fin s ↦ Finset.univ.val.map fun π : G ↦ permActVec π.1 (x i)

/-- Definitional unfolding of `PaperLib.Quadrature.orbitMultiset`. -/
theorem orbitMultiset_def {d s : ℕ} (G : Subgroup (Equiv.Perm (Fin d)))
    (x : Fin s → EuclideanSpace ℝ (Fin d)) :
    orbitMultiset G x =
      let _ : Fintype G := Fintype.ofFinite G
      Finset.univ.val.bind fun i : Fin s ↦
        Finset.univ.val.map fun π : G ↦ permActVec π.1 (x i) := by
  exact (rfl)

/-- Cardinality of `PaperLib.Quadrature.orbitMultiset G x`: $|X| = s |G|$. -/
@[simp]
theorem card_orbitMultiset {d s : ℕ} (G : Subgroup (Equiv.Perm (Fin d)))
    (x : Fin s → EuclideanSpace ℝ (Fin d)) :
    (orbitMultiset G x).card = s * Nat.card G := by
  let _ : Fintype G := Fintype.ofFinite G
  simp only [orbitMultiset_def, Multiset.card_bind, Function.comp_def, Multiset.card_map,
    Finset.card_val, Finset.card_univ, Nat.card_eq_fintype_card]
  rw [Multiset.map_const', Multiset.sum_replicate, Finset.card_val, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- Membership characterization for `PaperLib.Quadrature.orbitMultiset`. -/
@[grind =]
theorem mem_orbitMultiset_iff {d s : ℕ} (G : Subgroup (Equiv.Perm (Fin d)))
    (x : Fin s → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) :
    y ∈ orbitMultiset G x ↔
      ∃ (i : Fin s) (π : Equiv.Perm (Fin d)), π ∈ G ∧ permActVec π (x i) = y := by
  let _ : Fintype G := Fintype.ofFinite G
  rw [orbitMultiset_def, Multiset.mem_bind]
  simp only [Finset.mem_val, Finset.mem_univ, true_and, Multiset.mem_map]
  constructor
  · rintro ⟨i, π, hpi⟩
    exact ⟨i, π.1, π.2, hpi⟩
  · rintro ⟨i, π, hπ, hpi⟩
    exact ⟨i, ⟨π, hπ⟩, hpi⟩

/-- Nonemptiness of `PaperLib.Quadrature.orbitMultiset G x` is equivalent to $1 \le s$. -/
@[simp]
theorem orbitMultiset_ne_zero_iff {d s : ℕ} (G : Subgroup (Equiv.Perm (Fin d)))
    (x : Fin s → EuclideanSpace ℝ (Fin d)) :
    orbitMultiset G x ≠ 0 ↔ 1 ≤ s := by
  rw [← Multiset.card_pos, card_orbitMultiset]
  have hG : 0 < Nat.card G := Nat.card_pos
  constructor
  · intro h
    by_contra hs
    have hz : s = 0 := by omega
    subst hz
    simp at h
  · intro hs
    exact Nat.mul_pos (by omega) hG

/-- Every point of `orbitMultiset G x` lies on `Convex.simplexHyperplane (Fin d)` if and only if
each generator $x_i$ lies on `Convex.simplexHyperplane (Fin d)`. -/
theorem orbitMultiset_mem_simplexHyperplane_iff {d s : ℕ} (G : Subgroup (Equiv.Perm (Fin d)))
    (x : Fin s → EuclideanSpace ℝ (Fin d)) :
    (∀ p ∈ orbitMultiset G x, p ∈ Convex.simplexHyperplane (Fin d)) ↔
      ∀ i : Fin s, x i ∈ Convex.simplexHyperplane (Fin d) := by
  simp only [mem_orbitMultiset_iff]
  constructor
  · intro h i
    exact (permActVec_mem_simplexHyperplane_iff (1 : Equiv.Perm (Fin d))).mp
      (h (permActVec 1 (x i)) ⟨i, 1, G.one_mem, rfl⟩)
  · rintro h _ ⟨i, π, _, rfl⟩
    exact (permActVec_mem_simplexHyperplane_iff π).mpr (h i)

/-- Every point of `orbitMultiset G x` lies in `Convex.probSimplex (Fin d)` if and only if each
generator $x_i$ lies in `Convex.probSimplex (Fin d)`. -/
theorem orbitMultiset_mem_probSimplex_iff {d s : ℕ} (G : Subgroup (Equiv.Perm (Fin d)))
    (x : Fin s → EuclideanSpace ℝ (Fin d)) :
    (∀ p ∈ orbitMultiset G x, p ∈ Convex.probSimplex (Fin d)) ↔
      ∀ i : Fin s, x i ∈ Convex.probSimplex (Fin d) := by
  simp only [mem_orbitMultiset_iff]
  constructor
  · intro h i
    exact (permActVec_mem_probSimplex_iff (1 : Equiv.Perm (Fin d))).mp
      (h (permActVec 1 (x i)) ⟨i, 1, G.one_mem, rfl⟩)
  · rintro h _ ⟨i, π, _, rfl⟩
    exact (permActVec_mem_probSimplex_iff π).mpr (h i)

/-- Empirical average of any $G$-invariant function on `orbitMultiset G x` equals the average
over the $s$ generator vectors $x_1, \dots, x_s$. -/
theorem sum_map_orbitMultiset_of_permInvariant {d s : ℕ} (G : Subgroup (Equiv.Perm (Fin d)))
    (x : Fin s → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ∀ (π : Equiv.Perm (Fin d)), π ∈ G → ∀ y, f (permActVec π y) = f y) :
    ((orbitMultiset G x).map f).sum = (Nat.card G : ℝ) * ∑ i : Fin s, f (x i) := by
  let _ : Fintype G := Fintype.ofFinite G
  rw [orbitMultiset_def, Multiset.map_bind, Multiset.sum_bind]
  have h1 : (Multiset.map (fun i : Fin s ↦
      (Multiset.map f (Multiset.map (fun π : G ↦ permActVec π.1 (x i))
        Finset.univ.val)).sum) Finset.univ.val).sum =
      ∑ i : Fin s, ∑ π : G, f (permActVec π.1 (x i)) := by
    have hstep (i : Fin s) :
        (Multiset.map f (Multiset.map (fun π : G ↦ permActVec π.1 (x i))
          Finset.univ.val)).sum = ∑ π : G, f (permActVec π.1 (x i)) := by
      rw [Multiset.map_map]
      rfl
    simp_rw [hstep]
    rfl
  rw [h1]
  have hterm (i : Fin s) : ∑ π : G, f (permActVec π.1 (x i)) = (Nat.card G : ℝ) * f (x i) := by
    have hconst : ∀ π : G, f (permActVec π.1 (x i)) = f (x i) := fun π ↦ hf π.1 π.2 (x i)
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  simp_rw [hterm, ← Finset.mul_sum]

/-- Empirical average of `symmMonomial G k` over `orbitMultiset G x` reduces to averaging over
the $s$ generator vectors $x_1, \dots, x_s$. -/
theorem avg_simplexEval_symmMonomial_orbitMultiset {d s : ℕ} (hs : 1 ≤ s)
    (G : Subgroup (Equiv.Perm (Fin d))) (x : Fin s → EuclideanSpace ℝ (Fin d))
    (k : Fin d → ℕ) :
    ((orbitMultiset G x).card : ℝ)⁻¹ *
        ((orbitMultiset G x).map (simplexEval (symmMonomial G k))).sum =
      (s : ℝ)⁻¹ * ∑ i : Fin s, simplexEval (symmMonomial G k) (x i) := by
  rw [card_orbitMultiset, sum_map_orbitMultiset_of_permInvariant G x _
    (fun π hπ y ↦ simplexEval_symmMonomial_permActVec G k hπ y)]
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hG_ne : (Nat.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  push_cast
  field_simp [hs_ne, hG_ne]

/-- Empirical average of any symmetric polynomial $P$ over `orbitMultiset G x` reduces to
averaging $P$ over the $s$ generator vectors $x_1, \dots, x_s$. -/
theorem avg_simplexEval_orbitMultiset_of_isSymmetric {d s : ℕ} (hs : 1 ≤ s)
    (G : Subgroup (Equiv.Perm (Fin d))) (x : Fin s → EuclideanSpace ℝ (Fin d))
    {P : MvPolynomial (Fin d) ℝ} (hP : P.IsSymmetric) :
    ((orbitMultiset G x).card : ℝ)⁻¹ * ((orbitMultiset G x).map (simplexEval P)).sum =
      (s : ℝ)⁻¹ * ∑ i : Fin s, simplexEval P (x i) := by
  rw [card_orbitMultiset, sum_map_orbitMultiset_of_permInvariant G x _ (fun π _ y ↦ by
    rw [← simplexEval_rename_inv π P y, hP (π⁻¹ : Equiv.Perm (Fin d))])]
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hG_ne : (Nat.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  push_cast
  field_simp [hs_ne, hG_ne]


/-- For a transitive subgroup $G \le \mathcal{S}_d$ with $d \ge 1$, $d$ divides $|G|$. -/
theorem card_dvd_card_subgroup_of_isPretransitive {d : ℕ} (hd : 1 ≤ d)
    (G : Subgroup (Equiv.Perm (Fin d))) [MulAction.IsPretransitive G (Fin d)] :
    d ∣ Nat.card G := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (MulAction.orbit G (⟨0, hd⟩ : Fin d)) := Fintype.ofFinite _
  let i₀ : Fin d := ⟨0, hd⟩
  have hmul := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G i₀
  have horb : MulAction.orbit G i₀ = Set.univ := MulAction.orbit_eq_univ G i₀
  have hcard_orb : Fintype.card (MulAction.orbit G i₀) = d := by
    rw [← Nat.card_eq_fintype_card, horb, Nat.card_eq_fintype_card, Fintype.card_setUniv,
      Fintype.card_fin]
  rw [hcard_orb, ← Nat.card_eq_fintype_card (α := G)] at hmul
  exact ⟨Fintype.card (MulAction.stabilizer G i₀), hmul.symm⟩

/-- Orbit-stabilizer power-sum formula for a transitive subgroup $G \le \mathcal{S}_d$:
for $d \ge 1$ and $m \in \mathbb{N}$, $F_G(m\delta_{i_0}) = \frac{|G|}{d} p_m$. -/
theorem symmMonomial_single_of_isPretransitive {d : ℕ} (hd : 1 ≤ d)
    (G : Subgroup (Equiv.Perm (Fin d))) [MulAction.IsPretransitive G (Fin d)]
    (m : ℕ) (i₀ : Fin d) :
    symmMonomial G (fun j ↦ if j = i₀ then m else 0) =
      ((Nat.card G / d : ℕ) : ℝ) • MvPolynomial.psum (Fin d) ℝ m := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (MulAction.orbit G i₀) := Fintype.ofFinite _
  rw [symmMonomial_eq_sum_univ]
  have hterm (π : G) :
      (monomial (Finsupp.equivFunOnFinite.symm
        (permActExp π.1 (fun j ↦ if j = i₀ then m else 0))) (1 : ℝ)) =
      (X ((π.1⁻¹ : Equiv.Perm (Fin d)) i₀) : MvPolynomial (Fin d) ℝ) ^ m := by
    have hexp : Finsupp.equivFunOnFinite.symm
        (permActExp π.1 (fun j ↦ if j = i₀ then m else 0)) =
        Finsupp.single ((π.1⁻¹ : Equiv.Perm (Fin d)) i₀) m := by
      ext j
      simp only [Finsupp.single_apply]
      change (if π.1 j = i₀ then m else 0) = if π.1.symm i₀ = j then m else 0
      by_cases h : π.1 j = i₀
      · have h' : π.1.symm i₀ = j := by rw [← h, Equiv.symm_apply_apply]
        simp [h, h']
      · have h' : π.1.symm i₀ ≠ j := fun h1 ↦ h (by rw [← h1, Equiv.apply_symm_apply])
        simp [h, h']
    rw [hexp, X_pow_eq_monomial]
  simp_rw [hterm]
  rw [← Fintype.sum_equiv (Equiv.inv G)
    (fun π : G ↦ (X (π.1 i₀) : MvPolynomial (Fin d) ℝ) ^ m)
    (fun π : G ↦ (X ((π.1⁻¹ : Equiv.Perm (Fin d)) i₀) : MvPolynomial (Fin d) ℝ) ^ m)
    (fun _ ↦ rfl)]
  have hfib : (∑ π : G, (X (π.1 i₀) : MvPolynomial (Fin d) ℝ) ^ m) =
      ∑ j : Fin d, ∑ _π ∈ Finset.univ.filter (fun π : G ↦ π.1 i₀ = j),
        (X j : MvPolynomial (Fin d) ℝ) ^ m := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset G) (fun π : G ↦ π.1 i₀)
      (fun π ↦ (X (π.1 i₀) : MvPolynomial (Fin d) ℝ) ^ m)]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun π hπ ↦ ?_
    rw [(Finset.mem_filter.mp hπ).2]
  rw [hfib]
  have hcard_fib (j : Fin d) :
      (Finset.univ.filter (fun π : G ↦ π.1 i₀ = j)).card = Nat.card G / d := by
    have hmul := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G i₀
    have horb : MulAction.orbit G i₀ = Set.univ := MulAction.orbit_eq_univ G i₀
    have hcard_orb : Fintype.card (MulAction.orbit G i₀) = d := by
      rw [← Nat.card_eq_fintype_card, horb, Nat.card_eq_fintype_card, Fintype.card_setUniv,
        Fintype.card_fin]
    rw [hcard_orb, ← Nat.card_eq_fintype_card (α := G)] at hmul
    have hd_pos : 0 < d := by omega
    have hstab_eq : Fintype.card (MulAction.stabilizer G i₀) = Nat.card G / d := by
      rw [← hmul, mul_comm, Nat.mul_div_cancel _ hd_pos]
    obtain ⟨g_j, hg_j⟩ := MulAction.exists_smul_eq G i₀ j
    have hg_j' : g_j.1 i₀ = j := by simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg_j
    have hfilt_eq :
        (Finset.univ.filter (fun π : G ↦ π.1 i₀ = j)).card =
          Fintype.card (MulAction.stabilizer G i₀) := by
      have heq_card :
          (Finset.univ.filter (fun π : G ↦ π.1 i₀ = j)).card =
            (Finset.univ.filter (fun π : G ↦ π.1 i₀ = i₀)).card := by
        refine Finset.card_bij (fun π _ ↦ g_j⁻¹ * π) ?_ ?_ ?_
        · intro π hπ
          rw [Finset.mem_filter] at hπ ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          have h1 : π.1 i₀ = g_j.1 i₀ := hπ.2.trans hg_j'.symm
          rw [Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply, h1]
          exact g_j.1.symm_apply_apply i₀
        · intro π₁ _ π₂ _ h
          exact mul_left_cancel h
        · intro π hπ
          rw [Finset.mem_filter] at hπ
          refine ⟨g_j * π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [Subgroup.coe_mul, Equiv.Perm.mul_apply, hπ.2, hg_j']
          · simp [← mul_assoc]
      rw [heq_card, Fintype.card_subtype]
      congr 1
    exact hfilt_eq.trans hstab_eq
  simp_rw [Finset.sum_const, hcard_fib, nsmul_eq_mul, ← Finset.mul_sum]
  rw [MvPolynomial.psum, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  simp

end PaperLib.Quadrature

end
