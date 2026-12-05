module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.RingTheory.Polynomial.Vieta

/-!
# The Harris--Taylor Congruence Relation and Unramified Satake--Frobenius Matching

This module develops the algebraic core of the unramified local-global congruence relation for
general rank $n \ge 1$ following M. Harris and R. Taylor, *The Geometry and Cohomology of Some
Simple Shimura Varieties*, Annals of Mathematics Studies 151 (Princeton University Press, 2001),
Chapter V, Theorem V.4.1 and Corollary V.4.5, generalizing the rank-$2$ Eichler--Shimura relation
and the rank-$3$ Blasius--Rogawski congruence relation.

On a $\pi_f$-isotypic étale cohomology space at an unramified prime $v$ of residue cardinality
$q_v = q_{1/2}^2$, the normalized spherical Hecke operator $T_{v,k}$ ($0 \le k \le n$) acts by
$\lambda_k = q_{1/2}^{k(n-k)} e_k(\alpha_1, \dots, \alpha_n)$. Combining $k(n-k)$ with the
triangular Tate-twist exponent $k(k-1)$ via $k(k-1) + k(n-k) = k(n-1)$ ($0 \le k \le n$) identifies
$\sum_{k=0}^{n} (-1)^k q_{1/2}^{k(k-1)} \lambda_k F^{n-k}$ with $P_{\mathrm{Sat},v}(F)$, where
$P_{\mathrm{Sat},v}(X) = \prod_{i=1}^{n} (X - q_{1/2}^{n-1} \alpha_i)$.

## Main declarations

* Satake--Hecke normalization and polynomial: `esymm_map_mul`, `satakeHeckeEig`,
  `congruenceSatakePoly`.
* Harris--Taylor congruence operator and Satake factorization: `congruencePoly`, `congruenceOp`,
  `tateTwist_exponent_identity`, `congruenceOp_eq_aeval_congruenceSatakePoly`,
  `congruenceOp_eq_listProd`, `congruenceOp_eq_prod`, `congruenceOp_two`, `congruenceOp_three`.
* Congruence predicate, Cayley--Hamilton converse, and spectral inclusion:
  `SatisfiesCongruence`, `satisfiesCongruence_of_charpoly_eq`,
  `congruenceOp_eq_zero_of_charpoly_eq`, `satisfiesCongruence_linEnd_of_charpoly_eq`,
  `satisfiesCongruence_diagonal`, `satisfiesCongruence_scalar_of_index`,
  `minpoly_dvd_congruenceSatakePoly`, `eigenvalue_mem_twistedSatake_of_satisfiesCongruence`,
  `matrix_eigenvalue_mem_twistedSatake_of_satisfiesCongruence`.
* Exact characteristic-polynomial matching criteria:
  `minpoly_eq_congruenceSatakePoly_of_degree_eq`,
  `charpoly_eq_of_satisfiesCongruence_of_minpoly_degree`,
  `charpoly_eq_of_injective_of_eigenvalues`, `charpoly_eq_of_units_conj_diagonal`,
  `charpoly_eq_of_eigenbasis`, `linEnd_charpoly_eq_of_eigenbasis`,
  `charpoly_eq_of_satisfiesCongruence_of_trace_two`.
* Concrete witnesses and sharpness results: `frobWitness2`, `frobWitness3`,
  `naiveLinearCongruenceOp`, `naiveLinearCongruenceOp_eq_congruenceOp_of_le_two`,
  `naiveLinearCongruenceOp_three_sub_congruenceOp`, `tateTwist_exponent_rankThree_sharpness`,
  `multiplicity_without_trace_sharpness`.
-/
@[expose] public section
open Finset Matrix Module Polynomial
namespace ShimuraVarieties.CongruenceRelation

/-! ### Section 1: Elementary Symmetric Scaling and Twisted Satake Polynomials -/

section SatakePolynomial
variable {L : Type*} [CommRing L]
/-- Homogeneous degree-$k$ scaling of multiset elementary symmetric polynomials: scaling every
entry of $s$ by $c \in L$ scales $e_k(s)$ by $c^k$. -/
theorem esymm_map_mul (s : Multiset L) (c : L) (k : ℕ) :
    (s.map (fun x => c * x)).esymm k = c ^ k * s.esymm k := by
  rw [Multiset.esymm, Multiset.esymm, ← Multiset.sum_map_mul_left,
    Multiset.powersetCard_map, Multiset.map_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl ?_)
  intro t ht
  have hcard : Multiset.card t = k := (Multiset.mem_powersetCard.mp ht).2
  dsimp only [Function.comp_apply]
  have hprod :
      (t.map (fun x => c * x)).prod =
        (t.map (Function.const L c)).prod * (t.map (fun x => x)).prod := by
    rw [← Multiset.prod_map_mul]
    rfl
  rw [hprod, Multiset.map_const, Multiset.prod_replicate, hcard, Multiset.map_id']

/-- The $0$-th elementary symmetric polynomial of a tuple `α : Fin n → L` is `1`. -/
theorem esymm_ofFn_zero {n : ℕ} (α : Fin n → L) :
    ((List.ofFn α : Multiset L)).esymm 0 = 1 := Multiset.esymm_zero (List.ofFn α : Multiset L)

/-- The top ($n$-th) elementary symmetric polynomial of `α : Fin n → L` equals `∏ i, α i`. -/
theorem esymm_ofFn_self {n : ℕ} (α : Fin n → L) :
    ((List.ofFn α : Multiset L)).esymm n = ∏ i : Fin n, α i := by
  have hcard : Multiset.card (List.ofFn α : Multiset L) = n := by simp
  have hes :
      ((List.ofFn α : Multiset L)).esymm (Multiset.card (List.ofFn α : Multiset L)) =
        (List.ofFn α : Multiset L).prod := by
    rw [Multiset.esymm, Multiset.powersetCard_self, Multiset.map_singleton, Multiset.sum_singleton]
  rw [hcard, Multiset.prod_coe, List.prod_ofFn] at hes
  exact hes

/-- Elementary symmetric polynomials of `α : Fin n → L` vanish in degree strictly above `n`. -/
theorem esymm_ofFn_eq_zero_of_lt {n k : ℕ} (hk : n < k) (α : Fin n → L) :
    ((List.ofFn α : Multiset L)).esymm k = 0 := by
  rw [Multiset.esymm]
  have hlt : Multiset.card (List.ofFn α : Multiset L) < k := by simpa using hk
  rw [Multiset.powersetCard_eq_empty k hlt]
  simp

/-- Second elementary symmetric polynomial of a $3$-tuple `α : Fin 3 → L`: $e_2(\alpha_0,
\alpha_1, \alpha_2) = \alpha_0 \alpha_1 + \alpha_0 \alpha_2 + \alpha_1 \alpha_2$. -/
theorem esymm_ofFn_three_two (α : Fin 3 → L) :
    ((List.ofFn α : Multiset L)).esymm 2 = α 0 * α 1 + α 0 * α 2 + α 1 * α 2 := by
  have hcoeff := Multiset.prod_X_add_C_coeff (List.ofFn α : Multiset L) (k := 1) (by simp)
  have hcard : Multiset.card (List.ofFn α : Multiset L) - 1 = 2 := by simp
  rw [hcard] at hcoeff
  rw [← hcoeff]
  have hprod :
      ((List.ofFn α : Multiset L).map (fun r => X + C r)).prod =
        (X + C (α 0)) * (X + C (α 1)) * (X + C (α 2)) := by
    rw [Multiset.map_coe, List.map_ofFn, Multiset.prod_coe, List.prod_ofFn, Fin.prod_univ_three]
    rfl
  rw [hprod]
  have hexp :
      (X + C (α 0)) * (X + C (α 1)) * (X + C (α 2)) = X ^ 3 + C (α 0 + α 1 + α 2) * X ^ 2 +
          C (α 0 * α 1 + α 0 * α 2 + α 1 * α 2) * X + C (α 0 * α 1 * α 2) := by
    simp only [map_add, map_mul]
    ring
  rw [hexp]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

/-- Normalized spherical Hecke eigenvalue $\lambda_k = q_{1/2}^{k(n-k)} e_k(\alpha)$ associated
to half-norm `qHalf` ($q_{1/2} = q_v^{1/2}$) and Satake parameters `α : Fin n → L`. -/
def satakeHeckeEig {n : ℕ} (qHalf : L) (α : Fin n → L) (k : ℕ) : L :=
  qHalf ^ (k * (n - k)) * ((List.ofFn α : Multiset L)).esymm k

/-- Explicit formula for `satakeHeckeEig`. -/
theorem satakeHeckeEig_def {n : ℕ} (qHalf : L) (α : Fin n → L) (k : ℕ) :
    satakeHeckeEig qHalf α k = qHalf ^ (k * (n - k)) * ((List.ofFn α : Multiset L)).esymm k :=
  rfl

/-- At degree $k = 0$, the normalized spherical Hecke eigenvalue is `1`. -/
@[simp] theorem satakeHeckeEig_zero {n : ℕ} (qHalf : L) (α : Fin n → L) :
    satakeHeckeEig qHalf α 0 = 1 := by simp [satakeHeckeEig]

/-- For $k > n$, the normalized spherical Hecke eigenvalue vanishes. -/
@[simp]
theorem satakeHeckeEig_eq_zero_of_lt {n k : ℕ} (hk : n < k) (qHalf : L) (α : Fin n → L) :
    satakeHeckeEig qHalf α k = 0 := by
  rw [satakeHeckeEig, esymm_ofFn_eq_zero_of_lt hk, mul_zero]

/-- At top degree $k = n$, `satakeHeckeEig qHalf α n` equals the central product `∏ i, α i`. -/
theorem satakeHeckeEig_self {n : ℕ} (qHalf : L) (α : Fin n → L) :
    satakeHeckeEig qHalf α n = ∏ i : Fin n, α i := by
  rw [satakeHeckeEig, Nat.sub_self, mul_zero, pow_zero, one_mul, esymm_ofFn_self]

/-- At degree $k = 1$, `satakeHeckeEig qHalf α 1 = qHalf ^ (n - 1) * ∑ i, α i`. -/
theorem satakeHeckeEig_one {n : ℕ} (qHalf : L) (α : Fin n → L) :
    satakeHeckeEig qHalf α 1 = qHalf ^ (n - 1) * ∑ i : Fin n, α i := by
  rw [satakeHeckeEig, one_mul]
  congr 1
  rw [Multiset.esymm, Multiset.powersetCard_one, Multiset.map_map]
  have hfun : (Multiset.prod ∘ fun a : L => ({a} : Multiset L)) = id := by
    funext a
    simp
  rw [hfun, Multiset.map_id, Multiset.sum_coe, List.sum_ofFn]

/-- Ring homomorphisms commute with `satakeHeckeEig`. -/
theorem map_satakeHeckeEig {R : Type*} [CommRing R] {n : ℕ} (f : L →+* R) (qHalf : L)
    (α : Fin n → L) (k : ℕ) :
    f (satakeHeckeEig qHalf α k) = satakeHeckeEig (f qHalf) (f ∘ α) k := by
  rw [satakeHeckeEig, satakeHeckeEig, map_mul, map_pow]
  congr 1
  have hmap : (List.ofFn (f ∘ α) : Multiset R) = (List.ofFn α : Multiset L).map f := by
    rw [Multiset.map_coe, List.map_ofFn]
  rw [hmap, Multiset.esymm, Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map,
    map_multiset_sum, Multiset.map_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl ?_)
  intro t _
  simp [map_multiset_prod]

/-- Weyl-group ($S_n$) permutation invariance of `satakeHeckeEig`. -/
theorem satakeHeckeEig_comp_equiv {n : ℕ} (qHalf : L) (α : Fin n → L)
    (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    satakeHeckeEig qHalf (α ∘ σ) k = satakeHeckeEig qHalf α k := by
  rw [satakeHeckeEig, satakeHeckeEig]
  congr 1
  rw [← Fin.univ_val_map, ← Fin.univ_val_map]
  have huniv : Finset.univ.map σ.toEmbedding = (Finset.univ : Finset (Fin n)) := by
    ext i
    simp
  have hval : Finset.univ.val.map (α ∘ σ) = (Finset.univ.map σ.toEmbedding).val.map α := by
    rw [Finset.map_val, Multiset.map_map]
    rfl
  rw [hval, huniv]

/-- The twisted Satake polynomial $P_{\mathrm{Sat},v}(X) = \prod_i (X - q_{1/2}^{n-1}\alpha_i)$
encoding the weight-$(n-1)$ geometric Frobenius eigenvalues for Satake parameters `α`. -/
noncomputable def congruenceSatakePoly {n : ℕ} (qHalf : L) (α : Fin n → L) : Polynomial L :=
  ∏ i : Fin n, (X - C (qHalf ^ (n - 1) * α i))

/-- Explicit product unfolding of `congruenceSatakePoly`. -/
theorem congruenceSatakePoly_def {n : ℕ} (qHalf : L) (α : Fin n → L) :
    congruenceSatakePoly qHalf α = ∏ i : Fin n, (X - C (qHalf ^ (n - 1) * α i)) := rfl

/-- In rank $n = 0$, `congruenceSatakePoly` is `1`. -/
@[simp] theorem congruenceSatakePoly_zero (qHalf : L) (α : Fin 0 → L) :
    congruenceSatakePoly qHalf α = 1 := by simp [congruenceSatakePoly]

/-- Pointwise evaluation of `congruenceSatakePoly` in `L`. -/
@[simp] theorem eval_congruenceSatakePoly {n : ℕ} (qHalf : L) (α : Fin n → L) (x : L) :
    (congruenceSatakePoly qHalf α).eval x = ∏ i : Fin n, (x - qHalf ^ (n - 1) * α i) := by
  simp [congruenceSatakePoly, eval_prod]

/-- Base change of `congruenceSatakePoly` along any ring homomorphism `f : L →+* R`. -/
@[simp]
theorem map_congruenceSatakePoly {R : Type*} [CommRing R] {n : ℕ} (f : L →+* R) (qHalf : L)
    (α : Fin n → L) :
    (congruenceSatakePoly qHalf α).map f = congruenceSatakePoly (f qHalf) (f ∘ α) := by
  simp [congruenceSatakePoly, Polynomial.map_prod]

/-- `congruenceSatakePoly` is monic for every rank $n$. -/
theorem congruenceSatakePoly_monic {n : ℕ} (qHalf : L) (α : Fin n → L) :
    (congruenceSatakePoly qHalf α).Monic := by
  apply monic_prod_of_monic
  intro i _
  exact monic_X_sub_C (qHalf ^ (n - 1) * α i)

/-- Over a nontrivial commutative ring, `congruenceSatakePoly qHalf α` has `natDegree = n`. -/
theorem congruenceSatakePoly_natDegree [Nontrivial L] {n : ℕ} (qHalf : L) (α : Fin n → L) :
    (congruenceSatakePoly qHalf α).natDegree = n := by
  rw [congruenceSatakePoly, natDegree_prod_of_monic]
  · have hdeg : ∀ i : Fin n, (X - C (qHalf ^ (n - 1) * α i)).natDegree = 1 :=
      fun i => Polynomial.natDegree_X_sub_C (qHalf ^ (n - 1) * α i)
    simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  · intro i _
    exact monic_X_sub_C (qHalf ^ (n - 1) * α i)

/-- Over a nontrivial commutative ring, `congruenceSatakePoly qHalf α` has `degree = n`. -/
theorem congruenceSatakePoly_degree [Nontrivial L] {n : ℕ} (qHalf : L) (α : Fin n → L) :
    (congruenceSatakePoly qHalf α).degree = n := by
  rw [Polynomial.degree_eq_natDegree (congruenceSatakePoly_monic qHalf α).ne_zero,
    congruenceSatakePoly_natDegree]

/-- Over a nontrivial commutative ring, `congruenceSatakePoly qHalf α` is nonzero. -/
theorem congruenceSatakePoly_ne_zero [Nontrivial L] {n : ℕ} (qHalf : L) (α : Fin n → L) :
    congruenceSatakePoly qHalf α ≠ 0 := (congruenceSatakePoly_monic qHalf α).ne_zero

/-- Weyl-group ($S_n$) permutation invariance of `congruenceSatakePoly`. -/
theorem congruenceSatakePoly_comp_equiv {n : ℕ} (qHalf : L) (α : Fin n → L)
    (σ : Equiv.Perm (Fin n)) :
    congruenceSatakePoly qHalf (α ∘ σ) = congruenceSatakePoly qHalf α := by
  rw [congruenceSatakePoly, congruenceSatakePoly]
  exact Equiv.prod_comp σ (fun i => X - C (qHalf ^ (n - 1) * α i))

/-- Rank-$1$ formula for `congruenceSatakePoly`: $P_{\mathrm{Sat},v}(X) = X - \alpha_0$. -/
theorem congruenceSatakePoly_one (qHalf : L) (α : Fin 1 → L) :
    congruenceSatakePoly qHalf α = X - C (α 0) := by simp [congruenceSatakePoly]

/-- Rank-$2$ formula: $P_{\mathrm{Sat},v}(X) = (X - q_{1/2}\alpha_0)(X - q_{1/2}\alpha_1)$. -/
theorem congruenceSatakePoly_two (qHalf : L) (α : Fin 2 → L) :
    congruenceSatakePoly qHalf α = (X - C (qHalf * α 0)) * (X - C (qHalf * α 1)) := by
  simp [congruenceSatakePoly, Fin.prod_univ_two]

/-- Rank-$3$ formula: $P_{\mathrm{Sat},v}(X) = \prod_{i=0}^{2} (X - q_{1/2}^2\alpha_i)$. -/
theorem congruenceSatakePoly_three (qHalf : L) (α : Fin 3 → L) : congruenceSatakePoly qHalf α =
      (X - C (qHalf ^ 2 * α 0)) * (X - C (qHalf ^ 2 * α 1)) * (X - C (qHalf ^ 2 * α 2)) := by
  simp [congruenceSatakePoly, Fin.prod_univ_three]
end SatakePolynomial

/-! ### Section 2: The Harris--Taylor Congruence Operator and Satake Factorization -/

section CongruenceOperator
variable {L A : Type*} [CommRing L] [Ring A] [Algebra L A]
/-- Abstract Harris--Taylor congruence polynomial $P_{n,q_{1/2},\lambda}(X) = \sum_{k=0}^{n}
(-1)^k q_{1/2}^{k(k-1)} \lambda_k X^{n-k}$. -/
noncomputable def congruencePoly (n : ℕ) (qHalf : L) (heckeEig : ℕ → L) : Polynomial L :=
  ∑ k ∈ Finset.range (n + 1),
    C ((-1 : L) ^ k * qHalf ^ (k * (k - 1)) * heckeEig k) * X ^ (n - k)

/-- Explicit sum formula for `congruencePoly`. -/
theorem congruencePoly_def (n : ℕ) (qHalf : L) (heckeEig : ℕ → L) :
    congruencePoly n qHalf heckeEig = ∑ k ∈ Finset.range (n + 1),
        C ((-1 : L) ^ k * qHalf ^ (k * (k - 1)) * heckeEig k) * X ^ (n - k) := rfl

/-- Rank-$0$ specialization of `congruencePoly`. -/
@[simp] theorem congruencePoly_zero (qHalf : L) (heckeEig : ℕ → L) :
    congruencePoly 0 qHalf heckeEig = C (heckeEig 0) := by simp [congruencePoly]

/-- Rank-$1$ specialization of `congruencePoly`. -/
@[simp] theorem congruencePoly_one (qHalf : L) (heckeEig : ℕ → L) :
    congruencePoly 1 qHalf heckeEig = C (heckeEig 0) * X - C (heckeEig 1) := by
  rw [congruencePoly, Finset.sum_range_succ, Finset.sum_range_one]
  simp [sub_eq_add_neg]

/-- The Eichler--Shimura--Blasius--Rogawski--Harris--Taylor congruence operator on an
$L$-algebra `A` (`∑ k ∈ range (n + 1), ((-1)^k * qHalf^(k*(k-1)) * heckeEig k) • F^(n-k)`). -/
def congruenceOp (n : ℕ) (qHalf : L) (heckeEig : ℕ → L) (F : A) : A :=
  ∑ k ∈ Finset.range (n + 1), ((-1 : L) ^ k * qHalf ^ (k * (k - 1)) * heckeEig k) • F ^ (n - k)

/-- Explicit sum formula for `congruenceOp`. -/
theorem congruenceOp_def (n : ℕ) (qHalf : L) (heckeEig : ℕ → L) (F : A) :
    congruenceOp n qHalf heckeEig F = ∑ k ∈ Finset.range (n + 1),
        ((-1 : L) ^ k * qHalf ^ (k * (k - 1)) * heckeEig k) • F ^ (n - k) := rfl

/-- Rank-$0$ specialization of `congruenceOp`. -/
@[simp] theorem congruenceOp_zero (qHalf : L) (heckeEig : ℕ → L) (F : A) :
    congruenceOp 0 qHalf heckeEig F = heckeEig 0 • 1 := by simp [congruenceOp]

/-- Rank-$1$ specialization of `congruenceOp`. -/
@[simp] theorem congruenceOp_one (qHalf : L) (heckeEig : ℕ → L) (F : A) :
    congruenceOp 1 qHalf heckeEig F = heckeEig 0 • F - heckeEig 1 • 1 := by
  rw [congruenceOp, Finset.sum_range_succ, Finset.sum_range_one]
  simp [sub_eq_add_neg]

/-- Evaluating `congruencePoly n qHalf heckeEig` at `F : A` yields `congruenceOp`. -/
@[simp] theorem aeval_congruencePoly (n : ℕ) (qHalf : L) (heckeEig : ℕ → L) (F : A) :
    Polynomial.aeval F (congruencePoly n qHalf heckeEig) = congruenceOp n qHalf heckeEig F := by
  rw [congruencePoly, congruenceOp, map_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def]

/-- Any $L$-algebra homomorphism intertwines `congruenceOp`. -/
@[simp] theorem map_congruenceOp {B : Type*} [Ring B] [Algebra L B] (φ : A →ₐ[L] B) (n : ℕ)
    (qHalf : L) (heckeEig : ℕ → L) (F : A) :
    φ (congruenceOp n qHalf heckeEig F) = congruenceOp n qHalf heckeEig (φ F) := by
  rw [← aeval_congruencePoly, ← aeval_congruencePoly, aeval_algHom_apply]

/-- Conjugation equivariance of `congruenceOp` by any unit `u : Aˣ`. -/
theorem congruenceOp_units_conj (u : Aˣ) (n : ℕ) (qHalf : L) (heckeEig : ℕ → L) (F : A) :
    congruenceOp n qHalf heckeEig ((u : A) * F * ↑u⁻¹) =
      (u : A) * congruenceOp n qHalf heckeEig F * ↑u⁻¹ := by
  let conjAlg : A →ₐ[L] A :=
    { toFun := fun x => (u : A) * x * ↑u⁻¹
      map_one' := by simp
      map_mul' := fun x y => by
        calc
          (u : A) * (x * y) * ↑u⁻¹ = (u : A) * x * (↑u⁻¹ * (u : A)) * y * ↑u⁻¹ := by
            simp [mul_assoc]
          _ = ((u : A) * x * ↑u⁻¹) * ((u : A) * y * ↑u⁻¹) := by
            simp [mul_assoc]
      map_zero' := by simp
      map_add' := fun x y => by simp [mul_add, add_mul]
      commutes' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc, u.mul_inv] }
  exact (map_congruenceOp conjAlg n qHalf heckeEig F).symm

/-- Exact natural-number exponent identity $k(k-1) + k(n-k) = k(n-1)$ for all $0 \le k \le n$.
-/
theorem tateTwist_exponent_identity {n k : ℕ} (hk : k ≤ n) :
    k * (k - 1) + k * (n - k) = k * (n - 1) := by
  cases k with
  | zero => simp
  | succ m =>
    rw [← mul_add]
    congr 1
    omega

/-- **Polynomial Satake Factorization Identity**: when `heckeEig k` agrees with
$q_{1/2}^{k(n-k)} e_k(\alpha)$ for every $0 \le k \le n$, `congruencePoly n qHalf heckeEig`
equals `congruenceSatakePoly qHalf α`. -/
theorem congruencePoly_eq_congruenceSatakePoly {n : ℕ} (qHalf : L) (α : Fin n → L)
    (heckeEig : ℕ → L) (hEig : ∀ k, k ≤ n →
      heckeEig k = qHalf ^ (k * (n - k)) * ((List.ofFn α : Multiset L)).esymm k) :
    congruencePoly n qHalf heckeEig = congruenceSatakePoly qHalf α := by
  let s : Multiset L := (List.ofFn α : Multiset L).map (fun a => qHalf ^ (n - 1) * a)
  have hs_card : Multiset.card s = n := by simp [s]
  have hs_prod : (s.map (fun t => X - C t)).prod = congruenceSatakePoly qHalf α := by
    simp only [s, Multiset.map_map, Function.comp_def, congruenceSatakePoly]
    rw [← Fin.univ_val_map, Multiset.map_map]
    rfl
  rw [← hs_prod, Multiset.prod_X_sub_X_eq_sum_esymm, hs_card, congruencePoly]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [hEig k hkn]
  have hesymm : s.esymm k = (qHalf ^ (n - 1)) ^ k * ((List.ofFn α : Multiset L)).esymm k :=
    esymm_map_mul (List.ofFn α : Multiset L) (qHalf ^ (n - 1)) k
  rw [hesymm, ← pow_mul, Nat.mul_comm (n - 1) k, ← tateTwist_exponent_identity hkn, pow_add]
  simp only [map_mul, map_pow, map_neg, map_one]
  ring

/-- Specializing `congruencePoly` to `satakeHeckeEig qHalf α` recovers `congruenceSatakePoly`.
-/
@[simp] theorem congruencePoly_satakeHeckeEig {n : ℕ} (qHalf : L) (α : Fin n → L) :
    congruencePoly n qHalf (satakeHeckeEig qHalf α) = congruenceSatakePoly qHalf α := by
  apply congruencePoly_eq_congruenceSatakePoly
  intro k _
  rfl

/-- **Operator-to-Satake Factorization Identity** (Harris--Taylor Ch. V, Theorem V.4.1): when
`heckeEig k = qHalf ^ (k * (n - k)) * e_k(α)` for all `0 ≤ k ≤ n`, `congruenceOp n qHalf
heckeEig F = Polynomial.aeval F (congruenceSatakePoly qHalf α)`. -/
theorem congruenceOp_eq_aeval_congruenceSatakePoly {n : ℕ} (qHalf : L) (α : Fin n → L)
    (heckeEig : ℕ → L) (F : A) (hEig : ∀ k, k ≤ n →
      heckeEig k = qHalf ^ (k * (n - k)) * ((List.ofFn α : Multiset L)).esymm k) :
    congruenceOp n qHalf heckeEig F = Polynomial.aeval F (congruenceSatakePoly qHalf α) := by
  rw [← aeval_congruencePoly, congruencePoly_eq_congruenceSatakePoly qHalf α heckeEig hEig]

/-- Specialization of the Operator-to-Satake identity to `satakeHeckeEig qHalf α`. -/
theorem congruenceOp_satakeHeckeEig {n : ℕ} (qHalf : L) (α : Fin n → L) (F : A) :
    congruenceOp n qHalf (satakeHeckeEig qHalf α) F =
      Polynomial.aeval F (congruenceSatakePoly qHalf α) := by
  rw [← aeval_congruencePoly, congruencePoly_satakeHeckeEig]

/-- Any two linear shifts `F - a • 1` and `F - b • 1` commute inside `A` via the commutative
polynomial ring image `Polynomial.aeval F`. -/
theorem commute_sub_smul_one (F : A) (a b : L) :
    Commute (F - a • (1 : A)) (F - b • (1 : A)) := by
  have ha : F - a • (1 : A) = Polynomial.aeval F (X - C a) := by simp [Algebra.smul_def]
  have hb : F - b • (1 : A) = Polynomial.aeval F (X - C b) := by simp [Algebra.smul_def]
  rw [ha, hb, Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]

/-- Evaluating `congruenceSatakePoly qHalf α` at `F : A` in any $L$-algebra factors as the
ordered list product of linear shifts `F - (qHalf ^ (n - 1) * α i) • 1`. -/
theorem aeval_congruenceSatakePoly_eq_listProd {n : ℕ} (qHalf : L) (α : Fin n → L) (F : A) :
    Polynomial.aeval F (congruenceSatakePoly qHalf α) =
      (List.ofFn fun i : Fin n => F - (qHalf ^ (n - 1) * α i) • (1 : A)).prod := by
  have hpoly :
      congruenceSatakePoly qHalf α =
        (List.ofFn fun i : Fin n => (X - C (qHalf ^ (n - 1) * α i) : Polynomial L)).prod := by
    rw [congruenceSatakePoly, List.prod_ofFn]
  rw [hpoly, map_list_prod, List.map_ofFn]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  simp [Algebra.smul_def]

/-- Linear-factor list product expansion of `congruenceOp` in any (possibly noncommutative)
$L$-algebra `A`. -/
theorem congruenceOp_eq_listProd {n : ℕ} (qHalf : L) (α : Fin n → L) (heckeEig : ℕ → L) (F : A)
    (hEig : ∀ k, k ≤ n →
      heckeEig k = qHalf ^ (k * (n - k)) * ((List.ofFn α : Multiset L)).esymm k) :
    congruenceOp n qHalf heckeEig F =
      (List.ofFn fun i : Fin n => F - (qHalf ^ (n - 1) * α i) • (1 : A)).prod := by
  rw [congruenceOp_eq_aeval_congruenceSatakePoly qHalf α heckeEig F hEig,
    aeval_congruenceSatakePoly_eq_listProd]

/-- Permutation invariance of the linear-factor product of `congruenceOp` in any $L$-algebra
`A`. -/
theorem congruenceOp_eq_listProd_perm {n : ℕ} (qHalf : L) (α : Fin n → L) (heckeEig : ℕ → L)
    (F : A) (σ : Equiv.Perm (Fin n)) (hEig : ∀ k, k ≤ n →
      heckeEig k = qHalf ^ (k * (n - k)) * ((List.ofFn α : Multiset L)).esymm k) :
    congruenceOp n qHalf heckeEig F =
      (List.ofFn fun i : Fin n => F - (qHalf ^ (n - 1) * α (σ i)) • (1 : A)).prod := by
  rw [congruenceOp_eq_aeval_congruenceSatakePoly qHalf α heckeEig F hEig,
    ← congruenceSatakePoly_comp_equiv qHalf α σ, aeval_congruenceSatakePoly_eq_listProd]
  rfl

/-- Over a commutative $L$-algebra `R`, `aeval x (congruenceSatakePoly qHalf α)` equals `∏ i :
Fin n, (x - (qHalf ^ (n - 1) * α i) • 1)`. -/
@[simp] theorem aeval_congruenceSatakePoly_comm {R : Type*} [CommRing R] [Algebra L R] {n : ℕ}
    (qHalf : L) (α : Fin n → L) (x : R) : Polynomial.aeval x (congruenceSatakePoly qHalf α) =
      ∏ i : Fin n, (x - (qHalf ^ (n - 1) * α i) • (1 : R)) := by
  rw [congruenceSatakePoly, map_prod]
  refine Finset.prod_congr rfl ?_
  intro i _
  simp [Algebra.smul_def]

/-- Over a commutative $L$-algebra `R`, `congruenceOp` equals the `Finset` product `∏ i : Fin
n, (x - (qHalf ^ (n - 1) * α i) • 1)`. -/
theorem congruenceOp_eq_prod {R : Type*} [CommRing R] [Algebra L R] {n : ℕ} (qHalf : L)
    (α : Fin n → L) (heckeEig : ℕ → L) (x : R) (hEig : ∀ k, k ≤ n →
      heckeEig k = qHalf ^ (k * (n - k)) * ((List.ofFn α : Multiset L)).esymm k) :
    congruenceOp n qHalf heckeEig x = ∏ i : Fin n, (x - (qHalf ^ (n - 1) * α i) • (1 : R)) := by
  rw [congruenceOp_eq_aeval_congruenceSatakePoly qHalf α heckeEig x hEig,
    aeval_congruenceSatakePoly_comm]

/-- Raw rank-$2$ expansion of `congruenceOp` for arbitrary `heckeEig : ℕ → L`. -/
theorem congruenceOp_two_raw (qHalf : L) (heckeEig : ℕ → L) (F : A) :
    congruenceOp 2 qHalf heckeEig F =
      heckeEig 0 • F ^ 2 - heckeEig 1 • F + (qHalf ^ 2 * heckeEig 2) • 1 := by
  rw [congruenceOp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [sub_eq_add_neg, add_assoc]

/-- **Rank $n = 2$ (Classical Eichler--Shimura Relation)**: when `heckeEig 0 = 1`,
`congruenceOp 2 qHalf heckeEig F = F ^ 2 - heckeEig 1 • F + (qHalf ^ 2 * heckeEig 2) • 1`. -/
theorem congruenceOp_two (qHalf : L) (heckeEig : ℕ → L) (F : A) (h0 : heckeEig 0 = 1) :
    congruenceOp 2 qHalf heckeEig F =
      F ^ 2 - heckeEig 1 • F + (qHalf ^ 2 * heckeEig 2) • 1 := by
  rw [congruenceOp_two_raw, h0, one_smul]

/-- Rank-$2$ Satake factorization of `congruenceOp` in any $L$-algebra `A`. -/
theorem congruenceOp_two_satake_mul (qHalf : L) (α : Fin 2 → L) (F : A) :
    congruenceOp 2 qHalf (satakeHeckeEig qHalf α) F =
      (F - (qHalf * α 0) • (1 : A)) * (F - (qHalf * α 1) • (1 : A)) := by
  rw [congruenceOp_satakeHeckeEig, congruenceSatakePoly_two, map_mul]
  simp [Algebra.smul_def]

/-- Raw rank-$3$ expansion of `congruenceOp` for arbitrary `heckeEig : ℕ → L`. -/
theorem congruenceOp_three_raw (qHalf : L) (heckeEig : ℕ → L) (F : A) :
    congruenceOp 3 qHalf heckeEig F =
      heckeEig 0 • F ^ 3 - heckeEig 1 • F ^ 2 + (qHalf ^ 2 * heckeEig 2) • F -
        (qHalf ^ 6 * heckeEig 3) • 1 := by
  rw [congruenceOp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  have h3 : (-1 : L) ^ 3 = -1 := by ring
  simp [h3, sub_eq_add_neg, add_assoc]

/-- **Rank $n = 3$ (Cubic Blasius--Rogawski / Harris--Taylor Congruence Operator)**: when
`heckeEig 0 = 1`, `congruenceOp 3 qHalf heckeEig F` expands to `F ^ 3 - heckeEig 1 • F ^ 2 +
(qHalf ^ 2 * heckeEig 2) • F - (qHalf ^ 6 * heckeEig 3) • 1`. -/
theorem congruenceOp_three (qHalf : L) (heckeEig : ℕ → L) (F : A) (h0 : heckeEig 0 = 1) :
    congruenceOp 3 qHalf heckeEig F =
      F ^ 3 - heckeEig 1 • F ^ 2 + (qHalf ^ 2 * heckeEig 2) • F -
        (qHalf ^ 6 * heckeEig 3) • 1 := by rw [congruenceOp_three_raw, h0, one_smul]

/-- Rank-$3$ Satake factorization of `congruenceOp` in any $L$-algebra `A`. -/
theorem congruenceOp_three_satake_mul (qHalf : L) (α : Fin 3 → L) (F : A) :
    congruenceOp 3 qHalf (satakeHeckeEig qHalf α) F =
      (F - (qHalf ^ 2 * α 0) • (1 : A)) * (F - (qHalf ^ 2 * α 1) • (1 : A)) *
        (F - (qHalf ^ 2 * α 2) • (1 : A)) := by
  rw [congruenceOp_satakeHeckeEig, congruenceSatakePoly_three, map_mul, map_mul]
  simp [Algebra.smul_def]
end CongruenceOperator

/-! ### Section 3: Congruence Vanishing, Cayley--Hamilton Converse, and Spectral Inclusion -/

section CayleyHamiltonAndProducers
variable {L A : Type*} [CommRing L] [Ring A] [Algebra L A]
/-- Predicate asserting that `F : A` satisfies the unramified Harris--Taylor congruence
relation `Polynomial.aeval F (congruenceSatakePoly qHalf α) = 0`. -/
def SatisfiesCongruence {n : ℕ} (qHalf : L) (α : Fin n → L) (F : A) : Prop :=
  Polynomial.aeval F (congruenceSatakePoly qHalf α) = 0

/-- Explicit polynomial-evaluation characterization of `SatisfiesCongruence`. -/
theorem satisfiesCongruence_def {n : ℕ} (qHalf : L) (α : Fin n → L) (F : A) :
    SatisfiesCongruence qHalf α F ↔ Polynomial.aeval F (congruenceSatakePoly qHalf α) = 0 :=
  Iff.rfl

/-- In rank $n = 0$, `SatisfiesCongruence` holds iff `(1 : A) = 0`. -/
@[simp] theorem satisfiesCongruence_zero_iff (qHalf : L) (α : Fin 0 → L) (F : A) :
    SatisfiesCongruence qHalf α F ↔ (1 : A) = 0 := by simp [SatisfiesCongruence]

/-- Equivalence between `SatisfiesCongruence qHalf α F` and `congruenceOp n qHalf
(satakeHeckeEig qHalf α) F = 0`. -/
theorem satisfiesCongruence_iff_congruenceOp_eq_zero {n : ℕ} (qHalf : L) (α : Fin n → L) (F : A) :
    SatisfiesCongruence qHalf α F ↔ congruenceOp n qHalf (satakeHeckeEig qHalf α) F = 0 := by
  rw [SatisfiesCongruence, congruenceOp_satakeHeckeEig]

/-- Invariance of `SatisfiesCongruence` under any $L$-algebra equivalence `e : A ≃ₐ[L] B`. -/
@[simp] theorem satisfiesCongruence_algEquiv_iff {B : Type*} [Ring B] [Algebra L B] {n : ℕ}
    (e : A ≃ₐ[L] B) (qHalf : L) (α : Fin n → L) (F : A) :
    SatisfiesCongruence qHalf α (e F) ↔ SatisfiesCongruence qHalf α F := by
  rw [satisfiesCongruence_iff_congruenceOp_eq_zero,
    satisfiesCongruence_iff_congruenceOp_eq_zero]
  have hmap :
      congruenceOp n qHalf (satakeHeckeEig qHalf α) (e F) =
        e (congruenceOp n qHalf (satakeHeckeEig qHalf α) F) :=
    (map_congruenceOp e.toAlgHom n qHalf (satakeHeckeEig qHalf α) F).symm
  rw [hmap]
  exact map_eq_zero_iff e e.injective

/-- Invariance of `SatisfiesCongruence` under conjugation by any unit `u : Aˣ`. -/
theorem satisfiesCongruence_units_conj_iff {n : ℕ} (u : Aˣ) (qHalf : L) (α : Fin n → L) (F : A) :
    SatisfiesCongruence qHalf α ((u : A) * F * ↑u⁻¹) ↔ SatisfiesCongruence qHalf α F := by
  rw [satisfiesCongruence_iff_congruenceOp_eq_zero,
    satisfiesCongruence_iff_congruenceOp_eq_zero, congruenceOp_units_conj]
  constructor
  · intro h
    let x := congruenceOp n qHalf (satakeHeckeEig qHalf α) F
    calc
      x = ↑u⁻¹ * ((u : A) * x * ↑u⁻¹) * (u : A) := by simp [x, mul_assoc]
      _ = 0 := by simp [x, h]
  · intro h
    simp [h]

/-- Weyl-group ($S_n$) permutation invariance of `SatisfiesCongruence`. -/
@[simp] theorem satisfiesCongruence_comp_equiv_iff {n : ℕ} (qHalf : L) (α : Fin n → L)
    (σ : Equiv.Perm (Fin n)) (F : A) :
    SatisfiesCongruence qHalf (α ∘ σ) F ↔ SatisfiesCongruence qHalf α F := by
  rw [SatisfiesCongruence, SatisfiesCongruence, congruenceSatakePoly_comp_equiv]

/-- Equivalence between `SatisfiesCongruence` on `M` and on `M.toLin'`. -/
@[simp] theorem satisfiesCongruence_toLin'_iff {n m : ℕ} (qHalf : L) (α : Fin n → L)
    (M : Matrix (Fin m) (Fin m) L) :
    SatisfiesCongruence qHalf α M.toLin' ↔ SatisfiesCongruence qHalf α M :=
  satisfiesCongruence_algEquiv_iff Matrix.toLinAlgEquiv' qHalf α M

/-- Equivalence between `SatisfiesCongruence` on `F : Module.End L V` and on `toMatrix b b F`.
-/
@[simp] theorem satisfiesCongruence_toMatrix_iff {V ι : Type*} [AddCommGroup V] [Module L V]
    [Fintype ι] [DecidableEq ι] {n : ℕ} (b : Basis ι L V) (qHalf : L) (α : Fin n → L)
    (F : Module.End L V) :
    SatisfiesCongruence qHalf α (LinearMap.toMatrix b b F) ↔ SatisfiesCongruence qHalf α F :=
  satisfiesCongruence_algEquiv_iff (LinearMap.toMatrixAlgEquiv b) qHalf α F

/-- **Cayley--Hamilton Producer (Matrix Form)**: if `M.charpoly = congruenceSatakePoly qHalf
α`, then `SatisfiesCongruence qHalf α M` holds unconditionally over any commutative ring `L`. -/
theorem satisfiesCongruence_of_charpoly_eq {n : ℕ} (qHalf : L) (α : Fin n → L)
    (M : Matrix (Fin n) (Fin n) L) (hchar : M.charpoly = congruenceSatakePoly qHalf α) :
    SatisfiesCongruence qHalf α M := by
  rw [SatisfiesCongruence, ← hchar]
  exact Matrix.aeval_self_charpoly M

/-- **Cayley--Hamilton Converse (Operator Form)**: if `M.charpoly = congruenceSatakePoly qHalf
α`, then `congruenceOp n qHalf (satakeHeckeEig qHalf α) M = 0`. -/
theorem congruenceOp_eq_zero_of_charpoly_eq {n : ℕ} (qHalf : L) (α : Fin n → L)
    (M : Matrix (Fin n) (Fin n) L) (hchar : M.charpoly = congruenceSatakePoly qHalf α) :
    congruenceOp n qHalf (satakeHeckeEig qHalf α) M = 0 := by
  rw [← satisfiesCongruence_iff_congruenceOp_eq_zero]
  exact satisfiesCongruence_of_charpoly_eq qHalf α M hchar

/-- **Cayley--Hamilton Producer (Linear Endomorphism Form)**: on any finite free $L$-module
`V`, `F.charpoly = congruenceSatakePoly qHalf α` implies `SatisfiesCongruence qHalf α F`. -/
theorem satisfiesCongruence_linEnd_of_charpoly_eq {V : Type*} [AddCommGroup V] [Module L V]
    [Module.Free L V] [Module.Finite L V] {n : ℕ} (qHalf : L) (α : Fin n → L)
    (F : Module.End L V) (hchar : F.charpoly = congruenceSatakePoly qHalf α) :
    SatisfiesCongruence qHalf α F := by
  rw [SatisfiesCongruence, ← hchar]
  exact LinearMap.aeval_self_charpoly F

/-- Vanishing of `congruenceOp` on `F : Module.End L V` when `F.charpoly = congruenceSatakePoly
qHalf α`. -/
theorem congruenceOp_linEnd_eq_zero_of_charpoly_eq {V : Type*} [AddCommGroup V] [Module L V]
    [Module.Free L V] [Module.Finite L V] {n : ℕ} (qHalf : L) (α : Fin n → L)
    (F : Module.End L V) (hchar : F.charpoly = congruenceSatakePoly qHalf α) :
    congruenceOp n qHalf (satakeHeckeEig qHalf α) F = 0 := by
  rw [← satisfiesCongruence_iff_congruenceOp_eq_zero]
  exact satisfiesCongruence_linEnd_of_charpoly_eq qHalf α F hchar

/-- **Unconditional Diagonal Matrix Producer**: `Matrix.diagonal (fun i => qHalf ^ (n - 1) * α
i)` satisfies `SatisfiesCongruence qHalf α` over any commutative ring `L`. -/
theorem satisfiesCongruence_diagonal {n : ℕ} (qHalf : L) (α : Fin n → L) :
    SatisfiesCongruence qHalf α (Matrix.diagonal fun i : Fin n => qHalf ^ (n - 1) * α i) := by
  apply satisfiesCongruence_of_charpoly_eq
  rw [Matrix.charpoly_diagonal, congruenceSatakePoly]

/-- **Unconditional Scalar Operator Producer**: for every `i : Fin n`, the scalar operator
`(qHalf ^ (n - 1) * α i) • 1` in `A` satisfies `SatisfiesCongruence qHalf α`. -/
theorem satisfiesCongruence_scalar_of_index {n : ℕ} (qHalf : L) (α : Fin n → L) (i : Fin n) :
    SatisfiesCongruence qHalf α ((qHalf ^ (n - 1) * α i) • (1 : A)) := by
  rw [SatisfiesCongruence, ← Algebra.algebraMap_eq_smul_one, aeval_algebraMap_apply,
    coe_aeval_eq_eval, eval_congruenceSatakePoly]
  have hzero : ∏ j : Fin n, (qHalf ^ (n - 1) * α i - qHalf ^ (n - 1) * α j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (qHalf ^ (n - 1) * α i))
  rw [hzero, map_zero]
end CayleyHamiltonAndProducers

section SpectralInclusion
/-- Iterated action of `F : Module.End R V` on an eigenvector `F v = μ • v` equals `μ ^ m • v`.
-/
theorem pow_apply_of_apply_eq_smul {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    (F : Module.End R V) {v : V} {μ : R} (hv : F v = μ • v) (m : ℕ) :
    (F ^ m) v = (μ ^ m) • v := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hv, smul_smul, pow_succ, mul_comm]

/-- Polynomial functional calculus on an eigenvector: if `F v = μ • v`, then `(Polynomial.aeval
F p) v = (p.eval μ) • v` for every `p : R[X]`. -/
theorem aeval_apply_of_apply_eq_smul {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    (F : Module.End R V) {v : V} {μ : R} (hv : F v = μ • v) (p : Polynomial R) :
    (Polynomial.aeval F p) v = (p.eval μ) • v := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, LinearMap.add_apply, ihp, ihq, eval_add, add_smul]
  | monomial m a =>
    rw [aeval_monomial, eval_monomial, Algebra.algebraMap_eq_smul_one]
    calc
      ((a • (1 : Module.End R V)) * F ^ m) v = a • ((F ^ m) v) := by simp
      _ = (a * μ ^ m) • v := by rw [pow_apply_of_apply_eq_smul F hv m, smul_smul]
variable {K : Type*} [Field K]
/-- **Minimal-Polynomial Divisibility**: over a field `K`, `SatisfiesCongruence qHalf α F`
implies `minpoly K F ∣ congruenceSatakePoly qHalf α`. -/
theorem minpoly_dvd_congruenceSatakePoly {A : Type*} [Ring A] [Algebra K A] {n : ℕ}
    (qHalf : K) (α : Fin n → K) (F : A) (hF : SatisfiesCongruence qHalf α F) :
    minpoly K F ∣ congruenceSatakePoly qHalf α := minpoly.dvd K F hF

/-- **Spectral Inclusion for Endomorphisms** (Harris--Taylor Ch. V, Corollary V.4.5): over a
field `K`, if `SatisfiesCongruence qHalf α F`, then every eigenvalue `μ` of `F` (`∃ v ≠ 0, F v
= μ • v`) equals `qHalf ^ (n - 1) * α i` for some `i : Fin n`. -/
theorem eigenvalue_mem_twistedSatake_of_satisfiesCongruence {V : Type*} [AddCommGroup V]
    [Module K V] {n : ℕ} (qHalf : K) (α : Fin n → K) (F : Module.End K V)
    (hF : SatisfiesCongruence qHalf α F) {μ : K} (hμ : ∃ v : V, v ≠ 0 ∧ F v = μ • v) :
    ∃ i : Fin n, μ = qHalf ^ (n - 1) * α i := by
  rcases hμ with ⟨v, hv_ne, hFv⟩
  have heval_smul : ((congruenceSatakePoly qHalf α).eval μ) • v = 0 := by
    rw [← aeval_apply_of_apply_eq_smul F hFv (congruenceSatakePoly qHalf α), hF,
      LinearMap.zero_apply]
  have heval_zero : (congruenceSatakePoly qHalf α).eval μ = 0 :=
    (smul_eq_zero.mp heval_smul).resolve_right hv_ne
  rw [eval_congruenceSatakePoly, Finset.prod_eq_zero_iff] at heval_zero
  rcases heval_zero with ⟨i, _, hi⟩
  exact ⟨i, sub_eq_zero.mp hi⟩

/-- **Spectral Inclusion for Matrices**: if `SatisfiesCongruence qHalf α M`, then every
eigenvalue `μ` of `M` (`∃ v ≠ 0, M.mulVec v = μ • v`) satisfies `∃ i : Fin n, μ = qHalf ^ (n -
1) * α i`. -/
theorem matrix_eigenvalue_mem_twistedSatake_of_satisfiesCongruence {n m : ℕ} (qHalf : K)
    (α : Fin n → K) (M : Matrix (Fin m) (Fin m) K) (hM : SatisfiesCongruence qHalf α M) {μ : K}
    (hμ : ∃ v : Fin m → K, v ≠ 0 ∧ M.mulVec v = μ • v) :
    ∃ i : Fin n, μ = qHalf ^ (n - 1) * α i := by
  have hLin : SatisfiesCongruence qHalf α M.toLin' :=
    (satisfiesCongruence_toLin'_iff qHalf α M).mpr hM
  exact eigenvalue_mem_twistedSatake_of_satisfiesCongruence qHalf α M.toLin' hLin hμ

/-- Every eigenvalue `μ : K` of `F : Module.End K V` is a root of `minpoly K F`. -/
theorem isRoot_minpoly_of_eigenvalue {V : Type*} [AddCommGroup V] [Module K V]
    (F : Module.End K V) {μ : K} (hμ : ∃ v : V, v ≠ 0 ∧ F v = μ • v) :
    (minpoly K F).IsRoot μ := by
  rcases hμ with ⟨v, hv_ne, hFv⟩
  rw [Polynomial.IsRoot.def]
  have hsmul : ((minpoly K F).eval μ) • v = 0 := by
    rw [← aeval_apply_of_apply_eq_smul F hFv (minpoly K F), minpoly.aeval K F,
      LinearMap.zero_apply]
  exact (smul_eq_zero.mp hsmul).resolve_right hv_ne

/-- If `μ : K` is an eigenvalue of `M : Matrix (Fin n) (Fin n) K`, then `X - C μ ∣ minpoly K
M`. -/
theorem X_sub_C_dvd_minpoly_of_matrix_eigenvalue {n : ℕ} (M : Matrix (Fin n) (Fin n) K) {μ : K}
    (hμ : ∃ v : Fin n → K, v ≠ 0 ∧ M.mulVec v = μ • v) : (X - C μ) ∣ minpoly K M := by
  rw [← Matrix.minpoly_toLin' M, Polynomial.dvd_iff_isRoot]
  exact isRoot_minpoly_of_eigenvalue M.toLin' hμ
end SpectralInclusion

/-! ### Section 4: Exact Characteristic-Polynomial Matching Criteria -/

section ExactCharpolyCriteria
variable {K : Type*} [Field K]
/-- **Regular / Cyclic Minimal-Polynomial Matching**: if `SatisfiesCongruence qHalf α F` and
`(minpoly K F).degree = n`, then `minpoly K F = congruenceSatakePoly qHalf α`. -/
theorem minpoly_eq_congruenceSatakePoly_of_degree_eq {A : Type*} [Ring A] [Algebra K A] {n : ℕ}
    (qHalf : K) (α : Fin n → K) (F : A) (hF : SatisfiesCongruence qHalf α F)
    (hdeg : (minpoly K F).degree = n) : minpoly K F = congruenceSatakePoly qHalf α := by
  symm
  apply minpoly.unique_of_degree_le_degree_minpoly K F (congruenceSatakePoly_monic qHalf α) hF
  rw [congruenceSatakePoly_degree, hdeg]

/-- **Criterion 1 (Regular / Cyclic Characteristic-Polynomial Matching for Matrices)**: if `M :
Matrix (Fin n) (Fin n) K` satisfies `SatisfiesCongruence qHalf α M` and `(minpoly K M).degree =
n`, then `M.charpoly = congruenceSatakePoly qHalf α`. -/
theorem charpoly_eq_of_satisfiesCongruence_of_minpoly_degree {n : ℕ} (qHalf : K) (α : Fin n → K)
    (M : Matrix (Fin n) (Fin n) K) (hM : SatisfiesCongruence qHalf α M)
    (hdeg : (minpoly K M).degree = n) : M.charpoly = congruenceSatakePoly qHalf α := by
  have hmin : minpoly K M = congruenceSatakePoly qHalf α :=
    minpoly_eq_congruenceSatakePoly_of_degree_eq qHalf α M hM hdeg
  have hdvd : congruenceSatakePoly qHalf α ∣ M.charpoly := by
    rw [← hmin]
    exact Matrix.minpoly_dvd_charpoly M
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (congruenceSatakePoly_monic qHalf α) (Matrix.charpoly_monic M) hdvd
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, congruenceSatakePoly_natDegree]

/-- **Regular / Cyclic Characteristic-Polynomial Matching for Endomorphisms**: given a `Fin n`
basis of `V`, `SatisfiesCongruence qHalf α F` and `(minpoly K F).degree = n` imply `F.charpoly
= congruenceSatakePoly qHalf α`. -/
theorem linEnd_charpoly_eq_of_satisfiesCongruence_of_minpoly_degree {V : Type*} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {n : ℕ} (b : Basis (Fin n) K V) (qHalf : K)
    (α : Fin n → K) (F : Module.End K V) (hF : SatisfiesCongruence qHalf α F)
    (hdeg : (minpoly K F).degree = n) : F.charpoly = congruenceSatakePoly qHalf α := by
  rw [← LinearMap.charpoly_toMatrix F b]
  apply charpoly_eq_of_satisfiesCongruence_of_minpoly_degree qHalf α (LinearMap.toMatrix b b F)
  · exact (satisfiesCongruence_toMatrix_iff b qHalf α F).mpr hF
  · rw [LinearMap.minpoly_toMatrix b F]
    exact hdeg

/-- When `qHalf ≠ 0`, `α` is injective, and every twisted Satake root `qHalf ^ (n - 1) * α i`
is an eigenvalue of `M`, `congruenceSatakePoly qHalf α` divides `minpoly K M`. -/
theorem congruenceSatakePoly_dvd_minpoly_of_injective_of_eigenvalues {n : ℕ} {qHalf : K}
    (hq : qHalf ≠ 0) {α : Fin n → K} (hα : Function.Injective α) (M : Matrix (Fin n) (Fin n) K)
    (heig : ∀ i : Fin n, ∃ v : Fin n → K, v ≠ 0 ∧ M.mulVec v = (qHalf ^ (n - 1) * α i) • v) :
    congruenceSatakePoly qHalf α ∣ minpoly K M := by
  rw [congruenceSatakePoly]
  have htw_inj : Function.Injective (fun i : Fin n => qHalf ^ (n - 1) * α i) := by
    intro i j hij
    exact hα (mul_left_cancel₀ (pow_ne_zero (n - 1) hq) hij)
  refine Finset.prod_dvd_of_coprime ?_ ?_
  · intro i _ j _ hij
    exact Polynomial.pairwise_coprime_X_sub_C htw_inj hij
  · intro i _
    exact X_sub_C_dvd_minpoly_of_matrix_eigenvalue M (heig i)

/-- Under pairwise distinct Satake parameters (`qHalf ≠ 0`, `Function.Injective α`) realized as
eigenvalues of `M`, `minpoly K M = congruenceSatakePoly qHalf α`. -/
theorem minpoly_eq_of_injective_of_eigenvalues {n : ℕ} {qHalf : K} (hq : qHalf ≠ 0)
    {α : Fin n → K} (hα : Function.Injective α) (M : Matrix (Fin n) (Fin n) K)
    (heig : ∀ i : Fin n, ∃ v : Fin n → K, v ≠ 0 ∧ M.mulVec v = (qHalf ^ (n - 1) * α i) • v) :
    minpoly K M = congruenceSatakePoly qHalf α := by
  have hdvd_min : congruenceSatakePoly qHalf α ∣ minpoly K M :=
    congruenceSatakePoly_dvd_minpoly_of_injective_of_eigenvalues hq hα M heig
  have hmin_monic : (minpoly K M).Monic := minpoly.monic (Matrix.isIntegral M)
  have hmin_deg_le : (minpoly K M).natDegree ≤ n := by
    have hle := Polynomial.natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly M)
      (Matrix.charpoly_monic M).ne_zero
    simpa [Matrix.charpoly_natDegree_eq_dim] using hle
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (congruenceSatakePoly_monic qHalf α) hmin_monic hdvd_min
  rwa [congruenceSatakePoly_natDegree]

/-- **Distinct-Satake Eigenvalue Surjectivity Criterion**: if `qHalf ≠ 0`, `α` is injective,
and each `qHalf ^ (n - 1) * α i` is an eigenvalue of `M`, then `M.charpoly =
congruenceSatakePoly qHalf α`. -/
theorem charpoly_eq_of_injective_of_eigenvalues {n : ℕ} {qHalf : K} (hq : qHalf ≠ 0)
    {α : Fin n → K} (hα : Function.Injective α) (M : Matrix (Fin n) (Fin n) K)
    (heig : ∀ i : Fin n, ∃ v : Fin n → K, v ≠ 0 ∧ M.mulVec v = (qHalf ^ (n - 1) * α i) • v) :
    M.charpoly = congruenceSatakePoly qHalf α := by
  have hmin : minpoly K M = congruenceSatakePoly qHalf α :=
    minpoly_eq_of_injective_of_eigenvalues hq hα M heig
  have hdvd : congruenceSatakePoly qHalf α ∣ M.charpoly := by
    rw [← hmin]
    exact Matrix.minpoly_dvd_charpoly M
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (congruenceSatakePoly_monic qHalf α) (Matrix.charpoly_monic M) hdvd
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, congruenceSatakePoly_natDegree]

/-- Regular Satake congruence-to-`charpoly` upgrade combining `SatisfiesCongruence qHalf α M`
with injectivity of `α`, `qHalf ≠ 0`, and realization of every twisted Satake root as an
eigenvalue. -/
theorem charpoly_eq_of_satisfiesCongruence_of_injective_of_eigenvalues {n : ℕ} {qHalf : K}
    (hq : qHalf ≠ 0) {α : Fin n → K} (hα : Function.Injective α)
    (M : Matrix (Fin n) (Fin n) K) (hM : SatisfiesCongruence qHalf α M)
    (heig : ∀ i : Fin n, ∃ v : Fin n → K, v ≠ 0 ∧ M.mulVec v = (qHalf ^ (n - 1) * α i) • v) :
    M.charpoly = congruenceSatakePoly qHalf α := by
  apply charpoly_eq_of_satisfiesCongruence_of_minpoly_degree qHalf α M hM
  rw [minpoly_eq_of_injective_of_eigenvalues hq hα M heig, congruenceSatakePoly_degree]
end ExactCharpolyCriteria

section SemisimpleAndTraceCriteria
/-- **Criterion 2a (Diagonalizable Similarity Matching)**: if `M` is conjugate by a matrix unit
`P : (Matrix (Fin n) (Fin n) L)ˣ` to `Matrix.diagonal (fun i => qHalf ^ (n - 1) * α i)`, then
`M.charpoly = congruenceSatakePoly qHalf α` for arbitrary Satake parameter multiplicities. -/
theorem charpoly_eq_of_units_conj_diagonal {L : Type*} [CommRing L] {n : ℕ} (qHalf : L)
    (α : Fin n → L) (M : Matrix (Fin n) (Fin n) L) (P : (Matrix (Fin n) (Fin n) L)ˣ)
    (hconj : M = P.val * Matrix.diagonal (fun i : Fin n => qHalf ^ (n - 1) * α i) * (P⁻¹).val) :
    M.charpoly = congruenceSatakePoly qHalf α := by
  rw [hconj, Matrix.charpoly_mul_comm, ← mul_assoc]
  simp [Matrix.charpoly_diagonal, congruenceSatakePoly]

/-- Any matrix conjugate by a unit `P` to the twisted Satake diagonal matrix satisfies
`SatisfiesCongruence qHalf α M`. -/
theorem satisfiesCongruence_of_units_conj_diagonal {L : Type*} [CommRing L] {n : ℕ} (qHalf : L)
    (α : Fin n → L) (M : Matrix (Fin n) (Fin n) L) (P : (Matrix (Fin n) (Fin n) L)ˣ)
    (hconj : M = P.val * Matrix.diagonal (fun i : Fin n => qHalf ^ (n - 1) * α i) * (P⁻¹).val) :
    SatisfiesCongruence qHalf α M :=
  satisfiesCongruence_of_charpoly_eq qHalf α M
    (charpoly_eq_of_units_conj_diagonal qHalf α M P hconj)

/-- With respect to an eigenbasis `b : Basis (Fin n) L V` satisfying `F (b i) = (qHalf ^ (n -
1) * α i) • b i`, `toMatrix b b F` is the twisted Satake diagonal. -/
theorem toMatrix_eq_diagonal_of_eigenbasis {L V : Type*} [CommRing L] [AddCommGroup V]
    [Module L V] {n : ℕ} (b : Basis (Fin n) L V) (qHalf : L) (α : Fin n → L)
    (F : Module.End L V) (hb : ∀ i : Fin n, F (b i) = (qHalf ^ (n - 1) * α i) • b i) :
    LinearMap.toMatrix b b F = Matrix.diagonal (fun i : Fin n => qHalf ^ (n - 1) * α i) := by
  ext i j
  rw [LinearMap.toMatrix_apply, hb j, map_smul, b.repr_self, Finsupp.smul_single, smul_eq_mul,
    mul_one, Matrix.diagonal_apply, Finsupp.single_apply]
  by_cases hij : j = i
  · subst hij
    simp
  · have hji : i ≠ j := Ne.symm hij
    simp [hij, hji]

/-- **Criterion 2b (Semisimple Eigenbasis Multiplicity Matching for Endomorphisms)**: if `b` is
a `Fin n` eigenbasis of `V` with `F (b i) = (qHalf ^ (n - 1) * α i) • b i`, then `F.charpoly =
congruenceSatakePoly qHalf α`. -/
theorem linEnd_charpoly_eq_of_eigenbasis {L V : Type*} [CommRing L] [AddCommGroup V] [Module L V]
    [Module.Free L V] [Module.Finite L V] {n : ℕ} (b : Basis (Fin n) L V) (qHalf : L)
    (α : Fin n → L) (F : Module.End L V)
    (hb : ∀ i : Fin n, F (b i) = (qHalf ^ (n - 1) * α i) • b i) :
    F.charpoly = congruenceSatakePoly qHalf α := by
  rw [← LinearMap.charpoly_toMatrix F b, toMatrix_eq_diagonal_of_eigenbasis b qHalf α F hb,
    Matrix.charpoly_diagonal, congruenceSatakePoly]

/-- Unconditional eigenbasis producer for `SatisfiesCongruence` on `Module.End L V`. -/
theorem satisfiesCongruence_of_eigenbasis {L V : Type*} [CommRing L] [AddCommGroup V] [Module L V]
    {n : ℕ} (b : Basis (Fin n) L V) (qHalf : L) (α : Fin n → L) (F : Module.End L V)
    (hb : ∀ i : Fin n, F (b i) = (qHalf ^ (n - 1) * α i) • b i) :
    SatisfiesCongruence qHalf α F := by
  rw [← satisfiesCongruence_toMatrix_iff b qHalf α F,
    toMatrix_eq_diagonal_of_eigenbasis b qHalf α F hb]
  exact satisfiesCongruence_diagonal qHalf α

/-- **Criterion 2c (Semisimple Eigenbasis Multiplicity Matching for Matrices)**: if `b` is a
basis of `Fin n → L` with `M.mulVec (b i) = (qHalf ^ (n - 1) * α i) • b i`, then `M.charpoly =
congruenceSatakePoly qHalf α`. -/
theorem charpoly_eq_of_eigenbasis {L : Type*} [CommRing L] {n : ℕ}
    (b : Basis (Fin n) L (Fin n → L)) (qHalf : L) (α : Fin n → L) (M : Matrix (Fin n) (Fin n) L)
    (hb : ∀ i : Fin n, M.mulVec (b i) = (qHalf ^ (n - 1) * α i) • b i) :
    M.charpoly = congruenceSatakePoly qHalf α := by
  rw [← Matrix.charpoly_toLin' M]
  exact linEnd_charpoly_eq_of_eigenbasis b qHalf α M.toLin' hb

/-- Determinant recovery from `M.charpoly = congruenceSatakePoly qHalf α`: `M.det = qHalf ^ (n
* (n - 1)) * ∏ i, α i`. -/
theorem det_eq_of_charpoly_eq_congruenceSatakePoly {L : Type*} [CommRing L] {n : ℕ} (qHalf : L)
    (α : Fin n → L) (M : Matrix (Fin n) (Fin n) L)
    (hchar : M.charpoly = congruenceSatakePoly qHalf α) :
    M.det = qHalf ^ (n * (n - 1)) * ∏ i : Fin n, α i := by
  have heval0 : M.charpoly.eval 0 = (-1 : L) ^ n * M.det := by
    rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin, ← Polynomial.coeff_zero_eq_eval_zero]
    rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  have hsat0 :
      (congruenceSatakePoly qHalf α).eval 0 =
        (-1 : L) ^ n * (qHalf ^ (n * (n - 1)) * ∏ i : Fin n, α i) := by
    rw [eval_congruenceSatakePoly]
    have hfac :
        (∏ i : Fin n, ((0 : L) - qHalf ^ (n - 1) * α i)) =
          ∏ i : Fin n, ((-1 : L) * (qHalf ^ (n - 1) * α i)) := by
      refine Finset.prod_congr rfl ?_
      intro i _
      ring
    rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
      Nat.mul_comm (n - 1) n]
  rw [hchar] at heval0
  have heq := heval0.symm.trans hsat0
  calc
    M.det = (-1 : L) ^ n * ((-1 : L) ^ n * M.det) := by
      rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    _ = (-1 : L) ^ n * ((-1 : L) ^ n * (qHalf ^ (n * (n - 1)) * ∏ i : Fin n, α i)) := by
      rw [heq]
    _ = qHalf ^ (n * (n - 1)) * ∏ i : Fin n, α i := by
      rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- Trace recovery from `M.charpoly = congruenceSatakePoly qHalf α` for `[NeZero n]`: `M.trace
= satakeHeckeEig qHalf α 1 = qHalf ^ (n - 1) * ∑ i, α i`. -/
theorem trace_eq_of_charpoly_eq_congruenceSatakePoly {L : Type*} [CommRing L] {n : ℕ} [NeZero n]
    (qHalf : L) (α : Fin n → L) (M : Matrix (Fin n) (Fin n) L)
    (hchar : M.charpoly = congruenceSatakePoly qHalf α) :
    M.trace = satakeHeckeEig qHalf α 1 := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  rw [Matrix.trace_eq_neg_charpoly_coeff, Fintype.card_fin, hchar,
    ← congruencePoly_satakeHeckeEig, congruencePoly, finsetSum_coeff, Finset.sum_eq_single 1]
  · rw [coeff_C_mul, coeff_X_pow_self, mul_one]
    ring
  · intro k hk hk1
    rw [coeff_C_mul, coeff_X_pow]
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hne : n - 1 ≠ n - k := by omega
    simp [hne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_range.mpr (by omega)))

/-- **Rank-$2$ Trace-Matching Upgrade**: over any field `K`, if `M : Matrix (Fin 2) (Fin 2) K`
satisfies `SatisfiesCongruence qHalf α M` and `M.trace = qHalf * (α 0 + α 1)`, then `M.charpoly
= congruenceSatakePoly qHalf α` unconditionally (handling both distinct and repeated Satake
parameters in arbitrary characteristic). -/
theorem charpoly_eq_of_satisfiesCongruence_of_trace_two {K : Type*} [Field K]
    (qHalf : K) (α : Fin 2 → K) (M : Matrix (Fin 2) (Fin 2) K)
    (hM : SatisfiesCongruence qHalf α M) (htr : M.trace = qHalf * (α 0 + α 1)) :
    M.charpoly = congruenceSatakePoly qHalf α := by
  have hmin_monic : (minpoly K M).Monic := minpoly.monic (Matrix.isIntegral M)
  have hdvd_sat : minpoly K M ∣ congruenceSatakePoly qHalf α :=
    minpoly_dvd_congruenceSatakePoly qHalf α M hM
  have hdeg_le : (minpoly K M).natDegree ≤ 2 := by
    have hle := Polynomial.natDegree_le_of_dvd hdvd_sat (congruenceSatakePoly_ne_zero qHalf α)
    rwa [congruenceSatakePoly_natDegree] at hle
  have hdeg_pos : 1 ≤ (minpoly K M).natDegree :=
    hmin_monic.natDegree_pos.mpr (minpoly.ne_one K M)
  have hcases : (minpoly K M).natDegree = 1 ∨ (minpoly K M).natDegree = 2 := by omega
  rcases hcases with hdeg1 | hdeg2
  · have hdeg1' : (minpoly K M).degree = 1 := by
      rw [Polynomial.degree_eq_natDegree hmin_monic.ne_zero, hdeg1]
      rfl
    rcases minpoly.mem_range_of_degree_eq_one K M hdeg1' with ⟨c, hc⟩
    have hc_diag : M = Matrix.diagonal (fun _ : Fin 2 => c) := by
      rw [← hc, Algebra.algebraMap_eq_smul_one]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    have htr_c : M.trace = c + c := by
      rw [hc_diag]
      simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diagonal_apply_eq]
    have hc_sat : (c - qHalf * α 0) * (c - qHalf * α 1) = 0 := by
      have haev : Polynomial.aeval M (congruenceSatakePoly qHalf α) = 0 := hM
      rw [← hc, aeval_algebraMap_apply, coe_aeval_eq_eval, eval_congruenceSatakePoly,
        Fin.prod_univ_two] at haev
      simp only [Nat.reduceSub, pow_one] at haev
      have hinj : Function.Injective (algebraMap K (Matrix (Fin 2) (Fin 2) K)) :=
        RingHom.injective (algebraMap K (Matrix (Fin 2) (Fin 2) K))
      exact (map_eq_zero_iff _ hinj).mp haev
    rw [hc_diag, Matrix.charpoly_diagonal, Fin.prod_univ_two, congruenceSatakePoly_two]
    have hlin : c + c = qHalf * α 0 + qHalf * α 1 := by rw [← htr_c, htr, mul_add]
    rcases mul_eq_zero.mp hc_sat with hc0 | hc1
    · have hc_eq : c = qHalf * α 0 := sub_eq_zero.mp hc0
      rw [hc_eq] at hlin
      rw [hc_eq, ← add_left_cancel hlin]
    · have hc_eq : c = qHalf * α 1 := sub_eq_zero.mp hc1
      rw [hc_eq] at hlin
      rw [hc_eq, add_right_cancel hlin]
  · apply charpoly_eq_of_satisfiesCongruence_of_minpoly_degree qHalf α M hM
    rw [Polynomial.degree_eq_natDegree hmin_monic.ne_zero, hdeg2]
end SemisimpleAndTraceCriteria

/-! ### Section 5: Concrete Rank-2 and Rank-3 Arithmetic Frobenius Witnesses over `ℚ` -/

section ConcreteWitnesses
/-- Concrete non-diagonal $2 \times 2$ Frobenius companion matrix over `ℚ` at $q_{1/2} = 2$
($q_v = 4$) and Satake parameters $\alpha = (1, 2)$, with twisted Frobenius eigenvalues $2, 4$.
-/
def frobWitness2 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![0, -8], ![1, 6]]

/-- Entry lookup for `frobWitness2`. -/
@[simp] theorem frobWitness2_apply (i j : Fin 2) :
    frobWitness2 i j = ![![(0 : ℚ), -8], ![1, 6]] i j := rfl

/-- `frobWitness2` is genuinely non-diagonal (`frobWitness2 0 1 = -8 ≠ 0`). -/
theorem frobWitness2_nonDiagonal : frobWitness2 0 1 ≠ 0 := by norm_num [frobWitness2]

/-- Exact characteristic polynomial: `frobWitness2.charpoly = congruenceSatakePoly 2 ![1, 2] =
(X - 2)(X - 4)`. -/
theorem frobWitness2_charpoly :
    frobWitness2.charpoly = congruenceSatakePoly (2 : ℚ) ![(1 : ℚ), 2] := by
  rw [Matrix.charpoly_fin_two, congruenceSatakePoly_two]
  have htr : frobWitness2.trace = 6 := by simp [frobWitness2, Matrix.trace]
  have hdet : frobWitness2.det = 8 := by simp [frobWitness2, Matrix.det_fin_two]
  rw [htr, hdet]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num
  simp only [map_ofNat]
  ring

/-- `frobWitness2` satisfies `SatisfiesCongruence 2 ![1, 2]`. -/
theorem satisfiesCongruence_frobWitness2 :
    SatisfiesCongruence (2 : ℚ) ![(1 : ℚ), 2] frobWitness2 :=
  satisfiesCongruence_of_charpoly_eq (2 : ℚ) ![(1 : ℚ), 2] frobWitness2 frobWitness2_charpoly

/-- Explicit classical Eichler--Shimura equation $F^2 - 6 F + 8 I_2 = 0$ on `frobWitness2`. -/
theorem frobWitness2_eichlerShimura_eq_zero :
    frobWitness2 ^ 2 - (6 : ℚ) • frobWitness2 + (8 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ) = 0 := by
  have hcong : congruenceOp 2 (2 : ℚ) (satakeHeckeEig (2 : ℚ) ![(1 : ℚ), 2]) frobWitness2 = 0 :=
    congruenceOp_eq_zero_of_charpoly_eq (2 : ℚ) ![(1 : ℚ), 2] frobWitness2 frobWitness2_charpoly
  rw [congruenceOp_two (2 : ℚ) _ frobWitness2
    (satakeHeckeEig_zero (2 : ℚ) ![(1 : ℚ), 2])] at hcong
  have h1 : satakeHeckeEig (2 : ℚ) ![(1 : ℚ), 2] 1 = 6 := by
    rw [satakeHeckeEig_one]
    norm_num [Fin.sum_univ_two]
  have h2 : (2 : ℚ) ^ 2 * satakeHeckeEig (2 : ℚ) ![(1 : ℚ), 2] 2 = 8 := by
    rw [satakeHeckeEig_self]
    norm_num [Fin.prod_univ_two]
  rwa [h1, h2] at hcong

/-- Concrete non-diagonal $3 \times 3$ upper-triangular Frobenius matrix over `ℚ` at $q_{1/2} =
2$ ($q_v = 4$) and Satake parameters $\alpha = (1, 2, 3)$, with eigenvalues $4, 8, 12$. -/
def frobWitness3 : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![4, 1, 0], ![0, 8, 1], ![0, 0, 12]]

/-- Entry lookup for `frobWitness3`. -/
@[simp] theorem frobWitness3_apply (i j : Fin 3) :
    frobWitness3 i j = ![![(4 : ℚ), 1, 0], ![0, 8, 1], ![0, 0, 12]] i j := rfl

/-- `frobWitness3` is genuinely non-diagonal (`frobWitness3 0 1 = 1 ≠ 0`). -/
theorem frobWitness3_nonDiagonal : frobWitness3 0 1 ≠ 0 := by norm_num [frobWitness3]

/-- Exact characteristic polynomial: `frobWitness3.charpoly = congruenceSatakePoly 2 ![1, 2, 3]
= (X - 4)(X - 8)(X - 12)`. -/
theorem frobWitness3_charpoly :
    frobWitness3.charpoly = congruenceSatakePoly (2 : ℚ) ![(1 : ℚ), 2, 3] := by
  have htri : frobWitness3.IsUpperTriangular := by
    intro i j hij
    fin_cases i
    · exact False.elim (Nat.not_lt_zero j hij)
    · fin_cases j
      · rfl
      · exact False.elim (lt_irrefl _ hij)
      · exact False.elim (not_lt_of_ge (by decide) hij)
    · fin_cases j
      · rfl
      · rfl
      · exact False.elim (lt_irrefl _ hij)
  rw [Matrix.charpoly_of_isUpperTriangular frobWitness3 htri, congruenceSatakePoly]
  refine Finset.prod_congr rfl ?_
  intro i _
  fin_cases i
  all_goals norm_num

/-- `frobWitness3` satisfies `SatisfiesCongruence 2 ![1, 2, 3]`. -/
theorem satisfiesCongruence_frobWitness3 :
    SatisfiesCongruence (2 : ℚ) ![(1 : ℚ), 2, 3] frobWitness3 :=
  satisfiesCongruence_of_charpoly_eq (2 : ℚ) ![(1 : ℚ), 2, 3] frobWitness3 frobWitness3_charpoly

/-- Explicit cubic Blasius--Rogawski / Harris--Taylor congruence equation $F^3 - 24 F^2 + 176 F
- 384 I_3 = 0$ on `frobWitness3`. -/
theorem frobWitness3_cubicCongruence_eq_zero :
    frobWitness3 ^ 3 - (24 : ℚ) • frobWitness3 ^ 2 + (176 : ℚ) • frobWitness3 -
      (384 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ) = 0 := by
  have hcong :
      congruenceOp 3 (2 : ℚ) (satakeHeckeEig (2 : ℚ) ![(1 : ℚ), 2, 3]) frobWitness3 = 0 :=
    congruenceOp_eq_zero_of_charpoly_eq (2 : ℚ) ![(1 : ℚ), 2, 3] frobWitness3
      frobWitness3_charpoly
  rw [congruenceOp_three (2 : ℚ) _ frobWitness3
    (satakeHeckeEig_zero (2 : ℚ) ![(1 : ℚ), 2, 3])] at hcong
  have h1 : satakeHeckeEig (2 : ℚ) ![(1 : ℚ), 2, 3] 1 = 24 := by
    rw [satakeHeckeEig_one]
    norm_num [Fin.sum_univ_three]
  have h2 : (2 : ℚ) ^ 2 * satakeHeckeEig (2 : ℚ) ![(1 : ℚ), 2, 3] 2 = 176 := by
    rw [satakeHeckeEig, esymm_ofFn_three_two]
    norm_num
  have h3 : (2 : ℚ) ^ 6 * satakeHeckeEig (2 : ℚ) ![(1 : ℚ), 2, 3] 3 = 384 := by
    rw [satakeHeckeEig_self]
    norm_num [Fin.prod_univ_three]
  rwa [h1, h2, h3] at hcong
end ConcreteWitnesses

/-! ### Section 6: Sharpness of the Triangular Tate Twist and Multiplicity Hypotheses -/

section SharpnessResults
variable {L A : Type*} [CommRing L] [Ring A] [Algebra L A]
/-- Naive linear-shift variant replacing the triangular Tate-twist exponent $k(k-1)$ by the
linear shift $2(k-1)$ ($q_v^{k-1}$ when $q_v = q_{1/2}^2$). -/
def naiveLinearCongruenceOp (n : ℕ) (qHalf : L) (heckeEig : ℕ → L) (F : A) : A :=
  ∑ k ∈ Finset.range (n + 1), ((-1 : L) ^ k * qHalf ^ (2 * (k - 1)) * heckeEig k) • F ^ (n - k)

/-- Explicit sum formula for `naiveLinearCongruenceOp`. -/
theorem naiveLinearCongruenceOp_def (n : ℕ) (qHalf : L) (heckeEig : ℕ → L) (F : A) :
    naiveLinearCongruenceOp n qHalf heckeEig F = ∑ k ∈ Finset.range (n + 1),
        ((-1 : L) ^ k * qHalf ^ (2 * (k - 1)) * heckeEig k) • F ^ (n - k) := rfl

/-- Rank-$0$ specialization of `naiveLinearCongruenceOp`. -/
@[simp] theorem naiveLinearCongruenceOp_zero (qHalf : L) (heckeEig : ℕ → L) (F : A) :
    naiveLinearCongruenceOp 0 qHalf heckeEig F = heckeEig 0 • 1 := by
  simp [naiveLinearCongruenceOp]

/-- Rank-$1$ specialization of `naiveLinearCongruenceOp`. -/
@[simp] theorem naiveLinearCongruenceOp_one (qHalf : L) (heckeEig : ℕ → L) (F : A) :
    naiveLinearCongruenceOp 1 qHalf heckeEig F = heckeEig 0 • F - heckeEig 1 • 1 := by
  rw [naiveLinearCongruenceOp, Finset.sum_range_succ, Finset.sum_range_one]
  simp [sub_eq_add_neg]

/-- For $n \le 2$, `2 * (k - 1) = k * (k - 1)` for all $0 \le k \le n$, so
`naiveLinearCongruenceOp` coincides with `congruenceOp` in ranks $0, 1, 2$ and first diverges
in rank $n = 3$. -/
theorem naiveLinearCongruenceOp_eq_congruenceOp_of_le_two {n : ℕ} (hn : n ≤ 2) (qHalf : L)
    (heckeEig : ℕ → L) (F : A) :
    naiveLinearCongruenceOp n qHalf heckeEig F = congruenceOp n qHalf heckeEig F := by
  rw [naiveLinearCongruenceOp, congruenceOp]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hkn : k ≤ 2 := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hn
  have hexp : 2 * (k - 1) = k * (k - 1) := by
    interval_cases k
    all_goals rfl
  rw [hexp]

/-- Exact rank-$3$ discrepancy: `naiveLinearCongruenceOp 3` differs from `congruenceOp 3` by
`((qHalf ^ 6 - qHalf ^ 4) * heckeEig 3) • 1`. -/
theorem naiveLinearCongruenceOp_three_sub_congruenceOp (qHalf : L) (heckeEig : ℕ → L) (F : A) :
    naiveLinearCongruenceOp 3 qHalf heckeEig F - congruenceOp 3 qHalf heckeEig F =
      ((qHalf ^ 6 - qHalf ^ 4) * heckeEig 3) • (1 : A) := by
  rw [naiveLinearCongruenceOp, congruenceOp, Finset.sum_range_succ _ 3, Finset.sum_range_succ _ 3]
  have hprefix :
      (∑ k ∈ Finset.range 3,
          ((-1 : L) ^ k * qHalf ^ (2 * (k - 1)) * heckeEig k) • F ^ (3 - k)) =
        ∑ k ∈ Finset.range 3,
          ((-1 : L) ^ k * qHalf ^ (k * (k - 1)) * heckeEig k) • F ^ (3 - k) := by
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hk2 : k ≤ 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hexp : 2 * (k - 1) = k * (k - 1) := by
      interval_cases k
      all_goals rfl
    rw [hexp]
  rw [hprefix, add_sub_add_left_eq_sub]
  have h3 : (-1 : L) ^ 3 = -1 := by ring
  simp only [Nat.sub_self, pow_zero, h3]
  rw [← sub_smul]
  congr 1
  ring

/-- **Sharpness 1 (Rank-3 Triangular Tate-Twist Exponent Sharpness)**: at $n = 3$, $q_{1/2} =
2$ ($q_v = 4$), and $\alpha = (1, 1, 1)$, `M = 4 • 1` satisfies `congruenceOp = 0`, whereas
`naiveLinearCongruenceOp` evaluates to `(64 - 16) • 1 = 48 • 1 ≠ 0`. -/
theorem tateTwist_exponent_rankThree_sharpness :
    let α : Fin 3 → ℚ := ![(1 : ℚ), 1, 1]
    let M : Matrix (Fin 3) (Fin 3) ℚ := (4 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ)
    SatisfiesCongruence (2 : ℚ) α M ∧
      congruenceOp 3 (2 : ℚ) (satakeHeckeEig (2 : ℚ) α) M = 0 ∧
      naiveLinearCongruenceOp 3 (2 : ℚ) (satakeHeckeEig (2 : ℚ) α) M =
        (48 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ) ∧
      naiveLinearCongruenceOp 3 (2 : ℚ) (satakeHeckeEig (2 : ℚ) α) M ≠ 0 := by
  intro α M
  have hsat : SatisfiesCongruence (2 : ℚ) α M := by
    have hM : M = ((2 : ℚ) ^ (3 - 1) * α 0) • (1 : Matrix (Fin 3) (Fin 3) ℚ) := by
      simp [M, α]
      norm_num
    rw [hM]
    exact satisfiesCongruence_scalar_of_index (2 : ℚ) α 0
  have hcong : congruenceOp 3 (2 : ℚ) (satakeHeckeEig (2 : ℚ) α) M = 0 :=
    (satisfiesCongruence_iff_congruenceOp_eq_zero (2 : ℚ) α M).mp hsat
  have hnaive :
      naiveLinearCongruenceOp 3 (2 : ℚ) (satakeHeckeEig (2 : ℚ) α) M =
        (48 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ) := by
    have hdiff :=
      naiveLinearCongruenceOp_three_sub_congruenceOp (2 : ℚ) (satakeHeckeEig (2 : ℚ) α) M
    rw [hcong, sub_zero, satakeHeckeEig_self] at hdiff
    have hprod : (∏ i : Fin 3, α i) = 1 := by simp [α, Fin.prod_univ_three]
    rw [hprod] at hdiff
    norm_num at hdiff
    exact hdiff
  have hne : naiveLinearCongruenceOp 3 (2 : ℚ) (satakeHeckeEig (2 : ℚ) α) M ≠ 0 := by
    rw [hnaive]
    intro hzero
    have h00 : ((48 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ)) 0 0 = 0 := by
      rw [hzero]
      rfl
    norm_num at h00
  exact ⟨hsat, hcong, hnaive, hne⟩

/-- **Sharpness 2 (Multiplicity Sharpness Without Cyclic or Trace Hypothesis)**: for $n = 2$,
$\alpha = (1, 2)$, and $q_{1/2} = 3$, `M = 3 • 1` over `ℚ` satisfies `SatisfiesCongruence 3 α
M`, yet `minpoly ℚ M = X - 3` and `M.charpoly = (X - 3)^2 ≠ (X - 3)(X - 6)`. -/
theorem multiplicity_without_trace_sharpness :
    let α : Fin 2 → ℚ := ![(1 : ℚ), 2]
    let M : Matrix (Fin 2) (Fin 2) ℚ := (3 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ)
    SatisfiesCongruence (3 : ℚ) α M ∧ minpoly ℚ M = X - C (3 : ℚ) ∧
      M.charpoly = (X - C (3 : ℚ)) ^ 2 ∧
      M.charpoly ≠ congruenceSatakePoly (3 : ℚ) α := by
  intro α M
  have hM_diag : M = Matrix.diagonal (fun _ : Fin 2 => (3 : ℚ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [M]
    · simp [M, hij]
  have hsat : SatisfiesCongruence (3 : ℚ) α M := by
    have hM0 : M = ((3 : ℚ) ^ (2 - 1) * α 0) • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by simp [M, α]
    rw [hM0]
    exact satisfiesCongruence_scalar_of_index (3 : ℚ) α 0
  have hmin : minpoly ℚ M = X - C (3 : ℚ) := by
    symm
    apply minpoly.eq_of_irreducible_of_monic (Polynomial.irreducible_X_sub_C (3 : ℚ))
    · simp [M, Algebra.algebraMap_eq_smul_one]
    · exact Polynomial.monic_X_sub_C (3 : ℚ)
  have hchar : M.charpoly = (X - C (3 : ℚ)) ^ 2 := by
    rw [hM_diag, Matrix.charpoly_diagonal, Fin.prod_univ_two, sq]
  have hne : M.charpoly ≠ congruenceSatakePoly (3 : ℚ) α := by
    intro heq
    have heval6 := congrArg (Polynomial.eval (6 : ℚ)) heq
    rw [hchar, eval_congruenceSatakePoly, Fin.prod_univ_two] at heval6
    norm_num [α] at heval6
  exact ⟨hsat, hmin, hchar, hne⟩
end SharpnessResults

end ShimuraVarieties.CongruenceRelation
