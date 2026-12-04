module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Normalized Rigidity Matrices, Stiffness Matrices, and Rayleigh Spectral Bounds

Normalized edge directions, undirected normalized rigidity matrices, symmetric positive-semidefinite
stiffness matrices (rigidity Laplacians), quadratic-form and vertex-wise action formulas, the
Euclidean pairwise-distance identity, and a variational Rayleigh-quotient spectral criterion for the
largest and second-largest eigenvalues of real symmetric matrices.

## Main definitions

- `PaperLib.EuclideanGeometry.normalizedEdgeDir`: unit edge-direction vector
  $(p(u) - p(v)) / \|p(u) - p(v)\|$ (totalized to $0$ when $p(u) = p(v)$).
- `PaperLib.EuclideanGeometry.normalizedRigidityCol`: undirected normalized edge vector
  $(1_u - 1_v) \otimes d_{uv} \in \mathbb{R}^{V \times \mathrm{Fin}\,d}$.
- `PaperLib.EuclideanGeometry.normalizedRigidityMatrix`: normalized rigidity matrix
  $R(G, p) \in \mathbb{R}^{(V \times \mathrm{Fin}\,d) \times E(G)}$.
- `PaperLib.EuclideanGeometry.stiffnessMatrix`: stiffness matrix (rigidity Laplacian)
  $L(G, p) = R(G, p) R(G, p)^T$.
- `PaperLib.EuclideanGeometry.blockFlatten`, `PaperLib.EuclideanGeometry.blockUnflatten`:
  mutually inverse coordinate identifications between $(\mathbb{R}^d)^V$ and
  $\mathbb{R}^{V \times \mathrm{Fin}\,d}$.

## Main results

- `PaperLib.EuclideanGeometry.isSymm_stiffnessMatrix`,
  `PaperLib.EuclideanGeometry.isHermitian_stiffnessMatrix`,
  `PaperLib.EuclideanGeometry.posSemidef_stiffnessMatrix`: symmetry, Hermiticity, and positive
  semidefiniteness of $L(G, p)$.
- `PaperLib.EuclideanGeometry.dotProduct_stiffnessMatrix_mulVec`,
  `PaperLib.EuclideanGeometry.dotProduct_stiffnessMatrix_top_mulVec_lt`,
  `PaperLib.EuclideanGeometry.dotProduct_stiffnessMatrix_top_mulVec_half`,
  `PaperLib.EuclideanGeometry.stiffnessMatrix_mulVec_apply`,
  `PaperLib.EuclideanGeometry.stiffnessMatrix_top_mulVec_apply`,
  `PaperLib.EuclideanGeometry.sum_stiffnessMatrix_mulVec_eq_zero`: quadratic-form, vertex-block
  action, and zero-sum range identities for $L(G, p)$ and $L(K_n, p)$.
- `PaperLib.EuclideanGeometry.half_inner_sum_Ioi_norm_sub_sq`,
  `PaperLib.EuclideanGeometry.inner_sum_Ioi_norm_sub_sq`: Euclidean pairwise-distance identities.
- `PaperLib.Matrix.IsSymm.eigenvalues_or_le_of_eigenvector_rayleigh`,
  `PaperLib.Matrix.IsSymm.eigenvalues₀_zero_eq_of_eigenvector_rayleigh`,
  `PaperLib.Matrix.IsSymm.eigenvalues₀_le_of_eigenvector_rayleigh`,
  `PaperLib.Matrix.IsSymm.eigenvalues₀_one_eq_of_eigenvector_rayleigh`: variational
  Rayleigh-quotient criterion for the largest and second-largest eigenvalues of real symmetric
  matrices.

## References

- L. Asimow and B. Roth, *The Rigidity of Graphs*, Trans. Amer. Math. Soc. **245** (1978),
  279–289, `doi:10.1090/s0002-9947-1978-0511410-9`.
- R. Connelly, *Rigidity and energy*, Invent. Math. **66** (1982), 11–33,
  `doi:10.1007/bf01404753`.
- J. Graver, B. Servatius, and H. Servatius, *Combinatorial Rigidity*, Graduate Studies in
  Mathematics, vol. 2, Amer. Math. Soc., Providence, RI, 1993, `doi:10.1090/gsm/002`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  `doi:10.1017/cbo9781139020411`.
-/

public section

open scoped InnerProductSpace Matrix

namespace PaperLib.EuclideanGeometry

/-! ### 1. Normalized Edge Directions -/

section NormalizedEdgeDir

variable {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The normalized edge direction $d_{uv}$ of a configuration $p \colon V \to E$ in a real inner
product space $E$: the unit vector $(p(u) - p(v)) / \|p(u) - p(v)\|$ when $p(u) \ne p(v)$, and
$0$ when $p(u) = p(v)$. -/
noncomputable def normalizedEdgeDir (p : V → E) (u v : V) : E := by
  classical
  exact if p u = p v then 0 else (‖p u - p v‖⁻¹) • (p u - p v)

/-- When two vertices coincide under $p$, their normalized edge direction vanishes. -/
theorem normalizedEdgeDir_of_eq {p : V → E} {u v : V} (h : p u = p v) :
    normalizedEdgeDir p u v = 0 := by
  classical
  simp [normalizedEdgeDir, h]

/-- When two vertices have distinct positions under $p$, the normalized edge direction equals
$\|p(u) - p(v)\|^{-1} (p(u) - p(v))$. -/
theorem normalizedEdgeDir_of_ne {p : V → E} {u v : V} (h : p u ≠ p v) :
    normalizedEdgeDir p u v = (‖p u - p v‖⁻¹) • (p u - p v) := by
  classical
  simp [normalizedEdgeDir, h]

/-- The normalized edge direction from a vertex to itself is zero. -/
@[simp, grind =]
theorem normalizedEdgeDir_self (p : V → E) (u : V) :
    normalizedEdgeDir p u u = 0 :=
  normalizedEdgeDir_of_eq rfl

/-- Reversing the orientation of a vertex pair negates the normalized edge direction. -/
theorem normalizedEdgeDir_symm (p : V → E) (u v : V) :
    normalizedEdgeDir p v u = -normalizedEdgeDir p u v := by
  by_cases h : p u = p v
  · simp [normalizedEdgeDir_of_eq h, normalizedEdgeDir_of_eq h.symm]
  · rw [normalizedEdgeDir_of_ne h, normalizedEdgeDir_of_ne (Ne.symm h),
      norm_sub_rev, ← neg_sub (p u) (p v), smul_neg]

/-- Whenever $p(u) \ne p(v)$, the normalized edge direction has unit norm. -/
theorem norm_normalizedEdgeDir_of_ne {p : V → E} {u v : V} (h : p u ≠ p v) :
    ‖normalizedEdgeDir p u v‖ = 1 := by
  rw [normalizedEdgeDir_of_ne h, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))]

/-- Every normalized edge direction has norm at most $1$. -/
theorem norm_normalizedEdgeDir_le (p : V → E) (u v : V) :
    ‖normalizedEdgeDir p u v‖ ≤ 1 := by
  by_cases h : p u = p v
  · simp [normalizedEdgeDir_of_eq h]
  · exact (norm_normalizedEdgeDir_of_ne h).le

/-- The inner product of the normalized edge direction $d_{uv}$ with $p(u) - p(v)$ equals
$\|p(u) - p(v)\|$. -/
theorem inner_normalizedEdgeDir_self_sub (p : V → E) (u v : V) :
    ⟪normalizedEdgeDir p u v, p u - p v⟫_ℝ = ‖p u - p v‖ := by
  by_cases h : p u = p v
  · simp [normalizedEdgeDir_of_eq h, h]
  · rw [normalizedEdgeDir_of_ne h, real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
      ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)), one_mul]

/-- Orthogonal projection onto the normalized edge direction $d_{uv}$ recovers $p(u) - p(v)$
identically, including when $p(u) = p(v)$. -/
theorem inner_sub_normalizedEdgeDir_smul (p : V → E) (u v : V) :
    ⟪p u - p v, normalizedEdgeDir p u v⟫_ℝ • normalizedEdgeDir p u v = p u - p v := by
  by_cases h : p u = p v
  · simp [normalizedEdgeDir_of_eq h, h]
  · rw [real_inner_comm, inner_normalizedEdgeDir_self_sub, normalizedEdgeDir_of_ne h,
      smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)), one_smul]

end NormalizedEdgeDir

/-! ### 2. Normalized Rigidity Matrices, Stiffness Matrices, and Block Vectors -/

section RigidityAndStiffness

/-- The undirected normalized edge column vector $(1_u - 1_v) \otimes d_{uv} \in
\mathbb{R}^{V \times \mathrm{Fin}\,d}$ associated to an unordered vertex pair $e = s(u, v)$. -/
noncomputable def normalizedRigidityCol {V : Type*} [DecidableEq V] {d : ℕ}
    (p : V → EuclideanSpace ℝ (Fin d)) (e : Sym2 V) : V × Fin d → ℝ :=
  Sym2.lift ⟨fun u v wk ↦
    ((if wk.1 = u then (1 : ℝ) else 0) - (if wk.1 = v then 1 else 0)) *
      normalizedEdgeDir p u v wk.2,
    fun u v ↦ funext fun wk ↦ by
      dsimp only
      rw [normalizedEdgeDir_symm p u v, PiLp.neg_apply]
      ring⟩ e

/-- Evaluation of `PaperLib.EuclideanGeometry.normalizedRigidityCol` on an unordered pair
$s(u, v)$. -/
@[simp, grind =]
theorem normalizedRigidityCol_mk {V : Type*} [DecidableEq V] {d : ℕ}
    (p : V → EuclideanSpace ℝ (Fin d)) (u v : V) (wk : V × Fin d) :
    normalizedRigidityCol p s(u, v) wk =
      ((if wk.1 = u then (1 : ℝ) else 0) - (if wk.1 = v then 1 else 0)) *
        normalizedEdgeDir p u v wk.2 := by
  rfl

/-- The normalized rigidity matrix $R(G, p)$ of a simple graph $G$ and configuration
$p \colon V \to \mathbb{R}^d$, whose columns are the normalized edge vectors for $e \in E(G)$. -/
noncomputable def normalizedRigidityMatrix {V : Type*} [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin d)) :
    Matrix (V × Fin d) G.edgeSet ℝ :=
  Matrix.of fun wk e ↦ normalizedRigidityCol p e.1 wk

/-- Entrywise evaluation of `PaperLib.EuclideanGeometry.normalizedRigidityMatrix`. -/
theorem normalizedRigidityMatrix_apply {V : Type*} [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin d))
    (wk : V × Fin d) (e : G.edgeSet) :
    normalizedRigidityMatrix G p wk e = normalizedRigidityCol p e.1 wk := by
  rfl

/-- The stiffness matrix (or rigidity Laplacian) $L(G, p) = R(G, p) R(G, p)^T$ of a finite
bar-and-joint framework $(G, p)$ in $\mathbb{R}^d$. -/
noncomputable def stiffnessMatrix {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → EuclideanSpace ℝ (Fin d)) :
    Matrix (V × Fin d) (V × Fin d) ℝ :=
  normalizedRigidityMatrix G p * (normalizedRigidityMatrix G p)ᵀ

/-- Gram factorization $L(G, p) = R(G, p) R(G, p)^T$ of the stiffness matrix. -/
theorem stiffnessMatrix_eq_mul_transpose {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → EuclideanSpace ℝ (Fin d)) :
    stiffnessMatrix G p =
      normalizedRigidityMatrix G p * (normalizedRigidityMatrix G p)ᵀ := by
  rfl

/-- The stiffness matrix $L(G, p)$ is real symmetric. -/
theorem isSymm_stiffnessMatrix {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → EuclideanSpace ℝ (Fin d)) :
    (stiffnessMatrix G p).IsSymm := by
  rw [stiffnessMatrix_eq_mul_transpose, Matrix.IsSymm, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- The stiffness matrix $L(G, p)$ is Hermitian over $\mathbb{R}$. -/
theorem isHermitian_stiffnessMatrix {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → EuclideanSpace ℝ (Fin d)) :
    (stiffnessMatrix G p).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_stiffnessMatrix G p)

/-- Flattening a vertex-indexed family of Euclidean vectors $x \colon V \to \mathbb{R}^d$ into a
coordinate vector $V \times \mathrm{Fin}\,d \to \mathbb{R}$. -/
def blockFlatten {V : Type*} {d : ℕ} (x : V → EuclideanSpace ℝ (Fin d)) :
    V × Fin d → ℝ :=
  fun wk ↦ x wk.1 wk.2

/-- Coordinate evaluation of `PaperLib.EuclideanGeometry.blockFlatten`. -/
theorem blockFlatten_apply {V : Type*} {d : ℕ} (x : V → EuclideanSpace ℝ (Fin d))
    (wk : V × Fin d) :
    blockFlatten x wk = x wk.1 wk.2 := by
  rfl

/-- Unflattening a coordinate vector $v \colon V \times \mathrm{Fin}\,d \to \mathbb{R}$ into a
vertex-indexed family $V \to \mathbb{R}^d$. -/
def blockUnflatten {V : Type*} {d : ℕ} (v : V × Fin d → ℝ) :
    V → EuclideanSpace ℝ (Fin d) :=
  fun u ↦ WithLp.toLp 2 fun k ↦ v (u, k)

/-- Coordinate evaluation of `PaperLib.EuclideanGeometry.blockUnflatten`. -/
theorem blockUnflatten_apply {V : Type*} {d : ℕ} (v : V × Fin d → ℝ)
    (u : V) (k : Fin d) :
    blockUnflatten v u k = v (u, k) := by
  rfl

/-- Unflattening the zero coordinate vector yields the zero vector at every vertex. -/
@[simp]
theorem blockUnflatten_zero {V : Type*} {d : ℕ} (u : V) :
    blockUnflatten (0 : V × Fin d → ℝ) u = 0 := by
  rfl

/-- Flattening after unflattening recovers the original coordinate vector. -/
@[simp]
theorem blockFlatten_blockUnflatten {V : Type*} {d : ℕ} (v : V × Fin d → ℝ) :
    blockFlatten (blockUnflatten v) = v := by
  rfl

/-- Unflattening after flattening recovers the original Euclidean vector family. -/
@[simp]
theorem blockUnflatten_blockFlatten {V : Type*} {d : ℕ}
    (x : V → EuclideanSpace ℝ (Fin d)) :
    blockUnflatten (blockFlatten x) = x := by
  rfl

/-- The dot product of flattened block vectors equals the sum of vertex-wise Euclidean inner
products. -/
@[simp]
theorem dotProduct_blockFlatten {V : Type*} [Fintype V] {d : ℕ}
    (x y : V → EuclideanSpace ℝ (Fin d)) :
    blockFlatten x ⬝ᵥ blockFlatten y = ∑ u : V, ⟪x u, y u⟫_ℝ := by
  simp only [dotProduct, blockFlatten_apply, Fintype.sum_prod_type, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

end RigidityAndStiffness

/-! ### 3. Action and Quadratic-Form Identities -/

section ActionAndQuadratic

/-- For any symmetric real-valued function $f$ on $\mathrm{Fin}\,n \times \mathrm{Fin}\,n$ vanishing
on the diagonal, the upper-triangular sum $\sum_{i < j} f(i, j)$ equals half of the full double
sum $\sum_{i, j} f(i, j)$. -/
theorem sum_Ioi_eq_half_sum_sum {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hsymm : ∀ i j, f i j = f j i) (hdiag : ∀ i, f i i = 0) :
    ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, f i j = 2⁻¹ * ∑ i : Fin n, ∑ j : Fin n, f i j := by
  have hsplit : ∀ i j : Fin n,
      f i j = (if i < j then f i j else 0) + (if i = j then f i j else 0) +
        (if j < i then f i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [hij, hij.ne, not_lt.mpr hij.le]
    · simp
    · simp [hij, hij.ne', not_lt.mpr hij.le]
  have hlt_sum : (∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0) =
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, f i j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
  have hgt_sum : (∑ i : Fin n, ∑ j : Fin n, if j < i then f i j else 0) =
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, f i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext i; simp) fun i _ ↦ hsymm i j
  have hdiag_sum : (∑ i : Fin n, ∑ j : Fin n, if i = j then f i j else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Finset.sum_ite_eq Finset.univ i]
    simp [hdiag i]
  have htot : (∑ i : Fin n, ∑ j : Fin n, f i j) =
      2 * ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, f i j := by
    calc (∑ i : Fin n, ∑ j : Fin n, f i j)
        = ∑ i : Fin n, ∑ j : Fin n,
            ((if i < j then f i j else 0) + (if i = j then f i j else 0) +
              (if j < i then f i j else 0)) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsplit i j
      _ = (∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0) +
            (∑ i : Fin n, ∑ j : Fin n, if i = j then f i j else 0) +
            (∑ i : Fin n, ∑ j : Fin n, if j < i then f i j else 0) := by
          simp only [Finset.sum_add_distrib]
      _ = 2 * ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, f i j := by
          rw [hlt_sum, hdiag_sum, hgt_sum]
          ring
  linarith

/-- On an edge $e = s(u, v)$ of $G$, the $e$-entry of $R(G, p)^T x$ equals
$\langle x_u - x_v, d_{uv} \rangle$. -/
theorem transpose_normalizedRigidityMatrix_mulVec_mk {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} (G : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin d))
    (x : V × Fin d → ℝ) {u v : V} (h : G.Adj u v) :
    ((normalizedRigidityMatrix G p)ᵀ *ᵥ x) ⟨s(u, v), h⟩ =
      ⟪blockUnflatten x u - blockUnflatten x v, normalizedEdgeDir p u v⟫_ℝ := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [Matrix.transpose_apply, normalizedRigidityMatrix_apply, normalizedRigidityCol_mk]
  rw [Finset.sum_comm]
  simp only [PiLp.inner_apply, PiLp.sub_apply, blockUnflatten_apply, RCLike.inner_apply,
    conj_trivial]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsum : (∑ w : V, ((if w = u then (1 : ℝ) else 0) - (if w = v then 1 else 0)) *
      normalizedEdgeDir p u v k * x (w, k)) =
      (∑ w : V, if w = u then normalizedEdgeDir p u v k * x (w, k) else 0) -
        (∑ w : V, if w = v then normalizedEdgeDir p u v k * x (w, k) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    split_ifs <;> ring
  rw [hsum, Finset.sum_ite_eq' Finset.univ u, Finset.sum_ite_eq' Finset.univ v]
  simp only [Finset.mem_univ, ↓reduceIte]
  ring

/-- The quadratic form of the stiffness matrix $L(G, p)$ is the sum of squared edge strain
projections $\sum_{e \in E(G)} (R(G, p)^T x)_e^2$. -/
theorem dotProduct_stiffnessMatrix_mulVec {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → EuclideanSpace ℝ (Fin d))
    (x : V × Fin d → ℝ) :
    x ⬝ᵥ (stiffnessMatrix G p *ᵥ x) =
      ∑ e : G.edgeSet, ((normalizedRigidityMatrix G p)ᵀ *ᵥ x) e ^ 2 := by
  rw [stiffnessMatrix_eq_mul_transpose, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.vecMul_transpose]
  simp [dotProduct, sq]

/-- The stiffness matrix $L(G, p)$ is positive semidefinite. -/
theorem posSemidef_stiffnessMatrix {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → EuclideanSpace ℝ (Fin d)) :
    (stiffnessMatrix G p).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_stiffnessMatrix G p)
    fun x ↦ ?_
  rw [star_trivial, dotProduct_stiffnessMatrix_mulVec]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private def orderedFinPair {n : ℕ} : Sym2 (Fin n) → Fin n × Fin n :=
  Sym2.lift ⟨fun i j ↦ if i ≤ j then (i, j) else (j, i), fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [hij.le, not_le.mpr hij]
    · rfl
    · simp [hij.le, not_le.mpr hij]⟩

private def topEdgeSetEquivSubtype (n : ℕ) :
    (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2) ≃
      (⊤ : SimpleGraph (Fin n)).edgeSet where
  toFun p := ⟨s(p.1.1, p.1.2), (⊤ : SimpleGraph (Fin n)).mem_edgeSet.mpr
    (ne_of_lt (Finset.mem_filter.mp p.2).2)⟩
  invFun e := ⟨orderedFinPair e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rcases e with ⟨e, he⟩
    induction e using Sym2.inductionOn with | _ i j =>
      have hij : i ≠ j := (⊤ : SimpleGraph (Fin n)).mem_edgeSet.mp he
      rcases lt_or_gt_of_ne hij with h | h
      · simpa [orderedFinPair, h.le] using h
      · simpa [orderedFinPair, not_le.mpr h] using h⟩⟩
  left_inv := fun ⟨⟨i, j⟩, hij⟩ ↦ Subtype.ext (by
    have hlt : i < j := (Finset.mem_filter.mp hij).2
    simp [orderedFinPair, hlt.le])
  right_inv e := by
    rcases e with ⟨e, he⟩
    induction e using Sym2.inductionOn with | _ i j =>
      have hij : i ≠ j := (⊤ : SimpleGraph (Fin n)).mem_edgeSet.mp he
      rcases lt_or_gt_of_ne hij with h | h
      · simp [orderedFinPair, h.le]
      · simp [orderedFinPair, not_le.mpr h, Sym2.eq_swap]

/-- For the complete graph on $\mathrm{Fin}\,n$, the stiffness quadratic form equals the ordered
sum $\sum_{i < j} \langle x_i - x_j, d_{ij} \rangle^2$. -/
theorem dotProduct_stiffnessMatrix_top_mulVec_lt {n d : ℕ}
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (x : Fin n × Fin d → ℝ) :
    x ⬝ᵥ (stiffnessMatrix (⊤ : SimpleGraph (Fin n)) p *ᵥ x) =
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
        ⟪blockUnflatten x i - blockUnflatten x j, normalizedEdgeDir p i j⟫_ℝ ^ 2 := by
  rw [dotProduct_stiffnessMatrix_mulVec, ← Equiv.sum_comp (topEdgeSetEquivSubtype n)]
  have hterm : ∀ q : (Finset.univ.filter fun q : Fin n × Fin n ↦ q.1 < q.2),
      ((normalizedRigidityMatrix (⊤ : SimpleGraph (Fin n)) p)ᵀ *ᵥ x)
          (topEdgeSetEquivSubtype n q) ^ 2 =
        ⟪blockUnflatten x q.1.1 - blockUnflatten x q.1.2,
          normalizedEdgeDir p q.1.1 q.1.2⟫_ℝ ^ 2 := fun q ↦ by
    congr 1
    exact transpose_normalizedRigidityMatrix_mulVec_mk _ p x _
  simp_rw [hterm]
  rw [Finset.sum_coe_sort (Finset.univ.filter fun q : Fin n × Fin n ↦ q.1 < q.2)
      (fun q : Fin n × Fin n ↦
        ⟪blockUnflatten x q.1 - blockUnflatten x q.2, normalizedEdgeDir p q.1 q.2⟫_ℝ ^ 2),
    Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl

/-- For the complete graph on $\mathrm{Fin}\,n$, the stiffness quadratic form equals
$\frac{1}{2} \sum_{i, j} \langle x_i - x_j, d_{ij} \rangle^2$. -/
theorem dotProduct_stiffnessMatrix_top_mulVec_half {n d : ℕ}
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (x : Fin n × Fin d → ℝ) :
    x ⬝ᵥ (stiffnessMatrix (⊤ : SimpleGraph (Fin n)) p *ᵥ x) =
      2⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
        ⟪blockUnflatten x i - blockUnflatten x j, normalizedEdgeDir p i j⟫_ℝ ^ 2 := by
  rw [dotProduct_stiffnessMatrix_top_mulVec_lt]
  refine sum_Ioi_eq_half_sum_sum _ (fun i j ↦ ?_) (fun i ↦ by simp)
  rw [show blockUnflatten x j - blockUnflatten x i = -(blockUnflatten x i - blockUnflatten x j)
    by abel, normalizedEdgeDir_symm p i j, inner_neg_left, inner_neg_right, neg_neg]

/-- Componentwise vertex-block action of $L(G, p)$:
$(L(G, p) x)_{u, k} = \sum_{v \sim u} \langle x_u - x_v, d_{uv} \rangle (d_{uv})_k$. -/
theorem stiffnessMatrix_mulVec_apply {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → EuclideanSpace ℝ (Fin d))
    (x : V × Fin d → ℝ) (u : V) (k : Fin d) :
    (stiffnessMatrix G p *ᵥ x) (u, k) =
      ∑ v ∈ G.neighborFinset u,
        ⟪blockUnflatten x u - blockUnflatten x v, normalizedEdgeDir p u v⟫_ℝ *
          normalizedEdgeDir p u v k := by
  rw [stiffnessMatrix_eq_mul_transpose, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
  simp only [normalizedRigidityMatrix_apply]
  rw [← Finset.sum_filter_of_ne (p := fun e : G.edgeSet ↦ u ∈ e.1) fun e _ hne ↦ by
    by_contra hu
    apply hne
    rcases e with ⟨e, _⟩
    induction e using Sym2.inductionOn with | _ a b =>
      simp only [Sym2.mem_iff, not_or] at hu
      simp [normalizedRigidityCol_mk, hu.1, hu.2]]
  symm
  refine Finset.sum_bij
    (fun v hv ↦ ⟨s(u, v), G.mem_edgeSet.mpr ((G.mem_neighborFinset u v).mp hv)⟩)
    (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left u v⟩)
    (fun v₁ _ v₂ _ h ↦ Sym2.congr_right.mp (Subtype.ext_iff.mp h))
    (fun e he ↦ ?_)
    (fun v hv ↦ ?_)
  · obtain ⟨_, hu⟩ := Finset.mem_filter.mp he
    refine ⟨Sym2.Mem.other' hu, (G.mem_neighborFinset u _).mpr ?_,
      Subtype.ext (Sym2.other_spec' hu)⟩
    rw [← G.mem_edgeSet, Sym2.other_spec' hu]
    exact e.2
  · have huv : G.Adj u v := (G.mem_neighborFinset u v).mp hv
    rw [transpose_normalizedRigidityMatrix_mulVec_mk G p x huv, normalizedRigidityCol_mk]
    simp [G.ne_of_adj huv, mul_comm]

/-- Componentwise vertex-block action of the complete-graph stiffness matrix $L(K_n, p)$:
$(L(K_n, p) x)_{i, k} = \sum_{j} \langle x_i - x_j, d_{ij} \rangle (d_{ij})_k$. -/
theorem stiffnessMatrix_top_mulVec_apply {n d : ℕ}
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (x : Fin n × Fin d → ℝ)
    (i : Fin n) (k : Fin d) :
    (stiffnessMatrix (⊤ : SimpleGraph (Fin n)) p *ᵥ x) (i, k) =
      ∑ j : Fin n,
        ⟪blockUnflatten x i - blockUnflatten x j, normalizedEdgeDir p i j⟫_ℝ *
          normalizedEdgeDir p i j k := by
  rw [stiffnessMatrix_mulVec_apply,
    ((⊤ : SimpleGraph (Fin n)).neighborFinset_eq_erase_univ i).mpr (fun _ h ↦ h)]
  have hi : ⟪blockUnflatten x i - blockUnflatten x i, normalizedEdgeDir p i i⟫_ℝ *
      normalizedEdgeDir p i i k = 0 := by
    simp
  rw [← add_zero (∑ j ∈ Finset.univ.erase i, _), ← hi]
  exact Finset.sum_erase_add Finset.univ (fun j ↦
    ⟪blockUnflatten x i - blockUnflatten x j, normalizedEdgeDir p i j⟫_ℝ *
      normalizedEdgeDir p i j k) (Finset.mem_univ i)

/-- Every vector in the range of the stiffness matrix $L(G, p)$ has zero vertex-block sum:
$\sum_{u \in V} (L(G, p) x)_{u, k} = 0$. -/
theorem sum_stiffnessMatrix_mulVec_eq_zero {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → EuclideanSpace ℝ (Fin d))
    (x : V × Fin d → ℝ) (k : Fin d) :
    ∑ u : V, (stiffnessMatrix G p *ᵥ x) (u, k) = 0 := by
  simp_rw [stiffnessMatrix_eq_mul_transpose, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct,
    normalizedRigidityMatrix_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  rw [← Finset.sum_mul]
  suffices hcol : ∑ u : V, normalizedRigidityCol p e.1 (u, k) = 0 by rw [hcol, zero_mul]
  rcases e with ⟨e, _⟩
  induction e using Sym2.inductionOn with | _ a b =>
    simp only [normalizedRigidityCol_mk, ← Finset.sum_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq' Finset.univ, Finset.mem_univ, ↓reduceIte, sub_self, zero_mul]

end ActionAndQuadratic

/-! ### 4. Euclidean Pairwise-Distance Identity -/

section PairwiseDistance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Half of the double sum of squared pairwise distances in a real inner product space:
$\frac{1}{2} \sum_{i, j} \|u_i - u_j\|^2 = n \sum_i \|u_i\|^2 - \bigl\|\sum_i u_i\bigr\|^2$. -/
theorem half_inner_sum_Ioi_norm_sub_sq {n : ℕ} (u : Fin n → E) :
    2⁻¹ * ∑ i : Fin n, ∑ j : Fin n, ‖u i - u j‖ ^ 2 =
      (n : ℝ) * ∑ i : Fin n, ‖u i‖ ^ 2 - ‖∑ i : Fin n, u i‖ ^ 2 := by
  have h1 : (∑ i : Fin n, ∑ _j : Fin n, ‖u i‖ ^ 2) = (n : ℝ) * ∑ i : Fin n, ‖u i‖ ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  have h2 : (∑ i : Fin n, ∑ j : Fin n, 2 * ⟪u i, u j⟫_ℝ) = 2 * ‖∑ i : Fin n, u i‖ ^ 2 := by
    simp_rw [← Finset.mul_sum]
    congr 1
    simp_rw [← inner_sum, ← sum_inner, real_inner_self_eq_norm_sq]
  have h3 : (∑ _i : Fin n, ∑ j : Fin n, ‖u j‖ ^ 2) = (n : ℝ) * ∑ i : Fin n, ‖u i‖ ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hdouble : (∑ i : Fin n, ∑ j : Fin n, ‖u i - u j‖ ^ 2) =
      2 * ((n : ℝ) * ∑ i : Fin n, ‖u i‖ ^ 2 - ‖∑ i : Fin n, u i‖ ^ 2) := by
    simp_rw [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, h3]
    ring
  linarith

/-- Pairwise distance identity in any real inner product space:
$\sum_{i < j} \|u_i - u_j\|^2 = n \sum_i \|u_i\|^2 - \bigl\|\sum_i u_i\bigr\|^2$. -/
theorem inner_sum_Ioi_norm_sub_sq {n : ℕ} (u : Fin n → E) :
    ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ‖u i - u j‖ ^ 2 =
      (n : ℝ) * ∑ i : Fin n, ‖u i‖ ^ 2 - ‖∑ i : Fin n, u i‖ ^ 2 := by
  rw [sum_Ioi_eq_half_sum_sum _ (fun i j ↦ by rw [norm_sub_rev]) (fun i ↦ by simp)]
  exact half_inner_sum_Ioi_norm_sub_sq u

end PairwiseDistance

end PaperLib.EuclideanGeometry

/-! ### 5. Variational Rayleigh Spectral Criterion for Real Symmetric Matrices -/

namespace PaperLib.Matrix.IsSymm

private lemma dotProduct_self_pos_of_ne_zero {α : Type*} [Fintype α] {w : α → ℝ} (hw : w ≠ 0) :
    0 < w ⬝ᵥ w := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (w j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

private lemma dotProduct_self_eq_zero_iff {α : Type*} [Fintype α] {w : α → ℝ} :
    w ⬝ᵥ w = 0 ↔ w = 0 :=
  ⟨fun h ↦ by_contra fun hw ↦ (dotProduct_self_pos_of_ne_zero hw).ne' h,
    fun h ↦ by simp [h]⟩

private lemma hasEigenvalue_toEuclideanLin_of_mulVec {α : Type*} [Fintype α] [DecidableEq α]
    {A : _root_.Matrix α α ℝ} {μ : ℝ} {w : α → ℝ} (hw : w ≠ 0) (heig : A *ᵥ w = μ • w) :
    Module.End.HasEigenvalue (_root_.Matrix.toEuclideanLin A) μ := by
  let w₀ : EuclideanSpace ℝ α := WithLp.toLp 2 w
  have hw₀ : w₀ ≠ 0 := fun h ↦ hw (congrArg WithLp.ofLp h)
  have hmem : w₀ ∈ Module.End.eigenspace (_root_.Matrix.toEuclideanLin A) μ := by
    rw [Module.End.mem_eigenspace_iff]
    ext i
    simpa [w₀, _root_.Matrix.toLpLin_apply] using congrFun heig i
  exact Module.End.hasEigenvalue_of_hasEigenvector ⟨hmem, hw₀⟩

private lemma exists_eigenvector_of_eigenvalues₀ {α : Type*} [Fintype α] [DecidableEq α]
    {A : _root_.Matrix α α ℝ} (hHerm : A.IsHermitian) (i : Fin (Fintype.card α)) :
    ∃ w : α → ℝ, w ≠ 0 ∧ A *ᵥ w = hHerm.eigenvalues₀ i • w := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card α))
  refine ⟨⇑(_root_.Matrix.IsHermitian.eigenvectorBasis hHerm (e i)),
    (WithLp.ofLp_eq_zero 2).ne.2
      ((_root_.Matrix.IsHermitian.eigenvectorBasis hHerm).orthonormal.ne_zero (e i)), ?_⟩
  simpa [_root_.Matrix.IsHermitian.eigenvalues, e] using
    _root_.Matrix.IsHermitian.mulVec_eigenvectorBasis hHerm (e i)

/-- **Variational Rayleigh spectral dichotomy and simplicity**: if $A$ is real symmetric, $v \ne 0$
satisfies $A v = \lambda_1 v$, and $x^T A x \le \alpha_0 \|x\|^2$ for all $x \perp v$ with
$\alpha_0 < \lambda_1$, then:
1. every real eigenvalue $\mu$ of $A$ satisfies $\mu = \lambda_1$ or $\mu \le \alpha_0$;
2. the $\lambda_1$-eigenspace of `Matrix.toEuclideanLin A` has dimension $1$;
3. $\lambda_1$ has multiplicity $1$ as a root of `A.charpoly`. -/
theorem eigenvalues_or_le_of_eigenvector_rayleigh
    {α : Type*} [Fintype α] [DecidableEq α] {A : _root_.Matrix α α ℝ} (hA : A.IsSymm)
    {v : α → ℝ} (hv : v ≠ 0) {lam₁ α₀ : ℝ} (heig : A *ᵥ v = lam₁ • v)
    (hray : ∀ x : α → ℝ, x ⬝ᵥ v = 0 → x ⬝ᵥ (A *ᵥ x) ≤ α₀ * (x ⬝ᵥ x))
    (hlt : α₀ < lam₁) :
    (∀ μ : ℝ, ∀ w : α → ℝ, w ≠ 0 → A *ᵥ w = μ • w → μ = lam₁ ∨ μ ≤ α₀) ∧
      Module.finrank ℝ (Module.End.eigenspace (_root_.Matrix.toEuclideanLin A) lam₁) = 1 ∧
      Multiset.count lam₁ A.charpoly.roots = 1 := by
  have hpart1 : ∀ μ : ℝ, ∀ w : α → ℝ, w ≠ 0 → A *ᵥ w = μ • w → μ = lam₁ ∨ μ ≤ α₀ := by
    intro μ w hw hweq
    by_cases hμ : μ = lam₁
    · exact Or.inl hμ
    · right
      have horth : w ⬝ᵥ v = 0 := by
        have hsym : lam₁ * (w ⬝ᵥ v) = μ * (w ⬝ᵥ v) := calc
          lam₁ * (w ⬝ᵥ v) = w ⬝ᵥ (lam₁ • v) := by rw [dotProduct_smul, smul_eq_mul]
          _ = w ⬝ᵥ (A *ᵥ v) := by rw [heig]
          _ = (w ᵥ* A) ⬝ᵥ v := _root_.Matrix.dotProduct_mulVec w A v
          _ = (Aᵀ *ᵥ w) ⬝ᵥ v := by rw [_root_.Matrix.mulVec_transpose]
          _ = (A *ᵥ w) ⬝ᵥ v := by rw [hA.eq]
          _ = (μ • w) ⬝ᵥ v := by rw [hweq]
          _ = μ * (w ⬝ᵥ v) := by rw [smul_dotProduct, smul_eq_mul]
        have hdiff : (lam₁ - μ) * (w ⬝ᵥ v) = 0 := by linarith
        exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (Ne.symm hμ))
      have hq := hray w horth
      rw [hweq, dotProduct_smul, smul_eq_mul] at hq
      exact le_of_mul_le_mul_right hq (dotProduct_self_pos_of_ne_zero hw)
  have hpart2 :
      Module.finrank ℝ (Module.End.eigenspace (_root_.Matrix.toEuclideanLin A) lam₁) = 1 := by
    let v₀ : EuclideanSpace ℝ α := WithLp.toLp 2 v
    have hv₀ : v₀ ≠ 0 := fun h ↦ hv (congrArg WithLp.ofLp h)
    have hspace : Module.End.eigenspace (_root_.Matrix.toEuclideanLin A) lam₁ =
        Submodule.span ℝ {v₀} := by
      apply le_antisymm
      · intro u hu
        rw [Module.End.mem_eigenspace_iff] at hu
        have hueq : A *ᵥ u.ofLp = lam₁ • u.ofLp := by
          ext i
          simpa [_root_.Matrix.toLpLin_apply] using congrFun (congrArg WithLp.ofLp hu) i
        let c : ℝ := (u.ofLp ⬝ᵥ v) / (v ⬝ᵥ v)
        let x : α → ℝ := u.ofLp - c • v
        have hvv : v ⬝ᵥ v ≠ 0 := (dotProduct_self_pos_of_ne_zero hv).ne'
        have hx_orth : x ⬝ᵥ v = 0 := by
          simp only [x, c, sub_dotProduct, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hvv,
            sub_self]
        have hx_eig : A *ᵥ x = lam₁ • x := by
          simp only [x, _root_.Matrix.mulVec_sub, _root_.Matrix.mulVec_smul, hueq, heig, smul_sub,
            smul_comm lam₁ c v]
        have hq := hray x hx_orth
        rw [hx_eig, dotProduct_smul, smul_eq_mul] at hq
        have hx_sq_le : x ⬝ᵥ x ≤ 0 := by nlinarith
        have hx_nonneg : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
        have hx_zero : x = 0 := dotProduct_self_eq_zero_iff.mp (le_antisymm hx_sq_le hx_nonneg)
        have hu_eq : u = c • v₀ := by
          ext i
          have hxi : u.ofLp i - (c • v) i = 0 := congrFun hx_zero i
          simpa [v₀, Pi.smul_apply, smul_eq_mul] using sub_eq_zero.mp hxi
        rw [hu_eq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v₀))
      · rw [Submodule.span_singleton_le_iff_mem, Module.End.mem_eigenspace_iff]
        ext i
        simpa [v₀, _root_.Matrix.toLpLin_apply] using congrFun heig i
    rw [hspace, finrank_span_singleton hv₀]
  refine ⟨hpart1, hpart2, ?_⟩
  have hHerm : A.IsHermitian := _root_.Matrix.isHermitian_iff_isSymm.mpr hA
  have hT : (_root_.Matrix.toEuclideanLin A).IsSymmetric :=
    _root_.Matrix.isSymmetric_toEuclideanLin_iff.mpr hHerm
  rw [_root_.Matrix.IsHermitian.roots_charpoly_eq_eigenvalues₀ hHerm, Multiset.count_map]
  simp only [Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq]
  have hcard_eq : (Finset.univ.val.filter fun x ↦ lam₁ = hHerm.eigenvalues₀ x).card =
      Finset.card {i : Fin (Fintype.card α) |
        hT.eigenvalues finrank_euclideanSpace i = lam₁} := by
    rw [← Finset.filter_val]
    change (Finset.univ.filter fun x ↦ lam₁ = hHerm.eigenvalues₀ x).card = _
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_comm]
    rfl
  exact hcard_eq.trans ((hT.card_filter_eigenvalues_eq finrank_euclideanSpace lam₁).trans hpart2)

private lemma eigenvalues₀_zero_eq_aux
    {α : Type*} [Fintype α] [DecidableEq α] {A : _root_.Matrix α α ℝ} (hA : A.IsSymm)
    {v : α → ℝ} (hv : v ≠ 0) {lam₁ α₀ : ℝ} (heig : A *ᵥ v = lam₁ • v)
    (hray : ∀ x : α → ℝ, x ⬝ᵥ v = 0 → x ⬝ᵥ (A *ᵥ x) ≤ α₀ * (x ⬝ᵥ x))
    (hlt : α₀ < lam₁) (hpos : 0 < Fintype.card α) :
    (_root_.Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues₀ ⟨0, hpos⟩ = lam₁ := by
  have hHerm : A.IsHermitian := _root_.Matrix.isHermitian_iff_isSymm.mpr hA
  have hT : (_root_.Matrix.toEuclideanLin A).IsSymmetric :=
    _root_.Matrix.isSymmetric_toEuclideanLin_iff.mpr hHerm
  obtain ⟨i₀, hi₀⟩ := hT.exists_eigenvalues_eq finrank_euclideanSpace
    (hasEigenvalue_toEuclideanLin_of_mulVec hv heig)
  have hle : lam₁ ≤ hHerm.eigenvalues₀ ⟨0, hpos⟩ := by
    change lam₁ ≤ hT.eigenvalues finrank_euclideanSpace ⟨0, hpos⟩
    rw [← hi₀]
    exact hT.eigenvalues_antitone finrank_euclideanSpace (Fin.mk_le_mk.mpr (Nat.zero_le _))
  obtain ⟨w, hw, hweq⟩ := exists_eigenvector_of_eigenvalues₀ hHerm ⟨0, hpos⟩
  rcases (eigenvalues_or_le_of_eigenvector_rayleigh hA hv heig hray hlt).1 _ w hw hweq with
    heq | hle_α₀
  · exact heq
  · linarith

/-- Under the hypotheses of `PaperLib.Matrix.IsSymm.eigenvalues_or_le_of_eigenvector_rayleigh`,
the largest sorted eigenvalue of $A$ equals $\lambda_1$. -/
theorem eigenvalues₀_zero_eq_of_eigenvector_rayleigh
    {α : Type*} [Fintype α] [DecidableEq α] {A : _root_.Matrix α α ℝ} (hA : A.IsSymm)
    {v : α → ℝ} (hv : v ≠ 0) {lam₁ α₀ : ℝ} (heig : A *ᵥ v = lam₁ • v)
    (hray : ∀ x : α → ℝ, x ⬝ᵥ v = 0 → x ⬝ᵥ (A *ᵥ x) ≤ α₀ * (x ⬝ᵥ x))
    (hlt : α₀ < lam₁)
    (hpos : 0 < Fintype.card α :=
      Fintype.card_pos_iff.mpr (Exists.elim (Function.ne_iff.mp hv) fun a _ ↦ ⟨a⟩)) :
    (_root_.Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues₀ ⟨0, hpos⟩ = lam₁ :=
  eigenvalues₀_zero_eq_aux hA hv heig hray hlt hpos

/-- Under the hypotheses of `PaperLib.Matrix.IsSymm.eigenvalues_or_le_of_eigenvector_rayleigh`,
every sorted eigenvalue of $A$ at a positive index $i > 0$ is at most $\alpha_0$. -/
theorem eigenvalues₀_le_of_eigenvector_rayleigh
    {α : Type*} [Fintype α] [DecidableEq α] {A : _root_.Matrix α α ℝ} (hA : A.IsSymm)
    {v : α → ℝ} (hv : v ≠ 0) {lam₁ α₀ : ℝ} (heig : A *ᵥ v = lam₁ • v)
    (hray : ∀ x : α → ℝ, x ⬝ᵥ v = 0 → x ⬝ᵥ (A *ᵥ x) ≤ α₀ * (x ⬝ᵥ x))
    (hlt : α₀ < lam₁) (i : Fin (Fintype.card α)) (hi : 0 < i.val) :
    (_root_.Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues₀ i ≤ α₀ := by
  have hHerm : A.IsHermitian := _root_.Matrix.isHermitian_iff_isSymm.mpr hA
  have hT : (_root_.Matrix.toEuclideanLin A).IsSymmetric :=
    _root_.Matrix.isSymmetric_toEuclideanLin_iff.mpr hHerm
  have hpos : 0 < Fintype.card α := lt_trans hi i.2
  have h0 : hHerm.eigenvalues₀ ⟨0, hpos⟩ = lam₁ :=
    eigenvalues₀_zero_eq_aux hA hv heig hray hlt hpos
  have hcard : Finset.card {j : Fin (Fintype.card α) |
      (hT.eigenvalues finrank_euclideanSpace j : ℝ) = lam₁} = 1 :=
    (hT.card_filter_eigenvalues_eq finrank_euclideanSpace lam₁).trans
      (eigenvalues_or_le_of_eigenvector_rayleigh hA hv heig hray hlt).2.1
  obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hcard
  have h0_mem :
      ⟨0, hpos⟩ ∈ ({j : Fin (Fintype.card α) |
        (hT.eigenvalues finrank_euclideanSpace j : ℝ) = lam₁} : Finset _) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact h0
  rw [hj₀, Finset.mem_singleton] at h0_mem
  have hi_ne : i ≠ ⟨0, hpos⟩ := fun h ↦ by simp [h] at hi
  have hi_not_mem :
      i ∉ ({j : Fin (Fintype.card α) |
        (hT.eigenvalues finrank_euclideanSpace j : ℝ) = lam₁} : Finset _) := by
    rw [hj₀, Finset.mem_singleton, ← h0_mem]
    exact hi_ne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi_not_mem
  obtain ⟨w, hw, hweq⟩ := exists_eigenvector_of_eigenvalues₀ hHerm i
  exact (eigenvalues_or_le_of_eigenvector_rayleigh hA hv heig hray hlt).1 _ w hw hweq
    |>.resolve_left hi_not_mem

/-- If in addition to the hypotheses of
`PaperLib.Matrix.IsSymm.eigenvalues_or_le_of_eigenvector_rayleigh`, $\alpha_0$ is an eigenvalue
of $A$, then $|\alpha| > 1$ and the second largest sorted eigenvalue of $A$ equals $\alpha_0$. -/
theorem eigenvalues₀_one_eq_of_eigenvector_rayleigh
    {α : Type*} [Fintype α] [DecidableEq α] {A : _root_.Matrix α α ℝ} (hA : A.IsSymm)
    {v : α → ℝ} (hv : v ≠ 0) {lam₁ α₀ : ℝ} (heig : A *ᵥ v = lam₁ • v)
    (hray : ∀ x : α → ℝ, x ⬝ᵥ v = 0 → x ⬝ᵥ (A *ᵥ x) ≤ α₀ * (x ⬝ᵥ x))
    (hlt : α₀ < lam₁) (hex : ∃ w : α → ℝ, w ≠ 0 ∧ A *ᵥ w = α₀ • w) :
    ∃ hlt1 : 1 < Fintype.card α,
      (_root_.Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues₀ ⟨1, hlt1⟩ = α₀ := by
  have hHerm : A.IsHermitian := _root_.Matrix.isHermitian_iff_isSymm.mpr hA
  have hT : (_root_.Matrix.toEuclideanLin A).IsSymmetric :=
    _root_.Matrix.isSymmetric_toEuclideanLin_iff.mpr hHerm
  obtain ⟨w, hw, hweq⟩ := hex
  obtain ⟨i₁, hi₁⟩ := hT.exists_eigenvalues_eq finrank_euclideanSpace
    (hasEigenvalue_toEuclideanLin_of_mulVec hw hweq)
  have hpos : 0 < Fintype.card α := lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) i₁.2
  have hi₁_ne : i₁.val ≠ 0 := by
    intro h0
    have hi₁_eq : i₁ = ⟨0, hpos⟩ := Fin.ext h0
    have h0_eq : hHerm.eigenvalues₀ ⟨0, hpos⟩ = lam₁ :=
      eigenvalues₀_zero_eq_aux hA hv heig hray hlt hpos
    have hi₁_eq_α₀ : hHerm.eigenvalues₀ ⟨0, hpos⟩ = α₀ := by
      change hT.eigenvalues finrank_euclideanSpace ⟨0, hpos⟩ = α₀
      rw [← hi₁_eq]
      exact hi₁
    linarith
  have hi₁_pos : 0 < i₁.val := Nat.pos_of_ne_zero hi₁_ne
  have hlt1 : 1 < Fintype.card α := lt_of_le_of_lt hi₁_pos i₁.2
  refine ⟨hlt1, le_antisymm
    (eigenvalues₀_le_of_eigenvector_rayleigh hA hv heig hray hlt ⟨1, hlt1⟩ Nat.one_pos) ?_⟩
  change α₀ ≤ hT.eigenvalues finrank_euclideanSpace ⟨1, hlt1⟩
  rw [← hi₁]
  exact hT.eigenvalues_antitone finrank_euclideanSpace (Fin.mk_le_mk.mpr hi₁_pos)

end PaperLib.Matrix.IsSymm
