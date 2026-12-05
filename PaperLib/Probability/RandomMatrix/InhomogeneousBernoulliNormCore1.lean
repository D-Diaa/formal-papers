module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Sym.Sym2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

namespace PaperLib.Probability.RandomMatrix.InhomogeneousBernoulliNorm

/-!
# Spectral Norm Bound for Inhomogeneous Symmetric Random Matrices (Core I)

This module provides foundational matrix, combinatorial, and finite Rademacher tools
for the trace-moment method on symmetric random matrices:

1. **Symmetric matrix trace-norm bounds and parameters**: inequalities relating
   `‖A‖ ^ (2 * p)` and `Tr(A ^ (2 * p))`, unordered-pair entry extraction `upperEntry`,
   and the row-variance parameters `maxRowVar` and `bernoulliMaxRowStd`.
2. **Closed walks, canonical shapes, and tree-weight peeling**: trace expansion into
   closed walks, even and canonical walks (`IsEvenWalk`, `IsCanonicalWalk`), unique
   canonicalization (`existsUnique_canonical_factorization`), parent-tree discovery,
   and the tree-weight peeling bound (`sum_tree_weights_le`).
3. **Finite Rademacher averages and `1/4`-net ingredients**: symmetric Rademacher
   matrices `radMatrix` and uniform averages `radAvg`, the trace lower bound
   `sum_canonicalEvenWalkCount_mul_pow_le_radAvg_trace`, Hoeffding MGF and even-moment
   bounds for Rademacher linear forms (`radAvg_exp_linear_le`,
   `radAvg_linear_pow_two_mul_le`), and existence of a `1/4`-net of cardinality at most
   `9 ^ d` on the closed unit ball (`exists_quarter_net_closedBall`).
-/

/-! ### Section 1: Symmetric Matrix Entry Extraction, Trace-Norm Bounds, and Parameters -/

/-- For a real symmetric matrix `A` and `p ≥ 1`, `‖A‖ ^ (2 * p) ≤ Tr(A ^ (2 * p))`. -/
lemma opNorm_pow_two_mul_le_trace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (p : ℕ) (hp : 1 ≤ p) : ‖A‖ ^ (2 * p) ≤ (A ^ (2 * p)).trace := by
  by_cases hn : n = 0
  · subst hn
    have hA0 : A = 0 := Subsingleton.elim _ _
    subst hA0
    simp [show 2 * p ≠ 0 by omega]
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  set U := hH.eigenvectorUnitary
  set D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)
  have hspec : A = Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U D :=
    hH.spectral_theorem
  have htr : (A ^ (2 * p)).trace = ∑ i, (hH.eigenvalues i) ^ (2 * p) := by
    have hpow : A ^ (2 * p) =
        Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U (D ^ (2 * p)) := by
      rw [hspec, map_pow]
    rw [hpow, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm, ← mul_assoc,
      Unitary.coe_star_mul_self, one_mul]
    simp [D, Matrix.diagonal_pow, Matrix.trace_diagonal]
  have hnorm : ‖A‖ = ‖D‖ := by
    rw [hspec, Unitary.conjStarAlgAut_apply]
    change ‖(U : Matrix (Fin n) (Fin n) ℝ) * D *
      ((star U : unitary _) : Matrix (Fin n) (Fin n) ℝ)‖ = ‖D‖
    rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i => |hH.eigenvalues i|)
  have hM : 0 ≤ M :=
    Finset.le_sup'_of_le _ (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hn⟩) (abs_nonneg _)
  have hD_le : ‖D‖ ≤ M := by
    rw [Matrix.l2_opNorm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ hM
    intro x
    change ‖Matrix.toEuclideanLin D x‖ ≤ M * ‖x‖
    have hsq : ‖Matrix.toEuclideanLin D x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have hi : |hH.eigenvalues i| ≤ M :=
        Finset.le_sup' (fun j => |hH.eigenvalues j|) (Finset.mem_univ i)
      have hmul : (Matrix.toEuclideanLin D x) i = hH.eigenvalues i * x i := by
        simp [D, Matrix.toEuclideanLin, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
      rw [hmul, Real.norm_eq_abs, abs_mul, mul_pow, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hi 2) (sq_nonneg _)
    nlinarith [norm_nonneg (Matrix.toEuclideanLin D x), mul_nonneg hM (norm_nonneg x)]
  obtain ⟨i₀, -, hi₀⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => |hH.eigenvalues i|)
  have hA_le : ‖A‖ ≤ M := hnorm ▸ hD_le
  calc ‖A‖ ^ (2 * p)
      ≤ M ^ (2 * p) := pow_le_pow_left₀ (norm_nonneg _) hA_le _
    _ = |hH.eigenvalues i₀| ^ (2 * p) := by rw [show M = |hH.eigenvalues i₀| from hi₀]
    _ = (hH.eigenvalues i₀) ^ (2 * p) := by rw [pow_mul, sq_abs, ← pow_mul]
    _ ≤ ∑ i, (hH.eigenvalues i) ^ (2 * p) :=
        Finset.single_le_sum (f := fun i => (hH.eigenvalues i) ^ (2 * p))
          (fun i _ => by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _) (Finset.mem_univ i₀)
    _ = (A ^ (2 * p)).trace := htr.symm

/-- For a real symmetric matrix `A` and `p : ℕ`, `Tr(A ^ (2 * p)) ≤ n * ‖A‖ ^ (2 * p)`. -/
lemma trace_pow_two_mul_le_card_mul_opNorm_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsSymm) (p : ℕ) : (A ^ (2 * p)).trace ≤ (n : ℝ) * ‖A‖ ^ (2 * p) := by
  have hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  have hpow : A ^ (2 * p) =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) hH.eigenvectorUnitary
        (Matrix.diagonal (fun i => hH.eigenvalues i ^ (2 * p))) := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [← map_pow, Matrix.diagonal_pow]
    rfl
  have htr : (A ^ (2 * p)).trace = ∑ i, hH.eigenvalues i ^ (2 * p) := by
    rw [hpow, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
      Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal]
  have h_eig_le : ∀ i : Fin n, |hH.eigenvalues i| ≤ ‖A‖ := by
    intro i
    let v := hH.eigenvectorBasis i
    have hv_eig : A.toEuclideanLin v = hH.eigenvalues i • v := by
      ext j
      simpa [Matrix.toEuclideanLin,
          Matrix.toLin_apply] using congr_fun (hH.mulVec_eigenvectorBasis i) j
    have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
    have h1 : ‖A.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖ :=
      A.toEuclideanLin.toContinuousLinearMap.le_opNorm v
    rw [hv_eig, norm_smul, Real.norm_eq_abs, hv_norm, mul_one, mul_one] at h1
    exact h1
  calc (A ^ (2 * p)).trace
      = ∑ i : Fin n, hH.eigenvalues i ^ (2 * p) := htr
    _ ≤ ∑ _i : Fin n, ‖A‖ ^ (2 * p) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← (even_two_mul p).pow_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h_eig_le i) (2 * p)
    _ = (n : ℝ) * ‖A‖ ^ (2 * p) := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- The canonical entry of a matrix indexed by an unordered pair `s(i, j) : Sym2 (Fin n)`,
evaluated at `(min i j, max i j)`. For any symmetric matrix `A`, `upperEntry A s(i, j) = A i j`. -/
def upperEntry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Sym2 (Fin n) → ℝ :=
  Sym2.lift ⟨fun i j => A (min i j) (max i j), fun i j => by dsimp; rw [min_comm, max_comm]⟩

/-- For a symmetric matrix `A`, `upperEntry A s(i, j) = A i j`. -/
lemma upperEntry_mk_of_isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (i j : Fin n) : upperEntry A s(i, j) = A i j := by
  change A (min i j) (max i j) = A i j
  rcases le_total i j with hij | hji
  · simp [min_eq_left hij, max_eq_right hij]
  · simp [min_eq_right hji, max_eq_left hji, hA.apply i j]

/-- Maximum row root-sum-of-squares parameter `σ = (max_i ∑_j v_{ij}^2)^{1/2}`
for an `n × n` variance-profile matrix `v` (returning `0` when `n = 0`). -/
noncomputable def maxRowVar {n : ℕ} (v : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if h : 0 < n then
    Real.sqrt
      (Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp h))
        (fun i => ∑ j : Fin n, (v i j) ^ 2))
  else 0

/-- `maxRowVar v` is nonnegative. -/
lemma maxRowVar_nonneg {n : ℕ} (v : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ maxRowVar v := by
  unfold maxRowVar
  split_ifs
  · exact Real.sqrt_nonneg _
  · exact le_rfl

/-- Every row sum of squares `∑_j v_{ij}^2` is bounded by `(maxRowVar v)^2`. -/
lemma sum_sq_le_maxRowVar_sq {n : ℕ} (v : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    ∑ j : Fin n, (v i j) ^ 2 ≤ (maxRowVar v) ^ 2 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i)
  unfold maxRowVar
  rw [dite_eq_left hn]
  have hnonneg :
      0 ≤ Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
        (fun i => ∑ j : Fin n, (v i j) ^ 2) := by
    calc
      (0 : ℝ) ≤ ∑ j : Fin n, (v i j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg (v i j)
      _ ≤ _ := Finset.le_sup' (fun i => ∑ j : Fin n, (v i j) ^ 2) (Finset.mem_univ i)
  rw [Real.sq_sqrt hnonneg]
  exact Finset.le_sup' (fun i => ∑ j : Fin n, (v i j) ^ 2) (Finset.mem_univ i)

/-- Maximum row standard deviation parameter `(max_i ∑_j p_{ij}(1 - p_{ij}))^{1/2}`
for an `n × n` symmetric Bernoulli probability matrix `p` (returning `0` when `n = 0`). -/
noncomputable def bernoulliMaxRowStd {n : ℕ} (p : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if h : 0 < n then
    Real.sqrt
      (Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp h))
        (fun i => ∑ j : Fin n, p i j * (1 - p i j)))
  else 0

/-- `bernoulliMaxRowStd p` is nonnegative. -/
lemma bernoulliMaxRowStd_nonneg {n : ℕ} (p : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ bernoulliMaxRowStd p := by
  unfold bernoulliMaxRowStd
  split_ifs
  · exact Real.sqrt_nonneg _
  · exact le_rfl

/-! ### Section 2: Closed Walks, Canonical Shapes, and Trace Expansion -/

/-- Cyclic successor on `Fin k` for `k > 0`. -/
def nextIdx {k : ℕ} (hk : 0 < k) (t : Fin k) : Fin k :=
  ⟨(t.1 + 1) % k, Nat.mod_lt _ hk⟩

/-- The undirected edge traversed at step `t` of a closed walk `u : Fin k → Fin n`. -/
def walkEdge {k n : ℕ} (hk : 0 < k) (u : Fin k → Fin n) (t : Fin k) : Sym2 (Fin n) :=
  s(u t, u (nextIdx hk t))

/-- The set of distinct undirected edges traversed by a closed walk `u`. -/
def walkEdgeSet {k n : ℕ} (hk : 0 < k) (u : Fin k → Fin n) : Finset (Sym2 (Fin n)) :=
  Finset.univ.image (walkEdge hk u)

/-- The multiplicity of an undirected edge `e` in a closed walk `u`. -/
def walkEdgeMult {k n : ℕ} (hk : 0 < k) (u : Fin k → Fin n) (e : Sym2 (Fin n)) : ℕ :=
  (Finset.univ.filter fun t => walkEdge hk u t = e).card

/-- The set of distinct vertices visited by a closed walk `u`. -/
def walkVertSet {k n : ℕ} (u : Fin k → Fin n) : Finset (Fin n) :=
  Finset.univ.image u

/-- A closed walk is even if every undirected edge is traversed an even number of times. -/
def IsEvenWalk {k n : ℕ} (hk : 0 < k) (u : Fin k → Fin n) : Prop :=
  ∀ e : Sym2 (Fin n), Even (walkEdgeMult hk u e)

instance instDecidablePredIsEvenWalk {k n : ℕ} (hk : 0 < k) :
    DecidablePred (IsEvenWalk (n := n) hk) := fun _u =>
  Fintype.decidableForallFintype

/-- A closed walk `s : Fin k → Fin m` is canonical if it is surjective onto `Fin m` and
visits vertices in first-appearance order: before visiting `s t`, every smaller vertex
`j < s t` has already been visited at some earlier step `r < t`. -/
def IsCanonicalWalk {k m : ℕ} (s : Fin k → Fin m) : Prop :=
  Function.Surjective s ∧ ∀ t : Fin k, ∀ j : Fin m, j < s t → ∃ r : Fin k, r < t ∧ s r = j

instance instDecidablePredIsCanonicalWalk {k m : ℕ} :
    DecidablePred (IsCanonicalWalk (k := k) (m := m)) := fun s =>
  inferInstanceAs (Decidable ((∀ j : Fin m, ∃ t : Fin k, s t = j) ∧ _))

/-- The number of canonical even closed walks of length `2 * p` on `m` distinct vertices. -/
def canonicalEvenWalkCount (p m : ℕ) : ℕ :=
  if hp : 0 < p then
    (Finset.univ.filter fun s : Fin (2 * p) → Fin m =>
      IsCanonicalWalk s ∧ IsEvenWalk (by omega : 0 < 2 * p) s).card
  else 0

/-- Trace expansion of `A ^ k` as a sum over closed walks of length `k ≥ 1`. -/
lemma trace_pow_eq_sum_walks {n k : ℕ} (hk : 0 < k) (A : Matrix (Fin n) (Fin n) ℝ) :
    (A ^ k).trace = ∑ u : Fin k → Fin n, ∏ t : Fin k, A (u t) (u (nextIdx hk t)) := by
  let cons : ∀ {m : ℕ}, Fin n → (Fin m → Fin n) → Fin (m + 1) → Fin n :=
    fun {m} i v => Fin.cons (α := fun _ => Fin n) i v
  let snoc : ∀ {m : ℕ}, (Fin m → Fin n) → Fin n → Fin (m + 1) → Fin n :=
    fun {m} v j t => if h : t.1 < m then v ⟨t.1, h⟩ else j
  have hcons_zero : ∀ {m : ℕ} (i : Fin n) (v : Fin m → Fin n),
      cons i v 0 = i := fun i v => by simp [cons]
  have hcons_succ : ∀ {m : ℕ} (i : Fin n) (v : Fin m → Fin n) (r : Fin m),
      cons i v r.succ = v r := fun i v r => by simp [cons]
  have hsnoc_castSucc : ∀ {m : ℕ} (v : Fin m → Fin n) (j : Fin n) (r : Fin m),
      snoc v j r.castSucc = v r := fun v j r => by simp [snoc]
  have hsnoc_last : ∀ {m : ℕ} (v : Fin m → Fin n) (j : Fin n),
      snoc v j (Fin.last m) = j := fun v j => by simp [snoc]
  have hpow : ∀ (m : ℕ) (i j : Fin n),
      (A ^ (m + 1)) i j =
        ∑ v : Fin m → Fin n, ∏ t : Fin (m + 1), A (cons i v t) (snoc v j t) := by
    intro m
    induction m with
    | zero =>
      intro i j
      rw [pow_one, Fintype.sum_unique, Fin.prod_univ_one]
      change A i j = A (cons i default 0) (snoc default j (Fin.last 0))
      rw [hcons_zero, hsnoc_last]
    | succ m ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      simp_rw [ih, Finset.sum_mul]
      rw [← Fintype.sum_prod_type']
      let e : Fin n × (Fin m → Fin n) ≃ (Fin (m + 1) → Fin n) :=
        { toFun := fun p => snoc p.2 p.1
          invFun := fun w => (w (Fin.last m), fun r => w r.castSucc)
          left_inv := fun ⟨x, v⟩ =>
            Prod.ext (hsnoc_last v x) (funext fun r => hsnoc_castSucc v x r)
          right_inv := fun w => funext fun t => by
            dsimp [snoc]
            split_ifs with h
            · rfl
            · have ht : t = Fin.last m := Fin.ext (by simp; omega)
              rw [ht] }
      refine Fintype.sum_equiv e _ _ fun ⟨x, v⟩ => ?_
      change (∏ t : Fin (m + 1), A (cons i v t) (snoc v x t)) * A x j =
        ∏ t : Fin (m + 2), A (cons i (snoc v x) t) (snoc (snoc v x) j t)
      conv_rhs => rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun r _ => ?_
        rw [hsnoc_castSucc]
        congr 1
        refine Fin.cases ?_ ?_ r
        · change cons i v 0 = cons i (snoc v x) 0
          rw [hcons_zero, hcons_zero]
        · intro s
          change cons i v s.succ = cons i (snoc v x) s.castSucc.succ
          rw [hcons_succ, hcons_succ, hsnoc_castSucc]
      · have hlast : Fin.last (m + 1) = (Fin.last m).succ := rfl
        rw [hsnoc_last, hlast, hcons_succ, hsnoc_last]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, hpow m]
  rw [← Fintype.sum_prod_type']
  let e' : Fin n × (Fin m → Fin n) ≃ (Fin (m + 1) → Fin n) :=
    { toFun := fun p => cons p.1 p.2
      invFun := fun w => (w 0, fun r => w r.succ)
      left_inv := fun ⟨i, v⟩ => Prod.ext (hcons_zero i v) (funext fun r => hcons_succ i v r)
      right_inv := fun w => funext fun t =>
        Fin.cases (hcons_zero _ _) (fun r => hcons_succ _ _ r) t }
  refine Fintype.sum_equiv e' _ _ fun ⟨i, v⟩ => ?_
  refine Finset.prod_congr rfl fun t _ => ?_
  change A (cons i v t) (snoc v i t) = A (cons i v t) (cons i v (nextIdx hk t))
  congr 1
  dsimp [snoc]
  split_ifs with h
  · have hnext : nextIdx hk t = (⟨t.1, h⟩ : Fin m).succ := by
      ext
      simp [nextIdx, Nat.mod_eq_of_lt (by omega : t.1 + 1 < m + 1)]
    rw [hnext, hcons_succ]
  · have hnext : nextIdx hk t = 0 := by
      ext
      have ht : t.1 = m := by omega
      simp [nextIdx, ht]
    rw [hnext, hcons_zero]

/-- For a symmetric matrix `A`, the walk product regroups by undirected edge multiplicities. -/
lemma prod_walk_eq_prod_edgeSet {n k : ℕ} (hk : 0 < k) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (u : Fin k → Fin n) :
    ∏ t : Fin k, A (u t) (u (nextIdx hk t)) =
      ∏ e ∈ walkEdgeSet hk u, (upperEntry A e) ^ (walkEdgeMult hk u e) := by
  calc
    ∏ t : Fin k, A (u t) (u (nextIdx hk t))
      = ∏ t : Fin k, upperEntry A (walkEdge hk u t) := by
          refine Finset.prod_congr rfl fun t _ => ?_
          exact (upperEntry_mk_of_isSymm hA (u t) (u (nextIdx hk t))).symm
    _ = ∏ e ∈ walkEdgeSet hk u, ∏ t ∈ Finset.univ.filter (fun t => walkEdge hk u t = e),
          upperEntry A (walkEdge hk u t) := by
          symm
          exact Finset.prod_fiberwise_of_maps_to
            (fun t _ => Finset.mem_image_of_mem _ (Finset.mem_univ t)) _
    _ = ∏ e ∈ walkEdgeSet hk u, (upperEntry A e) ^ (walkEdgeMult hk u e) := by
          refine Finset.prod_congr rfl fun e _ => ?_
          rw [Finset.prod_congr rfl (fun t ht => by rw [(Finset.mem_filter.mp ht).2])]
          simp [walkEdgeMult]

/-- The sum of edge multiplicities over `walkEdgeSet hk u` equals the walk length `k`. -/
lemma sum_walkEdgeMult {n k : ℕ} (hk : 0 < k) (u : Fin k → Fin n) :
    ∑ e ∈ walkEdgeSet hk u, walkEdgeMult hk u e = k := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin k)))
    (t := walkEdgeSet hk u) (f := walkEdge hk u)
    (fun t _ => Finset.mem_image_of_mem _ (Finset.mem_univ t))
  simpa [walkEdgeMult] using h.symm

/-- Every canonical walk `s : Fin k → Fin m` (`k > 0`) admits a first-discovery parent map
`parent : ∀ j : Fin m, 0 < j.val → Fin m` with `parent j < j` and `s(parent j, j) ∈ walkEdgeSet`. -/
lemma exists_parent_of_isCanonicalWalk {k m : ℕ} (hk : 0 < k) {s : Fin k → Fin m}
    (hs : IsCanonicalWalk s) :
    ∃ parent : ∀ j : Fin m, 0 < j.val → Fin m,
      (∀ j (hj : 0 < j.val), parent j hj < j) ∧
      (∀ j (hj : 0 < j.val), s(parent j hj, j) ∈ walkEdgeSet hk s) := by
  have hne : ∀ j : Fin m, (Finset.univ.filter fun t : Fin k => s t = j).Nonempty := by
    intro j
    obtain ⟨t, ht⟩ := hs.1 j
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
  let first (j : Fin m) : Fin k :=
    (Finset.univ.filter fun t : Fin k => s t = j).min' (hne j)
  have hfirst_eq : ∀ j : Fin m, s (first j) = j := fun j =>
    (Finset.mem_filter.mp (Finset.min'_mem _ (hne j))).2
  have hfirst_le : ∀ j : Fin m, ∀ t : Fin k, s t = j → first j ≤ t := fun j t ht =>
    Finset.min'_le _ t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩)
  have hfirst_pos : ∀ j : Fin m, 0 < j.val → 0 < (first j).val := by
    intro j hj
    have hm : 0 < m := lt_trans hj j.isLt
    have hlt : (⟨0, hm⟩ : Fin m) < s (first j) := by
      rw [hfirst_eq j]
      exact hj
    obtain ⟨r, hr, _⟩ := hs.2 (first j) ⟨0, hm⟩ hlt
    exact Nat.lt_of_le_of_lt (Nat.zero_le r.val) hr
  refine ⟨fun j _ => s ⟨(first j).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (first j).isLt⟩,
    ?_, ?_⟩
  · intro j hj
    have hpos := hfirst_pos j hj
    let prev : Fin k := ⟨(first j).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (first j).isLt⟩
    change s prev < j
    by_contra hnot
    push Not at hnot
    rcases lt_or_eq_of_le hnot with hlt | heq
    · obtain ⟨r, hr, hsr⟩ := hs.2 prev j hlt
      have hle : (first j).val ≤ r.val := hfirst_le j r hsr
      have hr' : r.val < prev.val := hr
      dsimp [prev] at hr'
      omega
    · have hle : (first j).val ≤ prev.val := hfirst_le j prev heq.symm
      dsimp [prev] at hle
      omega
  · intro j hj
    have hpos := hfirst_pos j hj
    let prev : Fin k := ⟨(first j).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (first j).isLt⟩
    refine Finset.mem_image.mpr ⟨prev, Finset.mem_univ prev, ?_⟩
    have hnext : nextIdx hk prev = first j := by
      ext
      dsimp [nextIdx, prev]
      rw [Nat.sub_add_cancel hpos, Nat.mod_eq_of_lt (first j).isLt]
    simp [walkEdge, hnext, hfirst_eq j, prev]

/-- Every canonical even walk of length `2 * p` (`p > 0`) on `m` vertices satisfies
`1 ≤ m ≤ p + 1` and `m - 1 ≤ (walkEdgeSet _ s).card ≤ p`. -/
lemma card_vert_and_edge_of_canonicalEvenWalk {p m : ℕ} (hp : 0 < p) {s : Fin (2 * p) → Fin m}
    (hcan : IsCanonicalWalk s) (heven : IsEvenWalk (by omega : 0 < 2 * p) s) :
    1 ≤ m ∧ m ≤ p + 1 ∧ m - 1 ≤ (walkEdgeSet (by omega : 0 < 2 * p) s).card ∧
      (walkEdgeSet (by omega : 0 < 2 * p) s).card ≤ p := by
  have hk : 0 < 2 * p := by omega
  have hm1 : 1 ≤ m := by
    have := (s ⟨0, hk⟩).isLt
    omega
  obtain ⟨parent, hlt, hmem⟩ := exists_parent_of_isCanonicalWalk hk hcan
  let S : Finset (Fin m) := Finset.univ.filter fun j => 0 < j.val
  have hS_eq : S = Finset.univ.erase ⟨0, by omega⟩ := by
    ext j
    simp [S, Fin.ext_iff, Nat.pos_iff_ne_zero]
  have hS_card : S.card = m - 1 := by
    rw [hS_eq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hle_edge : m - 1 ≤ (walkEdgeSet hk s).card := by
    rw [← hS_card]
    refine Finset.card_le_card_of_injOn
      (fun j => if hj : 0 < j.val then s(parent j hj, j) else s(j, j)) ?_ ?_
    · intro j hj
      have hj' : 0 < j.val := (Finset.mem_filter.mp hj).2
      simpa [dite_eq_left hj'] using hmem j hj'
    · intro j₁ hj₁ j₂ hj₂ hEq
      have h₁ : 0 < j₁.val := (Finset.mem_filter.mp hj₁).2
      have h₂ : 0 < j₂.val := (Finset.mem_filter.mp hj₂).2
      simp only [dite_eq_left h₁, dite_eq_left h₂, Sym2.eq_iff] at hEq
      rcases hEq with ⟨_, rfl⟩ | ⟨hEq₁, hEq₂⟩
      · rfl
      · have hlt₁ := hlt j₁ h₁
        have hlt₂ := hlt j₂ h₂
        rw [hEq₁] at hlt₁
        rw [← hEq₂] at hlt₂
        exact absurd (lt_trans hlt₁ hlt₂) (lt_irrefl _)
  have hedge_le : (walkEdgeSet hk s).card ≤ p := by
    have h2le : ∀ e ∈ walkEdgeSet hk s, 2 ≤ walkEdgeMult hk s e := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨t, -, rfl⟩
      have hpos : 0 < walkEdgeMult hk s (walkEdge hk s t) :=
        Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      rcases heven (walkEdge hk s t) with ⟨r, hr⟩
      omega
    have hsum : 2 * (walkEdgeSet hk s).card ≤ 2 * p := by
      calc
        2 * (walkEdgeSet hk s).card = ∑ _e ∈ walkEdgeSet hk s, 2 := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ e ∈ walkEdgeSet hk s, walkEdgeMult hk s e := Finset.sum_le_sum h2le
        _ = 2 * p := sum_walkEdgeMult hk s
    omega
  exact ⟨hm1, by omega, hle_edge, hedge_le⟩

/-- Canonicalization bijection: every walk `u : Fin k → Fin n` (`k > 0`) factors uniquely as
`u = φ ∘ s` where `m = (walkVertSet u).card`, `s : Fin k → Fin m` is canonical, and
`φ : Fin m ↪ Fin n` is an embedding. -/
lemma existsUnique_canonical_factorization {k n : ℕ} (_hk : 0 < k) (u : Fin k → Fin n) :
    ∃ (s : Fin k → Fin (walkVertSet u).card) (φ : Fin (walkVertSet u).card ↪ Fin n),
      IsCanonicalWalk s ∧ (∀ t, u t = φ (s t)) ∧
      ∀ (s' : Fin k → Fin (walkVertSet u).card) (φ' : Fin (walkVertSet u).card ↪ Fin n),
        IsCanonicalWalk s' → (∀ t, u t = φ' (s' t)) → s' = s ∧ φ' = φ := by
  let T : Finset (Fin k) := Finset.univ.filter (fun t => ∀ r : Fin k, r < t → u r ≠ u t)
  have hT_inj : ∀ t₁ ∈ T, ∀ t₂ ∈ T, u t₁ = u t₂ → t₁ = t₂ := by
    intro t₁ ht₁ t₂ ht₂ heq
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
    rcases lt_trichotomy t₁ t₂ with h | h | h
    · exact absurd heq (ht₂ t₁ h)
    · exact h
    · exact absurd heq.symm (ht₁ t₂ h)
  have hT_image : T.image u = walkVertSet u := by
    ext v
    simp only [Finset.mem_image, walkVertSet, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, _, rfl⟩
      exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      have hne : (Finset.univ.filter (fun r : Fin k => u r = u t)).Nonempty :=
        ⟨t, by simp⟩
      let t₀ := (Finset.univ.filter (fun r : Fin k => u r = u t)).min' hne
      have ht₀_mem : t₀ ∈ Finset.univ.filter (fun r : Fin k => u r = u t) :=
        Finset.min'_mem _ hne
      have hut₀ : u t₀ = u t := (Finset.mem_filter.mp ht₀_mem).2
      refine ⟨t₀, ?_, hut₀⟩
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      intro r hrt₀ hur
      have hr_mem : r ∈ Finset.univ.filter (fun r : Fin k => u r = u t) := by
        simp [hur, hut₀]
      exact not_lt_of_ge (Finset.min'_le _ r hr_mem) hrt₀
  have hcard : T.card = (walkVertSet u).card := by
    rw [← hT_image, Finset.card_image_of_injOn (fun t₁ ht₁ t₂ ht₂ => hT_inj t₁ ht₁ t₂ ht₂)]
  let e : Fin (walkVertSet u).card ≃o T := T.orderIsoOfFin hcard
  let φ : Fin (walkVertSet u).card ↪ Fin n :=
    ⟨fun j => u (e j).1, fun i j hij => by
      have hval : (e i).1 = (e j).1 := hT_inj (e i).1 (e i).2 (e j).1 (e j).2 hij
      exact e.injective (Subtype.ext hval)⟩
  let first : Fin k → T := fun t =>
    let S := Finset.univ.filter (fun r : Fin k => u r = u t)
    have hne : S.Nonempty := ⟨t, by simp [S]⟩
    ⟨S.min' hne, by
      have hmem := Finset.min'_mem S hne
      have hu_eq : u (S.min' hne) = u t := (Finset.mem_filter.mp hmem).2
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      intro r hlt hur
      have hr_mem : r ∈ S := by simp [S, hur, hu_eq]
      exact not_lt_of_ge (Finset.min'_le S r hr_mem) hlt⟩
  have hfirst_u : ∀ t, u (first t).1 = u t := fun t => by
    have hmem := Finset.min'_mem (Finset.univ.filter (fun r : Fin k => u r = u t)) ⟨t, by simp⟩
    exact (Finset.mem_filter.mp hmem).2
  have hfirst_le : ∀ t, (first t).1 ≤ t := fun t =>
    Finset.min'_le (Finset.univ.filter (fun r : Fin k => u r = u t)) t (by simp)
  have hfirst_of_mem : ∀ t : T, first t.1 = t := fun t =>
    Subtype.ext (hT_inj (first t.1).1 (first t.1).2 t.1 t.2 (hfirst_u t.1))
  let s : Fin k → Fin (walkVertSet u).card := fun t => e.symm (first t)
  have hu : ∀ t, u t = φ (s t) := fun t => by
    change u t = u (e (e.symm (first t))).1
    rw [e.apply_symm_apply, hfirst_u]
  have hs : IsCanonicalWalk s := by
    refine ⟨?_, ?_⟩
    · intro j
      refine ⟨(e j).1, ?_⟩
      change e.symm (first (e j).1) = j
      rw [hfirst_of_mem (e j), e.symm_apply_apply]
    · intro t j hj
      refine ⟨(e j).1, ?_, ?_⟩
      · have hlt : e j < first t := by
          have h1 : e j < e (e.symm (first t)) := e.strictMono hj
          rwa [e.apply_symm_apply] at h1
        exact lt_of_lt_of_le hlt (hfirst_le t)
      · change e.symm (first (e j).1) = j
        rw [hfirst_of_mem (e j), e.symm_apply_apply]
  refine ⟨s, φ, hs, hu, ?_⟩
  intro s' φ' hs' hu'
  have hs_eq : ∀ t : Fin k, s' t = s t := by
    intro t
    induction t using WellFoundedLT.induction with
    | ind t ih =>
      by_cases hprev : ∃ r : Fin k, r < t ∧ u r = u t
      · obtain ⟨r, hrt, hur⟩ := hprev
        have h1 : s' r = s' t := φ'.injective (by rw [← hu' r, ← hu' t, hur])
        have h2 : s r = s t := φ.injective (by rw [← hu r, ← hu t, hur])
        rw [← h1, ← h2, ih r hrt]
      · push Not at hprev
        rcases lt_trichotomy (s' t) (s t) with hlt | heq | hgt
        · obtain ⟨r, hrt, hsr⟩ := hs.2 t (s' t) hlt
          have hsr' : s' r = s' t := by rw [ih r hrt, hsr]
          exact absurd (by rw [hu' r, hu' t, hsr']) (hprev r hrt)
        · exact heq
        · obtain ⟨r, hrt, hsr'⟩ := hs'.2 t (s t) hgt
          have hsr : s r = s t := by rw [← ih r hrt, hsr']
          exact absurd (by rw [hu r, hu t, hsr]) (hprev r hrt)
  refine ⟨funext hs_eq, ?_⟩
  ext j
  obtain ⟨t, rfl⟩ := hs.1 j
  rw [← hu t, hu' t, hs_eq t]

/-- Composing a walk with an injective map preserves evenness. -/
lemma isEvenWalk_comp_emb_iff {k m n : ℕ} (hk : 0 < k) (s : Fin k → Fin m) (φ : Fin m ↪ Fin n) :
    IsEvenWalk hk (fun t => φ (s t)) ↔ IsEvenWalk hk s := by
  have hmult : ∀ e : Sym2 (Fin m),
      walkEdgeMult hk (fun t => φ (s t)) (Sym2.map φ e) = walkEdgeMult hk s e := by
    intro e
    unfold walkEdgeMult walkEdge
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change Sym2.map φ s(s t, s (nextIdx hk t)) = Sym2.map φ e ↔ _
    exact (Sym2.map.injective φ.injective).eq_iff
  constructor
  · intro h e
    rw [← hmult e]
    exact h (Sym2.map φ e)
  · intro h e
    by_cases he : ∃ e' : Sym2 (Fin m), Sym2.map φ e' = e
    · rcases he with ⟨e', rfl⟩
      rw [hmult e']
      exact h e'
    · have hzero : walkEdgeMult hk (fun t => φ (s t)) e = 0 := by
        unfold walkEdgeMult walkEdge
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro t _ hEq
        exact he ⟨walkEdge hk s t, hEq⟩
      rw [hzero]
      exact ⟨0, rfl⟩

/-- Tree-weight peeling bound: for any nonnegative weight matrix `w` with row sums `≤ S`,
summing the product of weights over any rooted parent tree on `Fin m` (`m ≥ 1`) over all
vertex assignments `φ : Fin m → Fin n` is at most `n * S ^ (m - 1)`. -/
lemma sum_tree_weights_le {n m : ℕ} (hm : 1 ≤ m) {w : Fin n → Fin n → ℝ} {S : ℝ}
    (hw : ∀ i j, 0 ≤ w i j) (hS : 0 ≤ S) (hrow : ∀ i, ∑ j : Fin n, w i j ≤ S)
    (parent : ∀ j : Fin m, 0 < j.val → Fin m)
    (hparent : ∀ j (hj : 0 < j.val), parent j hj < j) :
    ∑ φ : Fin m → Fin n,
      ∏ j : {j : Fin m // 0 < j.val}, w (φ (parent j.1 j.2)) (φ j.1) ≤
      (n : ℝ) * S ^ (m - 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm'
    · have hempty : IsEmpty {j : Fin 1 // 0 < j.val} := ⟨fun ⟨j, hj⟩ => by omega⟩
      simp [Fintype.card_fin]
    · let parent' : ∀ j : Fin m, 0 < j.val → Fin m := fun j hj =>
        ⟨(parent j.castSucc hj).val, lt_trans (hparent j.castSucc hj) j.isLt⟩
      have hparent' : ∀ j (hj : 0 < j.val), parent' j hj < j := fun j hj =>
        hparent j.castSucc hj
      have hlast_pos : 0 < (Fin.last m).val := by simpa using hm'
      let pLast : Fin m := ⟨(parent (Fin.last m) hlast_pos).val, hparent (Fin.last m) hlast_pos⟩
      let ePhi : (Fin m → Fin n) × Fin n ≃ (Fin (m + 1) → Fin n) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun φ => (Fin.init φ, φ (Fin.last m))
          left_inv := fun ⟨ψ, x⟩ => Prod.ext (by ext i; simp [Fin.init, Fin.snoc_castSucc])
            (by simp [Fin.snoc_last])
          right_inv := fun φ => Fin.snoc_init_self φ }
      let eProd : {j : Fin m // 0 < j.val} ⊕ Unit ≃ {j : Fin (m + 1) // 0 < j.val} :=
        { toFun := Sum.elim (fun j => ⟨j.1.castSucc, j.2⟩) (fun _ => ⟨Fin.last m, hlast_pos⟩)
          invFun := fun j =>
            if h : j.1.val < m then Sum.inl ⟨⟨j.1.val, h⟩, j.2⟩ else Sum.inr ()
          left_inv := fun s => by
            cases s with
            | inl j => simp [j.1.isLt]
            | inr u => cases u; simp
          right_inv := fun j => by
            by_cases h : j.1.val < m
            · simp [h]
            · have hval : j.1.val = m := by omega
              simp only [h, ↓reduceDIte, Sum.elim_inr]
              ext
              simpa [Fin.val_last] using hval.symm }
      have hsum_eq :
          ∑ φ : Fin (m + 1) → Fin n,
            ∏ j : {j : Fin (m + 1) // 0 < j.val}, w (φ (parent j.1 j.2)) (φ j.1) =
          ∑ ψ : Fin m → Fin n,
            (∏ j : {j : Fin m // 0 < j.val}, w (ψ (parent' j.1 j.2)) (ψ j.1)) *
              ∑ x : Fin n, w (ψ pLast) x := by
        rw [← Fintype.sum_equiv ePhi
          (fun p => ∏ j : {j : Fin (m + 1) // 0 < j.val},
            w (ePhi p (parent j.1 j.2)) (ePhi p j.1)) _ (fun _ => rfl)]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun ψ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Fintype.prod_equiv eProd
          (fun s => w (ePhi (ψ, x) (parent (eProd s).1 (eProd s).2)) (ePhi (ψ, x) (eProd s).1))
          _ (fun _ => rfl)]
        rw [Fintype.prod_sum_type]
        congr 1
        · refine Finset.prod_congr rfl fun j _ => ?_
          have hp_eq : parent j.1.castSucc j.2 = (parent' j.1 j.2).castSucc := by
            ext; rfl
          simp [ePhi, eProd, hp_eq, Fin.snoc_castSucc]
        · rw [Fintype.prod_unique]
          have hp_last : parent (Fin.last m) hlast_pos = pLast.castSucc := by
            ext; rfl
          simp [ePhi, eProd, hp_last, Fin.snoc_castSucc, Fin.snoc_last]
      rw [hsum_eq]
      calc
        ∑ ψ : Fin m → Fin n,
            (∏ j : {j : Fin m // 0 < j.val}, w (ψ (parent' j.1 j.2)) (ψ j.1)) *
              ∑ x : Fin n, w (ψ pLast) x
            ≤ ∑ ψ : Fin m → Fin n,
                (∏ j : {j : Fin m // 0 < j.val}, w (ψ (parent' j.1 j.2)) (ψ j.1)) * S := by
              refine Finset.sum_le_sum fun ψ _ => ?_
              exact mul_le_mul_of_nonneg_left (hrow (ψ pLast))
                (Finset.prod_nonneg fun j _ => hw _ _)
        _ = (∑ ψ : Fin m → Fin n,
              ∏ j : {j : Fin m // 0 < j.val}, w (ψ (parent' j.1 j.2)) (ψ j.1)) * S := by
              rw [← Finset.sum_mul]
        _ ≤ ((n : ℝ) * S ^ (m - 1)) * S := by
              exact mul_le_mul_of_nonneg_right (ih hm' parent' hparent') hS
        _ = (n : ℝ) * S ^ m := by
              rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hm']

/-! ### Section 3: Finite Rademacher Net Bound for `canonicalEvenWalkCount` -/

/-- Sign map `Bool → {±1} ⊂ ℝ`. -/
def rademacherSign (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Symmetric `d × d` Rademacher matrix indexed by `ω : Sym2 (Fin d) → Bool`. -/
def radMatrix {d : ℕ} (ω : Sym2 (Fin d) → Bool) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => rademacherSign (ω s(i, j))

/-- `radMatrix ω` is symmetric. -/
lemma isSymm_radMatrix {d : ℕ} (ω : Sym2 (Fin d) → Bool) : (radMatrix ω).IsSymm := by
  ext i j
  simp [radMatrix, Sym2.eq_swap]

/-- Uniform average over the finite Rademacher probability space `Sym2 (Fin d) → Bool`. -/
noncomputable def radAvg {d : ℕ} (f : (Sym2 (Fin d) → Bool) → ℝ) : ℝ :=
  ((Fintype.card (Sym2 (Fin d) → Bool) : ℝ))⁻¹ * ∑ ω : Sym2 (Fin d) → Bool, f ω

/-- The Rademacher average of a walk product is `1` for even walks and `0` otherwise. -/
lemma radAvg_walk_prod {d p : ℕ} (hp : 0 < p) (u : Fin (2 * p) → Fin d) :
    radAvg (fun ω => ∏ t : Fin (2 * p), radMatrix ω (u t) (u (nextIdx (by omega) t))) =
      if IsEvenWalk (by omega : 0 < 2 * p) u then 1 else 0 := by
  have hk : 0 < 2 * p := by omega
  have hupper : ∀ (ω : Sym2 (Fin d) → Bool) (e : Sym2 (Fin d)),
      upperEntry (radMatrix ω) e = rademacherSign (ω e) := by
    intro ω e
    refine Sym2.ind (fun i j => ?_) e
    rw [upperEntry_mk_of_isSymm (isSymm_radMatrix ω)]
    rfl
  have hprod : ∀ ω : Sym2 (Fin d) → Bool,
      ∏ t : Fin (2 * p), radMatrix ω (u t) (u (nextIdx hk t)) =
        ∏ e : Sym2 (Fin d), rademacherSign (ω e) ^ walkEdgeMult hk u e := by
    intro ω
    rw [prod_walk_eq_prod_edgeSet hk (isSymm_radMatrix ω) u]
    trans ∏ e ∈ walkEdgeSet hk u, rademacherSign (ω e) ^ walkEdgeMult hk u e
    · refine Finset.prod_congr rfl fun e _ => ?_
      rw [hupper]
    · refine Finset.prod_subset (Finset.subset_univ _) fun e _ he => ?_
      have hzero : walkEdgeMult hk u e = 0 := by
        rw [walkEdgeMult, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro t _ ht
        exact he (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩)
      rw [hzero, pow_zero]
  unfold radAvg
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun e (b : Bool) => rademacherSign b ^ walkEdgeMult hk u e)]
  have hfactor : ∀ e : Sym2 (Fin d),
      (∑ b : Bool, rademacherSign b ^ walkEdgeMult hk u e) =
        if Even (walkEdgeMult hk u e) then (2 : ℝ) else 0 := by
    intro e
    rw [Fintype.sum_bool]
    have htrue : rademacherSign true = 1 := rfl
    have hfalse : rademacherSign false = -1 := rfl
    rw [htrue, hfalse, one_pow]
    split_ifs with he
    · rw [he.neg_one_pow]
      norm_num
    · rw [(Nat.not_even_iff_odd.mp he).neg_one_pow]
      norm_num
  simp_rw [hfactor]
  split_ifs with heven
  · have hprod_two :
        (∏ e : Sym2 (Fin d), if Even (walkEdgeMult hk u e) then (2 : ℝ) else 0) =
          (2 : ℝ) ^ Fintype.card (Sym2 (Fin d)) := by
      calc
        (∏ e : Sym2 (Fin d), if Even (walkEdgeMult hk u e) then (2 : ℝ) else 0)
            = ∏ _e : Sym2 (Fin d), (2 : ℝ) := by
              refine Finset.prod_congr rfl fun e _ => ite_eq_left (heven e)
        _ = (2 : ℝ) ^ Fintype.card (Sym2 (Fin d)) := by
              simp [Finset.prod_const]
    rw [hprod_two, Fintype.card_fun, Fintype.card_bool]
    push_cast
    exact inv_mul_cancel₀ (by positivity)
  · simp only [IsEvenWalk, not_forall] at heven
    rcases heven with ⟨e, he⟩
    have hprod_zero :
        (∏ x : Sym2 (Fin d), if Even (walkEdgeMult hk u x) then (2 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_right he)
    rw [hprod_zero, mul_zero]

/-- Lower bound on `radAvg (Tr(R_{2p}^{2p}))` in terms of `canonicalEvenWalkCount p m`. -/
lemma sum_canonicalEvenWalkCount_mul_pow_le_radAvg_trace {p : ℕ} (hp : 0 < p) :
    ∑ m ∈ Finset.Icc 1 (p + 1), (canonicalEvenWalkCount p m : ℝ) * (p : ℝ) ^ m ≤
      radAvg (fun ω : Sym2 (Fin (2 * p)) → Bool => ((radMatrix ω) ^ (2 * p)).trace) := by
  have hk : 0 < 2 * p := by omega
  have hrad :
      radAvg (fun ω : Sym2 (Fin (2 * p)) → Bool => ((radMatrix ω) ^ (2 * p)).trace) =
        ((Finset.univ.filter fun u : Fin (2 * p) → Fin (2 * p) => IsEvenWalk hk u).card : ℝ) := by
    unfold radAvg
    simp_rw [trace_pow_eq_sum_walks hk]
    rw [Finset.sum_comm, Finset.mul_sum]
    have hterm :
        ∀ u : Fin (2 * p) → Fin (2 * p),
          ((Fintype.card (Sym2 (Fin (2 * p)) → Bool) : ℝ))⁻¹ *
              ∑ ω : Sym2 (Fin (2 * p)) → Bool,
                ∏ t : Fin (2 * p), radMatrix ω (u t) (u (nextIdx hk t)) =
            if IsEvenWalk hk u then 1 else 0 := fun u => radAvg_walk_prod hp u
    simp_rw [hterm]
    simp [Finset.sum_boole]
  rw [hrad]
  have hnat :
      ∑ m ∈ Finset.Icc 1 (p + 1), canonicalEvenWalkCount p m * p ^ m ≤
        (Finset.univ.filter fun u : Fin (2 * p) → Fin (2 * p) => IsEvenWalk hk u).card := by
    let evenWalks : Finset (Fin (2 * p) → Fin (2 * p)) :=
      Finset.univ.filter fun u => IsEvenWalk hk u
    let S : (m : ℕ) → Finset ((Fin (2 * p) → Fin m) × (Fin m ↪ Fin (2 * p))) := fun m =>
      (Finset.univ.filter fun s : Fin (2 * p) → Fin m =>
        IsCanonicalWalk s ∧ IsEvenWalk hk s) ×ˢ (Finset.univ : Finset (Fin m ↪ Fin (2 * p)))
    let f : (m : ℕ) → (Fin (2 * p) → Fin m) × (Fin m ↪ Fin (2 * p)) → (Fin (2 * p) → Fin (2 * p)) :=
      fun _ x t => x.2 (x.1 t)
    let T : ℕ → Finset (Fin (2 * p) → Fin (2 * p)) := fun m => (S m).image (f m)
    have hcard_vert : ∀ m x, x ∈ S m → (walkVertSet (f m x)).card = m := by
      intro m ⟨s, φ⟩ hx
      simp only [S, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
          and_true] at hx
      have hsurj : Function.Surjective s := hx.1.1
      have himg : walkVertSet (f m (s, φ)) = Finset.univ.image φ := by
        ext v
        simp only [walkVertSet, Finset.mem_image, Finset.mem_univ, true_and, f]
        constructor
        · rintro ⟨t, rfl⟩
          exact ⟨s t, rfl⟩
        · rintro ⟨j, rfl⟩
          rcases hsurj j with ⟨t, rfl⟩
          exact ⟨t, rfl⟩
      rw [himg, Finset.card_image_of_injective _ φ.injective, Finset.card_fin]
    have hsub : (Finset.Icc 1 (p + 1)).biUnion T ⊆ evenWalks := by
      intro u hu
      simp only [Finset.mem_biUnion, T, Finset.mem_image] at hu
      rcases hu with ⟨m, _, ⟨s, φ⟩, hx, rfl⟩
      simp only [S, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
          and_true] at hx
      simp only [evenWalks, Finset.mem_filter, Finset.mem_univ, true_and, f]
      exact (isEvenWalk_comp_emb_iff hk s φ).mpr hx.2
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 (p + 1) : Set ℕ) T := by
      intro m₁ _ m₂ _ hne
      change Disjoint (T m₁) (T m₂)
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      simp only [T, Finset.mem_image] at hu₁ hu₂
      rcases hu₁ with ⟨x₁, hx₁, rfl⟩
      rcases hu₂ with ⟨x₂, hx₂, heq⟩
      have h1 := hcard_vert m₁ x₁ hx₁
      have h2 := hcard_vert m₂ x₂ hx₂
      rw [heq] at h2
      exact hne (h1.symm.trans h2)
    have hinj : ∀ m, Set.InjOn (f m) (S m : Set _) := by
      intro m x₁ hx₁ x₂ hx₂ heq
      have hx₁' : x₁ ∈ S m := hx₁
      have hx₂' : x₂ ∈ S m := hx₂
      have hcard : (walkVertSet (f m x₁)).card = m := hcard_vert m x₁ hx₁'
      have huniq := existsUnique_canonical_factorization hk (f m x₁)
      revert huniq
      rw [hcard]
      rintro ⟨s₀, φ₀, _, _, huniq⟩
      simp only [S, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
          and_true] at hx₁' hx₂'
      have h1 := huniq x₁.1 x₁.2 hx₁'.1 (fun _ => rfl)
      have h2 := huniq x₂.1 x₂.2 hx₂'.1 (fun t => congr_fun heq t)
      exact Prod.ext (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm)
    have hpow_le_desc : ∀ m, m ≤ p + 1 → p ^ m ≤ (2 * p).descFactorial m := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', Nat.descFactorial_succ]
        exact Nat.mul_le_mul (by omega) (ih (by omega))
    calc
      ∑ m ∈ Finset.Icc 1 (p + 1), canonicalEvenWalkCount p m * p ^ m
          ≤ ∑ m ∈ Finset.Icc 1 (p + 1), (T m).card := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm_le : m ≤ p + 1 := (Finset.mem_Icc.mp hm).2
            rw [Finset.card_image_of_injOn (hinj m)]
            simp only [S, Finset.card_product, Finset.card_univ, canonicalEvenWalkCount,
              dite_eq_left hp, Fintype.card_embedding_eq, Fintype.card_fin]
            exact Nat.mul_le_mul_left _ (hpow_le_desc m hm_le)
      _ = ((Finset.Icc 1 (p + 1)).biUnion T).card := (Finset.card_biUnion hdisj).symm
      _ ≤ evenWalks.card := Finset.card_le_card hsub
  exact_mod_cast hnat

/-- Elementary inequality `cosh x ≤ exp (x^2 / 2)`. -/
lemma cosh_le_exp_half_sq (x : ℝ) : (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) := by
  have hreal_bound : ∀ (y : ℝ) (N : ℕ), |y| / (N.succ : ℝ) ≤ 1 / 2 →
      Real.exp y ≤ (∑ m ∈ Finset.range N, y ^ m / (m.factorial : ℝ)) +
        |y| ^ N / (N.factorial : ℝ) * 2 := by
    intro y N hN
    have hc : ‖(y : ℂ)‖ / (N.succ : ℝ) ≤ 1 / 2 := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using hN
    have hb := Complex.exp_bound' hc
    have hcast : Complex.exp (y : ℂ) - ∑ m ∈ Finset.range N, (y : ℂ) ^ m / (m.factorial : ℂ) =
        ((Real.exp y - ∑ m ∈ Finset.range N, y ^ m / (m.factorial : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_exp]
      push_cast
      rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs] at hb
    linarith [(abs_le.mp hb).2]
  have hsum_even : ∀ n : ℕ,
      (∑ m ∈ Finset.range (2 * n), (x ^ m / (m.factorial : ℝ) + (-x) ^ m / (m.factorial : ℝ))) / 2 =
        ∑ k ∈ Finset.range n, x ^ (2 * k) / ((2 * k).factorial : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
      rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      have heven : (-x) ^ (2 * n) = x ^ (2 * n) := by
        rw [pow_mul, neg_sq, ← pow_mul]
      have hodd : (-x) ^ (2 * n + 1) = -(x ^ (2 * n + 1)) := by
        rw [pow_succ, heven]
        ring
      rw [heven, hodd, neg_div]
      linarith
  have hfac : ∀ k : ℕ, 2 ^ k * k.factorial ≤ (2 * k).factorial := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
      rw [h1, Nat.factorial_succ, Nat.factorial_succ, pow_succ, Nat.factorial_succ]
      have h2 : 2 ^ k * 2 * ((k + 1) * k.factorial) = (2 * k + 2) * (2 ^ k * k.factorial) := by ring
      rw [h2]
      calc (2 * k + 2) * (2 ^ k * k.factorial)
          ≤ (2 * k + 2) * (2 * k).factorial := Nat.mul_le_mul_left _ ih
        _ ≤ (2 * k + 2) * ((2 * k + 1) * (2 * k).factorial) := by
            apply Nat.mul_le_mul_left
            exact Nat.le_mul_of_pos_left _ (by omega)
        _ = (2 * k + 1 + 1) * ((2 * k + 1) * (2 * k).factorial) := by ring
  have hsum_le : ∀ n : ℕ,
      ∑ k ∈ Finset.range n, x ^ (2 * k) / ((2 * k).factorial : ℝ) ≤ Real.exp (x ^ 2 / 2) := by
    intro n
    calc ∑ k ∈ Finset.range n, x ^ (2 * k) / ((2 * k).factorial : ℝ)
        ≤ ∑ k ∈ Finset.range n, (x ^ 2 / 2) ^ k / (k.factorial : ℝ) := by
          apply Finset.sum_le_sum
          intro k _
          rw [div_pow, ← pow_mul, div_div]
          have hxpow : 0 ≤ x ^ (2 * k) := by
            rw [pow_mul]
            positivity
          have hden_pos : (0 : ℝ) < 2 ^ k * (k.factorial : ℝ) := by positivity
          have hden_le : (2 ^ k * (k.factorial : ℝ)) ≤ ((2 * k).factorial : ℝ) := by
            exact_mod_cast hfac k
          exact div_le_div_of_nonneg_left hxpow hden_pos hden_le
      _ ≤ Real.exp (x ^ 2 / 2) := Real.sum_le_exp_of_nonneg (by positivity) n
  have hdecay : ∀ (c : ℝ) (d : ℕ), 0 ≤ c → 2 * c ≤ (d : ℝ) →
      ∀ k : ℕ, c ^ (d + k) / ((d + k).factorial : ℝ)
          ≤ (c ^ d / (d.factorial : ℝ)) * (1 / 2) ^ k := by
    intro c d hc hd k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep : c / ((d + k + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (d : ℝ) ≤ ((d + k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : d ≤ d + k + 1)
        linarith
      have hfac_eq : ((d + (k + 1)).factorial : ℝ) = ((d + k + 1 : ℕ) : ℝ) * ((d
          + k).factorial : ℝ) := by
        have h1 : d + (k + 1) = (d + k) + 1 := by omega
        rw [h1, Nat.factorial_succ]
        push_cast
        ring
      have hpow_eq : c ^ (d + (k + 1)) = c ^ (d + k) * c := by
        rw [← add_assoc, pow_succ]
      rw [hpow_eq, hfac_eq]
      have hrew : c ^ (d + k) * c / (((d + k + 1 : ℕ) : ℝ) * ((d + k).factorial : ℝ)) =
          (c ^ (d + k) / ((d + k).factorial : ℝ)) * (c / ((d + k + 1 : ℕ) : ℝ)) := by ring
      rw [hrew, pow_succ]
      calc (c ^ (d + k) / ((d + k).factorial : ℝ)) * (c / ((d + k + 1 : ℕ) : ℝ))
          ≤ ((c ^ d / (d.factorial : ℝ)) * (1 / 2) ^ k) * (1 / 2) := by
            apply mul_le_mul ih hstep (by positivity) (by positivity)
        _ = (c ^ d / (d.factorial : ℝ)) * ((1 / 2) ^ k * (1 / 2)) := by ring
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge |x|
  set d := 2 * m₀
  have hd : 2 * |x| ≤ (d : ℝ) := by
    change 2 * |x| ≤ ((2 * m₀ : ℕ) : ℝ)
    push_cast
    linarith
  obtain ⟨j, hj⟩ := exists_nat_gt ((|x| ^ d / (d.factorial : ℝ)) * 2 / ε)
  set n := m₀ + j
  have hN : |x| / ((2 * n).succ : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hle : (d : ℝ) ≤ ((2 * n).succ : ℝ) := by
      exact_mod_cast (by omega : 2 * m₀ ≤ (2 * (m₀ + j)).succ)
    linarith
  have hb1 := hreal_bound x (2 * n) hN
  have hb2 := hreal_bound (-x) (2 * n) (by simpa [abs_neg] using hN)
  rw [abs_neg] at hb2
  have havg : (Real.exp x + Real.exp (-x)) / 2 ≤
      Real.exp (x ^ 2 / 2) + |x| ^ (2 * n) / ((2 * n).factorial : ℝ) * 2 := by
    have hsum_add :
        (∑ m ∈ Finset.range (2 * n), x ^ m / (m.factorial : ℝ)) +
        (∑ m ∈ Finset.range (2 * n), (-x) ^ m / (m.factorial : ℝ)) =
        ∑ m ∈ Finset.range (2 * n), (x ^ m / (m.factorial : ℝ) + (-x) ^ m / (m.factorial : ℝ)) :=
      (Finset.sum_add_distrib).symm
    have h1 := hsum_even n
    have h2 := hsum_le n
    linarith
  have htail : |x| ^ (2 * n) / ((2 * n).factorial : ℝ) * 2 ≤ ε := by
    have h2n : 2 * n = d + 2 * j := by omega
    rw [h2n]
    have hdec := hdecay |x| d (abs_nonneg x) hd (2 * j)
    have hpow_le : (1 / 2 : ℝ) ^ (2 * j) ≤ (1 / 2 : ℝ) ^ j := by
      apply pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h2j : (j : ℝ) < (2 : ℝ) ^ j := by
      exact_mod_cast Nat.lt_two_pow_self
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have hmul : (|x| ^ d / (d.factorial : ℝ)) * 2 < ε * (2 : ℝ) ^ j := by
      have h1 : (|x| ^ d / (d.factorial : ℝ)) * 2 / ε < (2 : ℝ) ^ j := lt_trans hj h2j
      rw [div_lt_iff₀ hε] at h1
      linarith
    have hdiv : (|x| ^ d / (d.factorial : ℝ)) * (1 / 2 : ℝ) ^ j * 2 < ε := by
      have hrew : (|x| ^ d / (d.factorial : ℝ)) * (1 / 2 : ℝ) ^ j * 2 =
          ((|x| ^ d / (d.factorial : ℝ)) * 2) / (2 : ℝ) ^ j := by
        rw [one_div_pow]
        ring
      rw [hrew, div_lt_iff₀ h2j_pos]
      exact hmul
    have hA : 0 ≤ |x| ^ d / (d.factorial : ℝ) := by positivity
    nlinarith
  linarith

/-- Hoeffding MGF bound for a finite Rademacher linear form. -/
lemma radAvg_exp_linear_le {d : ℕ} (a : Sym2 (Fin d) → ℝ) (ha : ∑ e, (a e) ^ 2 ≤ 1) (t : ℝ) :
    radAvg (fun ω => Real.exp (t * ∑ e, a e * rademacherSign (ω e))) ≤ Real.exp (t ^ 2 / 2) := by
  unfold radAvg
  have hcard :
      ((Fintype.card (Sym2 (Fin d) → Bool) : ℝ))⁻¹ =
        ∏ _e : Sym2 (Fin d), (2 : ℝ)⁻¹ := by
    rw [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, ← inv_pow,
      Finset.prod_const, Finset.card_univ]
  have hsum :
      ∑ ω : Sym2 (Fin d) → Bool, Real.exp (t * ∑ e, a e * rademacherSign (ω e)) =
        ∏ e : Sym2 (Fin d), (Real.exp (t * a e) + Real.exp (-(t * a e))) := by
    calc
      ∑ ω : Sym2 (Fin d) → Bool, Real.exp (t * ∑ e, a e * rademacherSign (ω e))
          = ∑ ω : Sym2 (Fin d) → Bool, ∏ e : Sym2 (Fin d),
              Real.exp (t * a e * rademacherSign (ω e)) := by
            refine Finset.sum_congr rfl fun ω _ => ?_
            rw [Finset.mul_sum, Real.exp_sum]
            refine Finset.prod_congr rfl fun e _ => ?_
            rw [mul_assoc]
      _ = ∏ e : Sym2 (Fin d), ∑ b : Bool, Real.exp (t * a e * rademacherSign b) := by
            rw [Fintype.prod_sum]
      _ = ∏ e : Sym2 (Fin d), (Real.exp (t * a e) + Real.exp (-(t * a e))) := by
            refine Finset.prod_congr rfl fun e _ => ?_
            rw [Fintype.sum_bool]
            simp [rademacherSign]
  rw [hcard, hsum, ← Finset.prod_mul_distrib]
  calc
    ∏ e : Sym2 (Fin d), (2 : ℝ)⁻¹ * (Real.exp (t * a e) + Real.exp (-(t * a e)))
        ≤ ∏ e : Sym2 (Fin d), Real.exp ((t * a e) ^ 2 / 2) := by
          gcongr with e _
          simpa [div_eq_inv_mul] using cosh_le_exp_half_sq (t * a e)
    _ = Real.exp (∑ e : Sym2 (Fin d), (t * a e) ^ 2 / 2) := by
          rw [← Real.exp_sum]
    _ ≤ Real.exp (t ^ 2 / 2) := by
          refine Real.exp_le_exp.mpr ?_
          have hrew :
              ∑ e : Sym2 (Fin d), (t * a e) ^ 2 / 2 =
                (t ^ 2 / 2) * ∑ e : Sym2 (Fin d), (a e) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ => ?_
            ring
          rw [hrew]
          nlinarith [sq_nonneg t]

/-- Even-moment bound for a unit-variance Rademacher linear form. -/
lemma radAvg_linear_pow_two_mul_le {d p : ℕ} (hp : 0 < p) (a : Sym2 (Fin d) → ℝ)
    (ha : ∑ e, (a e) ^ 2 ≤ 1) :
    radAvg (fun ω => (∑ e, a e * rademacherSign (ω e)) ^ (2 * p)) ≤
      (6 : ℝ) ^ (2 * p) * (p : ℝ) ^ p := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  let lam : ℝ := Real.sqrt (2 * (p : ℝ))
  have hlam_sq : lam ^ 2 = 2 * (p : ℝ) := Real.sq_sqrt (by positivity)
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (by positivity)
  have hlam_pow : lam ^ (2 * p) = (2 * (p : ℝ)) ^ p := by
    rw [pow_mul, hlam_sq]
  let S : (Sym2 (Fin d) → Bool) → ℝ := fun ω => ∑ e, a e * rademacherSign (ω e)
  have hpt : ∀ ω, (S ω) ^ (2 * p) ≤
      ((2 * p).factorial : ℝ) / lam ^ (2 * p) *
        (Real.exp (lam * S ω) + Real.exp ((-lam) * S ω)) := by
    intro ω
    have h1 : (lam * |S ω|) ^ (2 * p) / ((2 * p).factorial : ℝ) ≤ Real.exp (lam * |S ω|) :=
      Real.pow_div_factorial_le_exp (lam * |S ω|) (by positivity) (2 * p)
    have h2 : Real.exp (lam * |S ω|) ≤ Real.exp (lam * S ω) + Real.exp ((-lam) * S ω) := by
      rcases le_or_gt 0 (S ω) with hS | hS
      · rw [abs_of_nonneg hS]
        linarith [Real.exp_pos ((-lam) * S ω)]
      · rw [abs_of_neg hS, mul_neg, ← neg_mul]
        linarith [Real.exp_pos (lam * S ω)]
    have h3 : (lam * |S ω|) ^ (2 * p) = lam ^ (2 * p) * (S ω) ^ (2 * p) := by
      rw [mul_pow]
      congr 1
      rw [pow_mul, sq_abs, ← pow_mul]
    have h4 : (lam ^ (2 * p) * (S ω) ^ (2 * p)) / ((2 * p).factorial : ℝ) ≤
        Real.exp (lam * S ω) + Real.exp ((-lam) * S ω) := by
      rw [← h3]
      exact h1.trans h2
    have hfac_pos : (0 : ℝ) < ((2 * p).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hlam_pow_pos : 0 < lam ^ (2 * p) := pow_pos hlam_pos _
    rw [div_le_iff₀ hfac_pos] at h4
    rw [div_mul_eq_mul_div, le_div_iff₀ hlam_pow_pos]
    linarith
  have havg : radAvg (fun ω => (S ω) ^ (2 * p)) ≤
      ((2 * p).factorial : ℝ) / lam ^ (2 * p) *
        (radAvg (fun ω => Real.exp (lam * S ω)) +
         radAvg (fun ω => Real.exp ((-lam) * S ω))) := by
    unfold radAvg
    rw [← mul_add, ← Finset.sum_add_distrib, ← mul_assoc,
      mul_comm (((2 * p).factorial : ℝ) / lam ^ (2 * p)), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun ω _ => hpt ω
  have hmgf1 : radAvg (fun ω => Real.exp (lam * S ω)) ≤ Real.exp (p : ℝ) := by
    have h := radAvg_exp_linear_le a ha lam
    rwa [hlam_sq, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h
  have hmgf2 : radAvg (fun ω => Real.exp ((-lam) * S ω)) ≤ Real.exp (p : ℝ) := by
    have h := radAvg_exp_linear_le a ha (-lam)
    rwa [neg_sq, hlam_sq, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h
  have hfac : ((2 * p).factorial : ℝ) ≤ (2 * (p : ℝ)) ^ (2 * p) := by
    exact_mod_cast Nat.factorial_le_pow (2 * p)
  have hexp1 : Real.exp 1 ≤ 4 := by
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have hmul : Real.exp (1 / 2 : ℝ) * (1 / 2 : ℝ) ≤ 1 := by
      calc Real.exp (1 / 2 : ℝ) * (1 / 2 : ℝ)
          ≤ Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) := by gcongr
        _ = 1 := by rw [← Real.exp_add]; norm_num
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by linarith
    have hsq : Real.exp 1 = (Real.exp (1 / 2 : ℝ)) ^ 2 := by
      rw [sq, ← Real.exp_add]
      norm_num
    rw [hsq]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hexp_p : Real.exp (p : ℝ) ≤ (4 : ℝ) ^ p := by
    have : Real.exp (p : ℝ) = (Real.exp 1) ^ p := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [this]
    exact pow_le_pow_left₀ (Real.exp_nonneg 1) hexp1 p
  have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ p := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hp
  have hdiv : ((2 * p).factorial : ℝ) / lam ^ (2 * p) ≤ (2 * (p : ℝ)) ^ p := by
    rw [hlam_pow, div_le_iff₀ (by positivity)]
    have hpow : (2 * (p : ℝ)) ^ (2 * p) = (2 * (p : ℝ)) ^ p * (2 * (p : ℝ)) ^ p := by
      rw [two_mul p, pow_add]
    linarith
  calc radAvg (fun ω => (S ω) ^ (2 * p))
      ≤ ((2 * p).factorial : ℝ) / lam ^ (2 * p) *
          (radAvg (fun ω => Real.exp (lam * S ω)) +
           radAvg (fun ω => Real.exp ((-lam) * S ω))) := havg
    _ ≤ (2 * (p : ℝ)) ^ p * (Real.exp (p : ℝ) + Real.exp (p : ℝ)) := by
        apply mul_le_mul hdiv (add_le_add hmgf1 hmgf2)
        · exact add_nonneg (by unfold radAvg; positivity) (by unfold radAvg; positivity)
        · positivity
    _ = 2 * (2 * (p : ℝ)) ^ p * Real.exp (p : ℝ) := by ring
    _ ≤ (2 : ℝ) ^ p * (2 * (p : ℝ)) ^ p * (4 : ℝ) ^ p := by
        gcongr
    _ = (16 : ℝ) ^ p * (p : ℝ) ^ p := by
        rw [mul_pow]
        have : (16 : ℝ) ^ p = (2 : ℝ) ^ p * (2 : ℝ) ^ p * (4 : ℝ) ^ p := by
          rw [← mul_pow, ← mul_pow]; norm_num
        rw [this]
        ring
    _ ≤ (36 : ℝ) ^ p * (p : ℝ) ^ p := by
        gcongr
        norm_num
    _ = (6 : ℝ) ^ (2 * p) * (p : ℝ) ^ p := by
        rw [pow_mul]
        norm_num

/-- Volume-packing bound: any `1/4`-separated finite subset of the closed unit ball in
`EuclideanSpace ℝ (Fin d)` has cardinality at most `9 ^ d`. -/
lemma card_le_nine_pow_of_quarter_separated {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d)))
    (hS_ball : ∀ x ∈ S, ‖x‖ ≤ 1)
    (hS_sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (1 : ℝ) / 4 < ‖x - y‖) :
    S.card ≤ 9 ^ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hsub : Subsingleton (EuclideanSpace ℝ (Fin 0)) := by
      refine ⟨fun x y => ?_⟩
      ext i
      exact Fin.elim0 i
    calc
      S.card ≤ 1 := Finset.card_le_one.mpr fun x _ y _ => Subsingleton.elim x y
      _ = 9 ^ 0 := by norm_num
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    rw [← not_subsingleton_iff_nontrivial]
    intro hsub
    have h0 : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = 0 :=
      Module.finrank_zero_of_subsingleton
    rw [finrank_euclideanSpace_fin] at h0
    omega
  have hdisj : Set.PairwiseDisjoint (S : Set (EuclideanSpace ℝ (Fin d)))
      (fun x => Metric.ball x ((1 : ℝ) / 8)) := by
    intro x hx y hy hxy
    rw [Function.onFun, Set.disjoint_left]
    intro z hzx hzy
    have h1 : ‖x - y‖ ≤ ‖x - z‖ + ‖z - y‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (x - z) (z - y)
    have h2 : ‖x - z‖ < 1 / 8 := by
      rw [norm_sub_rev]
      simpa [Metric.mem_ball, dist_eq_norm] using hzx
    have h3 : ‖z - y‖ < 1 / 8 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hzy
    have h4 : (1 : ℝ) / 4 < ‖x - y‖ :=
      hS_sep x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hxy
    linarith
  have hsub : (⋃ x ∈ S, Metric.ball x ((1 : ℝ) / 8)) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((9 : ℝ) / 8) := by
    intro z hz
    simp only [Set.mem_iUnion, Metric.mem_ball, dist_eq_norm, sub_zero] at hz ⊢
    rcases hz with ⟨x, hx, hzx⟩
    have hx1 : ‖x‖ ≤ 1 := hS_ball x hx
    have htri : ‖z‖ ≤ ‖z - x‖ + ‖x‖ := by
      simpa [sub_add_cancel] using norm_add_le (z - x) x
    linarith
  have hmeas : ∑ x ∈ S, volume (Metric.ball x ((1 : ℝ) / 8)) ≤
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((9 : ℝ) / 8)) := by
    rw [← measure_biUnion_finset hdisj (fun x _ => Metric.isOpen_ball.measurableSet)]
    exact measure_mono hsub
  simp_rw [Measure.addHaar_ball volume _ (by norm_num : (0 : ℝ) ≤ 1 / 8),
    finrank_euclideanSpace_fin] at hmeas
  rw [Measure.addHaar_ball volume 0 (by norm_num : (0 : ℝ) ≤ 9 / 8),
    finrank_euclideanSpace_fin, Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hmeas
  have hball_pos : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have htop : ENNReal.ofReal (((9 : ℝ) / 8) ^ d) *
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  have hreal := ENNReal.toReal_mono htop hmeas
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ ((1 : ℝ) / 8) ^ d),
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ ((9 : ℝ) / 8) ^ d)] at hreal
  have h1 : (S.card : ℝ) * ((1 : ℝ) / 8) ^ d ≤ ((9 : ℝ) / 8) ^ d :=
    le_of_mul_le_mul_right hreal hball_pos
  have h2 : (S.card : ℝ) * ((1 : ℝ) / 8) ^ d ≤ (9 : ℝ) ^ d * ((1 : ℝ) / 8) ^ d := by
    simpa [div_eq_mul_inv, mul_pow] using h1
  have h3 : (S.card : ℝ) ≤ (9 : ℝ) ^ d :=
    le_of_mul_le_mul_right h2 (by positivity)
  exact_mod_cast h3

/-- Existence of a `1/4`-net of cardinality at most `9 ^ d` on the closed unit ball
of `EuclideanSpace ℝ (Fin d)`. -/
lemma exists_quarter_net_closedBall (d : ℕ) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin d)),
      (∀ x ∈ N, ‖x‖ ≤ 1) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ 1 → ∃ y ∈ N, ‖x - y‖ ≤ 1 / 4) ∧
      N.card ≤ 9 ^ d := by
  classical
  let P : ℕ → Prop := fun k =>
    ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
      (∀ x ∈ S, ‖x‖ ≤ 1) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → (1 : ℝ) / 4 < ‖x - y‖) ∧
      S.card = k
  have hP0 : P 0 := ⟨∅, by simp, by simp, by simp⟩
  let k := Nat.findGreatest P (9 ^ d)
  have hPk : P k := Nat.findGreatest_spec (Nat.zero_le _) hP0
  rcases hPk with ⟨N, hN_ball, hN_sep, hN_card⟩
  refine ⟨N, hN_ball, ?_, by rw [hN_card]; exact Nat.findGreatest_le _⟩
  intro x hx
  by_contra h
  push Not at h
  have hxN : x ∉ N := fun hxN => by
    have hlt := h x hxN
    simp at hlt
    linarith
  have hS_ball : ∀ z ∈ insert x N, ‖z‖ ≤ 1 := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzN
    · exact hx
    · exact hN_ball z hzN
  have hS_sep : ∀ z₁ ∈ insert x N, ∀ z₂ ∈ insert x N, z₁ ≠ z₂ → (1 : ℝ) / 4 < ‖z₁ - z₂‖ := by
    intro z₁ hz₁ z₂ hz₂ hne
    rcases Finset.mem_insert.mp hz₁ with rfl | hz₁N <;>
      rcases Finset.mem_insert.mp hz₂ with rfl | hz₂N
    · exact (hne rfl).elim
    · exact h z₂ hz₂N
    · rw [norm_sub_rev]
      exact h z₁ hz₁N
    · exact hN_sep z₁ hz₁N z₂ hz₂N hne
  have hcard : (insert x N).card = k + 1 := by
    rw [Finset.card_insert_of_notMem hxN, hN_card]
  have hle : k + 1 ≤ 9 ^ d := by
    rw [← hcard]
    exact card_le_nine_pow_of_quarter_separated (insert x N) hS_ball hS_sep
  have hk1 : k + 1 ≤ k := Nat.le_findGreatest hle ⟨insert x N, hS_ball, hS_sep, hcard⟩
  omega

end PaperLib.Probability.RandomMatrix.InhomogeneousBernoulliNorm
