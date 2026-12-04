module

public import PaperLib.InformationTheory.Coding.SkewCode.Basic
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Time-Varying Periodic Representation of Skew Convolutional Codes

This module develops the time-domain convolutional representation and periodicity theory for skew
convolutional codes over $(F, \theta)$:

* Writing a skew polynomial generator matrix $G(D) \in F[D; \theta]^{k \times n}$ as
  $G(D) = \sum_{i = 0}^\mu G_i D^i$ with $G_i \in M_{k \times n}(F)$ and memory $\mu$, causal
  encoding $v(D) = u(D) G(D)$ acts on nonnegative-time blocks via the time-varying skew convolution
  $$v_t = \sum_{i = 0}^{\min(t, \mu)} u_{t - i} \, \theta^{t - i}(G_i).$$
* Equivalently, $v = u G$ in terms of the semi-infinite block upper-triangular scalar matrix $G$
  whose $(s, t)$-block is $\theta^s(G_{t - s})$ for $0 \le t - s \le \mu$ and $0$ otherwise, or
  equivalently $\theta^t(\widetilde{G}_{t - s})$ where $\widetilde{G}_i = \theta^{-i}(G_i)$.
* Applying any ring automorphism $\theta^i$ preserves row linear independence and matrix rank, so
  full-rank $G_0$ persists across all time steps $\theta^i(G_0)$.
* Whenever $\theta^m = \mathrm{id}_F$ ($m \ge 1$), the minimal positive period $\tau$ of the
  coefficient matrices $G_j$ satisfies $1 \le \tau \le m$ and $\tau \mid m$, the semi-infinite
  matrix $G$ is $\tau$-periodic ($G_{s + \tau, t + \tau} = G_{s, t}$), all entry coefficients of
  $G(D)$ lie in the fixed subfield $F^{\theta^\tau}$, and when $|F| = q^m$ with Frobenius
  $\theta(a) = a^q$, $F^{\theta^\tau}$ is the unique subfield of order $q^\tau$.

## Main definitions

* `PaperLib.SkewConvCode.mapMatrix`, `PaperLib.SkewConvCode.coeffMatrix`,
  `PaperLib.SkewConvCode.rowDegree`, `PaperLib.SkewConvCode.memory`,
  `PaperLib.SkewConvCode.externalDegree`, `PaperLib.SkewConvCode.polyWord`: entrywise automorphism
  action, matrix-coefficient decomposition, and degree invariants.
* `PaperLib.SkewConvCode.skewConvEncode`, `PaperLib.SkewConvCode.scalarBlockGenMatrix`,
  `PaperLib.SkewConvCode.scalarGenEntry`, `PaperLib.SkewConvCode.scalarBlockVecMul`,
  `PaperLib.SkewConvCode.tildeCoeffMatrix`: time-domain skew convolution, semi-infinite scalar
  generator matrix $G$, and transformed coefficient matrices $\widetilde{G}_i = \theta^{-i}(G_i)$.
* `PaperLib.SkewConvCode.period`, `PaperLib.SkewConvCode.fixedSubfield`: minimal positive period
  $\tau$ and fixed subfield $F^\alpha$.

## Main results

* `PaperLib.SkewConvCode.isCausal_vecMul_ofPolyMatrix`,
  `PaperLib.SkewConvCode.seqCoeff_vecMul_ofPolyMatrix`,
  `PaperLib.SkewConvCode.scalarBlockVecMul_eq_skewConvEncode`,
  `PaperLib.SkewConvCode.scalarBlockGenMatrix_eq_tilde`: exact bridge between rational matrix
  multiplication $u(D) G(D)$, time-domain skew convolution, and the semi-infinite scalar matrix.
* `PaperLib.SkewConvCode.linearIndependent_rows_coeffMatrix_zero_pow`,
  `PaperLib.SkewConvCode.rank_coeffMatrix_zero_pow`: persistence of full row rank of
  $\theta^i(G_0)$.
* `PaperLib.SkewConvCode.period_pos`, `PaperLib.SkewConvCode.period_le`,
  `PaperLib.SkewConvCode.period_dvd`, `PaperLib.SkewConvCode.scalarBlockGenMatrix_periodic`,
  `PaperLib.SkewConvCode.skewConvEncode_periodic_shift`,
  `PaperLib.SkewConvCode.coeff_mem_fixedSubfield_period`,
  `PaperLib.SkewConvCode.period_frobenius_finiteField`: minimal period $\tau \mid m$,
  $\tau$-periodicity of $G$, shift equivariance, and fixed-subfield order $q^\tau$ over
  $\mathbb{F}_{q^m}$.

## References

* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes* (2003), Cambridge
  University Press, ISBN 978-0-521-78280-7.
* R. Lidl and H. Niederreiter, *Finite Fields* (2nd ed., 1996), Encyclopedia of Mathematics and
  its Applications **20**, Cambridge University Press, doi:10.1017/cbo9780511525926.
* O. Ore, *Theory of non-commutative polynomials* (1933), Annals of Mathematics **34**, 480–508,
  doi:10.2307/1968173.
* V. Sidorenko, W. Li, O. Günlü, and G. Kramer, *On Skew Convolutional and Trellis Codes* (2021),
  IEEE Information Theory Workshop (ITW), doi:10.1109/itw46852.2021.9457682.
-/

public section

namespace PaperLib.SkewConvCode

/-! ### Entrywise ring-automorphism action on matrices -/

section MapMatrix

variable {R S T : Type*} [Ring R] [Ring S] [Ring T] {k m n : ℕ}

/-- Apply a ring isomorphism $\sigma : R \simeq+* S$ entrywise to a $k \times n$ matrix. -/
@[expose] def mapMatrix (σ : R ≃+* S) (M : Matrix (Fin k) (Fin n) R) :
    Matrix (Fin k) (Fin n) S :=
  Matrix.of fun r c ↦ σ (M r c)

/-- Definitional unfolding of `PaperLib.SkewConvCode.mapMatrix`. -/
theorem mapMatrix_def (σ : R ≃+* S) (M : Matrix (Fin k) (Fin n) R) :
    mapMatrix σ M = Matrix.of fun r c ↦ σ (M r c) :=
  rfl

@[simp, grind =]
theorem mapMatrix_apply (σ : R ≃+* S) (M : Matrix (Fin k) (Fin n) R) (r : Fin k) (c : Fin n) :
    mapMatrix σ M r c = σ (M r c) :=
  rfl

@[simp]
theorem mapMatrix_zero (σ : R ≃+* S) :
    mapMatrix σ (0 : Matrix (Fin k) (Fin n) R) = 0 := by
  ext r c
  simp

@[simp]
theorem mapMatrix_add (σ : R ≃+* S) (A B : Matrix (Fin k) (Fin n) R) :
    mapMatrix σ (A + B) = mapMatrix σ A + mapMatrix σ B := by
  ext r c
  simp

@[simp]
theorem mapMatrix_mul (σ : R ≃+* S) (A : Matrix (Fin k) (Fin m) R)
    (B : Matrix (Fin m) (Fin n) R) :
    mapMatrix σ (A * B) = mapMatrix σ A * mapMatrix σ B := by
  ext r c
  simp [Matrix.mul_apply, map_sum, map_mul]

@[simp]
theorem mapMatrix_refl (M : Matrix (Fin k) (Fin n) R) :
    mapMatrix (RingEquiv.refl R) M = M := by
  ext r c
  simp

/-- Entrywise action of composed ring isomorphisms `σ.trans τ` factors as
`mapMatrix τ (mapMatrix σ M)`. -/
theorem mapMatrix_trans (σ : R ≃+* S) (τ : S ≃+* T) (M : Matrix (Fin k) (Fin n) R) :
    mapMatrix τ (mapMatrix σ M) = mapMatrix (σ.trans τ) M := by
  ext r c
  simp

end MapMatrix

/-! ### Matrix-coefficient decomposition and degrees -/

section CoeffMatrices

variable {F : Type*} [Ring F] {θ : F ≃+* F} {k n : ℕ}

/-- The $i$-th scalar $k \times n$ coefficient matrix $G_i \in M_{k \times n}(F)$ of a skew
polynomial matrix $G(D) \in F[D; \theta]^{k \times n}$. -/
@[expose] noncomputable def coeffMatrix
    (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)) (i : ℕ) : Matrix (Fin k) (Fin n) F :=
  Matrix.of fun r c ↦ (G r c).coeff i

/-- Definitional unfolding of `PaperLib.SkewConvCode.coeffMatrix`. -/
theorem coeffMatrix_def (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)) (i : ℕ) :
    coeffMatrix G i = Matrix.of fun r c ↦ (G r c).coeff i :=
  rfl

@[simp, grind =]
theorem coeffMatrix_apply (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ))
    (i : ℕ) (r : Fin k) (c : Fin n) :
    coeffMatrix G i r c = (G r c).coeff i :=
  rfl

@[simp]
theorem coeffMatrix_zero (i : ℕ) :
    coeffMatrix (0 : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)) i = 0 := by
  ext r c
  simp

@[simp]
theorem coeffMatrix_add (G H : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)) (i : ℕ) :
    coeffMatrix (G + H) i = coeffMatrix G i + coeffMatrix H i := by
  ext r c
  simp

/-- The $i$-th row degree $\nu_i = \max_j \deg(G_{ij})$ of a skew polynomial matrix
$G(D) \in F[D; \theta]^{k \times n}$. -/
@[expose] noncomputable def rowDegree
    (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)) (i : Fin k) : ℕ :=
  Finset.univ.sup fun j : Fin n ↦ (G i j).natDegree

/-- Definitional unfolding of `PaperLib.SkewConvCode.rowDegree`. -/
theorem rowDegree_def (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)) (i : Fin k) :
    rowDegree G i = Finset.univ.sup fun j : Fin n ↦ (G i j).natDegree :=
  rfl

/-- Every entry degree in row `i` of $G(D)$ is at most `rowDegree G i`. -/
theorem natDegree_le_rowDegree (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ))
    (i : Fin k) (j : Fin n) :
    (G i j).natDegree ≤ rowDegree G i :=
  Finset.le_sup (f := fun j : Fin n ↦ (G i j).natDegree) (Finset.mem_univ j)

/-- The memory $\mu = \max_{i, j} \deg(G_{ij})$ of a skew polynomial matrix
$G(D) \in F[D; \theta]^{k \times n}$. -/
@[expose] noncomputable def memory (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)) : ℕ :=
  Finset.univ.sup fun p : Fin k × Fin n ↦ (G p.1 p.2).natDegree

/-- Definitional unfolding of `PaperLib.SkewConvCode.memory`. -/
theorem memory_def (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)) :
    memory G = Finset.univ.sup fun p : Fin k × Fin n ↦ (G p.1 p.2).natDegree :=
  rfl

/-- Every entry degree of $G(D)$ is at most `memory G`. -/
theorem natDegree_le_memory (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ))
    (i : Fin k) (j : Fin n) :
    (G i j).natDegree ≤ memory G :=
  Finset.le_sup (f := fun p : Fin k × Fin n ↦ (G p.1 p.2).natDegree)
    (Finset.mem_univ (i, j))

/-- Every row degree of $G(D)$ is at most `memory G`. -/
theorem rowDegree_le_memory (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)) (i : Fin k) :
    rowDegree G i ≤ memory G := by
  rw [rowDegree_def]
  exact Finset.sup_le fun j _ ↦ natDegree_le_memory G i j

/-- For any index $i > \mathrm{memory}(G)$, the scalar coefficient matrix $G_i$ vanishes. -/
theorem coeffMatrix_eq_zero_of_memory_lt
    {G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)} {i : ℕ} (hi : memory G < i) :
    coeffMatrix G i = 0 := by
  ext r c
  rw [coeffMatrix_apply, Matrix.zero_apply]
  exact TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt
    (lt_of_le_of_lt (natDegree_le_memory G r c) hi)

/-- The external degree $\nu = \sum_{i = 1}^k \nu_i$ of a skew polynomial matrix
$G(D) \in F[D; \theta]^{k \times n}$. -/
@[expose] noncomputable def externalDegree
    (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)) : ℕ :=
  ∑ i : Fin k, rowDegree G i

/-- Definitional unfolding of `PaperLib.SkewConvCode.externalDegree`. -/
theorem externalDegree_def (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)) :
    externalDegree G = ∑ i : Fin k, rowDegree G i :=
  rfl

/-- Encode a finite prefix $u_0, \dots, u_{N-1} \in F^k$ as a tuple of skew polynomials
$u(D) = \sum_{t = 0}^{N - 1} u_t D^t \in F[D; \theta]^k$. -/
@[expose] noncomputable def polyWord (θ : F ≃+* F) (u : ℕ → Fin k → F) (N : ℕ) :
    Fin k → SkewPolynomialRing F θ :=
  fun i ↦ ∑ t ∈ Finset.range N, SkewPolynomialRing.monomial t (u t i)

/-- Definitional unfolding of `PaperLib.SkewConvCode.polyWord`. -/
theorem polyWord_def (θ : F ≃+* F) (u : ℕ → Fin k → F) (N : ℕ) :
    polyWord θ u N =
      fun i ↦ ∑ t ∈ Finset.range N, SkewPolynomialRing.monomial t (u t i) :=
  rfl

@[simp, grind =]
theorem coeff_polyWord (θ : F ≃+* F) (u : ℕ → Fin k → F) (N : ℕ) (i : Fin k) (t : ℕ) :
    (polyWord θ u N i).coeff t = if t < N then u t i else 0 := by
  rw [polyWord_def]
  change TauCeti.OreExtension.coeff
    (∑ s ∈ Finset.range N, SkewPolynomialRing.monomial s (u s i)) t = _
  rw [TauCeti.OreExtension.finsetSum_coeff]
  by_cases ht : t < N
  · simp only [ht, ↓reduceIte]
    rw [Finset.sum_eq_single t]
    · change (SkewPolynomialRing.monomial t (u t i) :
        SkewPolynomialRing F θ).coeff t = u t i
      simp
    · intro s _ hst
      change (SkewPolynomialRing.monomial s (u s i) : SkewPolynomialRing F θ).coeff t = 0
      simp [hst]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr ht)).elim
  · simp only [ht, ↓reduceIte]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hsN : s < N := Finset.mem_range.mp hs
    change (SkewPolynomialRing.monomial s (u s i) : SkewPolynomialRing F θ).coeff t = 0
    simp [show s ≠ t by omega]

end CoeffMatrices

/-! ### Time-domain skew convolution and semi-infinite scalar generator matrices -/

section ConvolutionAndScalarMatrix

variable {F : Type*} [Ring F] {θ : F ≃+* F} {k n : ℕ}

/-- Time-domain skew convolution encoder: given a polynomial generator matrix $G(D)$ of memory
$\mu$ and a causal information sequence $u_0, u_1, \dots \in F^k$, the output block at time
$t \in \mathbb{N}$ is
$$v_t = \sum_{i = 0}^{\min(t, \mu)} u_{t - i} \, \theta^{t - i}(G_i).$$ -/
@[expose] noncomputable def skewConvEncode (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ))
    (u : ℕ → Fin k → F) (t : ℕ) : Fin n → F :=
  ∑ i ∈ Finset.range (min t (memory G) + 1),
    Matrix.vecMul (u (t - i)) (mapMatrix (θ ^ (t - i)) (coeffMatrix G i))

/-- Definitional unfolding of `PaperLib.SkewConvCode.skewConvEncode`. -/
theorem skewConvEncode_def (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ))
    (u : ℕ → Fin k → F) (t : ℕ) :
    skewConvEncode G u t =
      ∑ i ∈ Finset.range (min t (memory G) + 1),
        Matrix.vecMul (u (t - i)) (mapMatrix (θ ^ (t - i)) (coeffMatrix G i)) :=
  rfl

/-- Additivity of `skewConvEncode` in the input sequence $u$. -/
theorem skewConvEncode_add (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ))
    (u w : ℕ → Fin k → F) (t : ℕ) :
    skewConvEncode G (u + w) t = skewConvEncode G u t + skewConvEncode G w t := by
  simp only [skewConvEncode_def, Pi.add_apply, Matrix.add_vecMul, Finset.sum_add_distrib]

/-- Left $F$-linearity of `skewConvEncode` in the input sequence $u$. -/
theorem skewConvEncode_smul (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ))
    (c : F) (u : ℕ → Fin k → F) (t : ℕ) :
    skewConvEncode G (fun s i ↦ c * u s i) t = fun j ↦ c * skewConvEncode G u t j := by
  ext j
  simp only [skewConvEncode_def, Finset.sum_apply, Matrix.vecMul, dotProduct, mapMatrix_apply,
    Finset.mul_sum, mul_assoc]

/-- Truncated skew convolution sum for any memory bound $\mu \ge \mathrm{memory}(G)$. -/
theorem skewConvEncode_eq_sum_of_memory_le
    {G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)} {μ : ℕ} (hμ : memory G ≤ μ)
    (u : ℕ → Fin k → F) (t : ℕ) :
    skewConvEncode G u t =
      ∑ i ∈ Finset.range (min t μ + 1),
        Matrix.vecMul (u (t - i)) (mapMatrix (θ ^ (t - i)) (coeffMatrix G i)) := by
  rw [skewConvEncode_def]
  refine Finset.sum_subset
    (Finset.range_mono (Nat.succ_le_succ (min_le_min_left t hμ))) fun i hi hnot ↦ ?_
  have hit : i ≤ min t μ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have himem : ¬ (i ≤ min t (memory G)) := fun h ↦ hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
  have hlt : memory G < i := by omega
  rw [coeffMatrix_eq_zero_of_memory_lt hlt, mapMatrix_zero, Matrix.vecMul_zero]

/-- Re-indexed skew convolution sum over emission time $s = t - i \in \{0, \dots, t\}$:
$$v_t = \sum_{s = 0}^t u_s \, \theta^s(G_{t - s}).$$ -/
theorem skewConvEncode_eq_sum_range (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ))
    (u : ℕ → Fin k → F) (t : ℕ) :
    skewConvEncode G u t =
      ∑ s ∈ Finset.range (t + 1),
        Matrix.vecMul (u s) (mapMatrix (θ ^ s) (coeffMatrix G (t - s))) := by
  have hle : min t (memory G) ≤ t := min_le_left t (memory G)
  have hsub :
      (∑ i ∈ Finset.range (min t (memory G) + 1),
          Matrix.vecMul (u (t - i)) (mapMatrix (θ ^ (t - i)) (coeffMatrix G i))) =
        ∑ i ∈ Finset.range (t + 1),
          Matrix.vecMul (u (t - i)) (mapMatrix (θ ^ (t - i)) (coeffMatrix G i)) := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hle)) fun i hi hnot ↦ ?_
    have hit : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have himin : ¬ (i ≤ min t (memory G)) :=
      fun h ↦ hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    have hlt : memory G < i := by omega
    rw [coeffMatrix_eq_zero_of_memory_lt hlt, mapMatrix_zero, Matrix.vecMul_zero]
  rw [skewConvEncode_def, hsub]
  refine Finset.sum_nbij' (fun i ↦ t - i) (fun s ↦ t - s) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi ⊢
    omega
  · intro s hs
    rw [Finset.mem_range] at hs ⊢
    omega
  · intro i hi
    rw [Finset.mem_range] at hi
    omega
  · intro s hs
    rw [Finset.mem_range] at hs
    omega
  · intro i hi
    rw [Finset.mem_range] at hi
    have hts : t - (t - i) = i := by omega
    rw [hts]

/-- Semi-infinite scalar block generator matrix $G$ of a skew polynomial matrix
$G(D) \in F[D; \theta]^{k \times n}$: the $(s, t)$-block ($s, t \in \mathbb{N}$) is
$\theta^s(G_{t - s})$ when $0 \le t - s \le \mathrm{memory}(G)$ and $0$ otherwise. -/
@[expose] noncomputable def scalarBlockGenMatrix
    (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)) (s t : ℕ) :
    Matrix (Fin k) (Fin n) F :=
  if s ≤ t ∧ t - s ≤ memory G then mapMatrix (θ ^ s) (coeffMatrix G (t - s)) else 0

/-- Definitional unfolding of `PaperLib.SkewConvCode.scalarBlockGenMatrix`. -/
theorem scalarBlockGenMatrix_def (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ))
    (s t : ℕ) :
    scalarBlockGenMatrix G s t =
      if s ≤ t ∧ t - s ≤ memory G then mapMatrix (θ ^ s) (coeffMatrix G (t - s)) else 0 :=
  rfl

/-- Strict lower-triangular blocks (`t < s`) of `scalarBlockGenMatrix` vanish. -/
theorem scalarBlockGenMatrix_eq_zero_of_lt (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ))
    {s t : ℕ} (hst : t < s) :
    scalarBlockGenMatrix G s t = 0 := by
  rw [scalarBlockGenMatrix_def, ite_eq_right]
  intro h
  omega

/-- Blocks of `scalarBlockGenMatrix` beyond the memory (`memory G < t - s`) vanish. -/
theorem scalarBlockGenMatrix_eq_zero_of_memory_lt
    (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)) {s t : ℕ} (hmem : memory G < t - s) :
    scalarBlockGenMatrix G s t = 0 := by
  rw [scalarBlockGenMatrix_def, ite_eq_right]
  intro h
  omega

/-- For `s ≤ t`, the `(s, t)`-block of `scalarBlockGenMatrix` equals
$\theta^s(G_{t - s})$ unconditionally in $t - s$. -/
theorem scalarBlockGenMatrix_eq (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ))
    {s t : ℕ} (hst : s ≤ t) :
    scalarBlockGenMatrix G s t = mapMatrix (θ ^ s) (coeffMatrix G (t - s)) := by
  rw [scalarBlockGenMatrix_def]
  split_ifs with h
  · rfl
  · have hlt : memory G < t - s := by omega
    rw [coeffMatrix_eq_zero_of_memory_lt hlt, mapMatrix_zero]

/-- Scalar entry at row `r` and column `c` of the semi-infinite scalar generator matrix $G$,
where block `(r / k, c / n)` is `scalarBlockGenMatrix G (r / k) (c / n)`. -/
@[expose] noncomputable def scalarGenEntry
    (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)) (r c : ℕ) : F :=
  if hk : 0 < k then
    if hn : 0 < n then
      scalarBlockGenMatrix G (r / k) (c / n) ⟨r % k, Nat.mod_lt r hk⟩ ⟨c % n, Nat.mod_lt c hn⟩
    else 0
  else 0

/-- Block vector-matrix product $v_t = (u G)_t = \sum_{s = 0}^t u_s \, G_{s, t}$ against the
semi-infinite scalar generator matrix $G$. -/
@[expose] noncomputable def scalarBlockVecMul
    (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)) (u : ℕ → Fin k → F) (t : ℕ) :
    Fin n → F :=
  ∑ s ∈ Finset.range (t + 1), Matrix.vecMul (u s) (scalarBlockGenMatrix G s t)

/-- Definitional unfolding of `PaperLib.SkewConvCode.scalarBlockVecMul`. -/
theorem scalarBlockVecMul_def (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ))
    (u : ℕ → Fin k → F) (t : ℕ) :
    scalarBlockVecMul G u t =
      ∑ s ∈ Finset.range (t + 1), Matrix.vecMul (u s) (scalarBlockGenMatrix G s t) :=
  rfl

/-- The semi-infinite scalar matrix encoding rule $v_t = (u G)_t$ coincides with the time-domain
skew convolution `skewConvEncode G u t`. -/
theorem scalarBlockVecMul_eq_skewConvEncode (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ))
    (u : ℕ → Fin k → F) (t : ℕ) :
    scalarBlockVecMul G u t = skewConvEncode G u t := by
  rw [scalarBlockVecMul_def, skewConvEncode_eq_sum_range]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hst : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  rw [scalarBlockGenMatrix_eq G hst]

/-- Transformed coefficient matrices $\widetilde{G}_i = \theta^{-i}(G_i)$ satisfying
$G_i = \theta^i(\widetilde{G}_i)$. -/
@[expose] noncomputable def tildeCoeffMatrix
    (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)) (i : ℕ) : Matrix (Fin k) (Fin n) F :=
  mapMatrix (θ.symm ^ i) (coeffMatrix G i)

/-- Definitional unfolding of `PaperLib.SkewConvCode.tildeCoeffMatrix`. -/
theorem tildeCoeffMatrix_def (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)) (i : ℕ) :
    tildeCoeffMatrix G i = mapMatrix (θ.symm ^ i) (coeffMatrix G i) :=
  rfl

@[simp, grind =]
theorem tildeCoeffMatrix_apply (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ))
    (i : ℕ) (r : Fin k) (c : Fin n) :
    tildeCoeffMatrix G i r c = (θ.symm ^ i) ((G r c).coeff i) :=
  rfl

private lemma pow_apply_pow_symm {R : Type*} [Ring R] (α : R ≃+* R) :
    ∀ (i : ℕ) (x : R), (α ^ i) ((α.symm ^ i) x) = x
  | 0, x => by simp
  | i + 1, x => by
    rw [RingEquiv.pow_succ_apply, pow_succ]
    change α ((α ^ i) ((α.symm ^ i) (α.symm x))) = x
    rw [pow_apply_pow_symm α i, α.apply_symm_apply]

private lemma pow_add_apply {R : Type*} [Ring R] (α : R ≃+* R) (a b : ℕ) (x : R) :
    (α ^ (a + b)) x = (α ^ a) ((α ^ b) x) := by
  rw [pow_add]
  rfl

/-- Recover $G_i = \theta^i(\widetilde{G}_i)$ from $\widetilde{G}_i = \theta^{-i}(G_i)$. -/
theorem map_pow_tildeCoeffMatrix (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)) (i : ℕ) :
    mapMatrix (θ ^ i) (tildeCoeffMatrix G i) = coeffMatrix G i := by
  ext r c
  exact pow_apply_pow_symm θ i ((G r c).coeff i)

/-- Equivalent representation of the semi-infinite scalar generator matrix: the $(s, t)$-block
($0 \le t - s \le \mathrm{memory}(G)$) equals $\theta^t(\widetilde{G}_{t - s})$. -/
theorem scalarBlockGenMatrix_eq_tilde (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ))
    (s t : ℕ) :
    scalarBlockGenMatrix G s t =
      if s ≤ t ∧ t - s ≤ memory G then
        mapMatrix (θ ^ t) (tildeCoeffMatrix G (t - s))
      else 0 := by
  rw [scalarBlockGenMatrix_def]
  split_ifs with h
  · rcases h with ⟨hst, _⟩
    ext r c
    simp only [mapMatrix_apply, tildeCoeffMatrix_apply]
    have ht_eq : s + (t - s) = t := Nat.add_sub_cancel' hst
    have hpow : (θ ^ (s + (t - s))) ((θ.symm ^ (t - s)) ((G r c).coeff (t - s))) =
        (θ ^ s) ((G r c).coeff (t - s)) := by
      rw [pow_add_apply, pow_apply_pow_symm]
    exact (congrArg (fun e : ℕ ↦ (θ ^ e) ((θ.symm ^ (t - s)) ((G r c).coeff (t - s))))
      ht_eq).symm.trans hpow |>.symm
  · rfl

end ConvolutionAndScalarMatrix

section RationalConvolutionBridge

variable {F : Type*} [DivisionRing F] {θ : F ≃+* F} {k n : ℕ}

/-- Causal rational inputs $u(D) \in F(D; \theta)^k$ map to causal encoded words
$v(D) = u(D) G(D) \in F(D; \theta)^n$ under any polynomial generator matrix $G(D)$. -/
theorem isCausal_vecMul_ofPolyMatrix (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ))
    {u : Fin k → SkewFractionField F θ} (hu : ∀ i, (u i).IsCausal) (j : Fin n) :
    (Matrix.vecMul u (ofPolyMatrix G) j).IsCausal := by
  simp only [Matrix.vecMul, dotProduct, ofPolyMatrix_apply]
  induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ((hu a).mul (SkewFractionField.isCausal_ofPoly (G a j))).add ih

/-- The nonnegative-time coefficient sequence of $v(D) = u(D) G(D)$ for causal $u(D)$ equals
the time-domain skew convolution `skewConvEncode G (fun s i ↦ (u i).seqCoeff s)`. -/
theorem seqCoeff_vecMul_ofPolyMatrix (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ))
    {u : Fin k → SkewFractionField F θ} (hu : ∀ i, (u i).IsCausal) (t : ℕ) (j : Fin n) :
    (Matrix.vecMul u (ofPolyMatrix G) j).seqCoeff t =
      skewConvEncode G (fun s i ↦ (u i).seqCoeff s) t j := by
  rw [skewConvEncode_eq_sum_range]
  simp only [Matrix.vecMul, dotProduct, ofPolyMatrix_apply, mapMatrix_apply,
    coeffMatrix_apply, Finset.sum_apply]
  have hsum_seq :
      ∀ (s : Finset (Fin k)) (f : Fin k → SkewFractionField F θ),
        (∑ i ∈ s, f i).seqCoeff t = ∑ i ∈ s, (f i).seqCoeff t := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, SkewFractionField.seqCoeff_add, ih, Finset.sum_insert ha]
  rw [hsum_seq]
  have hmul :
      (∑ i : Fin k, (u i * SkewFractionField.ofPoly (G i j)).seqCoeff t) =
        ∑ i : Fin k, ∑ s ∈ Finset.range (t + 1),
          (u i).seqCoeff s * (θ ^ s) ((G i j).coeff (t - s)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact SkewFractionField.seqCoeff_mul_ofPoly (hu i) (G i j) t
  rw [hmul, Finset.sum_comm]

end RationalConvolutionBridge

/-! ### Persistence of full row rank under $\theta^i$ -/

section RankPersistence

/-- Applying any ring automorphism $\sigma : F \simeq+* F$ entrywise preserves left row linear
independence of a matrix over a division ring $F$. -/
theorem linearIndependent_rows_map_iff {F : Type*} [DivisionRing F] {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) F) (σ : F ≃+* F) :
    LinearIndependent F (fun r : Fin k ↦ (mapMatrix σ A) r) ↔
      LinearIndependent F (fun r : Fin k ↦ A r) := by
  have himp : ∀ (B : Matrix (Fin k) (Fin n) F) (α : F ≃+* F),
      LinearIndependent F (fun r : Fin k ↦ B r) →
      LinearIndependent F (fun r : Fin k ↦ (mapMatrix α B) r) := by
    intro B α hB
    rw [Fintype.linearIndependent_iff] at hB ⊢
    intro c hc i
    have hc' : (∑ r : Fin k, α.symm (c r) • B r) = 0 := by
      ext j
      have hj := congrArg (fun x : Fin n → F ↦ x j) hc
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mapMatrix_apply,
        Pi.zero_apply] at hj ⊢
      apply α.injective
      rw [map_zero, map_sum]
      convert hj using 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_mul, α.apply_symm_apply]
    have hci := hB (fun r ↦ α.symm (c r)) hc' i
    exact α.symm.injective (hci.trans (map_zero α.symm).symm)
  refine ⟨fun h ↦ ?_, himp A σ⟩
  have hback := himp (mapMatrix σ A) σ.symm h
  have heq : mapMatrix σ.symm (mapMatrix σ A) = A := by
    ext r c
    simp
  rwa [heq] at hback

/-- Applying any ring automorphism $\sigma : F \simeq+* F$ preserves matrix rank over a field
$F$. -/
theorem rank_map_ringEquiv {F : Type*} [Field F] {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) F) (σ : F ≃+* F) :
    (mapMatrix σ A).rank = A.rank := by
  classical
  let L₁ := Submodule.span F (Set.range fun r : Fin k ↦ A r)
  let L₂ := Submodule.span F (Set.range fun r : Fin k ↦ (mapMatrix σ A) r)
  let b := Module.finBasis F L₁
  have hb_mem : ∀ i : Fin (Module.finrank F L₁),
      (fun j : Fin n ↦ σ ((b i).1 j)) ∈ L₂ := by
    intro i
    have hi : (b i).1 ∈ L₁ := (b i).2
    rw [Submodule.mem_span_range_iff_exists_fun] at hi ⊢
    rcases hi with ⟨c, hc⟩
    refine ⟨fun r ↦ σ (c r), ?_⟩
    ext j
    have hj := congrArg (fun x : Fin n → F ↦ x j) hc
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mapMatrix_apply] at hj ⊢
    rw [← hj, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ (map_mul σ (c r) (A r j)).symm
  let b₂ : Fin (Module.finrank F L₁) → L₂ :=
    fun i ↦ ⟨fun j : Fin n ↦ σ ((b i).1 j), hb_mem i⟩
  have hli : LinearIndependent F b₂ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hc₁ : (∑ r : Fin (Module.finrank F L₁), σ.symm (c r) • b r) = 0 := by
      ext j
      have hj := congrArg (fun x : L₂ ↦ x.1 j) hc
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply, b₂] at hj ⊢
      apply σ.injective
      rw [map_zero, map_sum]
      convert hj using 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_mul, σ.apply_symm_apply]
    have hci := (Fintype.linearIndependent_iff.mp b.linearIndependent)
      (fun r ↦ σ.symm (c r)) hc₁ i
    exact σ.symm.injective (hci.trans (map_zero σ.symm).symm)
  have hsp : ⊤ ≤ Submodule.span F (Set.range b₂) := by
    rintro ⟨v, hv⟩ _
    rw [Submodule.mem_span_range_iff_exists_fun] at hv ⊢
    rcases hv with ⟨c, rfl⟩
    have hv₁ : (∑ r : Fin k, σ.symm (c r) • A r) ∈ L₁ :=
      Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    let w : L₁ := ⟨∑ r : Fin k, σ.symm (c r) • A r, hv₁⟩
    refine ⟨fun i ↦ σ (b.repr w i), ?_⟩
    have hrepr : (∑ i, b.repr w i • b i) = w := b.sum_repr w
    ext j
    have hj := congrArg (fun x : L₁ ↦ x.1 j) hrepr
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, b₂, w] at hj ⊢
    simp_rw [← map_mul]
    rw [← map_sum, hj, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_mul, σ.apply_symm_apply, mapMatrix_apply]
  let basis₂ : Module.Basis (Fin (Module.finrank F L₁)) F L₂ := Module.Basis.mk hli hsp
  have hfin : Module.finrank F L₂ = Module.finrank F L₁ :=
    (Module.finrank_eq_card_basis basis₂).trans (Fintype.card_fin _)
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  exact hfin

/-- If the constant matrix $G_0 = \mathrm{coeffMatrix}\, G\, 0$ has linearly independent rows,
then $\theta^i(G_0)$ has linearly independent rows for every $i \in \mathbb{N}$. -/
theorem linearIndependent_rows_coeffMatrix_zero_pow {F : Type*} [DivisionRing F] {θ : F ≃+* F}
    {k n : ℕ} (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ))
    (hG0 : LinearIndependent F (fun r : Fin k ↦ coeffMatrix G 0 r)) (i : ℕ) :
    LinearIndependent F (fun r : Fin k ↦ (mapMatrix (θ ^ i) (coeffMatrix G 0)) r) :=
  (linearIndependent_rows_map_iff (coeffMatrix G 0) (θ ^ i)).mpr hG0

/-- Over a field $F$, $\mathrm{rank}(\theta^i(G_0)) = \mathrm{rank}(G_0)$ for every
$i \in \mathbb{N}$. -/
theorem rank_coeffMatrix_zero_pow {F : Type*} [Field F] {θ : F ≃+* F} {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)) (i : ℕ) :
    (mapMatrix (θ ^ i) (coeffMatrix G 0)).rank = (coeffMatrix G 0).rank :=
  rank_map_ringEquiv (coeffMatrix G 0) (θ ^ i)

end RankPersistence

/-! ### Periodicity and fixed subfields -/

section Periodicity

variable {F : Type*} [Field F] {θ : F ≃+* F} {k n : ℕ}

/-- The minimal positive period
$$\tau = \min \{ i > 0 \mid \forall j \in \mathbb{N},\; \theta^i(G_j) = G_j \}$$
of a skew polynomial matrix $G(D) \in F[D; \theta]^{k \times n}$ (returning `0` via `sInf` when
no positive period exists). -/
@[expose] noncomputable def period (θ : F ≃+* F)
    (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)) : ℕ :=
  sInf { i : ℕ | 0 < i ∧ ∀ j : ℕ, mapMatrix (θ ^ i) (coeffMatrix G j) = coeffMatrix G j }

/-- Definitional unfolding of `PaperLib.SkewConvCode.period`. -/
theorem period_def (θ : F ≃+* F) (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)) :
    period θ G =
      sInf { i : ℕ | 0 < i ∧ ∀ j : ℕ, mapMatrix (θ ^ i) (coeffMatrix G j) = coeffMatrix G j } :=
  rfl

private lemma mem_periodSet_of_pow_eq_refl {m : ℕ} (hm : 0 < m)
    (hθm : θ ^ m = RingEquiv.refl F) (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)) :
    m ∈ { i : ℕ | 0 < i ∧ ∀ j : ℕ, mapMatrix (θ ^ i) (coeffMatrix G j) = coeffMatrix G j } := by
  refine ⟨hm, fun j ↦ ?_⟩
  ext r c
  simp [hθm]

/-- When $\theta^m = \mathrm{id}_F$ ($m \ge 1$), the period $\tau = \mathrm{period}\, \theta\, G$
satisfies $0 < \tau$. -/
theorem period_pos {m : ℕ} (hm : 0 < m) (hθm : θ ^ m = RingEquiv.refl F)
    (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)) :
    0 < period θ G :=
  (Nat.sInf_mem (⟨m, mem_periodSet_of_pow_eq_refl hm hθm G⟩ :
    { i : ℕ |
      0 < i ∧ ∀ j : ℕ, mapMatrix (θ ^ i) (coeffMatrix G j) = coeffMatrix G j }.Nonempty)).1

/-- When $\theta^m = \mathrm{id}_F$ ($m \ge 1$), $\mathrm{period}\, \theta\, G \le m$. -/
theorem period_le {m : ℕ} (hm : 0 < m) (hθm : θ ^ m = RingEquiv.refl F)
    (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)) :
    period θ G ≤ m :=
  Nat.sInf_le (mem_periodSet_of_pow_eq_refl hm hθm G)

/-- Every coefficient matrix $G_j$ is invariant under $\theta^{\mathrm{period}\, \theta\, G}$
whenever $\theta^m = \mathrm{id}_F$ ($m \ge 1$). -/
theorem map_pow_period_coeffMatrix {m : ℕ} (hm : 0 < m) (hθm : θ ^ m = RingEquiv.refl F)
    (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)) (j : ℕ) :
    mapMatrix (θ ^ period θ G) (coeffMatrix G j) = coeffMatrix G j :=
  (Nat.sInf_mem (⟨m, mem_periodSet_of_pow_eq_refl hm hθm G⟩ :
    { i : ℕ |
      0 < i ∧ ∀ j : ℕ, mapMatrix (θ ^ i) (coeffMatrix G j) = coeffMatrix G j }.Nonempty)).2 j

/-- Every entry coefficient of $G(D)$ is fixed by $\theta^{\mathrm{period}\, \theta\, G}$
whenever $\theta^m = \mathrm{id}_F$ ($m \ge 1$). -/
theorem theta_pow_period_coeff_eq {m : ℕ} (hm : 0 < m) (hθm : θ ^ m = RingEquiv.refl F)
    (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)) (r : Fin k) (c : Fin n) (j : ℕ) :
    (θ ^ period θ G) ((G r c).coeff j) = (G r c).coeff j := by
  have hmat := congrArg (fun M : Matrix (Fin k) (Fin n) F ↦ M r c)
    (map_pow_period_coeffMatrix hm hθm G j)
  simpa using hmat

private lemma map_pow_mul_coeffMatrix
    (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)) {p : ℕ}
    (hp : ∀ j : ℕ, mapMatrix (θ ^ p) (coeffMatrix G j) = coeffMatrix G j) :
    ∀ (q j : ℕ), mapMatrix (θ ^ (p * q)) (coeffMatrix G j) = coeffMatrix G j
  | 0, j => by
    ext r c
    simp
  | q + 1, j => by
    have hprev := map_pow_mul_coeffMatrix G hp q j
    ext r c
    have hmul : p * (q + 1) = p + p * q := by ring
    rw [mapMatrix_apply, hmul, pow_add_apply]
    have h1 := congrArg (fun M : Matrix (Fin k) (Fin n) F ↦ M r c) hprev
    have h2 := congrArg (fun M : Matrix (Fin k) (Fin n) F ↦ M r c) (hp j)
    simp only [mapMatrix_apply] at h1 h2
    rw [h1, h2]

/-- Whenever $\theta^m = \mathrm{id}_F$ ($m \ge 1$), the minimal period
$\tau = \mathrm{period}\, \theta\, G$ divides $m$. -/
theorem period_dvd {m : ℕ} (hm : 0 < m) (hθm : θ ^ m = RingEquiv.refl F)
    (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)) :
    period θ G ∣ m := by
  let τ := period θ G
  have hτ_pos : 0 < τ := period_pos hm hθm G
  have hτ_fix : ∀ j : ℕ, mapMatrix (θ ^ τ) (coeffMatrix G j) = coeffMatrix G j :=
    map_pow_period_coeffMatrix hm hθm G
  have hrem_fix : ∀ j : ℕ, mapMatrix (θ ^ (m % τ)) (coeffMatrix G j) = coeffMatrix G j := by
    intro j
    have hdiv : τ * (m / τ) + m % τ = m := Nat.div_add_mod m τ
    ext r c
    have hm_fix : (θ ^ m) ((G r c).coeff j) = (G r c).coeff j := by
      simp [hθm]
    have hq_fix : (θ ^ (τ * (m / τ))) ((G r c).coeff j) = (G r c).coeff j := by
      have hq := congrArg (fun M : Matrix (Fin k) (Fin n) F ↦ M r c)
        (map_pow_mul_coeffMatrix G hτ_fix (m / τ) j)
      simpa using hq
    rw [mapMatrix_apply, coeffMatrix_apply]
    apply (θ ^ (τ * (m / τ))).injective
    rw [← pow_add_apply, hdiv, hm_fix, hq_fix]
  by_contra hdvd
  have hrem_pos : 0 < m % τ := Nat.pos_of_ne_zero (fun h0 ↦ hdvd (Nat.dvd_of_mod_eq_zero h0))
  have hle : τ ≤ m % τ := Nat.sInf_le ⟨hrem_pos, hrem_fix⟩
  exact (not_le_of_gt (Nat.mod_lt m hτ_pos)) hle

/-- The semi-infinite scalar generator matrix $G$ is $\tau$-periodic:
$G_{s + \tau, t + \tau} = G_{s, t}$ for all $s, t \in \mathbb{N}$ whenever $\tau$ fixes all
coefficient matrices $G_j$. -/
theorem scalarBlockGenMatrix_periodic
    {G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)} {τ : ℕ}
    (hτ : ∀ j : ℕ, mapMatrix (θ ^ τ) (coeffMatrix G j) = coeffMatrix G j) (s t : ℕ) :
    scalarBlockGenMatrix G (s + τ) (t + τ) = scalarBlockGenMatrix G s t := by
  rw [scalarBlockGenMatrix_def, scalarBlockGenMatrix_def]
  have hiff : (s + τ ≤ t + τ ∧ (t + τ) - (s + τ) ≤ memory G) ↔
      (s ≤ t ∧ t - s ≤ memory G) := by
    omega
  split_ifs with h1 h2 h2
  · have hsub : (t + τ) - (s + τ) = t - s := by omega
    rw [hsub]
    ext r c
    simp only [mapMatrix_apply, pow_add_apply]
    have hj := congrArg (fun M : Matrix (Fin k) (Fin n) F ↦ M r c) (hτ (t - s))
    simp only [mapMatrix_apply] at hj
    rw [hj]
  · exact (h2 (hiff.mp h1)).elim
  · exact (h1 (hiff.mpr h2)).elim
  · rfl

/-- Shifted causal input sequences satisfy $v(u(\cdot + \tau))_t = v(u)_{t + \tau}$ when $u$ is
initially zero on $\{0, \dots, \tau - 1\}$. -/
theorem skewConvEncode_periodic_shift
    {G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)} {τ : ℕ}
    (hτ : ∀ j : ℕ, mapMatrix (θ ^ τ) (coeffMatrix G j) = coeffMatrix G j)
    {u : ℕ → Fin k → F} (hu : ∀ s < τ, u s = 0) (t : ℕ) :
    skewConvEncode G (fun s ↦ u (s + τ)) t = skewConvEncode G u (t + τ) := by
  rw [← scalarBlockVecMul_eq_skewConvEncode, ← scalarBlockVecMul_eq_skewConvEncode,
    scalarBlockVecMul_def, scalarBlockVecMul_def]
  have hsplit : (∑ s ∈ Finset.range (t + τ + 1),
      Matrix.vecMul (u s) (scalarBlockGenMatrix G s (t + τ))) =
      (∑ s ∈ Finset.range τ, Matrix.vecMul (u s) (scalarBlockGenMatrix G s (t + τ))) +
      ∑ s ∈ Finset.range (t + 1),
        Matrix.vecMul (u (s + τ)) (scalarBlockGenMatrix G (s + τ) (t + τ)) := by
    have hadd : t + τ + 1 = τ + (t + 1) := by omega
    rw [hadd, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [add_comm τ s]
  rw [hsplit]
  have hzero : (∑ s ∈ Finset.range τ,
      Matrix.vecMul (u s) (scalarBlockGenMatrix G s (t + τ))) = 0 :=
    Finset.sum_eq_zero fun s hs ↦ by
      rw [hu s (Finset.mem_range.mp hs), Matrix.zero_vecMul]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [scalarBlockGenMatrix_periodic hτ s t]

/-- The fixed subfield $F^\alpha = \{ a \in F \mid \alpha(a) = a \}$ of a field automorphism
$\alpha : F \simeq+* F$. -/
@[expose] def fixedSubfield {K : Type*} [Field K] (α : K ≃+* K) : Subfield K where
  carrier := { a : K | α a = a }
  mul_mem' {a b} ha hb := by
    change α (a * b) = a * b
    rw [map_mul]
    exact congrArg₂ (· * ·) ha hb
  one_mem' := map_one α
  add_mem' {a b} ha hb := by
    change α (a + b) = a + b
    rw [map_add]
    exact congrArg₂ (· + ·) ha hb
  zero_mem' := map_zero α
  neg_mem' {a} ha := by
    change α (-a) = -a
    rw [map_neg]
    exact congrArg Neg.neg ha
  inv_mem' {a} ha := by
    change α a⁻¹ = a⁻¹
    rw [map_inv₀]
    exact congrArg Inv.inv ha

@[simp, grind =]
theorem mem_fixedSubfield_iff {K : Type*} [Field K] (α : K ≃+* K) (a : K) :
    a ∈ fixedSubfield α ↔ α a = a :=
  Iff.rfl

/-- Every entry coefficient of $G(D)$ belongs to the fixed subfield
`fixedSubfield (θ ^ period θ G)` whenever $\theta^m = \mathrm{id}_F$ ($m \ge 1$). -/
theorem coeff_mem_fixedSubfield_period {m : ℕ} (hm : 0 < m)
    (hθm : θ ^ m = RingEquiv.refl F) (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ))
    (r : Fin k) (c : Fin n) (j : ℕ) :
    (G r c).coeff j ∈ fixedSubfield (θ ^ period θ G) :=
  theta_pow_period_coeff_eq hm hθm G r c j

private lemma pow_apply_eq_pow {K : Type*} [Field K] (α : K ≃+* K) (q : ℕ)
    (hα : ∀ a : K, α a = a ^ q) :
    ∀ (t : ℕ) (a : K), (α ^ t) a = a ^ (q ^ t)
  | 0, a => by simp
  | t + 1, a => by
    rw [RingEquiv.pow_succ_apply, pow_apply_eq_pow α q hα t a, hα, ← pow_mul, ← pow_succ]

private lemma X_pow_sub_X_dvd_iter {K : Type*} [CommRing K] (Q : ℕ) :
    ∀ j : ℕ, (Polynomial.X ^ Q - Polynomial.X : Polynomial K) ∣
      (Polynomial.X ^ (Q ^ (j + 1)) - Polynomial.X : Polynomial K)
  | 0 => by simp
  | j + 1 => by
    have ih : (Polynomial.X ^ Q - Polynomial.X : Polynomial K) ∣
        (Polynomial.X ^ (Q ^ (j + 1)) - Polynomial.X : Polynomial K) :=
      X_pow_sub_X_dvd_iter Q j
    have hpow : ((Polynomial.X : Polynomial K) ^ Q) ^ (Q ^ (j + 1)) =
        (Polynomial.X : Polynomial K) ^ (Q ^ (j + 2)) := by
      rw [← pow_mul, (pow_succ' Q (j + 1)).symm]
    have hsplit : (Polynomial.X ^ (Q ^ (j + 2)) - Polynomial.X : Polynomial K) =
        (((Polynomial.X : Polynomial K) ^ Q) ^ (Q ^ (j + 1)) -
          (Polynomial.X : Polynomial K) ^ (Q ^ (j + 1))) +
        ((Polynomial.X : Polynomial K) ^ (Q ^ (j + 1)) - Polynomial.X) := by
      rw [hpow, sub_add_sub_cancel]
    rw [hsplit]
    exact dvd_add
      (sub_dvd_pow_sub_pow ((Polynomial.X : Polynomial K) ^ Q)
        (Polynomial.X : Polynomial K) (Q ^ (j + 1))) ih

/-- Over a finite field $F$ of cardinality $|F| = q^m$ ($m \ge 1$) with Frobenius automorphism
$\theta(a) = a^q$, any skew polynomial generator matrix $G(D)$ has minimal positive period
$\tau = \mathrm{period}\, \theta\, G$ satisfying:
1. $1 \le \tau \le m$ and $\tau \mid m$;
2. $G$ is $\tau$-periodic ($G_{s + \tau, t + \tau} = G_{s, t}$);
3. all scalar entry coefficients of $G(D)$ belong to the fixed subfield $F^{\theta^\tau}$, which
   has cardinality $|F^{\theta^\tau}| = q^\tau$. -/
theorem period_frobenius_finiteField [Fintype F] {q m : ℕ} (hm : 0 < m)
    (hcard : Fintype.card F = q ^ m) (hθ : ∀ a : F, θ a = a ^ q)
    (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)) :
    let τ := period θ G
    1 ≤ τ ∧ τ ≤ m ∧ τ ∣ m ∧
    (∀ s t : ℕ, scalarBlockGenMatrix G (s + τ) (t + τ) = scalarBlockGenMatrix G s t) ∧
    (∀ (r : Fin k) (c : Fin n) (j : ℕ), (G r c).coeff j ∈ fixedSubfield (θ ^ τ)) ∧
    (∀ [DecidablePred (· ∈ fixedSubfield (θ ^ τ))],
      Fintype.card (fixedSubfield (θ ^ τ)) = q ^ τ) := by
  classical
  have hθm : θ ^ m = RingEquiv.refl F := by
    ext a
    rw [pow_apply_eq_pow θ q hθ m a, RingEquiv.refl_apply, ← hcard]
    exact FiniteField.pow_card a
  let τ := period θ G
  have hτ_pos : 0 < τ := period_pos hm hθm G
  have hτ_le : τ ≤ m := period_le hm hθm G
  have hτ_dvd : τ ∣ m := period_dvd hm hθm G
  refine ⟨hτ_pos, hτ_le, hτ_dvd,
    scalarBlockGenMatrix_periodic (map_pow_period_coeffMatrix hm hθm G),
    coeff_mem_fixedSubfield_period hm hθm G, fun {_} ↦ ?_⟩
  have hq_gt : 1 < q := by
    by_contra hq1
    have hle1 : q ≤ 1 := not_lt.mp hq1
    have h1lt : 1 < Fintype.card F := Fintype.one_lt_card
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with rfl | rfl
    · simp [hm.ne'] at hcard
    · simp at hcard
      omega
  have hqτ_gt : 1 < q ^ τ := one_lt_pow₀ hq_gt hτ_pos.ne'
  have hqm_gt : 1 < q ^ m := one_lt_pow₀ hq_gt hm.ne'
  obtain ⟨r, hr⟩ := hτ_dvd
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, r = j + 1 :=
    Nat.exists_eq_succ_of_ne_zero (fun hr0 ↦ by rw [hr0, mul_zero] at hr; omega)
  have hdvd_poly :
      (Polynomial.X ^ (q ^ τ) - Polynomial.X : Polynomial F) ∣
        (Polynomial.X ^ (q ^ m) - Polynomial.X : Polynomial F) := by
    rw [hr, pow_mul]
    exact X_pow_sub_X_dvd_iter (q ^ τ) j
  have hdeg_m : (Polynomial.X ^ (q ^ m) - Polynomial.X : Polynomial F).natDegree = q ^ m :=
    Polynomial.natDegree_X_pow_sub_X hqm_gt
  have hne_m : (Polynomial.X ^ (q ^ m) - Polynomial.X : Polynomial F) ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg_m
    omega
  have hdeg_τ : (Polynomial.X ^ (q ^ τ) - Polynomial.X : Polynomial F).natDegree = q ^ τ :=
    Polynomial.natDegree_X_pow_sub_X hqτ_gt
  have hne_τ : (Polynomial.X ^ (q ^ τ) - Polynomial.X : Polynomial F) ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg_τ
    omega
  have hsplits_m : (Polynomial.X ^ (q ^ m) - Polynomial.X : Polynomial F).Splits := by
    rw [Polynomial.splits_iff_card_roots, hdeg_m, ← hcard]
    simpa [hcard] using
      congrArg Multiset.card (FiniteField.roots_X_pow_card_sub_X F)
  have hsplits_τ : (Polynomial.X ^ (q ^ τ) - Polynomial.X : Polynomial F).Splits :=
    hsplits_m.of_dvd hne_m hdvd_poly
  have hcard_roots :
      (Polynomial.X ^ (q ^ τ) - Polynomial.X : Polynomial F).roots.card = q ^ τ :=
    (Polynomial.splits_iff_card_roots.mp hsplits_τ).trans hdeg_τ
  have hq_cast : (q : F) = 0 := by
    obtain ⟨p, _⟩ := CharP.exists F
    obtain ⟨d, hp_prime, hcard_p⟩ := FiniteField.card F p
    have hp_dvd_card : p ∣ q ^ m := hcard ▸ (hcard_p ▸ dvd_pow_self p d.ne_zero)
    have hp_dvd_q : p ∣ q := hp_prime.dvd_of_dvd_pow hp_dvd_card
    exact (CharP.cast_eq_zero_iff F p q).mpr hp_dvd_q
  have hderiv :
      Polynomial.derivative (Polynomial.X ^ (q ^ τ) - Polynomial.X : Polynomial F) = -1 := by
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X]
    have hpow_cast : ((q ^ τ : ℕ) : F) = 0 := by
      rw [Nat.cast_pow, hq_cast, zero_pow hτ_pos.ne']
    simp [hpow_cast]
  have hsep : (Polynomial.X ^ (q ^ τ) - Polynomial.X : Polynomial F).Separable :=
    ⟨0, -1, by rw [hderiv]; ring⟩
  have hnodup : (Polynomial.X ^ (q ^ τ) - Polynomial.X : Polynomial F).roots.Nodup :=
    Polynomial.nodup_roots hsep
  have hfinset_card :
      (Polynomial.X ^ (q ^ τ) - Polynomial.X : Polynomial F).roots.toFinset.card = q ^ τ := by
    rw [Multiset.toFinset_card_of_nodup hnodup, hcard_roots]
  have hequiv :
      ↥(fixedSubfield (θ ^ τ)) ≃
        ↥((Polynomial.X ^ (q ^ τ) - Polynomial.X : Polynomial F).roots.toFinset) :=
    { toFun := fun ⟨a, ha⟩ ↦ ⟨a, by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne_τ, Polynomial.IsRoot,
          Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
        simpa [pow_apply_eq_pow θ q hθ τ a] using ha⟩
      invFun := fun ⟨a, ha⟩ ↦ ⟨a, by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne_τ, Polynomial.IsRoot,
          Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero] at ha
        simpa [mem_fixedSubfield_iff, pow_apply_eq_pow θ q hθ τ a] using ha⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.card_congr hequiv, Fintype.card_coe, hfinset_card]

end Periodicity

end PaperLib.SkewConvCode
