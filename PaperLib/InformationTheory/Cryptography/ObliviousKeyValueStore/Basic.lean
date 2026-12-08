module

public import Mathlib.LinearAlgebra.Vandermonde
public import Cslib.Probability.PMF
public import PaperLib.Combinatorics.RandomBipartite.SubcriticalOrientability

import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

/-!
# Linear Oblivious Key-Value Stores

An *oblivious key-value store* (OKVS) [GarimellaPRTY2021] encodes `n` key-value pairs
`(keys i, v i)` into a vector `P : Fin m → F` from which every value is recovered as
`decode P (keys i) = v i`, while for uniformly random values the encoding reveals nothing about
the keys. A *linear* OKVS decodes by an inner product `decode P k = ⟨row k, P⟩` with a public row
vector `row k : Fin m → F`; encoding solves the linear system `M P = v` for the row matrix
`M = (row (keys i))ᵢ`. The rate of the OKVS is `n / m`.

This file develops linear OKVS over an arbitrary field `F`:

1. **Encoder.** Given any right inverse `R` of `M` (`M * R = 1`, which exists iff `M` has full row
   rank), the randomized affine-fiber encoder `encodeDist M R v` maps a uniform `u` to
   `R v + (u - R (M u))`, a point of the fiber `{P | M P = v}`. It is always correct, and
   it is *perfectly oblivious*: encoding uniformly random values yields a uniformly random store,
   for every key list and every `R`.
2. **Polynomial OKVS** (rate one). Rows `(1, k, …, k^(n-1))`; the row matrix is a Vandermonde
   matrix, invertible at distinct keys.
3. **PaXoS / peeling** [PinkasRTY2020]. A matrix with a *peeling order* (as produced by peeling
   the 2-core of the PaXoS hypergraph) is triangular up to row/column permutations; a deterministic
   back-substitution solver encodes arbitrary values.
4. **Random weighted `k`-sparse OKVS.** Keys are hashed to uniformly random `k`-subsets of the `m`
   slots with uniformly random field weights. If the configuration admits a left-perfect matching,
   the Schwartz–Zippel lemma [Schwartz1980; Zippel1979] applied to the determinant of the matched
   square submatrix shows that full row rank fails with probability at most `n / |F|`. Combined
   with the subcritical left-perfect-matching bound for random `k`-left-regular bipartite graphs
   below the orientability threshold `c*_k` [DietzfelbingerGMMPR2010; FountoulakisP2012;
   FriezeM2012], the encoding of `⌊α₁ m⌋` keys fails with probability eventually at most
   `A / m + ⌊α₁ m⌋ / |F|`, i.e. `O(1 / m)` once `|F| ≥ m²`, at any rate `α₁ < c*_k`
   (`c*_3 > 0.9`).

## Main definitions

* `PaperLib.InformationTheory.Cryptography.ObliviousKeyValueStore.LinearOKVS`,
  `LinearOKVS.decode`, `LinearOKVS.rowMatrix`: linear OKVS, decoding, and row matrices.
* `encodeDist`: the randomized affine-fiber encoder.
* `vandermondeOKVS`: the rate-one polynomial OKVS.
* `PeelingOrder`, `PeelingOrder.coeff`, `PeelingOrder.peelingEncode`: peeling orders and the
  deterministic back-substitution encoder.
* `sparseMatrix`, `sparseOKVS`, `sparseFailProb`: the weighted sparse matrix of a `k`-left-regular
  configuration, the random sparse OKVS, and its rank-failure probability over random weights.

## Main results

* `encodeDist_correct`, `mem_support_encodeDist_iff`: correctness and support of the encoder.
* `encodeDist_uniform_of_uniform_values`: perfect obliviousness.
* `exists_rightInv_of_rowRank`: right inverses exist iff `M.mulVec` is surjective.
* `vandermondeOKVS_surjective`: the polynomial OKVS encodes at any distinct keys.
* `PeelingOrder.mulVec_peelingEncode`, `PeelingOrder.peelable_surjective`: peeling encodes.
* `sparseFailProb_le_of_hasLeftPerfectMatching`: rank failure `≤ n / |F|` given a left-perfect
  matching.
* `exists_sparseOKVS_failure_le`, `exists_sparseOKVS_failure_le_div`: the averaged failure
  probability of the random sparse OKVS at rate `α₁ < c*_k` is eventually
  `≤ A / m + ⌊α₁ m⌋ / |F|`, and `≤ C / m` once `|F| ≥ m²`.

## Implementation notes

* The obliviousness theorem holds for every `R`, without the right-inverse hypothesis; the right
  inverse is needed only for correctness.
* Sparse weights are indexed by all `m` slots (`w : Fin n → Fin m → F`); only the `k` weights on
  the support of each row are used, so this is the same distribution as `k` uniform weights per
  row.
* `PeelingOrder` records the output of 2-core peeling (an order of the rows with distinct pivot
  columns) abstractly; the probabilistic analysis of when peeling succeeds is not used here.
* The failure probability of the random sparse OKVS is averaged over the configuration measure
  `kLeftRegularMeasure` (an integral of the per-configuration failure probability over random
  weights), which equals the failure probability under the joint distribution.

## References

* [B. Pinkas, M. Rosulek, N. Trieu, A. Yanai, *PSI from PaXoS: Fast, Malicious Private Set
  Intersection*][PinkasRTY2020]
* [G. Garimella, B. Pinkas, M. Rosulek, N. Trieu, A. Yanai, *Oblivious Key-Value Stores and
  Amplification for Private Set Intersection*][GarimellaPRTY2021]
* [J. T. Schwartz, *Fast probabilistic algorithms for verification of polynomial
  identities*][Schwartz1980]
* [R. Zippel, *Probabilistic algorithms for sparse polynomials*][Zippel1979]
* [M. Dietzfelbinger, A. Goerdt, M. Mitzenmacher, A. Montanari, R. Pagh, M. Rink, *Tight
  Thresholds for Cuckoo Hashing via XORSAT*][DietzfelbingerGMMPR2010]
* [N. Fountoulakis, K. Panagiotou, *Sharp load thresholds for cuckoo hashing*][FountoulakisP2012]
* [A. M. Frieze, P. Melsted, *Maximum matchings in random bipartite graphs and the space
  utilization of Cuckoo Hash tables*][FriezeM2012]
-/

public section

open Matrix Cslib.Probability

universe u

namespace PaperLib.InformationTheory.Cryptography.ObliviousKeyValueStore

/-! ### 1. Linear OKVS and the randomized affine-fiber encoder -/

section Core

/-- A *linear oblivious key-value store* (linear OKVS) with `m` slots over a field `F`: every key
`k : K` is mapped to a public row vector `row k : Fin m → F`, and a store `P : Fin m → F` is
decoded at `k` by the inner product `∑ j, row k j * P j`. -/
structure LinearOKVS (K F : Type*) [Field F] (m : ℕ) where
  /-- The public row vector of a key. -/
  row : K → Fin m → F

namespace LinearOKVS

variable {K F : Type*} [Field F] {m n : ℕ}

/-- Decoding a store `P` at a key `k`: `decode P k = ∑ j, row k j * P j`. -/
@[expose] def decode (O : LinearOKVS K F m) (P : Fin m → F) (k : K) : F :=
  ∑ j : Fin m, O.row k j * P j

/-- The `n × m` row matrix of a key list `keys : Fin n → K`. -/
@[expose] def rowMatrix (O : LinearOKVS K F m) (keys : Fin n → K) : Matrix (Fin n) (Fin m) F :=
  Matrix.of fun i ↦ O.row (keys i)

/-- Unfolding of `LinearOKVS.decode`. -/
theorem decode_def (O : LinearOKVS K F m) (P : Fin m → F) (k : K) :
    O.decode P k = ∑ j : Fin m, O.row k j * P j := rfl

/-- Decoding is the dot product with the row vector of the key. -/
theorem decode_eq_dotProduct (O : LinearOKVS K F m) (P : Fin m → F) (k : K) :
    O.decode P k = O.row k ⬝ᵥ P := rfl

/-- Entries of the row matrix. -/
@[simp]
theorem rowMatrix_apply (O : LinearOKVS K F m) (keys : Fin n → K) (i : Fin n) (j : Fin m) :
    O.rowMatrix keys i j = O.row (keys i) j := rfl

/-- Multiplying the row matrix by a store decodes the store at every key. -/
theorem rowMatrix_mulVec (O : LinearOKVS K F m) (keys : Fin n → K) (P : Fin m → F) :
    O.rowMatrix keys *ᵥ P = fun i ↦ O.decode P (keys i) := rfl

/-- Decoding is additive in the store. -/
@[simp]
theorem decode_add (O : LinearOKVS K F m) (P Q : Fin m → F) (k : K) :
    O.decode (P + Q) k = O.decode P k + O.decode Q k := by
  simp [decode_eq_dotProduct, dotProduct_add]

/-- Decoding commutes with subtraction of stores. -/
@[simp]
theorem decode_sub (O : LinearOKVS K F m) (P Q : Fin m → F) (k : K) :
    O.decode (P - Q) k = O.decode P k - O.decode Q k := by
  simp [decode_eq_dotProduct, dotProduct_sub]

/-- Decoding is homogeneous in the store. -/
@[simp]
theorem decode_smul (O : LinearOKVS K F m) (c : F) (P : Fin m → F) (k : K) :
    O.decode (c • P) k = c * O.decode P k := by
  simp [decode_eq_dotProduct, dotProduct_smul]

end LinearOKVS

variable {F : Type*} [Field F] {m n : ℕ}

/-- The randomized affine-fiber encoder: map a uniform `u : Fin m → F` to `R v + (u - R (M u))`.
When `R` is a right inverse of `M` this is a point of the affine fiber `{P | M P = v}`, and every
point of the fiber is attained (`mem_support_encodeDist_iff`). -/
@[expose] noncomputable def encodeDist [Fintype F] (M : Matrix (Fin n) (Fin m) F)
    (R : Matrix (Fin m) (Fin n) F) (v : Fin n → F) : PMF (Fin m → F) :=
  (PMF.uniformOfFintype (Fin m → F)).map fun u ↦ R *ᵥ v + (u - R *ᵥ (M *ᵥ u))

variable [Fintype F]

/-- The support of `encodeDist M R v` is the image of the affine encoding map. -/
theorem mem_support_encodeDist_iff_exists (M : Matrix (Fin n) (Fin m) F)
    (R : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (P : Fin m → F) :
    P ∈ (encodeDist M R v).support ↔ ∃ u : Fin m → F, R *ᵥ v + (u - R *ᵥ (M *ᵥ u)) = P := by
  simp [encodeDist]

/-- Every point of the affine fiber `{P | M P = v}` lies in the support of `encodeDist M R v`. -/
theorem mem_support_encodeDist_of_mulVec_eq (M : Matrix (Fin n) (Fin m) F)
    (R : Matrix (Fin m) (Fin n) F) {v : Fin n → F} {P : Fin m → F} (hP : M *ᵥ P = v) :
    P ∈ (encodeDist M R v).support :=
  (mem_support_encodeDist_iff_exists M R v P).2 ⟨P, by rw [hP]; abel⟩

/-- With a right inverse, every encoding solves the linear system `M P = v`. -/
theorem mulVec_eq_of_mem_support_encodeDist {M : Matrix (Fin n) (Fin m) F}
    {R : Matrix (Fin m) (Fin n) F} (hR : M * R = 1) {v : Fin n → F} {P : Fin m → F}
    (hP : P ∈ (encodeDist M R v).support) : M *ᵥ P = v := by
  obtain ⟨u, rfl⟩ := (mem_support_encodeDist_iff_exists M R v P).1 hP
  simp [mulVec_add, mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, hR]

/-- With a right inverse, the support of `encodeDist M R v` is the affine fiber `{P | M P = v}`. -/
theorem mem_support_encodeDist_iff {M : Matrix (Fin n) (Fin m) F}
    {R : Matrix (Fin m) (Fin n) F} (hR : M * R = 1) (v : Fin n → F) (P : Fin m → F) :
    P ∈ (encodeDist M R v).support ↔ M *ᵥ P = v :=
  ⟨mulVec_eq_of_mem_support_encodeDist hR, mem_support_encodeDist_of_mulVec_eq M R⟩

/-- **Correctness of the linear OKVS encoder**: every encoding of the values `v` at the keys
`keys` decodes to `v i` at `keys i`. -/
theorem encodeDist_correct {K : Type*} (O : LinearOKVS K F m) (keys : Fin n → K)
    {R : Matrix (Fin m) (Fin n) F} (hR : O.rowMatrix keys * R = 1) (v : Fin n → F) :
    ∀ P ∈ (encodeDist (O.rowMatrix keys) R v).support, ∀ i, O.decode P (keys i) = v i := by
  intro P hP i
  exact congrFun (mulVec_eq_of_mem_support_encodeDist hR hP) i

/-- A probability mass function on a finite additive group that is invariant under every
translation is uniform. -/
private theorem eq_uniformOfFintype_of_map_add {G : Type*} [AddGroup G] [Fintype G]
    [Nonempty G] (D : PMF G) (hD : ∀ t : G, D.map (· + t) = D) :
    D = PMF.uniformOfFintype G := by
  have hconst : ∀ x : G, D x = D 0 := fun x ↦ by
    have h := congrArg (fun q : PMF G ↦ q x) (hD x)
    rw [← h, show (· + x) = (Equiv.addRight x : G → G) from rfl,
      PMF.map_equiv_apply]
    simp
  have hsum : ∑ x : G, D x = 1 := by rw [← D.tsum_coe, tsum_fintype]
  simp only [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  ext x
  rw [hconst, PMF.uniformOfFintype_apply]
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm])

/-- **Perfect obliviousness of the affine-fiber encoder**: encoding uniformly random values
yields a uniformly random store, whatever the keys (equivalently the matrix `M`) and the
reconstruction matrix `R`. -/
theorem encodeDist_uniform_of_uniform_values (M : Matrix (Fin n) (Fin m) F)
    (R : Matrix (Fin m) (Fin n) F) :
    (PMF.uniformOfFintype (Fin n → F)).bind (encodeDist M R) =
      PMF.uniformOfFintype (Fin m → F) := by
  apply eq_uniformOfFintype_of_map_add
  intro t
  simp only [encodeDist, PMF.map_bind, PMF.map_comp]
  conv_rhs => rw [← PMF.uniformOfFintype_bind_equiv (Equiv.addRight (M *ᵥ t))]
  simp only [encodeDist]
  congr 1
  funext v
  conv_rhs => rw [← PMF.uniformOfFintype_map_equiv (Equiv.addRight t), PMF.map_comp]
  congr 1
  funext u
  simp only [Function.comp_apply, Equiv.coe_addRight, mulVec_add]
  abel

omit [Fintype F] in
/-- A matrix has a right inverse if and only if its `mulVec` is surjective (full row rank). -/
theorem exists_rightInv_of_rowRank (M : Matrix (Fin n) (Fin m) F) :
    Function.Surjective M.mulVec ↔ ∃ R : Matrix (Fin m) (Fin n) F, M * R = 1 :=
  mulVec_surjective_iff_exists_right_inverse

end Core

/-! ### 2. Polynomial (Vandermonde) OKVS -/

section Vandermonde

variable (F : Type*) [Field F] (n : ℕ)

/-- The polynomial OKVS of rate one: the row of a key `k` is `(1, k, k², …, k^(n-1))`, so a store
is the coefficient vector of a polynomial of degree `< n` and decoding is evaluation. -/
@[expose] def vandermondeOKVS : LinearOKVS F F n where
  row k j := k ^ (j : ℕ)

variable {F n}

/-- The row matrix of the polynomial OKVS is the Vandermonde matrix of the keys. -/
theorem vandermondeOKVS_rowMatrix (keys : Fin n → F) :
    (vandermondeOKVS F n).rowMatrix keys = Matrix.vandermonde keys := rfl

/-- The Vandermonde OKVS can encode arbitrary values at any `n` distinct keys. -/
theorem vandermondeOKVS_surjective {keys : Fin n → F} (hkeys : Function.Injective keys) :
    Function.Surjective ((vandermondeOKVS F n).rowMatrix keys).mulVec := by
  rw [vandermondeOKVS_rowMatrix, mulVec_surjective_iff_isUnit, isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero]
  exact det_vandermonde_ne_zero_iff.2 hkeys

end Vandermonde

/-! ### 3. Peelable (triangular) PaXoS matrices and back-substitution -/

section Peeling

variable {F : Type*} [Field F] {n m : ℕ}

/-- A *peeling order* of an `n × m` matrix `M`, as produced by peeling the 2-core of the
PaXoS hypergraph: rows are listed in the order `σ 0, σ 1, …`, each row `r` receives a distinct
pivot column `π r`, the pivot entry `M (σ i) (π (σ i))` is nonzero, and row `σ i` vanishes on the
pivot columns of all later rows `σ j`, `i < j`. -/
structure PeelingOrder (M : Matrix (Fin n) (Fin m) F) where
  /-- The order in which the rows are peeled. -/
  σ : Equiv.Perm (Fin n)
  /-- The (distinct) pivot column of each row. -/
  π : Fin n ↪ Fin m
  /-- Pivot entries are nonzero. -/
  diag_ne_zero : ∀ i, M (σ i) (π (σ i)) ≠ 0
  /-- A row vanishes on the pivot columns of all later rows. -/
  upper_eq_zero : ∀ i j, i < j → M (σ i) (π (σ j)) = 0

namespace PeelingOrder

variable {M : Matrix (Fin n) (Fin m) F}

/-- Back-substitution coefficients: the value placed on the pivot column of the `i`-th peeled
row, solved from the earlier ones. -/
def coeff (h : PeelingOrder M) (v : Fin n → F) (i : Fin n) : F :=
  (v (h.σ i) - ∑ j : {j : Fin n // j < i}, M (h.σ i) (h.π (h.σ j)) * h.coeff v j) /
    M (h.σ i) (h.π (h.σ i))
termination_by i.val
decreasing_by exact j.2

/-- The defining recursion of the back-substitution coefficients. -/
theorem coeff_eq (h : PeelingOrder M) (v : Fin n → F) (i : Fin n) :
    h.coeff v i = (v (h.σ i) - ∑ j : {j : Fin n // j < i},
      M (h.σ i) (h.π (h.σ j)) * h.coeff v j) / M (h.σ i) (h.π (h.σ i)) := by
  rw [coeff]

/-- The deterministic peeling (back-substitution) encoder: put `coeff v i` on the pivot column of
the `i`-th peeled row and zero elsewhere. -/
def peelingEncode (h : PeelingOrder M) (v : Fin n → F) : Fin m → F :=
  ∑ i : Fin n, Pi.single (h.π (h.σ i)) (h.coeff v i)

/-- **Correctness of peeling**: the peeling encoder solves `M P = v`. -/
theorem mulVec_peelingEncode (h : PeelingOrder M) (v : Fin n → F) :
    M *ᵥ h.peelingEncode v = v := by
  funext r
  obtain ⟨i, rfl⟩ := h.σ.surjective r
  have hcol : ∀ j, (M *ᵥ Pi.single (h.π (h.σ j)) (h.coeff v j)) (h.σ i) =
      M (h.σ i) (h.π (h.σ j)) * h.coeff v j := fun j ↦ by
    simp [Matrix.mulVec, dotProduct_single]
  rw [peelingEncode, mulVec_sum, Finset.sum_apply]
  simp only [hcol]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < i)]
  have hlow : ∑ j ∈ Finset.univ.filter (· < i), M (h.σ i) (h.π (h.σ j)) * h.coeff v j =
      ∑ j : {j : Fin n // j < i}, M (h.σ i) (h.π (h.σ j)) * h.coeff v j :=
    Finset.sum_subtype _ (by simp) _
  have hhigh : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ j < i),
      M (h.σ i) (h.π (h.σ j)) * h.coeff v j = M (h.σ i) (h.π (h.σ i)) * h.coeff v i := by
    refine Finset.sum_eq_single_of_mem i (by simp) fun j hj hji ↦ ?_
    have hij : i < j := lt_of_le_of_ne (not_lt.1 (Finset.mem_filter.1 hj).2) (Ne.symm hji)
    simp [h.upper_eq_zero i j hij]
  rw [hlow, hhigh, h.coeff_eq v i, mul_div_cancel₀ _ (h.diag_ne_zero i)]
  abel

/-- A matrix admitting a peeling order has full row rank. -/
theorem peelable_surjective (h : PeelingOrder M) : Function.Surjective M.mulVec :=
  fun v ↦ ⟨h.peelingEncode v, h.mulVec_peelingEncode v⟩

end PeelingOrder

end Peeling

/-! ### 4. Random weighted `k`-sparse linear OKVS -/

section Sparse

open SimpleGraph MeasureTheory ProbabilityTheory Filter

variable {F : Type*} [Field F] {n m k : ℕ}

/-- The weighted sparse matrix of a `k`-left-regular configuration `ω` (rows = keys,
columns = slots) with field weights `w`: entry `(i, j)` is `w i j` when `j ∈ ω i` and `0`
otherwise. Only the `k` weights on the support of each row matter. -/
@[expose] def sparseMatrix (ω : KLeftRegularConfig n m k) (w : Fin n → Fin m → F) :
    Matrix (Fin n) (Fin m) F :=
  Matrix.of fun i j ↦ if j ∈ (ω i).val then w i j else 0

/-- The random weighted `k`-sparse linear OKVS: a key `x` is hashed to a `k`-subset
`hashSet x` of the `m` slots and to field weights `hashWeight x`. -/
@[expose] def sparseOKVS {K : Type*} (hashSet : K → KSubset m k) (hashWeight : K → Fin m → F) :
    LinearOKVS K F m where
  row x j := if j ∈ (hashSet x).val then hashWeight x j else 0

/-- The row matrix of the sparse OKVS on a key list is the weighted sparse matrix of the hashed
configuration. -/
theorem sparseOKVS_rowMatrix {K : Type*} (hashSet : K → KSubset m k)
    (hashWeight : K → Fin m → F) (keys : Fin n → K) :
    (sparseOKVS hashSet hashWeight).rowMatrix keys =
      sparseMatrix (hashSet ∘ keys) (hashWeight ∘ keys) := rfl

/-- If the square submatrix on the columns `f` is invertible, the whole matrix has full row
rank. -/
theorem surjective_mulVec_of_det_submatrix_ne_zero (M : Matrix (Fin n) (Fin m) F)
    (f : Fin n → Fin m) (hdet : (M.submatrix id f).det ≠ 0) : Function.Surjective M.mulVec := by
  have hunit : IsUnit (M.submatrix id f) := (isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
  obtain ⟨R, hR⟩ := mulVec_surjective_iff_exists_right_inverse.1
    (mulVec_surjective_iff_isUnit.2 hunit)
  refine mulVec_surjective_iff_exists_right_inverse.2
    ⟨(1 : Matrix (Fin m) (Fin m) F).submatrix id f * R, ?_⟩
  rw [← Matrix.mul_assoc]
  have := mul_submatrix_one (Equiv.refl (Fin m)) f M
  simp only [Equiv.coe_refl, Equiv.refl_symm, Function.id_comp] at this
  rw [this, hR]

/-- The determinant polynomial of the square submatrix of the sparse matrix on columns `f`, with
one indeterminate per entry. -/
private noncomputable def sparseDetPoly (ω : KLeftRegularConfig n m k) (f : Fin n → Fin m) :
    MvPolynomial (Fin n × Fin m) F :=
  (Matrix.of fun i i' : Fin n ↦
    if f i' ∈ (ω i).val then MvPolynomial.X (i, f i') else 0).det

/-- Evaluating the determinant polynomial at the weights gives the determinant of the matched
square submatrix of the sparse matrix. -/
private theorem eval_sparseDetPoly (ω : KLeftRegularConfig n m k) (f : Fin n → Fin m)
    (w : Fin n → Fin m → F) :
    MvPolynomial.eval (fun p ↦ w p.1 p.2) (sparseDetPoly ω f) =
      ((sparseMatrix ω w).submatrix id f).det := by
  rw [sparseDetPoly, RingHom.map_det]
  congr 1
  ext i i'
  simp only [RingHom.mapMatrix_apply, map_apply, of_apply, submatrix_apply, sparseMatrix, id]
  split_ifs <;> simp

/-- The determinant polynomial is nonzero when `f` is a matching: it evaluates to `1` at the
indicator of the matching edges. -/
private theorem sparseDetPoly_ne_zero (ω : KLeftRegularConfig n m k) {f : Fin n → Fin m}
    (hf : Function.Injective f) (hmem : ∀ i, f i ∈ (ω i).val) :
    sparseDetPoly (F := F) ω f ≠ 0 := by
  intro h0
  have h := eval_sparseDetPoly ω f (fun i j ↦ if j = f i then (1 : F) else 0)
  have hone : (sparseMatrix ω (fun i j ↦ if j = f i then (1 : F) else 0)).submatrix id f = 1 := by
    ext i i'
    by_cases hii : i = i'
    · subst hii
      simp [sparseMatrix, hmem i]
    · have : f i' ≠ f i := fun h ↦ hii (hf h).symm
      simp [sparseMatrix, hii, this]
  rw [h0, map_zero, hone, det_one] at h
  exact zero_ne_one h

/-- The determinant polynomial has total degree at most `n`. -/
private theorem totalDegree_sparseDetPoly_le (ω : KLeftRegularConfig n m k) (f : Fin n → Fin m) :
    (sparseDetPoly (F := F) ω f).totalDegree ≤ n := by
  rw [sparseDetPoly, det_apply]
  refine MvPolynomial.totalDegree_finsetSum_le fun σ _ ↦ ?_
  refine (MvPolynomial.totalDegree_smul_le _ _).trans
    ((MvPolynomial.totalDegree_finsetProd _ _).trans ?_)
  calc ∑ i : Fin n, (Matrix.of (fun i i' : Fin n ↦
          if f i' ∈ (ω i).val then (MvPolynomial.X (i, f i') : MvPolynomial _ F) else 0)
          (σ i) i).totalDegree
      ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ ↦ by
        simp only [of_apply]
        split_ifs
        · exact (MvPolynomial.totalDegree_X _).le
        · simp
    _ = n := by simp

/-- **Schwartz–Zippel** over a finite field for polynomials in finitely many indeterminates
indexed by an arbitrary finite type. -/
private theorem card_eval_eq_zero_div_le [Fintype F] [DecidableEq F] {σ : Type*} [Fintype σ]
    [DecidableEq σ] {p : MvPolynomial σ F} (hp : p ≠ 0) :
    ((Finset.univ.filter fun x : σ → F ↦ MvPolynomial.eval x p = 0).card : ℝ) /
        (Fintype.card F : ℝ) ^ Fintype.card σ ≤
      (p.totalDegree : ℝ) / Fintype.card F := by
  set e := Fintype.equivFin σ
  set q : MvPolynomial (Fin (Fintype.card σ)) F := MvPolynomial.rename e p
  have hq : q ≠ 0 := fun h ↦ hp (MvPolynomial.rename_injective e e.injective (by simpa [q]))
  have hsz := MvPolynomial.schwartz_zippel_totalDegree hq (Finset.univ : Finset F)
  rw [Fintype.piFinset_univ, Finset.card_univ] at hsz
  have hcard : (Finset.univ.filter fun x : Fin (Fintype.card σ) → F ↦
      MvPolynomial.eval x q = 0).card =
      (Finset.univ.filter fun x : σ → F ↦ MvPolynomial.eval x p = 0).card := by
    refine Finset.card_equiv (Equiv.arrowCongr e (Equiv.refl F)).symm fun x ↦ ?_
    simp only [q, MvPolynomial.eval_rename, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have hdeg : (q.totalDegree : ℝ) ≤ p.totalDegree := by
    exact_mod_cast MvPolynomial.totalDegree_rename_le e p
  rw [hcard] at hsz
  have hsz' := (NNRat.cast_le (K := ℝ)).2 hsz
  push_cast at hsz'
  exact hsz'.trans (div_le_div_of_nonneg_right hdeg (Nat.cast_nonneg _))

/-- The probability, over uniformly random field weights, that the weighted sparse matrix of `ω`
fails to have full row rank. -/
noncomputable def sparseFailProb (F : Type*) [Field F] [Fintype F]
    (ω : KLeftRegularConfig n m k) : ℝ :=
  ((PMF.uniformOfFintype (Fin n → Fin m → F)).toOuterMeasure
    {w | ¬ Function.Surjective (sparseMatrix ω w).mulVec}).toReal

/-- The rank-failure probability is nonnegative. -/
theorem sparseFailProb_nonneg [Fintype F] (ω : KLeftRegularConfig n m k) :
    0 ≤ sparseFailProb F ω :=
  ENNReal.toReal_nonneg

/-- The rank-failure probability is at most one. -/
theorem sparseFailProb_le_one [Fintype F] (ω : KLeftRegularConfig n m k) :
    sparseFailProb F ω ≤ 1 := by
  exact PMF.toOuterMeasure_toReal_le_one _ _

/-- **Full row rank of a random weighted sparse matrix with a left-perfect matching**: if the
configuration `ω` admits a left-perfect matching, then over uniformly random weights the sparse
matrix fails to have full row rank with probability at most `n / |F|` (Schwartz–Zippel applied
to the determinant of the matched square submatrix, which has degree `n` and contains the
nonzero matching monomial). -/
theorem sparseFailProb_le_of_hasLeftPerfectMatching [Fintype F]
    (ω : KLeftRegularConfig n m k) (hω : ω.toGraph.HasLeftPerfectMatching) :
    sparseFailProb F ω ≤ n / Fintype.card F := by
  classical
  obtain ⟨f, hf, hmem⟩ := (ω.toGraph_hasLeftPerfectMatching_iff_exists_injective).1 hω
  set p := sparseDetPoly (F := F) ω f
  have hp : p ≠ 0 := sparseDetPoly_ne_zero ω hf hmem
  rw [sparseFailProb, PMF.toOuterMeasure_uniformOfFintype_toReal]
  set e : (Fin n → Fin m → F) ≃ (Fin n × Fin m → F) := (Equiv.curry _ _ _).symm
  have hsub : (Finset.univ.filter fun w : Fin n → Fin m → F ↦
      w ∈ {w | ¬ Function.Surjective (sparseMatrix ω w).mulVec}).card ≤
      (Finset.univ.filter fun x : Fin n × Fin m → F ↦ MvPolynomial.eval x p = 0).card := by
    rw [← Finset.card_map e.toEmbedding]
    refine Finset.card_le_card fun x hx ↦ ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
    by_contra hne
    refine hw (surjective_mulVec_of_det_submatrix_ne_zero _ f ?_)
    rw [← eval_sparseDetPoly ω f w]
    exact hne
  have hW : (Fintype.card (Fin n → Fin m → F) : ℝ) =
      (Fintype.card F : ℝ) ^ Fintype.card (Fin n × Fin m) := by
    rw [Fintype.card_congr e]
    simp
  rw [hW]
  calc _ ≤ ((Finset.univ.filter fun x : Fin n × Fin m → F ↦
          MvPolynomial.eval x p = 0).card : ℝ) /
          (Fintype.card F : ℝ) ^ Fintype.card (Fin n × Fin m) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hsub) (by positivity)
    _ ≤ (p.totalDegree : ℝ) / Fintype.card F := card_eval_eq_zero_div_le hp
    _ ≤ n / Fintype.card F :=
        div_le_div_of_nonneg_right (by exact_mod_cast totalDegree_sparseDetPoly_le ω f)
          (Nat.cast_nonneg _)

/-- **Random weighted `k`-sparse linear OKVS below the orientability threshold**: for `k ≥ 3` and
`0 ≤ α < c*_k`, there is a rate `α₁ ∈ (α, c*_k)` such that, for `n = ⌊α₁ m⌋` keys hashed to
uniformly random `k`-subsets of `m` slots with uniformly random weights in any finite field `F`,
the averaged probability that the sparse matrix fails to have full row rank (so that encoding
fails) is eventually at most `A / m + n / |F|`. -/
theorem exists_sparseOKVS_failure_le (hk : 3 ≤ k) {α : ℝ} (hα_nonneg : 0 ≤ α)
    (hα_lt : α < cuckooThreshold k) :
    ∃ α₁ A : ℝ, α < α₁ ∧ α₁ < cuckooThreshold k ∧ 0 ≤ A ∧
      ∀ᶠ m : ℕ in atTop, ∀ (hkm : k ≤ m) (F : Type u) [Field F] [Fintype F],
        ∫ ω, sparseFailProb F ω ∂(kLeftRegularMeasure ⌊α₁ * (m : ℝ)⌋₊ m k hkm) ≤
          A / m + (⌊α₁ * (m : ℝ)⌋₊ : ℝ) / Fintype.card F := by
  obtain ⟨α₁, A, h1, h2, hA, hev⟩ :=
    KLeftRegularConfig.exists_subcritical_noLPM_prob_le hk hα_nonneg hα_lt
  refine ⟨α₁, A, h1, h2, hA, ?_⟩
  filter_upwards [hev] with m hm hkm F _ _
  have hint := integral_le_of_good_event (kLeftRegularMeasure ⌊α₁ * (m : ℝ)⌋₊ m k hkm)
    (E := {ω | ω.toGraph.HasLeftPerfectMatching}) (f := sparseFailProb F)
    (c₁ := (⌊α₁ * (m : ℝ)⌋₊ : ℝ) / Fintype.card F) (c₂ := 1) (by positivity)
    (fun ω hω ↦ sparseFailProb_le_of_hasLeftPerfectMatching ω hω)
    (fun ω ↦ sparseFailProb_le_one ω)
  have hcompl : ({ω | ω.toGraph.HasLeftPerfectMatching} :
      Set (KLeftRegularConfig ⌊α₁ * (m : ℝ)⌋₊ m k))ᶜ =
      {ω | ¬ ω.toGraph.HasLeftPerfectMatching} := rfl
  rw [hcompl] at hint
  linarith [hm hkm]

/-- **`O(1 / m)` failure of the random sparse OKVS over large fields**: under the hypotheses of
`exists_sparseOKVS_failure_le`, once `|F| ≥ m²` the averaged failure probability is eventually at
most `C / m`. -/
theorem exists_sparseOKVS_failure_le_div (hk : 3 ≤ k) {α : ℝ} (hα_nonneg : 0 ≤ α)
    (hα_lt : α < cuckooThreshold k) :
    ∃ α₁ C : ℝ, α < α₁ ∧ α₁ < cuckooThreshold k ∧ 0 ≤ C ∧
      ∀ᶠ m : ℕ in atTop, ∀ (hkm : k ≤ m) (F : Type u) [Field F] [Fintype F],
        (m : ℝ) ^ 2 ≤ Fintype.card F →
        ∫ ω, sparseFailProb F ω ∂(kLeftRegularMeasure ⌊α₁ * (m : ℝ)⌋₊ m k hkm) ≤ C / m := by
  obtain ⟨α₁, A, h1, h2, hA, hev⟩ := exists_sparseOKVS_failure_le.{u} hk hα_nonneg hα_lt
  have hα₁ : 0 ≤ α₁ := hα_nonneg.trans h1.le
  refine ⟨α₁, A + α₁, h1, h2, by linarith, ?_⟩
  filter_upwards [hev, eventually_gt_atTop 0] with m hm hm0 hkm F _ _ hF
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm0
  have hfloor : (⌊α₁ * (m : ℝ)⌋₊ : ℝ) ≤ α₁ * m := Nat.floor_le (by positivity)
  have hfrac : (⌊α₁ * (m : ℝ)⌋₊ : ℝ) / Fintype.card F ≤ α₁ / m := by
    have hFpos : (0 : ℝ) < Fintype.card F := lt_of_lt_of_le (by positivity) hF
    rw [div_le_div_iff₀ hFpos hmpos]
    calc (⌊α₁ * (m : ℝ)⌋₊ : ℝ) * m ≤ α₁ * m * m := by gcongr
      _ = α₁ * (m : ℝ) ^ 2 := by ring
      _ ≤ α₁ * Fintype.card F := by gcongr
  calc _ ≤ A / m + (⌊α₁ * (m : ℝ)⌋₊ : ℝ) / Fintype.card F := hm hkm F
    _ ≤ A / m + α₁ / m := by gcongr
    _ = (A + α₁) / m := by ring

end Sparse

/-! ### 5. Concrete non-vacuity examples -/

section Examples

open SimpleGraph Filter

private local instance fact_prime_eleven : Fact (Nat.Prime 11) := ⟨by norm_num⟩

/-- The left-perfect-matching hypothesis of `sparseFailProb_le_of_hasLeftPerfectMatching` is
satisfiable: a `2`-left-regular configuration on `2 + 3` vertices over `ZMod 11`. -/
example : sparseFailProb (ZMod 11) witnessLeftMatchingConfig ≤ 2 / 11 := by
  have h := sparseFailProb_le_of_hasLeftPerfectMatching (F := ZMod 11) _
    hasLeftPerfectMatching_witnessLeftMatchingConfig
  simpa [ZMod.card] using h

/-- The random `3`-sparse OKVS achieves `O(1 / m)` failure at a rate above `9 / 10`. -/
example : ∃ α₁ C : ℝ, 9 / 10 < α₁ ∧ α₁ < cuckooThreshold 3 ∧ 0 ≤ C ∧
    ∀ᶠ m : ℕ in atTop, ∀ (hkm : 3 ≤ m) (F : Type) [Field F] [Fintype F],
      (m : ℝ) ^ 2 ≤ Fintype.card F →
      ∫ ω, sparseFailProb F ω ∂(ProbabilityTheory.kLeftRegularMeasure ⌊α₁ * (m : ℝ)⌋₊ m 3 hkm) ≤
        C / m :=
  exists_sparseOKVS_failure_le_div.{0} le_rfl (by norm_num) nine_tenths_lt_cuckooThreshold_three

end Examples

end PaperLib.InformationTheory.Cryptography.ObliviousKeyValueStore
