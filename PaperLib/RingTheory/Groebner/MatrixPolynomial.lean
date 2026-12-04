module

public import PaperLib.RingTheory.Groebner.StarPolynomial

/-!
# Matrix Noncommutative $*$-Polynomials, Evaluation, and Degree Filtrations

This module formalizes the space $R^{\nu \times \ell}\langle x, x^* \rangle$ of $\nu \times \ell$
matrices over $R\langle x, x^* \rangle$ (`MatrixNCPoly R ν ℓ g`), its tensor decomposition
$p = \sum_{w \in \mathrm{supp}(p)} A_w(p) \otimes w$ (`MatrixNCPoly.coeffMatrix`,
`MatrixNCPoly.tensorPoly`, `MatrixNCPoly.monomialMatrix`, `MatrixNCPoly.constMatrix`), left scalar
polynomial action (`MatrixNCPoly.smul_eq_tensorPoly_one_mul`, `MatrixNCPoly.smul_tensorPoly`),
Kronecker-product evaluation (`MatrixNCPoly.eval`, `MatrixNCPoly.evalLinearMap`,
`MatrixNCPoly.evalStarAlgHom`, `MatrixNCPoly.isHermitian_eval_of_isHermitian`,
`MatrixNCPoly.isSymm_eval`), and degree and homogeneity filtrations (`MatrixNCPoly.natDegree`,
`MatrixNCPoly.degree`, `MatrixNCPoly.IsHomogeneousOfDegree`, `MatrixNCPoly.IsHomogeneous`,
`MatrixNCPoly.degreeLESubmodule`, `MatrixNCPoly.degreeLESubspace`).

## Main declarations

- `PaperLib.MatrixNCPoly`, `PaperLib.MatrixNCPoly.coeffMatrix`,
  `PaperLib.MatrixNCPoly.coeffMatrixLinearMap`, `PaperLib.MatrixNCPoly.tensorPoly`,
  `PaperLib.MatrixNCPoly.monomialMatrix`, `PaperLib.MatrixNCPoly.constMatrix`,
  `PaperLib.MatrixNCPoly.constMatrixLinearMap`, `PaperLib.MatrixNCPoly.constMatrixStarAlgHom`,
  `PaperLib.MatrixNCPoly.support`: matrix $*$-polynomials, tensor decomposition, constant
  embeddings, and word support.
- `PaperLib.MatrixNCPoly.eval`, `PaperLib.MatrixNCPoly.evalLinearMap`,
  `PaperLib.MatrixNCPoly.evalStarAlgHom`, `PaperLib.MatrixNCPoly.isHermitian_eval_of_isHermitian`,
  `PaperLib.MatrixNCPoly.isSymm_eval`: Kronecker-product evaluation morphisms and
  Hermitian/symmetric preservation.
- `PaperLib.MatrixNCPoly.natDegree`, `PaperLib.MatrixNCPoly.degree`,
  `PaperLib.MatrixNCPoly.IsHomogeneousOfDegree`, `PaperLib.MatrixNCPoly.IsHomogeneous`,
  `PaperLib.MatrixNCPoly.degreeLESubmodule`, `PaperLib.MatrixNCPoly.degreeLESubspace`: degree
  filtrations, homogeneity predicates, and degree-bounded $R$-submodules.
-/

public section

open scoped PaperLib.MonoidAlgebra PaperLib.FreeMonoid

namespace PaperLib

/-- The space $R^{\nu \times \ell}\langle x, x^* \rangle$ of $\nu \times \ell$ matrices with
entries in $R\langle x, x^* \rangle$ over a semiring $R$. -/
abbrev MatrixNCPoly (R : Type*) [Semiring R] (ν ℓ g : ℕ) : Type _ :=
  Matrix (Fin ν) (Fin ℓ) (FreeStarPoly R g)

namespace MatrixNCPoly

section TensorDecomposition

variable {R : Type*} [Semiring R] {ν ℓ g : ℕ} {w w₁ w₂ : FreeMonoid (FreeStarGen g)}

/-- The coefficient matrix $A_w(p) \in R^{\nu \times \ell}$ of $w \in \langle x, x^* \rangle$ in
$p \in R^{\nu \times \ell}\langle x, x^* \rangle$. -/
def coeffMatrix (p : MatrixNCPoly R ν ℓ g) (w : FreeMonoid (FreeStarGen g)) :
    Matrix (Fin ν) (Fin ℓ) R := fun i j ↦ (p i j).coeff w

/-- Definitional unfolding of `MatrixNCPoly.coeffMatrix`. -/
lemma coeffMatrix_def (p : MatrixNCPoly R ν ℓ g) (w : FreeMonoid (FreeStarGen g)) :
    coeffMatrix p w = fun i j ↦ (p i j).coeff w := by rfl

/-- The $(i, j)$ entry of `coeffMatrix p w` is `(p i j).coeff w`. -/
@[simp, grind =] lemma coeffMatrix_apply (p : MatrixNCPoly R ν ℓ g) (w : FreeMonoid (FreeStarGen g))
    (i : Fin ν) (j : Fin ℓ) : coeffMatrix p w i j = (p i j).coeff w := by rfl

/-- Every coefficient matrix of $0$ is $0$. -/
@[simp, grind =] lemma coeffMatrix_zero (w : FreeMonoid (FreeStarGen g)) :
    coeffMatrix (0 : MatrixNCPoly R ν ℓ g) w = 0 := by ext i j; simp

/-- `coeffMatrix` is additive in the matrix polynomial argument. -/
@[simp, grind =] lemma coeffMatrix_add (p q : MatrixNCPoly R ν ℓ g)
    (w : FreeMonoid (FreeStarGen g)) :
    coeffMatrix (p + q) w = coeffMatrix p w + coeffMatrix q w := by ext i j; simp

/-- `coeffMatrix` commutes with left $R$-scalar multiplication. -/
@[simp, grind =] lemma coeffMatrix_smul (c : R) (p : MatrixNCPoly R ν ℓ g)
    (w : FreeMonoid (FreeStarGen g)) :
    coeffMatrix (c • p) w = c • coeffMatrix p w := by ext i j; simp

variable (R ν ℓ) in
/-- Word-coefficient extraction $p \mapsto A_w(p)$ as a bundled $R$-linear map. -/
def coeffMatrixLinearMap (w : FreeMonoid (FreeStarGen g)) :
    MatrixNCPoly R ν ℓ g →ₗ[R] Matrix (Fin ν) (Fin ℓ) R where
  toFun p := coeffMatrix p w
  map_add' p q := coeffMatrix_add p q w
  map_smul' c p := coeffMatrix_smul c p w

variable (R ν ℓ) in
/-- Definitional unfolding of `MatrixNCPoly.coeffMatrixLinearMap`. -/
lemma coeffMatrixLinearMap_def (w : FreeMonoid (FreeStarGen g)) :
    coeffMatrixLinearMap R ν ℓ w =
      { toFun := fun p ↦ coeffMatrix p w
        map_add' := fun p q ↦ coeffMatrix_add p q w
        map_smul' := fun c p ↦ coeffMatrix_smul c p w } := by rfl

/-- Applying `coeffMatrixLinearMap R ν ℓ w` to $p$ yields `coeffMatrix p w`. -/
@[simp, grind =] lemma coeffMatrixLinearMap_apply (w : FreeMonoid (FreeStarGen g))
    (p : MatrixNCPoly R ν ℓ g) : coeffMatrixLinearMap R ν ℓ w p = coeffMatrix p w := by rfl

/-- Two matrix polynomials are equal when all their coefficient matrices coincide. -/
lemma ext_coeffMatrix {p q : MatrixNCPoly R ν ℓ g}
    (h : ∀ w : FreeMonoid (FreeStarGen g), coeffMatrix p w = coeffMatrix q w) : p = q := by
  ext i j w; exact congr_fun (congr_fun (h w) i) j

/-- The tensor polynomial $A \otimes q \in R^{\nu \times \ell}\langle x, x^* \rangle$ of
$A \in R^{\nu \times \ell}$ and $q \in R\langle x, x^* \rangle$. -/
noncomputable def tensorPoly (A : Matrix (Fin ν) (Fin ℓ) R) (q : FreeStarPoly R g) :
    MatrixNCPoly R ν ℓ g := fun i j ↦ A i j • q

/-- Definitional unfolding of `MatrixNCPoly.tensorPoly`. -/
lemma tensorPoly_def (A : Matrix (Fin ν) (Fin ℓ) R) (q : FreeStarPoly R g) :
    tensorPoly A q = fun i j ↦ A i j • q := by rfl

/-- The $(i, j)$ entry of `tensorPoly A q` is `A i j • q`. -/
@[simp, grind =] lemma tensorPoly_apply (A : Matrix (Fin ν) (Fin ℓ) R) (q : FreeStarPoly R g)
    (i : Fin ν) (j : Fin ℓ) : tensorPoly A q i j = A i j • q := by rfl

/-- Tensoring $0 \in R^{\nu \times \ell}$ with any scalar polynomial yields $0$. -/
@[simp, grind =] lemma tensorPoly_zero_left (q : FreeStarPoly R g) :
    tensorPoly (0 : Matrix (Fin ν) (Fin ℓ) R) q = 0 := by ext i j; simp

/-- Tensoring any matrix with $0 \in R\langle x, x^* \rangle$ yields $0$. -/
@[simp, grind =] lemma tensorPoly_zero_right (A : Matrix (Fin ν) (Fin ℓ) R) :
    tensorPoly A (0 : FreeStarPoly R g) = 0 := by ext i j; simp

/-- `tensorPoly` is additive in the matrix argument. -/
lemma tensorPoly_add_left (A B : Matrix (Fin ν) (Fin ℓ) R) (q : FreeStarPoly R g) :
    tensorPoly (A + B) q = tensorPoly A q + tensorPoly B q := by ext i j; simp [add_smul]

/-- `tensorPoly` is additive in the scalar polynomial argument. -/
lemma tensorPoly_add_right (A : Matrix (Fin ν) (Fin ℓ) R) (q₁ q₂ : FreeStarPoly R g) :
    tensorPoly A (q₁ + q₂) = tensorPoly A q₁ + tensorPoly A q₂ := by ext i j; simp [smul_add]

/-- `tensorPoly` commutes with left $R$-scalar multiplication in the matrix argument. -/
lemma tensorPoly_smul_left (c : R) (A : Matrix (Fin ν) (Fin ℓ) R) (q : FreeStarPoly R g) :
    tensorPoly (c • A) q = c • tensorPoly A q := by ext i j; simp [mul_smul]

/-- The monomial matrix $A \otimes w \in R^{\nu \times \ell}\langle x, x^* \rangle$ of
$A \in R^{\nu \times \ell}$ and $w \in \langle x, x^* \rangle$. -/
noncomputable def monomialMatrix (A : Matrix (Fin ν) (Fin ℓ) R) (w : FreeMonoid (FreeStarGen g)) :
    MatrixNCPoly R ν ℓ g := fun i j ↦ FreeStarPoly.monomial w (A i j)

/-- Definitional unfolding of `MatrixNCPoly.monomialMatrix`. -/
lemma monomialMatrix_def (A : Matrix (Fin ν) (Fin ℓ) R) (w : FreeMonoid (FreeStarGen g)) :
    monomialMatrix A w = fun i j ↦ FreeStarPoly.monomial w (A i j) := by rfl

/-- The $(i, j)$ entry of `monomialMatrix A w` is `FreeStarPoly.monomial w (A i j)`. -/
@[simp, grind =] lemma monomialMatrix_apply (A : Matrix (Fin ν) (Fin ℓ) R)
    (w : FreeMonoid (FreeStarGen g)) (i : Fin ν) (j : Fin ℓ) :
    monomialMatrix A w i j = FreeStarPoly.monomial w (A i j) := by rfl

/-- `monomialMatrix A w` equals `tensorPoly A (FreeStarPoly.monomial w 1)`. -/
lemma monomialMatrix_eq_tensorPoly (A : Matrix (Fin ν) (Fin ℓ) R)
    (w : FreeMonoid (FreeStarGen g)) :
    monomialMatrix A w = tensorPoly A (FreeStarPoly.monomial w 1) := by ext i j; simp

/-- The monomial matrix associated with $0 \in R^{\nu \times \ell}$ is $0$. -/
@[simp, grind =] lemma monomialMatrix_zero_left (w : FreeMonoid (FreeStarGen g)) :
    monomialMatrix (0 : Matrix (Fin ν) (Fin ℓ) R) w = 0 := by ext i j; simp

/-- `monomialMatrix` is additive in the matrix argument. -/
lemma monomialMatrix_add_left (A B : Matrix (Fin ν) (Fin ℓ) R) (w : FreeMonoid (FreeStarGen g)) :
    monomialMatrix (A + B) w = monomialMatrix A w + monomialMatrix B w := by
  ext i j; simp [FreeStarPoly.monomial_add]

/-- `monomialMatrix` commutes with left $R$-scalar multiplication in the matrix argument. -/
lemma monomialMatrix_smul_left (c : R) (A : Matrix (Fin ν) (Fin ℓ) R)
    (w : FreeMonoid (FreeStarGen g)) :
    monomialMatrix (c • A) w = c • monomialMatrix A w := by ext i j; simp

/-- Embedding of $A \in R^{\nu \times \ell}$ into $R^{\nu \times \ell}\langle x, x^* \rangle$ as
the constant matrix polynomial $A \otimes 1$. -/
noncomputable def constMatrix (A : Matrix (Fin ν) (Fin ℓ) R) : MatrixNCPoly R ν ℓ g :=
  tensorPoly A 1

/-- Definitional unfolding of `MatrixNCPoly.constMatrix`. -/
lemma constMatrix_def (A : Matrix (Fin ν) (Fin ℓ) R) :
    constMatrix (g := g) A = tensorPoly A 1 := by rfl

/-- The $(i, j)$ entry of `constMatrix A` is `A i j • 1`. -/
@[simp, grind =] lemma constMatrix_apply (A : Matrix (Fin ν) (Fin ℓ) R) (i : Fin ν) (j : Fin ℓ) :
    constMatrix (g := g) A i j = A i j • (1 : FreeStarPoly R g) := by rfl

/-- `constMatrix A` equals `monomialMatrix A 1` at the empty word $1 \in \langle x, x^* \rangle$. -/
lemma constMatrix_eq_monomialMatrix (A : Matrix (Fin ν) (Fin ℓ) R) :
    constMatrix (g := g) A = monomialMatrix A 1 := by
  rw [constMatrix_def, monomialMatrix_eq_tensorPoly, FreeStarPoly.one_eq_monomial]

/-- `constMatrix` maps $0$ to $0$. -/
@[simp, grind =] lemma constMatrix_zero :
    constMatrix (0 : Matrix (Fin ν) (Fin ℓ) R) = (0 : MatrixNCPoly R ν ℓ g) :=
  tensorPoly_zero_left 1

/-- `constMatrix` preserves addition. -/
@[simp, grind =] lemma constMatrix_add (A B : Matrix (Fin ν) (Fin ℓ) R) :
    constMatrix (g := g) (A + B) = constMatrix A + constMatrix B := tensorPoly_add_left A B 1

/-- `constMatrix` commutes with left $R$-scalar multiplication. -/
@[simp, grind =] lemma constMatrix_smul (c : R) (A : Matrix (Fin ν) (Fin ℓ) R) :
    constMatrix (g := g) (c • A) = c • constMatrix A := tensorPoly_smul_left c A 1

variable (R ν ℓ g) in
/-- Constant matrix embedding $A \mapsto A \otimes 1$ as a bundled $R$-linear map. -/
noncomputable def constMatrixLinearMap :
    Matrix (Fin ν) (Fin ℓ) R →ₗ[R] MatrixNCPoly R ν ℓ g where
  toFun := constMatrix
  map_add' := constMatrix_add
  map_smul' := constMatrix_smul

variable (R ν ℓ g) in
/-- Definitional unfolding of `MatrixNCPoly.constMatrixLinearMap`. -/
lemma constMatrixLinearMap_def :
    constMatrixLinearMap R ν ℓ g =
      { toFun := constMatrix, map_add' := constMatrix_add, map_smul' := constMatrix_smul } := by
  rfl

/-- Applying `constMatrixLinearMap R ν ℓ g` to $A$ yields `constMatrix A`. -/
@[simp, grind =] lemma constMatrixLinearMap_apply (A : Matrix (Fin ν) (Fin ℓ) R) :
    constMatrixLinearMap R ν ℓ g A = constMatrix (g := g) A := by rfl

/-- Left scalar action of $q \in R\langle x, x^* \rangle$ on
$p \in R^{\nu \times \ell}\langle x, x^* \rangle$: $(q \cdot p)_{i, j} = q \, p_{i, j}$. -/
lemma ncPoly_smul_apply (q : FreeStarPoly R g) (p : MatrixNCPoly R ν ℓ g) (i : Fin ν) (j : Fin ℓ) :
    (q • p) i j = q * p i j := by rfl

/-- Left scalar action by $q \in R\langle x, x^* \rangle$ equals left matrix multiplication by
$1_\nu \otimes q$: $q \cdot p = (1_\nu \otimes q) p$. -/
lemma smul_eq_tensorPoly_one_mul (q : FreeStarPoly R g) (p : MatrixNCPoly R ν ℓ g) :
    q • p = tensorPoly (1 : Matrix (Fin ν) (Fin ν) R) q * p := by
  ext i j
  simp only [ncPoly_smul_apply, Matrix.mul_apply, tensorPoly_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki; simp [Ne.symm hki]
  · intro h; exact (h (Finset.mem_univ i)).elim

/-- The word support $\mathrm{supp}(p) \subseteq \langle x, x^* \rangle$ of
$p \in R^{\nu \times \ell}\langle x, x^* \rangle$, defined as the union of entry supports. -/
def support (p : MatrixNCPoly R ν ℓ g) : Finset (FreeMonoid (FreeStarGen g)) :=
  Finset.univ.biUnion fun i : Fin ν ↦ Finset.univ.biUnion fun j : Fin ℓ ↦ (p i j).coeff.support

/-- Definitional unfolding of `MatrixNCPoly.support`. -/
lemma support_def (p : MatrixNCPoly R ν ℓ g) :
    p.support = Finset.univ.biUnion fun i : Fin ν ↦
      Finset.univ.biUnion fun j : Fin ℓ ↦ (p i j).coeff.support := by rfl

/-- Membership in `p.support` holds iff some entry $p_{i, j}$ has nonzero $w$-coefficient. -/
@[grind =] lemma mem_support_iff {p : MatrixNCPoly R ν ℓ g} :
    w ∈ p.support ↔ ∃ i j, (p i j).coeff w ≠ 0 := by simp [support_def]

/-- If $w \notin \mathrm{supp}(p)$, then `coeffMatrix p w = 0`. -/
lemma coeffMatrix_eq_zero_of_not_mem_support {p : MatrixNCPoly R ν ℓ g} (hw : w ∉ p.support) :
    coeffMatrix p w = 0 := by
  ext i j; rw [mem_support_iff] at hw; push Not at hw; exact hw i j

/-- Tensor decomposition of $p \in R^{\nu \times \ell}\langle x, x^* \rangle$ over any semiring $R$:
$p = \sum_{w \in \mathrm{supp}(p)} A_w(p) \otimes w$. -/
lemma sum_support_monomialMatrix_coeffMatrix (p : MatrixNCPoly R ν ℓ g) :
    ∑ w ∈ p.support, monomialMatrix (coeffMatrix p w) w = p := by
  ext i j u
  simp only [Matrix.sum_apply, _root_.MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    monomialMatrix_apply, FreeStarPoly.coeff_monomial, coeffMatrix_apply]
  by_cases hu : u ∈ p.support
  · rw [Finset.sum_eq_single u]
    · simp
    · intro b _ hbu; simp [hbu]
    · intro h; exact (h hu).elim
  · rw [Finset.sum_eq_zero]
    · exact (congr_fun (congr_fun (coeffMatrix_eq_zero_of_not_mem_support hu) i) j).symm
    · intro b hb; simp [show b ≠ u from fun h ↦ hu (h ▸ hb)]

end TensorDecomposition

section TensorProducts

variable {R : Type*} [CommSemiring R] {ν ℓ ρ g : ℕ}

/-- Over a commutative semiring $R$, `tensorPoly` is $R$-linear in the second argument. -/
lemma tensorPoly_smul_right (c : R) (A : Matrix (Fin ν) (Fin ℓ) R) (q : FreeStarPoly R g) :
    tensorPoly A (c • q) = c • tensorPoly A q := by
  ext i j; rw [tensorPoly_apply, Matrix.smul_apply, tensorPoly_apply, smul_comm]

/-- Over a commutative semiring $R$, $(A \otimes q_1)(B \otimes q_2) = (A B) \otimes (q_1 q_2)$. -/
@[simp, grind =] lemma tensorPoly_mul_tensorPoly (A : Matrix (Fin ν) (Fin ℓ) R)
    (B : Matrix (Fin ℓ) (Fin ρ) R) (q₁ q₂ : FreeStarPoly R g) :
    tensorPoly A q₁ * tensorPoly B q₂ = tensorPoly (A * B) (q₁ * q₂) := by
  apply Matrix.ext; intro i j
  simp only [Matrix.mul_apply, tensorPoly_apply, Finset.sum_smul]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_mul_smul_comm _ _ _ _

/-- Over a commutative semiring $R$, $(A \otimes w_1)(B \otimes w_2) = (A B) \otimes (w_1 w_2)$. -/
@[simp, grind =] lemma monomialMatrix_mul_monomialMatrix (A : Matrix (Fin ν) (Fin ℓ) R)
    (B : Matrix (Fin ℓ) (Fin ρ) R) (w₁ w₂ : FreeMonoid (FreeStarGen g)) :
    monomialMatrix A w₁ * monomialMatrix B w₂ = monomialMatrix (A * B) (w₁ * w₂) := by
  simp_rw [monomialMatrix_eq_tensorPoly, tensorPoly_mul_tensorPoly,
    FreeStarPoly.monomial_mul_monomial, mul_one]

/-- Over a commutative semiring $R$, `constMatrix` preserves matrix multiplication. -/
@[simp, grind =] lemma constMatrix_mul_constMatrix (A : Matrix (Fin ν) (Fin ℓ) R)
    (B : Matrix (Fin ℓ) (Fin ρ) R) :
    constMatrix (g := g) A * constMatrix (g := g) B = constMatrix (A * B) := by
  simp [constMatrix_def]

/-- Left multiplication by `constMatrix A`: $(A \otimes 1)(B \otimes q) = (A B) \otimes q$. -/
@[simp, grind =] lemma constMatrix_mul_tensorPoly (A : Matrix (Fin ν) (Fin ℓ) R)
    (B : Matrix (Fin ℓ) (Fin ρ) R) (q : FreeStarPoly R g) :
    constMatrix (g := g) A * tensorPoly B q = tensorPoly (A * B) q := by simp [constMatrix_def]

/-- Right multiplication by `constMatrix B`: $(A \otimes q)(B \otimes 1) = (A B) \otimes q$. -/
@[simp, grind =] lemma tensorPoly_mul_constMatrix (A : Matrix (Fin ν) (Fin ℓ) R)
    (q : FreeStarPoly R g) (B : Matrix (Fin ℓ) (Fin ρ) R) :
    tensorPoly A q * constMatrix (g := g) B = tensorPoly (A * B) q := by simp [constMatrix_def]

/-- Over a commutative semiring $R$, $q \cdot (A \otimes r) = A \otimes (q r)$. -/
@[simp, grind =] lemma smul_tensorPoly (q : FreeStarPoly R g) (A : Matrix (Fin ν) (Fin ℓ) R)
    (r : FreeStarPoly R g) : q • tensorPoly A r = tensorPoly A (q * r) := by
  rw [smul_eq_tensorPoly_one_mul, tensorPoly_mul_tensorPoly, Matrix.one_mul]

end TensorProducts

section Involution

open scoped Matrix

section StarRing

variable {R : Type*} [Semiring R] [StarRing R] {ν ℓ g : ℕ}

/-- Over a $*$-semiring $R$, the coefficient matrix of $w$ in $p^*$ is $(A_{w^*}(p))^*$. -/
@[simp, grind =] lemma coeffMatrix_conjTranspose (p : MatrixNCPoly R ν ℓ g)
    (w : FreeMonoid (FreeStarGen g)) :
    coeffMatrix pᴴ w = (coeffMatrix p (star w))ᴴ := by ext i j; simp

/-- Over a $*$-semiring $R$, $(A \otimes w)^* = A^* \otimes w^*$. -/
@[simp, grind =] lemma conjTranspose_monomialMatrix (A : Matrix (Fin ν) (Fin ℓ) R)
    (w : FreeMonoid (FreeStarGen g)) :
    (monomialMatrix A w)ᴴ = monomialMatrix Aᴴ (star w) := by ext i j; simp

/-- Over a $*$-semiring $R$, $(A \otimes 1)^* = A^* \otimes 1$. -/
@[simp, grind =] lemma conjTranspose_constMatrix (A : Matrix (Fin ν) (Fin ℓ) R) :
    (constMatrix (g := g) A)ᴴ = constMatrix (g := g) Aᴴ := by
  rw [constMatrix_eq_monomialMatrix, constMatrix_eq_monomialMatrix,
    conjTranspose_monomialMatrix, star_one]

/-- Over a $*$-semiring $R$, $p^* = \sum_{w \in \mathrm{supp}(p)} (A_w(p))^* \otimes w^*$. -/
lemma conjTranspose_eq_sum_support (p : MatrixNCPoly R ν ℓ g) :
    pᴴ = ∑ w ∈ p.support, monomialMatrix (coeffMatrix p w)ᴴ (star w) := by
  conv_lhs => rw [← sum_support_monomialMatrix_coeffMatrix p]
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun w _ ↦ conjTranspose_monomialMatrix _ _

end StarRing

section CommStarRing

variable {R : Type*} [CommSemiring R] [StarRing R] {ν ℓ g : ℕ}

/-- Over a commutative $*$-semiring $R$, $(A \otimes q)^* = A^* \otimes q^*$. -/
@[simp, grind =] lemma conjTranspose_tensorPoly (A : Matrix (Fin ν) (Fin ℓ) R)
    (q : FreeStarPoly R g) : (tensorPoly A q)ᴴ = tensorPoly Aᴴ (star q) := by ext i j; simp

variable (R ν g) in
/-- Constant square matrix embedding $A \mapsto A \otimes 1$ as a unital $R$-$*$-algebra
homomorphism over a commutative $*$-semiring $R$. -/
noncomputable def constMatrixStarAlgHom :
    Matrix (Fin ν) (Fin ν) R →⋆ₐ[R] MatrixNCPoly R ν ν g where
  toFun := constMatrix
  map_one' := by ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  map_mul' x y := (constMatrix_mul_constMatrix x y).symm
  map_zero' := constMatrix_zero
  map_add' := constMatrix_add
  commutes' r := by ext i j; by_cases hij : i = j <;> simp [Algebra.algebraMap_eq_smul_one, hij]
  map_star' _ := by simp [Matrix.star_eq_conjTranspose]

variable (R ν g) in
/-- Definitional unfolding of `MatrixNCPoly.constMatrixStarAlgHom`. -/
lemma constMatrixStarAlgHom_def :
    (constMatrixStarAlgHom R ν g : Matrix (Fin ν) (Fin ν) R → MatrixNCPoly R ν ν g) =
      constMatrix := by rfl

/-- Applying `constMatrixStarAlgHom R ν g` to $A$ yields `constMatrix A`. -/
@[simp, grind =] lemma constMatrixStarAlgHom_apply (A : Matrix (Fin ν) (Fin ν) R) :
    constMatrixStarAlgHom R ν g A = constMatrix (g := g) A := by rfl

end CommStarRing

end Involution

section Evaluation

open scoped Matrix Kronecker

variable {R : Type*} {ν ℓ ρ g n : ℕ}

/-- Matrix polynomial evaluation
$p(X) := \sum_{w \in \mathrm{supp}(p)} A_w(p) \otimes_{\mathrm{K}} w(X)$ at
$X \in (R^{n \times n})^g$. -/
noncomputable def eval [Semiring R] [Star R] (X : Fin g → Matrix (Fin n) (Fin n) R)
    (p : MatrixNCPoly R ν ℓ g) : Matrix (Fin ν × Fin n) (Fin ℓ × Fin n) R :=
  ∑ w ∈ p.support, coeffMatrix p w ⊗ₖ FreeStarGen.evalWord X w

/-- Definitional unfolding of `MatrixNCPoly.eval`. -/
lemma eval_def [Semiring R] [Star R] (X : Fin g → Matrix (Fin n) (Fin n) R)
    (p : MatrixNCPoly R ν ℓ g) :
    eval X p = ∑ w ∈ p.support, coeffMatrix p w ⊗ₖ FreeStarGen.evalWord X w := by rfl

section CommStarEvaluation

variable [CommSemiring R] [StarRing R]

/-- Over a commutative $*$-semiring $R$, $(p(X))_{(i, r), (j, s)} = (p_{i, j}(X))_{r, s}$. -/
@[simp, grind =] lemma eval_apply (X : Fin g → Matrix (Fin n) (Fin n) R)
    (p : MatrixNCPoly R ν ℓ g) (i : Fin ν) (r : Fin n) (j : Fin ℓ) (s : Fin n) :
    eval X p (i, r) (j, s) = FreeStarPoly.eval X (p i j) r s := by
  conv_rhs => rw [← sum_support_monomialMatrix_coeffMatrix p]
  simp [eval_def, Matrix.sum_apply, map_sum]

/-- Evaluating $0$ at $X$ yields $0$. -/
@[simp, grind =] lemma eval_zero (X : Fin g → Matrix (Fin n) (Fin n) R) :
    eval X (0 : MatrixNCPoly R ν ℓ g) = 0 := by ext ⟨i, r⟩ ⟨j, s⟩; simp

/-- Matrix polynomial evaluation is additive. -/
@[simp, grind =] lemma eval_add (X : Fin g → Matrix (Fin n) (Fin n) R)
    (p q : MatrixNCPoly R ν ℓ g) :
    eval X (p + q) = eval X p + eval X q := by ext ⟨i, r⟩ ⟨j, s⟩; simp

/-- Matrix polynomial evaluation commutes with left $R$-scalar multiplication. -/
@[simp, grind =] lemma eval_smul (X : Fin g → Matrix (Fin n) (Fin n) R) (c : R)
    (p : MatrixNCPoly R ν ℓ g) : eval X (c • p) = c • eval X p := by ext ⟨i, r⟩ ⟨j, s⟩; simp

/-- Matrix polynomial evaluation preserves finite sums. -/
@[simp, grind =] lemma eval_sum {ι : Type*} (X : Fin g → Matrix (Fin n) (Fin n) R)
    (s : Finset ι) (f : ι → MatrixNCPoly R ν ℓ g) :
    eval X (∑ i ∈ s, f i) = ∑ i ∈ s, eval X (f i) := by
  ext ⟨i, r⟩ ⟨j, k⟩; simp [Matrix.sum_apply, map_sum]

/-- Evaluating $A \otimes q$ at $X$ yields $A \otimes_{\mathrm{K}} q(X)$. -/
@[simp, grind =] lemma eval_tensorPoly (X : Fin g → Matrix (Fin n) (Fin n) R)
    (A : Matrix (Fin ν) (Fin ℓ) R) (q : FreeStarPoly R g) :
    eval X (tensorPoly A q) = A ⊗ₖ FreeStarPoly.eval X q := by ext ⟨i, r⟩ ⟨j, s⟩; simp

/-- Evaluating $A \otimes w$ at $X$ yields $A \otimes_{\mathrm{K}} w(X)$. -/
@[simp, grind =] lemma eval_monomialMatrix (X : Fin g → Matrix (Fin n) (Fin n) R)
    (A : Matrix (Fin ν) (Fin ℓ) R) (w : FreeMonoid (FreeStarGen g)) :
    eval X (monomialMatrix A w) = A ⊗ₖ FreeStarGen.evalWord X w := by ext ⟨i, r⟩ ⟨j, s⟩; simp

/-- Evaluating $1_\nu$ at $X$ yields $1_{\nu n}$. -/
@[simp, grind =] lemma eval_one (X : Fin g → Matrix (Fin n) (Fin n) R) :
    eval X (1 : MatrixNCPoly R ν ν g) = 1 := by
  ext ⟨i, r⟩ ⟨j, s⟩; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- Matrix polynomial evaluation is multiplicative: $(p q)(X) = p(X) q(X)$. -/
@[simp, grind =] lemma eval_mul (X : Fin g → Matrix (Fin n) (Fin n) R)
    (p : MatrixNCPoly R ν ℓ g) (q : MatrixNCPoly R ℓ ρ g) :
    eval X (p * q) = eval X p * eval X q := by
  ext ⟨i, r⟩ ⟨j, s⟩; simp [Matrix.mul_apply, Matrix.sum_apply, map_sum, Fintype.sum_prod_type]

/-- Matrix polynomial evaluation commutes with conjugate transpose: $p^*(X) = (p(X))^*$. -/
@[simp, grind =] lemma eval_conjTranspose (X : Fin g → Matrix (Fin n) (Fin n) R)
    (p : MatrixNCPoly R ν ℓ g) : eval X pᴴ = (eval X p)ᴴ := by ext ⟨i, r⟩ ⟨j, s⟩; simp

/-- Evaluation of a left scalar polynomial multiple satisfies
$(q \cdot p)(X) = (1_\nu \otimes q)(X) \, p(X)$. -/
lemma eval_ncPoly_smul (X : Fin g → Matrix (Fin n) (Fin n) R)
    (q : FreeStarPoly R g) (p : MatrixNCPoly R ν ℓ g) :
    eval X (q • p) = eval X (tensorPoly (1 : Matrix (Fin ν) (Fin ν) R) q) * eval X p := by
  rw [smul_eq_tensorPoly_one_mul, eval_mul]

/-- Matrix polynomial evaluation at $X \in (R^{n \times n})^g$ as a bundled $R$-linear map. -/
noncomputable def evalLinearMap (X : Fin g → Matrix (Fin n) (Fin n) R) :
    MatrixNCPoly R ν ℓ g →ₗ[R] Matrix (Fin ν × Fin n) (Fin ℓ × Fin n) R where
  toFun := eval X
  map_add' := eval_add X
  map_smul' := eval_smul X

/-- Definitional unfolding of `MatrixNCPoly.evalLinearMap`. -/
lemma evalLinearMap_def (X : Fin g → Matrix (Fin n) (Fin n) R) :
    evalLinearMap (ν := ν) (ℓ := ℓ) X =
      { toFun := eval X, map_add' := eval_add X, map_smul' := eval_smul X } := by rfl

/-- Applying `evalLinearMap X` to $p$ yields `eval X p`. -/
@[simp, grind =] lemma evalLinearMap_apply (X : Fin g → Matrix (Fin n) (Fin n) R)
    (p : MatrixNCPoly R ν ℓ g) : evalLinearMap X p = eval X p := by rfl

/-- Square matrix polynomial evaluation at $X \in (R^{n \times n})^g$ as a bundled unital
$R$-$*$-algebra homomorphism. -/
noncomputable def evalStarAlgHom (X : Fin g → Matrix (Fin n) (Fin n) R) :
    MatrixNCPoly R ν ν g →⋆ₐ[R] Matrix (Fin ν × Fin n) (Fin ν × Fin n) R where
  toFun := eval X
  map_one' := eval_one X
  map_mul' := eval_mul X
  map_zero' := eval_zero X
  map_add' := eval_add X
  commutes' r := by simp [Algebra.algebraMap_eq_smul_one]
  map_star' _ := by simp [Matrix.star_eq_conjTranspose]

/-- Definitional unfolding of `MatrixNCPoly.evalStarAlgHom`. -/
lemma evalStarAlgHom_def (X : Fin g → Matrix (Fin n) (Fin n) R) :
    (evalStarAlgHom (ν := ν) X :
      MatrixNCPoly R ν ν g → Matrix (Fin ν × Fin n) (Fin ν × Fin n) R) = eval X := by rfl

/-- Applying `evalStarAlgHom X` to $p$ yields `eval X p`. -/
@[simp, grind =] lemma evalStarAlgHom_apply (X : Fin g → Matrix (Fin n) (Fin n) R)
    (p : MatrixNCPoly R ν ν g) : evalStarAlgHom X p = eval X p := by rfl

/-- Evaluating a Hermitian matrix polynomial $p \in R^{\nu \times \nu}\langle x, x^* \rangle$ over
a commutative $*$-semiring $R$ yields a Hermitian matrix. -/
lemma isHermitian_eval_of_isHermitian {p : MatrixNCPoly R ν ν g}
    (hp : p.IsHermitian) (X : Fin g → Matrix (Fin n) (Fin n) R) : (eval X p).IsHermitian := by
  rw [Matrix.IsHermitian, ← eval_conjTranspose, hp.eq]

/-- Evaluating a Hermitian matrix polynomial over a commutative $*$-semiring $R$ with trivial star
(`TrivialStar R`) yields a symmetric matrix. -/
lemma isSymm_eval [TrivialStar R] {p : MatrixNCPoly R ν ν g}
    (hp : p.IsHermitian) (X : Fin g → Matrix (Fin n) (Fin n) R) : (eval X p).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (isHermitian_eval_of_isHermitian hp X)

end CommStarEvaluation

end Evaluation

section DegreeAndHomogeneity

section Semiring

variable {R : Type*} [Semiring R] {ν ℓ ρ g : ℕ}

/-- The natural degree $\deg_{\mathbb{N}}(p) := \sup_{w \in \mathrm{supp}(p)} |w| \in \mathbb{N}$
($\deg_{\mathbb{N}}(0) = 0$). -/
def natDegree (p : MatrixNCPoly R ν ℓ g) : ℕ := p.support.sup fun w ↦ w.toList.length

/-- Definitional unfolding of `MatrixNCPoly.natDegree` via `Finset.sup` over `p.support`. -/
lemma natDegree_eq_sup_support (p : MatrixNCPoly R ν ℓ g) :
    p.natDegree = p.support.sup fun w ↦ w.toList.length := by rfl

/-- The degree $\deg(p) := \sup_{w \in \mathrm{supp}(p)} |w|$ in `WithBot ℕ` ($\deg(0) = \bot$). -/
def degree (p : MatrixNCPoly R ν ℓ g) : WithBot ℕ :=
  p.support.sup fun w ↦ (w.toList.length : WithBot ℕ)

/-- Definitional unfolding of `MatrixNCPoly.degree` via `Finset.sup` over `p.support`. -/
lemma degree_eq_sup_support (p : MatrixNCPoly R ν ℓ g) :
    p.degree = p.support.sup fun w ↦ (w.toList.length : WithBot ℕ) := by rfl

/-- The word support of $p$ is empty if and only if $p = 0$. -/
@[simp, grind =] lemma support_eq_empty_iff {p : MatrixNCPoly R ν ℓ g} : p.support = ∅ ↔ p = 0 := by
  rw [Finset.eq_empty_iff_forall_notMem]
  simp_rw [mem_support_iff, not_exists, not_not]
  exact ⟨fun h ↦ by ext i j w; exact h w i j, fun h w i j ↦ by simp [h]⟩

/-- The word support of $0$ is empty. -/
@[simp, grind =] lemma support_zero : (0 : MatrixNCPoly R ν ℓ g).support = ∅ :=
  support_eq_empty_iff.mpr rfl

/-- The degree of $0$ is `⊥` ($-\infty$). -/
@[simp, grind =]
lemma degree_zero : (0 : MatrixNCPoly R ν ℓ g).degree = ⊥ := by
  simp [degree_eq_sup_support]

/-- The natural degree of $0$ is `0`. -/
@[simp, grind =] lemma natDegree_zero : (0 : MatrixNCPoly R ν ℓ g).natDegree = 0 := by
  simp [natDegree_eq_sup_support]

/-- A matrix polynomial has degree `⊥` if and only if it is zero. -/
@[simp, grind =] lemma degree_eq_bot {p : MatrixNCPoly R ν ℓ g} : p.degree = ⊥ ↔ p = 0 := by
  rw [degree_eq_sup_support, Finset.sup_eq_bot_iff, ← support_eq_empty_iff,
    Finset.eq_empty_iff_forall_notMem]
  simp

/-- For $p \neq 0$, `p.degree` equals the coercion of `p.natDegree`. -/
lemma degree_eq_natDegree {p : MatrixNCPoly R ν ℓ g} (hp : p ≠ 0) : p.degree = p.natDegree := by
  have hne : p.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (support_eq_empty_iff.not.mpr hp)
  rw [degree_eq_sup_support, natDegree_eq_sup_support,
    ← Finset.sup'_eq_sup hne fun w ↦ w.toList.length]
  exact (Finset.coe_sup' hne fun w ↦ w.toList.length).symm

/-- Every word in `p.support` has length at most `p.natDegree`. -/
lemma length_le_natDegree_of_mem_support {p : MatrixNCPoly R ν ℓ g}
    {w : FreeMonoid (FreeStarGen g)} (hw : w ∈ p.support) : w.toList.length ≤ p.natDegree :=
  Finset.le_sup (f := fun u : FreeMonoid (FreeStarGen g) ↦ u.toList.length) hw

/-- Every word in `p.support` has coerced length at most `p.degree`. -/
lemma coe_length_le_degree_of_mem_support {p : MatrixNCPoly R ν ℓ g}
    {w : FreeMonoid (FreeStarGen g)} (hw : w ∈ p.support) :
    (w.toList.length : WithBot ℕ) ≤ p.degree :=
  Finset.le_sup (f := fun u : FreeMonoid (FreeStarGen g) ↦ (u.toList.length : WithBot ℕ)) hw

/-- Characterization of $\deg(p) \le b$ ($b \in \mathbb{N} \cup \{-\infty\}$) via `p.support`. -/
lemma degree_le_iff_forall_mem_support {p : MatrixNCPoly R ν ℓ g} {b : WithBot ℕ} :
    p.degree ≤ b ↔ ∀ w ∈ p.support, (w.toList.length : WithBot ℕ) ≤ b := Finset.sup_le_iff

/-- Characterization of $\deg(p) \le d$ ($d \in \mathbb{N}$) via word lengths in `p.support`. -/
lemma degree_le_iff {p : MatrixNCPoly R ν ℓ g} {d : ℕ} :
    p.degree ≤ d ↔ ∀ w ∈ p.support, w.toList.length ≤ d := by
  simp [degree_le_iff_forall_mem_support]

/-- Characterization of $\deg_{\mathbb{N}}(p) \le d$ ($d \in \mathbb{N}$) via `p.support`. -/
lemma natDegree_le_iff {p : MatrixNCPoly R ν ℓ g} {d : ℕ} :
    p.natDegree ≤ d ↔ ∀ w ∈ p.support, w.toList.length ≤ d := Finset.sup_le_iff

/-- Every entry $p_{i, j}$ has scalar degree at most `p.degree`. -/
lemma degree_apply_le (p : MatrixNCPoly R ν ℓ g) (i : Fin ν) (j : Fin ℓ) :
    (p i j).degree ≤ p.degree :=
  FreeStarPoly.degree_le_iff_forall_mem_support.mpr fun _ hw ↦
    coe_length_le_degree_of_mem_support (mem_support_iff.mpr ⟨i, j, Finsupp.mem_support_iff.mp hw⟩)

/-- Every entry $p_{i, j}$ has scalar natural degree at most `p.natDegree`. -/
lemma natDegree_apply_le (p : MatrixNCPoly R ν ℓ g) (i : Fin ν) (j : Fin ℓ) :
    (p i j).natDegree ≤ p.natDegree :=
  FreeStarPoly.natDegree_le_iff.mpr fun _ hw ↦
    length_le_natDegree_of_mem_support (mem_support_iff.mpr ⟨i, j, Finsupp.mem_support_iff.mp hw⟩)

/-- For $A \neq 0$, the word support of $A \otimes w$ is $\{w\}$. -/
lemma support_monomialMatrix_of_ne_zero {A : Matrix (Fin ν) (Fin ℓ) R} (hA : A ≠ 0)
    (w : FreeMonoid (FreeStarGen g)) : (monomialMatrix A w).support = {w} := by
  ext u
  simp only [mem_support_iff, monomialMatrix_apply, FreeStarPoly.coeff_monomial,
    Finset.mem_singleton]
  refine ⟨fun ⟨i, j, h⟩ ↦ by by_contra huw; exact h (by simp [Ne.symm huw]), ?_⟩
  rintro rfl
  have ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by by_contra! h; exact hA (Matrix.ext h)
  exact ⟨i, j, by simpa using hij⟩

/-- For $A \neq 0$, $\deg(A \otimes w) = |w|$. -/
@[simp, grind =] lemma degree_monomialMatrix_of_ne_zero {A : Matrix (Fin ν) (Fin ℓ) R} (hA : A ≠ 0)
    (w : FreeMonoid (FreeStarGen g)) : (monomialMatrix A w).degree = w.toList.length := by
  simp [degree_eq_sup_support, support_monomialMatrix_of_ne_zero hA]

/-- For $A \neq 0$, $\deg_{\mathbb{N}}(A \otimes w) = |w|$. -/
@[simp, grind =] lemma natDegree_monomialMatrix_of_ne_zero {A : Matrix (Fin ν) (Fin ℓ) R}
    (hA : A ≠ 0) (w : FreeMonoid (FreeStarGen g)) :
    (monomialMatrix A w).natDegree = w.toList.length := by
  simp [natDegree_eq_sup_support, support_monomialMatrix_of_ne_zero hA]

private lemma single_one_ne_zero [Nontrivial R] (i : Fin ν) (j : Fin ℓ) :
    Matrix.single i j (1 : R) ≠ 0 := by
  intro h; have hij := congr_fun (congr_fun h i) j; simp at hij

variable (R) in
/-- Over a nontrivial semiring $R$, $\deg(E_{i, j} \otimes w) = |w|$. -/
@[simp, grind =] lemma degree_monomialMatrix_single_one [Nontrivial R] (i : Fin ν) (j : Fin ℓ)
    (w : FreeMonoid (FreeStarGen g)) :
    (monomialMatrix (Matrix.single i j (1 : R)) w).degree = w.toList.length :=
  degree_monomialMatrix_of_ne_zero (single_one_ne_zero i j) w

variable (R) in
/-- Over a nontrivial semiring $R$, $\deg_{\mathbb{N}}(E_{i, j} \otimes w) = |w|$. -/
@[simp, grind =] lemma natDegree_monomialMatrix_single_one [Nontrivial R] (i : Fin ν) (j : Fin ℓ)
    (w : FreeMonoid (FreeStarGen g)) :
    (monomialMatrix (Matrix.single i j (1 : R)) w).natDegree = w.toList.length :=
  natDegree_monomialMatrix_of_ne_zero (single_one_ne_zero i j) w

/-- The word support of $p + q$ is contained in $\mathrm{supp}(p) \cup \mathrm{supp}(q)$. -/
lemma support_add_subset (p q : MatrixNCPoly R ν ℓ g) :
    (p + q).support ⊆ p.support ∪ q.support := by
  intro w hw
  rcases mem_support_iff.mp hw with ⟨i, j, hij⟩
  rw [Matrix.add_apply, _root_.MonoidAlgebra.coeff_add, Finsupp.add_apply] at hij
  rw [Finset.mem_union, mem_support_iff, mem_support_iff]
  by_contra! h; exact hij (by simp [h.1 i j, h.2 i j])

/-- $\deg(p + q) \le \max(\deg(p), \deg(q))$. -/
lemma degree_add_le (p q : MatrixNCPoly R ν ℓ g) : (p + q).degree ≤ max p.degree q.degree :=
  (Finset.sup_mono (support_add_subset p q)).trans Finset.sup_union.le

/-- $\deg_{\mathbb{N}}(p + q) \le \max(\deg_{\mathbb{N}}(p), \deg_{\mathbb{N}}(q))$. -/
lemma natDegree_add_le (p q : MatrixNCPoly R ν ℓ g) :
    (p + q).natDegree ≤ max p.natDegree q.natDegree :=
  (Finset.sup_mono (support_add_subset p q)).trans Finset.sup_union.le

/-- The word support of $c \cdot p$ is contained in $\mathrm{supp}(p)$. -/
lemma support_smul_subset (c : R) (p : MatrixNCPoly R ν ℓ g) : (c • p).support ⊆ p.support := by
  intro w hw
  rcases mem_support_iff.mp hw with ⟨i, j, hij⟩
  rw [Matrix.smul_apply, _root_.MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at hij
  exact mem_support_iff.mpr ⟨i, j, right_ne_zero_of_mul hij⟩

/-- $\deg(c \cdot p) \le \deg(p)$. -/
lemma degree_smul_le (c : R) (p : MatrixNCPoly R ν ℓ g) : (c • p).degree ≤ p.degree :=
  Finset.sup_mono (support_smul_subset c p)

/-- $\deg_{\mathbb{N}}(c \cdot p) \le \deg_{\mathbb{N}}(p)$. -/
lemma natDegree_smul_le (c : R) (p : MatrixNCPoly R ν ℓ g) : (c • p).natDegree ≤ p.natDegree :=
  Finset.sup_mono (support_smul_subset c p)

/-- $\deg(p r) \le \deg(p) + \deg(r)$ for $r \in R^{\ell \times \rho}\langle x, x^* \rangle$. -/
lemma degree_mul_le (p : MatrixNCPoly R ν ℓ g) (r : MatrixNCPoly R ℓ ρ g) :
    degree (p * r : MatrixNCPoly R ν ρ g) ≤ p.degree + r.degree :=
  degree_le_iff_forall_mem_support.mpr fun w hw ↦ by
    rcases mem_support_iff.mp hw with ⟨i, j, hij⟩
    rw [Matrix.mul_apply, _root_.MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hij
    rcases Finset.exists_ne_zero_of_sum_ne_zero hij with ⟨k, _, hk⟩
    exact (FreeStarPoly.coe_length_le_degree_of_mem_support
      (Finsupp.mem_support_iff.mpr hk)).trans
      ((FreeStarPoly.degree_mul_le (p i k) (r k j)).trans
        (add_le_add (degree_apply_le p i k) (degree_apply_le r k j)))

/-- $\deg(s \cdot p) \le \deg(s) + \deg(p)$ for $s \in R\langle x, x^* \rangle$. -/
lemma degree_ncPoly_smul_le (s : FreeStarPoly R g) (p : MatrixNCPoly R ν ℓ g) :
    (s • p).degree ≤ s.degree + p.degree :=
  degree_le_iff_forall_mem_support.mpr fun w hw ↦ by
    rcases mem_support_iff.mp hw with ⟨i, j, hij⟩
    exact (FreeStarPoly.coe_length_le_degree_of_mem_support
      (Finsupp.mem_support_iff.mpr hij)).trans
      ((FreeStarPoly.degree_mul_le s (p i j)).trans (add_le_add le_rfl (degree_apply_le p i j)))

/-- A matrix polynomial $p$ is homogeneous of degree $d \in \mathbb{N}$ if every word in
`p.support` has length $d$. -/
def IsHomogeneousOfDegree (p : MatrixNCPoly R ν ℓ g) (d : ℕ) : Prop :=
  ∀ w ∈ p.support, w.toList.length = d

/-- Definitional unfolding of `MatrixNCPoly.IsHomogeneousOfDegree`. -/
lemma isHomogeneousOfDegree_def (p : MatrixNCPoly R ν ℓ g) (d : ℕ) :
    p.IsHomogeneousOfDegree d = ∀ w ∈ p.support, w.toList.length = d := by rfl

/-- Logical characterization of `MatrixNCPoly.IsHomogeneousOfDegree`. -/
@[grind =] lemma isHomogeneousOfDegree_iff {p : MatrixNCPoly R ν ℓ g} {d : ℕ} :
    p.IsHomogeneousOfDegree d ↔ ∀ w ∈ p.support, w.toList.length = d := Iff.rfl

/-- Every monomial matrix $A \otimes w$ is homogeneous of degree $|w|$. -/
lemma isHomogeneousOfDegree_monomialMatrix (A : Matrix (Fin ν) (Fin ℓ) R)
    (w : FreeMonoid (FreeStarGen g)) :
    (monomialMatrix A w).IsHomogeneousOfDegree w.toList.length := by
  by_cases hA : A = 0
  · simp [hA, isHomogeneousOfDegree_iff]
  · intro u hu; rw [support_monomialMatrix_of_ne_zero hA, Finset.mem_singleton] at hu; rw [hu]

/-- A matrix polynomial $p$ is homogeneous if all words in `p.support` have equal length. -/
def IsHomogeneous (p : MatrixNCPoly R ν ℓ g) : Prop :=
  ∀ w₁ ∈ p.support, ∀ w₂ ∈ p.support, w₁.toList.length = w₂.toList.length

/-- Definitional unfolding of `MatrixNCPoly.IsHomogeneous`. -/
lemma isHomogeneous_def (p : MatrixNCPoly R ν ℓ g) :
    p.IsHomogeneous = ∀ w₁ ∈ p.support, ∀ w₂ ∈ p.support, w₁.toList.length = w₂.toList.length := by
  rfl

/-- Logical characterization of `MatrixNCPoly.IsHomogeneous`. -/
@[grind =] lemma isHomogeneous_iff {p : MatrixNCPoly R ν ℓ g} :
    p.IsHomogeneous ↔ ∀ w₁ ∈ p.support, ∀ w₂ ∈ p.support, w₁.toList.length = w₂.toList.length :=
  Iff.rfl

/-- $p$ is homogeneous iff $p$ is homogeneous of degree $d$ for some $d \in \mathbb{N}$. -/
lemma isHomogeneous_iff_exists_degree {p : MatrixNCPoly R ν ℓ g} :
    p.IsHomogeneous ↔ ∃ d : ℕ, p.IsHomogeneousOfDegree d := by
  refine ⟨fun hp ↦ ?_, fun ⟨d, hd⟩ w₁ hw₁ w₂ hw₂ ↦ by rw [hd w₁ hw₁, hd w₂ hw₂]⟩
  by_cases h0 : p.support.Nonempty
  · rcases h0 with ⟨w₀, hw₀⟩; exact ⟨w₀.toList.length, fun w hw ↦ hp w hw w₀ hw₀⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at h0; exact ⟨0, fun w hw ↦ by simp [h0] at hw⟩

/-- Every monomial matrix $A \otimes w$ is homogeneous. -/
lemma isHomogeneous_monomialMatrix (A : Matrix (Fin ν) (Fin ℓ) R)
    (w : FreeMonoid (FreeStarGen g)) : (monomialMatrix A w).IsHomogeneous :=
  isHomogeneous_iff_exists_degree.mpr ⟨w.toList.length, isHomogeneousOfDegree_monomialMatrix A w⟩

variable (R ν ℓ g) in
/-- The $R$-submodule $R^{\nu \times \ell}\langle x, x^* \rangle_{\le d}$ of matrix polynomials of
degree at most $d \in \mathbb{N}$. -/
noncomputable def degreeLESubmodule (d : ℕ) : Submodule R (MatrixNCPoly R ν ℓ g) where
  carrier := {p : MatrixNCPoly R ν ℓ g | p.degree ≤ d}
  zero_mem' := by simp
  add_mem' {p q} hp hq := (degree_add_le p q).trans (max_le hp hq)
  smul_mem' c {p} hp := (degree_smul_le c p).trans hp

variable (R ν ℓ g) in
/-- Definitional unfolding of the carrier of `MatrixNCPoly.degreeLESubmodule`. -/
lemma degreeLESubmodule_def (d : ℕ) :
    (degreeLESubmodule R ν ℓ g d : Set (MatrixNCPoly R ν ℓ g)) =
      {p : MatrixNCPoly R ν ℓ g | p.degree ≤ d} := by rfl

/-- Membership in `degreeLESubmodule R ν ℓ g d` holds iff `p.degree ≤ d`. -/
@[simp, grind =] lemma mem_degreeLESubmodule {p : MatrixNCPoly R ν ℓ g} {d : ℕ} :
    p ∈ degreeLESubmodule R ν ℓ g d ↔ p.degree ≤ d := Iff.rfl

/-- For an $R$-submodule $W \subseteq R^{\nu \times \ell}\langle x, x^* \rangle$,
$W_{\le d} := W \cap R^{\nu \times \ell}\langle x, x^* \rangle_{\le d}$ ($d \in \mathbb{N}$). -/
noncomputable def degreeLESubspace (W : Submodule R (MatrixNCPoly R ν ℓ g)) (d : ℕ) :
    Submodule R (MatrixNCPoly R ν ℓ g) := W ⊓ degreeLESubmodule R ν ℓ g d

/-- Definitional unfolding of `MatrixNCPoly.degreeLESubspace`. -/
lemma degreeLESubspace_def (W : Submodule R (MatrixNCPoly R ν ℓ g)) (d : ℕ) :
    degreeLESubspace W d = W ⊓ degreeLESubmodule R ν ℓ g d := by rfl

/-- Membership in `degreeLESubspace W d` holds iff `p ∈ W ∧ p.degree ≤ d`. -/
@[grind =] lemma mem_degreeLESubspace {W : Submodule R (MatrixNCPoly R ν ℓ g)} {d : ℕ}
    {p : MatrixNCPoly R ν ℓ g} : p ∈ degreeLESubspace W d ↔ p ∈ W ∧ p.degree ≤ d := Iff.rfl

/-- The degree-bounded submodule $W_{\le d}$ equals
$\mathrm{Span}_R\{p \in W \mid \deg(p) \le d\}$. -/
lemma degreeLESubspace_eq_span (W : Submodule R (MatrixNCPoly R ν ℓ g)) (d : ℕ) :
    degreeLESubspace W d = Submodule.span R {p : MatrixNCPoly R ν ℓ g | p ∈ W ∧ p.degree ≤ d} :=
  (Submodule.span_eq (degreeLESubspace W d)).symm

variable (R ν ℓ g) in
/-- For $W = \top$, $W_{\le d} = R^{\nu \times \ell}\langle x, x^* \rangle_{\le d}$. -/
@[simp, grind =] lemma degreeLESubspace_top (d : ℕ) :
    degreeLESubspace (⊤ : Submodule R (MatrixNCPoly R ν ℓ g)) d = degreeLESubmodule R ν ℓ g d :=
  top_inf_eq _

/-- Monotonicity of the filtration: $d_1 \le d_2 \implies W_{\le d_1} \subseteq W_{\le d_2}$. -/
lemma degreeLESubspace_mono (W : Submodule R (MatrixNCPoly R ν ℓ g)) {d₁ d₂ : ℕ}
    (hd : d₁ ≤ d₂) : degreeLESubspace W d₁ ≤ degreeLESubspace W d₂ :=
  fun _ ⟨hpW, hpd⟩ ↦ ⟨hpW, hpd.trans (WithBot.coe_le_coe.mpr hd)⟩

end Semiring

section Ring

variable {R : Type*} [Ring R] {ν ℓ g : ℕ}

/-- Over a ring $R$, $\deg(-p) = \deg(p)$. -/
@[simp, grind =] lemma degree_neg (p : MatrixNCPoly R ν ℓ g) : (-p).degree = p.degree := by
  refine le_antisymm (by simpa [neg_one_smul] using degree_smul_le (-1 : R) p) ?_
  conv_lhs => rw [← neg_neg p]
  simpa [neg_one_smul] using degree_smul_le (-1 : R) (-p)

/-- Over a ring $R$, $\deg_{\mathbb{N}}(-p) = \deg_{\mathbb{N}}(p)$. -/
@[simp, grind =] lemma natDegree_neg (p : MatrixNCPoly R ν ℓ g) : (-p).natDegree = p.natDegree := by
  refine le_antisymm (by simpa [neg_one_smul] using natDegree_smul_le (-1 : R) p) ?_
  conv_lhs => rw [← neg_neg p]
  simpa [neg_one_smul] using natDegree_smul_le (-1 : R) (-p)

end Ring

section StarRing

open scoped Matrix

variable {R : Type*} [Semiring R] [StarRing R] {ν ℓ g : ℕ}

private lemma star_mem_support_of_mem_support_conjTranspose {p : MatrixNCPoly R ν ℓ g}
    {w : FreeMonoid (FreeStarGen g)} (hw : w ∈ support (pᴴ : MatrixNCPoly R ℓ ν g)) :
    star w ∈ p.support := by
  rcases mem_support_iff.mp hw with ⟨i, j, hij⟩
  exact mem_support_iff.mpr ⟨j, i, by simpa [Matrix.conjTranspose_apply] using hij⟩

/-- Over a $*$-semiring $R$, $\deg(p^*) = \deg(p)$. -/
@[simp, grind =] lemma degree_conjTranspose (p : MatrixNCPoly R ν ℓ g) :
    degree (pᴴ : MatrixNCPoly R ℓ ν g) = p.degree := by
  have hle : ∀ {μ κ : ℕ} (q : MatrixNCPoly R μ κ g),
      degree (qᴴ : MatrixNCPoly R κ μ g) ≤ q.degree := fun q ↦
    degree_le_iff_forall_mem_support.mpr fun w hw ↦ by
      simpa using coe_length_le_degree_of_mem_support
        (star_mem_support_of_mem_support_conjTranspose hw)
  exact le_antisymm (hle p) (by simpa using hle pᴴ)

/-- Over a $*$-semiring $R$, $\deg_{\mathbb{N}}(p^*) = \deg_{\mathbb{N}}(p)$. -/
@[simp, grind =] lemma natDegree_conjTranspose (p : MatrixNCPoly R ν ℓ g) :
    natDegree (pᴴ : MatrixNCPoly R ℓ ν g) = p.natDegree := by
  have hle : ∀ {μ κ : ℕ} (q : MatrixNCPoly R μ κ g),
      natDegree (qᴴ : MatrixNCPoly R κ μ g) ≤ q.natDegree := fun q ↦
    natDegree_le_iff.mpr fun w hw ↦ by
      simpa using length_le_natDegree_of_mem_support
        (star_mem_support_of_mem_support_conjTranspose hw)
  exact le_antisymm (hle p) (by simpa using hle pᴴ)

end StarRing

end DegreeAndHomogeneity

section Witnesses

open scoped Matrix

section HermitianWitnesses

variable (R : Type*) [Semiring R]

/-- Over a nontrivial semiring $R$, $E_{0, 1} \otimes x_0 + E_{1, 0} \otimes x_0^*$ in
$R^{2 \times 2}\langle x, x^* \rangle$ ($g = 2$) is nonzero. -/
lemma offDiag_symm_ne_zero [Nontrivial R] :
    monomialMatrix (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : R))
        (FreeStarGen.wordX (0 : Fin 2)) +
      monomialMatrix (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : R))
        (FreeStarGen.wordXStar (0 : Fin 2)) ≠ 0 := by
  intro h
  have h01 := congr_arg (fun q : FreeStarPoly R 2 ↦ q.coeff (FreeStarGen.wordX 0))
    (congr_fun (congr_fun h 0) 1)
  simp at h01

/-- Over any $*$-semiring $R$, $E_{0, 1} \otimes x_0 + E_{1, 0} \otimes x_0^*$ in
`MatrixNCPoly R 2 2 2` is Hermitian. -/
lemma isHermitian_offDiag_symm [StarRing R] :
    (monomialMatrix (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : R))
        (FreeStarGen.wordX (0 : Fin 2)) +
      monomialMatrix (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : R))
        (FreeStarGen.wordXStar (0 : Fin 2))).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add]; simp [add_comm]

/-- Over a nontrivial $*$-semiring $R$, $E_{0, 1} \otimes x_0$ in
$R^{2 \times 2}\langle x, x^* \rangle$ ($g = 2$) is not Hermitian. -/
lemma not_isHermitian_monomialMatrix_single_offDiag_x [StarRing R] [Nontrivial R] :
    ¬ (monomialMatrix (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : R))
        (FreeStarGen.wordX (0 : Fin 2))).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_monomialMatrix]
  intro h
  have h01 := congr_arg (fun q : FreeStarPoly R 2 ↦ q.coeff (FreeStarGen.wordX 0))
    (congr_fun (congr_fun h 0) 1)
  simp at h01

/-- Over a nontrivial $*$-semiring $R$, `MatrixNCPoly R 2 2 2` contains a non-Hermitian element. -/
lemma exists_not_isHermitian [StarRing R] [Nontrivial R] :
    ∃ p : MatrixNCPoly R 2 2 2, ¬ p.IsHermitian :=
  ⟨monomialMatrix (Matrix.single (0 : Fin 2) (1 : Fin 2) 1) (FreeStarGen.wordX 0),
    not_isHermitian_monomialMatrix_single_offDiag_x R⟩

end HermitianWitnesses

/-- Concrete witness over $\mathbb{Z}$: $E_{0, 1} \otimes x_0 + E_{1, 0} \otimes x_0^* \neq 0$ in
`MatrixNCPoly ℤ 2 2 2`. -/
lemma int_offDiag_symm_ne_zero :
    monomialMatrix (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℤ))
        (FreeStarGen.wordX (0 : Fin 2)) +
      monomialMatrix (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℤ))
        (FreeStarGen.wordXStar (0 : Fin 2)) ≠ 0 := offDiag_symm_ne_zero ℤ

/-- Concrete witness over $\mathbb{Z}$: $E_{0, 1} \otimes x_0 + E_{1, 0} \otimes x_0^*$ in
`MatrixNCPoly ℤ 2 2 2` is Hermitian. -/
lemma isHermitian_int_offDiag_symm :
    (monomialMatrix (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℤ))
        (FreeStarGen.wordX (0 : Fin 2)) +
      monomialMatrix (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℤ))
        (FreeStarGen.wordXStar (0 : Fin 2))).IsHermitian := isHermitian_offDiag_symm ℤ

/-- Concrete witness over $\mathbb{Z}$: `MatrixNCPoly ℤ 2 2 2` has a non-Hermitian element. -/
lemma exists_int_not_isHermitian : ∃ p : MatrixNCPoly ℤ 2 2 2, ¬ p.IsHermitian :=
  exists_not_isHermitian ℤ

section HomogeneityWitnesses

variable (R : Type*) [Semiring R]

/-- Over a nontrivial semiring $R$, $E_{0, 1} \otimes x_0$ in
$R^{2 \times 2}\langle x, x^* \rangle$ ($g = 2$) is nonzero. -/
lemma monomialMatrix_single_offDiag_x_ne_zero [Nontrivial R] :
    monomialMatrix (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : R))
        (FreeStarGen.wordX (0 : Fin 2)) ≠ 0 := by
  intro h
  have h01 := congr_arg (fun q : FreeStarPoly R 2 ↦ q.coeff (FreeStarGen.wordX 0))
    (congr_fun (congr_fun h 0) 1)
  simp at h01

/-- Witness for `IsHomogeneousOfDegree`: $E_{0, 1} \otimes x_0$ in `MatrixNCPoly R 2 2 2` is
homogeneous of degree $1$. -/
lemma isHomogeneousOfDegree_monomialMatrix_single_offDiag_x :
    (monomialMatrix (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : R))
      (FreeStarGen.wordX (0 : Fin 2))).IsHomogeneousOfDegree 1 := by
  simpa [FreeStarGen.length_wordX] using
    isHomogeneousOfDegree_monomialMatrix (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : R))
      (FreeStarGen.wordX (0 : Fin 2))

/-- Witness for `IsHomogeneous`: $E_{0, 1} \otimes x_0$ in `MatrixNCPoly R 2 2 2` is homogeneous. -/
lemma isHomogeneous_monomialMatrix_single_offDiag_x :
    (monomialMatrix (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : R))
      (FreeStarGen.wordX (0 : Fin 2))).IsHomogeneous :=
  isHomogeneous_monomialMatrix (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : R))
    (FreeStarGen.wordX (0 : Fin 2))

/-- Over a nontrivial semiring $R$, $E_{0, 1} \otimes (1 + x_0)$ in `MatrixNCPoly R 2 2 2` is not
homogeneous of any degree $d \in \mathbb{N}$. -/
lemma not_isHomogeneousOfDegree_single_offDiag_one_add_x [Nontrivial R] (d : ℕ) :
    ¬ (tensorPoly (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : R))
        (1 + FreeStarPoly.x R (0 : Fin 2))).IsHomogeneousOfDegree d := by
  intro h
  let p := tensorPoly (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : R))
    (1 + FreeStarPoly.x R (0 : Fin 2))
  have hne : (1 : FreeMonoid (FreeStarGen 2)) ≠ FreeStarGen.wordX (0 : Fin 2) :=
    (FreeStarGen.wordX_ne_one 0).symm
  have h1 : (1 : FreeMonoid (FreeStarGen 2)) ∈ p.support :=
    mem_support_iff.mpr ⟨0, 1, by simp [p, FreeStarPoly.one_eq_monomial, FreeStarPoly.coeff_x]⟩
  have hx : FreeStarGen.wordX (0 : Fin 2) ∈ p.support :=
    mem_support_iff.mpr ⟨0, 1, by simp [p, FreeStarPoly.one_eq_monomial,
      FreeStarPoly.coeff_monomial, FreeStarPoly.coeff_x, hne]⟩
  have hd0 := h 1 h1; have hd1 := h (FreeStarGen.wordX 0) hx
  simp at hd0 hd1; omega

/-- Over a nontrivial semiring $R$, for any degree $d \in \mathbb{N}$, there exists a matrix
polynomial in `MatrixNCPoly R 2 2 2` that is not homogeneous of degree $d$. -/
lemma exists_not_isHomogeneousOfDegree [Nontrivial R] (d : ℕ) :
    ∃ p : MatrixNCPoly R 2 2 2, ¬ p.IsHomogeneousOfDegree d :=
  ⟨tensorPoly (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : R)) (1 + FreeStarPoly.x R (0 : Fin 2)),
    not_isHomogeneousOfDegree_single_offDiag_one_add_x R d⟩

/-- Over a nontrivial semiring $R$, $E_{0, 1} \otimes (1 + x_0)$ in `MatrixNCPoly R 2 2 2` is not
homogeneous. -/
lemma not_isHomogeneous_single_offDiag_one_add_x [Nontrivial R] :
    ¬ (tensorPoly (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : R))
        (1 + FreeStarPoly.x R (0 : Fin 2))).IsHomogeneous :=
  fun h ↦ let ⟨d, hd⟩ := isHomogeneous_iff_exists_degree.mp h
    not_isHomogeneousOfDegree_single_offDiag_one_add_x R d hd

/-- Over a nontrivial semiring $R$, there exists a non-homogeneous matrix polynomial in
`MatrixNCPoly R 2 2 2`. -/
lemma exists_not_isHomogeneous [Nontrivial R] :
    ∃ p : MatrixNCPoly R 2 2 2, ¬ p.IsHomogeneous :=
  ⟨tensorPoly (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : R)) (1 + FreeStarPoly.x R (0 : Fin 2)),
    not_isHomogeneous_single_offDiag_one_add_x R⟩

end HomogeneityWitnesses

/-- Concrete witness over $\mathbb{Z}$: $E_{0, 1} \otimes x_0 \neq 0$ in `MatrixNCPoly ℤ 2 2 2`. -/
lemma int_monomialMatrix_single_offDiag_x_ne_zero :
    monomialMatrix (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℤ))
        (FreeStarGen.wordX (0 : Fin 2)) ≠ 0 := monomialMatrix_single_offDiag_x_ne_zero ℤ

/-- Concrete witness over $\mathbb{Z}$: $E_{0, 1} \otimes (1 + x_0)$ in `MatrixNCPoly ℤ 2 2 2` is
not homogeneous of any degree $d \in \mathbb{N}$. -/
lemma not_isHomogeneousOfDegree_int_single_offDiag_one_add_x (d : ℕ) :
    ¬ (tensorPoly (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℤ))
        (1 + FreeStarPoly.x ℤ (0 : Fin 2))).IsHomogeneousOfDegree d :=
  not_isHomogeneousOfDegree_single_offDiag_one_add_x ℤ d

/-- Concrete witness over $\mathbb{Z}$: for any $d \in \mathbb{N}$, there exists a matrix
polynomial in `MatrixNCPoly ℤ 2 2 2` that is not homogeneous of degree $d$. -/
lemma exists_int_not_isHomogeneousOfDegree (d : ℕ) :
    ∃ p : MatrixNCPoly ℤ 2 2 2, ¬ p.IsHomogeneousOfDegree d :=
  exists_not_isHomogeneousOfDegree ℤ d

/-- Concrete witness over $\mathbb{Z}$: $E_{0, 1} \otimes (1 + x_0)$ in `MatrixNCPoly ℤ 2 2 2` is
not homogeneous. -/
lemma not_isHomogeneous_int_single_offDiag_one_add_x :
    ¬ (tensorPoly (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℤ))
        (1 + FreeStarPoly.x ℤ (0 : Fin 2))).IsHomogeneous :=
  not_isHomogeneous_single_offDiag_one_add_x ℤ

/-- Concrete witness over $\mathbb{Z}$: there exists a non-homogeneous matrix polynomial in
`MatrixNCPoly ℤ 2 2 2`. -/
lemma exists_int_not_isHomogeneous : ∃ p : MatrixNCPoly ℤ 2 2 2, ¬ p.IsHomogeneous :=
  exists_not_isHomogeneous ℤ

end Witnesses

end MatrixNCPoly

end PaperLib
