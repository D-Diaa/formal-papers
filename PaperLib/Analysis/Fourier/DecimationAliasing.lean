module

public import PaperLib.Analysis.Fourier.CircularConvolution2D

/-!
# 1D and 2D Regular Stride Decimation, DFT Aliasing, and Fiber Clustering

Matrix theory of all-ones matrices $J_d$, 1D and separable 2D regular stride decimation operators,
DFT aliasing and spectral replication/folding identities, and aliasing-fiber clustering
permutations bringing $F (S^{\mathrm{H}} S) F^{\mathrm{H}}$ into block-diagonal form
$\frac{1}{d} (I_n \otimes J_d)$.

## Main declarations

* `Matrix.onesMatrix`, `Matrix.onesCol`, `Matrix.onesMatrix_mul_onesMatrix`,
  `Matrix.onesCol_mul_transpose`, `Matrix.one_kronecker_onesMatrix_eq_mul_conjTranspose`,
  `Matrix.one_kronecker_onesCol_mul_diagonal`: all-ones matrix $J_d$, column vector $\mathbf{1}_d$,
  rank-one factorizations, and diagonal commutation.
* `Matrix.decimationEmbed1D`, `Matrix.decimation1D`, `Matrix.decimation2D`,
  `Matrix.decimation2DFlat`: 1D, Kronecker 2D, and flattened regular stride decimation matrices,
  row-orthonormality $S S^\top = I$ and $S S^{\mathrm{H}} = I$, zero-insertion Gram entries, and
  $d = 1$ identity specializations.
* `Matrix.aliasing1DEquiv`, `Matrix.unitaryDFT1D_mulVec_conjTranspose_decimation1D`,
  `Matrix.unitaryDFT1D_mulVec_decimation1D`, `Matrix.unitaryDFT1D_conj_decimation1D`: 1D quotient
  frequency equivalence, spectral replication/folding, and 1D DFT aliasing identity.
* `Matrix.unitaryDFT2D_conj_decimation2D`, `Matrix.unitaryDFT2D_mulVec_conjTranspose_decimation2D`,
  `Matrix.unitaryDFT2D_mulVec_decimation2D`,
  `Matrix.unitaryDFT2DFlat_mulVec_conjTranspose_decimation2DFlat`,
  `Matrix.unitaryDFT2DFlat_mulVec_decimation2DFlat`: 2D Kronecker and flattened DFT aliasing and
  spectral replication/folding.
* `Matrix.aliasingClusterEquiv`, `Matrix.aliasingClusterFlatEquiv`,
  `Matrix.aliasingClusterPermMat`, `Matrix.aliasingClusterPermMat_conj_unitaryDFT2DFlat_decimation`,
  `Matrix.unitaryDFT2DFlat_conj_decimation_eq_cluster`,
  `Matrix.aliasingClusterPermMat_conj_unitaryDFT2DFlat_decimation_factored`,
  `Matrix.aliasingClusterPermMat_mulVec_unitaryDFT2DFlat_upsample`,
  `Matrix.unitaryDFT2DFlat_mulVec_decimation2DFlat_cluster`,
  `Matrix.sum_norm_sq_aliasingClusterPermMat_mul_unitaryDFT2DFlat`,
  `Matrix.aliasingClusterPermMat_one_one`: clustering permutation $P$, block-diagonal aliasing
  identity, constant-block upsampled spectrum, and Parseval identity.
* `Matrix.exists_decimation1D_zero_stride_not_orthonormal`,
  `Matrix.exists_decimation1D_aliasing_coupling`,
  `Matrix.exists_aliasingCluster_nontrivial_block_diag`: sharpness and non-vacuity witnesses.
-/

public section

open scoped BigOperators Kronecker Matrix Real

namespace Matrix

private lemma val_finProdFinEquiv {m n : ℕ} (p : Fin m × Fin n) :
    (finProdFinEquiv p).val = p.2.val + n * p.1.val := rfl

private lemma val_finProdFinEquiv_symm_fst {m n : ℕ} (i : Fin (m * n)) :
    (finProdFinEquiv.symm i).1.val = i.val / n := rfl

private lemma mul_ite_zero_one {R : Type*} [MulZeroOneClass R] {p q r : Prop}
    [Decidable p] [Decidable q] [Decidable r] (h : (p ∧ q) ↔ r) :
    (if p then (1 : R) else 0) * (if q then 1 else 0) = if r then 1 else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq, ← h]

private lemma sqrt_mul_inv (a b : ℕ) :
    (Real.sqrt a : ℂ)⁻¹ * (Real.sqrt b : ℂ)⁻¹ = (Real.sqrt ((a * b : ℕ) : ℝ) : ℂ)⁻¹ := by
  rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg a), Complex.ofReal_mul, mul_inv]

private lemma reindex_mulVec_comp {α β γ δ R : Type*} [Fintype β] [Fintype δ]
    [NonUnitalNonAssocSemiring R] (e₁ : α ≃ γ) (e₂ : β ≃ δ) (M : Matrix α β R) (x : δ → R) :
    reindex e₁ e₂ M *ᵥ x = (M *ᵥ (x ∘ e₂)) ∘ e₁.symm := by
  ext i; simp only [mulVec, dotProduct, reindex_apply, submatrix_apply, Function.comp_apply]
  exact (e₂.sum_comp fun j ↦ M (e₁.symm i) (e₂.symm j) * x j).symm.trans
    (Finset.sum_congr rfl fun p _ ↦ by simp)

private lemma sum_univ_eq_single_of {ι M : Type*} [Fintype ι] [AddCommMonoid M]
    (a : ι) {f : ι → M} (h : ∀ b ≠ a, f b = 0) : ∑ b : ι, f b = f a :=
  Finset.sum_eq_single a (fun b _ hb ↦ h b hb) (fun ha ↦ absurd (Finset.mem_univ a) ha)

/-! ### All-Ones Matrices and Column Ones Vectors -/

section OnesMatrix

/-- Square $d \times d$ all-ones matrix $J_d$ with every entry equal to `1`. -/
def onesMatrix (d : ℕ) (R : Type*) [One R] : Matrix (Fin d) (Fin d) R := of fun _ _ ↦ 1

theorem onesMatrix_def (d : ℕ) (R : Type*) [One R] :
    onesMatrix d R = of fun _ _ ↦ (1 : R) := by rfl

@[simp, grind =] theorem onesMatrix_apply (d : ℕ) (R : Type*) [One R] (i j : Fin d) :
    onesMatrix d R i j = 1 := by rfl

/-- Symmetry of the all-ones matrix: $J_d^\top = J_d$. -/
@[simp] theorem onesMatrix_transpose (d : ℕ) (R : Type*) [One R] :
    (onesMatrix d R)ᵀ = onesMatrix d R := by ext i j; rfl

/-- Hermitian symmetry of the all-ones matrix: $J_d^{\mathrm{H}} = J_d$. -/
@[simp] theorem onesMatrix_conjTranspose (d : ℕ) (R : Type*) [NonAssocSemiring R] [StarRing R] :
    (onesMatrix d R)ᴴ = onesMatrix d R := by ext i j; simp [conjTranspose_apply]

/-- Squaring the all-ones matrix: $J_d J_d = d \cdot J_d$. -/
theorem onesMatrix_mul_onesMatrix (d : ℕ) (R : Type*) [NonAssocSemiring R] :
    onesMatrix d R * onesMatrix d R = (d : R) • onesMatrix d R := by
  ext i j; simp [Matrix.mul_apply]

/-- Matrix-vector multiplication by `onesMatrix d R` sums all coordinates. -/
theorem onesMatrix_mulVec {R : Type*} [NonAssocSemiring R] {d : ℕ} (x : Fin d → R) (i : Fin d) :
    (onesMatrix d R *ᵥ x) i = ∑ j : Fin d, x j := by simp [mulVec, dotProduct]

/-- Column $d \times 1$ vector of all ones $\mathbf{1}_d$. -/
def onesCol (d : ℕ) (R : Type*) [One R] : Matrix (Fin d) (Fin 1) R := of fun _ _ ↦ 1

theorem onesCol_def (d : ℕ) (R : Type*) [One R] : onesCol d R = of fun _ _ ↦ (1 : R) := by rfl

@[simp, grind =] theorem onesCol_apply (d : ℕ) (R : Type*) [One R] (i : Fin d) (j : Fin 1) :
    onesCol d R i j = 1 := by rfl

/-- Outer-product factorization $J_d = \mathbf{1}_d \mathbf{1}_d^\top$. -/
theorem onesCol_mul_transpose (d : ℕ) (R : Type*) [NonAssocSemiring R] :
    onesCol d R * (onesCol d R)ᵀ = onesMatrix d R := by ext i j; simp [Matrix.mul_apply]

/-- Hermitian outer-product factorization $J_d = \mathbf{1}_d \mathbf{1}_d^{\mathrm{H}}$. -/
theorem onesCol_mul_conjTranspose (d : ℕ) (R : Type*) [NonAssocSemiring R] [StarRing R] :
    onesCol d R * (onesCol d R)ᴴ = onesMatrix d R := by
  ext i j; simp [Matrix.mul_apply, conjTranspose_apply]

/-- Hermitian block rank-one factorization $I_n \otimes J_d = (I_n \otimes \mathbf{1}_d)(I_n \otimes
\mathbf{1}_d)^{\mathrm{H}}$. -/
theorem one_kronecker_onesMatrix_eq_mul_conjTranspose (n d : ℕ) (R : Type*)
    [CommSemiring R] [StarRing R] :
    (1 : Matrix (Fin n) (Fin n) R) ⊗ₖ onesMatrix d R =
      ((1 : Matrix (Fin n) (Fin n) R) ⊗ₖ onesCol d R) *
        ((1 : Matrix (Fin n) (Fin n) R) ⊗ₖ onesCol d R)ᴴ := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, Matrix.mul_one,
    onesCol_mul_conjTranspose]

/-- Kronecker block commutation with a diagonal matrix:
$(I_n \otimes \mathbf{1}_d) (\mathrm{diag}(\varphi) \otimes I_1) (I_n \otimes \mathbf{1}_d)^\top =
(\mathrm{diag}(\varphi) \otimes I_d)(I_n \otimes J_d)$. -/
theorem one_kronecker_onesCol_mul_diagonal {R : Type*} [CommSemiring R] {n d : ℕ} (φ : Fin n → R) :
    ((1 : Matrix (Fin n) (Fin n) R) ⊗ₖ onesCol d R) *
      (diagonal φ ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) R)) *
      ((1 : Matrix (Fin n) (Fin n) R) ⊗ₖ onesCol d R)ᵀ =
    (diagonal φ ⊗ₖ (1 : Matrix (Fin d) (Fin d) R)) *
      ((1 : Matrix (Fin n) (Fin n) R) ⊗ₖ onesMatrix d R) := by
  rw [← kroneckerMap_transpose, transpose_one, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, ← mul_kronecker_mul, Matrix.mul_one, onesCol_mul_transpose,
    ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

end OnesMatrix

/-! ### 1D Regular Stride Decimation -/

section Decimation1D

variable (d n : ℕ)

/-- Regular stride-$d$ sampling index embedding `i ↦ i * d` from `Fin n` into `Fin (n * d)`. -/
def decimationEmbed1D [NeZero d] (i : Fin n) : Fin (n * d) :=
  ⟨i.val * d, Nat.mul_lt_mul_of_pos_right i.isLt (NeZero.pos d)⟩

theorem decimationEmbed1D_def [NeZero d] (i : Fin n) :
    decimationEmbed1D d n i =
      ⟨i.val * d, Nat.mul_lt_mul_of_pos_right i.isLt (NeZero.pos d)⟩ := by rfl

@[simp, grind =] theorem val_decimationEmbed1D [NeZero d] (i : Fin n) :
    (decimationEmbed1D d n i).val = i.val * d := by rfl

/-- 1D regular stride-$d$ decimation matrix $S_{d, n} \in R^{n \times (n d)}$ selecting indices
$0, d, 2d, \dots, (n - 1) d$: entry $(i, j)$ is `1` if $j = i \cdot d$ and `0` otherwise. -/
def decimation1D (R : Type*) [Zero R] [One R] : Matrix (Fin n) (Fin (n * d)) R :=
  of fun i j ↦ if j.val = i.val * d then 1 else 0

theorem decimation1D_def (R : Type*) [Zero R] [One R] :
    decimation1D d n R = of fun i j ↦ if j.val = i.val * d then 1 else 0 := by rfl

@[simp, grind =] theorem decimation1D_apply (R : Type*) [Zero R] [One R]
    (i : Fin n) (j : Fin (n * d)) :
    decimation1D d n R i j = if j.val = i.val * d then 1 else 0 := by rfl

/-- Conjugate transpose of `decimation1D` equals its transpose. -/
@[simp] theorem decimation1D_conjTranspose (R : Type*) [NonAssocSemiring R] [StarRing R] :
    (decimation1D d n R)ᴴ = (decimation1D d n R)ᵀ := by
  ext j i; by_cases h : j.val = i.val * d <;> simp [conjTranspose_apply, h]

private lemma sum_decimation1D_col {M : Type*} [AddCommMonoid M] (j : Fin (n * d))
    (f : Fin n → M) (hf : ∀ i, j.val ≠ i.val * d → f i = 0) :
    ∑ i : Fin n, f i =
      if d ∣ j.val then f ⟨j.val / d, Nat.div_lt_of_lt_mul (mul_comm n d ▸ j.isLt)⟩ else 0 := by
  have hd : 0 < d := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 (Nat.mul_zero n ▸ j)
  by_cases hdvd : d ∣ j.val
  · set i₀ : Fin n := ⟨j.val / d, Nat.div_lt_of_lt_mul (mul_comm n d ▸ j.isLt)⟩
    simp only [hdvd, ↓reduceIte]
    exact sum_univ_eq_single_of i₀ fun i hi ↦ hf i fun h ↦
      hi (Fin.ext (Nat.eq_of_mul_eq_mul_right hd (h.symm.trans (Nat.div_mul_cancel hdvd).symm)))
  · simp only [hdvd, ↓reduceIte]
    exact Finset.sum_eq_zero fun i _ ↦ hf i fun h ↦ hdvd ⟨i.val, by rw [h, mul_comm]⟩

/-- Action of 1D stride-$d$ decimation on a vector: $(S x)_i = x_{i d}$. -/
theorem decimation1D_mulVec {R : Type*} [NonAssocSemiring R] [NeZero d]
    (x : Fin (n * d) → R) (i : Fin n) :
    (decimation1D d n R *ᵥ x) i = x (decimationEmbed1D d n i) := by
  rw [mulVec, dotProduct, sum_univ_eq_single_of (decimationEmbed1D d n i)]
  · simp
  · intro j hj; simp [show j.val ≠ i.val * d from fun h ↦ hj (Fin.ext h)]

/-- Action of 1D zero-insertion upsampling $S^\top$: places $y_{j/d}$ at multiples of $d$ and
`0` elsewhere. -/
theorem transpose_decimation1D_mulVec {R : Type*} [NonAssocSemiring R]
    (y : Fin n → R) (j : Fin (n * d)) :
    ((decimation1D d n R)ᵀ *ᵥ y) j =
      if d ∣ j.val then y ⟨j.val / d, Nat.div_lt_of_lt_mul (mul_comm n d ▸ j.isLt)⟩ else 0 := by
  rw [mulVec, dotProduct, sum_decimation1D_col d n j _ (fun i hi ↦ by simp [hi])]
  by_cases hdvd : d ∣ j.val
  · simp [hdvd, Nat.div_mul_cancel hdvd]
  · simp [hdvd]

/-- Row-orthonormality $S_{d, n} S_{d, n}^\top = I_n$ for positive stride $d$. -/
@[simp] theorem decimation1D_mul_transpose (R : Type*) [NonAssocSemiring R] [NeZero d] :
    decimation1D d n R * (decimation1D d n R)ᵀ = 1 := by
  ext i₁ i₂
  rw [Matrix.mul_apply, Matrix.one_apply, sum_univ_eq_single_of (decimationEmbed1D d n i₁)]
  · by_cases h : i₁ = i₂
    · subst h; simp
    · simp [h, show i₁.val * d ≠ i₂.val * d from fun heq ↦
        h (Fin.ext (Nat.eq_of_mul_eq_mul_right (NeZero.pos d) heq))]
  · intro j hj; simp [show j.val ≠ i₁.val * d from fun h ↦ hj (Fin.ext h)]

/-- Row-orthonormality $S_{d, n} S_{d, n}^{\mathrm{H}} = I_n$ for positive stride $d$. -/
theorem decimation1D_mul_conjTranspose (R : Type*) [NonAssocSemiring R] [StarRing R] [NeZero d] :
    decimation1D d n R * (decimation1D d n R)ᴴ = 1 := by
  rw [decimation1D_conjTranspose, decimation1D_mul_transpose]

/-- Explicit entries of the 1D zero-insertion Gram projection $S_{d, n}^\top S_{d, n}$. -/
theorem transpose_mul_decimation1D_apply (R : Type*) [NonAssocSemiring R] (j₁ j₂ : Fin (n * d)) :
    ((decimation1D d n R)ᵀ * decimation1D d n R) j₁ j₂ =
      if j₁ = j₂ ∧ d ∣ j₁.val then 1 else 0 := by
  rw [Matrix.mul_apply, sum_decimation1D_col d n j₁ _ (fun i hi ↦ by simp [hi])]
  by_cases hdvd : d ∣ j₁.val
  · simp only [hdvd, and_true, ↓reduceIte, transpose_apply, decimation1D_apply,
      Nat.div_mul_cancel hdvd, one_mul]
    exact if_congr ⟨fun h ↦ Fin.ext h.symm, fun h ↦ (congrArg Fin.val h).symm⟩ rfl rfl
  · simp [hdvd]

omit d in
/-- Non-decimated specialization ($d = 1$): `decimation1D 1 n R` is the identity up to
`finCongr (Nat.mul_one n).symm`. -/
theorem decimation1D_one (R : Type*) [Zero R] [One R] :
    decimation1D 1 n R = reindex (Equiv.refl (Fin n)) (finCongr (Nat.mul_one n).symm)
      (1 : Matrix (Fin n) (Fin n) R) := by
  ext i j; simp only [decimation1D_apply, Nat.mul_one, reindex_apply, submatrix_apply,
    Equiv.refl_symm, Equiv.refl_apply, Matrix.one_apply]
  exact if_congr ⟨fun h ↦ Fin.ext h.symm, fun h ↦ (congrArg Fin.val h).symm⟩ rfl rfl

end Decimation1D

/-! ### Separable 2D Regular Stride Decimation and Flattening -/

section Decimation2D

variable (dr nr dc nc : ℕ)

/-- Separable 2D regular stride decimation matrix $S = S_{d_r, n_r} \otimes S_{d_c, n_c}$. -/
def decimation2D (R : Type*) [Zero R] [One R] [Mul R] :
    Matrix (Fin nr × Fin nc) (Fin (nr * dr) × Fin (nc * dc)) R :=
  decimation1D dr nr R ⊗ₖ decimation1D dc nc R

theorem decimation2D_def (R : Type*) [Zero R] [One R] [Mul R] :
    decimation2D dr nr dc nc R = decimation1D dr nr R ⊗ₖ decimation1D dc nc R := by rfl

@[simp, grind =] theorem decimation2D_apply (R : Type*) [Zero R] [One R] [Mul R]
    (i : Fin nr × Fin nc) (j : Fin (nr * dr) × Fin (nc * dc)) :
    decimation2D dr nr dc nc R i j =
      decimation1D dr nr R i.1 j.1 * decimation1D dc nc R i.2 j.2 := by rfl

/-- Conjugate transpose of `decimation2D` equals its transpose. -/
@[simp] theorem decimation2D_conjTranspose (R : Type*) [NonAssocSemiring R] [StarRing R] :
    (decimation2D dr nr dc nc R)ᴴ = (decimation2D dr nr dc nc R)ᵀ := by
  ext j i; by_cases h1 : j.1.val = i.1.val * dr <;> by_cases h2 : j.2.val = i.2.val * dc <;>
    simp [conjTranspose_apply, h1, h2]

/-- Row-orthonormality $S S^\top = I$ for 2D separable stride decimation. -/
@[simp] theorem decimation2D_mul_transpose (R : Type*) [CommSemiring R] [NeZero dr] [NeZero dc] :
    decimation2D dr nr dc nc R * (decimation2D dr nr dc nc R)ᵀ = 1 := by
  rw [decimation2D_def, ← kroneckerMap_transpose, ← mul_kronecker_mul,
    decimation1D_mul_transpose, decimation1D_mul_transpose, one_kronecker_one]

/-- Row-orthonormality $S S^{\mathrm{H}} = I$ for 2D separable stride decimation. -/
theorem decimation2D_mul_conjTranspose (R : Type*) [CommSemiring R] [StarRing R]
    [NeZero dr] [NeZero dc] :
    decimation2D dr nr dc nc R * (decimation2D dr nr dc nc R)ᴴ = 1 := by
  rw [decimation2D_conjTranspose, decimation2D_mul_transpose]

omit dr dc in
/-- Non-decimated 2D specialization ($d_r = d_c = 1$). -/
theorem decimation2D_one_one (R : Type*) [MulZeroOneClass R] :
    decimation2D 1 nr 1 nc R = reindex (Equiv.refl (Fin nr × Fin nc))
      ((finCongr (Nat.mul_one nr).symm).prodCongr (finCongr (Nat.mul_one nc).symm))
      (1 : Matrix (Fin nr × Fin nc) (Fin nr × Fin nc) R) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [decimation2D_apply, decimation1D_apply, Nat.mul_one, reindex_apply, submatrix_apply,
    Equiv.refl_symm, Equiv.refl_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply,
    Matrix.one_apply]
  exact mul_ite_zero_one ⟨fun ⟨h1, h2⟩ ↦ Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm), fun h ↦
    ⟨(congrArg (Fin.val ∘ Prod.fst) h).symm, (congrArg (Fin.val ∘ Prod.snd) h).symm⟩⟩

/-- Row-major flattened 2D regular stride decimation matrix. -/
def decimation2DFlat (R : Type*) [Zero R] [One R] [Mul R] :
    Matrix (Fin (nr * nc)) (Fin ((nr * dr) * (nc * dc))) R :=
  reindex finProdFinEquiv finProdFinEquiv (decimation2D dr nr dc nc R)

theorem decimation2DFlat_def (R : Type*) [Zero R] [One R] [Mul R] :
    decimation2DFlat dr nr dc nc R =
      reindex finProdFinEquiv finProdFinEquiv (decimation2D dr nr dc nc R) := by rfl

@[simp, grind =] theorem decimation2DFlat_apply (R : Type*) [Zero R] [One R] [Mul R]
    (i : Fin (nr * nc)) (j : Fin ((nr * dr) * (nc * dc))) :
    decimation2DFlat dr nr dc nc R i j =
      decimation2D dr nr dc nc R (finProdFinEquiv.symm i) (finProdFinEquiv.symm j) := by rfl

/-- Conjugate transpose of `decimation2DFlat` equals its transpose. -/
@[simp] theorem decimation2DFlat_conjTranspose (R : Type*) [NonAssocSemiring R] [StarRing R] :
    (decimation2DFlat dr nr dc nc R)ᴴ = (decimation2DFlat dr nr dc nc R)ᵀ := by
  rw [decimation2DFlat_def, conjTranspose_reindex, transpose_reindex, decimation2D_conjTranspose]

/-- Intertwining between `decimation2DFlat` and `decimation2D` under row-major flattening. -/
theorem decimation2DFlat_mulVec {R : Type*} [Semiring R] (x : Fin ((nr * dr) * (nc * dc)) → R) :
    decimation2DFlat dr nr dc nc R *ᵥ x =
      (decimation2D dr nr dc nc R *ᵥ (x ∘ finProdFinEquiv)) ∘ finProdFinEquiv.symm :=
  reindex_mulVec_comp finProdFinEquiv finProdFinEquiv (decimation2D dr nr dc nc R) x

/-- Row-orthonormality $S S^\top = I_{n_r n_c}$ for `decimation2DFlat`. -/
@[simp] theorem decimation2DFlat_mul_transpose (R : Type*) [CommSemiring R]
    [NeZero dr] [NeZero dc] :
    decimation2DFlat dr nr dc nc R * (decimation2DFlat dr nr dc nc R)ᵀ = 1 := by
  rw [decimation2DFlat_def, transpose_reindex, reindex_apply, reindex_apply, submatrix_mul_equiv,
    decimation2D_mul_transpose, submatrix_one_equiv]

/-- Row-orthonormality $S S^{\mathrm{H}} = I_{n_r n_c}$ for `decimation2DFlat`. -/
theorem decimation2DFlat_mul_conjTranspose (R : Type*) [CommSemiring R] [StarRing R]
    [NeZero dr] [NeZero dc] :
    decimation2DFlat dr nr dc nc R * (decimation2DFlat dr nr dc nc R)ᴴ = 1 := by
  rw [decimation2DFlat_conjTranspose, decimation2DFlat_mul_transpose]

end Decimation2D

/-! ### 1D DFT Decimation–Aliasing, Replication, and Folding -/

section DFTAliasing1D

variable (d n : ℕ)

/-- Quotient-remainder frequency equivalence `Fin d × Fin n ≃ Fin (n * d)` decomposing
$k = q n + r$ into aliasing-block index $q \in \mathrm{Fin}\,d$ and base frequency
$r \in \mathrm{Fin}\,n$. -/
def aliasing1DEquiv : Fin d × Fin n ≃ Fin (n * d) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm d n))

theorem aliasing1DEquiv_def :
    aliasing1DEquiv d n = finProdFinEquiv.trans (finCongr (Nat.mul_comm d n)) := by rfl

@[simp, grind =] theorem val_aliasing1DEquiv (p : Fin d × Fin n) :
    (aliasing1DEquiv d n p).val = p.1.val * n + p.2.val := by
  simp only [aliasing1DEquiv_def, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
  rw [val_finProdFinEquiv, Nat.add_comm, Nat.mul_comm]

@[simp, grind =] theorem val_aliasing1DEquiv_symm_fst (k : Fin (n * d)) :
    ((aliasing1DEquiv d n).symm k).1.val = k.val / n := by simp [aliasing1DEquiv_def]

@[simp, grind =] theorem val_aliasing1DEquiv_symm_snd (k : Fin (n * d)) :
    ((aliasing1DEquiv d n).symm k).2.val = k.val % n := by simp [aliasing1DEquiv_def]

private lemma cexp_aliasing_cancel [NeZero d] [NeZero n] (q : Fin d) (r i : Fin n) :
    Complex.exp (-(2 * ↑Real.pi * Complex.I * ((q.val * n + r.val : ℕ) : ℂ) *
        ((i.val * d : ℕ) : ℂ) / ((n * d : ℕ) : ℂ))) =
      Complex.exp (-(2 * ↑Real.pi * Complex.I * (r.val : ℂ) * (i.val : ℂ) / (n : ℂ))) := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [show -(2 * ↑Real.pi * Complex.I * ((q.val * n + r.val : ℕ) : ℂ) *
        ((i.val * d : ℕ) : ℂ) / ((n * d : ℕ) : ℂ)) =
      (-(q.val * i.val : ℕ) : ℤ) * (2 * ↑Real.pi * Complex.I) +
        -(2 * ↑Real.pi * Complex.I * (r.val : ℂ) * (i.val : ℂ) / (n : ℂ)) by
    push_cast; field_simp [hd, hn]; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
    one_mul]

/-- Entrywise Fourier–upsampling identity:
$(F_{n d} S_{d, n}^{\mathrm{H}})_{q n + r, i} = d^{-1/2} (F_n)_{r, i}$. -/
theorem unitaryDFT1D_mul_conjTranspose_decimation1D_apply [NeZero d] [NeZero n]
    (q : Fin d) (r i : Fin n) :
    (unitaryDFT1D (n * d) * (decimation1D d n ℂ)ᴴ) (aliasing1DEquiv d n (q, r)) i =
      (Real.sqrt d : ℂ)⁻¹ * unitaryDFT1D n r i := by
  rw [Matrix.mul_apply, sum_univ_eq_single_of (decimationEmbed1D d n i)]
  · simp only [decimation1D_conjTranspose, transpose_apply, decimation1D_apply,
      val_decimationEmbed1D, ↓reduceIte, mul_one, unitaryDFT1D_apply, val_aliasing1DEquiv]
    rw [← sqrt_mul_inv n d, mul_comm (Real.sqrt n : ℂ)⁻¹, cexp_aliasing_cancel d n q r i,
      mul_assoc]
  · intro j hj; simp [show j.val ≠ i.val * d from fun h ↦ hj (Fin.ext h)]

private lemma unitaryDFT1D_mul_decimation1D_mul_conjTranspose_apply [NeZero d] [NeZero n]
    (r r' : Fin n) (q : Fin d) :
    (unitaryDFT1D n * decimation1D d n ℂ * (unitaryDFT1D (n * d))ᴴ) r
      (aliasing1DEquiv d n (q, r')) = if r = r' then (Real.sqrt d : ℂ)⁻¹ else 0 := by
  rw [show unitaryDFT1D n * decimation1D d n ℂ * (unitaryDFT1D (n * d))ᴴ =
      (unitaryDFT1D (n * d) * (decimation1D d n ℂ)ᴴ * (unitaryDFT1D n)ᴴ)ᴴ by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc],
    conjTranspose_apply, Matrix.mul_apply]
  have hsum : ∑ i : Fin n,
      (unitaryDFT1D (n * d) * (decimation1D d n ℂ)ᴴ) (aliasing1DEquiv d n (q, r')) i *
        (unitaryDFT1D n)ᴴ i r =
      (Real.sqrt d : ℂ)⁻¹ * (unitaryDFT1D n * (unitaryDFT1D n)ᴴ) r' r := by
    rw [Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [unitaryDFT1D_mul_conjTranspose_decimation1D_apply d n q r' i, mul_assoc]
  rw [hsum, unitaryDFT1D_mul_conjTranspose n, Matrix.one_apply]
  by_cases hrr : r' = r <;> [ (subst hrr; simp); simp [hrr, Ne.symm hrr] ]

/-- **1D Spectral Upsampling (Replication)**: zero-insertion upsampling replicates the 1D unitary
DFT across all $d$ aliasing blocks scaled by $d^{-1/2}$. -/
theorem unitaryDFT1D_mulVec_conjTranspose_decimation1D [NeZero d] [NeZero n]
    (y : Fin n → ℂ) (q : Fin d) (r : Fin n) :
    (unitaryDFT1D (n * d) *ᵥ ((decimation1D d n ℂ)ᴴ *ᵥ y)) (aliasing1DEquiv d n (q, r)) =
      (Real.sqrt d : ℂ)⁻¹ * (unitaryDFT1D n *ᵥ y) r := by
  rw [mulVec_mulVec, mulVec, dotProduct, mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [unitaryDFT1D_mul_conjTranspose_decimation1D_apply d n q r i, mul_assoc]

/-- **1D Spectral Decimation (Aliasing Fold)**: the 1D unitary DFT of a stride-$d$ decimated
signal is the $d^{-1/2}$-scaled sum of the $d$ aliased high-resolution DFT blocks. -/
theorem unitaryDFT1D_mulVec_decimation1D [NeZero d] [NeZero n]
    (x : Fin (n * d) → ℂ) (r : Fin n) :
    (unitaryDFT1D n *ᵥ (decimation1D d n ℂ *ᵥ x)) r =
      (Real.sqrt d : ℂ)⁻¹ *
        ∑ q : Fin d, (unitaryDFT1D (n * d) *ᵥ x) (aliasing1DEquiv d n (q, r)) := by
  have : NeZero (n * d) := ⟨Nat.mul_ne_zero (NeZero.ne n) (NeZero.ne d)⟩
  conv_lhs => rw [show x = (unitaryDFT1D (n * d))ᴴ *ᵥ (unitaryDFT1D (n * d) *ᵥ x) by
    rw [mulVec_mulVec, conjTranspose_mul_unitaryDFT1D, one_mulVec], mulVec_mulVec, mulVec_mulVec]
  rw [mulVec, dotProduct, ← (aliasing1DEquiv d n).sum_comp fun k ↦
    (unitaryDFT1D n * decimation1D d n ℂ * (unitaryDFT1D (n * d))ᴴ) r k *
      (unitaryDFT1D (n * d) *ᵥ x) k, Fintype.sum_prod_type]
  simp_rw [unitaryDFT1D_mul_decimation1D_mul_conjTranspose_apply, ite_mul, zero_mul]
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by simp

/-- **1D DFT Decimation–Aliasing Theorem**:
$F_{n d} (S_{d, n}^{\mathrm{H}} S_{d, n}) F_{n d}^{\mathrm{H}} = \frac{1}{d} (J_d \otimes I_n)$
in `aliasing1DEquiv d n` coordinates. -/
theorem unitaryDFT1D_conj_decimation1D [NeZero d] [NeZero n] :
    unitaryDFT1D (n * d) * ((decimation1D d n ℂ)ᴴ * decimation1D d n ℂ) *
        (unitaryDFT1D (n * d))ᴴ =
      (1 / (d : ℂ)) • reindex (aliasing1DEquiv d n) (aliasing1DEquiv d n)
        (onesMatrix d ℂ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  have hsq : ((Real.sqrt d : ℂ)⁻¹) * star ((Real.sqrt d : ℂ)⁻¹) = 1 / (d : ℂ) := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg d), Complex.ofReal_natCast, one_div]
  rw [show unitaryDFT1D (n * d) * ((decimation1D d n ℂ)ᴴ * decimation1D d n ℂ) *
      (unitaryDFT1D (n * d))ᴴ = (unitaryDFT1D (n * d) * (decimation1D d n ℂ)ᴴ) *
        (unitaryDFT1D (n * d) * (decimation1D d n ℂ)ᴴ)ᴴ by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]]
  ext k l; rcases (aliasing1DEquiv d n).surjective k with ⟨⟨qk, rk⟩, rfl⟩
  rcases (aliasing1DEquiv d n).surjective l with ⟨⟨ql, rl⟩, rfl⟩
  rw [Matrix.mul_apply, Matrix.smul_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, kroneckerMap_apply, onesMatrix_apply, one_mul, smul_eq_mul]
  have hterm : ∀ i : Fin n,
      (unitaryDFT1D (n * d) * (decimation1D d n ℂ)ᴴ) (aliasing1DEquiv d n (qk, rk)) i *
        (unitaryDFT1D (n * d) * (decimation1D d n ℂ)ᴴ)ᴴ i (aliasing1DEquiv d n (ql, rl)) =
      (1 / (d : ℂ)) * (unitaryDFT1D n rk i * (unitaryDFT1D n)ᴴ i rl) := fun i ↦ by
    rw [conjTranspose_apply, unitaryDFT1D_mul_conjTranspose_decimation1D_apply d n qk rk i,
      unitaryDFT1D_mul_conjTranspose_decimation1D_apply d n ql rl i, star_mul',
      conjTranspose_apply]
    linear_combination (unitaryDFT1D n rk i * star (unitaryDFT1D n rl i)) * hsq
  simp_rw [hterm, ← Finset.mul_sum]; rw [← Matrix.mul_apply, unitaryDFT1D_mul_conjTranspose n]

end DFTAliasing1D

/-! ### 2D DFT Decimation–Aliasing, Replication, and Folding -/

section DFTAliasing2D

variable (dr nr dc nc : ℕ)

private lemma reindex_kronecker_reindex {α₁ β₁ α₂ β₂ : Type*} {R : Type*} [Mul R]
    (e₁ : α₁ ≃ β₁) (e₂ : α₂ ≃ β₂) (A : Matrix α₁ α₁ R) (B : Matrix α₂ α₂ R) :
    reindex e₁ e₁ A ⊗ₖ reindex e₂ e₂ B = reindex (e₁.prodCongr e₂) (e₁.prodCongr e₂) (A ⊗ₖ B) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [reindex_apply, submatrix_apply, kroneckerMap_apply]

/-- **2D DFT Decimation–Aliasing Theorem**:
$F_{n_r d_r, n_c d_c} (S^{\mathrm{H}} S) F_{n_r d_r, n_c d_c}^{\mathrm{H}} =
\frac{1}{d_r d_c} (J_{d_r} \otimes I_{n_r}) \otimes (J_{d_c} \otimes I_{n_c})$. -/
theorem unitaryDFT2D_conj_decimation2D [NeZero dr] [NeZero nr] [NeZero dc] [NeZero nc] :
    unitaryDFT2D (nr * dr) (nc * dc) *
        ((decimation2D dr nr dc nc ℂ)ᴴ * decimation2D dr nr dc nc ℂ) *
        (unitaryDFT2D (nr * dr) (nc * dc))ᴴ =
      (1 / ((dr : ℂ) * (dc : ℂ))) •
        reindex ((aliasing1DEquiv dr nr).prodCongr (aliasing1DEquiv dc nc))
          ((aliasing1DEquiv dr nr).prodCongr (aliasing1DEquiv dc nc))
          ((onesMatrix dr ℂ ⊗ₖ (1 : Matrix (Fin nr) (Fin nr) ℂ)) ⊗ₖ
            (onesMatrix dc ℂ ⊗ₖ (1 : Matrix (Fin nc) (Fin nc) ℂ))) := by
  rw [unitaryDFT2D_def, decimation2D_def, conjTranspose_kronecker, conjTranspose_kronecker,
    ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    unitaryDFT1D_conj_decimation1D dr nr, unitaryDFT1D_conj_decimation1D dc nc,
    smul_kronecker, kronecker_smul, smul_smul, reindex_kronecker_reindex]
  congr 1; ring

/-- **2D Spectral Upsampling (Replication)**: zero-insertion upsampling replicates the 2D unitary
DFT across all $d_r \times d_c$ aliasing blocks scaled by $(d_r d_c)^{-1/2}$. -/
theorem unitaryDFT2D_mulVec_conjTranspose_decimation2D
    [NeZero dr] [NeZero nr] [NeZero dc] [NeZero nc]
    (y : Fin nr × Fin nc → ℂ) (qr : Fin dr) (qc : Fin dc) (rr : Fin nr) (rc : Fin nc) :
    (unitaryDFT2D (nr * dr) (nc * dc) *ᵥ ((decimation2D dr nr dc nc ℂ)ᴴ *ᵥ y))
        (aliasing1DEquiv dr nr (qr, rr), aliasing1DEquiv dc nc (qc, rc)) =
      (Real.sqrt ((dr * dc : ℕ) : ℝ) : ℂ)⁻¹ * (unitaryDFT2D nr nc *ᵥ y) (rr, rc) := by
  rw [mulVec_mulVec, mulVec, dotProduct, mulVec, dotProduct, Finset.mul_sum,
    unitaryDFT2D_def, decimation2D_def, conjTranspose_kronecker, ← mul_kronecker_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [kroneckerMap_apply, unitaryDFT1D_mul_conjTranspose_decimation1D_apply dr nr qr rr p.1,
    unitaryDFT1D_mul_conjTranspose_decimation1D_apply dc nc qc rc p.2, unitaryDFT2D_apply]
  linear_combination (unitaryDFT1D nr rr p.1 * unitaryDFT1D nc rc p.2 * y p) * sqrt_mul_inv dr dc

/-- **2D Spectral Decimation (Aliasing Fold)**: the 2D unitary DFT of a decimated array is the
$(d_r d_c)^{-1/2}$-scaled sum of the $d_r d_c$ aliased high-resolution DFT blocks. -/
theorem unitaryDFT2D_mulVec_decimation2D [NeZero dr] [NeZero nr] [NeZero dc] [NeZero nc]
    (x : Fin (nr * dr) × Fin (nc * dc) → ℂ) (rr : Fin nr) (rc : Fin nc) :
    (unitaryDFT2D nr nc *ᵥ (decimation2D dr nr dc nc ℂ *ᵥ x)) (rr, rc) =
      (Real.sqrt ((dr * dc : ℕ) : ℝ) : ℂ)⁻¹ *
        ∑ qr : Fin dr, ∑ qc : Fin dc,
          (unitaryDFT2D (nr * dr) (nc * dc) *ᵥ x)
            (aliasing1DEquiv dr nr (qr, rr), aliasing1DEquiv dc nc (qc, rc)) := by
  have : NeZero (nr * dr) := ⟨Nat.mul_ne_zero (NeZero.ne nr) (NeZero.ne dr)⟩
  have : NeZero (nc * dc) := ⟨Nat.mul_ne_zero (NeZero.ne nc) (NeZero.ne dc)⟩
  conv_lhs => rw [show x = (unitaryDFT2D (nr * dr) (nc * dc))ᴴ *ᵥ
      (unitaryDFT2D (nr * dr) (nc * dc) *ᵥ x) by
    rw [mulVec_mulVec, conjTranspose_mul_unitaryDFT2D, one_mulVec], mulVec_mulVec, mulVec_mulVec]
  set e := (aliasing1DEquiv dr nr).prodCongr (aliasing1DEquiv dc nc)
  rw [mulVec, dotProduct, ← e.sum_comp fun k ↦ (unitaryDFT2D nr nc * decimation2D dr nr dc nc ℂ *
      (unitaryDFT2D (nr * dr) (nc * dc))ᴴ) (rr, rc) k * (unitaryDFT2D (nr * dr) (nc * dc) *ᵥ x) k,
    show unitaryDFT2D nr nc * decimation2D dr nr dc nc ℂ * (unitaryDFT2D (nr * dr) (nc * dc))ᴴ =
      (unitaryDFT1D nr * decimation1D dr nr ℂ * (unitaryDFT1D (nr * dr))ᴴ) ⊗ₖ
        (unitaryDFT1D nc * decimation1D dc nc ℂ * (unitaryDFT1D (nc * dc))ᴴ) by
      rw [unitaryDFT2D_def, decimation2D_def, unitaryDFT2D_def, conjTranspose_kronecker,
        ← mul_kronecker_mul, ← mul_kronecker_mul], Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, e, Equiv.prodCongr_apply, Prod.map_apply, kroneckerMap_apply,
    unitaryDFT1D_mul_decimation1D_mul_conjTranspose_apply]
  rw [← sqrt_mul_inv dr dc, Finset.mul_sum]; refine Finset.sum_congr rfl fun qr _ ↦ ?_
  rw [sum_univ_eq_single_of rr (fun r' hr' ↦
    Finset.sum_eq_zero fun qc _ ↦ Finset.sum_eq_zero fun c' _ ↦ by simp [Ne.symm hr']),
    Finset.mul_sum]; refine Finset.sum_congr rfl fun qc _ ↦ ?_
  rw [sum_univ_eq_single_of rc (fun c' hc' ↦ by simp [Ne.symm hc'])]; simp only [↓reduceIte]

/-- **Flattened 2D Spectral Upsampling (Replication)** via `unitaryDFT2DFlat` and
`decimation2DFlat`. -/
theorem unitaryDFT2DFlat_mulVec_conjTranspose_decimation2DFlat
    [NeZero dr] [NeZero nr] [NeZero dc] [NeZero nc]
    (y : Fin (nr * nc) → ℂ) (qr : Fin dr) (qc : Fin dc) (rr : Fin nr) (rc : Fin nc) :
    (unitaryDFT2DFlat (nr * dr) (nc * dc) *ᵥ ((decimation2DFlat dr nr dc nc ℂ)ᴴ *ᵥ y))
        (finProdFinEquiv (aliasing1DEquiv dr nr (qr, rr), aliasing1DEquiv dc nc (qc, rc))) =
      (Real.sqrt ((dr * dc : ℕ) : ℝ) : ℂ)⁻¹ *
        (unitaryDFT2DFlat nr nc *ᵥ y) (finProdFinEquiv (rr, rc)) := by
  have hup : (decimation2DFlat dr nr dc nc ℂ)ᴴ *ᵥ y =
      ((decimation2D dr nr dc nc ℂ)ᴴ *ᵥ (y ∘ finProdFinEquiv)) ∘ finProdFinEquiv.symm := by
    rw [decimation2DFlat_def, conjTranspose_reindex]
    exact reindex_mulVec_comp finProdFinEquiv finProdFinEquiv (decimation2D dr nr dc nc ℂ)ᴴ y
  rw [hup, unitaryDFT2DFlat_mulVec, unitaryDFT2DFlat_mulVec]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rw [show (((decimation2D dr nr dc nc ℂ)ᴴ *ᵥ (y ∘ finProdFinEquiv)) ∘ finProdFinEquiv.symm) ∘
      finProdFinEquiv = (decimation2D dr nr dc nc ℂ)ᴴ *ᵥ (y ∘ finProdFinEquiv) by ext p; simp]
  exact unitaryDFT2D_mulVec_conjTranspose_decimation2D dr nr dc nc (y ∘ finProdFinEquiv) qr qc rr rc

/-- **Flattened 2D Spectral Decimation (Aliasing Fold)** via `unitaryDFT2DFlat` and
`decimation2DFlat`. -/
theorem unitaryDFT2DFlat_mulVec_decimation2DFlat [NeZero dr] [NeZero nr] [NeZero dc] [NeZero nc]
    (x : Fin ((nr * dr) * (nc * dc)) → ℂ) (rr : Fin nr) (rc : Fin nc) :
    (unitaryDFT2DFlat nr nc *ᵥ (decimation2DFlat dr nr dc nc ℂ *ᵥ x))
        (finProdFinEquiv (rr, rc)) =
      (Real.sqrt ((dr * dc : ℕ) : ℝ) : ℂ)⁻¹ *
        ∑ qr : Fin dr, ∑ qc : Fin dc,
          (unitaryDFT2DFlat (nr * dr) (nc * dc) *ᵥ x)
            (finProdFinEquiv (aliasing1DEquiv dr nr (qr, rr), aliasing1DEquiv dc nc (qc, rc))) := by
  rw [decimation2DFlat_mulVec, unitaryDFT2DFlat_mulVec]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rw [show ((decimation2D dr nr dc nc ℂ *ᵥ (x ∘ finProdFinEquiv)) ∘ finProdFinEquiv.symm) ∘
      finProdFinEquiv = decimation2D dr nr dc nc ℂ *ᵥ (x ∘ finProdFinEquiv) by ext p; simp,
    unitaryDFT2D_mulVec_decimation2D dr nr dc nc (x ∘ finProdFinEquiv) rr rc]
  congr 1; exact Finset.sum_congr rfl fun qr _ ↦ Finset.sum_congr rfl fun qc _ ↦ by
    rw [unitaryDFT2DFlat_mulVec]; simp

end DFTAliasing2D

/-! ### Aliasing-Fiber Clustering Permutation and Block-Diagonal Aliasing Identity -/

section AliasingCluster

variable (dr nr dc nc : ℕ)

/-- Separable 2D aliasing-fiber clustering equivalence mapping `((r, c), (qr, qc))` to the
high-resolution 2D frequency `(qr * nr + r, qc * nc + c)`. -/
def aliasingClusterEquiv :
    (Fin nr × Fin nc) × (Fin dr × Fin dc) ≃ Fin (nr * dr) × Fin (nc * dc) where
  toFun p := (aliasing1DEquiv dr nr (p.2.1, p.1.1), aliasing1DEquiv dc nc (p.2.2, p.1.2))
  invFun k :=
    ((((aliasing1DEquiv dr nr).symm k.1).2, ((aliasing1DEquiv dc nc).symm k.2).2),
      (((aliasing1DEquiv dr nr).symm k.1).1, ((aliasing1DEquiv dc nc).symm k.2).1))
  left_inv p := by rcases p with ⟨⟨r, c⟩, ⟨qr, qc⟩⟩; simp
  right_inv k := by rcases k with ⟨kr, kc⟩; simp

theorem aliasingClusterEquiv_def (p : (Fin nr × Fin nc) × (Fin dr × Fin dc)) :
    aliasingClusterEquiv dr nr dc nc p =
      (aliasing1DEquiv dr nr (p.2.1, p.1.1), aliasing1DEquiv dc nc (p.2.2, p.1.2)) := by rfl

@[simp, grind =] theorem aliasingClusterEquiv_apply (r : Fin nr) (c : Fin nc)
    (qr : Fin dr) (qc : Fin dc) :
    aliasingClusterEquiv dr nr dc nc ((r, c), (qr, qc)) =
      (aliasing1DEquiv dr nr (qr, r), aliasing1DEquiv dc nc (qc, c)) := by rfl

@[simp, grind =] theorem aliasingClusterEquiv_symm_apply
    (kr : Fin (nr * dr)) (kc : Fin (nc * dc)) :
    (aliasingClusterEquiv dr nr dc nc).symm (kr, kc) =
      ((((aliasing1DEquiv dr nr).symm kr).2, ((aliasing1DEquiv dc nc).symm kc).2),
        (((aliasing1DEquiv dr nr).symm kr).1, ((aliasing1DEquiv dc nc).symm kc).1)) := by rfl

/-- Flattened aliasing-fiber clustering bijection grouping each of the $n_r n_c$ low-resolution
base frequencies into a contiguous block of $d = d_r d_c$ aliased high-resolution frequencies. -/
def aliasingClusterFlatEquiv : Fin ((nr * nc) * (dr * dc)) ≃ Fin ((nr * dr) * (nc * dc)) :=
  finProdFinEquiv.symm.trans
    (((finProdFinEquiv.symm).prodCongr (finProdFinEquiv.symm)).trans
      ((aliasingClusterEquiv dr nr dc nc).trans finProdFinEquiv))

theorem aliasingClusterFlatEquiv_def :
    aliasingClusterFlatEquiv dr nr dc nc = finProdFinEquiv.symm.trans
      (((finProdFinEquiv.symm).prodCongr (finProdFinEquiv.symm)).trans
        ((aliasingClusterEquiv dr nr dc nc).trans finProdFinEquiv)) := by rfl

/-- Evaluating `aliasingClusterFlatEquiv` on a flattened base-and-fiber pair. -/
theorem aliasingClusterFlatEquiv_finProdFinEquiv
    (r : Fin nr) (c : Fin nc) (qr : Fin dr) (qc : Fin dc) :
    aliasingClusterFlatEquiv dr nr dc nc
        (finProdFinEquiv (finProdFinEquiv (r, c), finProdFinEquiv (qr, qc))) =
      finProdFinEquiv (aliasing1DEquiv dr nr (qr, r), aliasing1DEquiv dc nc (qc, c)) := by
  simp [aliasingClusterFlatEquiv_def]

/-- Aliasing-fiber clustering permutation matrix $P$ with $(P v)_i = v(e(i))$ where
$e = \mathrm{aliasingClusterFlatEquiv}$. -/
def aliasingClusterPermMat (R : Type*) [Zero R] [One R] :
    Matrix (Fin ((nr * nc) * (dr * dc))) (Fin ((nr * dr) * (nc * dc))) R :=
  of fun i j ↦ if j = aliasingClusterFlatEquiv dr nr dc nc i then 1 else 0

theorem aliasingClusterPermMat_def (R : Type*) [Zero R] [One R] :
    aliasingClusterPermMat dr nr dc nc R =
      of fun i j ↦ if j = aliasingClusterFlatEquiv dr nr dc nc i then 1 else 0 := by rfl

@[simp, grind =] theorem aliasingClusterPermMat_apply (R : Type*) [Zero R] [One R]
    (i : Fin ((nr * nc) * (dr * dc))) (j : Fin ((nr * dr) * (nc * dc))) :
    aliasingClusterPermMat dr nr dc nc R i j =
      if j = aliasingClusterFlatEquiv dr nr dc nc i then 1 else 0 := by rfl

/-- Conjugate transpose of `aliasingClusterPermMat` equals its transpose. -/
@[simp] theorem aliasingClusterPermMat_conjTranspose (R : Type*)
    [NonAssocSemiring R] [StarRing R] :
    (aliasingClusterPermMat dr nr dc nc R)ᴴ = (aliasingClusterPermMat dr nr dc nc R)ᵀ := by
  ext j i; by_cases h : j = aliasingClusterFlatEquiv dr nr dc nc i <;>
    simp [conjTranspose_apply, h]

/-- Action of `aliasingClusterPermMat` on a vector: $(P v)_i = v(e(i))$. -/
theorem aliasingClusterPermMat_mulVec {R : Type*} [NonAssocSemiring R]
    (v : Fin ((nr * dr) * (nc * dc)) → R) (i : Fin ((nr * nc) * (dr * dc))) :
    (aliasingClusterPermMat dr nr dc nc R *ᵥ v) i =
      v (aliasingClusterFlatEquiv dr nr dc nc i) := by
  simp only [mulVec, dotProduct, aliasingClusterPermMat_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Action of `aliasingClusterPermMat` transpose on a vector: $(P^\top w)_j = w(e^{-1}(j))$. -/
theorem transpose_aliasingClusterPermMat_mulVec {R : Type*} [NonAssocSemiring R]
    (w : Fin ((nr * nc) * (dr * dc)) → R) (j : Fin ((nr * dr) * (nc * dc))) :
    ((aliasingClusterPermMat dr nr dc nc R)ᵀ *ᵥ w) j =
      w ((aliasingClusterFlatEquiv dr nr dc nc).symm j) := by
  rw [mulVec, dotProduct, sum_univ_eq_single_of ((aliasingClusterFlatEquiv dr nr dc nc).symm j)]
  · simp
  · intro i hi; simp [show j ≠ aliasingClusterFlatEquiv dr nr dc nc i from
      fun h ↦ hi (by rw [h, Equiv.symm_apply_apply])]

/-- Row-orthogonality $P P^\top = I$. -/
@[simp] theorem aliasingClusterPermMat_mul_transpose (R : Type*) [NonAssocSemiring R] :
    aliasingClusterPermMat dr nr dc nc R * (aliasingClusterPermMat dr nr dc nc R)ᵀ = 1 := by
  ext i₁ i₂
  simp only [Matrix.mul_apply, aliasingClusterPermMat_apply, transpose_apply, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.one_apply,
    (aliasingClusterFlatEquiv dr nr dc nc).injective.eq_iff]

/-- Column-orthogonality $P^\top P = I$. -/
@[simp] theorem transpose_mul_aliasingClusterPermMat (R : Type*) [NonAssocSemiring R] :
    (aliasingClusterPermMat dr nr dc nc R)ᵀ * aliasingClusterPermMat dr nr dc nc R = 1 := by
  ext j₁ j₂
  rw [Matrix.mul_apply, Matrix.one_apply,
    sum_univ_eq_single_of ((aliasingClusterFlatEquiv dr nr dc nc).symm j₁)]
  · by_cases h : j₁ = j₂ <;> simp [h, eq_comm]
  · intro i hi; simp [show j₁ ≠ aliasingClusterFlatEquiv dr nr dc nc i from
      fun h ↦ hi (by rw [h, Equiv.symm_apply_apply])]

/-- Row-unitarity $P P^{\mathrm{H}} = I$. -/
theorem aliasingClusterPermMat_mul_conjTranspose (R : Type*) [NonAssocSemiring R] [StarRing R] :
    aliasingClusterPermMat dr nr dc nc R * (aliasingClusterPermMat dr nr dc nc R)ᴴ = 1 := by
  rw [aliasingClusterPermMat_conjTranspose, aliasingClusterPermMat_mul_transpose]

/-- Column-unitarity $P^{\mathrm{H}} P = I$. -/
theorem conjTranspose_mul_aliasingClusterPermMat (R : Type*) [NonAssocSemiring R] [StarRing R] :
    (aliasingClusterPermMat dr nr dc nc R)ᴴ * aliasingClusterPermMat dr nr dc nc R = 1 := by
  rw [aliasingClusterPermMat_conjTranspose, transpose_mul_aliasingClusterPermMat]

/-- Conjugating any matrix by `aliasingClusterPermMat` reindexes along `e.symm`. -/
theorem aliasingClusterPermMat_conj {R : Type*} [NonAssocSemiring R]
    (M : Matrix (Fin ((nr * dr) * (nc * dc))) (Fin ((nr * dr) * (nc * dc))) R) :
    aliasingClusterPermMat dr nr dc nc R * M * (aliasingClusterPermMat dr nr dc nc R)ᵀ =
      reindex (aliasingClusterFlatEquiv dr nr dc nc).symm
        (aliasingClusterFlatEquiv dr nr dc nc).symm M := by
  ext i₁ i₂
  simp only [Matrix.mul_apply, aliasingClusterPermMat_apply, transpose_apply, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    reindex_apply, submatrix_apply, Equiv.symm_symm]

/-- **Block-Diagonal Clustered Aliasing Identity**:
$P (F (S^{\mathrm{H}} S) F^{\mathrm{H}}) P^\top = \frac{1}{d_r d_c} (I_{n_r n_c} \otimes
J_{d_r d_c})$ in row-major flattened coordinates. -/
theorem aliasingClusterPermMat_conj_unitaryDFT2DFlat_decimation
    [NeZero dr] [NeZero nr] [NeZero dc] [NeZero nc] :
    aliasingClusterPermMat dr nr dc nc ℂ *
        (unitaryDFT2DFlat (nr * dr) (nc * dc) *
          ((decimation2DFlat dr nr dc nc ℂ)ᴴ * decimation2DFlat dr nr dc nc ℂ) *
          (unitaryDFT2DFlat (nr * dr) (nc * dc))ᴴ) *
        (aliasingClusterPermMat dr nr dc nc ℂ)ᵀ =
      (1 / ((dr * dc : ℕ) : ℂ)) • reindex finProdFinEquiv finProdFinEquiv
        ((1 : Matrix (Fin (nr * nc)) (Fin (nr * nc)) ℂ) ⊗ₖ onesMatrix (dr * dc) ℂ) := by
  rw [aliasingClusterPermMat_conj,
    show unitaryDFT2DFlat (nr * dr) (nc * dc) *
        ((decimation2DFlat dr nr dc nc ℂ)ᴴ * decimation2DFlat dr nr dc nc ℂ) *
        (unitaryDFT2DFlat (nr * dr) (nc * dc))ᴴ =
      reindex finProdFinEquiv finProdFinEquiv (unitaryDFT2D (nr * dr) (nc * dc) *
        ((decimation2D dr nr dc nc ℂ)ᴴ * decimation2D dr nr dc nc ℂ) *
        (unitaryDFT2D (nr * dr) (nc * dc))ᴴ) by
      rw [unitaryDFT2DFlat_def, decimation2DFlat_def, conjTranspose_reindex, conjTranspose_reindex,
        reindex_apply, reindex_apply, reindex_apply, reindex_apply, reindex_apply,
        submatrix_mul_equiv, submatrix_mul_equiv, submatrix_mul_equiv],
    unitaryDFT2D_conj_decimation2D dr nr dc nc]
  ext i₁ i₂
  rcases finProdFinEquiv.surjective i₁ with ⟨⟨b₁, q₁⟩, rfl⟩
  rcases finProdFinEquiv.surjective i₂ with ⟨⟨b₂, q₂⟩, rfl⟩
  rcases finProdFinEquiv.surjective b₁ with ⟨⟨r₁, c₁⟩, rfl⟩
  rcases finProdFinEquiv.surjective b₂ with ⟨⟨r₂, c₂⟩, rfl⟩
  rcases finProdFinEquiv.surjective q₁ with ⟨⟨qr₁, qc₁⟩, rfl⟩
  rcases finProdFinEquiv.surjective q₂ with ⟨⟨qr₂, qc₂⟩, rfl⟩
  simp only [reindex_apply, submatrix_apply, Equiv.symm_symm,
    aliasingClusterFlatEquiv_finProdFinEquiv, Equiv.symm_apply_apply, Matrix.smul_apply,
    smul_eq_mul, Nat.cast_mul, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply,
    kroneckerMap_apply, onesMatrix_apply, one_mul, mul_one, Matrix.one_apply]
  exact congrArg _ (mul_ite_zero_one ⟨fun ⟨hr, hc⟩ ↦ congrArg finProdFinEquiv (Prod.ext hr hc),
    fun h ↦ Prod.mk.inj (finProdFinEquiv.injective h)⟩)

/-- Unclustered inverse form:
$F (S^{\mathrm{H}} S) F^{\mathrm{H}} = \frac{1}{d_r d_c} P^\top (I_{n_r n_c} \otimes J_{d_r d_c})
P$. -/
theorem unitaryDFT2DFlat_conj_decimation_eq_cluster
    [NeZero dr] [NeZero nr] [NeZero dc] [NeZero nc] :
    unitaryDFT2DFlat (nr * dr) (nc * dc) *
        ((decimation2DFlat dr nr dc nc ℂ)ᴴ * decimation2DFlat dr nr dc nc ℂ) *
        (unitaryDFT2DFlat (nr * dr) (nc * dc))ᴴ =
      (1 / ((dr * dc : ℕ) : ℂ)) • ((aliasingClusterPermMat dr nr dc nc ℂ)ᵀ *
          reindex finProdFinEquiv finProdFinEquiv
            ((1 : Matrix (Fin (nr * nc)) (Fin (nr * nc)) ℂ) ⊗ₖ onesMatrix (dr * dc) ℂ) *
          aliasingClusterPermMat dr nr dc nc ℂ) := by
  set P := aliasingClusterPermMat dr nr dc nc ℂ
  set M := unitaryDFT2DFlat (nr * dr) (nc * dc) *
    ((decimation2DFlat dr nr dc nc ℂ)ᴴ * decimation2DFlat dr nr dc nc ℂ) *
    (unitaryDFT2DFlat (nr * dr) (nc * dc))ᴴ
  calc M = (Pᵀ * P) * M * (Pᵀ * P) := by
        rw [transpose_mul_aliasingClusterPermMat, Matrix.one_mul, Matrix.mul_one]
    _ = Pᵀ * (P * M * Pᵀ) * P := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [aliasingClusterPermMat_conj_unitaryDFT2DFlat_decimation,
        Matrix.mul_smul, Matrix.smul_mul]

/-- Factored Kronecker block form:
$P (F (S^{\mathrm{H}} S) F^{\mathrm{H}}) P^\top = \frac{1}{d_r d_c}
(I_n \otimes \mathbf{1}_d)(I_n \otimes \mathbf{1}_d)^{\mathrm{H}}$ (flattened). -/
theorem aliasingClusterPermMat_conj_unitaryDFT2DFlat_decimation_factored
    [NeZero dr] [NeZero nr] [NeZero dc] [NeZero nc] :
    aliasingClusterPermMat dr nr dc nc ℂ *
        (unitaryDFT2DFlat (nr * dr) (nc * dc) *
          ((decimation2DFlat dr nr dc nc ℂ)ᴴ * decimation2DFlat dr nr dc nc ℂ) *
          (unitaryDFT2DFlat (nr * dr) (nc * dc))ᴴ) *
        (aliasingClusterPermMat dr nr dc nc ℂ)ᵀ =
      (1 / ((dr * dc : ℕ) : ℂ)) • reindex finProdFinEquiv finProdFinEquiv
        (((1 : Matrix (Fin (nr * nc)) (Fin (nr * nc)) ℂ) ⊗ₖ onesCol (dr * dc) ℂ) *
          ((1 : Matrix (Fin (nr * nc)) (Fin (nr * nc)) ℂ) ⊗ₖ onesCol (dr * dc) ℂ)ᴴ) := by
  rw [← one_kronecker_onesMatrix_eq_mul_conjTranspose,
    aliasingClusterPermMat_conj_unitaryDFT2DFlat_decimation]

/-- Clustered spectrum of an upsampled signal is constant across each contiguous $d$-block. -/
theorem aliasingClusterPermMat_mulVec_unitaryDFT2DFlat_upsample
    [NeZero dr] [NeZero nr] [NeZero dc] [NeZero nc]
    (y : Fin (nr * nc) → ℂ) (idx : Fin ((nr * nc) * (dr * dc))) :
    (aliasingClusterPermMat dr nr dc nc ℂ *ᵥ
      (unitaryDFT2DFlat (nr * dr) (nc * dc) *ᵥ ((decimation2DFlat dr nr dc nc ℂ)ᴴ *ᵥ y))) idx =
      (Real.sqrt ((dr * dc : ℕ) : ℝ) : ℂ)⁻¹ * (unitaryDFT2DFlat nr nc *ᵥ y) idx.divNat := by
  rw [aliasingClusterPermMat_mulVec]
  rcases finProdFinEquiv.surjective idx with ⟨⟨b, q⟩, rfl⟩
  rcases finProdFinEquiv.surjective b with ⟨⟨rr, rc⟩, rfl⟩
  rcases finProdFinEquiv.surjective q with ⟨⟨qr, qc⟩, rfl⟩
  have hdiv : (finProdFinEquiv (finProdFinEquiv (rr, rc), finProdFinEquiv (qr, qc))).divNat =
      finProdFinEquiv (rr, rc) := congrArg Prod.fst (finProdFinEquiv.symm_apply_apply _)
  rw [aliasingClusterFlatEquiv_finProdFinEquiv, hdiv]
  exact unitaryDFT2DFlat_mulVec_conjTranspose_decimation2DFlat dr nr dc nc y qr qc rr rc

/-- Flattened 2D spectral decimation as summing each contiguous aliasing block of $P F x$. -/
theorem unitaryDFT2DFlat_mulVec_decimation2DFlat_cluster
    [NeZero dr] [NeZero nr] [NeZero dc] [NeZero nc]
    (x : Fin ((nr * dr) * (nc * dc)) → ℂ) (b : Fin (nr * nc)) :
    (unitaryDFT2DFlat nr nc *ᵥ (decimation2DFlat dr nr dc nc ℂ *ᵥ x)) b =
      (Real.sqrt ((dr * dc : ℕ) : ℝ) : ℂ)⁻¹ *
        ∑ q : Fin (dr * dc), (aliasingClusterPermMat dr nr dc nc ℂ *ᵥ
          (unitaryDFT2DFlat (nr * dr) (nc * dc) *ᵥ x)) (finProdFinEquiv (b, q)) := by
  rcases finProdFinEquiv.surjective b with ⟨⟨rr, rc⟩, rfl⟩
  rw [unitaryDFT2DFlat_mulVec_decimation2DFlat dr nr dc nc x rr rc]; congr 1
  rw [← (finProdFinEquiv (m := dr) (n := dc)).sum_comp fun q ↦
    (aliasingClusterPermMat dr nr dc nc ℂ *ᵥ (unitaryDFT2DFlat (nr * dr) (nc * dc) *ᵥ x))
      (finProdFinEquiv (finProdFinEquiv (rr, rc), q)), Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun qr _ ↦ Finset.sum_congr rfl fun qc _ ↦ by
    rw [aliasingClusterPermMat_mulVec, aliasingClusterFlatEquiv_finProdFinEquiv]

/-- Parseval identity for the aliasing-clustered 2D unitary DFT $P F$. -/
theorem sum_norm_sq_aliasingClusterPermMat_mul_unitaryDFT2DFlat
    [NeZero dr] [NeZero nr] [NeZero dc] [NeZero nc] (x : Fin ((nr * dr) * (nc * dc)) → ℂ) :
    ∑ i : Fin ((nr * nc) * (dr * dc)),
        ‖((aliasingClusterPermMat dr nr dc nc ℂ * unitaryDFT2DFlat (nr * dr) (nc * dc)) *ᵥ x) i‖
          ^ 2 =
      ∑ j : Fin ((nr * dr) * (nc * dc)), ‖x j‖ ^ 2 := by
  have : NeZero (nr * dr) := ⟨Nat.mul_ne_zero (NeZero.ne nr) (NeZero.ne dr)⟩
  have : NeZero (nc * dc) := ⟨Nat.mul_ne_zero (NeZero.ne nc) (NeZero.ne dc)⟩
  rw [← sum_norm_sq_unitaryDFT2DFlat_mulVec (nr * dr) (nc * dc) x,
    ← (aliasingClusterFlatEquiv dr nr dc nc).sum_comp fun j ↦
      ‖(unitaryDFT2DFlat (nr * dr) (nc * dc) *ᵥ x) j‖ ^ 2]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← mulVec_mulVec, aliasingClusterPermMat_mulVec]

omit dr dc in
/-- Non-decimated specialization ($d_r = d_c = 1$): `aliasingClusterPermMat` is the identity up to
column reindexing along `finCongr`. -/
theorem aliasingClusterPermMat_one_one (R : Type*) [Zero R] [One R] :
    aliasingClusterPermMat 1 nr 1 nc R = reindex (Equiv.refl (Fin ((nr * nc) * (1 * 1))))
      (finCongr (by ring : (nr * nc) * (1 * 1) = (nr * 1) * (nc * 1)))
      (1 : Matrix (Fin ((nr * nc) * (1 * 1))) (Fin ((nr * nc) * (1 * 1))) R) := by
  ext i j; simp only [aliasingClusterPermMat_apply, reindex_apply, submatrix_apply,
    Equiv.refl_symm, Equiv.refl_apply, Matrix.one_apply]
  have hval : (aliasingClusterFlatEquiv 1 nr 1 nc i).val = i.val := by
    rcases finProdFinEquiv.surjective i with ⟨⟨b, q⟩, rfl⟩
    rcases finProdFinEquiv.surjective b with ⟨⟨r, c⟩, rfl⟩
    rcases finProdFinEquiv.surjective q with ⟨⟨qr, qc⟩, rfl⟩
    fin_cases qr; fin_cases qc
    rw [aliasingClusterFlatEquiv_finProdFinEquiv, val_finProdFinEquiv, val_finProdFinEquiv,
      val_finProdFinEquiv, val_finProdFinEquiv, val_aliasing1DEquiv, val_aliasing1DEquiv]; simp
  refine if_congr ?_ rfl rfl
  rw [Fin.ext_iff, Fin.ext_iff, hval]; simp only [finCongr_symm, finCongr_apply, Fin.val_cast]
  exact eq_comm

end AliasingCluster

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Sharpness witness for `[NeZero d]` in `decimation1D_mul_transpose`: when $d = 0$ and $n = 1$,
$S_{0, 1} S_{0, 1}^\top = 0 \neq I_1$. -/
theorem exists_decimation1D_zero_stride_not_orthonormal :
    decimation1D 0 1 ℝ * (decimation1D 0 1 ℝ)ᵀ ≠ 1 := by
  intro h; have h00 := congrFun (congrFun h 0) 0; simp [Matrix.mul_apply] at h00

/-- Positive 1D aliasing witness ($d = 2, n = 2$): $S_{2, 2}$ is row-orthonormal, not
column-orthonormal, and $F_4 (S^{\mathrm{H}} S) F_4^{\mathrm{H}}$ has entry $(0, 2) = 1 / 2$. -/
theorem exists_decimation1D_aliasing_coupling :
    decimation1D 2 2 ℂ * (decimation1D 2 2 ℂ)ᴴ = 1 ∧
      (decimation1D 2 2 ℂ)ᴴ * decimation1D 2 2 ℂ ≠ 1 ∧
      (unitaryDFT1D (2 * 2) * ((decimation1D 2 2 ℂ)ᴴ * decimation1D 2 2 ℂ) *
        (unitaryDFT1D (2 * 2))ᴴ) ⟨0, by omega⟩ ⟨2, by omega⟩ = 1 / 2 := by
  refine ⟨decimation1D_mul_conjTranspose 2 2 ℂ, ?_, ?_⟩
  · intro h; have h11 := congrFun (congrFun h ⟨1, by omega⟩) ⟨1, by omega⟩
    rw [decimation1D_conjTranspose, transpose_mul_decimation1D_apply] at h11; norm_num at h11
  · have hmod : ((aliasing1DEquiv 2 2).symm ⟨0, by omega⟩).2 =
        ((aliasing1DEquiv 2 2).symm ⟨2, by omega⟩).2 := by
      apply Fin.ext; rw [val_aliasing1DEquiv_symm_snd, val_aliasing1DEquiv_symm_snd]; rfl
    rw [unitaryDFT1D_conj_decimation1D 2 2]
    simp only [Matrix.smul_apply, reindex_apply, submatrix_apply, kroneckerMap_apply,
      onesMatrix_apply, one_mul, Matrix.one_apply, smul_eq_mul, hmod, ↓reduceIte]; norm_num

private lemma aliasingClusterFlatEquiv_2212_eval (r c qr : Fin 2) (qc : Fin 1) (k v : ℕ)
    (hk : k < (2 * 2) * (2 * 1)) (hv : v < (2 * 2) * (2 * 1))
    (h1 : k = qc.val + 1 * qr.val + (2 * 1) * (c.val + 2 * r.val))
    (h2 : v = (qc.val * 2 + c.val) + (2 * 1) * (qr.val * 2 + r.val)) :
    aliasingClusterFlatEquiv 2 2 1 2 ⟨k, hk⟩ = ⟨v, hv⟩ := by
  rw [show (⟨k, hk⟩ : Fin ((2 * 2) * (2 * 1))) = finProdFinEquiv (finProdFinEquiv (r, c),
      finProdFinEquiv (qr, qc)) from Fin.ext (by
    rw [val_finProdFinEquiv, val_finProdFinEquiv, val_finProdFinEquiv]; exact h1),
    aliasingClusterFlatEquiv_finProdFinEquiv]
  exact Fin.ext (by
    rw [val_finProdFinEquiv, val_aliasing1DEquiv, val_aliasing1DEquiv]; exact h2.symm)

/-- Positive nontrivial 2D stride-2 clustering witness ($d_r = 2, n_r = 2, d_c = 1, n_c = 2$):
`aliasingClusterFlatEquiv` maps $1 \mapsto 4$, the unclustered matrix couples $(0, 4) = 1 / 2$
and vanishes at $(0, 1)$, and the clustered matrix couples $(0, 1) = 1 / 2$ and vanishes at
$(0, 2)$. -/
theorem exists_aliasingCluster_nontrivial_block_diag :
    let M := unitaryDFT2DFlat (2 * 2) (2 * 1) *
      ((decimation2DFlat 2 2 1 2 ℂ)ᴴ * decimation2DFlat 2 2 1 2 ℂ) *
      (unitaryDFT2DFlat (2 * 2) (2 * 1))ᴴ
    let P := aliasingClusterPermMat 2 2 1 2 ℂ
    (aliasingClusterFlatEquiv 2 2 1 2 ⟨1, by omega⟩).val = 4 ∧
      M ⟨0, by omega⟩ ⟨4, by omega⟩ = 1 / 2 ∧ M ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 ∧
      (P * M * Pᵀ) ⟨0, by omega⟩ ⟨1, by omega⟩ = 1 / 2 ∧
      (P * M * Pᵀ) ⟨0, by omega⟩ ⟨2, by omega⟩ = 0 := by
  intro M P
  have he0 := aliasingClusterFlatEquiv_2212_eval 0 0 0 0 0 0 (by omega) (by omega) rfl rfl
  have he1 := aliasingClusterFlatEquiv_2212_eval 0 0 1 0 1 4 (by omega) (by omega) rfl rfl
  have he2 := aliasingClusterFlatEquiv_2212_eval 0 1 0 0 2 1 (by omega) (by omega) rfl rfl
  have hcl := aliasingClusterPermMat_conj_unitaryDFT2DFlat_decimation 2 2 1 2
  have h01 : (P * M * Pᵀ) ⟨0, by omega⟩ ⟨1, by omega⟩ = 1 / 2 := by
    have hfst : (finProdFinEquiv.symm (⟨0, by omega⟩ : Fin ((2 * 2) * (2 * 1)))).1 =
        (finProdFinEquiv.symm (⟨1, by omega⟩ : Fin ((2 * 2) * (2 * 1)))).1 :=
      Fin.ext (by rw [val_finProdFinEquiv_symm_fst, val_finProdFinEquiv_symm_fst]; rfl)
    rw [congrFun (congrFun hcl ⟨0, by omega⟩) ⟨1, by omega⟩]
    simp only [Matrix.smul_apply, reindex_apply, submatrix_apply, kroneckerMap_apply,
      onesMatrix_apply, mul_one, Matrix.one_apply, smul_eq_mul, hfst, ↓reduceIte]; norm_num
  have h02 : (P * M * Pᵀ) ⟨0, by omega⟩ ⟨2, by omega⟩ = 0 := by
    have hfst : (finProdFinEquiv.symm (⟨0, by omega⟩ : Fin ((2 * 2) * (2 * 1)))).1 ≠
        (finProdFinEquiv.symm (⟨2, by omega⟩ : Fin ((2 * 2) * (2 * 1)))).1 := fun he ↦ by
      have hv := congrArg Fin.val he
      rw [val_finProdFinEquiv_symm_fst, val_finProdFinEquiv_symm_fst] at hv; norm_num at hv
    rw [congrFun (congrFun hcl ⟨0, by omega⟩) ⟨2, by omega⟩]
    simp only [Matrix.smul_apply, reindex_apply, submatrix_apply, kroneckerMap_apply,
      onesMatrix_apply, mul_one, Matrix.one_apply, smul_eq_mul, hfst, ↓reduceIte, mul_zero]
  have hconj := fun a b ↦ congrFun (congrFun (aliasingClusterPermMat_conj 2 2 1 2 M) a) b
  refine ⟨congrArg Fin.val he1, ?_, ?_, h01, h02⟩
  · have hc := hconj ⟨0, by omega⟩ ⟨1, by omega⟩
    simp only [reindex_apply, submatrix_apply, Equiv.symm_symm, he0, he1] at hc
    exact hc.symm.trans h01
  · have hc := hconj ⟨0, by omega⟩ ⟨2, by omega⟩
    simp only [reindex_apply, submatrix_apply, Equiv.symm_symm, he0, he2] at hc
    exact hc.symm.trans h02

end Witnesses

end Matrix
