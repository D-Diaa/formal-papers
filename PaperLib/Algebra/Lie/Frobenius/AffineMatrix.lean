module

public import TauCeti.Algebra.Lie.Coadjoint
public import TauCeti.Algebra.Lie.SemiDirect.Basic

/-!
# Affine Matrix Lie Algebras and Raïs' Frobenius Divisibility Theorem

This module formalizes the affine matrix semidirect product Lie algebra
$\mathfrak{g}_{n,p}(R) = M_{n,p}(R) \rtimes \mathfrak{gl}_n(R)$ over any commutative ring $R$
and proves M. Raïs' theorem (1978): over any field $K$ (of arbitrary characteristic, with no
algebraic closure assumption), $\mathfrak{g}_{n,p}(K)$ admits a linear functional $F$ with
bijective Kirillov form $B_F(x, y) = F([x, y])$ if and only if $p \mid n$.

Both directions are dual halves of the same block-matrix reduction on `Fin p ⊕ Fin m`:
* **Sufficiency (`CommRing R`, `p ∣ n`)**: extending `(W', X')` with bijective `raisOp W' X'` on
  `Fin m` to `([I_p | 0], fromBlocks 0 W' 0 X')` on `Fin p ⊕ Fin m` preserves bijectivity and
  lifts a principal matrix `E'` to `fromBlocks 1 0 0 (E' + 1)`. Recursion on `q` constructs the
  canonical functional `canonicalFunctional R q p` and diagonal principal element
  `canonicalPrincipal R q p` on `AffineMatrix R (q * p) p`.
* **Necessity (`Field K`)**: if `IsRaisPair W X` holds with `n > 0`, then `0 < p ≤ n` and the
  rows of `W` are linearly independent (proved over any `[CommRing R]`). Completing them to an
  invertible matrix sends `W` to `[I_p | 0]`, and Schur-complement block reduction yields a Raïs
  pair on `(n - p, p)`. Strong induction on `n` gives `p ∣ n`.

## Main declarations

* `LieAlgebra.AffineMatrix`, `linearEquivProd`, `finrank_eq`, `reindexLieEquiv`.
* `translationIdeal`, `glSubalgebra`, `isCompl_translationIdeal_glSubalgebra`,
  `semiDirectSumEquiv`, `semiDirectSumEquiv_eq_internal`, `toBlockMatrixHom`.
* `traceFunctional`, `dualEquiv`, `raisOp`, `raisMap`, `kirillovForm_traceFunctional`,
  `IsRaisPair`, `IsRaisPair.conj`, `IsRaisPair.reindex`, `IsRaisPair.schurReduction`,
  `IsRaisPair.pos_of_pos`, `IsRaisPair.linearIndependent_rows`, `IsRaisPair.le_of_pos`.
* `blockProj`, `bijective_raisOp_step`, `blockStepEquiv`, `canonicalW`, `canonicalX`,
  `canonicalPrincipalMat`, `canonicalFunctional`, `canonicalPrincipal`, `canonicalBlockIndex`,
  `canonicalBlockIndex_mem_Icc`, `canonicalPrincipalMat_eq_diagonal`,
  `lie_canonicalPrincipal_single_vec`, `lie_canonicalPrincipal_single_mat`, `isRaisPair_canonical`,
  `kirillovForm_canonicalFunctional_bijective`,
  `kirillovForm_canonicalFunctional_canonicalPrincipal`,
  `exists_bijective_kirillovForm_of_dvd`, `exists_bijective_kirillovForm_and_principal_of_dvd`.
* `dvd_of_isRaisPair`, `exists_injective_kirillovForm_iff_dvd`,
  `exists_bijective_kirillovForm_iff_dvd`.
* Concrete low-dimensional examples: positive cases `(2, 1)`, `(2, 2)`, `(4, 2)` and negative
  cases `(2, 0)`, `(3, 2)` (both for bijective Kirillov forms and for `IsRaisPair`).
-/

@[expose] public section

namespace LieAlgebra

open Matrix

/-- The affine matrix Lie algebra $\mathfrak{g}_{n,p}(R) = M_{n,p}(R) \rtimes \mathfrak{gl}_n(R)$
consisting of pairs $(v, A)$ with $v \in M_{n,p}(R)$ and $A \in M_{n,n}(R)$, equipped with the
semidirect product bracket $[(v, A), (w, B)] = (A w - B v, A B - B A)$. -/
@[ext]
structure AffineMatrix (R : Type*) (n p : ℕ) where
  /-- The translation component in $M_{n,p}(R)$. -/
  vec : Matrix (Fin n) (Fin p) R
  /-- The linear component in $\mathfrak{gl}_n(R)$. -/
  mat : Matrix (Fin n) (Fin n) R

namespace AffineMatrix

section Structure

variable {R : Type*} {n p : ℕ}

/-- Pointwise equivalence between `AffineMatrix R n p` and
`Matrix (Fin n) (Fin p) R × Matrix (Fin n) (Fin n) R`. -/
def toProd : AffineMatrix R n p ≃ Matrix (Fin n) (Fin p) R × Matrix (Fin n) (Fin n) R where
  toFun x := (x.vec, x.mat)
  invFun y := ⟨y.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem toProd_apply (x : AffineMatrix R n p) : toProd x = (x.vec, x.mat) := rfl

@[simp] theorem toProd_symm_apply (y : Matrix (Fin n) (Fin p) R × Matrix (Fin n) (Fin n) R) :
    (toProd : AffineMatrix R n p ≃ _).symm y = ⟨y.1, y.2⟩ := rfl

/-- Componentwise additive commutative group structure on `AffineMatrix R n p`. -/
instance instAddCommGroup [AddCommGroup R] : AddCommGroup (AffineMatrix R n p) :=
  toProd.addCommGroup

/-- Componentwise `R`-module structure on `AffineMatrix R n p`. -/
instance instModule [CommRing R] : Module R (AffineMatrix R n p) :=
  { toProd with map_add' _ _ := rfl : AffineMatrix R n p ≃+ _ }.module R

@[simp] theorem zero_vec [AddCommGroup R] : (0 : AffineMatrix R n p).vec = 0 := rfl

@[simp] theorem zero_mat [AddCommGroup R] : (0 : AffineMatrix R n p).mat = 0 := rfl

@[simp] theorem add_vec [AddCommGroup R] (x y : AffineMatrix R n p) :
    (x + y).vec = x.vec + y.vec := rfl

@[simp] theorem add_mat [AddCommGroup R] (x y : AffineMatrix R n p) :
    (x + y).mat = x.mat + y.mat := rfl

@[simp] theorem neg_vec [AddCommGroup R] (x : AffineMatrix R n p) : (-x).vec = -x.vec := rfl

@[simp] theorem neg_mat [AddCommGroup R] (x : AffineMatrix R n p) : (-x).mat = -x.mat := rfl

@[simp] theorem sub_vec [AddCommGroup R] (x y : AffineMatrix R n p) :
    (x - y).vec = x.vec - y.vec := rfl

@[simp] theorem sub_mat [AddCommGroup R] (x y : AffineMatrix R n p) :
    (x - y).mat = x.mat - y.mat := rfl

@[simp] theorem smul_vec [CommRing R] (c : R) (x : AffineMatrix R n p) :
    (c • x).vec = c • x.vec := rfl

@[simp] theorem smul_mat [CommRing R] (c : R) (x : AffineMatrix R n p) :
    (c • x).mat = c • x.mat := rfl

/-- When `n = 0`, `AffineMatrix R 0 p` is a subsingleton. -/
instance instSubsingletonZero : Subsingleton (AffineMatrix R 0 p) where
  allEq _ _ := by ext i j <;> exact i.elim0

/-- Over a nontrivial ring, `AffineMatrix R n p` is nontrivial whenever `n ≠ 0`. -/
instance instNontrivial [Ring R] [Nontrivial R] [NeZero n] :
    Nontrivial (AffineMatrix R n p) :=
  ⟨⟨0, ⟨0, 1⟩, fun h ↦ by
    let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
    have hm := congr_fun (congr_fun (congr_arg mat h) i0) i0
    simp at hm⟩⟩

/-- The semidirect product Lie bracket $[(v, A), (w, B)] = (A w - B v, A B - B A)$. -/
instance instBracket [Ring R] : Bracket (AffineMatrix R n p) (AffineMatrix R n p) :=
  ⟨fun x y ↦ ⟨x.mat * y.vec - y.mat * x.vec, x.mat * y.mat - y.mat * x.mat⟩⟩

@[simp] theorem lie_vec [Ring R] (x y : AffineMatrix R n p) :
    ⁅x, y⁆.vec = x.mat * y.vec - y.mat * x.vec := rfl

@[simp] theorem lie_mat [Ring R] (x y : AffineMatrix R n p) :
    ⁅x, y⁆.mat = x.mat * y.mat - y.mat * x.mat := rfl

/-- The Lie ring structure on `AffineMatrix R n p`. -/
instance instLieRing [Ring R] : LieRing (AffineMatrix R n p) where
  add_lie _ _ _ := by
    ext : 1 <;> simp only [add_vec, add_mat, lie_vec, lie_mat, Matrix.add_mul, Matrix.mul_add] <;>
      abel
  lie_add _ _ _ := by
    ext : 1 <;> simp only [add_vec, add_mat, lie_vec, lie_mat, Matrix.add_mul, Matrix.mul_add] <;>
      abel
  lie_self _ := by ext : 1 <;> simp
  leibniz_lie _ _ _ := by
    ext : 1 <;>
      simp only [add_vec, add_mat, lie_vec, lie_mat, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_assoc] <;> abel

/-- The `R`-Lie algebra structure on `AffineMatrix R n p`. -/
instance instLieAlgebra [CommRing R] : LieAlgebra R (AffineMatrix R n p) where
  lie_smul _ _ _ := by ext : 1 <;> simp [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

variable (R n p) in
/-- Canonical `R`-linear equivalence identifying `AffineMatrix R n p` with
`Matrix (Fin n) (Fin p) R × Matrix (Fin n) (Fin n) R`. -/
def linearEquivProd [CommRing R] :
    AffineMatrix R n p ≃ₗ[R] Matrix (Fin n) (Fin p) R × Matrix (Fin n) (Fin n) R where
  __ := toProd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem linearEquivProd_apply [CommRing R] (x : AffineMatrix R n p) :
    linearEquivProd R n p x = (x.vec, x.mat) := rfl

@[simp] theorem linearEquivProd_symm_apply [CommRing R]
    (y : Matrix (Fin n) (Fin p) R × Matrix (Fin n) (Fin n) R) :
    (linearEquivProd R n p).symm y = ⟨y.1, y.2⟩ := rfl

/-- `AffineMatrix R n p` is a finitely generated `R`-module. -/
instance instModuleFinite [CommRing R] : Module.Finite R (AffineMatrix R n p) :=
  Module.Finite.equiv (linearEquivProd R n p).symm

/-- `AffineMatrix R n p` is a free `R`-module. -/
instance instModuleFree [CommRing R] : Module.Free R (AffineMatrix R n p) :=
  Module.Free.of_equiv (linearEquivProd R n p).symm

/-- Over a field `K`, the dimension of `AffineMatrix K n p` is `n * p + n * n`. -/
theorem finrank_eq {K : Type*} [Field K] (n p : ℕ) :
    Module.finrank K (AffineMatrix K n p) = n * p + n * n := by
  rw [(linearEquivProd K n p).finrank_eq, Module.finrank_prod, Module.finrank_matrix,
    Module.finrank_matrix]
  simp

/-- Reindexing `Fin n` along an equivalence `e : Fin n₁ ≃ Fin n₂` induces a Lie isomorphism
`AffineMatrix R n₁ p ≃ₗ⁅R⁆ AffineMatrix R n₂ p`. -/
def reindexLieEquiv [CommRing R] {n₁ n₂ : ℕ} (e : Fin n₁ ≃ Fin n₂) :
    AffineMatrix R n₁ p ≃ₗ⁅R⁆ AffineMatrix R n₂ p where
  toFun x := ⟨x.vec.submatrix e.symm id, x.mat.submatrix e.symm e.symm⟩
  invFun y := ⟨y.vec.submatrix e id, y.mat.submatrix e e⟩
  left_inv _ := by ext i j <;> simp
  right_inv _ := by ext i j <;> simp
  map_add' _ _ := by ext i j <;> simp
  map_smul' _ _ := by ext i j <;> simp
  map_lie' {x y} := by
    ext i j <;> simp [Matrix.mul_apply]

@[simp] theorem reindexLieEquiv_apply_vec [CommRing R] {n₁ n₂ : ℕ} (e : Fin n₁ ≃ Fin n₂)
    (x : AffineMatrix R n₁ p) :
    (reindexLieEquiv (R := R) (p := p) e x).vec = x.vec.submatrix e.symm id := rfl

@[simp] theorem reindexLieEquiv_apply_mat [CommRing R] {n₁ n₂ : ℕ} (e : Fin n₁ ≃ Fin n₂)
    (x : AffineMatrix R n₁ p) :
    (reindexLieEquiv (R := R) (p := p) e x).mat = x.mat.submatrix e.symm e.symm := rfl

@[simp] theorem reindexLieEquiv_symm_apply_vec [CommRing R] {n₁ n₂ : ℕ} (e : Fin n₁ ≃ Fin n₂)
    (y : AffineMatrix R n₂ p) :
    ((reindexLieEquiv (R := R) (p := p) e).symm y).vec = y.vec.submatrix e id := rfl

@[simp] theorem reindexLieEquiv_symm_apply_mat [CommRing R] {n₁ n₂ : ℕ} (e : Fin n₁ ≃ Fin n₂)
    (y : AffineMatrix R n₂ p) :
    ((reindexLieEquiv (R := R) (p := p) e).symm y).mat = y.mat.submatrix e e := rfl

end Structure

/-! ### Semidirect sum decomposition and block upper-triangular embedding -/

section Decomposition

variable (R : Type*) [CommRing R] (n p : ℕ)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The abelian translation ideal $M_{n,p}(R) \subseteq \mathfrak{g}_{n,p}(R)$. -/
def translationIdeal : LieIdeal R (AffineMatrix R n p) where
  carrier := {x | x.mat = 0}
  add_mem' {x y} hx hy := by change x.mat = 0 at hx; change y.mat = 0 at hy; simp [hx, hy]
  zero_mem' := rfl
  smul_mem' _ {x} hx := by change x.mat = 0 at hx; simp [hx]
  lie_mem {_ y} hy := by change y.mat = 0 at hy; simp [hy]

@[simp] theorem mem_translationIdeal {x : AffineMatrix R n p} :
    x ∈ translationIdeal R n p ↔ x.mat = 0 := Iff.rfl

/-- The translation ideal is abelian. -/
instance isLieAbelian_translationIdeal : IsLieAbelian (translationIdeal R n p) where
  trivial x y := Subtype.ext (by
    have hx : (x : AffineMatrix R n p).mat = 0 := x.property
    have hy : (y : AffineMatrix R n p).mat = 0 := y.property
    ext : 1 <;> simp [hx, hy])

/-- Linear equivalence identifying `translationIdeal R n p` with `Matrix (Fin n) (Fin p) R`. -/
def translationIdealLinearEquiv : ↥(translationIdeal R n p) ≃ₗ[R] Matrix (Fin n) (Fin p) R where
  toFun x := (x : AffineMatrix R n p).vec
  invFun v := ⟨⟨v, 0⟩, rfl⟩
  left_inv x := Subtype.ext (AffineMatrix.ext rfl x.property.symm)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem translationIdealLinearEquiv_apply (x : translationIdeal R n p) :
    translationIdealLinearEquiv R n p x = (x : AffineMatrix R n p).vec := rfl

@[simp] theorem translationIdealLinearEquiv_symm_apply (v : Matrix (Fin n) (Fin p) R) :
    ((translationIdealLinearEquiv R n p).symm v : AffineMatrix R n p) = ⟨v, 0⟩ := rfl

/-- The linear subalgebra $\mathfrak{gl}_n(R) \subseteq \mathfrak{g}_{n,p}(R)$. -/
def glSubalgebra : LieSubalgebra R (AffineMatrix R n p) where
  carrier := {x | x.vec = 0}
  add_mem' {x y} hx hy := by change x.vec = 0 at hx; change y.vec = 0 at hy; simp [hx, hy]
  zero_mem' := rfl
  smul_mem' _ {x} hx := by change x.vec = 0 at hx; simp [hx]
  lie_mem' {x y} hx hy := by change x.vec = 0 at hx; change y.vec = 0 at hy; simp [hx, hy]

@[simp] theorem mem_glSubalgebra {x : AffineMatrix R n p} :
    x ∈ glSubalgebra R n p ↔ x.vec = 0 := Iff.rfl

/-- Lie algebra isomorphism identifying `glSubalgebra R n p` with `Matrix (Fin n) (Fin n) R`. -/
def glSubalgebraEquiv : ↥(glSubalgebra R n p) ≃ₗ⁅R⁆ Matrix (Fin n) (Fin n) R where
  toFun x := (x : AffineMatrix R n p).mat
  invFun A := ⟨⟨0, A⟩, rfl⟩
  left_inv x := Subtype.ext (AffineMatrix.ext x.property.symm rfl)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {_ _} := rfl

@[simp] theorem glSubalgebraEquiv_apply (x : glSubalgebra R n p) :
    glSubalgebraEquiv R n p x = (x : AffineMatrix R n p).mat := rfl

@[simp] theorem glSubalgebraEquiv_symm_apply (A : Matrix (Fin n) (Fin n) R) :
    ((glSubalgebraEquiv R n p).symm A : AffineMatrix R n p) = ⟨0, A⟩ := rfl

/-- `translationIdeal R n p` and `glSubalgebra R n p` are complementary submodules. -/
theorem isCompl_translationIdeal_glSubalgebra :
    IsCompl (translationIdeal R n p).toSubmodule (glSubalgebra R n p).toSubmodule := by
  constructor
  · rw [disjoint_iff, eq_bot_iff]; intro _ ⟨hx₁, hx₂⟩; exact AffineMatrix.ext hx₂ hx₁
  · rw [codisjoint_iff, eq_top_iff]; intro x _; rw [Submodule.mem_sup]
    exact ⟨⟨x.vec, 0⟩, rfl, ⟨0, x.mat⟩, rfl, by ext : 1 <;> simp⟩

/-- Explicit Lie algebra isomorphism realizing `AffineMatrix R n p` as the external semidirect sum
`translationIdeal R n p ⋊⁅ψ⁆ glSubalgebra R n p` (`LieAlgebra.SemiDirectSum`). -/
def semiDirectSumEquiv :
    (↥(translationIdeal R n p) ⋊⁅(LieIdeal.ad (translationIdeal R n p)).comp
      (glSubalgebra R n p).incl⁆ ↥(glSubalgebra R n p)) ≃ₗ⁅R⁆ AffineMatrix R n p where
  toFun z := (z.left : AffineMatrix R n p) + (z.right : AffineMatrix R n p)
  invFun x := ⟨⟨⟨x.vec, 0⟩, rfl⟩, ⟨⟨0, x.mat⟩, rfl⟩⟩
  left_inv z := by
    have hl : (z.left : AffineMatrix R n p).mat = 0 := z.left.property
    have hr : (z.right : AffineMatrix R n p).vec = 0 := z.right.property
    ext : 1
    · exact Subtype.ext (AffineMatrix.ext (by simp [hr]) hl.symm)
    · exact Subtype.ext (AffineMatrix.ext hr.symm (by simp [hl]))
  right_inv _ := by ext : 1 <;> simp
  map_add' _ _ := by ext : 1 <;> simp [add_assoc, add_left_comm]
  map_smul' _ _ := by ext : 1 <;> simp [smul_add]
  map_lie' {z w} := by
    have hzl : (z.left : AffineMatrix R n p).mat = 0 := z.left.property
    have hzr : (z.right : AffineMatrix R n p).vec = 0 := z.right.property
    have hwl : (w.left : AffineMatrix R n p).mat = 0 := w.left.property
    have hwr : (w.right : AffineMatrix R n p).vec = 0 := w.right.property
    ext : 1 <;> simp [hzl, hzr, hwl, hwr, sub_eq_add_neg]

@[simp] theorem semiDirectSumEquiv_apply
    (z : ↥(translationIdeal R n p) ⋊⁅(LieIdeal.ad (translationIdeal R n p)).comp
      (glSubalgebra R n p).incl⁆ ↥(glSubalgebra R n p)) :
    semiDirectSumEquiv R n p z = (z.left : AffineMatrix R n p) + (z.right : AffineMatrix R n p) :=
  rfl

@[simp] theorem semiDirectSumEquiv_symm_apply_left (x : AffineMatrix R n p) :
    (((semiDirectSumEquiv R n p).symm x).left : AffineMatrix R n p) = ⟨x.vec, 0⟩ := rfl

@[simp] theorem semiDirectSumEquiv_symm_apply_right (x : AffineMatrix R n p) :
    (((semiDirectSumEquiv R n p).symm x).right : AffineMatrix R n p) = ⟨0, x.mat⟩ := rfl

/-- `semiDirectSumEquiv` agrees with the canonical internal semidirect sum equivalence
`LieIdeal.semiDirectSumEquiv`. -/
theorem semiDirectSumEquiv_eq_internal :
    semiDirectSumEquiv R n p =
      LieIdeal.semiDirectSumEquiv (translationIdeal R n p) (glSubalgebra R n p)
        (isCompl_translationIdeal_glSubalgebra R n p) :=
  LieEquiv.ext fun z ↦ by rw [semiDirectSumEquiv_apply, LieIdeal.semiDirectSumEquiv_apply]

/-- Faithful Lie algebra embedding `(v, A) ↦ [[A, v], [0, 0]]` into
`Matrix (Fin n ⊕ Fin p) (Fin n ⊕ Fin p) R`. -/
def toBlockMatrixHom : AffineMatrix R n p →ₗ⁅R⁆ Matrix (Fin n ⊕ Fin p) (Fin n ⊕ Fin p) R where
  toFun x := Matrix.fromBlocks x.mat x.vec 0 0
  map_add' _ _ := by simp [Matrix.fromBlocks_add]
  map_smul' _ _ := by simp [Matrix.fromBlocks_smul]
  map_lie' {_ _} := by
    rw [LieRing.of_associative_ring_bracket]
    ext (i | i) (j | j) <;> simp [Matrix.fromBlocks_multiply]

@[simp] theorem toBlockMatrixHom_apply (x : AffineMatrix R n p) :
    toBlockMatrixHom R n p x = Matrix.fromBlocks x.mat x.vec 0 0 := rfl

/-- The block upper-triangular matrix embedding is injective. -/
theorem toBlockMatrixHom_injective : Function.Injective (toBlockMatrixHom R n p) := by
  intro _ _ h
  ext i j
  · simpa using congr_fun (congr_fun h (Sum.inl i)) (Sum.inr j)
  · simpa using congr_fun (congr_fun h (Sum.inl i)) (Sum.inl j)

end Decomposition

/-! ### Trace duality and the Kirillov form -/

section TraceDuality

variable {R : Type*} [CommRing R] {n p : ℕ}

/-- The trace-paired linear functional $F_{W, X}(v, A) = \mathrm{tr}(W v) + \mathrm{tr}(X A)$. -/
def traceFunctional (W : Matrix (Fin p) (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    Module.Dual R (AffineMatrix R n p) where
  toFun x := (W * x.vec).trace + (X * x.mat).trace
  map_add' _ _ := by simp only [add_vec, add_mat, Matrix.mul_add, Matrix.trace_add]; abel
  map_smul' _ _ := by
    simp only [smul_vec, smul_mat, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      RingHom.id_apply, mul_add]

@[simp] theorem traceFunctional_apply (W : Matrix (Fin p) (Fin n) R) (X : Matrix (Fin n) (Fin n) R)
    (x : AffineMatrix R n p) :
    traceFunctional W X x = (W * x.vec).trace + (X * x.mat).trace := rfl

private lemma trace_mul_single_one {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (M : Matrix κ ι R) (i : ι) (j : κ) :
    (M * Matrix.single i j (1 : R)).trace = M j i := by
  rw [Matrix.trace, Finset.sum_eq_single j]
  · simp [Matrix.diag, Matrix.mul_apply, Matrix.single]
  · intro _ _ hk; simp [Matrix.diag, Matrix.mul_apply, Matrix.single, hk.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma trace_eq_sum_single {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (f : Matrix ι κ R →ₗ[R] R) (M : Matrix ι κ R) :
    ((Matrix.of fun j i ↦ f (Matrix.single i j 1)) * M).trace = f M := by
  have hM : M = ∑ i : ι, ∑ j : κ, M i j • Matrix.single i j (1 : R) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single M]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      ext _ _; simp [Matrix.single]
  conv_rhs => rw [hM]
  simp only [map_sum, map_smul, smul_eq_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

variable (R n p) in
/-- Explicit `R`-linear equivalence `M_{p,n}(R) × M_{n,n}(R) ≃ₗ[R] Dual R (AffineMatrix R n p)` via
the trace pairing `F_{W, X}(v, A) = tr(W v) + tr(X A)`. -/
def dualEquiv :
    (Matrix (Fin p) (Fin n) R × Matrix (Fin n) (Fin n) R) ≃ₗ[R]
      Module.Dual R (AffineMatrix R n p) where
  toFun p' := traceFunctional p'.1 p'.2
  invFun F :=
    (Matrix.of fun j i ↦ F ⟨Matrix.single i j 1, 0⟩,
     Matrix.of fun j i ↦ F ⟨0, Matrix.single i j 1⟩)
  left_inv _ := by ext j i <;> simp [trace_mul_single_one]
  right_inv F := by
    ext x
    have hx : x = ⟨x.vec, 0⟩ + ⟨0, x.mat⟩ := by ext : 1 <;> simp
    conv_rhs => rw [hx, map_add]
    exact congrArg₂ (· + ·)
      (trace_eq_sum_single (F.comp ((linearEquivProd R n p).symm.toLinearMap.comp
        (LinearMap.inl R _ _))) x.vec)
      (trace_eq_sum_single (F.comp ((linearEquivProd R n p).symm.toLinearMap.comp
        (LinearMap.inr R _ _))) x.mat)
  map_add' _ _ := by
    ext x; simp only [Prod.fst_add, Prod.snd_add, traceFunctional_apply, LinearMap.add_apply,
      Matrix.add_mul, Matrix.trace_add]; abel
  map_smul' _ _ := by
    ext x; simp only [Prod.smul_fst, Prod.smul_snd, traceFunctional_apply, RingHom.id_apply,
      LinearMap.smul_apply, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_add]

@[simp] theorem dualEquiv_apply (W : Matrix (Fin p) (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    dualEquiv R n p (W, X) = traceFunctional W X := rfl

@[simp] theorem dualEquiv_symm_apply_fst (F : Module.Dual R (AffineMatrix R n p))
    (j : Fin p) (i : Fin n) :
    ((dualEquiv R n p).symm F).1 j i = F ⟨Matrix.single i j 1, 0⟩ := rfl

@[simp] theorem dualEquiv_symm_apply_snd (F : Module.Dual R (AffineMatrix R n p))
    (j i : Fin n) :
    ((dualEquiv R n p).symm F).2 j i = F ⟨0, Matrix.single i j 1⟩ := rfl

/-- The coadjoint linear operator on general finite matrix spaces associated to `(W, X)`, sending
`(v, A)` to `(W * A, X * A - A * X - v * W)`. -/
def raisOp {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : Matrix κ ι R) (X : Matrix ι ι R) :
    (Matrix ι κ R × Matrix ι ι R) →ₗ[R] (Matrix κ ι R × Matrix ι ι R) where
  toFun z := (W * z.2, X * z.2 - z.2 * X - z.1 * W)
  map_add' _ _ := Prod.ext (Matrix.mul_add _ _ _)
    (by simp only [Prod.snd_add, Prod.fst_add, Matrix.mul_add, Matrix.add_mul]; abel)
  map_smul' _ _ := Prod.ext (Matrix.mul_smul _ _ _)
    (by simp only [RingHom.id_apply, Prod.smul_snd, Prod.smul_fst, Matrix.mul_smul,
      Matrix.smul_mul, smul_sub])

@[simp] theorem raisOp_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : Matrix κ ι R) (X : Matrix ι ι R) (z : Matrix ι κ R × Matrix ι ι R) :
    raisOp W X z = (W * z.2, X * z.2 - z.2 * X - z.1 * W) := rfl

/-- The coadjoint operator on `AffineMatrix R n p` associated to `(W, X)`. -/
def raisMap (W : Matrix (Fin p) (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    AffineMatrix R n p →ₗ[R] Matrix (Fin p) (Fin n) R × Matrix (Fin n) (Fin n) R :=
  (raisOp W X).comp (linearEquivProd R n p).toLinearMap

@[simp] theorem raisMap_apply (W : Matrix (Fin p) (Fin n) R) (X : Matrix (Fin n) (Fin n) R)
    (x : AffineMatrix R n p) :
    raisMap W X x = (W * x.mat, X * x.mat - x.mat * X - x.vec * W) := rfl

/-- Pointwise evaluation of the Kirillov form of `traceFunctional W X` via cyclic invariance of
matrix trace. -/
theorem kirillovForm_traceFunctional_apply (W : Matrix (Fin p) (Fin n) R)
    (X : Matrix (Fin n) (Fin n) R) (x y : AffineMatrix R n p) :
    (traceFunctional W X).kirillovForm x y =
      traceFunctional (W * x.mat) (X * x.mat - x.mat * X - x.vec * W) y := by
  simp only [Module.Dual.kirillovForm_apply, traceFunctional_apply, lie_vec, lie_mat,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
  have h1 : (W * (y.mat * x.vec)).trace = (x.vec * W * y.mat).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (W * y.mat) x.vec, Matrix.mul_assoc]
  have h2 : (X * (y.mat * x.mat)).trace = (x.mat * X * y.mat).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (X * y.mat) x.mat, Matrix.mul_assoc]
  rw [h1, h2, show (W * (x.mat * y.vec)).trace = (W * x.mat * y.vec).trace by rw [Matrix.mul_assoc],
    show (X * (x.mat * y.mat)).trace = (X * x.mat * y.mat).trace by rw [Matrix.mul_assoc]]
  abel

/-- Factorization of the Kirillov form of `traceFunctional W X` through `dualEquiv` and
`raisMap W X`. -/
theorem kirillovForm_traceFunctional (W : Matrix (Fin p) (Fin n) R)
    (X : Matrix (Fin n) (Fin n) R) :
    (traceFunctional W X).kirillovForm = (dualEquiv R n p).toLinearMap.comp (raisMap W X) := by
  ext x y; exact kirillovForm_traceFunctional_apply W X x y

/-- A pair `(W, X)` is a **Raïs pair** if the homogeneous coadjoint system `W * A = 0` and
`X * A - A * X - v * W = 0` has only the trivial solution `(v, A) = (0, 0)`. -/
def IsRaisPair {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : Matrix κ ι R) (X : Matrix ι ι R) : Prop :=
  ∀ (v : Matrix ι κ R) (A : Matrix ι ι R),
    W * A = 0 → X * A - A * X - v * W = 0 → v = 0 ∧ A = 0

/-- Unfolding characterization of `IsRaisPair`. -/
theorem isRaisPair_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : Matrix κ ι R) (X : Matrix ι ι R) :
    IsRaisPair W X ↔
      ∀ (v : Matrix ι κ R) (A : Matrix ι ι R),
        W * A = 0 → X * A - A * X - v * W = 0 → v = 0 ∧ A = 0 := Iff.rfl

/-- `IsRaisPair W X` is equivalent to injectivity of `raisOp W X`. -/
theorem isRaisPair_iff_injective_raisOp {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : Matrix κ ι R) (X : Matrix ι ι R) :
    IsRaisPair W X ↔ Function.Injective (raisOp W X) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff, isRaisPair_def]
  refine ⟨fun h ⟨v, A⟩ hz ↦ ?_, fun h v A hW hX ↦ ?_⟩
  · rw [LinearMap.mem_ker, raisOp_apply, Prod.mk_eq_zero] at hz
    rcases h v A hz.1 hz.2 with ⟨hv, hA⟩; exact Prod.ext hv hA
  · have hz := h (v, A) (by rw [LinearMap.mem_ker, raisOp_apply, Prod.mk_eq_zero]; exact ⟨hW, hX⟩)
    exact ⟨congr_arg Prod.fst hz, congr_arg Prod.snd hz⟩

/-- Kernel membership characterization of the Kirillov form of `traceFunctional W X`. -/
theorem mem_ker_kirillovForm_traceFunctional_iff (W : Matrix (Fin p) (Fin n) R)
    (X : Matrix (Fin n) (Fin n) R) (x : AffineMatrix R n p) :
    x ∈ LinearMap.ker (traceFunctional W X).kirillovForm ↔
      W * x.mat = 0 ∧ X * x.mat - x.mat * X - x.vec * W = 0 := by
  rw [LinearMap.mem_ker, kirillovForm_traceFunctional, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, map_eq_zero_iff _ (dualEquiv R n p).injective,
    raisMap_apply, Prod.mk_eq_zero]

/-- Injectivity of the Kirillov form of `traceFunctional W X` is equivalent to `IsRaisPair W X`. -/
theorem injective_kirillovForm_traceFunctional_iff (W : Matrix (Fin p) (Fin n) R)
    (X : Matrix (Fin n) (Fin n) R) :
    Function.Injective (traceFunctional W X).kirillovForm ↔ IsRaisPair W X := by
  rw [isRaisPair_iff_injective_raisOp, kirillovForm_traceFunctional, raisMap]
  change Function.Injective ((dualEquiv R n p) ∘ (raisOp W X) ∘ (linearEquivProd R n p)) ↔ _
  rw [(dualEquiv R n p).injective.of_comp_iff]
  refine ⟨fun h a b hab ↦ ?_, fun h ↦ h.comp (linearEquivProd R n p).injective⟩
  exact (linearEquivProd R n p).symm.injective
    (h (show raisOp W X (linearEquivProd R n p ((linearEquivProd R n p).symm a)) =
      raisOp W X (linearEquivProd R n p ((linearEquivProd R n p).symm b)) by simpa using hab))

/-- Bijectivity of the Kirillov form of `traceFunctional W X` is equivalent to bijectivity of
`raisOp W X`. -/
theorem bijective_kirillovForm_traceFunctional_iff (W : Matrix (Fin p) (Fin n) R)
    (X : Matrix (Fin n) (Fin n) R) :
    Function.Bijective (traceFunctional W X).kirillovForm ↔ Function.Bijective (raisOp W X) := by
  rw [kirillovForm_traceFunctional, raisMap]
  change Function.Bijective ((dualEquiv R n p) ∘ (raisOp W X) ∘ (linearEquivProd R n p)) ↔ _
  rw [(dualEquiv R n p).bijective.of_comp_iff', (linearEquivProd R n p).bijective.of_comp_iff]

/-- `IsRaisPair` is preserved under conjugation by mutually inverse matrices `P * Q = 1` and
`Q * P = 1`. -/
theorem IsRaisPair.conj {ι₁ ι₂ κ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype κ]
    [DecidableEq ι₁] [DecidableEq ι₂]
    {W : Matrix κ ι₁ R} {X : Matrix ι₁ ι₁ R} (h : IsRaisPair W X)
    {P : Matrix ι₂ ι₁ R} {Q : Matrix ι₁ ι₂ R} (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    IsRaisPair (W * Q) (P * X * Q) := by
  intro v' A' hW' hX'
  have hW : W * (Q * A' * P) = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hW', Matrix.zero_mul]
  have hX : X * (Q * A' * P) - (Q * A' * P) * X - (Q * v') * W = 0 := by
    have hc : X * (Q * A' * P) - (Q * A' * P) * X - (Q * v') * W =
        Q * ((P * X * Q) * A' - A' * (P * X * Q) - v' * (W * Q)) * P := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q P, hQP, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
    rw [hc, hX', Matrix.mul_zero, Matrix.zero_mul]
  rcases h (Q * v') (Q * A' * P) hW hX with ⟨hv, hA⟩
  refine ⟨by rw [← Matrix.one_mul v', ← hPQ, Matrix.mul_assoc, hv, Matrix.mul_zero], ?_⟩
  rw [← Matrix.one_mul A', ← Matrix.mul_one A', ← hPQ]
  simp only [Matrix.mul_assoc]
  rw [show Q * (A' * (P * Q)) = (Q * A' * P) * Q by simp only [Matrix.mul_assoc], hA,
    Matrix.zero_mul, Matrix.mul_zero]

private lemma raisOp_reindex_eq {ι₁ ι₂ κ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype κ]
    (W : Matrix κ ι₁ R) (X : Matrix ι₁ ι₁ R) (e : ι₁ ≃ ι₂) :
    ∃ (eDom : (Matrix ι₂ κ R × Matrix ι₂ ι₂ R) ≃ (Matrix ι₁ κ R × Matrix ι₁ ι₁ R))
      (eCod : (Matrix κ ι₁ R × Matrix ι₁ ι₁ R) ≃ (Matrix κ ι₂ R × Matrix ι₂ ι₂ R)),
      (raisOp (W.submatrix id e.symm) (X.submatrix e.symm e.symm) : _ → _) =
        eCod ∘ raisOp W X ∘ eDom := by
  refine ⟨⟨fun z ↦ (z.1.submatrix e id, z.2.submatrix e e),
    fun z ↦ (z.1.submatrix e.symm id, z.2.submatrix e.symm e.symm),
    fun _ ↦ Prod.ext (by ext; simp) (by ext; simp),
    fun _ ↦ Prod.ext (by ext; simp) (by ext; simp)⟩,
    ⟨fun z ↦ (z.1.submatrix id e.symm, z.2.submatrix e.symm e.symm),
    fun z ↦ (z.1.submatrix id e, z.2.submatrix e e),
    fun _ ↦ Prod.ext (by ext; simp) (by ext; simp),
    fun _ ↦ Prod.ext (by ext; simp) (by ext; simp)⟩,
    funext fun ⟨v, A⟩ ↦ Prod.ext ?_ ?_⟩
  · ext i j; simp [Matrix.mul_apply, ← Equiv.sum_comp e]
  · ext i j; simp [Matrix.mul_apply, ← Equiv.sum_comp e]

/-- Reindexing preserves `IsRaisPair`. -/
theorem IsRaisPair.reindex {ι₁ ι₂ κ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype κ]
    {W : Matrix κ ι₁ R} {X : Matrix ι₁ ι₁ R} (h : IsRaisPair W X) (e : ι₁ ≃ ι₂) :
    IsRaisPair (W.submatrix id e.symm) (X.submatrix e.symm e.symm) := by
  obtain ⟨eDom, eCod, hcomm⟩ := raisOp_reindex_eq W X e
  rw [isRaisPair_iff_injective_raisOp, hcomm]
  exact eCod.injective.comp (((isRaisPair_iff_injective_raisOp W X).mp h).comp eDom.injective)

/-- Reindexing preserves bijectivity of `raisOp`. -/
theorem bijective_raisOp_reindex {ι₁ ι₂ κ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype κ]
    {W : Matrix κ ι₁ R} {X : Matrix ι₁ ι₁ R} (h : Function.Bijective (raisOp W X)) (e : ι₁ ≃ ι₂) :
    Function.Bijective (raisOp (W.submatrix id e.symm) (X.submatrix e.symm e.symm)) := by
  obtain ⟨eDom, eCod, hcomm⟩ := raisOp_reindex_eq W X e
  rw [hcomm]; exact eCod.bijective.comp (h.comp eDom.bijective)

/-- Over a field `K`, bijectivity of the Kirillov form is equivalent to injectivity. -/
theorem bijective_kirillovForm_iff_injective {K : Type*} [Field K] {n p : ℕ}
    (F : Module.Dual K (AffineMatrix K n p)) :
    Function.Bijective F.kirillovForm ↔ Function.Injective F.kirillovForm := by
  refine ⟨Function.Bijective.injective, fun hinj ↦ ⟨hinj, ?_⟩⟩
  have hfin : Module.finrank K (AffineMatrix K n p) =
      Module.finrank K (Module.Dual K (AffineMatrix K n p)) := by
    rw [← (dualEquiv K n p).finrank_eq, finrank_eq, Module.finrank_prod, Module.finrank_matrix,
      Module.finrank_matrix]
    simp [mul_comm]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj

/-- Over a field `K`, `traceFunctional W X` has bijective Kirillov form iff `IsRaisPair W X`. -/
theorem bijective_kirillovForm_traceFunctional_iff_isRaisPair {K : Type*} [Field K] {n p : ℕ}
    (W : Matrix (Fin p) (Fin n) K) (X : Matrix (Fin n) (Fin n) K) :
    Function.Bijective (traceFunctional W X).kirillovForm ↔ IsRaisPair W X := by
  rw [bijective_kirillovForm_iff_injective, injective_kirillovForm_traceFunctional_iff]

/-- Over a field `K`, `AffineMatrix K n p` admits a functional with bijective Kirillov form if and
only if there exists a Raïs pair `(W, X)`. -/
theorem exists_bijective_kirillovForm_iff_exists_isRaisPair {K : Type*} [Field K] {n p : ℕ} :
    (∃ F : Module.Dual K (AffineMatrix K n p), Function.Bijective F.kirillovForm) ↔
      ∃ (W : Matrix (Fin p) (Fin n) K) (X : Matrix (Fin n) (Fin n) K), IsRaisPair W X := by
  refine ⟨fun ⟨F, hF⟩ ↦ ⟨((dualEquiv K n p).symm F).1, ((dualEquiv K n p).symm F).2, ?_⟩,
    fun ⟨W, X, h⟩ ↦ ⟨traceFunctional W X,
      (bijective_kirillovForm_traceFunctional_iff_isRaisPair W X).mpr h⟩⟩
  rw [← bijective_kirillovForm_traceFunctional_iff_isRaisPair]
  have hEq : traceFunctional ((dualEquiv K n p).symm F).1 ((dualEquiv K n p).symm F).2 = F :=
    (dualEquiv K n p).apply_symm_apply F
  rwa [hEq]

end TraceDuality

/-! ### Block reduction (shared core) and forward direction over any commutative ring -/

section BlockStep

variable (R : Type*) [CommRing R]

/-- The block matrix $[I_p \mid 0]$ on `Fin p × (Fin p ⊕ Fin m)`. -/
def blockProj (p m : ℕ) : Matrix (Fin p) (Fin p ⊕ Fin m) R :=
  Matrix.of fun i k ↦ Sum.casesOn k (fun j ↦ if i = j then 1 else 0) (fun _ ↦ 0)

@[simp] theorem blockProj_inl (p m : ℕ) (i j : Fin p) :
    blockProj R p m i (Sum.inl j) = if i = j then 1 else 0 := rfl

@[simp] theorem blockProj_inr (p m : ℕ) (i : Fin p) (j : Fin m) :
    blockProj R p m i (Sum.inr j) = 0 := rfl

variable {R}

private lemma mul_blockProj_apply {p m : ℕ} (v : Matrix (Fin p ⊕ Fin m) (Fin p) R)
    (k l : Fin p ⊕ Fin m) :
    (v * blockProj R p m) k l = Sum.casesOn l (fun j ↦ v k j) (fun _ ↦ 0) := by
  cases l with
  | inl j => simp [Matrix.mul_apply]
  | inr j => simp [Matrix.mul_apply]

private lemma blockProj_mul_fromBlocks {p m : ℕ}
    (A₁₁ : Matrix (Fin p) (Fin p) R) (A₁₂ : Matrix (Fin p) (Fin m) R)
    (A₂₁ : Matrix (Fin m) (Fin p) R) (A₂₂ : Matrix (Fin m) (Fin m) R) (i : Fin p)
    (l : Fin p ⊕ Fin m) :
    (blockProj R p m * Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) i l =
      Sum.casesOn l (fun j ↦ A₁₁ i j) (fun j ↦ A₁₂ i j) := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]; cases l <;> simp

/-- **Schur-complement block reduction**: over any commutative ring `R`, if `(W, X)` is a Raïs
pair on `Fin p ⊕ Fin m` with `W = [I_p | 0]`, then the right-hand block pair `(X₁₂, X₂₂)` is a
Raïs pair on `Fin m` and `Fin p`. -/
theorem IsRaisPair.schurReduction {p m : ℕ}
    {W : Matrix (Fin p) (Fin p ⊕ Fin m) R} {X : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) R}
    (h : IsRaisPair W X) (hW : W = blockProj R p m) :
    IsRaisPair (Matrix.toBlocks₁₂ X) (Matrix.toBlocks₂₂ X) := by
  subst hW; intro v₂ A₂₂ hW₂ hX₂
  let X₁₁ := X.toBlocks₁₁; let X₁₂ := X.toBlocks₁₂
  let X₂₁ := X.toBlocks₂₁; let X₂₂ := X.toBlocks₂₂
  let A : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) R := Matrix.fromBlocks 0 0 v₂ A₂₂
  let v : Matrix (Fin p ⊕ Fin m) (Fin p) R :=
    Matrix.of fun k j ↦ Sum.casesOn k
      (fun i ↦ (X₁₂ * v₂) i j) (fun i ↦ (X₂₂ * v₂ - v₂ * X₁₁ - A₂₂ * X₂₁) i j)
  have hWA : blockProj R p m * A = 0 := by
    ext i l; rw [blockProj_mul_fromBlocks]; cases l <;> rfl
  have hp1 : X * A = Matrix.fromBlocks (X₁₂ * v₂) (X₁₂ * A₂₂) (X₂₂ * v₂) (X₂₂ * A₂₂) := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks X]; simp [A, Matrix.fromBlocks_multiply]
  have hp2 : A * X =
      Matrix.fromBlocks 0 0 (v₂ * X₁₁ + A₂₂ * X₂₁) (v₂ * X₁₂ + A₂₂ * X₂₂) := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks X]; simp [A, Matrix.fromBlocks_multiply]
  have hXA : X * A - A * X - v * blockProj R p m = 0 := by
    ext (i | i) (j | j)
    · simp [hp1, hp2, mul_blockProj_apply, v]
    · simpa [hp1, hp2, mul_blockProj_apply] using congr_fun (congr_fun hW₂ i) j
    · simp only [Matrix.sub_apply, hp1, hp2, mul_blockProj_apply, v, Matrix.fromBlocks_apply₂₁,
        Matrix.of_apply, Matrix.add_apply, Matrix.zero_apply]; abel
    · have h0 := congr_fun (congr_fun hX₂ i) j
      simp only [Matrix.sub_apply, Matrix.zero_apply] at h0
      simp only [Matrix.sub_apply, hp1, hp2, mul_blockProj_apply, Matrix.fromBlocks_apply₂₂,
        Matrix.add_apply, Matrix.zero_apply, sub_zero]
      rw [← h0]; abel
  rcases h v A hWA hXA with ⟨_, hA⟩
  exact ⟨by ext i j; simpa [A] using congr_fun (congr_fun hA (Sum.inr i)) (Sum.inl j),
    by ext i j; simpa [A] using congr_fun (congr_fun hA (Sum.inr i)) (Sum.inr j)⟩

/-- **Block extension lemma (dual of Schur reduction)**: if `raisOp W' X'` is bijective on `Fin m`,
then `raisOp (blockProj R p m) (fromBlocks 0 W' 0 X')` is bijective on `Fin p ⊕ Fin m`. -/
theorem bijective_raisOp_step {p m : ℕ}
    {W' : Matrix (Fin p) (Fin m) R} {X' : Matrix (Fin m) (Fin m) R}
    (h : Function.Bijective (raisOp W' X')) :
    Function.Bijective (raisOp (blockProj R p m) (Matrix.fromBlocks 0 W' 0 X')) := by
  let X : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) R := Matrix.fromBlocks 0 W' 0 X'
  constructor
  · rw [← isRaisPair_iff_injective_raisOp]; intro v A hW hX
    have hAeq : A = Matrix.fromBlocks A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂ :=
      (Matrix.fromBlocks_toBlocks A).symm
    have hA : A = Matrix.fromBlocks 0 0 A.toBlocks₂₁ A.toBlocks₂₂ := by
      have h11 : A.toBlocks₁₁ = 0 := by
        ext i j; have hw := congr_fun (congr_fun hW i) (Sum.inl j)
        rw [hAeq, blockProj_mul_fromBlocks] at hw; exact hw
      have h12 : A.toBlocks₁₂ = 0 := by
        ext i j; have hw := congr_fun (congr_fun hW i) (Sum.inr j)
        rw [hAeq, blockProj_mul_fromBlocks] at hw; exact hw
      conv_lhs => rw [hAeq, h11, h12]
    have hp1 : X * A = Matrix.fromBlocks (W' * A.toBlocks₂₁) (W' * A.toBlocks₂₂)
        (X' * A.toBlocks₂₁) (X' * A.toBlocks₂₂) := by
      conv_lhs => rw [hA]; simp [X, Matrix.fromBlocks_multiply]
    have hp2 : A * X = Matrix.fromBlocks 0 0 0 (A.toBlocks₂₁ * W' + A.toBlocks₂₂ * X') := by
      conv_lhs => rw [hA]; simp [X, Matrix.fromBlocks_multiply]
    have hW2 : W' * A.toBlocks₂₂ = 0 := by
      ext i j; simpa [X, hp1, hp2, mul_blockProj_apply] using
        congr_fun (congr_fun hX (Sum.inl i)) (Sum.inr j)
    have hX2 : X' * A.toBlocks₂₂ - A.toBlocks₂₂ * X' - A.toBlocks₂₁ * W' = 0 := by
      ext i j; have hx := congr_fun (congr_fun hX (Sum.inr i)) (Sum.inr j)
      change (X * A - A * X - v * blockProj R p m) (Sum.inr i) (Sum.inr j) = 0 at hx
      simp only [Matrix.sub_apply, hp1, hp2, mul_blockProj_apply, Matrix.fromBlocks_apply₂₂,
        Matrix.add_apply, sub_zero] at hx
      change (X' * A.toBlocks₂₂) i j - (A.toBlocks₂₂ * X') i j - (A.toBlocks₂₁ * W') i j = 0
      rw [← hx]; abel
    rcases ((isRaisPair_iff_injective_raisOp W' X').mpr h.injective) _ _ hW2 hX2 with ⟨h21, h22⟩
    have hA0 : A = 0 := by rw [hA, h21, h22]; ext (i | i) (j | j) <;> rfl
    refine ⟨?_, hA0⟩
    ext (i | i) j <;> simpa [hA0, mul_blockProj_apply] using
      congr_fun (congr_fun hX _) (Sum.inl j)
  · rintro ⟨U, Y⟩
    let U₁ : Matrix (Fin p) (Fin p) R := Matrix.of fun i j ↦ U i (Sum.inl j)
    let U₂ : Matrix (Fin p) (Fin m) R := Matrix.of fun i j ↦ U i (Sum.inr j)
    obtain ⟨⟨A₂₁, A₂₂⟩, hsol⟩ := h.surjective (Y.toBlocks₁₂ + U₁ * W' + U₂ * X', Y.toBlocks₂₂)
    have hsol1 : W' * A₂₂ = Y.toBlocks₁₂ + U₁ * W' + U₂ * X' := congr_arg Prod.fst hsol
    have hsol2 : X' * A₂₂ - A₂₂ * X' - A₂₁ * W' = Y.toBlocks₂₂ := congr_arg Prod.snd hsol
    let A : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) R := Matrix.fromBlocks U₁ U₂ A₂₁ A₂₂
    let v : Matrix (Fin p ⊕ Fin m) (Fin p) R :=
      Matrix.of fun k j ↦ Sum.casesOn k
        (fun i ↦ (W' * A₂₁ - Y.toBlocks₁₁) i j) (fun i ↦ (X' * A₂₁ - Y.toBlocks₂₁) i j)
    refine ⟨(v, A), Prod.ext ?_ ?_⟩
    · change blockProj R p m * A = U; ext i l; rw [blockProj_mul_fromBlocks]; cases l <;> rfl
    · change X * A - A * X - v * blockProj R p m = Y
      have hp1 : X * A = Matrix.fromBlocks (W' * A₂₁) (W' * A₂₂) (X' * A₂₁) (X' * A₂₂) := by
        simp [X, A, Matrix.fromBlocks_multiply]
      have hp2 : A * X = Matrix.fromBlocks 0 (U₁ * W' + U₂ * X') 0 (A₂₁ * W' + A₂₂ * X') := by
        simp [X, A, Matrix.fromBlocks_multiply]
      ext (i | i) (j | j)
      · simp [hp1, hp2, mul_blockProj_apply, v]; rfl
      · simp only [Matrix.sub_apply, hp1, hp2, mul_blockProj_apply, Matrix.fromBlocks_apply₁₂,
          Matrix.add_apply, sub_zero, hsol1, Matrix.toBlocks₁₂]; abel
      · simp [hp1, hp2, mul_blockProj_apply, v]; rfl
      · have hs := congr_fun (congr_fun hsol2 i) j; simp only [Matrix.sub_apply] at hs
        simp only [Matrix.sub_apply, hp1, hp2, mul_blockProj_apply, Matrix.fromBlocks_apply₂₂,
          Matrix.add_apply, sub_zero]
        change (X' * A₂₂) i j - ((A₂₁ * W') i j + (A₂₂ * X') i j) = Y.toBlocks₂₂ i j
        rw [← hs]; abel

end BlockStep

/-! ### Canonical Frobenius functional and principal element for `p ∣ n` -/

section Forward

variable (R : Type*) [CommRing R]

/-- Canonical index splitting `Fin p ⊕ Fin (q * p) ≃ Fin ((q + 1) * p)`. -/
def blockStepEquiv (q p : ℕ) : Fin p ⊕ Fin (q * p) ≃ Fin ((q + 1) * p) :=
  finSumFinEquiv.trans (finCongr (by ring))

/-- Unfolding equation for `blockStepEquiv`. -/
theorem blockStepEquiv_def (q p : ℕ) :
    blockStepEquiv q p = finSumFinEquiv.trans (finCongr (by ring)) := rfl

/-- The canonical matrix $W_0 \in M_{p, q p}(R)$ (`[I_p | 0 | ... | 0]`). -/
def canonicalW : (q p : ℕ) → Matrix (Fin p) (Fin (q * p)) R
  | 0, _ => 0
  | q + 1, p => (blockProj R p (q * p)).submatrix id (blockStepEquiv q p).symm

/-- The canonical block upper-shift matrix $X_0 \in M_{q p, q p}(R)$. -/
def canonicalX : (q p : ℕ) → Matrix (Fin (q * p)) (Fin (q * p)) R
  | 0, _ => 0
  | q + 1, p =>
    (Matrix.fromBlocks 0 (canonicalW R q p) 0 (canonicalX q p)).submatrix
      (blockStepEquiv q p).symm (blockStepEquiv q p).symm

/-- The canonical diagonal principal matrix $\mathrm{diag}(1 \cdot I_p, \dots, q \cdot I_p)$. -/
def canonicalPrincipalMat : (q p : ℕ) → Matrix (Fin (q * p)) (Fin (q * p)) R
  | 0, _ => 0
  | q + 1, p =>
    (Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) R) 0 0
      (canonicalPrincipalMat q p + 1)).submatrix (blockStepEquiv q p).symm (blockStepEquiv q p).symm

@[simp] theorem canonicalW_zero (p : ℕ) : canonicalW R 0 p = 0 := rfl

@[simp] theorem canonicalW_succ (q p : ℕ) :
    canonicalW R (q + 1) p = (blockProj R p (q * p)).submatrix id (blockStepEquiv q p).symm := rfl

@[simp] theorem canonicalX_zero (p : ℕ) : canonicalX R 0 p = 0 := rfl

@[simp] theorem canonicalX_succ (q p : ℕ) :
    canonicalX R (q + 1) p =
      (Matrix.fromBlocks 0 (canonicalW R q p) 0 (canonicalX R q p)).submatrix
        (blockStepEquiv q p).symm (blockStepEquiv q p).symm := rfl

@[simp] theorem canonicalPrincipalMat_zero (p : ℕ) : canonicalPrincipalMat R 0 p = 0 := rfl

@[simp] theorem canonicalPrincipalMat_succ (q p : ℕ) :
    canonicalPrincipalMat R (q + 1) p =
      (Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) R) 0 0
        (canonicalPrincipalMat R q p + 1)).submatrix
        (blockStepEquiv q p).symm (blockStepEquiv q p).symm := rfl

/-- The canonical Frobenius functional $F_0$ on `AffineMatrix R (q * p) p` over any `CommRing`. -/
def canonicalFunctional (q p : ℕ) : Module.Dual R (AffineMatrix R (q * p) p) :=
  traceFunctional (canonicalW R q p) (canonicalX R q p)

@[simp] theorem canonicalFunctional_apply (q p : ℕ) (x : AffineMatrix R (q * p) p) :
    canonicalFunctional R q p x =
      (canonicalW R q p * x.vec).trace + (canonicalX R q p * x.mat).trace := rfl

/-- The explicit principal element `(0, diag(1·I_p, ..., q·I_p))` of `canonicalFunctional R q p`. -/
def canonicalPrincipal (q p : ℕ) : AffineMatrix R (q * p) p := ⟨0, canonicalPrincipalMat R q p⟩

@[simp] theorem canonicalPrincipal_vec (q p : ℕ) : (canonicalPrincipal R q p).vec = 0 := rfl

@[simp] theorem canonicalPrincipal_mat (q p : ℕ) :
    (canonicalPrincipal R q p).mat = canonicalPrincipalMat R q p := rfl

/-- 1-based block index of `i : Fin (q * p)` in the block partition `Fin (q * p) ≃ Fin q × Fin p`
induced by `blockStepEquiv`. -/
def canonicalBlockIndex : (q p : ℕ) → Fin (q * p) → ℕ
  | 0, _, i => (Nat.not_lt_zero i.val (by simpa using i.isLt)).elim
  | q + 1, p, i =>
    Sum.casesOn ((blockStepEquiv q p).symm i) (fun _ ↦ 1) (fun j ↦ canonicalBlockIndex q p j + 1)

/-- Every index `i : Fin (q * p)` has block level in `{1, ..., q}`. -/
theorem canonicalBlockIndex_mem_Icc (q p : ℕ) (i : Fin (q * p)) :
    1 ≤ canonicalBlockIndex q p i ∧ canonicalBlockIndex q p i ≤ q := by
  induction q with
  | zero => exact (Nat.not_lt_zero i.val (by simpa using i.isLt)).elim
  | succ q ih =>
    simp only [canonicalBlockIndex]
    cases (blockStepEquiv q p).symm i with
    | inl _ => exact ⟨le_rfl, Nat.succ_pos q⟩
    | inr j => obtain ⟨h1, h2⟩ := ih j; exact ⟨Nat.le_succ_of_le h1, Nat.succ_le_succ h2⟩

/-- `canonicalPrincipalMat R q p` is the diagonal matrix with diagonal entries
`(canonicalBlockIndex q p i : R)` (integer eigenvalues `1, ..., q`). -/
theorem canonicalPrincipalMat_eq_diagonal (q p : ℕ) :
    canonicalPrincipalMat R q p =
      Matrix.diagonal (fun i ↦ (canonicalBlockIndex q p i : R)) := by
  induction q with
  | zero => ext i _; exact (Nat.not_lt_zero i.val (by simpa using i.isLt)).elim
  | succ q ih =>
    ext i j
    simp only [canonicalPrincipalMat_succ, Matrix.submatrix_apply, Matrix.diagonal_apply,
      canonicalBlockIndex]
    have hij : i = j ↔ (blockStepEquiv q p).symm i = (blockStepEquiv q p).symm j :=
      (blockStepEquiv q p).symm.injective.eq_iff.symm
    simp only [hij]
    cases (blockStepEquiv q p).symm i <;> cases (blockStepEquiv q p).symm j <;>
      simp [ih, Matrix.one_apply, Matrix.diagonal_apply]
    split_ifs <;> simp

/-- The adjoint action of `canonicalPrincipal R q p` on a translation matrix unit
`(E_{ij}, 0)` scales it by the positive integer `canonicalBlockIndex q p i ∈ {1, ..., q}`. -/
theorem lie_canonicalPrincipal_single_vec (q p : ℕ) (i : Fin (q * p)) (j : Fin p) :
    ⁅canonicalPrincipal R q p,
        (⟨Matrix.single i j (1 : R), 0⟩ : AffineMatrix R (q * p) p)⁆ =
      (canonicalBlockIndex q p i : R) •
        (⟨Matrix.single i j (1 : R), 0⟩ : AffineMatrix R (q * p) p) := by
  ext a b
  · simp only [lie_vec, canonicalPrincipal_mat, canonicalPrincipal_vec,
      canonicalPrincipalMat_eq_diagonal, Matrix.mul_zero, Matrix.sub_apply, Matrix.zero_apply,
      sub_zero, smul_vec, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.single, Matrix.of_apply,
      smul_eq_mul]
    by_cases h : i = a ∧ j = b <;> [ (rcases h with ⟨rfl, rfl⟩; simp); simp [h] ]
  · simp

/-- The adjoint action of `canonicalPrincipal R q p` on a linear matrix unit `(0, E_{ij})` scales
it by the integer `(canonicalBlockIndex q p i : ℤ) - canonicalBlockIndex q p j`. -/
theorem lie_canonicalPrincipal_single_mat (q p : ℕ) (i j : Fin (q * p)) :
    ⁅canonicalPrincipal R q p,
        (⟨0, Matrix.single i j (1 : R)⟩ : AffineMatrix R (q * p) p)⁆ =
      (((canonicalBlockIndex q p i : ℤ) - (canonicalBlockIndex q p j : ℤ) : ℤ) : R) •
        (⟨0, Matrix.single i j (1 : R)⟩ : AffineMatrix R (q * p) p) := by
  ext a b
  · simp
  · simp only [lie_mat, canonicalPrincipal_mat, canonicalPrincipalMat_eq_diagonal, smul_mat,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.single,
      Matrix.of_apply, smul_eq_mul, Int.cast_sub, Int.cast_natCast]
    by_cases h : i = a ∧ j = b <;> [ (rcases h with ⟨rfl, rfl⟩; simp); simp [h] ]

private theorem canonical_spec (q p : ℕ) :
    Function.Bijective (raisOp (canonicalW R q p) (canonicalX R q p)) ∧
    canonicalW R q p * canonicalPrincipalMat R q p = canonicalW R q p ∧
    canonicalX R q p * canonicalPrincipalMat R q p -
      canonicalPrincipalMat R q p * canonicalX R q p = canonicalX R q p := by
  induction q with
  | zero =>
    have h0 : ∀ i : Fin (0 * p), False := fun i ↦ Nat.not_lt_zero i.val (by simpa using i.isLt)
    refine ⟨⟨fun _ _ _ ↦ Prod.ext (by ext i _; exact (h0 i).elim) (by ext i _; exact (h0 i).elim),
      fun _ ↦ ⟨0, Prod.ext (by ext _ j; exact (h0 j).elim) (by ext i _; exact (h0 i).elim)⟩⟩,
      by ext _ j; exact (h0 j).elim, by ext i _; exact (h0 i).elim⟩
  | succ q ih =>
    rcases ih with ⟨hbij, hWE, hXE⟩
    let e := blockStepEquiv q p
    let W := canonicalW R q p; let X := canonicalX R q p; let E := canonicalPrincipalMat R q p
    refine ⟨?_, ?_, ?_⟩
    · rw [canonicalW_succ, canonicalX_succ]
      exact bijective_raisOp_reindex (bijective_raisOp_step hbij) e
    · rw [canonicalW_succ, canonicalPrincipalMat_succ, Matrix.submatrix_mul_equiv]
      congr 1; ext i l; rw [blockProj_mul_fromBlocks]; cases l <;> simp [Matrix.one_apply]
    · rw [canonicalX_succ, canonicalPrincipalMat_succ, Matrix.submatrix_mul_equiv,
        Matrix.submatrix_mul_equiv]
      have hcomm : Matrix.fromBlocks 0 W 0 X *
            Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) R) 0 0 (E + 1) -
          Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) R) 0 0 (E + 1) *
            Matrix.fromBlocks 0 W 0 X = Matrix.fromBlocks 0 W 0 X := by
        simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, zero_add,
          add_zero, Matrix.one_mul]
        ext (i | i) (j | j)
        · simp
        · simp only [Matrix.sub_apply, Matrix.fromBlocks_apply₁₂, Matrix.mul_add, Matrix.mul_one,
            Matrix.add_apply]; rw [hWE]; abel
        · simp
        · simp only [Matrix.sub_apply, Matrix.fromBlocks_apply₂₂, Matrix.mul_add, Matrix.add_mul,
            Matrix.mul_one, Matrix.one_mul, Matrix.add_apply]
          have h0 : (X * E) i j - (E * X) i j = X i j := by
            simpa [Matrix.sub_apply] using congr_fun (congr_fun hXE i) j
          rw [← h0]; abel
      exact congr_arg (fun M : Matrix _ _ R ↦ M.submatrix e.symm e.symm) hcomm

/-- Over any commutative ring `R`, `(canonicalW R q p, canonicalX R q p)` is a Raïs pair. -/
theorem isRaisPair_canonical (q p : ℕ) : IsRaisPair (canonicalW R q p) (canonicalX R q p) :=
  (isRaisPair_iff_injective_raisOp _ _).mpr (canonical_spec R q p).1.injective

/-- Over any commutative ring `R`, the Kirillov form of `canonicalFunctional R q p` is bijective. -/
theorem kirillovForm_canonicalFunctional_bijective (q p : ℕ) :
    Function.Bijective (canonicalFunctional R q p).kirillovForm :=
  (bijective_kirillovForm_traceFunctional_iff _ _).mpr (canonical_spec R q p).1

/-- `canonicalPrincipal R q p` satisfies the principal element equation `B_{F_0}(e, -) = F_0`
over any commutative ring `R`. -/
theorem kirillovForm_canonicalFunctional_canonicalPrincipal (q p : ℕ) :
    (canonicalFunctional R q p).kirillovForm (canonicalPrincipal R q p) =
      canonicalFunctional R q p := by
  rw [canonicalFunctional, kirillovForm_traceFunctional, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]
  change dualEquiv R (q * p) p (raisMap (canonicalW R q p) (canonicalX R q p)
    (canonicalPrincipal R q p)) = dualEquiv R (q * p) p (canonicalW R q p, canonicalX R q p)
  congr 1; refine Prod.ext (canonical_spec R q p).2.1 ?_
  simpa [raisMap_apply] using (canonical_spec R q p).2.2

/-- Pointwise form of the principal element equation: `F_0([e, y]) = F_0(y)`. -/
theorem canonicalFunctional_lie_canonicalPrincipal (q p : ℕ) (y : AffineMatrix R (q * p) p) :
    canonicalFunctional R q p ⁅canonicalPrincipal R q p, y⁆ = canonicalFunctional R q p y := by
  rw [← Module.Dual.kirillovForm_apply]
  exact LinearMap.congr_fun (kirillovForm_canonicalFunctional_canonicalPrincipal R q p) y

/-- `canonicalPrincipal R q p` is the unique element satisfying `B_{F_0}(x, -) = F_0`. -/
theorem eq_canonicalPrincipal_of_kirillovForm_eq (q p : ℕ) {x : AffineMatrix R (q * p) p}
    (hx : (canonicalFunctional R q p).kirillovForm x = canonicalFunctional R q p) :
    x = canonicalPrincipal R q p :=
  (kirillovForm_canonicalFunctional_bijective R q p).injective
    (hx.trans (kirillovForm_canonicalFunctional_canonicalPrincipal R q p).symm)

/-- Over any commutative ring `R`, if `p ∣ n`, then `AffineMatrix R n p` admits a linear
functional `F` with bijective Kirillov form together with its explicit principal element `e`. -/
theorem exists_bijective_kirillovForm_and_principal_of_dvd {n p : ℕ} (hdvd : p ∣ n) :
    ∃ (F : Module.Dual R (AffineMatrix R n p)) (e : AffineMatrix R n p),
      Function.Bijective F.kirillovForm ∧ F.kirillovForm e = F := by
  obtain ⟨q, rfl⟩ := hdvd
  let φ : AffineMatrix R (q * p) p ≃ₗ⁅R⁆ AffineMatrix R (p * q) p :=
    reindexLieEquiv (finCongr (mul_comm q p))
  let F : Module.Dual R (AffineMatrix R (p * q) p) :=
    (canonicalFunctional R q p).comp φ.symm.toLinearEquiv.toLinearMap
  refine ⟨F, φ (canonicalPrincipal R q p), ?_, ?_⟩
  · have hker : F.kirillovForm =
        ((LinearEquiv.dualMap φ.symm.toLinearEquiv).toLinearMap.comp
          (canonicalFunctional R q p).kirillovForm).comp φ.symm.toLinearEquiv.toLinearMap := by
      ext x y
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.dualMap_apply,
        Module.Dual.kirillovForm_apply, F, LieEquiv.coe_toLinearEquiv]
      exact congr_arg (canonicalFunctional R q p) (φ.symm.map_lie x y)
    rw [hker]
    exact ((LinearEquiv.dualMap φ.symm.toLinearEquiv).bijective.comp
      (kirillovForm_canonicalFunctional_bijective R q p)).comp φ.symm.bijective
  · ext y; simp only [F, Module.Dual.kirillovForm_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LieEquiv.coe_toLinearEquiv]
    rw [φ.symm.map_lie, LieEquiv.symm_apply_apply, canonicalFunctional_lie_canonicalPrincipal]

/-- Over any commutative ring `R`, if `p ∣ n`, then `AffineMatrix R n p` admits a linear
functional with bijective Kirillov form. -/
theorem exists_bijective_kirillovForm_of_dvd {n p : ℕ} (hdvd : p ∣ n) :
    ∃ F : Module.Dual R (AffineMatrix R n p), Function.Bijective F.kirillovForm :=
  let ⟨F, _, hF, _⟩ := exists_bijective_kirillovForm_and_principal_of_dvd R hdvd; ⟨F, hF⟩

end Forward

/-! ### Converse direction and Raïs' theorem over any field -/

section Converse

/-- Over any nontrivial commutative ring `R`, a Raïs pair `(W, X)` with `n > 0` forces `p > 0`. -/
theorem IsRaisPair.pos_of_pos {R : Type*} [CommRing R] [Nontrivial R] {n p : ℕ}
    {W : Matrix (Fin p) (Fin n) R} {X : Matrix (Fin n) (Fin n) R}
    (hn : 0 < n) (h : IsRaisPair W X) : 0 < p := by
  by_contra hp
  have hp0 : p = 0 := Nat.eq_zero_of_not_pos hp; subst hp0
  have h1 : (1 : Matrix (Fin n) (Fin n) R) = 0 :=
    (h 0 1 (by ext i _; exact i.elim0) (by simp)).2
  simpa using congr_fun (congr_fun h1 ⟨0, hn⟩) ⟨0, hn⟩

/-- Over any commutative ring `R`, if `(W, X)` is a Raïs pair with `n > 0`, then the rows of `W`
are linearly independent in `Fin n → R`. -/
theorem IsRaisPair.linearIndependent_rows {R : Type*} [CommRing R] {n p : ℕ}
    {W : Matrix (Fin p) (Fin n) R} {X : Matrix (Fin n) (Fin n) R}
    (hn : 0 < n) (h : IsRaisPair W X) :
    LinearIndependent R (fun i : Fin p ↦ W i) := by
  rw [Fintype.linearIndependent_iff]; intro u hu
  let i0 : Fin n := ⟨0, hn⟩
  let v : Matrix (Fin n) (Fin p) R := Matrix.of fun i j ↦ if i = i0 then u j else 0
  have hvW : v * W = 0 := by
    ext i k; rw [Matrix.mul_apply]
    by_cases hi : i = i0
    · simpa [v, hi, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congr_fun hu k
    · simp [v, hi]
  have hv0 : v = 0 := (h v 0 (Matrix.mul_zero W) (by simp [hvW])).1
  intro j; simpa [v] using congr_fun (congr_fun hv0 i0) j

section FieldConverse

variable {K : Type*} [Field K]

/-- Over a field `K`, a Raïs pair `(W, X)` with `n > 0` forces `p ≤ n`. -/
theorem IsRaisPair.le_of_pos {n p : ℕ} {W : Matrix (Fin p) (Fin n) K}
    {X : Matrix (Fin n) (Fin n) K} (hn : 0 < n) (h : IsRaisPair W X) : p ≤ n := by
  simpa [Module.finrank_fin_fun] using (h.linearIndependent_rows hn).fintype_card_le_finrank

private lemma exists_row_completion {n p : ℕ} {W : Matrix (Fin p) (Fin n) K}
    (hli : LinearIndependent K (fun i : Fin p ↦ W i)) :
    ∃ (P : Matrix (Fin p ⊕ Fin (n - p)) (Fin n) K)
      (Q : Matrix (Fin n) (Fin p ⊕ Fin (n - p)) K),
      P * Q = 1 ∧ Q * P = 1 ∧ W * Q = blockProj K p (n - p) := by
  let S : Submodule K (Fin n → K) := Submodule.span K (Set.range fun i : Fin p ↦ W i)
  let bS : Module.Basis (Fin p) K S := Module.Basis.span hli
  obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
  have hfinS : Module.finrank K S = p := by rw [Module.finrank_eq_card_basis bS, Fintype.card_fin]
  have hsum : Module.finrank K S + Module.finrank K T = n := by
    rw [Submodule.finrank_add_eq_of_isCompl hST, Module.finrank_fin_fun]
  let bT : Module.Basis (Fin (n - p)) K T := Module.finBasisOfFinrankEq K T (by omega)
  let eSum := LinearEquiv.sumArrowLequivProdArrow (Fin p) (Fin (n - p)) K K
  let e := (eSum.trans (LinearEquiv.prodCongr bS.equivFun.symm bT.equivFun.symm)).trans
    (Submodule.prodEquivOfIsCompl S T hST)
  let P : Matrix (Fin p ⊕ Fin (n - p)) (Fin n) K := (LinearMap.toMatrix' e.toLinearMap)ᵀ
  let Q : Matrix (Fin n) (Fin p ⊕ Fin (n - p)) K := (LinearMap.toMatrix' e.symm.toLinearMap)ᵀ
  have hPQ : P * Q = 1 := by
    rw [← Matrix.transpose_mul, ← LinearMap.toMatrix'_comp,
      show e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id by ext x; simp,
      LinearMap.toMatrix'_id, Matrix.transpose_one]
  have hQP : Q * P = 1 := by
    rw [← Matrix.transpose_mul, ← LinearMap.toMatrix'_comp,
      show e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id by ext x; simp,
      LinearMap.toMatrix'_id, Matrix.transpose_one]
  have hProw : ∀ (i : Fin p) (a : Fin n), P (Sum.inl i) a = W i a := by
    intro i a; change LinearMap.toMatrix' e.toLinearMap a (Sum.inl i) = W i a
    rw [LinearMap.toMatrix'_apply]
    have hsum1 : eSum (Pi.single (Sum.inl i) (1 : K)) = (Pi.single i (1 : K), 0) := by
      ext k <;> simp [eSum, Pi.single_apply]
    have hb : bS.equivFun.symm (Pi.single i (1 : K)) = bS i := by
      apply bS.equivFun.injective; ext j; simp [Pi.single_apply, eq_comm]
    have he1 : e (Pi.single (Sum.inl i) (1 : K)) = W i := by
      simp only [e, LinearEquiv.trans_apply, hsum1, LinearEquiv.prodCongr_apply, map_zero,
        Submodule.coe_prodEquivOfIsCompl', ZeroMemClass.coe_zero, add_zero, hb, bS]
      exact congr_arg Subtype.val (Module.Basis.span_apply hli i)
    exact congr_fun he1 a
  refine ⟨P, Q, hPQ, hQP, ?_⟩
  ext i l
  have hmul : (W * Q) i l = (P * Q) (Sum.inl i) l := by
    simp only [Matrix.mul_apply]; exact Finset.sum_congr rfl fun a _ ↦ by rw [hProw i a]
  rw [hmul, hPQ, Matrix.one_apply]; cases l <;> simp

/-- Over any field `K`, if `(W, X)` is a Raïs pair of size `(n, p)`, then `p ∣ n`. -/
theorem dvd_of_isRaisPair {n p : ℕ} {W : Matrix (Fin p) (Fin n) K}
    {X : Matrix (Fin n) (Fin n) K} (h : IsRaisPair W X) : p ∣ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0; exact dvd_zero p
    · have hn : 0 < n := Nat.pos_of_ne_zero hn0
      have hp_pos : 0 < p := h.pos_of_pos hn
      have hp_le : p ≤ n := h.le_of_pos hn
      obtain ⟨P, Q, hPQ, hQP, hWQ⟩ := exists_row_completion (h.linearIndependent_rows hn)
      have hsub : p ∣ n - p := ih (n - p) (by omega) ((h.conj hPQ hQP).schurReduction hWQ)
      rw [show n = (n - p) + p by omega]; exact Nat.dvd_add hsub (dvd_refl p)

/-- Over any field `K`, if `AffineMatrix K n p` admits a linear functional with injective
Kirillov form, then `p ∣ n`. -/
theorem dvd_of_exists_injective_kirillovForm {n p : ℕ}
    (h : ∃ F : Module.Dual K (AffineMatrix K n p), Function.Injective F.kirillovForm) :
    p ∣ n := by
  obtain ⟨F, hF⟩ := h
  obtain ⟨_, _, hpair⟩ := exists_bijective_kirillovForm_iff_exists_isRaisPair.mp
    ⟨F, (bijective_kirillovForm_iff_injective F).mpr hF⟩
  exact dvd_of_isRaisPair hpair

/-- Over any field `K`, if `AffineMatrix K n p` admits a linear functional with bijective
Kirillov form, then `p ∣ n`. -/
theorem dvd_of_exists_bijective_kirillovForm {n p : ℕ}
    (h : ∃ F : Module.Dual K (AffineMatrix K n p), Function.Bijective F.kirillovForm) :
    p ∣ n :=
  dvd_of_exists_injective_kirillovForm (let ⟨F, hF⟩ := h; ⟨F, hF.injective⟩)

/-- **Raïs' Theorem (injective version)**: over any field `K` and for all `n, p : ℕ`,
`AffineMatrix K n p` admits a functional with injective Kirillov form iff `p ∣ n`. -/
theorem exists_injective_kirillovForm_iff_dvd (n p : ℕ) :
    (∃ F : Module.Dual K (AffineMatrix K n p), Function.Injective F.kirillovForm) ↔ p ∣ n :=
  ⟨dvd_of_exists_injective_kirillovForm, fun hdvd ↦
    let ⟨F, hF⟩ := exists_bijective_kirillovForm_of_dvd K hdvd; ⟨F, hF.injective⟩⟩

/-- **Raïs' Theorem**: over any field `K` and for all `n, p : ℕ`, `AffineMatrix K n p` admits a
linear functional with bijective Kirillov form if and only if `p ∣ n`. -/
theorem exists_bijective_kirillovForm_iff_dvd (n p : ℕ) :
    (∃ F : Module.Dual K (AffineMatrix K n p), Function.Bijective F.kirillovForm) ↔ p ∣ n :=
  ⟨dvd_of_exists_bijective_kirillovForm, exists_bijective_kirillovForm_of_dvd K⟩

end FieldConverse

end Converse

/-! ### Positive and negative witnesses -/

section Witnesses

/-- Over any nontrivial commutative ring `R`, `AffineMatrix R n 0` has a nonzero central element
`(0, I_n)` whenever `0 < n`, so no linear functional has injective Kirillov form. -/
theorem not_exists_injective_kirillovForm_of_zero {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} (hn : 0 < n) :
    ¬ ∃ F : Module.Dual R (AffineMatrix R n 0), Function.Injective F.kirillovForm := by
  rintro ⟨F, hF⟩
  let z : AffineMatrix R n 0 := ⟨0, 1⟩
  have hz0 : F.kirillovForm z = 0 := by
    ext y; have hlie : ⁅z, y⁆ = 0 := AffineMatrix.ext (by ext _ j; exact j.elim0) (by simp [z])
    simp [hlie]
  have hz_eq : z = 0 := hF (hz0.trans (map_zero F.kirillovForm).symm)
  simpa [z] using congr_fun (congr_fun (congr_arg mat hz_eq) ⟨0, hn⟩) ⟨0, hn⟩

/-- Positive witness `(n, p) = (2, 1)`: Frobenius over any commutative ring `R`. -/
theorem exists_bijective_kirillovForm_two_one (R : Type*) [CommRing R] :
    ∃ F : Module.Dual R (AffineMatrix R 2 1), Function.Bijective F.kirillovForm :=
  exists_bijective_kirillovForm_of_dvd R (one_dvd 2)

/-- Positive witness `(n, p) = (2, 2)`: Frobenius over any commutative ring `R`. -/
theorem exists_bijective_kirillovForm_two_two (R : Type*) [CommRing R] :
    ∃ F : Module.Dual R (AffineMatrix R 2 2), Function.Bijective F.kirillovForm :=
  exists_bijective_kirillovForm_of_dvd R (dvd_refl 2)

/-- Positive witness `(n, p) = (4, 2)`: Frobenius over any commutative ring `R`. -/
theorem exists_bijective_kirillovForm_four_two (R : Type*) [CommRing R] :
    ∃ F : Module.Dual R (AffineMatrix R 4 2), Function.Bijective F.kirillovForm :=
  exists_bijective_kirillovForm_of_dvd R ⟨2, rfl⟩

/-- Negative witness `(n, p) = (2, 0)`: not Frobenius over any nontrivial commutative ring `R`. -/
theorem not_exists_bijective_kirillovForm_two_zero (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ ∃ F : Module.Dual R (AffineMatrix R 2 0), Function.Bijective F.kirillovForm := by
  rintro ⟨F, hF⟩
  exact not_exists_injective_kirillovForm_of_zero (R := R) (by omega) ⟨F, hF.injective⟩

/-- Negative witness `(n, p) = (3, 2)`: not Frobenius over any field `K`. -/
theorem not_exists_bijective_kirillovForm_three_two (K : Type*) [Field K] :
    ¬ ∃ F : Module.Dual K (AffineMatrix K 3 2), Function.Bijective F.kirillovForm := by
  rw [exists_bijective_kirillovForm_iff_dvd]; decide

/-- Positive witness for `IsRaisPair`: `(2, 1)` admits a Raïs pair over any commutative ring `R`. -/
theorem exists_isRaisPair_two_one (R : Type*) [CommRing R] :
    ∃ (W : Matrix (Fin 1) (Fin 2) R) (X : Matrix (Fin 2) (Fin 2) R), IsRaisPair W X :=
  ⟨canonicalW R 2 1, canonicalX R 2 1, isRaisPair_canonical R 2 1⟩

/-- Negative witness for `IsRaisPair`: `(2, 0)` admits no Raïs pair over any nontrivial
commutative ring `R`. -/
theorem not_exists_isRaisPair_two_zero (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ ∃ (W : Matrix (Fin 0) (Fin 2) R) (X : Matrix (Fin 2) (Fin 2) R), IsRaisPair W X := by
  rintro ⟨W, X, h⟩; exact Nat.not_lt_zero 0 (h.pos_of_pos (by omega))

/-- Negative witness for `IsRaisPair`: `(3, 2)` admits no Raïs pair over any field `K`. -/
theorem not_exists_isRaisPair_three_two (K : Type*) [Field K] :
    ¬ ∃ (W : Matrix (Fin 2) (Fin 3) K) (X : Matrix (Fin 3) (Fin 3) K), IsRaisPair W X := by
  rintro ⟨W, X, h⟩; exact absurd (dvd_of_isRaisPair h) (by decide)

end Witnesses

end AffineMatrix

end LieAlgebra
