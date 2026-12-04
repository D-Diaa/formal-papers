module

public import TauCeti.NumberTheory.BinaryQuadraticForm.Basic

/-!
# Bhargava Cubes, Matrix-Pair Binary Quadratic Forms, and Coordinate Contractions

This module introduces the negative-determinant binary quadratic form
`Q_{U, V}(x, y) = -det(x • U + y • V)` attached to an ordered pair `(U, V)` of `2 × 2` matrices
over a commutative ring `R`, together with the `R`-module `TauCeti.BhargavaCube R` of
`2 × 2 × 2` Bhargava cubes, coordinate slicings `slicePair`, axis permutations `permAxes`,
entrywise ring-homomorphism functoriality `map`, and bilinear index contraction `contract01`.

## Main declarations

* `TauCeti.BinaryQuadraticForm.ofMatrixPair`, `eval_ofMatrixPair`, `ofMatrixPair_transpose`,
  `ofMatrixPair_map`, `ofMatrixPair_mul_left`, `ofMatrixPair_mul_right`,
  `ofMatrixPair_mul_left_sl2`, `ofMatrixPair_mul_right_sl2`, `ofMatrixPair_adjugate`:
  negative-determinant binary quadratic form of a `2 × 2` matrix pair, determinant evaluation,
  and transformation laws under transposition, ring homomorphisms, and `SL(2, R)`.
* `TauCeti.BhargavaCube`, `BhargavaCube.equivFun`, `BhargavaCube.ofOctuple`,
  `BhargavaCube.slicePair`, `BhargavaCube.permAxes`: the `2 × 2 × 2` cube carrier, octuple
  constructor, coordinate slice pairs `(U^{(d)}_A, V^{(d)}_A)`, and axis permutations.
* `BhargavaCube.instAddCommMonoid`, `BhargavaCube.instAddCommGroup`, `BhargavaCube.addEquivFun`,
  `BhargavaCube.instModule`, `BhargavaCube.map`, `BhargavaCube.contract01`: entrywise `R`-module
  structure, base change along ring homomorphisms, and bilinear `(0, 1)`-contraction.
-/

public section

open Matrix
open scoped MatrixGroups

namespace TauCeti

/-! ### Negative-determinant binary quadratic forms of `2 × 2` matrix pairs -/

namespace BinaryQuadraticForm

section MatrixPair

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The negative-determinant binary quadratic form `Q_{U, V}(x, y) = -det(x • U + y • V)` attached
to an ordered pair `(U, V)` of `2 × 2` matrices over a commutative ring `R`. -/
def ofMatrixPair (U V : Matrix (Fin 2) (Fin 2) R) : BinaryQuadraticForm R where
  a := -U.det
  b := -(U 0 0 * V 1 1 + U 1 1 * V 0 0 - U 0 1 * V 1 0 - U 1 0 * V 0 1)
  c := -V.det

/-- Definitional formula for `ofMatrixPair`. -/
theorem ofMatrixPair_def (U V : Matrix (Fin 2) (Fin 2) R) :
    ofMatrixPair U V =
      ⟨-U.det, -(U 0 0 * V 1 1 + U 1 1 * V 0 0 - U 0 1 * V 1 0 - U 1 0 * V 0 1), -V.det⟩ := by
  rfl

/-- Leading coefficient of `ofMatrixPair U V` equals `-U.det`. -/
@[simp, grind =] theorem ofMatrixPair_a (U V : Matrix (Fin 2) (Fin 2) R) :
    (ofMatrixPair U V).a = -U.det := by rfl

/-- Middle coefficient of `ofMatrixPair U V` equals
`-(U 0 0 * V 1 1 + U 1 1 * V 0 0 - U 0 1 * V 1 0 - U 1 0 * V 0 1)`. -/
@[simp, grind =] theorem ofMatrixPair_b (U V : Matrix (Fin 2) (Fin 2) R) :
    (ofMatrixPair U V).b = -(U 0 0 * V 1 1 + U 1 1 * V 0 0 - U 0 1 * V 1 0 - U 1 0 * V 0 1) := by
  rfl

/-- Third coefficient of `ofMatrixPair U V` equals `-V.det`. -/
@[simp, grind =] theorem ofMatrixPair_c (U V : Matrix (Fin 2) (Fin 2) R) :
    (ofMatrixPair U V).c = -V.det := by rfl

/-- The matrix-pair binary quadratic form of `(0, 0)` is `0`. -/
@[simp] theorem ofMatrixPair_zero :
    ofMatrixPair (0 : Matrix (Fin 2) (Fin 2) R) 0 = 0 := by
  ext <;> simp

/-- Evaluating `ofMatrixPair U V` at `(x, y)` computes `-det(x • U + y • V)`. -/
theorem eval_ofMatrixPair (U V : Matrix (Fin 2) (Fin 2) R) (x y : R) :
    (ofMatrixPair U V).eval x y = -(x • U + y • V).det := by
  rw [eval_def, ofMatrixPair_a, ofMatrixPair_b, ofMatrixPair_c,
    det_fin_two, det_fin_two, det_fin_two]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Transposing both matrices in a pair `(U, V)` leaves `ofMatrixPair U V` unchanged. -/
@[simp] theorem ofMatrixPair_transpose (U V : Matrix (Fin 2) (Fin 2) R) :
    ofMatrixPair U.transpose V.transpose = ofMatrixPair U V := by
  ext
  · simp [det_transpose]
  · simp; ring
  · simp [det_transpose]

/-- Mapping matrix entries along a ring homomorphism `φ : R →+* S` commutes with `ofMatrixPair`. -/
@[simp] theorem ofMatrixPair_map (φ : R →+* S) (U V : Matrix (Fin 2) (Fin 2) R) :
    (ofMatrixPair U V).map φ = ofMatrixPair (U.map φ) (V.map φ) := by
  ext <;> simp [RingHom.map_det]

/-- Left-multiplying both matrices by `M : Matrix (Fin 2) (Fin 2) R` scales `ofMatrixPair U V`
by `M.det`. -/
theorem ofMatrixPair_mul_left (M U V : Matrix (Fin 2) (Fin 2) R) :
    ofMatrixPair (M * U) (M * V) = M.det • ofMatrixPair U V := by
  ext
  · simp [det_mul, smul_eq_mul]
  · simp only [ofMatrixPair_b, smul_b', smul_eq_mul, det_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two]
    ring
  · simp [det_mul, smul_eq_mul]

/-- Right-multiplying both matrices by `M : Matrix (Fin 2) (Fin 2) R` scales `ofMatrixPair U V`
by `M.det`. -/
theorem ofMatrixPair_mul_right (M U V : Matrix (Fin 2) (Fin 2) R) :
    ofMatrixPair (U * M) (V * M) = M.det • ofMatrixPair U V := by
  ext
  · simp [det_mul, smul_eq_mul, mul_comm]
  · simp only [ofMatrixPair_b, smul_b', smul_eq_mul, det_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two]
    ring
  · simp [det_mul, smul_eq_mul, mul_comm]

/-- Left-multiplying both matrices in `(U, V)` by `γ ∈ SL(2, R)` leaves `ofMatrixPair U V`
invariant. -/
@[simp] theorem ofMatrixPair_mul_left_sl2 (γ : SL(2, R)) (U V : Matrix (Fin 2) (Fin 2) R) :
    ofMatrixPair ((γ : Matrix (Fin 2) (Fin 2) R) * U)
      ((γ : Matrix (Fin 2) (Fin 2) R) * V) = ofMatrixPair U V := by
  rw [ofMatrixPair_mul_left, γ.prop, one_smul]

/-- Right-multiplying both matrices in `(U, V)` by `γ ∈ SL(2, R)` leaves `ofMatrixPair U V`
invariant. -/
@[simp] theorem ofMatrixPair_mul_right_sl2 (γ : SL(2, R)) (U V : Matrix (Fin 2) (Fin 2) R) :
    ofMatrixPair (U * (γ : Matrix (Fin 2) (Fin 2) R))
      (V * (γ : Matrix (Fin 2) (Fin 2) R)) = ofMatrixPair U V := by
  rw [ofMatrixPair_mul_right, γ.prop, one_smul]

/-- Transforming `(U, V)` by the adjugate linear combination `(s U - r V, -q U + p V)` of
`γ = !![p, q; r, s] ∈ SL(2, R)` acts on `ofMatrixPair U V` by `γ • ofMatrixPair U V`. -/
theorem ofMatrixPair_adjugate (γ : SL(2, R)) (U V : Matrix (Fin 2) (Fin 2) R) :
    ofMatrixPair (γ 1 1 • U - γ 1 0 • V) (-γ 0 1 • U + γ 0 0 • V) =
      γ • ofMatrixPair U V := by
  ext <;>
    simp only [ofMatrixPair_a, ofMatrixPair_b, ofMatrixPair_c, smul_a, smul_b, smul_c,
      det_fin_two, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul] <;>
    ring

end MatrixPair

end BinaryQuadraticForm

/-! ### `2 × 2 × 2` Bhargava cubes, coordinate slicings, and axis permutations -/

/-- A `2 × 2 × 2` Bhargava cube `A = (x_{ijk})_{i, j, k ∈ {0, 1}}` with entries in `R`. -/
structure BhargavaCube (R : Type*) where
  /-- The underlying `2 × 2 × 2` coordinate array of the cube. -/
  toFun : Fin 2 → Fin 2 → Fin 2 → R

namespace BhargavaCube

section Basic

variable {R : Type*}

/-- Coercion of a Bhargava cube to its coordinate function `Fin 2 → Fin 2 → Fin 2 → R`. -/
instance instCoeFun : CoeFun (BhargavaCube R) (fun _ ↦ Fin 2 → Fin 2 → Fin 2 → R) where
  coe := BhargavaCube.toFun

/-- Two Bhargava cubes are equal when all eight coordinate entries agree. -/
@[ext]
theorem ext {A B : BhargavaCube R} (h : ∀ i j k, A i j k = B i j k) : A = B := by
  cases A; cases B
  congr
  funext i j k
  exact h i j k

/-- Evaluating a constructed Bhargava cube `⟨f⟩` at `(i, j, k)` yields `f i j k`. -/
@[simp] theorem mk_apply (f : Fin 2 → Fin 2 → Fin 2 → R) (i j k : Fin 2) :
    (⟨f⟩ : BhargavaCube R) i j k = f i j k := by rfl

/-- Equivalence between `BhargavaCube R` and coordinate arrays `Fin 2 → Fin 2 → Fin 2 → R`. -/
@[expose, simps]
def equivFun : BhargavaCube R ≃ (Fin 2 → Fin 2 → Fin 2 → R) where
  toFun A := A.toFun
  invFun f := ⟨f⟩

/-- Decidable equality on `BhargavaCube R` induced from decidable equality on `R`. -/
instance instDecidableEq [DecidableEq R] : DecidableEq (BhargavaCube R) :=
  fun A B ↦ decidable_of_iff (∀ i j k, A i j k = B i j k)
    ⟨BhargavaCube.ext, fun h i j k ↦ by rw [h]⟩

/-- Construct a `2 × 2 × 2` Bhargava cube from its eight entries
`(x_{000}, x_{001}, x_{010}, x_{011}, x_{100}, x_{101}, x_{110}, x_{111})` in lexicographic
order. -/
def ofOctuple (x000 x001 x010 x011 x100 x101 x110 x111 : R) : BhargavaCube R where
  toFun i j k :=
    if i = 0 then
      if j = 0 then (if k = 0 then x000 else x001) else (if k = 0 then x010 else x011)
    else
      if j = 0 then (if k = 0 then x100 else x101) else (if k = 0 then x110 else x111)

/-- Entrywise definitional formula for `ofOctuple`. -/
theorem ofOctuple_def (x000 x001 x010 x011 x100 x101 x110 x111 : R) (i j k : Fin 2) :
    ofOctuple x000 x001 x010 x011 x100 x101 x110 x111 i j k =
      if i = 0 then
        if j = 0 then (if k = 0 then x000 else x001) else (if k = 0 then x010 else x011)
      else
        if j = 0 then (if k = 0 then x100 else x101) else (if k = 0 then x110 else x111) := by
  rfl

/-- The `(0, 0, 0)` entry of `ofOctuple` is `x000`. -/
@[simp, grind =] theorem ofOctuple_zero_zero_zero (x000 x001 x010 x011 x100 x101 x110 x111 : R) :
    ofOctuple x000 x001 x010 x011 x100 x101 x110 x111 0 0 0 = x000 := by rfl

/-- The `(0, 0, 1)` entry of `ofOctuple` is `x001`. -/
@[simp, grind =] theorem ofOctuple_zero_zero_one (x000 x001 x010 x011 x100 x101 x110 x111 : R) :
    ofOctuple x000 x001 x010 x011 x100 x101 x110 x111 0 0 1 = x001 := by rfl

/-- The `(0, 1, 0)` entry of `ofOctuple` is `x010`. -/
@[simp, grind =] theorem ofOctuple_zero_one_zero (x000 x001 x010 x011 x100 x101 x110 x111 : R) :
    ofOctuple x000 x001 x010 x011 x100 x101 x110 x111 0 1 0 = x010 := by rfl

/-- The `(0, 1, 1)` entry of `ofOctuple` is `x011`. -/
@[simp, grind =] theorem ofOctuple_zero_one_one (x000 x001 x010 x011 x100 x101 x110 x111 : R) :
    ofOctuple x000 x001 x010 x011 x100 x101 x110 x111 0 1 1 = x011 := by rfl

/-- The `(1, 0, 0)` entry of `ofOctuple` is `x100`. -/
@[simp, grind =] theorem ofOctuple_one_zero_zero (x000 x001 x010 x011 x100 x101 x110 x111 : R) :
    ofOctuple x000 x001 x010 x011 x100 x101 x110 x111 1 0 0 = x100 := by rfl

/-- The `(1, 0, 1)` entry of `ofOctuple` is `x101`. -/
@[simp, grind =] theorem ofOctuple_one_zero_one (x000 x001 x010 x011 x100 x101 x110 x111 : R) :
    ofOctuple x000 x001 x010 x011 x100 x101 x110 x111 1 0 1 = x101 := by rfl

/-- The `(1, 1, 0)` entry of `ofOctuple` is `x110`. -/
@[simp, grind =] theorem ofOctuple_one_one_zero (x000 x001 x010 x011 x100 x101 x110 x111 : R) :
    ofOctuple x000 x001 x010 x011 x100 x101 x110 x111 1 1 0 = x110 := by rfl

/-- The `(1, 1, 1)` entry of `ofOctuple` is `x111`. -/
@[simp, grind =] theorem ofOctuple_one_one_one (x000 x001 x010 x011 x100 x101 x110 x111 : R) :
    ofOctuple x000 x001 x010 x011 x100 x101 x110 x111 1 1 1 = x111 := by rfl

/-- Reassembling the eight entries of `A` via `ofOctuple` recovers `A`. -/
@[simp] theorem ofOctuple_eta (A : BhargavaCube R) :
    ofOctuple (A 0 0 0) (A 0 0 1) (A 0 1 0) (A 0 1 1)
      (A 1 0 0) (A 1 0 1) (A 1 1 0) (A 1 1 1) = A := by
  ext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

/-- The ordered pair `(U^{(d)}_A, V^{(d)}_A)` of `2 × 2` slice matrices of `A` along coordinate
direction `d ∈ {0, 1, 2}`. -/
def slicePair (d : Fin 3) (A : BhargavaCube R) :
    Matrix (Fin 2) (Fin 2) R × Matrix (Fin 2) (Fin 2) R :=
  match d with
  | 0 => (Matrix.of fun j k ↦ A 0 j k, Matrix.of fun j k ↦ A 1 j k)
  | 1 => (Matrix.of fun i k ↦ A i 0 k, Matrix.of fun i k ↦ A i 1 k)
  | 2 => (Matrix.of fun i j ↦ A i j 0, Matrix.of fun i j ↦ A i j 1)

/-- Definitional formula for `slicePair`. -/
theorem slicePair_def (d : Fin 3) (A : BhargavaCube R) :
    A.slicePair d =
      match d with
      | 0 => (Matrix.of fun j k ↦ A 0 j k, Matrix.of fun j k ↦ A 1 j k)
      | 1 => (Matrix.of fun i k ↦ A i 0 k, Matrix.of fun i k ↦ A i 1 k)
      | 2 => (Matrix.of fun i j ↦ A i j 0, Matrix.of fun i j ↦ A i j 1) := by
  rfl

/-- Explicit `2 × 2` slice matrix pair of `A` along coordinate direction `0`. -/
@[simp, grind =] theorem slicePair_zero (A : BhargavaCube R) :
    A.slicePair 0 = (Matrix.of fun j k ↦ A 0 j k, Matrix.of fun j k ↦ A 1 j k) := by rfl

/-- Explicit `2 × 2` slice matrix pair of `A` along coordinate direction `1`. -/
@[simp, grind =] theorem slicePair_one (A : BhargavaCube R) :
    A.slicePair 1 = (Matrix.of fun i k ↦ A i 0 k, Matrix.of fun i k ↦ A i 1 k) := by rfl

/-- Explicit `2 × 2` slice matrix pair of `A` along coordinate direction `2`. -/
@[simp, grind =] theorem slicePair_two (A : BhargavaCube R) :
    A.slicePair 2 = (Matrix.of fun i j ↦ A i j 0, Matrix.of fun i j ↦ A i j 1) := by rfl

/-- Permute the three coordinate axes of a Bhargava cube `A` by `σ : Equiv.Perm (Fin 3)` so that
axis `d` of `A.permAxes σ` corresponds to axis `σ d` of `A`. -/
def permAxes (σ : Equiv.Perm (Fin 3)) (A : BhargavaCube R) : BhargavaCube R where
  toFun i j k :=
    let v : Fin 3 → Fin 2 := ![i, j, k]
    A (v (σ.symm 0)) (v (σ.symm 1)) (v (σ.symm 2))

/-- Entrywise evaluation formula for `permAxes`. -/
@[simp, grind =] theorem permAxes_apply (σ : Equiv.Perm (Fin 3)) (A : BhargavaCube R)
    (i j k : Fin 2) :
    A.permAxes σ i j k =
      A (![i, j, k] (σ.symm 0)) (![i, j, k] (σ.symm 1)) (![i, j, k] (σ.symm 2)) := by
  rfl

/-- The identity permutation acts trivially on Bhargava cubes. -/
@[simp] theorem permAxes_one (A : BhargavaCube R) : A.permAxes 1 = A := by
  ext i j k
  rfl

/-- Successive axis permutations compose via `(A.permAxes τ).permAxes σ = A.permAxes (τ * σ)`. -/
theorem permAxes_permAxes (τ σ : Equiv.Perm (Fin 3)) (A : BhargavaCube R) :
    (A.permAxes τ).permAxes σ = A.permAxes (τ * σ) := by
  ext i j k
  simp only [permAxes_apply, Equiv.Perm.mul_def, Equiv.symm_trans_apply]
  congr 1 <;> (generalize τ.symm _ = m; fin_cases m <;> rfl)

end Basic

/-! ### Entrywise module structure and ring homomorphisms -/

section Algebra

/-- The zero Bhargava cube has all eight entries equal to zero. -/
instance instZero {R : Type*} [Zero R] : Zero (BhargavaCube R) where
  zero := ⟨0⟩

/-- Entrywise addition of Bhargava cubes. -/
instance instAdd {R : Type*} [Add R] : Add (BhargavaCube R) where
  add A B := ⟨A.toFun + B.toFun⟩

/-- Entrywise negation of Bhargava cubes. -/
instance instNeg {R : Type*} [Neg R] : Neg (BhargavaCube R) where
  neg A := ⟨-A.toFun⟩

/-- Entrywise subtraction of Bhargava cubes. -/
instance instSub {R : Type*} [Sub R] : Sub (BhargavaCube R) where
  sub A B := ⟨A.toFun - B.toFun⟩

/-- Entrywise scalar multiplication on Bhargava cubes. -/
instance instSMul {S R : Type*} [SMul S R] : SMul S (BhargavaCube R) where
  smul s A := ⟨s • A.toFun⟩

/-- Every entry of the zero Bhargava cube is `0`. -/
@[simp, grind =] theorem zero_apply {R : Type*} [Zero R] (i j k : Fin 2) :
    (0 : BhargavaCube R) i j k = 0 := by rfl

/-- Addition of Bhargava cubes is computed entrywise. -/
@[simp, grind =] theorem add_apply {R : Type*} [Add R] (A B : BhargavaCube R) (i j k : Fin 2) :
    (A + B) i j k = A i j k + B i j k := by rfl

/-- Negation of a Bhargava cube is computed entrywise. -/
@[simp, grind =] theorem neg_apply {R : Type*} [Neg R] (A : BhargavaCube R) (i j k : Fin 2) :
    (-A) i j k = -A i j k := by rfl

/-- Subtraction of Bhargava cubes is computed entrywise. -/
@[simp, grind =] theorem sub_apply {R : Type*} [Sub R] (A B : BhargavaCube R) (i j k : Fin 2) :
    (A - B) i j k = A i j k - B i j k := by rfl

/-- Scalar multiplication on Bhargava cubes is computed entrywise. -/
@[simp, grind =] theorem smul_apply {S R : Type*} [SMul S R] (s : S) (A : BhargavaCube R)
    (i j k : Fin 2) : (s • A) i j k = s • A i j k := by rfl

/-- `BhargavaCube R` inherits an `AddCommMonoid` structure from `R`. -/
instance instAddCommMonoid {R : Type*} [AddCommMonoid R] :
    AddCommMonoid (BhargavaCube R) :=
  Function.Injective.addCommMonoid equivFun equivFun.injective rfl
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `BhargavaCube R` inherits an `AddCommGroup` structure from `R`. -/
instance instAddCommGroup {R : Type*} [AddCommGroup R] :
    AddCommGroup (BhargavaCube R) :=
  Function.Injective.addCommGroup equivFun equivFun.injective rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Additive equivalence between `BhargavaCube R` and `Fin 2 → Fin 2 → Fin 2 → R`. -/
@[expose, simps!]
def addEquivFun {R : Type*} [AddCommMonoid R] :
    BhargavaCube R ≃+ (Fin 2 → Fin 2 → Fin 2 → R) :=
  { equivFun with map_add' := fun _ _ ↦ rfl }

/-- `BhargavaCube R` inherits an `S`-module structure whenever `R` is an `S`-module. -/
instance instModule {S R : Type*} [Semiring S] [AddCommMonoid R] [Module S R] :
    Module S (BhargavaCube R) :=
  Function.Injective.module S (addEquivFun (R := R)).toAddMonoidHom
    equivFun.injective (fun _ _ ↦ rfl)

/-- Apply a ring homomorphism `φ : R →+* S` entrywise to a Bhargava cube. -/
def map {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (A : BhargavaCube R) :
    BhargavaCube S where
  toFun i j k := φ (A i j k)

/-- Definitional formula for `BhargavaCube.map`. -/
theorem map_def {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (A : BhargavaCube R) :
    A.map φ = ⟨fun i j k ↦ φ (A i j k)⟩ := by rfl

/-- Entrywise evaluation formula for `BhargavaCube.map`. -/
@[simp, grind =] theorem map_apply {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (A : BhargavaCube R) (i j k : Fin 2) : (A.map φ) i j k = φ (A i j k) := by rfl

/-- Mapping a Bhargava cube along the identity ring homomorphism fixes it. -/
@[simp] theorem map_id {R : Type*} [Semiring R] (A : BhargavaCube R) :
    A.map (RingHom.id R) = A := by rfl

/-- Mapping a Bhargava cube along successive ring homomorphisms composes functorially. -/
@[simp] theorem map_map {R S T : Type*} [Semiring R] [Semiring S] [Semiring T]
    (φ : R →+* S) (ψ : S →+* T) (A : BhargavaCube R) :
    (A.map φ).map ψ = A.map (ψ.comp φ) := by rfl

/-- Entrywise ring-homomorphism base change preserves the zero Bhargava cube. -/
@[simp] theorem map_zero {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    (0 : BhargavaCube R).map φ = 0 := by ext; simp

/-- Entrywise ring-homomorphism base change preserves addition of Bhargava cubes. -/
@[simp] theorem map_add {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (A B : BhargavaCube R) : (A + B).map φ = A.map φ + B.map φ := by ext; simp

/-- Entrywise ring-homomorphism base change maps `ofOctuple` entry by entry. -/
@[simp] theorem map_ofOctuple {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (x000 x001 x010 x011 x100 x101 x110 x111 : R) :
    (ofOctuple x000 x001 x010 x011 x100 x101 x110 x111).map φ =
      ofOctuple (φ x000) (φ x001) (φ x010) (φ x011) (φ x100) (φ x101) (φ x110) (φ x111) := by
  ext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

/-- Contract indices `0` and `1` of a Bhargava cube `A` against `u = (u₀, u₁)` and `v = (v₀, v₁)`
to form `(w₀(u, v), w₁(u, v))` with `w_k(u, v) = ∑_{i, j ∈ {0, 1}} A i j k * u_i * v_j`. -/
def contract01 {R : Type*} [Semiring R] (A : BhargavaCube R) (u v : R × R) : R × R :=
  (A 0 0 0 * u.1 * v.1 + A 0 1 0 * u.1 * v.2 + A 1 0 0 * u.2 * v.1 + A 1 1 0 * u.2 * v.2,
   A 0 0 1 * u.1 * v.1 + A 0 1 1 * u.1 * v.2 + A 1 0 1 * u.2 * v.1 + A 1 1 1 * u.2 * v.2)

/-- Definitional formula for `contract01`. -/
theorem contract01_def {R : Type*} [Semiring R] (A : BhargavaCube R) (u v : R × R) :
    A.contract01 u v =
      (A 0 0 0 * u.1 * v.1 + A 0 1 0 * u.1 * v.2 + A 1 0 0 * u.2 * v.1 + A 1 1 0 * u.2 * v.2,
       A 0 0 1 * u.1 * v.1 + A 0 1 1 * u.1 * v.2 + A 1 0 1 * u.2 * v.1 + A 1 1 1 * u.2 * v.2) := by
  rfl

/-- First coordinate `w₀(u, v)` of the bilinear contraction `A.contract01 u v`. -/
@[simp, grind =] theorem contract01_fst {R : Type*} [Semiring R] (A : BhargavaCube R)
    (u v : R × R) :
    (A.contract01 u v).1 =
      A 0 0 0 * u.1 * v.1 + A 0 1 0 * u.1 * v.2 + A 1 0 0 * u.2 * v.1 + A 1 1 0 * u.2 * v.2 := by
  rfl

/-- Second coordinate `w₁(u, v)` of the bilinear contraction `A.contract01 u v`. -/
@[simp, grind =] theorem contract01_snd {R : Type*} [Semiring R] (A : BhargavaCube R)
    (u v : R × R) :
    (A.contract01 u v).2 =
      A 0 0 1 * u.1 * v.1 + A 0 1 1 * u.1 * v.2 + A 1 0 1 * u.2 * v.1 + A 1 1 1 * u.2 * v.2 := by
  rfl

/-- Both coordinates of `A.contract01 u v` equal the finite double sum
`∑ i, ∑ j, A i j k * ![u.1, u.2] i * ![v.1, v.2] j`. -/
theorem contract01_eq_sum {R : Type*} [Semiring R] (A : BhargavaCube R) (u v : R × R) :
    A.contract01 u v =
      (∑ i : Fin 2, ∑ j : Fin 2, A i j 0 * ![u.1, u.2] i * ![v.1, v.2] j,
       ∑ i : Fin 2, ∑ j : Fin 2, A i j 1 * ![u.1, u.2] i * ![v.1, v.2] j) := by
  ext <;> simp [Fin.sum_univ_two, add_assoc]

end Algebra

end BhargavaCube

end TauCeti
