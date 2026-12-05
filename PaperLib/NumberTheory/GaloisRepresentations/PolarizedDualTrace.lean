module

public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Conjugate Self-Dual and Polarized Galois Representations

This module develops the algebraic theory of conjugate self-dual and polarized matrix Galois
representations, Clozel-Harris-Taylor bilinear polarization pairings, polarized trace functions,
and regular algebraic conjugate self-dual cohomological weight sequences over arbitrary groups
and commutative coefficient rings.

The formalism follows G. Chenevier and M. Harris (2013), Construction of automorphic Galois
representations, II, Cambridge J. Math. 1, 53-73, Sections 1-3, L. Clozel, M. Harris, and
R. Taylor (2008), Automorphy for some l-adic lifts of automorphic mod l Galois representations,
Publ. Math. IHES 108, 1-181, and J. Bellaiche and G. Chenevier (2009), Families of Galois
representations and Selmer groups, Asterisque 324, Section 1.8.

## Main declarations

* `GaloisRepresentations.PolarizedDualTrace.GroupInvolution`: involutive group automorphism.
* `GaloisRepresentations.PolarizedDualTrace.PolarizedMultiplier`: involution-invariant character.
* `GaloisRepresentations.PolarizedDualTrace.PolarizedMatrixRep`: polarized matrix representation.
* `GaloisRepresentations.PolarizedDualTrace.PolarizedMatrixRep.polarized_trace_duality`: trace
  reciprocity `trace(ρ(c(g))) = μ(g) * trace(ρ(g)⁻¹)`.
* `GaloisRepresentations.PolarizedDualTrace.PolarizedMatrixRep.polarized_det_relation`:
  determinant identity `det(ρ(c(g))) * det(ρ(g)) = μ(g)^n`.
* `GaloisRepresentations.PolarizedDualTrace.PolarizedMatrixRep.polarized_charpoly_reciprocity`:
  characteristic polynomial reciprocity `charpoly(ρ(c(g))) = charpoly(μ(g) • ρ(g)⁻¹)`.
* `GaloisRepresentations.PolarizedDualTrace.PolarizedTraceFunction`: central polarized trace.
* `GaloisRepresentations.PolarizedDualTrace.PolarizedWeights`: regular conjugate self-dual weights.
* `GaloisRepresentations.PolarizedDualTrace.symplecticRankTwo` and
  `GaloisRepresentations.PolarizedDualTrace.hyperbolicRankTwo`: rank-two ground producers.

## Source correspondence

* `def:csd-group-involution` — `GroupInvolution`, `idInvolution`, `invInvolution`, `swapInvolution`.
* `def:csd-polarized-multiplier` — `IsConjugateSymmetricChar`, `PolarizedMultiplier`,
  `trivialPolarizedMultiplier`, `normPolarizedMultiplier`.
* `def:csd-polarized-matrix-rep` — `PolarizedMatrixRep`.
* `lem:csd-conj-transpose-gram` — `PolarizedMatrixRep.conjTranspose_eq_gram_conj_inv`.
* `thm:csd-polarized-trace-duality` — `PolarizedMatrixRep.polarized_trace_duality`.
* `prop:csd-multiplier-symmetry` — `PolarizedMatrixRep.isConjugateSymmetricChar_multiplier`.
* `thm:csd-polarized-det-relation` — `PolarizedMatrixRep.polarized_det_relation`.
* `thm:csd-polarized-charpoly` — `PolarizedMatrixRep.polarized_charpoly_reciprocity`.
* `prop:csd-functorial-ops` — `PolarizedMatrixRep.baseChange`, `PolarizedMatrixRep.twist`,
  `PolarizedMatrixRep.directSum`, `PolarizedMatrixRep.directSum_trace`.
* `def:csd-polarized-trace-function` — `PolarizedTraceFunction`,
  `PolarizedMatrixRep.toPolarizedTraceFunction`, `swapPairPolarizedTrace`, `selfDualCharPair`.
* `prop:csd-trace-multiplier-involutive` —
  `PolarizedTraceFunction.multiplier_involutive_on_trace`,
  `PolarizedTraceFunction.multiplier_conj_eq_of_trace_inv_ne_zero`.
* `def:csd-polarized-weights` — `PolarizedWeights`, `rankTwoEllipticWeight`,
  `arithmeticProgressionWeight`.
* `prop:csd-odd-rank-even-purity` — `PolarizedWeights.two_mul_middle_weight`,
  `PolarizedWeights.even_purity_of_odd`, `PolarizedWeights.no_odd_rank_odd_purity`.
* `prop:csd-ht-shift-separation` — `PolarizedWeights.tateTwist`, `PolarizedWeights.htWeight`,
  `PolarizedWeights.htWeight_strictAnti`, `PolarizedWeights.htWeight_gap_ge_two`,
  `PolarizedWeights.htWeight_conj_sum`.
* `thm:csd-symplectic-rank-two` — `transpose_mul_polarizedSymplecticGramTwo_mul`,
  `symplecticRankTwo`, `gl2_trace_eq_det_mul_trace_inv`, `unipotentShearSymplecticRep`.
* `thm:csd-hyperbolic-rank-two` — `hyperbolicRankTwo`, `hyperbolicSwapRankTwo`,
  `toPolarizedTraceFunction_hyperbolicRankTwo`, `toPolarizedTraceFunction_hyperbolicSwapRankTwo`.
* `thm:csd-no-odd-symplectic` — `no_symplectic_polarizedMatrixRep_of_odd`,
  `no_symplectic_polarizedMatrixRep_dim_one`, `no_symplectic_polarizedMatrixRep_dim_three`.
* `thm:csd-unbalanced-counterexample` — `unbalancedDiagRep`,
  `unbalancedDiagRep_trace_ne_inv_trace`, `no_unitMultiplier_polarization_unbalancedDiagRep`.
-/

@[expose] public section

namespace GaloisRepresentations.PolarizedDualTrace

/-! ### Group involutions and conjugate-symmetric multiplier characters -/

section GroupInvolution

/-- An involutive group automorphism of `G`, modeling outer conjugation `g ↦ c g c⁻¹` on the
absolute Galois group of a CM field over its maximal totally real subfield. -/
structure GroupInvolution (G : Type*) [Group G] where
  /-- The underlying multiplicative automorphism of `G`. -/
  conj : G ≃* G
  /-- Applying the automorphism twice is the identity on `G`. -/
  conj_involutive : ∀ g : G, conj (conj g) = g

namespace GroupInvolution

variable {G : Type*} [Group G]

/-- Two group involutions coincide whenever their underlying automorphisms agree pointwise. -/
theorem ext {c₁ c₂ : GroupInvolution G} (h : ∀ g : G, c₁.conj g = c₂.conj g) : c₁ = c₂ := by
  rcases c₁ with ⟨_, _⟩
  rcases c₂ with ⟨_, _⟩
  congr
  exact MulEquiv.ext h

/-- Applying `conj` twice returns the original group element. -/
@[scoped simp] theorem conj_conj (c : GroupInvolution G) (g : G) : c.conj (c.conj g) = g :=
  c.conj_involutive g

/-- An involutive group automorphism equals its own inverse equivalence. -/
theorem conj_symm_eq_conj (c : GroupInvolution G) : c.conj.symm = c.conj :=
  MulEquiv.ext fun g ↦ c.conj.symm_apply_eq.mpr (c.conj_involutive g).symm

/-- Every group involution fixes the identity element. -/
@[scoped simp] theorem conj_one (c : GroupInvolution G) : c.conj 1 = 1 := map_one c.conj

/-- Every group involution preserves group multiplication. -/
theorem conj_mul (c : GroupInvolution G) (g h : G) : c.conj (g * h) = c.conj g * c.conj h :=
  map_mul c.conj g h

/-- Every group involution commutes with group inversion. -/
theorem conj_inv (c : GroupInvolution G) (g : G) : c.conj g⁻¹ = (c.conj g)⁻¹ := map_inv c.conj g

/-- Moving a group involution across an equality uses its self-inverse property. -/
theorem conj_eq_iff (c : GroupInvolution G) (g h : G) : c.conj g = h ↔ g = c.conj h :=
  ⟨fun hgh ↦ hgh ▸ (c.conj_conj g).symm, fun hgh ↦ hgh.symm ▸ c.conj_conj h⟩

end GroupInvolution

/-- The trivial group involution `g ↦ g`, modeling self-dual representations over totally real
fields. -/
def idInvolution (G : Type*) [Group G] : GroupInvolution G where
  conj := MulEquiv.refl G
  conj_involutive _ := rfl

/-- Evaluation of the trivial group involution is the identity. -/
@[scoped simp] theorem idInvolution_conj {G : Type*} [Group G] (g : G) :
    (idInvolution G).conj g = g := rfl

/-- Inversion `a ↦ a⁻¹` as a canonical group involution on any commutative group. -/
def invInvolution (A : Type*) [CommGroup A] : GroupInvolution A where
  conj := MulEquiv.inv A
  conj_involutive := inv_inv

/-- Evaluation of the abelian inversion involution sends `a` to `a⁻¹`. -/
@[scoped simp] theorem invInvolution_conj {A : Type*} [CommGroup A] (a : A) :
    (invInvolution A).conj a = a⁻¹ := rfl

/-- The factor-swapping involution `(g₁, g₂) ↦ (g₂, g₁)` on `G × G`, modeling split places in
Clozel, Harris, and Taylor (2008). -/
def swapInvolution (G : Type*) [Group G] : GroupInvolution (G × G) where
  conj := MulEquiv.prodComm
  conj_involutive _ := Prod.ext rfl rfl

/-- Evaluation of the swap involution on `G × G` exchanges the two factors. -/
@[scoped simp] theorem swapInvolution_conj {G : Type*} [Group G] (p : G × G) :
    (swapInvolution G).conj p = (p.2, p.1) := rfl

/-- A character `μ : G →* Rˣ` is conjugate-symmetric with respect to `c` if `μ(c(g)) = μ(g)` for
every `g : G`. -/
def IsConjugateSymmetricChar {G R : Type*} [Group G] [CommRing R]
    (c : GroupInvolution G) (μ : G →* Rˣ) : Prop :=
  ∀ g : G, μ (c.conj g) = μ g

/-- A bundled multiplier character `μ : G →* Rˣ` invariant under the group involution `c`. -/
structure PolarizedMultiplier {G : Type*} [Group G] (c : GroupInvolution G)
    (R : Type*) [CommRing R] where
  /-- The underlying group character valued in `Rˣ`. -/
  char : G →* Rˣ
  /-- Invariance of the character under `c.conj`. -/
  conj_eq : IsConjugateSymmetricChar c char

/-- Extensionality for polarized multipliers. -/
theorem PolarizedMultiplier.ext {G R : Type*} [Group G] [CommRing R] {c : GroupInvolution G}
    {μ₁ μ₂ : PolarizedMultiplier c R} (h : ∀ g : G, μ₁.char g = μ₂.char g) : μ₁ = μ₂ := by
  rcases μ₁ with ⟨_, _⟩
  rcases μ₂ with ⟨_, _⟩
  congr
  exact MonoidHom.ext h

/-- The trivial character `g ↦ 1` as a polarized multiplier for any group involution `c`. -/
def trivialPolarizedMultiplier {G : Type*} [Group G] (c : GroupInvolution G)
    (R : Type*) [CommRing R] : PolarizedMultiplier c R where
  char := 1
  conj_eq _ := rfl

/-- Evaluation of the trivial polarized multiplier is identically `1`. -/
@[scoped simp] theorem trivialPolarizedMultiplier_char {G R : Type*} [Group G] [CommRing R]
    (c : GroupInvolution G) (g : G) : (trivialPolarizedMultiplier c R).char g = 1 := rfl

/-- The conjugate-norm multiplier `g ↦ χ(g) * χ(c(g))` associated to a character `χ`. -/
def normPolarizedMultiplier {G R : Type*} [Group G] [CommRing R]
    (c : GroupInvolution G) (χ : G →* Rˣ) : PolarizedMultiplier c R where
  char :=
    { toFun := fun g ↦ χ g * χ (c.conj g)
      map_one' := by rw [map_one, map_one, map_one, mul_one]
      map_mul' := fun g h ↦ by
        rw [map_mul, map_mul, map_mul]
        exact mul_mul_mul_comm (χ g) (χ h) (χ (c.conj g)) (χ (c.conj h)) }
  conj_eq g := by
    change χ (c.conj g) * χ (c.conj (c.conj g)) = χ g * χ (c.conj g)
    rw [c.conj_conj]
    exact mul_comm (χ (c.conj g)) (χ g)

end GroupInvolution

/-! ### Polarized matrix Galois representations and fundamental reciprocity laws -/

section PolarizedMatrixRep

/-- A rank-`n` polarized matrix Galois representation of `G` over a commutative ring `R`,
comprising a group involution `c`, multiplier `μ`, matrix representation `ρ`, invertible Gram
matrix `J`, and sign `±1` such that `Jᵀ = sign • J` and `ρ(c(g))ᵀ * J * ρ(g) = μ(g) • J`. -/
structure PolarizedMatrixRep (n : ℕ) (G R : Type*) [Group G] [CommRing R] where
  /-- The involutive group automorphism modeling outer Galois conjugation. -/
  involution : GroupInvolution G
  /-- The multiplier character of the polarization pairing. -/
  multiplier : G →* Rˣ
  /-- The representation valued in invertible `n × n` matrices over `R`. -/
  rep : G →* (Matrix (Fin n) (Fin n) R)ˣ
  /-- The invertible Gram matrix defining the bilinear polarization form. -/
  gram : (Matrix (Fin n) (Fin n) R)ˣ
  /-- The symmetry sign of the Gram pairing (`+1` orthogonal or `-1` symplectic). -/
  sign : Rˣ
  /-- The symmetry sign squares to `1`. -/
  sign_sq : sign * sign = 1
  /-- Transpose symmetry of the Gram matrix: `Jᵀ = sign • J`. -/
  gram_transpose :
    Matrix.transpose (gram : Matrix (Fin n) (Fin n) R) =
      (sign : R) • (gram : Matrix (Fin n) (Fin n) R)
  /-- Twisted conjugate equivariance: `ρ(c(g))ᵀ * J * ρ(g) = μ(g) • J`. -/
  equivariance : ∀ g : G,
    Matrix.transpose ((rep (involution.conj g) : (Matrix (Fin n) (Fin n) R)ˣ) :
      Matrix (Fin n) (Fin n) R) *
      (gram : Matrix (Fin n) (Fin n) R) *
      ((rep g : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R) =
    (multiplier g : R) • (gram : Matrix (Fin n) (Fin n) R)

private theorem trace_unit_conj {n : ℕ} {R : Type*} [CommRing R]
    (J : (Matrix (Fin n) (Fin n) R)ˣ) (M : Matrix (Fin n) (Fin n) R) :
    Matrix.trace ((J : Matrix (Fin n) (Fin n) R) * M *
      ((J⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R)) = Matrix.trace M := by
  let Jm : Matrix (Fin n) (Fin n) R := J
  let Ji : Matrix (Fin n) (Fin n) R := ↑J⁻¹
  calc
    Matrix.trace (Jm * M * Ji) = Matrix.trace (Ji * (Jm * M)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((Ji * Jm) * M) := by rw [mul_assoc]
    _ = Matrix.trace M := by rw [Units.inv_mul, one_mul]

private theorem charpoly_unit_conj {n : ℕ} {R : Type*} [CommRing R]
    (J : (Matrix (Fin n) (Fin n) R)ˣ) (M : Matrix (Fin n) (Fin n) R) :
    Matrix.charpoly ((J : Matrix (Fin n) (Fin n) R) * M *
      ((J⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R)) = Matrix.charpoly M := by
  let Jm : Matrix (Fin n) (Fin n) R := J
  let Ji : Matrix (Fin n) (Fin n) R := ↑J⁻¹
  calc
    Matrix.charpoly (Jm * M * Ji) = Matrix.charpoly (Ji * (Jm * M)) :=
      Matrix.charpoly_mul_comm _ _
    _ = Matrix.charpoly ((Ji * Jm) * M) := by rw [mul_assoc]
    _ = Matrix.charpoly M := by rw [Units.inv_mul, one_mul]

private theorem sum_cases_two {α β : Type*} {P : α ⊕ β → α ⊕ β → Prop}
    (h11 : ∀ a b, P (.inl a) (.inl b)) (h12 : ∀ a b, P (.inl a) (.inr b))
    (h21 : ∀ a b, P (.inr a) (.inl b)) (h22 : ∀ a b, P (.inr a) (.inr b)) :
    ∀ x y, P x y
  | .inl a, .inl b => h11 a b
  | .inl a, .inr b => h12 a b
  | .inr a, .inl b => h21 a b
  | .inr a, .inr b => h22 a b

/-- Block-diagonal `(m + n) × (m + n)` matrix built from `A` and `D` via `Matrix.fromBlocks` and
`finSumFinEquiv`. -/
def blockDiagMat {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin m) R) (D : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (m + n)) (Fin (m + n)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 D)

private theorem blockDiagMat_one {m n : ℕ} {R : Type*} [CommRing R] :
    blockDiagMat (1 : Matrix (Fin m) (Fin m) R) (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  unfold blockDiagMat
  rw [Matrix.fromBlocks_one]
  exact map_one (Matrix.reindexAlgEquiv R R finSumFinEquiv)

private theorem blockDiagMat_mul {m n : ℕ} {R : Type*} [CommRing R]
    (A₁ A₂ : Matrix (Fin m) (Fin m) R) (D₁ D₂ : Matrix (Fin n) (Fin n) R) :
    blockDiagMat (A₁ * A₂) (D₁ * D₂) = blockDiagMat A₁ D₁ * blockDiagMat A₂ D₂ := by
  unfold blockDiagMat
  have hfb :
      Matrix.fromBlocks A₁ (0 : Matrix (Fin m) (Fin n) R) (0 : Matrix (Fin n) (Fin m) R) D₁ *
        Matrix.fromBlocks A₂ (0 : Matrix (Fin m) (Fin n) R) (0 : Matrix (Fin n) (Fin m) R) D₂ =
      Matrix.fromBlocks (A₁ * A₂) 0 0 (D₁ * D₂) := by
    rw [Matrix.fromBlocks_multiply]
    exact Matrix.ext (sum_cases_two (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp))
  rw [← hfb]
  exact map_mul (Matrix.reindexAlgEquiv R R finSumFinEquiv) _ _

private theorem blockDiagMat_transpose {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin m) R) (D : Matrix (Fin n) (Fin n) R) :
    Matrix.transpose (blockDiagMat A D) =
      blockDiagMat (Matrix.transpose A) (Matrix.transpose D) := by
  have htr : Matrix.transpose (Matrix.fromBlocks A (0 : Matrix (Fin m) (Fin n) R)
      (0 : Matrix (Fin n) (Fin m) R) D) =
      Matrix.fromBlocks (Matrix.transpose A) 0 0 (Matrix.transpose D) := by
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_zero]
  unfold blockDiagMat
  rw [← htr]
  rfl

private theorem blockDiagMat_smul {m n : ℕ} {R : Type*} [CommRing R]
    (r : R) (A : Matrix (Fin m) (Fin m) R) (D : Matrix (Fin n) (Fin n) R) :
    r • blockDiagMat A D = blockDiagMat (r • A) (r • D) := by
  have hsm : r • Matrix.fromBlocks A (0 : Matrix (Fin m) (Fin n) R)
      (0 : Matrix (Fin n) (Fin m) R) D = Matrix.fromBlocks (r • A) 0 0 (r • D) :=
    Matrix.ext (sum_cases_two (fun _ _ ↦ rfl) (fun _ _ ↦ smul_zero r)
      (fun _ _ ↦ smul_zero r) (fun _ _ ↦ rfl))
  unfold blockDiagMat
  rw [← hsm]
  rfl

private theorem blockDiagMat_trace {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin m) R) (D : Matrix (Fin n) (Fin n) R) :
    Matrix.trace (blockDiagMat A D) = Matrix.trace A + Matrix.trace D := by
  unfold blockDiagMat Matrix.trace Matrix.diag
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]

/-- Block-diagonal product of invertible matrices in dimension `m + n`. -/
def blockDiagUnit {m n : ℕ} {R : Type*} [CommRing R]
    (U : (Matrix (Fin m) (Fin m) R)ˣ) (V : (Matrix (Fin n) (Fin n) R)ˣ) :
    (Matrix (Fin (m + n)) (Fin (m + n)) R)ˣ where
  val := blockDiagMat (U : Matrix (Fin m) (Fin m) R) (V : Matrix (Fin n) (Fin n) R)
  inv := blockDiagMat ((U⁻¹ : (Matrix (Fin m) (Fin m) R)ˣ) : Matrix (Fin m) (Fin m) R)
    ((V⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R)
  val_inv := by rw [← blockDiagMat_mul, Units.mul_inv, Units.mul_inv, blockDiagMat_one]
  inv_val := by rw [← blockDiagMat_mul, Units.inv_mul, Units.inv_mul, blockDiagMat_one]

/-- Scalar matrix unit `(u : R) • 1` in `(Matrix (Fin n) (Fin n) R)ˣ` attached to `u : Rˣ`. -/
def scalarMatrixUnit (n : ℕ) {R : Type*} [CommRing R] :
    Rˣ →* (Matrix (Fin n) (Fin n) R)ˣ where
  toFun u :=
    { val := (u : R) • (1 : Matrix (Fin n) (Fin n) R)
      inv := ((u⁻¹ : Rˣ) : R) • (1 : Matrix (Fin n) (Fin n) R)
      val_inv := by rw [smul_mul_smul_comm, mul_one, Units.mul_inv, one_smul]
      inv_val := by rw [smul_mul_smul_comm, mul_one, Units.inv_mul, one_smul] }
  map_one' := Units.ext (one_smul R (1 : Matrix (Fin n) (Fin n) R))
  map_mul' u v := by
    apply Units.ext
    change ((u * v : Rˣ) : R) • (1 : Matrix (Fin n) (Fin n) R) =
      ((u : R) • (1 : Matrix (Fin n) (Fin n) R)) * ((v : R) • (1 : Matrix (Fin n) (Fin n) R))
    rw [smul_mul_smul_comm, mul_one, Units.val_mul]

namespace PolarizedMatrixRep

variable {n : ℕ} {G R : Type*} [Group G] [CommRing R]

/-- Underlying `n × n` matrix of `P.rep g`. -/
def mat (P : PolarizedMatrixRep n G R) (g : G) : Matrix (Fin n) (Fin n) R :=
  ((P.rep g : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R)

/-- Underlying `n × n` Gram matrix of `P`. -/
def gramMat (P : PolarizedMatrixRep n G R) : Matrix (Fin n) (Fin n) R :=
  (P.gram : Matrix (Fin n) (Fin n) R)

/-- Matrix evaluation at `1` equals the identity matrix. -/
theorem mat_one (P : PolarizedMatrixRep n G R) : P.mat 1 = 1 := by
  unfold mat
  rw [map_one]
  rfl

/-- Matrix evaluation respects group multiplication. -/
theorem mat_mul (P : PolarizedMatrixRep n G R) (g h : G) :
    P.mat (g * h) = P.mat g * P.mat h := by
  unfold mat
  rw [map_mul]
  rfl

private theorem conjTranspose_unit_inv (P : PolarizedMatrixRep n G R) (g : G) :
    Matrix.transpose ((P.rep (P.involution.conj g) : (Matrix (Fin n) (Fin n) R)ˣ) :
      Matrix (Fin n) (Fin n) R) =
      (P.multiplier g : R) •
        ((P.gram : Matrix (Fin n) (Fin n) R) *
          (((P.rep g)⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R) *
          ((P.gram⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R)) := by
  let Rc : Matrix (Fin n) (Fin n) R := P.rep (P.involution.conj g)
  let Rg : Matrix (Fin n) (Fin n) R := P.rep g
  let Rgi : Matrix (Fin n) (Fin n) R := ↑(P.rep g)⁻¹
  let J : Matrix (Fin n) (Fin n) R := P.gram
  let Ji : Matrix (Fin n) (Fin n) R := ↑P.gram⁻¹
  have heq : Matrix.transpose Rc * J * Rg = (P.multiplier g : R) • J := P.equivariance g
  have hRg : Rg * Rgi = 1 := Units.mul_inv (P.rep g)
  have hJ : J * Ji = 1 := Units.mul_inv P.gram
  have h1 : Matrix.transpose Rc * J = ((P.multiplier g : R) • J) * Rgi := by
    calc
      Matrix.transpose Rc * J = (Matrix.transpose Rc * J) * (Rg * Rgi) := by rw [hRg, mul_one]
      _ = (Matrix.transpose Rc * J * Rg) * Rgi := by simp only [mul_assoc]
      _ = ((P.multiplier g : R) • J) * Rgi := by rw [heq]
  calc
    Matrix.transpose Rc = (Matrix.transpose Rc * J) * Ji := by rw [mul_assoc, hJ, mul_one]
    _ = (((P.multiplier g : R) • J) * Rgi) * Ji := by rw [h1]
    _ = (P.multiplier g : R) • (J * Rgi * Ji) := by rw [smul_mul_assoc, smul_mul_assoc]

/-- Similarity formula `ρ(c(g))ᵀ = μ(g) • J * ρ(g)⁻¹ * J⁻¹` in terms of nonsingular matrix
inverses. -/
theorem conjTranspose_eq_gram_conj_inv (P : PolarizedMatrixRep n G R) (g : G) :
    Matrix.transpose (P.mat (P.involution.conj g)) =
      (P.multiplier g : R) • P.gramMat * (P.mat g)⁻¹ * (P.gramMat)⁻¹ := by
  unfold mat gramMat
  rw [P.conjTranspose_unit_inv g, ← Matrix.coe_units_inv, ← Matrix.coe_units_inv,
    smul_mul_assoc, smul_mul_assoc]

/-- Polarized trace duality: `trace(ρ(c(g))) = μ(g) * trace(ρ(g)⁻¹)`. -/
theorem polarized_trace_duality (P : PolarizedMatrixRep n G R) (g : G) :
    Matrix.trace ((P.rep (P.involution.conj g) : (Matrix (Fin n) (Fin n) R)ˣ) :
      Matrix (Fin n) (Fin n) R) =
      (P.multiplier g : R) *
        Matrix.trace (((P.rep g)⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) :
          Matrix (Fin n) (Fin n) R) := by
  let Rc : Matrix (Fin n) (Fin n) R := P.rep (P.involution.conj g)
  let Rgi : Matrix (Fin n) (Fin n) R := ↑(P.rep g)⁻¹
  let J : Matrix (Fin n) (Fin n) R := P.gram
  let Ji : Matrix (Fin n) (Fin n) R := ↑P.gram⁻¹
  calc
    Matrix.trace Rc = Matrix.trace (Matrix.transpose Rc) := (Matrix.trace_transpose Rc).symm
    _ = (P.multiplier g : R) * Matrix.trace (J * Rgi * Ji) := by
      rw [P.conjTranspose_unit_inv g, Matrix.trace_smul, smul_eq_mul]
    _ = (P.multiplier g : R) * Matrix.trace Rgi := by rw [trace_unit_conj]

/-- In any positive rank `0 < n`, the multiplier of a polarized matrix representation is
automatically conjugate-symmetric under `P.involution`. -/
theorem isConjugateSymmetricChar_multiplier (P : PolarizedMatrixRep n G R) (hn : 0 < n) :
    IsConjugateSymmetricChar P.involution P.multiplier := by
  intro g
  let Rc : Matrix (Fin n) (Fin n) R := P.rep (P.involution.conj g)
  let Rg : Matrix (Fin n) (Fin n) R := P.rep g
  let J : Matrix (Fin n) (Fin n) R := P.gram
  let Ji : Matrix (Fin n) (Fin n) R := ↑P.gram⁻¹
  have h1 := congrArg Matrix.transpose (P.equivariance g)
  have heq₂ : Matrix.transpose Rg * J * Rc = (P.multiplier (P.involution.conj g) : R) • J := by
    have h := P.equivariance (P.involution.conj g)
    rw [P.involution.conj_conj g] at h
    exact h
  have hlhs : Matrix.transpose (Matrix.transpose Rc * J * Rg) =
      ((P.sign : R) * (P.multiplier (P.involution.conj g) : R)) • J := by
    calc
      Matrix.transpose (Matrix.transpose Rc * J * Rg) =
          Matrix.transpose Rg * (Matrix.transpose J * Rc) := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = (P.sign : R) • (Matrix.transpose Rg * J * Rc) := by
        rw [P.gram_transpose, smul_mul_assoc, mul_smul_comm, mul_assoc]
      _ = ((P.sign : R) * (P.multiplier (P.involution.conj g) : R)) • J := by
        rw [heq₂, smul_smul]
  have hrhs : Matrix.transpose ((P.multiplier g : R) • J) =
      ((P.multiplier g : R) * (P.sign : R)) • J := by
    rw [Matrix.transpose_smul, P.gram_transpose, smul_smul]
  have heqOne :
      ((P.sign : R) * (P.multiplier (P.involution.conj g) : R)) •
          (1 : Matrix (Fin n) (Fin n) R) =
        ((P.multiplier g : R) * (P.sign : R)) • (1 : Matrix (Fin n) (Fin n) R) := by
    have hmul := congrArg (fun M ↦ M * Ji) (hlhs.symm.trans (h1.trans hrhs))
    have hJJi : J * Ji = 1 := Units.mul_inv P.gram
    simpa only [smul_mul_assoc, hJJi] using hmul
  have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) R ↦ M ⟨0, hn⟩ ⟨0, hn⟩) heqOne
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hentry
  apply Units.ext
  calc
    (P.multiplier (P.involution.conj g) : R) =
        ((P.sign⁻¹ : Rˣ) : R) * ((P.sign : R) * (P.multiplier (P.involution.conj g) : R)) := by
      rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = ((P.sign⁻¹ : Rˣ) : R) * ((P.multiplier g : R) * (P.sign : R)) := by rw [hentry]
    _ = (P.multiplier g : R) * (((P.sign⁻¹ : Rˣ) : R) * (P.sign : R)) := by ring
    _ = (P.multiplier g : R) := by rw [Units.inv_mul, mul_one]

/-- Polarized determinant relation: `det(ρ(c(g))) * det(ρ(g)) = μ(g)^n`. -/
theorem polarized_det_relation (P : PolarizedMatrixRep n G R) (g : G) :
    Matrix.det ((P.rep (P.involution.conj g) : (Matrix (Fin n) (Fin n) R)ˣ) :
      Matrix (Fin n) (Fin n) R) *
      Matrix.det ((P.rep g : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R) =
      (P.multiplier g : R) ^ n := by
  let dc := Matrix.det ((P.rep (P.involution.conj g) : (Matrix (Fin n) (Fin n) R)ˣ) :
    Matrix (Fin n) (Fin n) R)
  let dg := Matrix.det ((P.rep g : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R)
  let dJ := Matrix.det (P.gram : Matrix (Fin n) (Fin n) R)
  let dJi := Matrix.det ((P.gram⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R)
  have hdet : dc * dJ * dg = (P.multiplier g : R) ^ n * dJ := by
    have h := congrArg Matrix.det (P.equivariance g)
    simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin] using h
  have hJ : dJ * dJi = 1 := by
    dsimp only [dJ, dJi]
    rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  calc
    dc * dg = (dc * dg) * (dJ * dJi) := by rw [hJ, mul_one]
    _ = (dc * dJ * dg) * dJi := by ring
    _ = ((P.multiplier g : R) ^ n * dJ) * dJi := by rw [hdet]
    _ = (P.multiplier g : R) ^ n * (dJ * dJi) := by rw [mul_assoc]
    _ = (P.multiplier g : R) ^ n := by rw [hJ, mul_one]

/-- Characteristic polynomial reciprocity for polarized Galois representations:
`charpoly(ρ(c(g))) = charpoly(μ(g) • ρ(g)⁻¹)`. -/
theorem polarized_charpoly_reciprocity (P : PolarizedMatrixRep n G R) (g : G) :
    Matrix.charpoly ((P.rep (P.involution.conj g) : (Matrix (Fin n) (Fin n) R)ˣ) :
      Matrix (Fin n) (Fin n) R) =
      Matrix.charpoly ((P.multiplier g : R) •
        (((P.rep g)⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R)) := by
  let Rc : Matrix (Fin n) (Fin n) R := P.rep (P.involution.conj g)
  let Rgi : Matrix (Fin n) (Fin n) R := ↑(P.rep g)⁻¹
  let J : Matrix (Fin n) (Fin n) R := P.gram
  let Ji : Matrix (Fin n) (Fin n) R := ↑P.gram⁻¹
  calc
    Matrix.charpoly Rc = Matrix.charpoly (Matrix.transpose Rc) := (Matrix.charpoly_transpose _).symm
    _ = Matrix.charpoly (J * ((P.multiplier g : R) • Rgi) * Ji) := by
      rw [P.conjTranspose_unit_inv g, mul_smul_comm, smul_mul_assoc]
    _ = Matrix.charpoly ((P.multiplier g : R) • Rgi) := charpoly_unit_conj P.gram _

/-! ### Functorial constructions: base change, twists, and direct sums -/

/-- Base change of a polarized matrix representation along `φ : R →+* S`. -/
def baseChange {S : Type*} [CommRing S] (P : PolarizedMatrixRep n G R) (φ : R →+* S) :
    PolarizedMatrixRep n G S where
  involution := P.involution
  multiplier := (Units.map φ.toMonoidHom).comp P.multiplier
  rep := (Units.map φ.mapMatrix.toMonoidHom).comp P.rep
  gram := Units.map φ.mapMatrix.toMonoidHom P.gram
  sign := Units.map φ.toMonoidHom P.sign
  sign_sq := by rw [← map_mul, P.sign_sq, map_one]
  gram_transpose := by
    change Matrix.transpose (φ.mapMatrix (P.gram : Matrix (Fin n) (Fin n) R)) =
      φ (P.sign : R) • φ.mapMatrix (P.gram : Matrix (Fin n) (Fin n) R)
    ext i j
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) R ↦ φ (M i j)) P.gram_transpose
    simpa only [Matrix.transpose_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.smul_apply, smul_eq_mul, map_mul] using h
  equivariance g := by
    let Φ : Matrix (Fin n) (Fin n) R →+* Matrix (Fin n) (Fin n) S := φ.mapMatrix
    let Rc : Matrix (Fin n) (Fin n) R := P.rep (P.involution.conj g)
    let Rg : Matrix (Fin n) (Fin n) R := P.rep g
    let J : Matrix (Fin n) (Fin n) R := P.gram
    change Matrix.transpose (Φ Rc) * Φ J * Φ Rg = φ (P.multiplier g : R) • Φ J
    have htr : Matrix.transpose (Φ Rc) = Φ (Matrix.transpose Rc) := by
      ext i j
      rfl
    rw [htr, ← map_mul, ← map_mul, P.equivariance g]
    ext i j
    simp only [Φ, J, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      map_mul]

/-- Twisting a polarized matrix representation `P` by a character `ψ : G →* Rˣ` scales `ρ(g)` by
`ψ(g)` and multiplies the multiplier by `ψ(c(g)) * ψ(g)`. -/
def twist (P : PolarizedMatrixRep n G R) (ψ : G →* Rˣ) : PolarizedMatrixRep n G R where
  involution := P.involution
  multiplier :=
    { toFun := fun g ↦ ψ (P.involution.conj g) * ψ g * P.multiplier g
      map_one' := by rw [map_one, map_one, map_one, mul_one, mul_one]
      map_mul' := fun g h ↦ by
        rw [map_mul, map_mul, map_mul, map_mul]
        ext
        push_cast
        ring }
  rep :=
    { toFun := fun g ↦ scalarMatrixUnit n (ψ g) * P.rep g
      map_one' := by rw [map_one, map_one, map_one, mul_one]
      map_mul' := fun g h ↦ by
        rw [map_mul, map_mul, map_mul]
        apply Units.ext
        change (((ψ g : R) • (1 : Matrix (Fin n) (Fin n) R)) *
            ((ψ h : R) • (1 : Matrix (Fin n) (Fin n) R))) * (P.mat g * P.mat h) =
          (((ψ g : R) • (1 : Matrix (Fin n) (Fin n) R)) * P.mat g) *
            (((ψ h : R) • (1 : Matrix (Fin n) (Fin n) R)) * P.mat h)
        simp only [smul_mul_assoc, mul_smul_comm, one_mul] }
  gram := P.gram
  sign := P.sign
  sign_sq := P.sign_sq
  gram_transpose := P.gram_transpose
  equivariance g := by
    let Rc : Matrix (Fin n) (Fin n) R := P.rep (P.involution.conj g)
    let Rg : Matrix (Fin n) (Fin n) R := P.rep g
    let J : Matrix (Fin n) (Fin n) R := P.gram
    change Matrix.transpose (((ψ (P.involution.conj g) : R) • (1 : Matrix (Fin n) (Fin n) R)) *
        Rc) * J * (((ψ g : R) • (1 : Matrix (Fin n) (Fin n) R)) * Rg) =
      ((ψ (P.involution.conj g) : R) * (ψ g : R) * (P.multiplier g : R)) • J
    rw [smul_one_mul, smul_one_mul, Matrix.transpose_smul, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, P.equivariance g, smul_smul, smul_smul]

/-- Orthogonal or symplectic direct sum of two polarized matrix representations sharing the same
group involution, multiplier character, and Gram symmetry sign. -/
def directSum {m : ℕ} (P₁ : PolarizedMatrixRep m G R) (P₂ : PolarizedMatrixRep n G R)
    (hinv : P₁.involution = P₂.involution) (hmul : P₁.multiplier = P₂.multiplier)
    (hsign : P₁.sign = P₂.sign) : PolarizedMatrixRep (m + n) G R where
  involution := P₁.involution
  multiplier := P₁.multiplier
  rep :=
    { toFun := fun g ↦ blockDiagUnit (P₁.rep g) (P₂.rep g)
      map_one' := by
        apply Units.ext
        change blockDiagMat (P₁.mat 1) (P₂.mat 1) = 1
        rw [P₁.mat_one, P₂.mat_one, blockDiagMat_one]
      map_mul' := fun g h ↦ by
        apply Units.ext
        change blockDiagMat (P₁.mat (g * h)) (P₂.mat (g * h)) =
          blockDiagMat (P₁.mat g) (P₂.mat g) * blockDiagMat (P₁.mat h) (P₂.mat h)
        rw [P₁.mat_mul, P₂.mat_mul, blockDiagMat_mul] }
  gram := blockDiagUnit P₁.gram P₂.gram
  sign := P₁.sign
  sign_sq := P₁.sign_sq
  gram_transpose := by
    let J₁ : Matrix (Fin m) (Fin m) R := P₁.gram
    let J₂ : Matrix (Fin n) (Fin n) R := P₂.gram
    change Matrix.transpose (blockDiagMat J₁ J₂) = (P₁.sign : R) • blockDiagMat J₁ J₂
    rw [blockDiagMat_transpose, blockDiagMat_smul, P₁.gram_transpose, P₂.gram_transpose, ← hsign]
  equivariance g := by
    let R₁c : Matrix (Fin m) (Fin m) R := P₁.rep (P₁.involution.conj g)
    let R₂c : Matrix (Fin n) (Fin n) R := P₂.rep (P₁.involution.conj g)
    let R₁g : Matrix (Fin m) (Fin m) R := P₁.rep g
    let R₂g : Matrix (Fin n) (Fin n) R := P₂.rep g
    let J₁ : Matrix (Fin m) (Fin m) R := P₁.gram
    let J₂ : Matrix (Fin n) (Fin n) R := P₂.gram
    change Matrix.transpose (blockDiagMat R₁c R₂c) * blockDiagMat J₁ J₂ * blockDiagMat R₁g R₂g =
      (P₁.multiplier g : R) • blockDiagMat J₁ J₂
    rw [blockDiagMat_transpose, ← blockDiagMat_mul, ← blockDiagMat_mul, blockDiagMat_smul]
    have h₂ := P₂.equivariance g
    rw [← hinv, ← hmul] at h₂
    exact congrArg₂ blockDiagMat (P₁.equivariance g) h₂

/-- The matrix trace of `directSum` equals the sum of the constituent traces. -/
theorem directSum_trace {m : ℕ} (P₁ : PolarizedMatrixRep m G R) (P₂ : PolarizedMatrixRep n G R)
    (hinv : P₁.involution = P₂.involution) (hmul : P₁.multiplier = P₂.multiplier)
    (hsign : P₁.sign = P₂.sign) (g : G) :
    Matrix.trace ((P₁.directSum P₂ hinv hmul hsign).mat g) =
      Matrix.trace (P₁.mat g) + Matrix.trace (P₂.mat g) :=
  blockDiagMat_trace (P₁.mat g) (P₂.mat g)

end PolarizedMatrixRep

end PolarizedMatrixRep

/-! ### Polarized trace functions and pseudorepresentation symmetry -/

section PolarizedTraceFunction

/-- A central trace function `T : G → R` equipped with conjugate-inverse duality
`T(c(g)) = μ(g) * T(g⁻¹)`, modeling polarized pseudorepresentations as in Bellaiche and
Chenevier (2009), Section 1.8, and Chenevier and Harris (2013), Section 1. -/
structure PolarizedTraceFunction (G R : Type*) [Group G] [CommRing R] where
  /-- The group involution acting on arguments of the trace. -/
  involution : GroupInvolution G
  /-- The multiplier character scaling inverse traces. -/
  multiplier : G →* Rˣ
  /-- The underlying `R`-valued central function on `G`. -/
  trace : G → R
  /-- Centrality: `T(g * h) = T(h * g)` for all `g, h : G`. -/
  trace_mul_comm : ∀ g h : G, trace (g * h) = trace (h * g)
  /-- Polarized trace symmetry: `T(c(g)) = μ(g) * T(g⁻¹)`. -/
  trace_conj : ∀ g : G, trace (involution.conj g) = (multiplier g : R) * trace g⁻¹

namespace PolarizedTraceFunction

variable {G R S : Type*} [Group G] [CommRing R] [CommRing S]

/-- Extensionality for polarized trace functions with matching involution and multiplier. -/
theorem ext (T₁ T₂ : PolarizedTraceFunction G R)
    (hinv : T₁.involution = T₂.involution) (hmul : T₁.multiplier = T₂.multiplier)
    (htr : ∀ g : G, T₁.trace g = T₂.trace g) : T₁ = T₂ := by
  rcases T₁ with ⟨_, _, tr₁, _, _⟩
  rcases T₂ with ⟨_, _, tr₂, _, _⟩
  cases hinv
  cases hmul
  cases funext htr
  rfl

/-- Every polarized trace function is invariant under inner conjugation `g ↦ x * g * x⁻¹`. -/
theorem trace_conj_by (T : PolarizedTraceFunction G R) (x g : G) :
    T.trace (x * g * x⁻¹) = T.trace g := by
  rw [T.trace_mul_comm (x * g) x⁻¹, ← mul_assoc, inv_mul_cancel, one_mul]

/-- Fundamental involutive compatibility between `multiplier` and `trace`: for every `g : G`,
`(μ(c(g)) - μ(g)) * T(g⁻¹) = 0`. -/
theorem multiplier_involutive_on_trace (T : PolarizedTraceFunction G R) (g : G) :
    ((T.multiplier (T.involution.conj g) : R) - (T.multiplier g : R)) * T.trace g⁻¹ = 0 := by
  let uc : R := T.multiplier (T.involution.conj g)
  let uci : R := ↑(T.multiplier (T.involution.conj g))⁻¹
  have h1 : T.trace g⁻¹ = uci * T.trace (T.involution.conj g) := by
    calc
      T.trace g⁻¹ = T.trace (T.involution.conj (T.involution.conj g⁻¹)) := by
        rw [T.involution.conj_conj]
      _ = (T.multiplier (T.involution.conj g⁻¹) : R) * T.trace (T.involution.conj g⁻¹)⁻¹ :=
        T.trace_conj (T.involution.conj g⁻¹)
      _ = uci * T.trace (T.involution.conj g) := by
        dsimp only [uci]
        rw [T.involution.conj_inv, map_inv, inv_inv]
  have h2 : uc * T.trace g⁻¹ = (T.multiplier g : R) * T.trace g⁻¹ := by
    have hmul : uc * uci = 1 := Units.mul_inv _
    calc
      uc * T.trace g⁻¹ = (uc * uci) * T.trace (T.involution.conj g) := by rw [h1, mul_assoc]
      _ = (T.multiplier g : R) * T.trace g⁻¹ := by rw [hmul, one_mul, T.trace_conj g]
  rw [sub_mul]
  exact sub_eq_zero.mpr h2

/-- Over a ring without zero divisors, `T(g⁻¹) ≠ 0` forces `μ(c(g)) = μ(g)`. -/
theorem multiplier_conj_eq_of_trace_inv_ne_zero [NoZeroDivisors R]
    (T : PolarizedTraceFunction G R) {g : G} (htr : T.trace g⁻¹ ≠ 0) :
    T.multiplier (T.involution.conj g) = T.multiplier g := by
  have h := (mul_eq_zero.mp (T.multiplier_involutive_on_trace g)).resolve_right htr
  exact Units.ext (sub_eq_zero.mp h)

/-- Pointwise sum of two polarized trace functions sharing `(involution, multiplier)`. -/
def add (T₁ T₂ : PolarizedTraceFunction G R)
    (hinv : T₁.involution = T₂.involution) (hmul : T₁.multiplier = T₂.multiplier) :
    PolarizedTraceFunction G R where
  involution := T₁.involution
  multiplier := T₁.multiplier
  trace g := T₁.trace g + T₂.trace g
  trace_mul_comm g h := by rw [T₁.trace_mul_comm g h, T₂.trace_mul_comm g h]
  trace_conj g := by
    have h₂ := T₂.trace_conj g
    rw [← hinv, ← hmul] at h₂
    rw [T₁.trace_conj g, h₂, mul_add]

/-- Evaluation of a pointwise sum of polarized trace functions. -/
@[scoped simp] theorem add_trace (T₁ T₂ : PolarizedTraceFunction G R)
    (hinv : T₁.involution = T₂.involution) (hmul : T₁.multiplier = T₂.multiplier) (g : G) :
    (T₁.add T₂ hinv hmul).trace g = T₁.trace g + T₂.trace g := rfl

/-- Scalar multiple `r • T` of a polarized trace function by any `r : R`. -/
def smul (r : R) (T : PolarizedTraceFunction G R) : PolarizedTraceFunction G R where
  involution := T.involution
  multiplier := T.multiplier
  trace g := r * T.trace g
  trace_mul_comm g h := by rw [T.trace_mul_comm g h]
  trace_conj g := by
    rw [T.trace_conj g]
    ring

/-- Evaluation of a scalar multiple of a polarized trace function. -/
@[scoped simp] theorem smul_trace (r : R) (T : PolarizedTraceFunction G R) (g : G) :
    (T.smul r).trace g = r * T.trace g := rfl

/-- Pushforward of a polarized trace function along a ring homomorphism `φ : R →+* S`. -/
def mapRingHom (T : PolarizedTraceFunction G R) (φ : R →+* S) :
    PolarizedTraceFunction G S where
  involution := T.involution
  multiplier := (Units.map φ.toMonoidHom).comp T.multiplier
  trace g := φ (T.trace g)
  trace_mul_comm g h := by rw [T.trace_mul_comm g h]
  trace_conj g := by
    change φ (T.trace (T.involution.conj g)) = φ (T.multiplier g : R) * φ (T.trace g⁻¹)
    rw [T.trace_conj g, map_mul]

end PolarizedTraceFunction

/-- Canonical projection sending every polarized matrix representation `P` to its polarized
trace function `g ↦ trace(ρ(g))`. -/
def PolarizedMatrixRep.toPolarizedTraceFunction {n : ℕ} {G R : Type*} [Group G] [CommRing R]
    (P : PolarizedMatrixRep n G R) : PolarizedTraceFunction G R where
  involution := P.involution
  multiplier := P.multiplier
  trace g := Matrix.trace (P.mat g)
  trace_mul_comm g h := by
    rw [P.mat_mul, P.mat_mul]
    exact Matrix.trace_mul_comm (P.mat g) (P.mat h)
  trace_conj g := by
    unfold PolarizedMatrixRep.mat
    rw [map_inv]
    exact P.polarized_trace_duality g

/-- Evaluated at `1 : G`, `P.toPolarizedTraceFunction` equals `(n : R)`. -/
theorem PolarizedMatrixRep.toPolarizedTraceFunction_one {n : ℕ} {G R : Type*}
    [Group G] [CommRing R] (P : PolarizedMatrixRep n G R) :
    P.toPolarizedTraceFunction.trace 1 = (n : R) := by
  change Matrix.trace (P.mat 1) = (n : R)
  rw [P.mat_one, Matrix.trace_one, Fintype.card_fin]

/-- Base change of a polarized matrix representation commutes with `toPolarizedTraceFunction`. -/
theorem PolarizedMatrixRep.toPolarizedTraceFunction_baseChange {n : ℕ} {G R S : Type*}
    [Group G] [CommRing R] [CommRing S] (P : PolarizedMatrixRep n G R) (φ : R →+* S) :
    (P.baseChange φ).toPolarizedTraceFunction = P.toPolarizedTraceFunction.mapRingHom φ := by
  apply PolarizedTraceFunction.ext
  · rfl
  · rfl
  · intro g
    change Matrix.trace (φ.mapMatrix (P.mat g)) = φ (Matrix.trace (P.mat g))
    unfold Matrix.trace Matrix.diag
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, map_sum]

/-- The zero trace function for any group involution `c` and multiplier `μ`. -/
def zeroPolarizedTrace {G R : Type*} [Group G] [CommRing R]
    (c : GroupInvolution G) (μ : G →* Rˣ) : PolarizedTraceFunction G R where
  involution := c
  multiplier := μ
  trace _ := 0
  trace_mul_comm _ _ := rfl
  trace_conj _ := by rw [mul_zero]

/-- Evaluation of the zero polarized trace function is identically `0`. -/
@[scoped simp]
theorem zeroPolarizedTrace_trace {G R : Type*} [Group G] [CommRing R]
    (c : GroupInvolution G) (μ : G →* Rˣ) (g : G) :
    (zeroPolarizedTrace c μ).trace g = 0 :=
  rfl

/-- Concrete polarized trace function `(g₁, g₂) ↦ χ(g₁) + χ(g₂⁻¹)` on `G × G` under
`swapInvolution G` with trivial multiplier `μ = 1`. -/
def swapPairPolarizedTrace {G R : Type*} [Group G] [CommRing R] (χ : G →* Rˣ) :
    PolarizedTraceFunction (G × G) R where
  involution := swapInvolution G
  multiplier := 1
  trace p := (χ p.1 : R) + (χ p.2⁻¹ : R)
  trace_mul_comm p q := by
    change (χ (p.1 * q.1) : R) + (χ (p.2 * q.2)⁻¹ : R) =
      (χ (q.1 * p.1) : R) + (χ (q.2 * p.2)⁻¹ : R)
    rw [mul_inv_rev, mul_inv_rev, map_mul, map_mul, map_mul, map_mul]
    push_cast
    ring
  trace_conj p := by
    change (χ p.2 : R) + (χ p.1⁻¹ : R) =
      ((1 : Rˣ) : R) * ((χ p.1⁻¹ : R) + (χ p.2⁻¹⁻¹ : R))
    rw [inv_inv, Units.val_one, one_mul, add_comm]

/-- Conjugate-dual character pair trace `g ↦ χ(g) + μ(g) * χ(c(g⁻¹))` associated to any
`PolarizedMultiplier c R` and character `χ : G →* Rˣ`. -/
def selfDualCharPair {G R : Type*} [Group G] [CommRing R]
    (c : GroupInvolution G) (μ : PolarizedMultiplier c R) (χ : G →* Rˣ) :
    PolarizedTraceFunction G R where
  involution := c
  multiplier := μ.char
  trace g := (χ g : R) + (μ.char g : R) * (χ (c.conj g⁻¹) : R)
  trace_mul_comm g h := by
    rw [mul_inv_rev, mul_inv_rev, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul,
      map_mul, map_mul]
    push_cast
    ring
  trace_conj g := by
    rw [μ.conj_eq g, c.conj_inv, c.conj_conj, inv_inv]
    have hμ : (μ.char g : R) * (μ.char g⁻¹ : R) = 1 := by
      rw [map_inv]
      exact Units.mul_inv (μ.char g)
    calc
      (χ (c.conj g) : R) + (μ.char g : R) * (χ g⁻¹ : R) =
          (μ.char g : R) * (χ g⁻¹ : R) +
            ((μ.char g : R) * (μ.char g⁻¹ : R)) * (χ (c.conj g) : R) := by
        rw [hμ, one_mul, add_comm]
      _ = (μ.char g : R) * ((χ g⁻¹ : R) + (μ.char g⁻¹ : R) * (χ (c.conj g) : R)) := by
        ring

end PolarizedTraceFunction

/-! ### Regular algebraic conjugate self-dual cohomological weights -/

section PolarizedWeights

/-- Regular algebraic conjugate self-dual weight sequence of rank `n`, consisting of a strictly
decreasing integer vector `weight : Fin n → ℤ` and a purity integer `purity` satisfying
`weight i + weight (Fin.rev i) = purity` for every `i : Fin n`, following Clozel, Harris, and
Taylor (2008) and Chenevier and Harris (2013), Section 1.2. -/
structure PolarizedWeights (n : ℕ) where
  /-- Strictly decreasing sequence of cohomological weights. -/
  weight : Fin n → ℤ
  /-- Constant purity sum across opposite indices `i` and `Fin.rev i`. -/
  purity : ℤ
  /-- Regularity condition: weights are strictly decreasing with the index. -/
  strict_anti : StrictAnti weight
  /-- Conjugate self-dual symmetry `w_i + w_{n - 1 - i} = purity`. -/
  conj_sum : ∀ i : Fin n, weight i + weight (Fin.rev i) = purity

namespace PolarizedWeights

variable {n : ℕ}

/-- Two polarized weight structures coincide when their weights and purity coincide. -/
theorem ext {W₁ W₂ : PolarizedWeights n} (hw : ∀ i : Fin n, W₁.weight i = W₂.weight i)
    (hp : W₁.purity = W₂.purity) : W₁ = W₂ := by
  rcases W₁ with ⟨_, _, _, _⟩
  rcases W₂ with ⟨_, _, _, _⟩
  cases funext hw
  cases hp
  rfl

/-- Every regular polarized weight sequence is antitone. -/
theorem antitone (W : PolarizedWeights n) : Antitone W.weight := W.strict_anti.antitone

/-- All `n` weights in a regular polarized weight sequence are pairwise distinct. -/
theorem weight_injective (W : PolarizedWeights n) : Function.Injective W.weight :=
  W.strict_anti.injective

/-- Explicit reflection formula `weight (Fin.rev i) = purity - weight i`. -/
theorem weight_rev_eq (W : PolarizedWeights n) (i : Fin n) :
    W.weight (Fin.rev i) = W.purity - W.weight i := eq_sub_of_add_eq' (W.conj_sum i)

/-- In odd rank `2 * k + 1`, twice the middle weight equals `W.purity`. -/
theorem two_mul_middle_weight (k : ℕ) (W : PolarizedWeights (2 * k + 1)) :
    2 * W.weight ⟨k, by omega⟩ = W.purity := by
  let mid : Fin (2 * k + 1) := ⟨k, by omega⟩
  have hrev : Fin.rev mid = mid := by
    apply Fin.ext
    rw [Fin.val_rev]
    change 2 * k + 1 - (k + 1) = k
    omega
  have hsum := W.conj_sum mid
  rw [hrev, ← two_mul] at hsum
  exact hsum

/-- Parity obstruction in odd rank: every `PolarizedWeights n` with `Odd n` has `Even W.purity`. -/
theorem even_purity_of_odd (hn : Odd n) (W : PolarizedWeights n) : Even W.purity := by
  rcases hn with ⟨k, rfl⟩
  refine ⟨W.weight ⟨k, by omega⟩, ?_⟩
  rw [← two_mul]
  exact (W.two_mul_middle_weight k).symm

/-- Sharpness of the odd-rank parity constraint: no regular conjugate self-dual weight sequence
exists in odd dimension `2 * k + 1` with odd purity. -/
theorem no_odd_rank_odd_purity (k : ℕ) :
    ¬ ∃ W : PolarizedWeights (2 * k + 1), Odd W.purity := by
  rintro ⟨W, hodd⟩
  exact (Int.not_odd_iff_even.mpr (W.even_purity_of_odd ⟨k, rfl⟩)) hodd

/-- Twice the total sum of a polarized weight sequence equals `n * W.purity`. -/
theorem two_mul_sum_weight (W : PolarizedWeights n) :
    2 * (∑ i : Fin n, W.weight i) = (n : ℤ) * W.purity := by
  have hrev_sum : (∑ i : Fin n, W.weight (Fin.rev i)) = ∑ i : Fin n, W.weight i :=
    Equiv.sum_comp Fin.revPerm W.weight
  have hpair :
      (∑ i : Fin n, W.weight i) + (∑ i : Fin n, W.weight (Fin.rev i)) =
        ∑ i : Fin n, W.purity := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ ↦ W.conj_sum i)
  rw [hrev_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← two_mul] at hpair
  exact hpair

/-- Tate twist shifting every weight by `t : ℤ` and shifting the purity integer by `2 * t`. -/
def tateTwist (W : PolarizedWeights n) (t : ℤ) : PolarizedWeights n where
  weight i := W.weight i + t
  purity := W.purity + 2 * t
  strict_anti _ _ hij := add_lt_add_left (W.strict_anti hij) t
  conj_sum i := by
    calc
      (W.weight i + t) + (W.weight (Fin.rev i) + t) =
          (W.weight i + W.weight (Fin.rev i)) + 2 * t := by ring
      _ = W.purity + 2 * t := by rw [W.conj_sum i]

/-- Evaluation of `tateTwist` at index `i` adds `t` to `W.weight i`. -/
@[scoped simp]
theorem tateTwist_weight (W : PolarizedWeights n) (t : ℤ) (i : Fin n) :
    (W.tateTwist t).weight i = W.weight i + t :=
  rfl

/-- Iterated Tate twists add their integer shift parameters. -/
theorem tateTwist_tateTwist (W : PolarizedWeights n) (s t : ℤ) :
    (W.tateTwist s).tateTwist t = W.tateTwist (s + t) := by
  refine ext (fun i ↦ add_assoc (W.weight i) s t) ?_
  change W.purity + 2 * s + 2 * t = W.purity + 2 * (s + t)
  ring

/-- Hodge-Tate `ρ`-shifted weight `htWeight i = weight i + (n - 1 - i)` associating strictly
separated Hodge-Tate numbers to a cohomological weight vector as in Clozel, Harris, and Taylor
(2008), Section 2.4. -/
def htWeight (W : PolarizedWeights n) (i : Fin n) : ℤ :=
  W.weight i + ((n : ℤ) - 1 - (i.val : ℤ))

/-- Distinct Hodge-Tate `ρ`-shifted weights of a strictly decreasing weight sequence are separated
by at least `2`. -/
theorem htWeight_gap_ge_two (W : PolarizedWeights n) {i j : Fin n} (hij : i < j) :
    W.htWeight j + 2 ≤ W.htWeight i := by
  unfold htWeight
  have hw : W.weight j + 1 ≤ W.weight i := W.strict_anti hij
  have hlt : (i.val : ℤ) < (j.val : ℤ) := Nat.cast_lt.mpr hij
  calc
    W.weight j + ((n : ℤ) - 1 - (j.val : ℤ)) + 2 =
        (W.weight j + 1) + ((n : ℤ) - 1 - ((j.val : ℤ) - 1)) := by ring
    _ ≤ W.weight i + ((n : ℤ) - 1 - (i.val : ℤ)) := by
      apply add_le_add hw
      omega

/-- The Hodge-Tate `ρ`-shifted weight sequence is strictly decreasing. -/
theorem htWeight_strictAnti (W : PolarizedWeights n) : StrictAnti W.htWeight := by
  intro i j hij
  have hgap := W.htWeight_gap_ge_two hij
  calc
    W.htWeight j < W.htWeight j + 2 := by omega
    _ ≤ W.htWeight i := hgap

/-- Opposite Hodge-Tate `ρ`-shifted weights sum to `W.purity + (n - 1)`. -/
theorem htWeight_conj_sum (W : PolarizedWeights n) (i : Fin n) :
    W.htWeight i + W.htWeight (Fin.rev i) = W.purity + ((n : ℤ) - 1) := by
  unfold htWeight
  have hrev : ((Fin.rev i).val : ℤ) = (n : ℤ) - 1 - (i.val : ℤ) := by
    have hr := Fin.val_rev i
    have hi := i.isLt
    omega
  calc
    (W.weight i + ((n : ℤ) - 1 - (i.val : ℤ))) +
        (W.weight (Fin.rev i) + ((n : ℤ) - 1 - ((Fin.rev i).val : ℤ))) =
        (W.weight i + W.weight (Fin.rev i)) +
          (((n : ℤ) - 1 - (i.val : ℤ)) + ((n : ℤ) - 1 - ((Fin.rev i).val : ℤ))) := by ring
    _ = W.purity + ((n : ℤ) - 1) := by
      rw [W.conj_sum i, hrev]
      ring

end PolarizedWeights

/-- Canonical rank-two polarized weight `(k - 1, 0)` of purity `k - 1` attached to a holomorphic
elliptic modular form of weight `k ≥ 2`. -/
def rankTwoEllipticWeight (k : ℤ) (hk : 2 ≤ k) : PolarizedWeights 2 where
  weight := ![k - 1, 0]
  purity := k - 1
  strict_anti i j hij := by
    fin_cases i
    · fin_cases j
      · exact False.elim (lt_irrefl _ hij)
      · exact sub_pos.mpr (by omega)
    · fin_cases j
      · exact False.elim (Nat.not_lt_zero _ hij)
      · exact False.elim (lt_irrefl _ hij)
  conj_sum i := by
    fin_cases i
    · exact add_zero (k - 1)
    · exact zero_add (k - 1)

/-- Arithmetic-progression polarized weights `i ↦ base + step * (n - 1 - i)` in arbitrary rank `n`
for any positive step `0 < step` and integer offset `base`. -/
def arithmeticProgressionWeight (n : ℕ) (step : ℤ) (hstep : 0 < step) (base : ℤ) :
    PolarizedWeights n where
  weight i := base + step * ((n : ℤ) - 1 - (i.val : ℤ))
  purity := 2 * base + step * ((n : ℤ) - 1)
  strict_anti i j hij := by
    have hval : (i.val : ℤ) < (j.val : ℤ) := Nat.cast_lt.mpr hij
    have hdiff : ((n : ℤ) - 1 - (j.val : ℤ)) < ((n : ℤ) - 1 - (i.val : ℤ)) := by omega
    exact add_lt_add_right (mul_lt_mul_of_pos_left hdiff hstep) base
  conj_sum i := by
    have hcast : ((Fin.rev i).val : ℤ) = (n : ℤ) - 1 - (i.val : ℤ) := by
      have hrev := Fin.val_rev i
      have hi := i.isLt
      omega
    rw [hcast]
    ring

end PolarizedWeights

/-! ### Ground producers and sharpness counterexamples for polarized matrix representations -/

section ProducersAndCounterexamples

private theorem mat2_ext {R : Type*} {A B : Matrix (Fin 2) (Fin 2) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

/-- The standard `2 × 2` symplectic Gram matrix `![![0, 1], ![-1, 0]]` over `R`. -/
def polarizedSymplecticGramTwo (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![0, 1], ![-1, 0]]

private theorem polarizedSymplecticGramTwo_mul_neg (R : Type*) [CommRing R] :
    polarizedSymplecticGramTwo R * (-polarizedSymplecticGramTwo R) = 1 :=
  mat2_ext (by simp [polarizedSymplecticGramTwo, Matrix.mul_apply])
    (by simp [polarizedSymplecticGramTwo, Matrix.mul_apply])
    (by simp [polarizedSymplecticGramTwo, Matrix.mul_apply])
    (by simp [polarizedSymplecticGramTwo, Matrix.mul_apply])

/-- Invertible unit packaging of `polarizedSymplecticGramTwo R`. -/
def polarizedSymplecticGramTwoUnit (R : Type*) [CommRing R] : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := polarizedSymplecticGramTwo R
  inv := -polarizedSymplecticGramTwo R
  val_inv := by exact polarizedSymplecticGramTwo_mul_neg R
  inv_val := by rw [neg_mul, ← mul_neg, polarizedSymplecticGramTwo_mul_neg]

/-- Skew-symmetry of the rank-two symplectic Gram matrix: `Jᵀ = (-1) • J`. -/
theorem polarizedSymplecticGramTwo_transpose (R : Type*) [CommRing R] :
    Matrix.transpose (polarizedSymplecticGramTwo R) = (-1 : R) • polarizedSymplecticGramTwo R :=
  mat2_ext (by simp [polarizedSymplecticGramTwo]) (by simp [polarizedSymplecticGramTwo])
    (by simp [polarizedSymplecticGramTwo]) (by simp [polarizedSymplecticGramTwo])

/-- Universal rank-two symplectic identity: for every `2 × 2` matrix `A` over a commutative ring,
`Aᵀ * J * A = det(A) • J`. -/
theorem transpose_mul_polarizedSymplecticGramTwo_mul {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) :
    Matrix.transpose A * polarizedSymplecticGramTwo R * A =
      Matrix.det A • polarizedSymplecticGramTwo R := by
  refine mat2_ext ?_ ?_ ?_ ?_
  · simp [polarizedSymplecticGramTwo, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
    ring
  · simp [polarizedSymplecticGramTwo, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
    ring
  · simp [polarizedSymplecticGramTwo, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
    ring
  · simp [polarizedSymplecticGramTwo, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
    ring

/-- Universal symplectic polarization of an arbitrary `GL_2(R)` Galois representation `ρ`:
every `ρ : G →* (Matrix (Fin 2) (Fin 2) R)ˣ` is symplectically self-dual (`c = id`, `sign = -1`)
with multiplier `g ↦ det(ρ(g))`. -/
def symplecticRankTwo {G R : Type*} [Group G] [CommRing R]
    (ρ : G →* (Matrix (Fin 2) (Fin 2) R)ˣ) : PolarizedMatrixRep 2 G R where
  involution := idInvolution G
  multiplier := (Units.map Matrix.detMonoidHom).comp ρ
  rep := ρ
  gram := polarizedSymplecticGramTwoUnit R
  sign := -1
  sign_sq := Units.ext (by norm_num)
  gram_transpose := by
    change Matrix.transpose (polarizedSymplecticGramTwo R) =
      ((-1 : Rˣ) : R) • polarizedSymplecticGramTwo R
    rw [Units.val_neg, Units.val_one]
    exact polarizedSymplecticGramTwo_transpose R
  equivariance _ := transpose_mul_polarizedSymplecticGramTwo_mul _

/-- Classical `GL_2` trace-inverse identity `trace(A) = det(A) * trace(A⁻¹)`, recovered directly
from `symplecticRankTwo` and `polarized_trace_duality`. -/
theorem gl2_trace_eq_det_mul_trace_inv {R : Type*} [CommRing R]
    (A : (Matrix (Fin 2) (Fin 2) R)ˣ) :
    Matrix.trace (A : Matrix (Fin 2) (Fin 2) R) =
      Matrix.det (A : Matrix (Fin 2) (Fin 2) R) *
        Matrix.trace ((A⁻¹ : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R) :=
  (symplecticRankTwo (MonoidHom.id (Matrix (Fin 2) (Fin 2) R)ˣ)).polarized_trace_duality A

private theorem shear_mul {R : Type*} [CommRing R] (a b : R) :
    Matrix.of ![![1, a], ![0, 1]] * Matrix.of ![![1, b], ![0, 1]] =
      Matrix.of ![![1, a + b], ![0, 1]] :=
  mat2_ext (by simp [Matrix.mul_apply]) (by simp [Matrix.mul_apply, add_comm])
    (by simp [Matrix.mul_apply]) (by simp [Matrix.mul_apply])

private theorem shear_zero {R : Type*} [CommRing R] :
    Matrix.of ![![(1 : R), 0], ![0, 1]] = 1 :=
  mat2_ext (by simp) (by simp) (by simp) (by simp)

/-- Upper unipotent shear homomorphism `Multiplicative ℤ →* (Matrix (Fin 2) (Fin 2) R)ˣ` sending
`n` to `![![1, n], ![0, 1]]`. -/
def polarizedUpperShearHom (R : Type*) [CommRing R] :
    Multiplicative ℤ →* (Matrix (Fin 2) (Fin 2) R)ˣ where
  toFun n :=
    { val := Matrix.of ![![1, ((Multiplicative.toAdd n : ℤ) : R)], ![0, 1]]
      inv := Matrix.of ![![1, -((Multiplicative.toAdd n : ℤ) : R)], ![0, 1]]
      val_inv := by rw [shear_mul, add_neg_cancel, shear_zero]
      inv_val := by rw [shear_mul, neg_add_cancel, shear_zero] }
  map_one' := by
    apply Units.ext
    change Matrix.of ![![(1 : R), ((0 : ℤ) : R)], ![0, 1]] = 1
    rw [Int.cast_zero, shear_zero]
  map_mul' m n := by
    apply Units.ext
    change Matrix.of ![![1, ((Multiplicative.toAdd (m * n) : ℤ) : R)], ![0, 1]] =
      Matrix.of ![![1, ((Multiplicative.toAdd m : ℤ) : R)], ![0, 1]] *
        Matrix.of ![![1, ((Multiplicative.toAdd n : ℤ) : R)], ![0, 1]]
    rw [toAdd_mul, Int.cast_add, shear_mul]

/-- Non-semisimple symplectic `SL_2` ground producer on `Multiplicative ℤ` with trivial multiplier
`μ = 1` and `sign = -1`. -/
def unipotentShearSymplecticRep (R : Type*) [CommRing R] :
    PolarizedMatrixRep 2 (Multiplicative ℤ) R where
  involution := idInvolution (Multiplicative ℤ)
  multiplier := 1
  rep := polarizedUpperShearHom R
  gram := polarizedSymplecticGramTwoUnit R
  sign := -1
  sign_sq := Units.ext (by norm_num)
  gram_transpose := by
    change Matrix.transpose (polarizedSymplecticGramTwo R) =
      ((-1 : Rˣ) : R) • polarizedSymplecticGramTwo R
    rw [Units.val_neg, Units.val_one]
    exact polarizedSymplecticGramTwo_transpose R
  equivariance n := by
    let Un : Matrix (Fin 2) (Fin 2) R := polarizedUpperShearHom R n
    have h := transpose_mul_polarizedSymplecticGramTwo_mul Un
    have hdet : Matrix.det Un = 1 := by simp [Un, polarizedUpperShearHom, Matrix.det_fin_two]
    change Matrix.transpose Un * polarizedSymplecticGramTwo R * Un =
      ((1 : Rˣ) : R) • polarizedSymplecticGramTwo R
    rw [h, hdet, Units.val_one]

/-- Symmetric anti-diagonal `2 × 2` Gram matrix `![![0, 1], ![1, 0]]`. -/
def antiDiagTwo (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![0, 1], ![1, 0]]

private theorem antiDiagTwo_sq (R : Type*) [CommRing R] :
    antiDiagTwo R * antiDiagTwo R = 1 :=
  mat2_ext (by simp [antiDiagTwo, Matrix.mul_apply]) (by simp [antiDiagTwo, Matrix.mul_apply])
    (by simp [antiDiagTwo, Matrix.mul_apply]) (by simp [antiDiagTwo, Matrix.mul_apply])

/-- Invertible unit packaging of `antiDiagTwo R` (`J * J = 1`). -/
def antiDiagTwoUnit (R : Type*) [CommRing R] : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := antiDiagTwo R
  inv := antiDiagTwo R
  val_inv := by exact antiDiagTwo_sq R
  inv_val := by exact antiDiagTwo_sq R

/-- Symmetry of the anti-diagonal hyperbolic Gram matrix: `Jᵀ = 1 • J`. -/
theorem antiDiagTwo_transpose (R : Type*) [CommRing R] :
    Matrix.transpose (antiDiagTwo R) = (1 : R) • antiDiagTwo R :=
  mat2_ext (by simp [antiDiagTwo]) (by simp [antiDiagTwo])
    (by simp [antiDiagTwo]) (by simp [antiDiagTwo])

private theorem diag_pair_one {R : Type*} [CommRing R] :
    Matrix.diagonal ![(1 : R), 1] = 1 :=
  mat2_ext (by simp) (by simp) (by simp) (by simp)

private theorem diag_pair_unit_mul {R : Type*} [CommRing R] (u v : Rˣ) :
    Matrix.diagonal ![(u : R), (v : R)] *
      Matrix.diagonal ![((u⁻¹ : Rˣ) : R), ((v⁻¹ : Rˣ) : R)] = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  refine (congrArg Matrix.diagonal ?_).trans diag_pair_one
  ext i
  fin_cases i
  · simp
  · simp

/-- Diagonal `2 × 2` invertible matrix attached to a pair of units `(u, v) : Rˣ × Rˣ`. -/
def diagTwoUnitHom (R : Type*) [CommRing R] :
    Rˣ × Rˣ →* (Matrix (Fin 2) (Fin 2) R)ˣ where
  toFun p :=
    { val := Matrix.diagonal ![(p.1 : R), (p.2 : R)]
      inv := Matrix.diagonal ![((p.1⁻¹ : Rˣ) : R), ((p.2⁻¹ : Rˣ) : R)]
      val_inv := by exact diag_pair_unit_mul p.1 p.2
      inv_val := by simpa only [inv_inv] using diag_pair_unit_mul p.1⁻¹ p.2⁻¹ }
  map_one' := by exact Units.ext diag_pair_one
  map_mul' p q := by
    apply Units.ext
    change Matrix.diagonal ![((p.1 * q.1 : Rˣ) : R), ((p.2 * q.2 : Rˣ) : R)] =
      Matrix.diagonal ![(p.1 : R), (p.2 : R)] * Matrix.diagonal ![(q.1 : R), (q.2 : R)]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    fin_cases i
    · rfl
    · rfl

private theorem diag_antiDiag_diag {R : Type*} [CommRing R] (a b c d : R) :
    Matrix.transpose (Matrix.diagonal ![a, b]) * antiDiagTwo R * Matrix.diagonal ![c, d] =
      Matrix.of ![![0, a * d], ![b * c, 0]] :=
  mat2_ext (by simp [antiDiagTwo, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [antiDiagTwo, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [antiDiagTwo, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [antiDiagTwo, Matrix.mul_apply, Fin.sum_univ_two])

/-- Orthogonal (`sign = +1`) hyperbolic rank-two polarized representation
`g ↦ diag(χ(g), μ(g) * χ(c(g))⁻¹)` paired against `antiDiagTwo R`. -/
def hyperbolicRankTwo {G R : Type*} [Group G] [CommRing R]
    (c : GroupInvolution G) (μ : PolarizedMultiplier c R) (χ : G →* Rˣ) :
    PolarizedMatrixRep 2 G R where
  involution := c
  multiplier := μ.char
  rep :=
    (diagTwoUnitHom R).comp
      { toFun := fun g ↦ (χ g, μ.char g * (χ (c.conj g))⁻¹)
        map_one' := Prod.ext (map_one χ) (by simp)
        map_mul' := fun g h ↦ Prod.ext (map_mul χ g h) (by
          simp only [Prod.mk_mul_mk, map_mul, mul_inv]
          exact mul_mul_mul_comm (μ.char g) (μ.char h) (χ (c.conj g))⁻¹ (χ (c.conj h))⁻¹) }
  gram := antiDiagTwoUnit R
  sign := 1
  sign_sq := mul_one 1
  gram_transpose := by
    change Matrix.transpose (antiDiagTwo R) = ((1 : Rˣ) : R) • antiDiagTwo R
    rw [Units.val_one]
    exact antiDiagTwo_transpose R
  equivariance g := by
    change Matrix.transpose
        (Matrix.diagonal
          ![(χ (c.conj g) : R), ((μ.char (c.conj g) * (χ (c.conj (c.conj g)))⁻¹ : Rˣ) : R)]) *
        antiDiagTwo R *
        Matrix.diagonal ![(χ g : R), ((μ.char g * (χ (c.conj g))⁻¹ : Rˣ) : R)] =
      (μ.char g : R) • antiDiagTwo R
    rw [μ.conj_eq g, c.conj_conj g, diag_antiDiag_diag]
    have h₁ : (χ (c.conj g) : R) * (((χ (c.conj g))⁻¹ : Rˣ) : R) = 1 :=
      Units.mul_inv (χ (c.conj g))
    have h₂ : (((χ g)⁻¹ : Rˣ) : R) * (χ g : R) = 1 := Units.inv_mul (χ g)
    refine mat2_ext (by simp [antiDiagTwo]) ?_ ?_ (by simp [antiDiagTwo])
    · simp only [antiDiagTwo, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Units.val_mul, Matrix.smul_apply, smul_eq_mul, mul_one]
      rw [mul_left_comm, h₁, mul_one]
    · simp only [antiDiagTwo, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Units.val_mul, Matrix.smul_apply, smul_eq_mul, mul_one]
      rw [mul_assoc, h₂, mul_one]

/-- The polarized trace function of `hyperbolicRankTwo c μ χ` coincides with `selfDualCharPair`. -/
theorem toPolarizedTraceFunction_hyperbolicRankTwo {G R : Type*} [Group G] [CommRing R]
    (c : GroupInvolution G) (μ : PolarizedMultiplier c R) (χ : G →* Rˣ) :
    (hyperbolicRankTwo c μ χ).toPolarizedTraceFunction = selfDualCharPair c μ χ := by
  apply PolarizedTraceFunction.ext
  · rfl
  · rfl
  · intro g
    change Matrix.trace
        (Matrix.diagonal ![(χ g : R), ((μ.char g * (χ (c.conj g))⁻¹ : Rˣ) : R)]) =
      (χ g : R) + (μ.char g : R) * (χ (c.conj g⁻¹) : R)
    rw [c.conj_inv, map_inv]
    simp [Matrix.trace, Fin.sum_univ_two]

/-- Split-place hyperbolic rank-two representation `(g₁, g₂) ↦ diag(χ(g₁), χ(g₂)⁻¹)` on `G × G`
with `swapInvolution G`, trivial multiplier `μ = 1`, and orthogonal sign `+1`. -/
def hyperbolicSwapRankTwo {G R : Type*} [Group G] [CommRing R] (χ : G →* Rˣ) :
    PolarizedMatrixRep 2 (G × G) R :=
  hyperbolicRankTwo (swapInvolution G) (trivialPolarizedMultiplier (swapInvolution G) R)
    (χ.comp (MonoidHom.fst G G))

/-- The trace of `hyperbolicSwapRankTwo χ` coincides with `swapPairPolarizedTrace χ`. -/
theorem toPolarizedTraceFunction_hyperbolicSwapRankTwo {G R : Type*} [Group G] [CommRing R]
    (χ : G →* Rˣ) :
    (hyperbolicSwapRankTwo χ).toPolarizedTraceFunction = swapPairPolarizedTrace χ := by
  apply PolarizedTraceFunction.ext
  · rfl
  · rfl
  · intro p
    rw [hyperbolicSwapRankTwo, toPolarizedTraceFunction_hyperbolicRankTwo]
    change (χ p.1 : R) + ((1 : Rˣ) : R) * (χ p.2⁻¹ : R) = (χ p.1 : R) + (χ p.2⁻¹ : R)
    rw [Units.val_one, one_mul]

/-! ### Sharpness counterexamples and algebraic obstructions -/

/-- Odd-rank symplectic obstruction: over any characteristic-zero domain `R`, no symplectic
(`sign = -1`) `PolarizedMatrixRep` exists in any odd rank `n`. -/
theorem no_symplectic_polarizedMatrixRep_of_odd {n : ℕ} (hn : Odd n)
    (G R : Type*) [Group G] [CommRing R] [NoZeroDivisors R] [CharZero R] :
    ¬ ∃ P : PolarizedMatrixRep n G R, P.sign = -1 := by
  rintro ⟨P, hsign⟩
  let dJ := Matrix.det (P.gram : Matrix (Fin n) (Fin n) R)
  have hdet_tr : dJ = (-1 : R) * dJ := by
    have h := congrArg Matrix.det P.gram_transpose
    simpa only [dJ, Matrix.det_transpose, hsign, Units.val_neg, Units.val_one, Matrix.det_smul,
      Fintype.card_fin, hn.neg_one_pow] using h
  have htwo : (2 : R) * dJ = 0 := by
    calc
      (2 : R) * dJ = dJ + dJ := two_mul dJ
      _ = (-1 : R) * dJ + dJ := by nth_rw 1 [hdet_tr]
      _ = 0 := by ring
  have hdet_zero : dJ = 0 := (mul_eq_zero.mp htwo).resolve_left two_ne_zero
  have hdet_unit :
      dJ * Matrix.det ((P.gram⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) :
        Matrix (Fin n) (Fin n) R) = 1 := by
    dsimp only [dJ]
    rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  rw [hdet_zero, zero_mul] at hdet_unit
  exact zero_ne_one hdet_unit

/-- In dimension `1` over `ℚ`, no symplectic (`sign = -1`) polarized representation exists. -/
theorem no_symplectic_polarizedMatrixRep_dim_one (G : Type*) [Group G] :
    ¬ ∃ P : PolarizedMatrixRep 1 G ℚ, P.sign = -1 :=
  no_symplectic_polarizedMatrixRep_of_odd ⟨0, rfl⟩ G ℚ

/-- In odd dimension `3` over `ℚ`, no symplectic (`sign = -1`) polarized representation exists. -/
theorem no_symplectic_polarizedMatrixRep_dim_three (G : Type*) [Group G] :
    ¬ ∃ P : PolarizedMatrixRep 3 G ℚ, P.sign = -1 :=
  no_symplectic_polarizedMatrixRep_of_odd ⟨1, rfl⟩ G ℚ

/-- Rational character `Multiplicative ℤ →* ℚˣ` sending `ofAdd k` to `2^k`. -/
def doublingChar : Multiplicative ℤ →* ℚˣ :=
  zpowersHom ℚˣ (Units.mk0 (2 : ℚ) (by norm_num))

/-- Unbalanced rank-two diagonal representation `ofAdd k ↦ diag(2^k, 1)` over `ℚ`. -/
def unbalancedDiagRep : Multiplicative ℤ →* (Matrix (Fin 2) (Fin 2) ℚ)ˣ :=
  (diagTwoUnitHom ℚ).comp
    { toFun := fun g ↦ (doublingChar g, 1)
      map_one' := Prod.ext (map_one doublingChar) rfl
      map_mul' := fun g h ↦ Prod.ext (map_mul doublingChar g h) (mul_one 1).symm }

private theorem unbalancedDiagRep_traces :
    Matrix.trace ((unbalancedDiagRep (Multiplicative.ofAdd 1) :
        (Matrix (Fin 2) (Fin 2) ℚ)ˣ) : Matrix (Fin 2) (Fin 2) ℚ) = 3 ∧
      Matrix.trace (((unbalancedDiagRep (Multiplicative.ofAdd 1))⁻¹ :
        (Matrix (Fin 2) (Fin 2) ℚ)ˣ) : Matrix (Fin 2) (Fin 2) ℚ) = 3 / 2 := by
  have hd : doublingChar (Multiplicative.ofAdd 1) = Units.mk0 (2 : ℚ) (by norm_num) := by
    unfold doublingChar
    rw [zpowersHom_apply, toAdd_ofAdd, zpow_one]
  constructor
  · change Matrix.trace (Matrix.diagonal ![(doublingChar (Multiplicative.ofAdd 1) : ℚ), 1]) = 3
    rw [hd]
    norm_num [Matrix.trace, Fin.sum_univ_two]
  · rw [← map_inv]
    change Matrix.trace
      (Matrix.diagonal ![(doublingChar (Multiplicative.ofAdd 1)⁻¹ : ℚ), 1]) = 3 / 2
    rw [map_inv, hd]
    norm_num [Matrix.trace, Fin.sum_univ_two]

/-- Violation of untwisted trace symmetry for `unbalancedDiagRep` at `Multiplicative.ofAdd 1`:
`trace(ρ(g₀)) = 3 ≠ 3 / 2 = trace(ρ(g₀)⁻¹)`. -/
theorem unbalancedDiagRep_trace_ne_inv_trace :
    Matrix.trace ((unbalancedDiagRep (Multiplicative.ofAdd 1) :
      (Matrix (Fin 2) (Fin 2) ℚ)ˣ) : Matrix (Fin 2) (Fin 2) ℚ) ≠
      Matrix.trace (((unbalancedDiagRep (Multiplicative.ofAdd 1))⁻¹ :
        (Matrix (Fin 2) (Fin 2) ℚ)ˣ) : Matrix (Fin 2) (Fin 2) ℚ) := by
  rw [unbalancedDiagRep_traces.1, unbalancedDiagRep_traces.2]
  norm_num

/-- Sharpness counterexample: `unbalancedDiagRep` admits no polarization with trivial involution
`idInvolution` and trivial multiplier `μ = 1` for any Gram matrix or sign. -/
theorem no_unitMultiplier_polarization_unbalancedDiagRep :
    ¬ ∃ P : PolarizedMatrixRep 2 (Multiplicative ℤ) ℚ,
      P.involution = idInvolution (Multiplicative ℤ) ∧
        P.multiplier = 1 ∧ P.rep = unbalancedDiagRep := by
  rintro ⟨P, hinv, hmul, hrep⟩
  have htr := P.polarized_trace_duality (Multiplicative.ofAdd 1)
  rw [hinv, idInvolution_conj, hmul, MonoidHom.one_apply, Units.val_one, one_mul, hrep] at htr
  exact unbalancedDiagRep_trace_ne_inv_trace htr

end ProducersAndCounterexamples

/-- Concrete identity involution on `Equiv.Perm (Fin 3)`. -/
def permThreeIdInvolution : GroupInvolution (Equiv.Perm (Fin 3)) :=
  idInvolution (Equiv.Perm (Fin 3))

/-- Concrete factor-swap involution on `Multiplicative ℤ × Multiplicative ℤ`. -/
def intPairSwapInvolution : GroupInvolution (Multiplicative ℤ × Multiplicative ℤ) :=
  swapInvolution (Multiplicative ℤ)

/-- Trivial `ℤ`-valued polarized multiplier on `Equiv.Perm (Fin 3)`. -/
def permThreeTrivialMultiplier : PolarizedMultiplier permThreeIdInvolution ℤ :=
  trivialPolarizedMultiplier permThreeIdInvolution ℤ

/-- Norm-square `ℚ`-valued polarized multiplier attached to `doublingChar` on `Multiplicative ℤ`. -/
def intDoublingNormMultiplier : PolarizedMultiplier (idInvolution (Multiplicative ℤ)) ℚ :=
  normPolarizedMultiplier (idInvolution (Multiplicative ℤ)) doublingChar

/-- Concrete integral symplectic rank-two unipotent shear representation on `Multiplicative ℤ`. -/
def intShearSymplecticRep : PolarizedMatrixRep 2 (Multiplicative ℤ) ℤ :=
  unipotentShearSymplecticRep ℤ

/-- Concrete rational hyperbolic swap rank-two representation attached to `doublingChar`. -/
def ratDoublingSwapHyperbolicRep :
    PolarizedMatrixRep 2 (Multiplicative ℤ × Multiplicative ℤ) ℚ :=
  hyperbolicSwapRankTwo doublingChar

/-- Polarized trace function of `intShearSymplecticRep` over `ℤ`. -/
def intShearPolarizedTrace : PolarizedTraceFunction (Multiplicative ℤ) ℤ :=
  intShearSymplecticRep.toPolarizedTraceFunction

/-- Polarized swap-pair trace function attached to `doublingChar` over `ℚ`. -/
def ratDoublingSwapTrace : PolarizedTraceFunction (Multiplicative ℤ × Multiplicative ℤ) ℚ :=
  swapPairPolarizedTrace doublingChar

/-- Weight-two elliptic regular polarized weight tuple `(1, 0)`. -/
def ellipticWeightTwo : PolarizedWeights 2 := rankTwoEllipticWeight 2 (by decide)

/-- Rank-three step-two regular polarized weight tuple `(2, 0, -2)` of purity `0`. -/
def arithmeticThreeStepTwoWeight : PolarizedWeights 3 :=
  arithmeticProgressionWeight 3 2 (by decide) (-2)

end GaloisRepresentations.PolarizedDualTrace
