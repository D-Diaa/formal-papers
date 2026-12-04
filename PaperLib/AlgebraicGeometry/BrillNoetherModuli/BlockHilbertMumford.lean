module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.PluckerConvexHull
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Polynomial Representations, Cartan Decomposition, and Hilbert–Mumford Criterion

Foundational representation theory and Hilbert–Mumford numerical criterion for polynomial matrix
representations of a block general linear group `H = ∏_{k : Fin m} GL_{d k}`:

1. **Polynomial representations (`BlockLinearRep`)**: coordinate variables `BlockGroupVar d`,
   evaluation `blockGroupEval`, integer determinant powers `zpowPoly`, diagonal elements
   `glDiagonal`, unipotent elements `unipotentGL`, denominator clearing `exists_clearDetDenom`,
   and functorial evaluation `BlockLinearRep.eval`.
2. **Cartan decomposition (`cartan_decomp_valuationSubring`)**: over any valuation subring `R`
   of a field `L`, every `A ∈ GL_n(L)` factors as `u₁ * glDiagonal t * u₂` with `u₁, u₂ ∈ GL_n(R)`.
3. **Hilbert–Mumford numerical criterion (`exists_destabilizing_onePS_of_zero_in_closure`)**:
   if `0` lies in the Zariski closure of `H(F) · v` for a nonzero vector `v` over an algebraically
   closed field `F`, then there exist `h ∈ H(F)` and a one-parameter subgroup `μ` with strictly
   positive weights on all nonzero coordinates of `ρ.eval h *ᵥ v`.

## Main declarations

In `TauCeti.AlgebraicGeometry.KempfFlag`:

* `BlockGroupVar`, `blockGroupEval`, `blockGroupEval_inl`, `blockGroupEval_inr`,
  `map_blockGroupEval`, `zpowPoly`, `aeval_zpowPoly`, `zpowPoly_units`
* `glDiagonal`, `glDiagonal_val`, `glDiagonal_one`, `glDiagonal_mul`, `glDiagonal_inv`,
  `glDiagonal_map`
* `BlockLinearRep`, `BlockLinearRep.eval`, `BlockLinearRep.eval_apply`, `BlockLinearRep.eval_one'`,
  `BlockLinearRep.eval_mul'`, `BlockLinearRep.eval_diag'`, `BlockLinearRep.eval_inv`,
  `BlockLinearRep.eval_map`
* `unipotentGL`, `unipotentGL_val`, `unipotentGL_inv_val`, `BlockEntryVar`, `blockDetPoly`,
  `blockDetPoly_def`, `blockDetAllPoly`, `blockDetAllPoly_def`, `blockDetAllPoly_ne_zero`,
  `exists_clearDetDenom`
* `cartan_decomp_valuationSubring`, `orbitIdeal`, `mem_orbitIdeal`,
  `exists_destabilizing_onePS_of_zero_in_closure`
* Defining representation and non-vacuity witnesses: `definingBlockLinearRep`,
  `definingBlockLinearRep_eval`, `zero_mem_orbitIdeal`, `one_notMem_orbitIdeal`,
  `X_zero_mem_orbitIdeal_defining_two_zero`, `X_zero_notMem_orbitIdeal_defining_two_basis`
-/

@[expose] public section

open scoped BigOperators Matrix

namespace TauCeti.AlgebraicGeometry.KempfFlag

universe u

/-! ### Section 0: Polynomial Matrix Representations of `∏ GL(d k)` -/

/-- Variable index type for polynomial functions on `∏_{k : Fin m} GL_{d k}`: matrix entries
`Sum.inl ⟨k, p, q⟩` and inverse determinants `Sum.inr k`. -/
abbrev BlockGroupVar {m : ℕ} (d : Fin m → ℕ) : Type :=
  (Σ k : Fin m, Fin (d k) × Fin (d k)) ⊕ Fin m

/-- Evaluation assignment on `BlockGroupVar d` induced by a tuple of invertible matrices
`g : ∀ k : Fin m, GL (Fin (d k)) R`. -/
def blockGroupEval {R : Type*} [CommRing R] {m : ℕ} {d : Fin m → ℕ}
    (g : ∀ k : Fin m, GL (Fin (d k)) R) : BlockGroupVar d → R
  | Sum.inl ⟨k, p, q⟩ => (g k).val p q
  | Sum.inr k => (((Matrix.GeneralLinearGroup.det (g k))⁻¹ : Rˣ) : R)

/-- `blockGroupEval` evaluates a matrix-entry variable `Sum.inl s` to the corresponding entry. -/
@[simp]
lemma blockGroupEval_inl {R : Type*} [CommRing R] {m : ℕ} {d : Fin m → ℕ}
    (g : ∀ k : Fin m, GL (Fin (d k)) R) (s : Σ k : Fin m, Fin (d k) × Fin (d k)) :
    blockGroupEval g (Sum.inl s) = (g s.1).val s.2.1 s.2.2 := rfl

/-- `blockGroupEval` evaluates an inverse-determinant variable `Sum.inr k` to `(det (g k))⁻¹`. -/
@[simp]
lemma blockGroupEval_inr {R : Type*} [CommRing R] {m : ℕ} {d : Fin m → ℕ}
    (g : ∀ k : Fin m, GL (Fin (d k)) R) (k : Fin m) :
    blockGroupEval g (Sum.inr k) = (((Matrix.GeneralLinearGroup.det (g k))⁻¹ : Rˣ) : R) := rfl

/-- `blockGroupEval` commutes with ring homomorphisms applied to each block. -/
lemma map_blockGroupEval {R S : Type*} [CommRing R] [CommRing S] {m : ℕ} {d : Fin m → ℕ}
    (φ : R →+* S) (g : ∀ k : Fin m, GL (Fin (d k)) R) :
    φ ∘ blockGroupEval g = blockGroupEval (fun k ↦ Matrix.GeneralLinearGroup.map φ (g k)) := by
  funext v
  cases v with
  | inl s => rfl
  | inr k =>
    simp only [Function.comp_apply, blockGroupEval]
    have hdet : Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.map φ (g k)) =
        Units.map φ.toMonoidHom (Matrix.GeneralLinearGroup.det (g k)) := by
      apply Units.ext
      change ((g k).val.map φ).det = φ (g k).val.det
      exact (RingHom.map_det φ (g k).val).symm
    rw [hdet, ← map_inv]; rfl

/-- Integer power built from an element `p` and its formal inverse `invp`. -/
def zpowPoly {A : Type*} [CommRing A] (p invp : A) : ℤ → A
  | Int.ofNat n => p ^ n
  | Int.negSucc n => invp ^ (n + 1)

/-- `MvPolynomial.aeval` commutes with `zpowPoly`. -/
@[simp]
lemma aeval_zpowPoly {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {σ : Type*} (f : σ → A) (p invp : MvPolynomial σ R) (z : ℤ) :
    MvPolynomial.aeval f (zpowPoly p invp z) =
      zpowPoly (MvPolynomial.aeval f p) (MvPolynomial.aeval f invp) z := by
  cases z <;> simp [zpowPoly]

/-- Evaluating `zpowPoly` at a unit `u` and its inverse `u⁻¹` recovers `u ^ z`. -/
@[simp]
lemma zpowPoly_units {A : Type*} [CommRing A] (u : Aˣ) (z : ℤ) :
    zpowPoly (u : A) (((u⁻¹ : Aˣ) : A)) z = ((u ^ z : Aˣ) : A) := by
  cases z with
  | ofNat n => simp [zpowPoly]
  | negSucc n => simp [zpowPoly, zpow_negSucc]

/-- Diagonal matrix with unit diagonal entries, viewed as an element of `GL (Fin n) R`. -/
def glDiagonal {R : Type*} [CommRing R] {n : ℕ} (t : Fin n → Rˣ) : GL (Fin n) R where
  val := Matrix.diagonal (fun i ↦ (t i : R))
  inv := Matrix.diagonal (fun i ↦ (((t i)⁻¹ : Rˣ) : R))
  val_inv := by ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  inv_val := by ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]

/-- The underlying matrix of `glDiagonal t` is `Matrix.diagonal (fun i ↦ (t i : R))`. -/
@[simp]
lemma glDiagonal_val {R : Type*} [CommRing R] {n : ℕ} (t : Fin n → Rˣ) :
    (glDiagonal t).val = Matrix.diagonal (fun i ↦ (t i : R)) := rfl

/-- `glDiagonal` of the constant `1` tuple is the identity in `GL (Fin n) R`. -/
@[simp]
lemma glDiagonal_one {R : Type*} [CommRing R] {n : ℕ} :
    glDiagonal (fun _ : Fin n ↦ (1 : Rˣ)) = 1 := by
  apply Matrix.GeneralLinearGroup.ext; intro i j; by_cases h : i = j <;> simp [h]

/-- `glDiagonal` is multiplicative in its diagonal entries. -/
@[simp]
lemma glDiagonal_mul {R : Type*} [CommRing R] {n : ℕ} (s t : Fin n → Rˣ) :
    glDiagonal (fun i ↦ s i * t i) = glDiagonal s * glDiagonal t :=
  Units.ext (by simp [Matrix.diagonal_mul_diagonal])

/-- Inverse of `glDiagonal t` is `glDiagonal` of the pointwise inverses. -/
@[simp]
lemma glDiagonal_inv {R : Type*} [CommRing R] {n : ℕ} (t : Fin n → Rˣ) :
    (glDiagonal t)⁻¹ = glDiagonal (fun i ↦ (t i)⁻¹) :=
  Matrix.GeneralLinearGroup.ext fun _ _ ↦ rfl

/-- `glDiagonal` commutes with `Matrix.GeneralLinearGroup.map`. -/
@[simp]
lemma glDiagonal_map {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (φ : R →+* S) (t : Fin n → Rˣ) :
    Matrix.GeneralLinearGroup.map φ (glDiagonal t) =
      glDiagonal (fun i ↦ Units.map φ.toMonoidHom (t i)) := by
  apply Matrix.GeneralLinearGroup.ext; intro i j; by_cases h : i = j <;> simp [h]

/-- Polynomial matrix representation of `∏_{k : Fin m} GL_{d k}` on rank-`M` free modules,
diagonal in the standard basis on the maximal torus with explicit integer weights. -/
@[ext]
structure BlockLinearRep.{v} {m : ℕ} (d : Fin m → ℕ) (M : ℕ) where
  /-- Matrix of integral polynomials in the entries and inverse determinants of `∏ GL_{d k}`. -/
  poly : Matrix (Fin M) (Fin M) (MvPolynomial (BlockGroupVar d) ℤ)
  /-- Evaluating at the identity tuple produces the `M × M` identity matrix. -/
  eval_one : ∀ (R : Type v) [CommRing R],
    (fun i j ↦ MvPolynomial.aeval (blockGroupEval (R := R) (d := d) (fun _ ↦ 1)) (poly i j)) =
      (1 : Matrix (Fin M) (Fin M) R)
  /-- Evaluation is multiplicative on `∏_{k : Fin m} GL_{d k}(R)`. -/
  eval_mul : ∀ (R : Type v) [CommRing R] (g h : ∀ k : Fin m, GL (Fin (d k)) R),
    Matrix.of (fun i j ↦ MvPolynomial.aeval (blockGroupEval (fun k ↦ g k * h k)) (poly i j)) =
      Matrix.of (fun i j ↦ MvPolynomial.aeval (blockGroupEval g) (poly i j)) *
        Matrix.of (fun i j ↦ MvPolynomial.aeval (blockGroupEval h) (poly i j))
  /-- Torus weights of the `M` basis coordinates under the diagonal subgroup. -/
  weight : Fin M → (Σ k : Fin m, Fin (d k)) → ℤ
  /-- Evaluating on diagonal matrices gives the diagonal matrix determined by `weight`. -/
  eval_diag : ∀ (R : Type v) [CommRing R] (t : ∀ k : Fin m, Fin (d k) → Rˣ),
    (fun i j ↦ MvPolynomial.aeval (blockGroupEval (fun k ↦ glDiagonal (t k))) (poly i j)) =
      Matrix.diagonal (fun i ↦
        ∏ s : Σ k : Fin m, Fin (d k), (((t s.1 s.2) ^ (weight i s) : Rˣ) : R))

/-- Evaluate a polynomial representation `ρ` on a tuple `g : ∀ k, GL (Fin (d k)) R`. -/
def BlockLinearRep.eval {R : Type u} [CommRing R] {m M : ℕ} {d : Fin m → ℕ}
    (ρ : BlockLinearRep.{u} d M) (g : ∀ k : Fin m, GL (Fin (d k)) R) :
    Matrix (Fin M) (Fin M) R :=
  fun i j ↦ MvPolynomial.aeval (blockGroupEval g) (ρ.poly i j)

/-- Entrywise evaluation formula for `BlockLinearRep.eval`. -/
lemma BlockLinearRep.eval_apply {R : Type u} [CommRing R] {m M : ℕ} {d : Fin m → ℕ}
    (ρ : BlockLinearRep.{u} d M) (g : ∀ k : Fin m, GL (Fin (d k)) R) (i j : Fin M) :
    ρ.eval g i j = MvPolynomial.aeval (blockGroupEval g) (ρ.poly i j) := rfl

/-- Evaluating `ρ` at the identity tuple gives the identity matrix. -/
@[simp]
lemma BlockLinearRep.eval_one' {R : Type u} [CommRing R] {m M : ℕ} {d : Fin m → ℕ}
    (ρ : BlockLinearRep.{u} d M) :
    ρ.eval (fun _ ↦ (1 : GL (Fin (d _)) R)) = 1 :=
  ρ.eval_one R

/-- `BlockLinearRep.eval` is multiplicative. -/
@[simp]
lemma BlockLinearRep.eval_mul' {R : Type u} [CommRing R] {m M : ℕ} {d : Fin m → ℕ}
    (ρ : BlockLinearRep.{u} d M) (g h : ∀ k : Fin m, GL (Fin (d k)) R) :
    ρ.eval (fun k ↦ g k * h k) = ρ.eval g * ρ.eval h :=
  ρ.eval_mul R g h

/-- `BlockLinearRep.eval` on diagonal matrices acts diagonally with exponents `ρ.weight`. -/
@[simp]
lemma BlockLinearRep.eval_diag' {R : Type u} [CommRing R] {m M : ℕ} {d : Fin m → ℕ}
    (ρ : BlockLinearRep.{u} d M) (t : ∀ k : Fin m, Fin (d k) → Rˣ) :
    ρ.eval (fun k ↦ glDiagonal (t k)) =
      Matrix.diagonal (fun i ↦
        ∏ s : Σ k : Fin m, Fin (d k), (((t s.1 s.2) ^ (ρ.weight i s) : Rˣ) : R)) :=
  ρ.eval_diag R t

/-- The matrix inverse of `ρ.eval g` equals `ρ.eval` at the inverse group tuple. -/
@[simp]
lemma BlockLinearRep.eval_inv {R : Type u} [CommRing R] {m M : ℕ} {d : Fin m → ℕ}
    (ρ : BlockLinearRep.{u} d M) (g : ∀ k : Fin m, GL (Fin (d k)) R) :
    (ρ.eval g)⁻¹ = ρ.eval (fun k ↦ (g k)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← ρ.eval_mul']
  simp only [mul_inv_cancel, ρ.eval_one']

/-- `BlockLinearRep.eval` commutes with ring homomorphisms. -/
@[simp]
lemma BlockLinearRep.eval_map {R S : Type u} [CommRing R] [CommRing S] {m M : ℕ} {d : Fin m → ℕ}
    (ρ : BlockLinearRep.{u} d M) (φ : R →+* S) (g : ∀ k : Fin m, GL (Fin (d k)) R) :
    (ρ.eval g).map φ = ρ.eval (fun k ↦ Matrix.GeneralLinearGroup.map φ (g k)) := by
  ext i j
  simp only [Matrix.map_apply, BlockLinearRep.eval]
  have hcomp : φ.comp (MvPolynomial.aeval (R := ℤ) (blockGroupEval g)).toRingHom =
      (MvPolynomial.aeval (R := ℤ)
        (blockGroupEval (fun k ↦ Matrix.GeneralLinearGroup.map φ (g k)))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro n; simp
    · intro v
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_X]
      exact congrFun (map_blockGroupEval φ g) v
  exact RingHom.congr_fun hcomp (ρ.poly i j)

/-! #### Shared Helpers: Unipotent Matrices and Denominator Clearing -/

/-- Unipotent invertible matrix `1 + N` associated to a square-zero matrix `N`. -/
def unipotentGL {R : Type*} [CommRing R] {n : ℕ} (N : Matrix (Fin n) (Fin n) R)
    (hN : N * N = 0) : GL (Fin n) R where
  val := 1 + N
  inv := 1 - N
  val_inv := by simp [Matrix.mul_sub, Matrix.add_mul, hN]
  inv_val := by simp [Matrix.mul_add, Matrix.sub_mul, hN]

/-- The underlying matrix of `unipotentGL N hN` is `1 + N`. -/
@[simp]
lemma unipotentGL_val {R : Type*} [CommRing R] {n : ℕ} (N : Matrix (Fin n) (Fin n) R)
    (hN : N * N = 0) :
    (unipotentGL N hN).val = 1 + N := rfl

/-- The inverse matrix of `unipotentGL N hN` is `1 - N`. -/
@[simp]
lemma unipotentGL_inv_val {R : Type*} [CommRing R] {n : ℕ} (N : Matrix (Fin n) (Fin n) R)
    (hN : N * N = 0) :
    (unipotentGL N hN)⁻¹.val = 1 - N := rfl

/-- Variable index type for the raw matrix entries of `∏_{k : Fin m} GL_{d k}`. -/
abbrev BlockEntryVar {m : ℕ} (d : Fin m → ℕ) : Type :=
  Σ k : Fin m, Fin (d k) × Fin (d k)

/-- Determinant polynomial of the `k`-th block in `MvPolynomial (BlockEntryVar d ⊕ α) R`. -/
noncomputable def blockDetPoly (R : Type*) [CommRing R] {m : ℕ} (d : Fin m → ℕ)
    (α : Type*) (k : Fin m) : MvPolynomial (BlockEntryVar d ⊕ α) R :=
  (Matrix.of fun p q : Fin (d k) ↦ MvPolynomial.X (Sum.inl ⟨k, p, q⟩)).det

/-- Unfolding identity for `blockDetPoly`. -/
lemma blockDetPoly_def (R : Type*) [CommRing R] {m : ℕ} (d : Fin m → ℕ)
    (α : Type*) (k : Fin m) :
    blockDetPoly R d α k =
      (Matrix.of fun p q : Fin (d k) ↦ MvPolynomial.X (Sum.inl ⟨k, p, q⟩)).det := rfl

/-- Product of the block determinant polynomials across all `k : Fin m`. -/
noncomputable def blockDetAllPoly (R : Type*) [CommRing R] {m : ℕ} (d : Fin m → ℕ)
    (α : Type*) : MvPolynomial (BlockEntryVar d ⊕ α) R :=
  ∏ k : Fin m, blockDetPoly R d α k

/-- Unfolding identity for `blockDetAllPoly`. -/
lemma blockDetAllPoly_def (R : Type*) [CommRing R] {m : ℕ} (d : Fin m → ℕ) (α : Type*) :
    blockDetAllPoly R d α = ∏ k : Fin m, blockDetPoly R d α k := rfl

private noncomputable def blockOtherDetPoly (R : Type*) [CommRing R] {m : ℕ} (d : Fin m → ℕ)
    (α : Type*) (k : Fin m) : MvPolynomial (BlockEntryVar d ⊕ α) R :=
  ∏ j ∈ Finset.univ.erase k, blockDetPoly R d α j

/-- The product of block determinant polynomials is nonzero over any field. -/
lemma blockDetAllPoly_ne_zero {F : Type*} [Field F] {m : ℕ} (d : Fin m → ℕ) (α : Type*) :
    blockDetAllPoly F d α ≠ 0 := by
  intro h0
  let e1 : BlockEntryVar d ⊕ α → F := fun v ↦
    match v with | Sum.inl ⟨_, p, q⟩ => if p = q then 1 else 0 | Sum.inr _ => 0
  have heval : MvPolynomial.eval e1 (blockDetAllPoly F d α) = 1 := by
    simp only [blockDetAllPoly, map_prod, blockDetPoly, RingHom.map_det]
    refine Finset.prod_eq_one fun k _ ↦ ?_
    have hmat : (MvPolynomial.eval e1).mapMatrix
        (Matrix.of fun p q : Fin (d k) ↦ MvPolynomial.X (R := F)
          (Sum.inl ⟨k, p, q⟩ : BlockEntryVar d ⊕ α)) = 1 := by
      ext p q; simp [e1, Matrix.one_apply]
    rw [hmat, Matrix.det_one]
  rw [h0, map_zero] at heval
  exact zero_ne_one heval

/-- Clear inverse-determinant variables `Sum.inr k` by multiplying by a power of
`blockDetAllPoly`. -/
lemma exists_clearDetDenom.{v, w, z} {R : Type v} [CommRing R] {m : ℕ} {d : Fin m → ℕ}
    {α : Type w} (q : MvPolynomial (BlockGroupVar d ⊕ α) R) :
    ∃ (D : ℕ) (num : MvPolynomial (BlockEntryVar d ⊕ α) R),
      ∀ {S : Type z} [CommRing S] (φ : R →+* S) (g : ∀ k, GL (Fin (d k)) S) (w : α → S),
        MvPolynomial.eval₂Hom φ (Sum.elim (fun s : BlockEntryVar d ↦ (g s.1).val s.2.1 s.2.2) w)
            num =
          (∏ k : Fin m, (g k).val.det) ^ D *
            MvPolynomial.eval₂Hom φ (Sum.elim (blockGroupEval g) w) q := by
  classical
  have hev_det : ∀ {S : Type z} [CommRing S] (φ : R →+* S) (g : ∀ k, GL (Fin (d k)) S)
      (w : α → S) (k : Fin m),
      MvPolynomial.eval₂Hom φ (Sum.elim (fun s : BlockEntryVar d ↦ (g s.1).val s.2.1 s.2.2) w)
          (blockDetPoly R d α k) = (g k).val.det := by
    intro S _ φ g w k
    rw [blockDetPoly, RingHom.map_det]; congr 1; ext p q; simp
  have hev_all : ∀ {S : Type z} [CommRing S] (φ : R →+* S) (g : ∀ k, GL (Fin (d k)) S) (w : α → S),
      MvPolynomial.eval₂Hom φ (Sum.elim (fun s : BlockEntryVar d ↦ (g s.1).val s.2.1 s.2.2) w)
          (blockDetAllPoly R d α) = ∏ k : Fin m, (g k).val.det := by
    intro S _ φ g w
    rw [blockDetAllPoly, map_prod]
    exact Finset.prod_congr rfl fun k _ ↦ hev_det φ g w k
  have hev_other : ∀ {S : Type z} [CommRing S] (φ : R →+* S) (g : ∀ k, GL (Fin (d k)) S)
      (w : α → S) (k : Fin m),
      MvPolynomial.eval₂Hom φ (Sum.elim (fun s : BlockEntryVar d ↦ (g s.1).val s.2.1 s.2.2) w)
          (blockOtherDetPoly R d α k) =
        blockGroupEval g (Sum.inr k) * ∏ j : Fin m, (g j).val.det := by
    intro S _ φ g w k
    let ev := MvPolynomial.eval₂Hom φ
      (Sum.elim (fun s : BlockEntryVar d ↦ (g s.1).val s.2.1 s.2.2) w)
    have hmul : (g k).val.det * ev (blockOtherDetPoly R d α k) = ∏ j : Fin m, (g j).val.det := by
      rw [blockOtherDetPoly, map_prod]
      have hcongr : ∏ j ∈ Finset.univ.erase k, ev (blockDetPoly R d α j) =
          ∏ j ∈ Finset.univ.erase k, (g j).val.det :=
        Finset.prod_congr rfl fun j _ ↦ hev_det φ g w j
      rw [hcongr]
      exact Finset.mul_prod_erase Finset.univ (fun j ↦ (g j).val.det) (Finset.mem_univ k)
    have hinv : blockGroupEval g (Sum.inr k) * (g k).val.det = 1 := by
      change (((Matrix.GeneralLinearGroup.det (g k))⁻¹ : Sˣ) : S) *
        ((Matrix.GeneralLinearGroup.det (g k) : Sˣ) : S) = 1
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    calc ev (blockOtherDetPoly R d α k)
        = (blockGroupEval g (Sum.inr k) * (g k).val.det) * ev (blockOtherDetPoly R d α k) := by
            rw [hinv, one_mul]
      _ = blockGroupEval g (Sum.inr k) * ((g k).val.det * ev (blockOtherDetPoly R d α k)) := by ring
      _ = blockGroupEval g (Sum.inr k) * ∏ j : Fin m, (g j).val.det := by rw [hmul]
  refine MvPolynomial.induction_on (motive := fun q ↦
    ∃ (D : ℕ) (num : MvPolynomial (BlockEntryVar d ⊕ α) R),
      ∀ {S : Type z} [CommRing S] (φ : R →+* S) (g : ∀ k, GL (Fin (d k)) S) (w : α → S),
        MvPolynomial.eval₂Hom φ (Sum.elim (fun s : BlockEntryVar d ↦ (g s.1).val s.2.1 s.2.2) w)
            num =
          (∏ k : Fin m, (g k).val.det) ^ D *
            MvPolynomial.eval₂Hom φ (Sum.elim (blockGroupEval g) w) q) q ?_ ?_ ?_
  · intro r
    exact ⟨0, MvPolynomial.C r, fun φ g w ↦ by simp⟩
  · rintro p₁ p₂ ⟨D₁, n₁, h₁⟩ ⟨D₂, n₂, h₂⟩
    refine ⟨D₁ + D₂, blockDetAllPoly R d α ^ D₂ * n₁ + blockDetAllPoly R d α ^ D₁ * n₂,
      fun φ g w ↦ ?_⟩
    simp only [map_add, map_mul, map_pow, hev_all, h₁, h₂, pow_add]; ring
  · rintro p v ⟨D, n, hp⟩
    cases v with
    | inl bv =>
      cases bv with
      | inl a =>
        refine ⟨D, n * MvPolynomial.X (Sum.inl a), fun φ g w ↦ ?_⟩
        simp only [map_mul, MvPolynomial.eval₂Hom_X', hp, Sum.elim_inl, blockGroupEval]; ring
      | inr k =>
        refine ⟨D + 1, n * blockOtherDetPoly R d α k, fun φ g w ↦ ?_⟩
        simp only [map_mul, MvPolynomial.eval₂Hom_X', hp, hev_other, Sum.elim_inl, pow_succ]; ring
    | inr a =>
      refine ⟨D, n * MvPolynomial.X (Sum.inr a), fun φ g w ↦ ?_⟩
      simp only [map_mul, MvPolynomial.eval₂Hom_X', hp, Sum.elim_inr]; ring

/-! ### Section 1: Cartan Decomposition over a Valuation Subring -/

private lemma exists_min_val_finset {L : Type*} [Field L] (R : ValuationSubring L)
    {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (f : ι → L) :
    ∃ x ∈ S, ∀ y ∈ S, (f x = 0 → f y = 0) ∧ (f x ≠ 0 → f y / f x ∈ R) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨x, hxs, hx⟩ := ih hs
      by_cases hfx : f x = 0
      · refine ⟨a, Finset.mem_insert_self a s, fun y hy ↦ ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hys
        · exact ⟨fun h ↦ h, fun h ↦ by rw [div_self h]; exact R.one_mem⟩
        · have hfy : f y = 0 := (hx y hys).1 hfx
          exact ⟨fun _ ↦ hfy, fun _ ↦ by rw [hfy, zero_div]; exact R.zero_mem⟩
      · by_cases hfa : f a = 0
        · refine ⟨x, Finset.mem_insert_of_mem hxs, fun y hy ↦ ?_⟩
          rcases Finset.mem_insert.mp hy with rfl | hys
          · exact ⟨fun h ↦ absurd h hfx, fun _ ↦ by rw [hfa, zero_div]; exact R.zero_mem⟩
          · exact hx y hys
        · rcases R.mem_or_inv_mem (f a / f x) with hmem | hinv
          · refine ⟨x, Finset.mem_insert_of_mem hxs, fun y hy ↦ ?_⟩
            rcases Finset.mem_insert.mp hy with rfl | hys
            · exact ⟨fun h ↦ absurd h hfx, fun _ ↦ hmem⟩
            · exact hx y hys
          · have hxa : f x / f a ∈ R := by simpa [inv_div] using hinv
            refine ⟨a, Finset.mem_insert_self a s, fun y hy ↦ ?_⟩
            rcases Finset.mem_insert.mp hy with rfl | hys
            · exact ⟨fun h ↦ absurd h hfa, fun _ ↦ by rw [div_self hfa]; exact R.one_mem⟩
            · refine ⟨fun h ↦ absurd h hfa, fun _ ↦ ?_⟩
              have hdiv : f y / f a = (f y / f x) * (f x / f a) := by field_simp [hfx, hfa]
              rw [hdiv]
              exact R.toSubring.mul_mem ((hx y hys).2 hfx) hxa
    · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst hs0
      refine ⟨a, Finset.mem_singleton_self a, fun y hy ↦ ?_⟩
      rw [Finset.mem_singleton.mp hy]
      exact ⟨fun h ↦ h, fun h ↦ by rw [div_self h]; exact R.one_mem⟩

private def permGL (R : Type*) [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n)) : GL (Fin n) R where
  val := Matrix.of fun i j ↦ if σ i = j then 1 else 0
  inv := Matrix.of fun i j ↦ if σ.symm i = j then 1 else 0
  val_inv := by
    ext i j; simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ i)]
    · simp [Equiv.symm_apply_apply]
    · intro b _ hb; simp [hb.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  inv_val := by
    ext i j; simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ.symm i)]
    · simp [Equiv.apply_symm_apply]
    · intro b _ hb; simp [hb.symm]
    · intro h; exact absurd (Finset.mem_univ _) h

private def liftBlockMat {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ M i' j') j) i

private lemma liftBlockMat_mul {R : Type*} [CommRing R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) :
    liftBlockMat A * liftBlockMat B = liftBlockMat (A * B) := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [liftBlockMat, Matrix.mul_apply]

private lemma liftBlockMat_one {R : Type*} [CommRing R] {n : ℕ} :
    liftBlockMat (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [liftBlockMat, Matrix.one_apply, Fin.succ_ne_zero, eq_comm]

private def liftBlockGL {R : Type*} [CommRing R] {n : ℕ} (u : GL (Fin n) R) :
    GL (Fin (n + 1)) R where
  val := liftBlockMat u.val
  inv := liftBlockMat u⁻¹.val
  val_inv := by rw [liftBlockMat_mul, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.GeneralLinearGroup.coe_one, liftBlockMat_one]
  inv_val := by rw [liftBlockMat_mul, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.GeneralLinearGroup.coe_one, liftBlockMat_one]

/-- Cartan decomposition over a valuation subring `R` of a field `L`: every `A ∈ GL_n(L)` factors
as `u₁ * glDiagonal t * u₂` with `u₁, u₂ ∈ GL_n(R)` and `t : Fin n → Lˣ`. -/
theorem cartan_decomp_valuationSubring {L : Type*} [Field L] (R : ValuationSubring L) :
    ∀ {n : ℕ} (A : GL (Fin n) L),
      ∃ (u₁ u₂ : GL (Fin n) R) (t : Fin n → Lˣ),
        A = Matrix.GeneralLinearGroup.map (algebraMap R L) u₁ *
          glDiagonal t * Matrix.GeneralLinearGroup.map (algebraMap R L) u₂ := by
  intro n
  induction n with
  | zero =>
    intro A; refine ⟨1, 1, Fin.elim0, Matrix.GeneralLinearGroup.ext fun i ↦ i.elim0⟩
  | succ n ih =>
    intro A
    let ι : R →+* L := algebraMap R L
    obtain ⟨⟨i₀, j₀⟩, _, hmin⟩ := exists_min_val_finset R Finset.univ
      ⟨(0, 0), Finset.mem_univ _⟩ (fun p : Fin (n + 1) × Fin (n + 1) ↦ A.val p.1 p.2)
    have hA_ne : A.val i₀ j₀ ≠ 0 := by
      intro h0
      have hall0 : ∀ p q, A.val p q = 0 := fun p q ↦ (hmin (p, q) (Finset.mem_univ _)).1 h0
      have hmul1 : (A.val * A⁻¹.val) 0 0 = 1 := by
        rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel]; simp
      rw [Matrix.mul_apply] at hmul1
      simp only [hall0, zero_mul, Finset.sum_const_zero] at hmul1
      exact zero_ne_one hmul1
    have hA_div : ∀ p q, A.val p q / A.val i₀ j₀ ∈ R := fun p q ↦
      (hmin (p, q) (Finset.mem_univ _)).2 hA_ne
    let P₁ : GL (Fin (n + 1)) R := permGL R (Equiv.swap 0 i₀)
    let P₂ : GL (Fin (n + 1)) R := permGL R (Equiv.swap 0 j₀)
    let B : GL (Fin (n + 1)) L :=
      Matrix.GeneralLinearGroup.map ι P₁ * A * Matrix.GeneralLinearGroup.map ι P₂
    have hB_entry : ∀ p q, B.val p q = A.val (Equiv.swap 0 i₀ p) (Equiv.swap 0 j₀ q) := by
      intro p q
      have hP1 : ∀ x y, (Matrix.GeneralLinearGroup.map ι P₁).val x y =
          if Equiv.swap 0 i₀ x = y then 1 else 0 := fun x y ↦ by
        change ι (if Equiv.swap 0 i₀ x = y then 1 else 0) = _
        split_ifs <;> simp
      have hP2 : ∀ x y, (Matrix.GeneralLinearGroup.map ι P₂).val x y =
          if Equiv.swap 0 j₀ x = y then 1 else 0 := fun x y ↦ by
        change ι (if Equiv.swap 0 j₀ x = y then 1 else 0) = _
        split_ifs <;> simp
      simp only [B, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, hP1, hP2]
      have h1 : ∀ k : Fin (n + 1),
          (∑ x : Fin (n + 1), (if Equiv.swap 0 i₀ p = x then (1 : L) else 0) * A.val x k) =
            A.val (Equiv.swap 0 i₀ p) k := fun k ↦ by
        rw [Finset.sum_eq_single (Equiv.swap 0 i₀ p)]
        · simp
        · intro x _ hx; simp [hx.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h1]
      rw [Finset.sum_eq_single (Equiv.swap 0 j₀ q)]
      · simp
      · intro k _ hk
        have hne : Equiv.swap 0 j₀ k ≠ q :=
          fun heq ↦ hk (by simpa using congrArg (Equiv.swap 0 j₀) heq)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hB00 : B.val 0 0 ≠ 0 := by
      rw [hB_entry 0 0, Equiv.swap_apply_left, Equiv.swap_apply_left]; exact hA_ne
    have hB_div : ∀ p q, B.val p q / B.val 0 0 ∈ R := by
      intro p q; rw [hB_entry p q, hB_entry 0 0, Equiv.swap_apply_left, Equiv.swap_apply_left]
      exact hA_div _ _
    let d₀ : Lˣ := Units.mk0 (B.val 0 0) hB00
    let r : Fin (n + 1) → R := fun p ↦
      if p = 0 then 0 else ⟨-(B.val p 0 / B.val 0 0), R.toSubring.neg_mem (hB_div p 0)⟩
    let c : Fin (n + 1) → R := fun q ↦
      if q = 0 then 0 else ⟨-(B.val 0 q / B.val 0 0), R.toSubring.neg_mem (hB_div 0 q)⟩
    have hr0 : r 0 = 0 := by simp [r]
    have hc0 : c 0 = 0 := by simp [c]
    let N₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun i j ↦ if j = 0 then r i else 0
    let N₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun i j ↦ if i = 0 then c j else 0
    let E₁ : GL (Fin (n + 1)) R := unipotentGL N₁ (by
      ext i j; simp [N₁, Matrix.mul_apply, hr0])
    let E₂ : GL (Fin (n + 1)) R := unipotentGL N₂ (by
      ext i j; simp [N₂, Matrix.mul_apply, Finset.sum_ite_eq', hc0])
    let C : GL (Fin (n + 1)) L :=
      Matrix.GeneralLinearGroup.map ι E₁ * B * Matrix.GeneralLinearGroup.map ι E₂
    have hE₁B : (Matrix.GeneralLinearGroup.map ι E₁ * B).val = B.val + N₁.map ι * B.val := by
      change (1 + N₁).map ι * B.val = _
      have h1 : (1 + N₁).map ι = 1 + N₁.map ι := by
        ext p q; by_cases h : p = q <;> simp [h]
      rw [h1, Matrix.add_mul, Matrix.one_mul]
    have hC_val : C.val = (B.val + N₁.map ι * B.val) + (B.val + N₁.map ι * B.val) * N₂.map ι := by
      change (Matrix.GeneralLinearGroup.map ι E₁ * B).val * (1 + N₂).map ι = _
      have h2 : (1 + N₂).map ι = 1 + N₂.map ι := by
        ext p q; by_cases h : p = q <;> simp [h]
      rw [hE₁B, h2, Matrix.mul_add, Matrix.mul_one]
    have hC_entry : ∀ p q, C.val p q =
        (B.val p q + ι (r p) * B.val 0 q) + (B.val p 0 + ι (r p) * B.val 0 0) * ι (c q) := by
      intro p q; rw [hC_val]
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, N₁, N₂, Matrix.of_apply]
      have h1 : ∀ x, (∑ k : Fin (n + 1), ι (if k = 0 then r p else 0) * B.val k x) =
          ι (r p) * B.val 0 x := fun x ↦ by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h2 : (∑ k : Fin (n + 1), (B.val p k +
            ∑ l : Fin (n + 1), ι (if l = 0 then r p else 0) * B.val l k) *
            ι (if k = 0 then c q else 0)) =
          (B.val p 0 + ι (r p) * B.val 0 0) * ι (c q) := by
        rw [Finset.sum_eq_single 0]
        · simp [h1 0]
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1 q, h2]
    have hC00 : C.val 0 0 = (d₀ : L) := by rw [hC_entry 0 0, hr0, hc0]; simp [d₀]
    have hC_col0 : ∀ i : Fin n, C.val i.succ 0 = 0 := by
      intro i; rw [hC_entry i.succ 0, hc0]
      simp only [r, Fin.succ_ne_zero i, ↓reduceIte, map_zero, mul_zero, add_zero]
      change B.val i.succ 0 + (-(B.val i.succ 0 / B.val 0 0)) * B.val 0 0 = 0
      field_simp [hB00]; ring
    have hC_row0 : ∀ j : Fin n, C.val 0 j.succ = 0 := by
      intro j; rw [hC_entry 0 j.succ, hr0]
      simp only [c, Fin.succ_ne_zero j, ↓reduceIte, map_zero, zero_mul, add_zero]
      change B.val 0 j.succ + B.val 0 0 * (-(B.val 0 j.succ / B.val 0 0)) = 0
      field_simp [hB00]; ring
    have hCinv_col0 : ∀ i : Fin n, C⁻¹.val i.succ 0 = 0 := by
      intro i
      have h0 : (C⁻¹.val * C.val) i.succ 0 = 0 := by
        rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel]
        simp [Fin.succ_ne_zero i]
      rw [Matrix.mul_apply, Fin.sum_univ_succ, hC00] at h0
      simp only [hC_col0, mul_zero, Finset.sum_const_zero, add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_right d₀.ne_zero
    let C' : GL (Fin n) L :=
      { val := C.val.submatrix Fin.succ Fin.succ
        inv := C⁻¹.val.submatrix Fin.succ Fin.succ
        val_inv := by
          ext i j
          have h1 : (C.val * C⁻¹.val) i.succ j.succ = (1 : Matrix (Fin n) (Fin n) L) i j := by
            rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel]; simp [Matrix.one_apply]
          rw [Matrix.mul_apply, Fin.sum_univ_succ, hC_col0, zero_mul, zero_add] at h1; exact h1
        inv_val := by
          ext i j
          have h1 : (C⁻¹.val * C.val) i.succ j.succ = (1 : Matrix (Fin n) (Fin n) L) i j := by
            rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel]; simp [Matrix.one_apply]
          rw [Matrix.mul_apply, Fin.sum_univ_succ, hCinv_col0, zero_mul, zero_add] at h1; exact h1 }
    obtain ⟨u₁', u₂', t', hC'⟩ := ih C'
    let t : Fin (n + 1) → Lˣ := Fin.cases d₀ t'
    have hC_decomp : C = Matrix.GeneralLinearGroup.map ι (liftBlockGL u₁') *
        glDiagonal t * Matrix.GeneralLinearGroup.map ι (liftBlockGL u₂') := by
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      have hmap_lift : ∀ (u : GL (Fin n) R),
          (Matrix.GeneralLinearGroup.map ι (liftBlockGL u)).val =
            liftBlockMat (Matrix.GeneralLinearGroup.map ι u).val := by
        intro u; ext p q
        refine Fin.cases ?_ (fun p' ↦ ?_) p <;> refine Fin.cases ?_ (fun q' ↦ ?_) q <;>
          simp [liftBlockGL, liftBlockMat]
      simp only [Matrix.GeneralLinearGroup.coe_mul, hmap_lift, glDiagonal_val]
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · rw [hC00]; simp [Matrix.mul_apply, Fin.sum_univ_succ, liftBlockMat, t]
      · rw [hC_row0]
        simp [Matrix.mul_apply, Fin.sum_univ_succ, liftBlockMat, Matrix.diagonal_apply, eq_comm]
      · rw [hC_col0]; simp [Matrix.mul_apply, Fin.sum_univ_succ, liftBlockMat]
      · have hC'_ij := congrArg (fun g : GL (Fin n) L ↦ g.val i' j') hC'
        change C'.val i' j' = _
        rw [hC'_ij]
        simp only [Matrix.GeneralLinearGroup.coe_mul, glDiagonal_val, Matrix.mul_apply,
          Fin.sum_univ_succ, liftBlockMat, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
          Matrix.diagonal_apply, Fin.succ_ne_zero, ↓reduceIte, zero_mul, mul_zero, zero_add,
          Fin.succ_inj, t]
        rfl
    refine ⟨P₁⁻¹ * E₁⁻¹ * liftBlockGL u₁', liftBlockGL u₂' * E₂⁻¹ * P₂⁻¹, t, ?_⟩
    have hA_eq : A = (Matrix.GeneralLinearGroup.map ι P₁)⁻¹ *
        (Matrix.GeneralLinearGroup.map ι E₁)⁻¹ * C *
        (Matrix.GeneralLinearGroup.map ι E₂)⁻¹ * (Matrix.GeneralLinearGroup.map ι P₂)⁻¹ := by
      simp only [C, B]; group
    change A = Matrix.GeneralLinearGroup.map ι _ * glDiagonal t * Matrix.GeneralLinearGroup.map ι _
    rw [hA_eq, hC_decomp]; simp only [map_mul, map_inv, mul_assoc]

/-! ### Section 2: Hilbert–Mumford Numerical Criterion -/

/-- The vanishing ideal of the orbit `H(F) · v` inside `MvPolynomial (Fin M) F`. -/
def orbitIdeal {F : Type u} [Field F] {m M : ℕ} {d : Fin m → ℕ}
    (ρ : BlockLinearRep.{u} d M) (v : Fin M → F) : Ideal (MvPolynomial (Fin M) F) where
  carrier := {P | ∀ g : ∀ k : Fin m, GL (Fin (d k)) F, MvPolynomial.aeval (ρ.eval g *ᵥ v) P = 0}
  add_mem' ha hb g := by rw [map_add, ha g, hb g, add_zero]
  zero_mem' g := map_zero _
  smul_mem' c x hx g := by rw [smul_eq_mul, map_mul, hx g, mul_zero]

/-- Membership characterization for `orbitIdeal ρ v`. -/
@[simp]
lemma mem_orbitIdeal {F : Type u} [Field F] {m M : ℕ} {d : Fin m → ℕ}
    (ρ : BlockLinearRep.{u} d M) (v : Fin M → F) (P : MvPolynomial (Fin M) F) :
    P ∈ orbitIdeal ρ v ↔
      ∀ g : ∀ k : Fin m, GL (Fin (d k)) F, MvPolynomial.aeval (ρ.eval g *ᵥ v) P = 0 :=
  Iff.rfl

private lemma mul_mem_nonunits_left {L : Type*} [Field L] (R : ValuationSubring L)
    (r : R) {x : L} (hx : x ∈ R.nonunits) : (r : L) * x ∈ R.nonunits :=
  R.coe_mem_nonunits_iff.mpr
    (Ideal.mul_mem_left _ r ((R.coe_mem_nonunits_iff (a := ⟨x, R.nonunits_subset hx⟩)).mp hx))

private lemma eval₂Hom_map_int {F S : Type*} [CommRing F] [CommRing S] {σ : Type*}
    (φ : F →+* S) (f : σ → S) (p : MvPolynomial σ ℤ) :
    MvPolynomial.eval₂Hom φ f (MvPolynomial.map (Int.castRingHom F) p) =
      MvPolynomial.aeval f p := by
  have hr : (MvPolynomial.eval₂Hom φ f).comp (MvPolynomial.map (Int.castRingHom F)) =
      (MvPolynomial.aeval (R := ℤ) f).toRingHom :=
    MvPolynomial.ringHom_ext (fun n ↦ by simp) (fun b ↦ by simp)
  exact RingHom.congr_fun hr p

private lemma prod_mem_nonunits_of_exists_pos {L : Type*} [Field L] (R : ValuationSubring L)
    {ι : Type*} (S : Finset ι) (f : ι → L) (a : ι → ℕ)
    (hf : ∀ x ∈ S, f x ∈ R.nonunits) (hpos : ∃ x ∈ S, 0 < a x) :
    ∏ x ∈ S, f x ^ a x ∈ R.nonunits := by
  classical
  obtain ⟨x₀, hx₀S, ha₀⟩ := hpos
  have hsplit : ∏ x ∈ S, f x ^ a x = f x₀ * (f x₀ ^ (a x₀ - 1) * ∏ x ∈ S.erase x₀, f x ^ a x) := by
    rw [← Finset.mul_prod_erase S (fun x ↦ f x ^ a x) hx₀S, ← mul_assoc, ← pow_succ',
      Nat.sub_add_cancel ha₀]
  rw [hsplit, mul_comm]
  have hrest : f x₀ ^ (a x₀ - 1) * ∏ x ∈ S.erase x₀, f x ^ a x ∈ R :=
    R.toSubring.mul_mem (R.toSubring.pow_mem (R.nonunits_subset (hf x₀ hx₀S)) _)
      (R.toSubring.prod_mem fun x hx ↦
        R.toSubring.pow_mem (R.nonunits_subset (hf x (Finset.mem_of_mem_erase hx))) _)
  exact mul_mem_nonunits_left R ⟨_, hrest⟩ (hf x₀ hx₀S)

/-- Hilbert–Mumford numerical criterion for a polynomial representation `ρ` of
`H = ∏_{k : Fin m} GL_{d k}` over an algebraically closed field `F`: if `0` lies in the Zariski
closure of the orbit `H(F) · v` for a nonzero vector `v : Fin M → F`, then there exist `h ∈ H(F)`
and an integral one-parameter subgroup `μ` giving strictly positive weights on all nonzero
coordinates of `ρ.eval h *ᵥ v`. -/
theorem exists_destabilizing_onePS_of_zero_in_closure {F : Type u} [Field F] [IsAlgClosed F]
    {m M : ℕ} {d : Fin m → ℕ} (ρ : BlockLinearRep.{u} d M) (v : Fin M → F) (hv : v ≠ 0)
    (h0 : ∀ P ∈ orbitIdeal ρ v, MvPolynomial.eval 0 P = 0) :
    ∃ (h : ∀ k : Fin m, GL (Fin (d k)) F) (μ : (Σ k : Fin m, Fin (d k)) → ℤ),
      ∀ i : Fin M, (ρ.eval h *ᵥ v) i ≠ 0 →
        0 < ∑ s : Σ k : Fin m, Fin (d k), ρ.weight i s * μ s := by
  classical
  -- Step 1: Generic point `g_gen` in the function field `L = FractionRing (MvPolynomial _ F)`.
  let Poly := MvPolynomial (BlockEntryVar d ⊕ PEmpty.{1}) F
  let L := FractionRing Poly
  let ιPoly : Poly →+* L := algebraMap Poly L
  let ιF : F →+* L := ιPoly.comp MvPolynomial.C
  have hιPoly_inj : Function.Injective ιPoly := IsFractionRing.injective Poly L
  have hdetAll_ne : blockDetAllPoly F d PEmpty.{1} ≠ 0 := blockDetAllPoly_ne_zero d PEmpty.{1}
  have hdet_ne : ∀ k : Fin m, blockDetPoly F d PEmpty.{1} k ≠ 0 := fun k hk ↦ hdetAll_ne (by
    rw [blockDetAllPoly, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), hk, zero_mul])
  let g_gen : ∀ k : Fin m, GL (Fin (d k)) L := fun k ↦
    Matrix.GeneralLinearGroup.mkOfDetNeZero
      (Matrix.of fun p q ↦ ιPoly (MvPolynomial.X (Sum.inl ⟨k, p, q⟩)))
      (by
        have hdet : (Matrix.of fun p q : Fin (d k) ↦
            ιPoly (MvPolynomial.X (Sum.inl ⟨k, p, q⟩))).det =
            ιPoly (blockDetPoly F d PEmpty.{1} k) := by
          rw [blockDetPoly, RingHom.map_det]; rfl
        rw [hdet]
        exact fun hz ↦ hdet_ne k (hιPoly_inj (hz.trans (map_zero ιPoly).symm)))
  -- Step 2: Orbit ring homomorphism `Ψ : MvPolynomial (Fin M) F →+* L` with `ker Ψ = orbitIdeal`.
  let Ψ : MvPolynomial (Fin M) F →+* L := MvPolynomial.eval₂Hom ιF (ρ.eval g_gen *ᵥ (ιF ∘ v))
  have hker_eq : ∀ P : MvPolynomial (Fin M) F, Ψ P = 0 ↔ P ∈ orbitIdeal ρ v := by
    intro P
    let qP : MvPolynomial (BlockGroupVar d ⊕ PEmpty.{1}) F :=
      MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i ↦ ∑ j : Fin M,
          (MvPolynomial.map (Int.castRingHom F) (ρ.poly i j)).rename Sum.inl *
            MvPolynomial.C (v j)) P
    have hqP_eval : ∀ (S : Type u) [CommRing S] (φ : F →+* S) (g : ∀ k, GL (Fin (d k)) S),
        MvPolynomial.eval₂Hom φ (Sum.elim (blockGroupEval g) PEmpty.elim) qP =
          MvPolynomial.eval₂Hom φ (ρ.eval g *ᵥ (φ ∘ v)) P := by
      intro S _ φ g
      have hcomp : (MvPolynomial.eval₂Hom φ (Sum.elim (blockGroupEval g) PEmpty.elim)).comp
          (MvPolynomial.eval₂Hom MvPolynomial.C (fun i ↦ ∑ j : Fin M,
            (MvPolynomial.map (Int.castRingHom F) (ρ.poly i j)).rename Sum.inl *
              MvPolynomial.C (v j))) = MvPolynomial.eval₂Hom φ (ρ.eval g *ᵥ (φ ∘ v)) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp
        · intro i
          simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', map_sum, map_mul,
            MvPolynomial.eval₂Hom_C, Matrix.mulVec, dotProduct, Function.comp_apply]
          refine Finset.sum_congr rfl fun j _ ↦ congrArg (· * φ (v j)) ?_
          have hr : (MvPolynomial.eval₂Hom φ (Sum.elim (blockGroupEval g) PEmpty.elim)).comp
              ((MvPolynomial.rename
                (Sum.inl : BlockGroupVar d → BlockGroupVar d ⊕ PEmpty.{1})).toRingHom.comp
                (MvPolynomial.map (Int.castRingHom F))) =
              (MvPolynomial.aeval (R := ℤ) (blockGroupEval g)).toRingHom :=
            MvPolynomial.ringHom_ext (fun n ↦ by simp) (fun b ↦ by simp)
          exact RingHom.congr_fun hr (ρ.poly i j)
      exact RingHom.congr_fun hcomp P
    obtain ⟨D, numP, hnum⟩ := exists_clearDetDenom qP
    have hnum_L : ιPoly numP = (ιPoly (blockDetAllPoly F d PEmpty.{1})) ^ D * Ψ P := by
      have h1 := hnum ιF g_gen PEmpty.elim
      have hLHS : MvPolynomial.eval₂Hom ιF
          (Sum.elim (fun s : BlockEntryVar d ↦ (g_gen s.1).val s.2.1 s.2.2) PEmpty.elim) numP =
          ιPoly numP :=
        RingHom.congr_fun (MvPolynomial.ringHom_ext (fun c ↦ by simp [ιF]) (fun x ↦ by
          cases x with | inl s => simp [g_gen] | inr e => exact e.elim)) numP
      have hdet_eq : (∏ k : Fin m, (g_gen k).val.det) = ιPoly (blockDetAllPoly F d PEmpty.{1}) := by
        simp only [blockDetAllPoly, map_prod]
        exact Finset.prod_congr rfl fun k _ ↦ by rw [blockDetPoly, RingHom.map_det]; rfl
      rw [← hLHS, h1, hdet_eq, hqP_eval L ιF g_gen]
    have hnum_F : ∀ g : ∀ k, GL (Fin (d k)) F,
        MvPolynomial.eval
          (Sum.elim (fun s : BlockEntryVar d ↦ (g s.1).val s.2.1 s.2.2) PEmpty.elim) numP =
        (∏ k : Fin m, (g k).val.det) ^ D * MvPolynomial.aeval (ρ.eval g *ᵥ v) P := fun g ↦ by
      have h1 := hnum (RingHom.id F) g PEmpty.elim; rw [hqP_eval F (RingHom.id F) g] at h1; exact h1
    constructor
    · intro hΨ g
      have hnum0 : numP = 0 := hιPoly_inj (by rw [hnum_L, hΨ, mul_zero, map_zero])
      have hg := hnum_F g; rw [hnum0, map_zero] at hg
      have hdet_g : (∏ k : Fin m, (g k).val.det) ^ D ≠ 0 := pow_ne_zero _
        (Finset.prod_ne_zero_iff.mpr fun k _ ↦ Matrix.GeneralLinearGroup.det_ne_zero (g k))
      exact (mul_eq_zero.mp hg.symm).resolve_left hdet_g
    · intro hmem
      have hprod0 : blockDetAllPoly F d PEmpty.{1} * numP = 0 := by
        apply MvPolynomial.funext; intro x; rw [map_zero, map_mul]
        by_cases hdetx : MvPolynomial.eval x (blockDetAllPoly F d PEmpty.{1}) = 0
        · rw [hdetx, zero_mul]
        · have hdetk : ∀ k : Fin m,
              (Matrix.of fun p q : Fin (d k) ↦ x (Sum.inl ⟨k, p, q⟩)).det ≠ 0 := by
            intro k hk; apply hdetx; simp only [blockDetAllPoly, map_prod]
            refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
            rw [blockDetPoly, RingHom.map_det]
            have hmat : (MvPolynomial.eval x).mapMatrix (Matrix.of fun p q : Fin (d k) ↦
                MvPolynomial.X (Sum.inl ⟨k, p, q⟩ : BlockEntryVar d ⊕ PEmpty.{1})) =
                Matrix.of fun p q ↦ x (Sum.inl ⟨k, p, q⟩) := by ext p q; simp
            rw [hmat]; exact hk
          let g : ∀ k, GL (Fin (d k)) F := fun k ↦
            Matrix.GeneralLinearGroup.mkOfDetNeZero
              (Matrix.of fun p q ↦ x (Sum.inl ⟨k, p, q⟩)) (hdetk k)
          have hx_eq : x = Sum.elim
              (fun s : BlockEntryVar d ↦ (g s.1).val s.2.1 s.2.2) PEmpty.elim := funext fun y ↦ by
            cases y with | inl s => rfl | inr e => exact e.elim
          rw [hx_eq, hnum_F g, hmem g, mul_zero, mul_zero]
      have hnum0 : numP = 0 := (mul_eq_zero.mp hprod0).resolve_left hdetAll_ne
      rw [hnum0, map_zero] at hnum_L
      have hdetL : (ιPoly (blockDetAllPoly F d PEmpty.{1})) ^ D ≠ 0 :=
        pow_ne_zero _ (fun hz ↦ hdetAll_ne (hιPoly_inj (hz.trans (map_zero ιPoly).symm)))
      exact (mul_eq_zero.mp hnum_L.symm).resolve_left hdetL
  -- Step 3: Build a valuation subring `R` of `L` dominating `Ψ.range` at the origin `0`.
  let A : Subring L := Ψ.range
  let m₀ : Ideal (MvPolynomial (Fin M) F) := RingHom.ker (MvPolynomial.eval (0 : Fin M → F))
  let I : Ideal A := Ideal.map Ψ.rangeRestrict m₀
  have hI_ne_top : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : A) ∈ I := htop ▸ Submodule.mem_top
    rw [Ideal.mem_map_iff_of_surjective _ Ψ.rangeRestrict_surjective] at h1
    obtain ⟨P, hPm₀, hP1⟩ := h1
    have hΨsub : Ψ (P - 1) = 0 := by
      rw [map_sub, map_one]; exact sub_eq_zero.mpr (congrArg Subtype.val hP1)
    have hsub0 : MvPolynomial.eval 0 (P - 1) = 0 := h0 (P - 1) ((hker_eq (P - 1)).mp hΨsub)
    rw [map_sub, map_one, show MvPolynomial.eval 0 P = 0 from hPm₀, zero_sub, neg_eq_zero] at hsub0
    exact one_ne_zero hsub0
  obtain ⟨R, hAR, hIR⟩ := Ideal.image_subset_nonunits_valuationSubring I hI_ne_top
  have hιF_mem : ∀ c : F, ιF c ∈ R := fun c ↦ hAR ⟨MvPolynomial.C c, by simp [Ψ]⟩
  have hy_nonunit : ∀ i : Fin M, (ρ.eval g_gen *ᵥ (ιF ∘ v)) i ∈ R.nonunits := fun i ↦ by
    have himg := hIR ⟨Ψ.rangeRestrict (MvPolynomial.X i),
      Ideal.mem_map_of_mem _ (by simp [m₀]), rfl⟩
    simpa [Ψ] using himg
  -- Step 4: Cartan decomposition of `g_gen` over `R`.
  have hcartan : ∀ k : Fin m, ∃ (u₁ u₂ : GL (Fin (d k)) R) (t : Fin (d k) → Lˣ),
      g_gen k = Matrix.GeneralLinearGroup.map (algebraMap R L) u₁ *
        glDiagonal t * Matrix.GeneralLinearGroup.map (algebraMap R L) u₂ :=
    fun k ↦ cartan_decomp_valuationSubring R (g_gen k)
  let u₁ : ∀ k, GL (Fin (d k)) R := fun k ↦ Classical.choose (hcartan k)
  let u₂ : ∀ k, GL (Fin (d k)) R := fun k ↦ Classical.choose (Classical.choose_spec (hcartan k))
  let t : ∀ k, Fin (d k) → Lˣ :=
    fun k ↦ Classical.choose (Classical.choose_spec (Classical.choose_spec (hcartan k)))
  have hfact : ∀ k, g_gen k = Matrix.GeneralLinearGroup.map (algebraMap R L) (u₁ k) *
      glDiagonal (t k) * Matrix.GeneralLinearGroup.map (algebraMap R L) (u₂ k) :=
    fun k ↦ Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hcartan k)))
  let ιR : R →+* L := algebraMap R L
  let ιFR : F →+* R := ιF.codRestrict R.toSubring hιF_mem
  let wR : Fin M → R := ρ.eval u₂ *ᵥ (ιFR ∘ v)
  let τ : Fin M → L := fun i ↦
    ∏ s : Σ k : Fin m, Fin (d k), (((t s.1 s.2) ^ (ρ.weight i s) : Lˣ) : L)
  have hz_nonunit : ∀ i : Fin M, τ i * ιR (wR i) ∈ R.nonunits := by
    intro i
    have hmul_eq : ρ.eval g_gen =
        (ρ.eval u₁).map ιR * ρ.eval (fun k ↦ glDiagonal (t k)) * (ρ.eval u₂).map ιR := by
      have hg : g_gen = fun k ↦ (Matrix.GeneralLinearGroup.map ιR (u₁ k) * glDiagonal (t k)) *
          Matrix.GeneralLinearGroup.map ιR (u₂ k) := funext hfact
      rw [hg, ρ.eval_mul', ρ.eval_mul', ← ρ.eval_map, ← ρ.eval_map]
    have hinv_u₁ : (ρ.eval (fun k ↦ (u₁ k)⁻¹)).map ιR * (ρ.eval u₁).map ιR = 1 := by
      rw [← Matrix.map_mul, ← ρ.eval_mul']; simp [Matrix.map_one]
    have hwR_L : (ρ.eval u₂).map ιR *ᵥ (ιF ∘ v) = ιR ∘ wR := by
      ext j; simp [Matrix.mulVec, dotProduct, wR, map_sum, map_mul]; rfl
    have hz_eq : ((ρ.eval (fun k ↦ (u₁ k)⁻¹)).map ιR *ᵥ (ρ.eval g_gen *ᵥ (ιF ∘ v))) i =
        τ i * ιR (wR i) := by
      rw [Matrix.mulVec_mulVec, hmul_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hinv_u₁,
        Matrix.one_mul, ← Matrix.mulVec_mulVec, hwR_L, ρ.eval_diag', Matrix.mulVec_diagonal]; rfl
    rw [← hz_eq]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    refine R.nonunits.sum_mem fun j _ ↦
      mul_mem_nonunits_left R (ρ.eval (fun k ↦ (u₁ k)⁻¹) i j) (hy_nonunit j)
  -- Step 5: Reduce modulo the maximal ideal of `R` and separate weights via `PluckerConvexHull`.
  let E := IsLocalRing.ResidueField R
  let res : R →+* E := IsLocalRing.residue R
  let φFE : F →+* E := res.comp ιFR
  let u₂bar : ∀ k, GL (Fin (d k)) E := fun k ↦ Matrix.GeneralLinearGroup.map res (u₂ k)
  let wbar : Fin M → E := res ∘ wR
  have hwbar_eq : wbar = ρ.eval u₂bar *ᵥ (φFE ∘ v) := by
    ext i; simp [wbar, wR, Matrix.mulVec, dotProduct, map_sum, map_mul, ← ρ.eval_map, u₂bar, φFE]
  let Isupp : Finset (Fin M) := Finset.univ.filter (fun i ↦ wbar i ≠ 0)
  have hIsupp_ne : Isupp.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hwbar0 : wbar = 0 := funext fun i ↦ by
      by_contra hne
      exact Finset.notMem_empty i (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    have hφv0 : φFE ∘ v = 0 := by
      have h1 : ρ.eval (fun k ↦ (u₂bar k)⁻¹) *ᵥ wbar = φFE ∘ v := by
        rw [hwbar_eq, Matrix.mulVec_mulVec, ← ρ.eval_mul']; simp
      rw [hwbar0, Matrix.mulVec_zero] at h1; exact h1.symm
    exact hv (funext fun i ↦ φFE.injective ((congrFun hφv0 i).trans (map_zero φFE).symm))
  have hτ_nonunit : ∀ i ∈ Isupp, τ i ∈ R.nonunits := by
    intro i hi
    have hunit : IsUnit (wR i) := by
      by_contra hnu
      exact (Finset.mem_filter.mp hi).2
        ((IsLocalRing.residue_eq_zero_iff (wR i)).mpr
          ((IsLocalRing.mem_maximalIdeal (wR i)).mpr hnu))
    obtain ⟨u, hu⟩ := hunit
    have hprod : ιR ((u⁻¹ : Rˣ) : R) * (τ i * ιR (wR i)) = τ i := by
      rw [← hu, mul_comm (τ i), ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
    rw [← hprod]
    exact mul_mem_nonunits_left R ((u⁻¹ : Rˣ) : R) (hz_nonunit i)
  let S : Finset ((Σ k : Fin m, Fin (d k)) → ℤ) := Isupp.image (fun i ↦ ρ.weight i)
  have h0_not_mem : (0 : (Σ k : Fin m, Fin (d k)) → ℚ) ∉
      qConvHull (S.image fun w s ↦ (w s : ℚ)) := by
    rintro ⟨c, hc0, hc1, hsum0⟩
    let toQ : ((Σ k : Fin m, Fin (d k)) → ℤ) → ((Σ k : Fin m, Fin (d k)) → ℚ) := fun w s ↦ (w s : ℚ)
    have htoQ_inj : Function.Injective toQ := fun _ _ h ↦
      funext fun s ↦ Int.cast_injective (congrFun h s)
    let D : ℕ := ∏ w ∈ S, (c (toQ w)).den
    have hD_pos : 0 < D := Finset.prod_pos fun w _ ↦ (c (toQ w)).pos
    let a : ((Σ k : Fin m, Fin (d k)) → ℤ) → ℕ := fun w ↦
      ((c (toQ w)).num * ((D / (c (toQ w)).den : ℕ) : ℤ)).toNat
    have ha_cast : ∀ w ∈ S, ((a w : ℕ) : ℚ) = (D : ℚ) * c (toQ w) := by
      intro w hw
      have hnn : 0 ≤ (c (toQ w)).num * ((D / (c (toQ w)).den : ℕ) : ℤ) :=
        mul_nonneg (Rat.num_nonneg.mpr (hc0 _ (Finset.mem_image_of_mem toQ hw)))
          (Int.natCast_nonneg _)
      have hdvd : (c (toQ w)).den ∣ D := Finset.dvd_prod_of_mem (fun u ↦ (c (toQ u)).den) hw
      have hden_pos : (0 : ℚ) < ((c (toQ w)).den : ℚ) := Nat.cast_pos.mpr (c (toQ w)).pos
      have hD_eq : ((D / (c (toQ w)).den : ℕ) : ℚ) * ((c (toQ w)).den : ℚ) = (D : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have htoNat : ((a w : ℕ) : ℤ) = (c (toQ w)).num * ((D / (c (toQ w)).den : ℕ) : ℤ) :=
        Int.toNat_of_nonneg hnn
      rw [← Int.cast_natCast (R := ℚ), htoNat]; push_cast
      conv_rhs => rw [← Rat.num_div_den (c (toQ w))]
      field_simp [hden_pos.ne']
      calc ((c (toQ w)).num : ℚ) * ((D / (c (toQ w)).den : ℕ) : ℚ) * ((c (toQ w)).den : ℚ)
          = ((c (toQ w)).num : ℚ) *
              (((D / (c (toQ w)).den : ℕ) : ℚ) * ((c (toQ w)).den : ℚ)) := by ring
        _ = ((c (toQ w)).num : ℚ) * (D : ℚ) := by rw [hD_eq]
    have hsum_a : ∑ w ∈ S, a w = D := by
      have hq : ((∑ w ∈ S, a w : ℕ) : ℚ) = (D : ℚ) := by
        rw [Nat.cast_sum, Finset.sum_congr rfl ha_cast, ← Finset.mul_sum,
          ← Finset.sum_image (fun _ _ _ _ h ↦ htoQ_inj h), hc1, mul_one]
      exact_mod_cast hq
    have hex_pos : ∃ w ∈ S, 0 < a w := by
      by_contra hnone; push Not at hnone
      have hall0 : ∑ w ∈ S, a w = 0 :=
        Finset.sum_eq_zero fun w hw ↦ Nat.eq_zero_of_le_zero (hnone w hw)
      omega
    have hsum_wt : ∀ s : Σ k : Fin m, Fin (d k), ∑ w ∈ S, (a w : ℤ) * w s = 0 := by
      intro s
      have hq : ((∑ w ∈ S, (a w : ℤ) * w s : ℤ) : ℚ) = 0 := by
        rw [Int.cast_sum]
        have hrew : ∑ w ∈ S, (((a w : ℤ) * w s : ℤ) : ℚ) =
            (D : ℚ) * (∑ x ∈ S.image toQ, c x • x) s := by
          rw [Finset.sum_apply, Finset.sum_image (fun _ _ _ _ h ↦ htoQ_inj h), Finset.mul_sum]
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          rw [Int.cast_mul, Int.cast_natCast, ha_cast w hw]; simp [toQ, mul_assoc]
        rw [hrew, ← hsum0]; simp
      exact_mod_cast hq
    let τw : ((Σ k : Fin m, Fin (d k)) → ℤ) → L := fun w ↦
      ∏ s : Σ k : Fin m, Fin (d k), (((t s.1 s.2) ^ (w s) : Lˣ) : L)
    have hprod_nonunit : ∏ w ∈ S, (τw w) ^ (a w) ∈ R.nonunits :=
      prod_mem_nonunits_of_exists_pos R S τw a
        (fun w hw ↦ by obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw; exact hτ_nonunit i hi) hex_pos
    have hprod_eq_one : ∏ w ∈ S, (τw w) ^ (a w) = 1 := by
      have hu : (∏ w ∈ S,
          (∏ s : Σ k : Fin m, Fin (d k), (t s.1 s.2) ^ (w s)) ^ (a w) : Lˣ) = 1 := by
        have h1 : ∀ w : (Σ k : Fin m, Fin (d k)) → ℤ,
            (∏ s : Σ k : Fin m, Fin (d k), (t s.1 s.2) ^ (w s)) ^ (a w) =
              ∏ s : Σ k : Fin m, Fin (d k), (t s.1 s.2) ^ ((a w : ℤ) * w s) := fun w ↦ by
          rw [← Finset.prod_pow]
          refine Finset.prod_congr rfl fun s _ ↦ ?_
          rw [← zpow_natCast, ← zpow_mul, mul_comm]
        have hzpow_sum : ∀ (u : Lˣ) (f : ((Σ k : Fin m, Fin (d k)) → ℤ) → ℤ)
            (T : Finset ((Σ k : Fin m, Fin (d k)) → ℤ)),
            ∏ w ∈ T, u ^ (f w) = u ^ (∑ w ∈ T, f w) := by
          intro u f T
          induction T using Finset.induction_on with
          | empty => simp
          | insert x T' hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add]
        simp_rw [h1]; rw [Finset.prod_comm]
        refine Finset.prod_eq_one fun s _ ↦ ?_
        rw [hzpow_sum, hsum_wt s, zpow_zero]
      have hval := congrArg (Units.coeHom L) hu
      simpa only [map_prod, map_pow, map_one, Units.coeHom_apply, τw] using hval
    rw [hprod_eq_one] at hprod_nonunit
    have hlt : R.valuation 1 < 1 := R.mem_nonunits_iff.mp hprod_nonunit
    rw [map_one] at hlt; exact lt_irrefl 1 hlt
  obtain ⟨μ, hμ⟩ := exists_int_sep_of_zero_not_mem_qConvHull (hIsupp_ne.image _) h0_not_mem
  -- Step 6: Specialize `u₂bar ∈ H(E)` down to `h ∈ H(F)` via Hilbert's Nullstellensatz.
  let Sneg : Set (Fin M) := {i | ∑ s : Σ k : Fin m, Fin (d k), ρ.weight i s * μ s ≤ 0}
  let detGen : Fin m → MvPolynomial (BlockGroupVar d) F := fun k ↦
    (Matrix.of fun p q : Fin (d k) ↦ MvPolynomial.X (Sum.inl ⟨k, p, q⟩)).det *
      MvPolynomial.X (Sum.inr k) - 1
  let coordGen : Fin M → MvPolynomial (BlockGroupVar d) F := fun i ↦
    ∑ j : Fin M, MvPolynomial.map (Int.castRingHom F) (ρ.poly i j) * MvPolynomial.C (v j)
  let Jneg : Ideal (MvPolynomial (BlockGroupVar d) F) :=
    Ideal.span (Set.range detGen ∪ coordGen '' Sneg)
  let evE : MvPolynomial (BlockGroupVar d) F →+* E :=
    MvPolynomial.eval₂Hom φFE (blockGroupEval u₂bar)
  have hJ_le_ker : Jneg ≤ RingHom.ker evE := by
    rw [Ideal.span_le]
    rintro P (⟨k, rfl⟩ | ⟨i, hi, rfl⟩)
    · change evE (detGen k) = 0
      simp only [detGen, map_sub, map_mul, map_one, evE, MvPolynomial.eval₂Hom_X']
      rw [RingHom.map_det]
      have hmat : evE.mapMatrix (Matrix.of fun p q : Fin (d k) ↦
          MvPolynomial.X (Sum.inl ⟨k, p, q⟩ : BlockGroupVar d)) = (u₂bar k).val := by
        ext p q; simp [evE, blockGroupEval]
      rw [hmat]
      change ((Matrix.GeneralLinearGroup.det (u₂bar k) : Eˣ) : E) *
        (((Matrix.GeneralLinearGroup.det (u₂bar k))⁻¹ : Eˣ) : E) - 1 = 0
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, sub_self]
    · change evE (coordGen i) = 0
      have hcoord : evE (coordGen i) = wbar i := by
        rw [hwbar_eq]
        simp only [coordGen, map_sum, map_mul, evE, MvPolynomial.eval₂Hom_C, Matrix.mulVec,
          dotProduct, Function.comp_apply, eval₂Hom_map_int]; rfl
      rw [hcoord]
      by_contra hne
      exact not_lt_of_ge hi (hμ (ρ.weight i)
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)))
  have hJ_ne_top : Jneg ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : MvPolynomial (BlockGroupVar d) F) ∈ RingHom.ker evE :=
      hJ_le_ker (htop ▸ Submodule.mem_top)
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  obtain ⟨Mmax, hMmax, hJM⟩ := Ideal.exists_le_maximal Jneg hJ_ne_top
  obtain ⟨x, hx_eq⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal F hMmax
  have hx_zero : ∀ P ∈ Jneg, MvPolynomial.eval x P = 0 := fun P hP ↦
    (hx_eq ▸ hJM hP) x (Set.mem_singleton x)
  have hdet_x : ∀ k : Fin m,
      (Matrix.of fun p q : Fin (d k) ↦ x (Sum.inl ⟨k, p, q⟩)).det * x (Sum.inr k) = 1 := by
    intro k
    have h0' := hx_zero (detGen k) (Ideal.subset_span (Or.inl ⟨k, rfl⟩))
    simp only [detGen, map_sub, map_mul, map_one, MvPolynomial.eval_X, RingHom.map_det] at h0'
    have hmat : (MvPolynomial.eval x).mapMatrix (Matrix.of fun p q : Fin (d k) ↦
        MvPolynomial.X (Sum.inl ⟨k, p, q⟩ : BlockGroupVar d)) =
        Matrix.of fun p q ↦ x (Sum.inl ⟨k, p, q⟩) := by ext p q; simp
    rw [hmat] at h0'
    exact sub_eq_zero.mp h0'
  let h : ∀ k : Fin m, GL (Fin (d k)) F := fun k ↦
    Matrix.GeneralLinearGroup.mkOfDetNeZero
      (Matrix.of fun p q ↦ x (Sum.inl ⟨k, p, q⟩))
      (fun hz ↦ zero_ne_one (α := F) (by simpa [hz] using hdet_x k))
  have hbg_eq : blockGroupEval h = x := funext fun b ↦ by
    cases b with
    | inl s => rfl
    | inr k =>
      have h1 : (h k).val.det * x (Sum.inr k) = 1 := hdet_x k
      have h2 : (h k).val.det * blockGroupEval h (Sum.inr k) = 1 := by
        change ((Matrix.GeneralLinearGroup.det (h k) : Fˣ) : F) *
          (((Matrix.GeneralLinearGroup.det (h k))⁻¹ : Fˣ) : F) = 1
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      exact mul_left_cancel₀ (Matrix.GeneralLinearGroup.det_ne_zero (h k)) (h2.trans h1.symm)
  refine ⟨h, μ, fun i hi ↦ ?_⟩
  by_contra hle; push Not at hle; apply hi
  have h0' := hx_zero (coordGen i) (Ideal.subset_span (Or.inr ⟨i, hle, rfl⟩))
  rw [← hbg_eq] at h0'
  have hcoord_h : MvPolynomial.eval (blockGroupEval h) (coordGen i) = (ρ.eval h *ᵥ v) i := by
    simp only [coordGen, map_sum, map_mul, MvPolynomial.eval_C, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (· * v j) ?_
    exact eval₂Hom_map_int (RingHom.id F) (blockGroupEval h) (ρ.poly i j)
  rwa [hcoord_h] at h0'

/-! ### Section 3: Defining Representation and Non-Vacuity Witnesses -/

/-- Defining polynomial representation of a single block `GL_n` on rank-`n` free modules,
acting by left matrix multiplication with standard coordinate weights. -/
noncomputable def definingBlockLinearRep.{v} (n : ℕ) :
    BlockLinearRep.{v} (fun _ : Fin 1 ↦ n) n where
  poly := Matrix.of fun i j ↦ MvPolynomial.X (Sum.inl ⟨0, i, j⟩)
  eval_one := fun R _ ↦ by
    ext i j
    simp [Matrix.one_apply]
  eval_mul := fun R _ g h ↦ by
    ext i j
    simp [Matrix.mul_apply]
  weight := fun i s ↦ if s.2 = i then 1 else 0
  eval_diag := fun R _ t ↦ by
    ext i j
    simp only [Matrix.of_apply, MvPolynomial.aeval_X, blockGroupEval_inl, glDiagonal_val,
      Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      symm
      rw [Finset.prod_eq_single (⟨0, i⟩ : Σ _ : Fin 1, Fin n)]
      · simp
      · intro s _ hs
        have hs2 : s.2 ≠ i := fun h ↦ hs (Sigma.ext (Subsingleton.elim _ _) (by simpa using h))
        simp [hs2]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · simp [hij]

/-- Evaluating `definingBlockLinearRep n` at `g` recovers the underlying matrix `(g 0).val`. -/
@[simp]
lemma definingBlockLinearRep_eval {R : Type u} [CommRing R] {n : ℕ}
    (g : ∀ _ : Fin 1, GL (Fin n) R) :
    (definingBlockLinearRep.{u} n).eval g = (g 0).val := by
  ext i j
  simp [BlockLinearRep.eval_apply, definingBlockLinearRep]

/-- The zero polynomial belongs to `orbitIdeal ρ v` for every representation `ρ` and vector `v`. -/
lemma zero_mem_orbitIdeal {F : Type u} [Field F] {m M : ℕ} {d : Fin m → ℕ}
    (ρ : BlockLinearRep.{u} d M) (v : Fin M → F) :
    (0 : MvPolynomial (Fin M) F) ∈ orbitIdeal ρ v :=
  (orbitIdeal ρ v).zero_mem

/-- The constant polynomial `1` does not belong to `orbitIdeal ρ v` over any field `F`. -/
lemma one_notMem_orbitIdeal {F : Type u} [Field F] {m M : ℕ} {d : Fin m → ℕ}
    (ρ : BlockLinearRep.{u} d M) (v : Fin M → F) :
    (1 : MvPolynomial (Fin M) F) ∉ orbitIdeal ρ v := by
  intro h1
  have h := (mem_orbitIdeal ρ v 1).mp h1 (fun _ ↦ 1)
  rw [map_one] at h
  exact one_ne_zero h

/-- Positive non-vacuity witness on a rank-`2` representation over `ℚ`: the coordinate linear
form `X 0` belongs to the orbit ideal of `0` under `definingBlockLinearRep 2`. -/
lemma X_zero_mem_orbitIdeal_defining_two_zero :
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ∈
      orbitIdeal (definingBlockLinearRep.{0} 2) (0 : Fin 2 → ℚ) := by
  rw [mem_orbitIdeal]
  intro g
  simp

/-- Negative non-vacuity witness on a rank-`2` representation over `ℚ`: the coordinate linear
form `X 0` does not belong to the orbit ideal of the first standard basis vector under
`definingBlockLinearRep 2`. -/
lemma X_zero_notMem_orbitIdeal_defining_two_basis :
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ∉
      orbitIdeal (definingBlockLinearRep.{0} 2)
        (fun i : Fin 2 ↦ if i = 0 then (1 : ℚ) else 0) := by
  intro hmem
  have h := (mem_orbitIdeal _ _ _).mp hmem (fun _ ↦ 1)
  simp at h

end TauCeti.AlgebraicGeometry.KempfFlag

end
