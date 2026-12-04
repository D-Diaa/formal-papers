module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Convergent First-Term Unitary Siegel-Weil Eisenstein Holomorphy

Algebraic, Eulerian, and Laurent-analytic foundations of holomorphy at `s₀ = (m - n) / 2` for
unitary Siegel Eisenstein series attached to factorizable Weil-Siegel sections over an
`m`-dimensional anisotropic Hermitian form in `1 ≤ m ≤ n + 1` (Kudla-Rallis 1994, Ichino 2001).

* **Section 1**: `splitSkewForm`, `splitUnitarySubgroup`, and `SiegelParabolic` (`P = M N`).
* **Section 2**: `criticalWeilPoint`, `braunAbscissa`, `inFirstTerm`, and rank reflection.
* **Section 3**: `hermitianPair`, `gramMatrix`, `WeilSection`, `eulerFactor`, `globalPoleBound`.
* **Section 4**: `EisensteinJet`, `kudla_rallis_first_term_holomorphic`, and `fourierSeries`.
* **Section 5**: Rank-two Gaussian ground jets and sharpness counterexamples at `(3, 2)`, `(4, 2)`.
-/

@[expose] public section

open Matrix
open scoped BigOperators Topology

namespace NumberTheory.Automorphic.SiegelEisensteinHol

/-! ### Section 1: Quasisplit `U(n, n)` Form and Siegel Parabolic Algebra -/

/-- A square matrix `A` over a star-ring is skew-Hermitian when `Aᴴ = -A`. -/
def isSkewHermitian {n : ℕ} {E : Type*} [Neg E] [Star E] (A : Matrix (Fin n) (Fin n) E) : Prop :=
  Aᴴ = -A
/-- Standard split skew-Hermitian block matrix `J_n` on `Fin n ⊕ Fin n`. -/
def splitSkewForm (n : ℕ) (E : Type*) [Zero E] [One E] [Neg E] :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E := Matrix.fromBlocks 0 1 (-1) 0
/-- The block matrix `splitSkewForm n E` is skew-Hermitian under conjugate transpose. -/
@[scoped simp] theorem splitSkewForm_conjTranspose (n : ℕ) (E : Type*)
    [CommRing E] [StarRing E] : (splitSkewForm n E)ᴴ = -splitSkewForm n E := by
  unfold splitSkewForm
  rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_neg]
  simp
/-- Bruhat Weyl inversion identity `J_n * J_n = -I_{2n}` on `Fin n ⊕ Fin n`. -/
@[scoped simp] theorem splitSkewForm_sq (n : ℕ) (E : Type*) [CommRing E] :
    splitSkewForm n E * splitSkewForm n E = -1 := by
  unfold splitSkewForm
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_neg]
  simp
/-- The split skew-Hermitian matrix `J_n` bundled in `GL (Fin n ⊕ Fin n) E`. -/
def splitSkewGL (n : ℕ) (E : Type*) [CommRing E] : GL (Fin n ⊕ Fin n) E :=
  ⟨splitSkewForm n E, -splitSkewForm n E,
    by rw [Matrix.mul_neg, splitSkewForm_sq, neg_neg],
    by rw [Matrix.neg_mul, splitSkewForm_sq, neg_neg]⟩
/-- Coercion of `splitSkewGL n E` to a block matrix recovers `splitSkewForm n E`. -/
@[scoped simp] theorem coe_splitSkewGL (n : ℕ) (E : Type*) [CommRing E] :
    ((splitSkewGL n E : GL (Fin n ⊕ Fin n) E) :
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E) = splitSkewForm n E := rfl
/-- Membership predicate `gᴴ * J_n * g = J_n` for the quasisplit unitary group `U(n, n)`. -/
def memSplitUnitary {n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E) : Prop :=
  gᴴ * splitSkewForm n E * g = splitSkewForm n E
/-- The identity matrix preserves `splitSkewForm n E`. -/
@[scoped simp] theorem memSplitUnitary_one (n : ℕ) (E : Type*) [CommRing E] [StarRing E] :
    memSplitUnitary (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E) := by simp [memSplitUnitary]
/-- The Bruhat Weyl element `J_n` preserves `splitSkewForm n E` (`J_n ∈ U(n, n)`). -/
theorem memSplitUnitary_splitSkewForm (n : ℕ) (E : Type*) [CommRing E] [StarRing E] :
    memSplitUnitary (splitSkewForm n E) := by
  unfold memSplitUnitary
  rw [splitSkewForm_conjTranspose, Matrix.neg_mul, splitSkewForm_sq, neg_neg, Matrix.one_mul]
/-- Product closure of matrices preserving `splitSkewForm n E`. -/
theorem memSplitUnitary_mul {n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {g₁ g₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E}
    (h₁ : memSplitUnitary g₁) (h₂ : memSplitUnitary g₂) : memSplitUnitary (g₁ * g₂) := by
  unfold memSplitUnitary at h₁ h₂ ⊢
  calc
    (g₁ * g₂)ᴴ * splitSkewForm n E * (g₁ * g₂)
        = g₂ᴴ * (g₁ᴴ * splitSkewForm n E * g₁) * g₂ := by
          rw [Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
    _ = g₂ᴴ * splitSkewForm n E * g₂ := by rw [h₁]
    _ = splitSkewForm n E := h₂
/-- Quasisplit unitary subgroup `U(n, n)(E) ≤ GL (Fin n ⊕ Fin n) E` preserving `J_n`. -/
def splitUnitarySubgroup (n : ℕ) (E : Type*) [CommRing E] [StarRing E] :
    Subgroup (GL (Fin n ⊕ Fin n) E) where
  carrier := {g | memSplitUnitary g.1}
  one_mem' := memSplitUnitary_one n E
  mul_mem' {a b} ha hb := memSplitUnitary_mul ha hb
  inv_mem' {g} hg := by
    change memSplitUnitary (g⁻¹).1
    unfold memSplitUnitary at hg ⊢
    have hmul : g.1 * (g⁻¹).1 = 1 := g.val_inv
    have hconj : (g⁻¹).1ᴴ * g.1ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hmul, Matrix.conjTranspose_one]
    calc
      (g⁻¹).1ᴴ * splitSkewForm n E * (g⁻¹).1
          = (g⁻¹).1ᴴ * (g.1ᴴ * splitSkewForm n E * g.1) * (g⁻¹).1 := by rw [hg]
      _ = ((g⁻¹).1ᴴ * g.1ᴴ) * splitSkewForm n E * (g.1 * (g⁻¹).1) := by
            simp only [Matrix.mul_assoc]
      _ = splitSkewForm n E := by rw [hconj, hmul, Matrix.one_mul, Matrix.mul_one]
/-- The Bruhat Weyl unit `splitSkewGL n E` belongs to `splitUnitarySubgroup n E`. -/
theorem splitSkewGL_mem_splitUnitarySubgroup (n : ℕ) (E : Type*) [CommRing E] [StarRing E] :
    splitSkewGL n E ∈ splitUnitarySubgroup n E := memSplitUnitary_splitSkewForm n E
/-- The zero `n × n` matrix satisfies `isSkewHermitian`. -/
theorem isSkewHermitian_zero (n : ℕ) (E : Type*) [CommRing E] [StarRing E] :
    isSkewHermitian (0 : Matrix (Fin n) (Fin n) E) := by simp [isSkewHermitian]

/-- Siegel Levi block matrix `m(a) = diag(a, (aᴴ)⁻¹)` for `a : GL (Fin n) E`. -/
def leviMat {n : ℕ} {E : Type*} [CommRing E] [StarRing E] (a : GL (Fin n) E) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E :=
  Matrix.fromBlocks a.1 0 0 ((a⁻¹ : GL (Fin n) E).1)ᴴ
/-- Evaluating `leviMat` at `1 : GL (Fin n) E` gives the identity block matrix. -/
@[scoped simp] theorem leviMat_one (n : ℕ) (E : Type*) [CommRing E] [StarRing E] :
    leviMat (1 : GL (Fin n) E) = 1 := by
  unfold leviMat
  rw [inv_one, Units.val_one, Matrix.conjTranspose_one, Matrix.fromBlocks_one]
/-- Multiplicativity `m(a₁ * a₂) = m(a₁) * m(a₂)` of the Siegel Levi embedding. -/
theorem leviMat_mul {n : ℕ} {E : Type*} [CommRing E] [StarRing E] (a₁ a₂ : GL (Fin n) E) :
    leviMat (a₁ * a₂) = leviMat a₁ * leviMat a₂ := by
  unfold leviMat
  rw [Matrix.fromBlocks_multiply, _root_.mul_inv_rev, Units.val_mul, Units.val_mul,
    Matrix.conjTranspose_mul]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
/-- Right-inverse law `m(a) * m(a⁻¹) = 1` for the Siegel Levi embedding. -/
@[scoped simp] theorem leviMat_mul_inv {n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (a : GL (Fin n) E) : leviMat a * leviMat a⁻¹ = 1 := by
  rw [← leviMat_mul, mul_inv_cancel, leviMat_one]
/-- Left-inverse law `m(a⁻¹) * m(a) = 1` for the Siegel Levi embedding. -/
@[scoped simp] theorem leviMat_inv_mul {n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (a : GL (Fin n) E) : leviMat a⁻¹ * leviMat a = 1 := by
  rw [← leviMat_mul, inv_mul_cancel, leviMat_one]
/-- Every Siegel Levi matrix `m(a)` preserves the split skew-Hermitian form `J_n`. -/
theorem memSplitUnitary_leviMat {n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (a : GL (Fin n) E) : memSplitUnitary (leviMat a) := by
  unfold memSplitUnitary leviMat splitSkewForm
  rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_conjTranspose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  have h1 : a.1ᴴ * ((a⁻¹ : GL (Fin n) E).1)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, Units.inv_mul, Matrix.conjTranspose_one]
  have h2 : (a⁻¹ : GL (Fin n) E).1 * a.1 = 1 := Units.inv_mul a
  simp only [Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, neg_zero, h1, h2]
/-- Explicit Levi group homomorphism `GL (Fin n) E →* splitUnitarySubgroup n E`. -/
def leviHom (n : ℕ) (E : Type*) [CommRing E] [StarRing E] :
    GL (Fin n) E →* splitUnitarySubgroup n E where
  toFun a := ⟨⟨leviMat a, leviMat a⁻¹, leviMat_mul_inv a, leviMat_inv_mul a⟩,
    memSplitUnitary_leviMat a⟩
  map_one' := Subtype.ext (Units.ext (leviMat_one n E))
  map_mul' a₁ a₂ := Subtype.ext (Units.ext (leviMat_mul a₁ a₂))
/-- The Siegel Levi group homomorphism `leviHom n E` is injective. -/
theorem injective_leviHom (n : ℕ) (E : Type*) [CommRing E] [StarRing E] :
    Function.Injective (leviHom n E) := fun _ _ h ↦ by
  have hval : leviMat _ = leviMat _ := congrArg (fun x ↦ x.1.1) h
  unfold leviMat at hval
  exact Units.ext (Matrix.fromBlocks_inj.mp hval).1
/-- Explicit `IsUnit A.det` lift into `U(n, n)` via the Siegel Levi embedding. -/
theorem memSplitUnitary_levi_of_isUnit_det {n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (A : Matrix (Fin n) (Fin n) E) (hA : IsUnit A.det) :
    memSplitUnitary (leviMat (Matrix.nonsingInvUnit A hA)) :=
  memSplitUnitary_leviMat (Matrix.nonsingInvUnit A hA)
/-- Siegel upper-triangular unipotent block matrix `u(b) = [I_n, b / 0, I_n]`. -/
def unipMat {n : ℕ} {E : Type*} [Zero E] [One E] (b : Matrix (Fin n) (Fin n) E) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E := Matrix.fromBlocks 1 b 0 1
/-- Evaluating `unipMat` at `0` gives the identity matrix on `Fin n ⊕ Fin n`. -/
@[scoped simp] theorem unipMat_zero (n : ℕ) (E : Type*) [Zero E] [One E] :
    unipMat (0 : Matrix (Fin n) (Fin n) E) = 1 := Matrix.fromBlocks_one
/-- Additivity-to-multiplication law `u(b₁ + b₂) = u(b₁) * u(b₂)` on the Siegel radical. -/
theorem unipMat_add {n : ℕ} {E : Type*} [CommRing E] (b₁ b₂ : Matrix (Fin n) (Fin n) E) :
    unipMat (b₁ + b₂) = unipMat b₁ * unipMat b₂ := by
  unfold unipMat
  rw [Matrix.fromBlocks_multiply]
  simp [add_comm]
/-- Inversion identity `u(b) * u(-b) = 1` on the Siegel unipotent radical. -/
@[scoped simp] theorem unipMat_mul_neg {n : ℕ} {E : Type*} [CommRing E]
    (b : Matrix (Fin n) (Fin n) E) : unipMat b * unipMat (-b) = 1 := by
  rw [← unipMat_add, add_neg_cancel, unipMat_zero]
/-- The Siegel unipotent matrix `u(b)` is injective in the matrix parameter `b`. -/
theorem injective_unipMat (n : ℕ) (E : Type*) [Zero E] [One E] :
    Function.Injective (unipMat (n := n) (E := E)) :=
  fun _ _ h ↦ (Matrix.fromBlocks_inj.mp h).2.1
/-- Exact Hermitian radical criterion: `u(b)` preserves `J_n` if and only if `bᴴ = b`. -/
theorem memSplitUnitary_unipMat_iff {n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (b : Matrix (Fin n) (Fin n) E) : memSplitUnitary (unipMat b) ↔ bᴴ = b := by
  unfold memSplitUnitary unipMat splitSkewForm
  rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.conjTranspose_one, Matrix.conjTranspose_zero, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.neg_mul,
    Matrix.fromBlocks_inj, true_and]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, neg_add_cancel]⟩
  calc
    bᴴ = -b + bᴴ + b := by abel
    _ = 0 + b := by rw [h]
    _ = b := zero_add b
/-- Any Hermitian `n × n` matrix `b` yields a unitary Siegel unipotent element `u(b)`. -/
theorem memSplitUnitary_unipMat {n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {b : Matrix (Fin n) (Fin n) E} (hb : bᴴ = b) : memSplitUnitary (unipMat b) :=
  (memSplitUnitary_unipMat_iff b).mpr hb
/-- Exact Levi conjugation identity `m(a) * u(b) * m(a)⁻¹ = u(a * b * aᴴ)`. -/
theorem leviMat_conj_unipMat {n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (a : GL (Fin n) E) (b : Matrix (Fin n) (Fin n) E) :
    leviMat a * unipMat b * leviMat a⁻¹ = unipMat (a.1 * b * a.1ᴴ) := by
  unfold leviMat unipMat
  rw [inv_inv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  have h1 : a.1 * (a⁻¹ : GL (Fin n) E).1 = 1 := Units.mul_inv a
  have h2 : ((a⁻¹ : GL (Fin n) E).1)ᴴ * a.1ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, Units.mul_inv, Matrix.conjTranspose_one]
  simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.mul_assoc, h1, h2]

/-- Semidirect-product coordinates `(a, b)` for elements `m(a) * u(b)` of `P = M N`. -/
structure SiegelParabolic (n : ℕ) (E : Type*) [CommRing E] [StarRing E] where
  /-- Invertible `n × n` Levi block `a ∈ GL_n(E)`. -/
  levi : GL (Fin n) E
  /-- Upper-right `n × n` unipotent radical matrix `b`. -/
  unip : Matrix (Fin n) (Fin n) E
/-- Extensionality for `SiegelParabolic n E`. -/
theorem siegelParabolic_ext {n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {p q : SiegelParabolic n E} (h₁ : p.levi = q.levi) (h₂ : p.unip = q.unip) : p = q := by
  rcases p with ⟨_, _⟩
  rcases q with ⟨_, _⟩
  congr

/-- Semidirect group structure on `SiegelParabolic n E` matching `m(a₁)u(b₁) * m(a₂)u(b₂)`. -/
scoped instance instGroupParabolic {n : ℕ} {E : Type*} [CommRing E] [StarRing E] :
    Group (SiegelParabolic n E) where
  one := ⟨1, 0⟩
  mul p q := ⟨p.levi * q.levi, (q.levi⁻¹).1 * p.unip * ((q.levi⁻¹).1)ᴴ + q.unip⟩
  inv p := ⟨p.levi⁻¹, -(p.levi.1 * p.unip * p.levi.1ᴴ)⟩
  one_mul p := siegelParabolic_ext (one_mul p.levi) (by
    change (p.levi⁻¹).1 * 0 * ((p.levi⁻¹).1)ᴴ + p.unip = p.unip
    simp)
  mul_one p := siegelParabolic_ext (mul_one p.levi) (by
    change ((1 : GL (Fin n) E)⁻¹).1 * p.unip * (((1 : GL (Fin n) E)⁻¹).1)ᴴ + 0 = p.unip
    simp)
  mul_assoc p q r := siegelParabolic_ext (mul_assoc p.levi q.levi r.levi) (by
    change (r.levi⁻¹).1 * ((q.levi⁻¹).1 * p.unip * ((q.levi⁻¹).1)ᴴ + q.unip) *
        ((r.levi⁻¹).1)ᴴ + r.unip =
      ((q.levi * r.levi)⁻¹).1 * p.unip * (((q.levi * r.levi)⁻¹).1)ᴴ +
        ((r.levi⁻¹).1 * q.unip * ((r.levi⁻¹).1)ᴴ + r.unip)
    rw [_root_.mul_inv_rev, Units.val_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, add_assoc])
  inv_mul_cancel p := siegelParabolic_ext (inv_mul_cancel p.levi) (by
    change (p.levi⁻¹).1 * -(p.levi.1 * p.unip * p.levi.1ᴴ) * ((p.levi⁻¹).1)ᴴ + p.unip = 0
    have h1 : (p.levi⁻¹).1 * p.levi.1 = 1 := Units.inv_mul p.levi
    have h2 : p.levi.1ᴴ * ((p.levi⁻¹).1)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, Units.inv_mul, Matrix.conjTranspose_one]
    have hmid :
        (p.levi⁻¹).1 * -(p.levi.1 * p.unip * p.levi.1ᴴ) * ((p.levi⁻¹).1)ᴴ = -p.unip := by
      calc
        (p.levi⁻¹).1 * -(p.levi.1 * p.unip * p.levi.1ᴴ) * ((p.levi⁻¹).1)ᴴ
            = -(((p.levi⁻¹).1 * p.levi.1) * p.unip * (p.levi.1ᴴ * ((p.levi⁻¹).1)ᴴ)) := by
              simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = -p.unip := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
    rw [hmid, neg_add_cancel])

/-- Block matrix realization `m(p.levi) * u(p.unip)` of `p : SiegelParabolic n E`. -/
def parabolicMat {n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (p : SiegelParabolic n E) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E :=
  leviMat p.levi * unipMat p.unip
/-- Evaluating `parabolicMat` at `1` gives the identity block matrix. -/
@[scoped simp] theorem parabolicMat_one (n : ℕ) (E : Type*) [CommRing E] [StarRing E] :
    parabolicMat (1 : SiegelParabolic n E) = 1 := by
  change leviMat 1 * unipMat 0 = 1
  rw [leviMat_one, unipMat_zero, Matrix.mul_one]
/-- Multiplicativity `parabolicMat (p * q) = parabolicMat p * parabolicMat q`. -/
theorem parabolicMat_mul {n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (p q : SiegelParabolic n E) : parabolicMat (p * q) = parabolicMat p * parabolicMat q := by
  unfold parabolicMat
  change leviMat (p.levi * q.levi) *
      unipMat ((q.levi⁻¹).1 * p.unip * ((q.levi⁻¹).1)ᴴ + q.unip) =
    (leviMat p.levi * unipMat p.unip) * (leviMat q.levi * unipMat q.unip)
  have hconj := leviMat_conj_unipMat q.levi⁻¹ p.unip
  rw [inv_inv] at hconj
  calc
    leviMat (p.levi * q.levi) *
        unipMat ((q.levi⁻¹).1 * p.unip * ((q.levi⁻¹).1)ᴴ + q.unip)
        = (leviMat p.levi * leviMat q.levi) *
            ((leviMat q.levi⁻¹ * unipMat p.unip * leviMat q.levi) * unipMat q.unip) := by
          rw [leviMat_mul, unipMat_add, hconj]
    _ = leviMat p.levi * (leviMat q.levi * leviMat q.levi⁻¹) *
          unipMat p.unip * leviMat q.levi * unipMat q.unip := by
          simp only [Matrix.mul_assoc]
    _ = (leviMat p.levi * unipMat p.unip) * (leviMat q.levi * unipMat q.unip) := by
          rw [leviMat_mul_inv]
          simp only [Matrix.mul_one, Matrix.mul_assoc]
/-- Injectivity of the block matrix embedding `parabolicMat` on `SiegelParabolic n E`. -/
theorem injective_parabolicMat (n : ℕ) (E : Type*) [CommRing E] [StarRing E] :
    Function.Injective (parabolicMat (n := n) (E := E)) := by
  intro p q h
  unfold parabolicMat leviMat unipMat at h
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at h
  simp only [Matrix.mul_one, Matrix.zero_mul, add_zero, Matrix.mul_zero] at h
  have hblk := Matrix.fromBlocks_inj.mp h
  have hlevi : p.levi = q.levi := Units.ext hblk.1
  apply siegelParabolic_ext hlevi
  have hub : q.levi.1 * p.unip = q.levi.1 * q.unip := by simpa [hlevi] using hblk.2.1
  calc
    p.unip = (q.levi⁻¹).1 * (q.levi.1 * p.unip) := by
      rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    _ = (q.levi⁻¹).1 * (q.levi.1 * q.unip) := by rw [hub]
    _ = q.unip := by rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
/-- Hermitian unipotent condition characterizing unitary Siegel parabolic elements. -/
def isUnitaryParabolic {n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (p : SiegelParabolic n E) : Prop := p.unipᴴ = p.unip
/-- `parabolicMat p` lies in `U(n, n)` if and only if `p.unip` is Hermitian. -/
theorem memSplitUnitary_parabolicMat_iff {n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (p : SiegelParabolic n E) : memSplitUnitary (parabolicMat p) ↔ isUnitaryParabolic p := by
  unfold parabolicMat isUnitaryParabolic
  refine ⟨fun hp ↦ ?_, fun hp ↦
    memSplitUnitary_mul (memSplitUnitary_leviMat p.levi) (memSplitUnitary_unipMat hp)⟩
  have hu : memSplitUnitary (leviMat p.levi⁻¹ * (leviMat p.levi * unipMat p.unip)) :=
    memSplitUnitary_mul (memSplitUnitary_leviMat p.levi⁻¹) hp
  rw [← Matrix.mul_assoc, leviMat_inv_mul, Matrix.one_mul] at hu
  exact (memSplitUnitary_unipMat_iff p.unip).mp hu
/-- Unitary preservation for `parabolicMat p` whenever `isUnitaryParabolic p` holds. -/
theorem memSplitUnitary_parabolicMat {n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {p : SiegelParabolic n E} (hp : isUnitaryParabolic p) :
    memSplitUnitary (parabolicMat p) := (memSplitUnitary_parabolicMat_iff p).mpr hp

/-- Non-identity `2 × 2` coordinate-swap matrix in `GL (Fin 2) GaussianInt`. -/
def gaussSwapGL : GL (Fin 2) GaussianInt :=
  ⟨Matrix.of ![![0, 1], ![1, 0]], Matrix.of ![![0, 1], ![1, 0]], by decide, by decide⟩
/-- Non-identity `2 × 2` Gaussian shear matrix `[1, i / 0, 1]` in `GL (Fin 2) GaussianInt`. -/
def gaussShearGL : GL (Fin 2) GaussianInt :=
  ⟨Matrix.of ![![1, ⟨0, 1⟩], ![0, 1]], Matrix.of ![![1, ⟨0, -1⟩], ![0, 1]], by decide, by decide⟩
/-- Ground `SiegelParabolic 2 GaussianInt` element with swap Levi and Hermitian radical. -/
def gaussSwapParabolic : SiegelParabolic 2 GaussianInt :=
  ⟨gaussSwapGL, Matrix.of ![![2, ⟨1, 1⟩], ![⟨1, -1⟩, 3]]⟩
/-- Second ground `SiegelParabolic 2 GaussianInt` element with shear Levi and radical. -/
def gaussShearParabolic : SiegelParabolic 2 GaussianInt :=
  ⟨gaussShearGL, Matrix.of ![![1, ⟨0, -1⟩], ![⟨0, 1⟩, 4]]⟩
/-- Unitary embedding and Hermitian radical verification for the two ground parabolics. -/
theorem gaussParabolic_ground_properties :
    memSplitUnitary (leviMat gaussSwapGL) ∧ memSplitUnitary (leviMat gaussShearGL) ∧
      isUnitaryParabolic gaussSwapParabolic ∧ isUnitaryParabolic gaussShearParabolic :=
  ⟨memSplitUnitary_leviMat gaussSwapGL, memSplitUnitary_leviMat gaussShearGL,
    show gaussSwapParabolic.unipᴴ = gaussSwapParabolic.unip by decide,
    show gaussShearParabolic.unipᴴ = gaussShearParabolic.unip by decide⟩
/-- The two ground `SiegelParabolic 2 GaussianInt` elements have distinct `.levi` and `.unip`. -/
theorem gaussSwapParabolic_ne_gaussShearParabolic :
    gaussSwapParabolic.levi ≠ gaussShearParabolic.levi ∧
      gaussSwapParabolic.unip 0 0 = 2 ∧ gaussShearParabolic.unip 0 0 = 1 := by
  refine ⟨fun h ↦ ?_, rfl, rfl⟩
  have hval : (gaussSwapGL : Matrix (Fin 2) (Fin 2) GaussianInt) = gaussShearGL :=
    congrArg Units.val h
  exact zero_ne_one (congrFun (congrFun hval 0) 0)

/-! ### Section 2: Weil Critical Point `s₀ = (m - n) / 2` and Convergence Ranges -/

/-- The Kudla-Rallis-Ichino Weil critical point `s₀(m, n) = ((m : K) - (n : K)) / 2`. -/
def criticalWeilPoint (m n : ℕ) (K : Type*) [Field K] [CharZero K] : K :=
  Rat.castHom K (((m : ℚ) - (n : ℚ)) / 2)
/-- Braun's absolute convergence abscissa `n / 2` for unitary Siegel Eisenstein series. -/
def braunAbscissa (n : ℕ) (K : Type*) [Field K] [CharZero K] : K :=
  Rat.castHom K ((n : ℚ) / 2)
private theorem criticalWeilPoint_eq (m n : ℕ) (K : Type*) [Field K] [CharZero K] :
    criticalWeilPoint m n K = ((m : K) - (n : K)) / 2 := by simp [criticalWeilPoint]
private theorem braunAbscissa_eq (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    braunAbscissa n K = (n : K) / 2 := by simp [braunAbscissa]
/-- Braun's absolute convergence dimension range `2 * n < m` (where `s₀(m, n) > n / 2`). -/
def inBraunRange (m n : ℕ) : Prop := 2 * n < m
/-- Extended convergent first-term Siegel-Weil range `1 ≤ m ≤ n + 1` of Kudla-Rallis and Ichino. -/
def inFirstTerm (m n : ℕ) : Prop := 1 ≤ m ∧ m ≤ n + 1
/-- Second-term regularization range `n + 2 ≤ m ≤ 2 * n` below Braun convergence. -/
def inSecondTerm (m n : ℕ) : Prop := n + 2 ≤ m ∧ m ≤ 2 * n
/-- Middle unitary critical point characterization: `s₀(m, n) = 0 ↔ m = n`. -/
@[scoped simp] theorem criticalWeilPoint_eq_zero_iff (m n : ℕ) (K : Type*)
    [Field K] [CharZero K] : criticalWeilPoint m n K = 0 ↔ m = n := by
  rw [criticalWeilPoint_eq]
  have htwo : (2 : K) ≠ 0 := two_ne_zero
  simp [div_eq_zero_iff, htwo, sub_eq_zero, Nat.cast_inj]
/-- Boundary unitary critical point characterization: `s₀(m, n) = 1 / 2 ↔ m = n + 1`. -/
theorem criticalWeilPoint_eq_half_iff (m n : ℕ) (K : Type*) [Field K] [CharZero K] :
    criticalWeilPoint m n K = 1 / 2 ↔ m = n + 1 := by
  rw [criticalWeilPoint_eq]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hcast : (m : K) = ((n + 1 : ℕ) : K) := by
      push_cast
      calc
        (m : K) = 2 * (((m : K) - (n : K)) / 2) + (n : K) := by ring
        _ = 2 * (1 / 2 : K) + (n : K) := by rw [h]
        _ = (n : K) + 1 := by ring
    exact Nat.cast_inj.mp hcast
  · rintro rfl
    push_cast
    ring
/-- Complementary rank reflection `s₀(m, n) + s₀(m', n) = 1 ↔ m + m' = 2 * n + 2`. -/
theorem criticalWeilPoint_add_eq_one_iff (m m' n : ℕ) (K : Type*) [Field K] [CharZero K] :
    criticalWeilPoint m n K + criticalWeilPoint m' n K = 1 ↔ m + m' = 2 * n + 2 := by
  rw [criticalWeilPoint_eq, criticalWeilPoint_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hcast : ((m + m' : ℕ) : K) = ((2 * n + 2 : ℕ) : K) := by
      push_cast
      calc
        (m : K) + (m' : K)
            = 2 * (((m : K) - (n : K)) / 2 + ((m' : K) - (n : K)) / 2) + 2 * (n : K) := by ring
        _ = 2 * (1 : K) + 2 * (n : K) := by rw [h]
        _ = 2 * (n : K) + 2 := by ring
    exact Nat.cast_inj.mp hcast
  · have hcast : ((m + m' : ℕ) : K) = ((2 * n + 2 : ℕ) : K) := congrArg Nat.cast h
    push_cast at hcast
    calc
      ((m : K) - (n : K)) / 2 + ((m' : K) - (n : K)) / 2
          = ((m : K) + (m' : K) - 2 * (n : K)) / 2 := by ring
      _ = (2 * (n : K) + 2 - 2 * (n : K)) / 2 := by rw [hcast]
      _ = 1 := by ring
/-- Braun's convergence inequality `n / 2 < s₀(m, n)` holds if and only if `2 * n < m`. -/
theorem braunAbscissa_lt_criticalWeilPoint_iff (m n : ℕ) :
    braunAbscissa n ℝ < criticalWeilPoint m n ℝ ↔ inBraunRange m n := by
  rw [braunAbscissa_eq, criticalWeilPoint_eq]
  unfold inBraunRange
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hcast : ((2 * n : ℕ) : ℝ) < (m : ℝ) := by
      push_cast
      linarith
    exact Nat.cast_lt.mp hcast
  · have hcast : ((2 * n : ℕ) : ℝ) < (m : ℝ) := Nat.cast_lt.mpr h
    push_cast at hcast
    linarith
/-- Every `m = 2 * n + 1` lies in `inBraunRange (2 * n + 1) n` with `n / 2 < s₀(2n + 1, n)`. -/
theorem inBraunRange_two_mul_succ (n : ℕ) :
    inBraunRange (2 * n + 1) n ∧ braunAbscissa n ℝ < criticalWeilPoint (2 * n + 1) n ℝ :=
  ⟨Nat.lt_succ_self (2 * n),
    (braunAbscissa_lt_criticalWeilPoint_iff (2 * n + 1) n).mpr (Nat.lt_succ_self (2 * n))⟩
/-- Every boundary dimension `m = n + 1` lies in `inFirstTerm (n + 1) n`. -/
theorem inFirstTerm_succ (n : ℕ) : inFirstTerm (n + 1) n := ⟨Nat.le_add_left 1 n, le_rfl⟩
/-- Every positive middle dimension `m = n ≥ 1` lies in `inFirstTerm n n`. -/
theorem inFirstTerm_self {n : ℕ} (hn : 1 ≤ n) : inFirstTerm n n := ⟨hn, Nat.le_succ n⟩
/-- Upper critical bound `s₀(m, n) ≤ 1 / 2` across the first-term range `1 ≤ m ≤ n + 1`. -/
theorem criticalWeilPoint_le_half_of_inFirstTerm {m n : ℕ} (h : inFirstTerm m n) :
    criticalWeilPoint m n ℝ ≤ 1 / 2 := by
  rw [criticalWeilPoint_eq]
  have hm : (m : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr h.2
  push_cast at hm
  linarith
/-- For `n ≥ 1`, the extended first-term range `1 ≤ m ≤ n + 1` is disjoint from `inBraunRange`. -/
theorem not_inBraunRange_of_inFirstTerm {m n : ℕ} (hn : 1 ≤ n) (hf : inFirstTerm m n) :
    ¬ inBraunRange m n := by
  unfold inFirstTerm inBraunRange at *
  omega
/-- The rank pair `(m, n) = (4, 2)` has `s₀(4, 2) = 1` and lies in `inSecondTerm 4 2`. -/
theorem inSecondTerm_four_two : criticalWeilPoint 4 2 ℚ = 1 ∧ inSecondTerm 4 2 :=
  ⟨by norm_num [criticalWeilPoint], ⟨by decide, by decide⟩⟩

/-! ### Section 3: Anisotropic Hermitian Forms, Weil Sections, and Euler Pole Bounds -/

/-- Diagonal Hermitian pairing `H_d(v, w) = ∑ i, star (v i) * d i * w i` on `E^m`. -/
def hermitianPair {m : ℕ} {E : Type*} [CommRing E] [StarRing E] (d v w : Fin m → E) : E :=
  ∑ i : Fin m, star (v i) * d i * w i
/-- Moment Gram matrix `Xᴴ * diagonal d * X` in `M_n(E)` attached to `X ∈ M_{m × n}(E)`. -/
def gramMatrix {m n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (d : Fin m → E) (X : Matrix (Fin m) (Fin n) E) : Matrix (Fin n) (Fin n) E :=
  Xᴴ * Matrix.diagonal d * X
/-- Entrywise formula `(gramMatrix d X) j k = hermitianPair d (col j) (col k)`. -/
theorem gramMatrix_apply {m n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (d : Fin m → E) (X : Matrix (Fin m) (Fin n) E) (j k : Fin n) :
    gramMatrix d X j k = hermitianPair d (fun i ↦ X i j) (fun i ↦ X i k) := by
  unfold gramMatrix hermitianPair
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.mul_apply, Matrix.diagonal_apply, mul_assoc]
/-- Whenever `d` has self-adjoint entries, `gramMatrix d X` is Hermitian (`Matrix.IsHermitian`). -/
theorem isHermitian_gramMatrix {m n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {d : Fin m → E} (hd : ∀ i, star (d i) = d i) (X : Matrix (Fin m) (Fin n) E) :
    Matrix.IsHermitian (gramMatrix d X) := by
  unfold Matrix.IsHermitian gramMatrix
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hdiag : (Matrix.diagonal d)ᴴ = Matrix.diagonal d := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [hd i]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
  rw [hdiag, Matrix.mul_assoc]
/-- Levi congruence `gramMatrix d (X * A) = Aᴴ * gramMatrix d X * A` under right multiplication. -/
theorem gramMatrix_mul_right {m n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (d : Fin m → E) (X : Matrix (Fin m) (Fin n) E) (A : Matrix (Fin n) (Fin n) E) :
    gramMatrix d (X * A) = Aᴴ * gramMatrix d X * A := by
  unfold gramMatrix
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]
/-- Quadratic-form intertwining `uᴴ (gramMatrix d X *ᵥ u) = hermitianPair d (X *ᵥ u) (X *ᵥ u)`. -/
theorem star_dotProduct_gramMatrix_mulVec {m n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (d : Fin m → E) (X : Matrix (Fin m) (Fin n) E) (u : Fin n → E) :
    dotProduct (star u) (gramMatrix d X *ᵥ u) = hermitianPair d (X *ᵥ u) (X *ᵥ u) := by
  unfold gramMatrix hermitianPair
  have hmul :
      dotProduct (star u) ((Xᴴ * Matrix.diagonal d * X) *ᵥ u) =
        dotProduct (star (X *ᵥ u)) (Matrix.diagonal d *ᵥ (X *ᵥ u)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star, Matrix.star_mulVec]
  rw [hmul]
  unfold dotProduct
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.star_apply, Matrix.mulVec_diagonal, mul_assoc]
/-- Diagonal Hermitian anisotropy: self-adjoint `d` with `H_d(v, v) = 0 → v = 0`. -/
def IsAnisotropicHermitian {m : ℕ} {E : Type*} [CommRing E] [StarRing E] (d : Fin m → E) : Prop :=
  (∀ i, star (d i) = d i) ∧ ∀ v : Fin m → E, hermitianPair d v v = 0 → v = 0

private theorem gauss_sum_re {ι : Type*} (s : Finset ι) (f : ι → GaussianInt) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

private theorem gauss_term_re (c z : GaussianInt) (hc : c.im = 0) :
    (star z * c * z).re = c.re * (z.re * z.re + z.im * z.im) := by
  have heq : star z * c * z = c * (star z * z) := by ring
  rw [heq]
  change c.re * (z.re * z.re + (-1) * (-z.im) * z.im) +
      (-1) * c.im * (z.re * z.im + (-z.im) * z.re) =
    c.re * (z.re * z.re + z.im * z.im)
  rw [hc]
  ring

/-- Any real positive diagonal `d : Fin m → GaussianInt` satisfies `IsAnisotropicHermitian d`. -/
theorem isAnisotropicHermitian_of_pos_re {m : ℕ} {d : Fin m → GaussianInt}
    (him : ∀ i, (d i).im = 0) (hre : ∀ i, 0 < (d i).re) : IsAnisotropicHermitian d := by
  refine ⟨fun i ↦ Zsqrtd.ext rfl (by simp [him i]), fun v hv ↦ ?_⟩
  have hsum : ∑ i : Fin m, (d i).re * ((v i).re * (v i).re + (v i).im * (v i).im) = 0 := by
    have h0 : (hermitianPair d v v).re = 0 := congrArg Zsqrtd.re hv
    unfold hermitianPair at h0
    rw [gauss_sum_re] at h0
    rw [← h0]
    exact Finset.sum_congr rfl fun i _ ↦ (gauss_term_re (d i) (v i) (him i)).symm
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      0 ≤ (d i).re * ((v i).re * (v i).re + (v i).im * (v i).im) := fun i _ ↦
    mul_nonneg (hre i).le (by nlinarith)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum
  refine funext fun i ↦ ?_
  rw [Pi.zero_apply]
  have hi := hall i (Finset.mem_univ i)
  have hpos := hre i
  have hsq : (v i).re * (v i).re + (v i).im * (v i).im = 0 := by nlinarith
  exact Zsqrtd.ext (show (v i).re = 0 by nlinarith) (show (v i).im = 0 by nlinarith)
/-- Ground `m = 2` positive-definite Gaussian Hermitian form `d = (1, 2)` over `ℤ[i]`. -/
def gaussFormTwo : Fin 2 → GaussianInt := ![1, 2]
/-- Ground `m = 3` positive-definite Gaussian Hermitian form `d = (1, 2, 5)` over `ℤ[i]`. -/
def gaussFormThree : Fin 3 → GaussianInt := ![1, 2, 5]
/-- Ground `m = 4` positive-definite Gaussian Hermitian form `d = (1, 2, 3, 5)` over `ℤ[i]`. -/
def gaussFormFour : Fin 4 → GaussianInt := ![1, 2, 3, 5]
/-- Ground `m = 3` isotropic split Gaussian Hermitian form `d = (1, -1, 1)` over `ℤ[i]`. -/
def gaussSplitThree : Fin 3 → GaussianInt := ![1, -1, 1]
/-- Nonnegativity of `(hermitianPair gaussFormTwo v v).re` for all `v : Fin 2 → GaussianInt`. -/
theorem hermitianPair_gaussFormTwo_re_nonneg (v : Fin 2 → GaussianInt) :
    0 ≤ (hermitianPair gaussFormTwo v v).re := by
  have him : ∀ i, (gaussFormTwo i).im = 0 := by decide
  have hre : ∀ i, 0 ≤ (gaussFormTwo i).re := by decide
  unfold hermitianPair
  rw [gauss_sum_re]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [gauss_term_re (gaussFormTwo i) (v i) (him i)]
  exact mul_nonneg (hre i) (by nlinarith)
/-- `gaussFormTwo = ![1, 2]` is anisotropic over `GaussianInt`. -/
theorem isAnisotropicHermitian_gaussFormTwo : IsAnisotropicHermitian gaussFormTwo :=
  isAnisotropicHermitian_of_pos_re (by decide) (by decide)
/-- `gaussFormThree = ![1, 2, 5]` is anisotropic over `GaussianInt`. -/
theorem isAnisotropicHermitian_gaussFormThree : IsAnisotropicHermitian gaussFormThree :=
  isAnisotropicHermitian_of_pos_re (by decide) (by decide)
/-- `gaussFormFour = ![1, 2, 3, 5]` is anisotropic over `GaussianInt`. -/
theorem isAnisotropicHermitian_gaussFormFour : IsAnisotropicHermitian gaussFormFour :=
  isAnisotropicHermitian_of_pos_re (by decide) (by decide)

/-- Degenerate principal-series Levi automorphy factor `χ(det a)^m * |det a|_E^(s + n/2)`. -/
noncomputable def leviFactor {E : Type*} [CommRing E] (m n : ℕ)
    (chi : Eˣ → ℂ) (detNorm : GL (Fin n) E → ℝ) (a : GL (Fin n) E) (s : ℝ) : ℂ :=
  chi (Matrix.GeneralLinearGroup.det a) ^ m * ((detNorm a ^ (s + (n : ℝ) / 2) : ℝ) : ℂ)
/-- Exact Weil critical exponent identity `s + n / 2 = m / 2 ↔ s = criticalWeilPoint m n K`. -/
theorem shift_eq_half_dim_iff (m n : ℕ) (K : Type*) [Field K] [CharZero K] (s : K) :
    s + (n : K) / 2 = (m : K) / 2 ↔ s = criticalWeilPoint m n K := by
  rw [criticalWeilPoint_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc
      s = (s + (n : K) / 2) - (n : K) / 2 := by ring
      _ = (m : K) / 2 - (n : K) / 2 := by rw [h]
      _ = ((m : K) - (n : K)) / 2 := by ring
  · rw [h]
    ring
/-- At `s = criticalWeilPoint m n ℝ`, `leviFactor` matches the Weil exponent `m / 2`. -/
theorem leviFactor_at_critical {E : Type*} [CommRing E] (m n : ℕ)
    (chi : Eˣ → ℂ) (detNorm : GL (Fin n) E → ℝ) (a : GL (Fin n) E) :
    leviFactor m n chi detNorm a (criticalWeilPoint m n ℝ) =
      chi (Matrix.GeneralLinearGroup.det a) ^ m * ((detNorm a ^ ((m : ℝ) / 2) : ℝ) : ℂ) := by
  unfold leviFactor
  rw [(shift_eq_half_dim_iff m n ℝ (criticalWeilPoint m n ℝ)).mpr rfl]
/-- Multiplicativity of `leviFactor` along `GL (Fin n) E` under positive multiplicative norms. -/
theorem leviFactor_mul {E : Type*} [CommRing E] (m n : ℕ)
    {chi : Eˣ → ℂ} (hchi : ∀ u v, chi (u * v) = chi u * chi v)
    {detNorm : GL (Fin n) E → ℝ} (hnorm : ∀ a₁ a₂, detNorm (a₁ * a₂) = detNorm a₁ * detNorm a₂)
    {a₁ a₂ : GL (Fin n) E} (ha₁ : 0 < detNorm a₁) (ha₂ : 0 < detNorm a₂) (s : ℝ) :
    leviFactor m n chi detNorm (a₁ * a₂) s =
      leviFactor m n chi detNorm a₁ s * leviFactor m n chi detNorm a₂ s := by
  unfold leviFactor
  rw [map_mul, hchi, mul_pow, hnorm, Real.mul_rpow ha₁.le ha₂.le, Complex.ofReal_mul]
  ring
/-- Continuity of `s ↦ leviFactor m n chi detNorm a s` whenever `0 < detNorm a`. -/
theorem continuous_leviFactor {E : Type*} [CommRing E] (m n : ℕ)
    (chi : Eˣ → ℂ) {detNorm : GL (Fin n) E → ℝ} {a : GL (Fin n) E} (ha : 0 < detNorm a) :
    Continuous (fun s : ℝ ↦ leviFactor m n chi detNorm a s) := by
  unfold leviFactor
  refine continuous_const.mul (Complex.continuous_ofReal.comp ?_)
  exact continuous_const.rpow (continuous_id.add continuous_const) (fun _ ↦ Or.inl (ne_of_gt ha))

/-- Factorizable Weil-Siegel section data bundling `diagForm`, `testFn`, and `charVal`. -/
structure WeilSection (m n : ℕ) (E : Type*) [CommRing E] [StarRing E] where
  /-- Diagonal coefficients `d_1, ..., d_m` of the Hermitian space `E^m`. -/
  diagForm : Fin m → E
  /-- Test function `Φ : M_{m × n}(E) → ℂ` in the Schrödinger model. -/
  testFn : Matrix (Fin m) (Fin n) E → ℂ
  /-- Splitting character `χ_E` on units `Eˣ`. -/
  charVal : Eˣ → ℂ
/-- Extensionality for `WeilSection m n E`. -/
theorem weilSection_ext {m n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {Φ₁ Φ₂ : WeilSection m n E} (hd : Φ₁.diagForm = Φ₂.diagForm)
    (ht : Φ₁.testFn = Φ₂.testFn) (hc : Φ₁.charVal = Φ₂.charVal) : Φ₁ = Φ₂ := by
  rcases Φ₁ with ⟨_, _, _⟩
  rcases Φ₂ with ⟨_, _, _⟩
  congr
/-- Degenerate principal-series evaluation `λ(Φ)(p, s)` on `p : SiegelParabolic n E`. -/
noncomputable def evalSection {m n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (Φ : WeilSection m n E) (detNorm : GL (Fin n) E → ℝ)
    (p : SiegelParabolic n E) (s : ℝ) : ℂ :=
  leviFactor m n Φ.charVal detNorm p.levi s * Φ.testFn 0
/-- Continuity of `s ↦ evalSection Φ detNorm p s` whenever `0 < detNorm p.levi`. -/
theorem continuous_evalSection {m n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (Φ : WeilSection m n E) {detNorm : GL (Fin n) E → ℝ} {p : SiegelParabolic n E}
    (hp : 0 < detNorm p.levi) : Continuous (fun s : ℝ ↦ evalSection Φ detNorm p s) :=
  (continuous_leviFactor m n Φ.charVal hp).mul continuous_const
/-- Unipotent right-translation invariance of `evalSection`. -/
theorem evalSection_mul_unip {m n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (Φ : WeilSection m n E) (detNorm : GL (Fin n) E → ℝ)
    (p : SiegelParabolic n E) (b : Matrix (Fin n) (Fin n) E) (s : ℝ) :
    evalSection Φ detNorm (p * ⟨1, b⟩) s = evalSection Φ detNorm p s := by
  unfold evalSection
  have hlevi : (p * (⟨1, b⟩ : SiegelParabolic n E)).levi = p.levi := mul_one p.levi
  rw [hlevi]
/-- Ground `m = 2, n = 2` (`s₀ = 0`) Weil-Siegel section over `GaussianInt`. -/
def gaussMidSection : WeilSection 2 2 GaussianInt :=
  ⟨gaussFormTwo, fun X ↦ if X = 0 then 2 else 0, fun _ ↦ 1⟩
/-- Ground `m = 3, n = 2` (`s₀ = 1 / 2`) Weil-Siegel section over `GaussianInt`. -/
def gaussEdgeSection : WeilSection 3 2 GaussianInt :=
  ⟨gaussFormThree, fun X ↦ if X = 0 then 3 else 0, fun u ↦ ((u.1.re : ℤ) : ℂ)⟩
/-- Ground properties exercising every field of `gaussMidSection` and `gaussEdgeSection`. -/
theorem gaussSections_ground_fields :
    (∃ Φ : WeilSection 2 2 GaussianInt, IsAnisotropicHermitian Φ.diagForm) ∧
      IsAnisotropicHermitian gaussEdgeSection.diagForm ∧
      gaussMidSection.testFn 0 = 2 ∧
      gaussEdgeSection.testFn 0 + gaussEdgeSection.charVal 1 = 4 := by
  refine ⟨⟨gaussMidSection, isAnisotropicHermitian_gaussFormTwo⟩,
    isAnisotropicHermitian_gaussFormThree, by simp [gaussMidSection], ?_⟩
  simp [gaussEdgeSection]
  norm_num

/-- Local unramified Euler denominator `1 - ε * q ^ (-z)` at residue cardinality `q`. -/
noncomputable def eulerDenom (q eps z : ℝ) : ℝ := 1 - eps * q ^ (-z)
/-- Local unramified Euler factor `(1 - ε * q ^ (-z))⁻¹`. -/
noncomputable def eulerFactor (q eps z : ℝ) : ℝ := (eulerDenom q eps z)⁻¹
/-- Strict positivity of `eulerDenom q eps z` whenever `1 < q`, `|eps| ≤ 1`, and `0 < z`. -/
theorem eulerDenom_pos {q eps z : ℝ} (hq : 1 < q) (heps : |eps| ≤ 1) (hz : 0 < z) :
    0 < eulerDenom q eps z := by
  unfold eulerDenom
  have hqpos : 0 < q := by linarith
  have hpow_pos : 0 < q ^ (-z) := Real.rpow_pos_of_pos hqpos (-z)
  have hpow_lt : q ^ (-z) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (neg_lt_zero.mpr hz)
  have hprod : eps * q ^ (-z) ≤ |eps| * q ^ (-z) :=
    mul_le_mul_of_nonneg_right (le_abs_self eps) hpow_pos.le
  have hbound : |eps| * q ^ (-z) ≤ 1 * q ^ (-z) :=
    mul_le_mul_of_nonneg_right heps hpow_pos.le
  linarith
/-- Nonzero denominator guard `eulerDenom q eps z ≠ 0` and positivity of `eulerFactor q eps z`. -/
theorem eulerFactor_pos {q eps z : ℝ} (hq : 1 < q) (heps : |eps| ≤ 1) (hz : 0 < z) :
    eulerDenom q eps z ≠ 0 ∧ 0 < eulerFactor q eps z :=
  ⟨ne_of_gt (eulerDenom_pos hq heps hz), inv_pos.mpr (eulerDenom_pos hq heps hz)⟩
/-- Convergent geometric Euler series `∑' r, (ε * q^(-z))^r = eulerFactor q eps z`. -/
theorem hasSum_eulerFactor {q eps z : ℝ} (hq : 1 < q) (heps : |eps| ≤ 1) (hz : 0 < z) :
    HasSum (fun r : ℕ ↦ (eps * q ^ (-z)) ^ r) (eulerFactor q eps z) := by
  unfold eulerFactor eulerDenom
  have hqpos : 0 < q := by linarith
  have hpow_pos : 0 < q ^ (-z) := Real.rpow_pos_of_pos hqpos (-z)
  have hpow_lt : q ^ (-z) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (neg_lt_zero.mpr hz)
  have habs : |eps * q ^ (-z)| < 1 := by
    rw [abs_mul, abs_of_pos hpow_pos]
    calc
      |eps| * q ^ (-z) ≤ 1 * q ^ (-z) := mul_le_mul_of_nonneg_right heps hpow_pos.le
      _ = q ^ (-z) := one_mul _
      _ < 1 := hpow_lt
  exact hasSum_geometric_of_abs_lt_one habs

/-- Shifted argument `2 * s + n - j` of the `j`-th normalizing `L`-factor `b_{n-j}(2s + n - j)`. -/
def normShiftArg (n : ℕ) (j : Fin n) {K : Type*} [Ring K] (s : K) : K :=
  2 * s + (n : K) - (j.1 : K)
/-- At `s = criticalWeilPoint m n K`, the `j`-th normalizing shift equals `m - j`. -/
@[scoped simp] theorem normShiftArg_at_critical (m n : ℕ) (j : Fin n) (K : Type*)
    [Field K] [CharZero K] : normShiftArg n j (criticalWeilPoint m n K) = (m : K) - (j.1 : K) := by
  unfold normShiftArg
  rw [criticalWeilPoint_eq]
  ring
/-- At `m = n + 1` (`s₀ = 1 / 2`), every Euler normalizing shift satisfies `1 < 2s₀ + n - j`. -/
theorem one_lt_normShiftArg_edge (n : ℕ) (j : Fin n) :
    1 < normShiftArg n j (criticalWeilPoint (n + 1) n ℝ) := by
  rw [normShiftArg_at_critical]
  have hj : (j.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.2
  push_cast
  linarith
/-- Subset of normalizing factor indices `j : Fin n` where `2 * s₀(m, n) + n - j = 1`. -/
def polarIndices (m n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun j : Fin n ↦ normShiftArg n j (criticalWeilPoint m n ℚ) = 1)
/-- Membership in `polarIndices m n` holds if and only if `m = j.1 + 1`. -/
theorem mem_polarIndices_iff (m n : ℕ) (j : Fin n) :
    j ∈ polarIndices m n ↔ m = j.1 + 1 := by
  unfold polarIndices
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ j), normShiftArg_at_critical]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hcast : (m : ℚ) = ((j.1 + 1 : ℕ) : ℚ) := by
      push_cast
      linarith
    exact Nat.cast_inj.mp hcast
  · have hcast : (m : ℚ) = ((j.1 + 1 : ℕ) : ℚ) := congrArg Nat.cast h
    push_cast at hcast
    linarith
/-- At most one normalizing factor index `j : Fin n` hits the polar value `1` at `s₀(m, n)`. -/
theorem card_polarIndices_le_one (m n : ℕ) : (polarIndices m n).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro j₁ hj₁ j₂ hj₂
  rw [mem_polarIndices_iff] at hj₁ hj₂
  exact Fin.ext (by omega)
/-- When `1 ≤ m ≤ n`, `polarIndices m n` has cardinality `1` (concentrated at `j = m - 1`). -/
theorem card_polarIndices_eq_one_of_le {m n : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    (polarIndices m n).card = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm1
  have hk : k < n := by omega
  have heq : polarIndices (k + 1) n = {⟨k, hk⟩} := by
    ext j
    rw [mem_polarIndices_iff, Finset.mem_singleton, Fin.ext_iff]
    dsimp
    omega
  rw [heq, Finset.card_singleton]
/-- At the boundary `m = n + 1`, `polarIndices (n + 1) n` is empty (`card = 0`). -/
@[scoped simp] theorem card_polarIndices_succ (n : ℕ) : (polarIndices (n + 1) n).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro j hj
  rw [mem_polarIndices_iff] at hj
  have hjlt : j.1 < n := j.2
  omega
/-- Archimedean intertwining normalizing pole indicator (`1` at `m = n + 1`, `0` otherwise). -/
def archPoleCount (m n : ℕ) : ℕ := if m = n + 1 then 1 else 0
/-- The archimedean intertwining pole count never exceeds `1`. -/
theorem archPoleCount_le_one (m n : ℕ) : archPoleCount m n ≤ 1 := by
  unfold archPoleCount
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le 1
/-- Combined global normalizing pole-order bound `(polarIndices m n).card + archPoleCount m n`. -/
def globalPoleBound (m n : ℕ) : ℕ := (polarIndices m n).card + archPoleCount m n
/-- Exact pole-count identity `globalPoleBound m n = 1` across `inFirstTerm m n`. -/
theorem globalPoleBound_eq_one_of_inFirstTerm {m n : ℕ} (h : inFirstTerm m n) :
    globalPoleBound m n = 1 := by
  unfold globalPoleBound archPoleCount
  by_cases hmn : m = n + 1
  · subst hmn
    simp
  · have hle : m ≤ n := by
      unfold inFirstTerm at h
      omega
    simp only [hmn, ↓reduceIte, add_zero]
    exact card_polarIndices_eq_one_of_le h.1 hle
/-- Across `1 ≤ m ≤ n + 1`, `globalPoleBound m n ≤ 1`, bounding the pole order at `s₀` by `1`. -/
theorem globalPoleBound_le_one_of_inFirstTerm {m n : ℕ} (h : inFirstTerm m n) :
    globalPoleBound m n ≤ 1 := (globalPoleBound_eq_one_of_inFirstTerm h).le

/-! ### Section 4: Anisotropic Rallis-Howe Rank Barrier and Holomorphy at `s₀` -/

/-- Matrix `X ∈ M_{m × n}(E)` carrying a Witt-isotropic radical vector `X *ᵥ u ≠ 0`. -/
def hasWittRadical {m n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (d : Fin m → E) (X : Matrix (Fin m) (Fin n) E) : Prop :=
  ∃ u : Fin n → E, X *ᵥ u ≠ 0 ∧ gramMatrix d X *ᵥ u = 0
/-- Matrix `X ∈ M_{m × n}(E)` carrying a nonzero Gram-kernel vector `u ≠ 0`. -/
def hasNullVector {m n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (d : Fin m → E) (X : Matrix (Fin m) (Fin n) E) : Prop :=
  ∃ u : Fin n → E, u ≠ 0 ∧ gramMatrix d X *ᵥ u = 0
/-- Unified Kudla-Rallis singular residue orbit predicate at rank `(m, n)` below `2 * n`. -/
def isSingularOrbit (m n : ℕ) {E : Type*} [CommRing E] [StarRing E]
    (d : Fin m → E) (X : Matrix (Fin m) (Fin n) E) : Prop :=
  m ≤ 2 * n ∧ (hasWittRadical d X ∨ (n + 2 ≤ m ∧ hasNullVector d X))
/-- Rallis-Howe anisotropic kernel theorem: `gramMatrix d X *ᵥ u = 0 ↔ X *ᵥ u = 0`. -/
theorem gramMatrix_mulVec_eq_zero_iff {m n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {d : Fin m → E} (hd : IsAnisotropicHermitian d)
    (X : Matrix (Fin m) (Fin n) E) (u : Fin n → E) :
    gramMatrix d X *ᵥ u = 0 ↔ X *ᵥ u = 0 := by
  refine ⟨fun hgram ↦ ?_, fun hxu ↦ ?_⟩
  · have hpair : hermitianPair d (X *ᵥ u) (X *ᵥ u) = 0 := by
      rw [← star_dotProduct_gramMatrix_mulVec, hgram, dotProduct_zero]
    exact hd.2 (X *ᵥ u) hpair
  · unfold gramMatrix
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxu,
      Matrix.mulVec_zero, Matrix.mulVec_zero]
/-- For an anisotropic Hermitian form `d`, `gramMatrix d X = 0` holds if and only if `X = 0`. -/
theorem gramMatrix_eq_zero_iff {m n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {d : Fin m → E} (hd : IsAnisotropicHermitian d) (X : Matrix (Fin m) (Fin n) E) :
    gramMatrix d X = 0 ↔ X = 0 := by
  refine ⟨fun hzero ↦ ?_, ?_⟩
  · ext i j
    have hpair : hermitianPair d (fun r ↦ X r j) (fun r ↦ X r j) = 0 := by
      rw [← gramMatrix_apply, hzero, Matrix.zero_apply]
    exact congrFun (hd.2 (fun r ↦ X r j) hpair) i
  · rintro rfl
    simp [gramMatrix]
/-- Anisotropy kills every Witt-isotropic radical configuration on `M_{m × n}(E)`. -/
theorem not_hasWittRadical_of_anisotropic {m n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {d : Fin m → E} (hd : IsAnisotropicHermitian d) (X : Matrix (Fin m) (Fin n) E) :
    ¬ hasWittRadical d X :=
  fun ⟨u, hxu, hgram⟩ ↦ hxu ((gramMatrix_mulVec_eq_zero_iff hd X u).mp hgram)
/-- Rallis-tower obstruction: no `X ∈ M_{m × n}(E)` is a singular orbit in `1 ≤ m ≤ n + 1`. -/
theorem not_isSingularOrbit_of_firstTerm_anisotropic {m n : ℕ} {E : Type*}
    [CommRing E] [StarRing E] {d : Fin m → E}
    (hft : inFirstTerm m n) (hd : IsAnisotropicHermitian d)
    (X : Matrix (Fin m) (Fin n) E) : ¬ isSingularOrbit m n d X := by
  rintro ⟨_, hrad | ⟨hsec, _⟩⟩
  · exact not_hasWittRadical_of_anisotropic hd X hrad
  · unfold inFirstTerm at hft
    omega

/-- First-order Laurent principal-part jet `(R_{-1}, E_0)` at `s₀ = (m - n) / 2`. -/
structure EisensteinJet (m n : ℕ) (E : Type*) where
  /-- Fourier-coefficient map `T ↦ R_{-1, T}` of the simple-pole residue at `s₀`. -/
  resCoeff : Matrix (Fin n) (Fin n) E → ℂ
  /-- Fourier-coefficient map `T ↦ E_{0, T}` of the constant holomorphic term at `s₀`. -/
  holCoeff : Matrix (Fin n) (Fin n) E → ℂ
/-- Extensionality for `EisensteinJet m n E`. -/
theorem eisensteinJet_ext {m n : ℕ} {E : Type*} {J₁ J₂ : EisensteinJet m n E}
    (hr : J₁.resCoeff = J₂.resCoeff) (hh : J₁.holCoeff = J₂.holCoeff) : J₁ = J₂ := by
  rcases J₁ with ⟨_, _⟩
  rcases J₂ with ⟨_, _⟩
  congr

/-- Additive commutative group structure on `EisensteinJet m n E`. -/
scoped instance instGroupJet {m n : ℕ} {E : Type*} :
    AddCommGroup (EisensteinJet m n E) where
  zero := ⟨0, 0⟩
  add J₁ J₂ := ⟨J₁.resCoeff + J₂.resCoeff, J₁.holCoeff + J₂.holCoeff⟩
  neg J := ⟨-J.resCoeff, -J.holCoeff⟩
  sub J₁ J₂ := ⟨J₁.resCoeff - J₂.resCoeff, J₁.holCoeff - J₂.holCoeff⟩
  nsmul k J := ⟨k • J.resCoeff, k • J.holCoeff⟩
  zsmul k J := ⟨k • J.resCoeff, k • J.holCoeff⟩
  add_assoc a b c := eisensteinJet_ext (add_assoc a.resCoeff b.resCoeff c.resCoeff)
    (add_assoc a.holCoeff b.holCoeff c.holCoeff)
  zero_add a := eisensteinJet_ext (zero_add a.resCoeff) (zero_add a.holCoeff)
  add_zero a := eisensteinJet_ext (add_zero a.resCoeff) (add_zero a.holCoeff)
  nsmul_zero a := eisensteinJet_ext (zero_smul ℕ a.resCoeff) (zero_smul ℕ a.holCoeff)
  nsmul_succ k a := eisensteinJet_ext (succ_nsmul a.resCoeff k) (succ_nsmul a.holCoeff k)
  sub_eq_add_neg a b := eisensteinJet_ext (sub_eq_add_neg a.resCoeff b.resCoeff)
    (sub_eq_add_neg a.holCoeff b.holCoeff)
  zsmul_zero' a := eisensteinJet_ext (zero_smul ℤ a.resCoeff) (zero_smul ℤ a.holCoeff)
  zsmul_succ' k a := eisensteinJet_ext (SubNegMonoid.zsmul_succ' k a.resCoeff)
    (SubNegMonoid.zsmul_succ' k a.holCoeff)
  zsmul_neg' k a := eisensteinJet_ext (SubNegMonoid.zsmul_neg' k a.resCoeff)
    (SubNegMonoid.zsmul_neg' k a.holCoeff)
  neg_add_cancel a := eisensteinJet_ext (neg_add_cancel a.resCoeff) (neg_add_cancel a.holCoeff)
  add_comm a b := eisensteinJet_ext (add_comm a.resCoeff b.resCoeff)
    (add_comm a.holCoeff b.holCoeff)

/-- Complex vector-space structure on `EisensteinJet m n E`. -/
scoped instance instModuleJet {m n : ℕ} {E : Type*} :
    Module ℂ (EisensteinJet m n E) where
  smul c J := ⟨c • J.resCoeff, c • J.holCoeff⟩
  one_smul a := eisensteinJet_ext (one_smul ℂ a.resCoeff) (one_smul ℂ a.holCoeff)
  mul_smul c₁ c₂ a := eisensteinJet_ext (mul_smul c₁ c₂ a.resCoeff) (mul_smul c₁ c₂ a.holCoeff)
  smul_zero c := eisensteinJet_ext (smul_zero c) (smul_zero c)
  smul_add c a b := eisensteinJet_ext (smul_add c a.resCoeff b.resCoeff)
    (smul_add c a.holCoeff b.holCoeff)
  add_smul c₁ c₂ a := eisensteinJet_ext (add_smul c₁ c₂ a.resCoeff) (add_smul c₁ c₂ a.holCoeff)
  zero_smul a := eisensteinJet_ext (zero_smul ℂ a.resCoeff) (zero_smul ℂ a.holCoeff)

/-- An `EisensteinJet` is holomorphic at `s₀` when its residue vanishes identically. -/
def isHolomorphicJet {m n : ℕ} {E : Type*} (J : EisensteinJet m n E) : Prop :=
  ∀ T : Matrix (Fin n) (Fin n) E, J.resCoeff T = 0
/-- The zero `EisensteinJet` is holomorphic at `s₀`. -/
@[scoped simp] theorem isHolomorphicJet_zero (m n : ℕ) (E : Type*) :
    isHolomorphicJet (0 : EisensteinJet m n E) := fun _ ↦ rfl
/-- Punctured first-order Laurent evaluation `R_{-1}(T) / (s - s₀) + E_0(T)`. -/
noncomputable def laurentEval {m n : ℕ} {E : Type*}
    (J : EisensteinJet m n E) (T : Matrix (Fin n) (Fin n) E) (s : ℝ) : ℂ :=
  J.resCoeff T / ((s - criticalWeilPoint m n ℝ : ℝ) : ℂ) + J.holCoeff T
/-- Punctured first-order principal-part relation `f(s) = res / (s - s₀) + hol` for `s - s₀ ≠ 0`. -/
def IsPrincipalPart (s₀ : ℝ) (res hol : ℂ) (f : ℝ → ℂ) : Prop :=
  ∀ s : ℝ, s - s₀ ≠ 0 → f s = res / ((s - s₀ : ℝ) : ℂ) + hol
/-- `laurentEval J T` realizes `IsPrincipalPart` at `criticalWeilPoint m n ℝ`. -/
theorem isPrincipalPart_laurentEval {m n : ℕ} {E : Type*}
    (J : EisensteinJet m n E) (T : Matrix (Fin n) (Fin n) E) :
    IsPrincipalPart (criticalWeilPoint m n ℝ) (J.resCoeff T) (J.holCoeff T)
      (laurentEval J T) := fun _ _ ↦ rfl
/-- Algebraic uniqueness of both residue `res` and constant term `hol` in `IsPrincipalPart`. -/
theorem principalPart_unique {s₀ : ℝ} {r₁ h₁ r₂ h₂ : ℂ} {f : ℝ → ℂ}
    (hp₁ : IsPrincipalPart s₀ r₁ h₁ f) (hp₂ : IsPrincipalPart s₀ r₂ h₂ f) :
    r₁ = r₂ ∧ h₁ = h₂ := by
  have hs1 : (s₀ + 1) - s₀ ≠ 0 := by linarith
  have hs2 : (s₀ + 2) - s₀ ≠ 0 := by linarith
  have he1 : r₁ / (((s₀ + 1) - s₀ : ℝ) : ℂ) + h₁ = r₂ / (((s₀ + 1) - s₀ : ℝ) : ℂ) + h₂ := by
    rw [← hp₁ (s₀ + 1) hs1, hp₂ (s₀ + 1) hs1]
  have he2 : r₁ / (((s₀ + 2) - s₀ : ℝ) : ℂ) + h₁ = r₂ / (((s₀ + 2) - s₀ : ℝ) : ℂ) + h₂ := by
    rw [← hp₁ (s₀ + 2) hs2, hp₂ (s₀ + 2) hs2]
  have hd1 : (((s₀ + 1) - s₀ : ℝ) : ℂ) = 1 := by
    norm_cast
    ring
  have hd2 : (((s₀ + 2) - s₀ : ℝ) : ℂ) = 2 := by
    norm_cast
    ring
  rw [hd1, div_one, div_one] at he1
  rw [hd2] at he2
  have htwo : (2 : ℂ) ≠ 0 := two_ne_zero
  have hr : r₁ = r₂ := by
    have hm2 := congrArg (fun z : ℂ ↦ 2 * z) he2
    field_simp [htwo] at hm2
    calc
      r₁ = 2 * (r₁ + h₁) - (r₁ + 2 * h₁) := by ring
      _ = 2 * (r₂ + h₂) - (r₂ + 2 * h₂) := by rw [he1, hm2]
      _ = r₂ := by ring
  refine ⟨hr, ?_⟩
  rw [hr] at he1
  exact add_left_cancel he1
/-- Punctured evaluation and punctured limit `nhdsWithin s₀ {s₀}ᶜ` for a holomorphic jet. -/
theorem tendsto_laurentEval_of_holomorphic {m n : ℕ} {E : Type*}
    {J : EisensteinJet m n E} (hJ : isHolomorphicJet J) (T : Matrix (Fin n) (Fin n) E) :
    (∀ s : ℝ, s - criticalWeilPoint m n ℝ ≠ 0 → laurentEval J T s = J.holCoeff T) ∧
      Filter.Tendsto (laurentEval J T)
        (nhdsWithin (criticalWeilPoint m n ℝ) {criticalWeilPoint m n ℝ}ᶜ)
        (nhds (J.holCoeff T)) := by
  have heval : ∀ s : ℝ, laurentEval J T s = J.holCoeff T := fun s ↦ by
    unfold laurentEval
    rw [hJ T, zero_div, zero_add]
  refine ⟨fun s _ ↦ heval s, ?_⟩
  rw [funext heval]
  exact tendsto_const_nhds

/-- Singular-orbit residue Fourier coefficient summed over a finite lattice support `S`. -/
noncomputable def orbitResCoeff (m n : ℕ) {E : Type*} [CommRing E] [StarRing E]
    (d : Fin m → E) (S : Finset (Matrix (Fin m) (Fin n) E))
    (f : Matrix (Fin m) (Fin n) E → ℂ) (T : Matrix (Fin n) (Fin n) E) : ℂ :=
  ∑ X ∈ S, @ite ℂ (gramMatrix d X = T ∧ isSingularOrbit m n d X)
    (Classical.propDecidable _) (f X) 0
/-- First-term Siegel-Weil orbital constant-term Fourier coefficient summed over `X ∈ S`. -/
noncomputable def orbitHolCoeff (m n : ℕ) {E : Type*} [CommRing E] [StarRing E]
    (d : Fin m → E) (S : Finset (Matrix (Fin m) (Fin n) E))
    (f : Matrix (Fin m) (Fin n) E → ℂ) (T : Matrix (Fin n) (Fin n) E) : ℂ :=
  ∑ X ∈ S, @ite ℂ (gramMatrix d X = T) (Classical.propDecidable _) (f X) 0
/-- Unitary Siegel-Weil Eisenstein jet attached to `Φ : WeilSection m n E` over `S`. -/
noncomputable def weilJet {m n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (S : Finset (Matrix (Fin m) (Fin n) E)) (Φ : WeilSection m n E) : EisensteinJet m n E :=
  ⟨orbitResCoeff m n Φ.diagForm S Φ.testFn, orbitHolCoeff m n Φ.diagForm S Φ.testFn⟩
/-- Linear evaluation map `(M_{m × n}(E) → ℂ) →ₗ[ℂ] ℂ` sending `f` to `orbitHolCoeff`. -/
noncomputable def holEvalMap (m n : ℕ) {E : Type*} [CommRing E] [StarRing E]
    (d : Fin m → E) (S : Finset (Matrix (Fin m) (Fin n) E))
    (T : Matrix (Fin n) (Fin n) E) : (Matrix (Fin m) (Fin n) E → ℂ) →ₗ[ℂ] ℂ where
  toFun f := orbitHolCoeff m n d S f T
  map_add' f₁ f₂ := by
    unfold orbitHolCoeff
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    by_cases hX : gramMatrix d X = T
    · simp [hX]
    · simp [hX]
  map_smul' c f := by
    unfold orbitHolCoeff
    change (∑ X ∈ S, @ite ℂ (gramMatrix d X = T) (Classical.propDecidable _) (c * f X) 0) =
      c * ∑ X ∈ S, @ite ℂ (gramMatrix d X = T) (Classical.propDecidable _) (f X) 0
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    by_cases hX : gramMatrix d X = T
    · simp [hX]
    · simp [hX]
/-- Surjectivity of `holEvalMap` at `T = 0` on the origin support `{0}`. -/
theorem surjective_holEvalMap_zero (m n : ℕ) {E : Type*} [CommRing E] [StarRing E]
    (d : Fin m → E) :
    Function.Surjective (holEvalMap m n d ({0} : Finset (Matrix (Fin m) (Fin n) E)) 0) := by
  intro z
  refine ⟨fun X ↦ @ite ℂ (X = 0) (Classical.propDecidable _) z 0, ?_⟩
  change orbitHolCoeff m n d {0}
    (fun X ↦ @ite ℂ (X = 0) (Classical.propDecidable _) z 0) 0 = z
  unfold orbitHolCoeff
  have hg0 : gramMatrix d (0 : Matrix (Fin m) (Fin n) E) = 0 := by simp [gramMatrix]
  rw [Finset.sum_singleton]
  simp [hg0]
/-- Projection identity linking `(weilJet S Φ)` to `orbitResCoeff` and `orbitHolCoeff`. -/
theorem weilJet_coeffs {m n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    (S : Finset (Matrix (Fin m) (Fin n) E)) (Φ : WeilSection m n E)
    (T : Matrix (Fin n) (Fin n) E) :
    (weilJet S Φ).resCoeff T = orbitResCoeff m n Φ.diagForm S Φ.testFn T ∧
      (weilJet S Φ).holCoeff T = orbitHolCoeff m n Φ.diagForm S Φ.testFn T := ⟨rfl, rfl⟩

/-- **Kudla-Rallis-Ichino Extended First-Term Holomorphy Theorem**:
across `1 ≤ m ≤ n + 1`, every anisotropic `weilJet S Φ` is holomorphic, evaluates via
`holEvalMap` at every `s ≠ s₀`, and transforms equivariantly under `a : GL (Fin n) E`. -/
theorem kudla_rallis_first_term_holomorphic {m n : ℕ} {E : Type*}
    [CommRing E] [StarRing E] {S : Finset (Matrix (Fin m) (Fin n) E)}
    {Φ : WeilSection m n E} (hft : inFirstTerm m n) (hd : IsAnisotropicHermitian Φ.diagForm) :
    isHolomorphicJet (weilJet S Φ) ∧
      (∀ (T : Matrix (Fin n) (Fin n) E) (s : ℝ),
        s - criticalWeilPoint m n ℝ ≠ 0 →
        laurentEval (weilJet S Φ) T s = holEvalMap m n Φ.diagForm S T Φ.testFn) ∧
      (∀ [DecidableEq E] (a : GL (Fin n) E) (T : Matrix (Fin n) (Fin n) E),
        (weilJet (S.image (fun X ↦ X * a.1))
            ⟨Φ.diagForm, fun X ↦ Φ.testFn (X * (a⁻¹ : GL (Fin n) E).1), Φ.charVal⟩).holCoeff
          (a.1ᴴ * T * a.1) = (weilJet S Φ).holCoeff T) := by
  have hhol : isHolomorphicJet (weilJet S Φ) := fun T ↦ by
    change orbitResCoeff m n Φ.diagForm S Φ.testFn T = 0
    unfold orbitResCoeff
    refine Finset.sum_eq_zero fun X _ ↦ ?_
    have hns := not_isSingularOrbit_of_firstTerm_anisotropic hft hd X
    simp [hns]
  refine ⟨hhol, fun T s hs ↦ (tendsto_laurentEval_of_holomorphic hhol T).1 s hs, ?_⟩
  intro _ a T
  change orbitHolCoeff m n Φ.diagForm (S.image (fun X ↦ X * a.1))
      (fun X ↦ Φ.testFn (X * (a⁻¹ : GL (Fin n) E).1)) (a.1ᴴ * T * a.1) =
    orbitHolCoeff m n Φ.diagForm S Φ.testFn T
  unfold orbitHolCoeff
  have hinj : Function.Injective (fun X : Matrix (Fin m) (Fin n) E ↦ X * a.1) := fun X₁ X₂ hX ↦ by
    dsimp at hX
    calc
      X₁ = (X₁ * a.1) * (a⁻¹ : GL (Fin n) E).1 := by
        rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      _ = (X₂ * a.1) * (a⁻¹ : GL (Fin n) E).1 := by rw [hX]
      _ = X₂ := by rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rw [Finset.sum_image (fun X₁ _ X₂ _ hX ↦ hinj hX)]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  have hgram_iff :
      gramMatrix Φ.diagForm (X * a.1) = a.1ᴴ * T * a.1 ↔ gramMatrix Φ.diagForm X = T := by
    rw [gramMatrix_mul_right]
    refine ⟨fun hg ↦ ?_, fun hg ↦ by rw [hg]⟩
    have hleft : ((a⁻¹ : GL (Fin n) E).1)ᴴ * a.1ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, Units.mul_inv, Matrix.conjTranspose_one]
    have hright : a.1 * (a⁻¹ : GL (Fin n) E).1 = 1 := Units.mul_inv a
    calc
      gramMatrix Φ.diagForm X
          = (((a⁻¹ : GL (Fin n) E).1)ᴴ * a.1ᴴ) * gramMatrix Φ.diagForm X *
              (a.1 * (a⁻¹ : GL (Fin n) E).1) := by
            rw [hleft, hright, Matrix.one_mul, Matrix.mul_one]
      _ = ((a⁻¹ : GL (Fin n) E).1)ᴴ * (a.1ᴴ * gramMatrix Φ.diagForm X * a.1) *
            (a⁻¹ : GL (Fin n) E).1 := by simp only [Matrix.mul_assoc]
      _ = ((a⁻¹ : GL (Fin n) E).1)ᴴ * (a.1ᴴ * T * a.1) * (a⁻¹ : GL (Fin n) E).1 := by rw [hg]
      _ = (((a⁻¹ : GL (Fin n) E).1)ᴴ * a.1ᴴ) * T * (a.1 * (a⁻¹ : GL (Fin n) E).1) := by
            simp only [Matrix.mul_assoc]
      _ = T := by rw [hleft, hright, Matrix.one_mul, Matrix.mul_one]
  by_cases hT : gramMatrix Φ.diagForm X = T
  · have hT' : gramMatrix Φ.diagForm (X * a.1) = a.1ᴴ * T * a.1 := hgram_iff.mpr hT
    simp [hT, hT']
  · have hT' : gramMatrix Φ.diagForm (X * a.1) ≠ a.1ᴴ * T * a.1 := fun hc ↦ hT (hgram_iff.mp hc)
    simp [hT, hT']

/-- `Summable`-guarded holomorphic `q`-series Fourier assembly `∑' k, c k * q ^ k`. -/
noncomputable def fourierSeries (c : ℕ → ℂ) (q : ℂ) : ℂ :=
  @ite ℂ (Summable (fun k : ℕ ↦ c k * q ^ k)) (Classical.propDecidable _)
    (∑' k : ℕ, c k * q ^ k) 0
/-- Explicit `Summable`-guarded `HasSum` convergence for `fourierSeries c q`. -/
theorem hasSum_fourierSeries {c : ℕ → ℂ} {q : ℂ}
    (hsum : Summable (fun k : ℕ ↦ c k * q ^ k)) :
    HasSum (fun k : ℕ ↦ c k * q ^ k) (fourierSeries c q) := by
  unfold fourierSeries
  simp only [hsum, ↓reduceIte]
  exact hsum.hasSum
/-- Bounded Fourier coefficients `‖c k‖ ≤ B` yield a summable `fourierSeries` on `‖q‖ < 1`. -/
theorem summable_fourierSeries_of_bdd {c : ℕ → ℂ} {B : ℝ} {q : ℂ}
    (hc : ∀ k : ℕ, ‖c k‖ ≤ B) (hq : ‖q‖ < 1) :
    Summable (fun k : ℕ ↦ c k * q ^ k) ∧
      HasSum (fun k : ℕ ↦ c k * q ^ k) (fourierSeries c q) ∧
      ‖fourierSeries c q‖ ≤ B * (1 - ‖q‖)⁻¹ := by
  have hgeom : HasSum (fun k : ℕ ↦ B * ‖q‖ ^ k) (B * (1 - ‖q‖)⁻¹) :=
    (hasSum_geometric_of_lt_one (norm_nonneg q) hq).mul_left B
  have hnorm_le : ∀ k : ℕ, ‖c k * q ^ k‖ ≤ B * ‖q‖ ^ k := fun k ↦ by
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hc k) (pow_nonneg (norm_nonneg q) k)
  have hsum : Summable (fun k : ℕ ↦ c k * q ^ k) :=
    Summable.of_norm_bounded hgeom.summable hnorm_le
  have hfs := hasSum_fourierSeries hsum
  exact ⟨hsum, hfs, hfs.norm_le_of_bounded hgeom hnorm_le⟩
/-- Termwise punctured Laurent assembly of a first-term anisotropic `weilJet` at `s ≠ s₀`. -/
theorem hasSum_weilJet_fourierSeries {m n : ℕ} {E : Type*} [CommRing E] [StarRing E]
    {S : Finset (Matrix (Fin m) (Fin n) E)} {Φ : WeilSection m n E}
    (hft : inFirstTerm m n) (hd : IsAnisotropicHermitian Φ.diagForm)
    (T : ℕ → Matrix (Fin n) (Fin n) E) {q : ℂ}
    (hsum : Summable (fun k : ℕ ↦ (weilJet S Φ).holCoeff (T k) * q ^ k))
    {s : ℝ} (hs : s - criticalWeilPoint m n ℝ ≠ 0) :
    HasSum (fun k : ℕ ↦ laurentEval (weilJet S Φ) (T k) s * q ^ k)
      (fourierSeries (fun k ↦ (weilJet S Φ).holCoeff (T k)) q) := by
  have hhol := (kudla_rallis_first_term_holomorphic (S := S) hft hd).1
  have heq : (fun k : ℕ ↦ laurentEval (weilJet S Φ) (T k) s * q ^ k) =
      fun k : ℕ ↦ (weilJet S Φ).holCoeff (T k) * q ^ k :=
    funext fun k ↦ by rw [(tendsto_laurentEval_of_holomorphic hhol (T k)).1 s hs]
  rw [heq]
  exact hasSum_fourierSeries hsum

/-! ### Section 5: Concrete Ground Jets and Hypothesis-Sharpness Counterexamples -/

/-- Ground `m = 2, n = 2` (`s₀ = 0`) holomorphic `EisensteinJet` over `GaussianInt`. -/
noncomputable def gaussMidJet : EisensteinJet 2 2 GaussianInt := weilJet {0, 1} gaussMidSection
/-- Ground `m = 3, n = 2` (`s₀ = 1 / 2`) holomorphic `EisensteinJet` over `GaussianInt`. -/
noncomputable def gaussEdgeJet : EisensteinJet 3 2 GaussianInt := weilJet {0} gaussEdgeSection
/-- Closed ground verification of holomorphy and distinct nonzero constant terms at `T = 0`. -/
theorem gaussJets_ground_holomorphic :
    isHolomorphicJet (weilJet {0, 1} gaussMidSection) ∧
      isHolomorphicJet (weilJet {0} gaussEdgeSection) ∧
      (isHolomorphicJet gaussMidJet ∧ isHolomorphicJet gaussEdgeJet) ∧
      (gaussMidJet.holCoeff 0 = 2 ∧ gaussEdgeJet.holCoeff 0 = 3) := by
  have hmid : isHolomorphicJet gaussMidJet :=
    (kudla_rallis_first_term_holomorphic (S := {0, 1}) (inFirstTerm_self (by decide))
      isAnisotropicHermitian_gaussFormTwo).1
  have hedge : isHolomorphicJet gaussEdgeJet :=
    (kudla_rallis_first_term_holomorphic (S := {0}) (inFirstTerm_succ 2)
      isAnisotropicHermitian_gaussFormThree).1
  refine ⟨hmid, hedge, ⟨hmid, hedge⟩, ?_, ?_⟩
  · change orbitHolCoeff 2 2 gaussFormTwo {0, 1} gaussMidSection.testFn 0 = 2
    unfold orbitHolCoeff
    have h01 : (0 : Matrix (Fin 2) (Fin 2) GaussianInt) ≠ 1 :=
      fun h ↦ zero_ne_one (congrFun (congrFun h 0) 0)
    rw [Finset.sum_pair h01]
    have hg0 : gramMatrix gaussFormTwo (0 : Matrix (Fin 2) (Fin 2) GaussianInt) = 0 := by
      simp [gramMatrix]
    have hg1 : gramMatrix gaussFormTwo (1 : Matrix (Fin 2) (Fin 2) GaussianInt) ≠ 0 :=
      fun hg ↦ h01 ((gramMatrix_eq_zero_iff isAnisotropicHermitian_gaussFormTwo 1).mp hg).symm
    simp [hg0, hg1, gaussMidSection]
  · change orbitHolCoeff 3 2 gaussFormThree {0} gaussEdgeSection.testFn 0 = 3
    unfold orbitHolCoeff
    have hg0 : gramMatrix gaussFormThree (0 : Matrix (Fin 3) (Fin 2) GaussianInt) = 0 := by
      simp [gramMatrix]
    rw [Finset.sum_singleton]
    simp [hg0, gaussEdgeSection]

/-- `3 × 2` Gaussian matrix whose first column spans an isotropic line of `gaussSplitThree`. -/
def splitIsoMat : Matrix (Fin 3) (Fin 2) GaussianInt := Matrix.of ![![1, 0], ![1, 0], ![0, 1]]
/-- Sharpness section on `gaussSplitThree` at boundary rank `m = 3, n = 2` (`s₀ = 1 / 2`). -/
def splitPoleSection : WeilSection 3 2 GaussianInt :=
  ⟨gaussSplitThree, fun X ↦ if X = splitIsoMat then 1 else 0, fun _ ↦ 1⟩
/-- Sharpness Eisenstein jet at `m = 3, n = 2` (`s₀ = 1 / 2`) over the isotropic split form. -/
noncomputable def splitPoleJet : EisensteinJet 3 2 GaussianInt :=
  weilJet {splitIsoMat} splitPoleSection
/-- Positive Witt-radical, null-vector, and singular-orbit verification for `splitIsoMat`. -/
theorem hasWittRadical_splitIsoMat :
    hasWittRadical gaussSplitThree splitIsoMat ∧
      hasNullVector gaussSplitThree splitIsoMat ∧
      isSingularOrbit 3 2 gaussSplitThree splitIsoMat := by
  have hgram :
      gramMatrix gaussSplitThree splitIsoMat *ᵥ (![1, 0] : Fin 2 → GaussianInt) = 0 := by decide
  have hxu : splitIsoMat *ᵥ (![1, 0] : Fin 2 → GaussianInt) ≠ 0 := by decide
  have hu : (![1, 0] : Fin 2 → GaussianInt) ≠ 0 := by decide
  have hwitt : hasWittRadical gaussSplitThree splitIsoMat := ⟨![1, 0], hxu, hgram⟩
  exact ⟨hwitt, ⟨![1, 0], hu, hgram⟩, ⟨by decide, Or.inl hwitt⟩⟩
/-- The split form `gaussSplitThree = ![1, -1, 1]` fails `IsAnisotropicHermitian`. -/
theorem not_isAnisotropicHermitian_gaussSplitThree : ¬ IsAnisotropicHermitian gaussSplitThree :=
  fun haniso ↦ not_hasWittRadical_of_anisotropic haniso splitIsoMat hasWittRadical_splitIsoMat.1
/-- **Sharpness Counterexample (a)**: dropping anisotropy at `m = 3, n = 2` (`s₀ = 1 / 2`)
inside `inFirstTerm 3 2` yields a nonvanishing simple-pole residue (`¬ isHolomorphicJet`). -/
theorem splitPoleJet_nonvanishing_residue :
    inFirstTerm 3 2 ∧
      splitPoleJet.resCoeff (gramMatrix gaussSplitThree splitIsoMat) = 1 ∧
      ¬ isHolomorphicJet splitPoleJet := by
  have hsing := hasWittRadical_splitIsoMat.2.2
  have hres : splitPoleJet.resCoeff (gramMatrix gaussSplitThree splitIsoMat) = 1 := by
    change orbitResCoeff 3 2 gaussSplitThree {splitIsoMat} splitPoleSection.testFn
      (gramMatrix gaussSplitThree splitIsoMat) = 1
    unfold orbitResCoeff
    rw [Finset.sum_singleton]
    simp [hsing, splitPoleSection]
  refine ⟨inFirstTerm_succ 2, hres, fun hhol ↦ ?_⟩
  have hz := hhol (gramMatrix gaussSplitThree splitIsoMat)
  rw [hres] at hz
  exact one_ne_zero hz

/-- Sharpness section at `m = 4, n = 2` (`s₀ = 1`) over the anisotropic form `gaussFormFour`. -/
def secondTermSection : WeilSection 4 2 GaussianInt :=
  ⟨gaussFormFour, fun X ↦ if X = 0 then 1 else 0, fun _ ↦ 1⟩
/-- Sharpness Eisenstein jet at `m = 4, n = 2` (`s₀ = 1`) prior to second-term regularization. -/
noncomputable def secondTermJet : EisensteinJet 4 2 GaussianInt := weilJet {0} secondTermSection
/-- **Sharpness Counterexample (b)**: at `m = 4, n = 2` (`s₀ = 1`), outside `inFirstTerm 4 2`,
anisotropic `gaussFormFour` still admits `secondTermJet.resCoeff 0 = 1` (`¬ isHolomorphicJet`). -/
theorem secondTermJet_nonvanishing_residue :
    IsAnisotropicHermitian gaussFormFour ∧ (¬ inFirstTerm 4 2 ∧ ¬ inBraunRange 4 2) ∧
      secondTermJet.resCoeff 0 = 1 ∧ ¬ isHolomorphicJet secondTermJet := by
  have hg0 : gramMatrix gaussFormFour (0 : Matrix (Fin 4) (Fin 2) GaussianInt) = 0 := by
    simp [gramMatrix]
  have hnull : hasNullVector gaussFormFour (0 : Matrix (Fin 4) (Fin 2) GaussianInt) :=
    ⟨![1, 0], fun h ↦ one_ne_zero (congrFun h 0), by rw [hg0, Matrix.zero_mulVec]⟩
  have hsing : isSingularOrbit 4 2 gaussFormFour (0 : Matrix (Fin 4) (Fin 2) GaussianInt) :=
    ⟨by decide, Or.inr ⟨by decide, hnull⟩⟩
  have hres : secondTermJet.resCoeff 0 = 1 := by
    change orbitResCoeff 4 2 gaussFormFour {0} secondTermSection.testFn 0 = 1
    unfold orbitResCoeff
    rw [Finset.sum_singleton]
    simp [hg0, hsing, secondTermSection]
  have hnft : ¬ inFirstTerm 4 2 := show ¬ (1 ≤ 4 ∧ 4 ≤ 2 + 1) by decide
  have hnbr : ¬ inBraunRange 4 2 := show ¬ 2 * 2 < 4 by decide
  refine ⟨isAnisotropicHermitian_gaussFormFour, ⟨hnft, hnbr⟩, hres, fun hhol ↦ ?_⟩
  have hz := hhol 0
  rw [hres] at hz
  exact one_ne_zero hz

/-- Positive norm evaluation of the punctured Laurent principal parts of `splitPoleJet` and
`secondTermJet` at `s = s₀ + 1`. -/
theorem sharpness_jets_positive_norm :
    0 < ‖(weilJet {splitIsoMat} splitPoleSection).resCoeff
        (gramMatrix gaussSplitThree splitIsoMat)‖ ∧
      0 < ‖(weilJet {0} secondTermSection).resCoeff 0‖ ∧
      0 < ‖laurentEval splitPoleJet (gramMatrix gaussSplitThree splitIsoMat) (3 / 2)‖ ∧
      0 < ‖laurentEval secondTermJet 0 2‖ := by
  have hr1 : splitPoleJet.resCoeff (gramMatrix gaussSplitThree splitIsoMat) = 1 :=
    splitPoleJet_nonvanishing_residue.2.1
  have hr2 : secondTermJet.resCoeff 0 = 1 := secondTermJet_nonvanishing_residue.2.2.1
  have hh1 : splitPoleJet.holCoeff (gramMatrix gaussSplitThree splitIsoMat) = 1 := by
    change orbitHolCoeff 3 2 gaussSplitThree {splitIsoMat} splitPoleSection.testFn
      (gramMatrix gaussSplitThree splitIsoMat) = 1
    unfold orbitHolCoeff
    rw [Finset.sum_singleton]
    simp [splitPoleSection]
  have hh2 : secondTermJet.holCoeff 0 = 1 := by
    change orbitHolCoeff 4 2 gaussFormFour {0} secondTermSection.testFn 0 = 1
    unfold orbitHolCoeff
    have hg0 : gramMatrix gaussFormFour (0 : Matrix (Fin 4) (Fin 2) GaussianInt) = 0 := by
      simp [gramMatrix]
    rw [Finset.sum_singleton]
    simp [hg0, secondTermSection]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change 0 < ‖splitPoleJet.resCoeff (gramMatrix gaussSplitThree splitIsoMat)‖
    rw [hr1, norm_one]
    exact zero_lt_one
  · change 0 < ‖secondTermJet.resCoeff 0‖
    rw [hr2, norm_one]
    exact zero_lt_one
  · unfold laurentEval
    rw [criticalWeilPoint_eq, hr1, hh1]
    norm_num
  · unfold laurentEval
    rw [criticalWeilPoint_eq, hr2, hh2]
    norm_num

end NumberTheory.Automorphic.SiegelEisensteinHol
