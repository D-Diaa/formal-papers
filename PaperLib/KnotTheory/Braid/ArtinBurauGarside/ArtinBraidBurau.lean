module

public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import TauCeti.KnotTheory.Burau.Reduced.Basic

import PaperLib.GroupTheory.Braid.ArtinRepresentation
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Int.NatAbs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.GroupTheory.FreeGroup.Center
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.GroupTheory.FreeGroup.Centralizer
import TauCeti.GroupTheory.SpecificGroups.Braid.Basic

/-!
# Artin Braid Presentations, Burau Representations, `B₃` Faithfulness, and Garside Twists

Paper-independent API for Artin braid group presentations, unreduced and reduced Burau
Laurent-polynomial representations, Squier's sesquilinear Hermitian form invariance, pure-integer
ping-pong faithfulness on `B₃`, and the Garside half-twist `Δₙ`, full twist `Δₙ²`, and center
characterization `Z(Bₙ) = ⟨Δₙ²⟩` (`n ≥ 3`), all proved under standard Lean axioms.
-/

public section

namespace KnotTheory.BraidSeifertHomfly

open TauCeti TauCeti.BraidGroup TauCeti.KnotTheory LaurentPolynomial
open Multiplicative (ofAdd toAdd)
open scoped Matrix

/-! ### 1. Artin Braid Presentation, Universal Property, and Writhe -/

section ArtinPresentation
variable {G : Type*} [Group G]
/-- Far-commutativity and adjacent Yang–Baxter braid relations on `Fin (n - 1) → G`. -/
def artinBraidRel (n : ℕ) (f : Fin (n - 1) → G) : Prop :=
  (∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → f i * f j = f j * f i) ∧
  (∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i → f i * f j * f i = f j * f i * f j)
/-- Definitional unfolding of `artinBraidRel`. -/
theorem artinBraidRel_def (n : ℕ) (f : Fin (n - 1) → G) : artinBraidRel n f =
    ((∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → f i * f j = f j * f i) ∧
    (∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
      f i * f j * f i = f j * f i * f j)) := by rfl
/-- Logical equivalence unfolding `artinBraidRel`. -/
theorem artinBraidRel_iff (n : ℕ) (f : Fin (n - 1) → G) : artinBraidRel n f ↔
    (∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → f i * f j = f j * f i) ∧
    (∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
      f i * f j * f i = f j * f i * f j) := by rfl
/-- Far-commutativity component of `artinBraidRel`. -/
theorem artinBraidRel.farComm {n : ℕ} {f : Fin (n - 1) → G} (hf : artinBraidRel n f)
    {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) : f i * f j = f j * f i := hf.1 h
/-- Yang–Baxter braid triple component of `artinBraidRel`. -/
theorem artinBraidRel.braidTriple {n : ℕ} {f : Fin (n - 1) → G} (hf : artinBraidRel n f)
    {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    f i * f j * f i = f j * f i * f j := hf.2 h
/-- The Artin generators `BraidGroup.sigma` satisfy `artinBraidRel`. -/
theorem artinBraidRel_sigma (n : ℕ) : artinBraidRel n (sigma (n := n)) :=
  ⟨fun h ↦ sigma_mul_sigma_comm h, fun h ↦ sigma_braid h⟩
/-- Universal group homomorphism `BraidGroup n →* G` induced by `artinBraidRel n f`. -/
def liftOfArtinBraidRel {n : ℕ} (f : Fin (n - 1) → G) (hf : artinBraidRel n f) :
    BraidGroup n →* G := BraidGroup.lift f hf.farComm hf.braidTriple
/-- Definitional unfolding of `liftOfArtinBraidRel`. -/
theorem liftOfArtinBraidRel_def {n : ℕ} (f : Fin (n - 1) → G) (hf : artinBraidRel n f) :
    liftOfArtinBraidRel f hf = BraidGroup.lift f hf.farComm hf.braidTriple := by rfl
/-- Evaluation of `liftOfArtinBraidRel` on an Artin generator. -/
@[simp] theorem liftOfArtinBraidRel_sigma {n : ℕ} (f : Fin (n - 1) → G) (hf : artinBraidRel n f)
    (i : Fin (n - 1)) : liftOfArtinBraidRel f hf (sigma i) = f i :=
  BraidGroup.lift_sigma f hf.farComm hf.braidTriple i
/-- Uniqueness of the homomorphism extending a family satisfying `artinBraidRel`. -/
theorem liftOfArtinBraidRel_unique {n : ℕ} (f : Fin (n - 1) → G) (hf : artinBraidRel n f)
    (φ : BraidGroup n →* G) (hφ : ∀ i : Fin (n - 1), φ (sigma i) = f i) :
    φ = liftOfArtinBraidRel f hf := BraidGroup.hom_ext fun i ↦ by rw [hφ, liftOfArtinBraidRel_sigma]
/-- Every family satisfying `artinBraidRel` extends uniquely to `BraidGroup n →* G`. -/
theorem existsUnique_hom_of_artinBraidRel {n : ℕ} (f : Fin (n - 1) → G) (hf : artinBraidRel n f) :
    ∃! φ : BraidGroup n →* G, ∀ i : Fin (n - 1), φ (sigma i) = f i :=
  ⟨liftOfArtinBraidRel f hf, liftOfArtinBraidRel_sigma f hf, liftOfArtinBraidRel_unique f hf⟩
/-- The additive writhe (algebraic exponent sum) of a braid `b : BraidGroup n`. -/
def artinBraidWrithe {n : ℕ} (b : BraidGroup n) : ℤ :=
  toAdd (ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1)) b)
/-- Definitional unfolding of `artinBraidWrithe`. -/
theorem artinBraidWrithe_def {n : ℕ} (b : BraidGroup n) :
    artinBraidWrithe b = toAdd (ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1)) b) := by rfl
/-- The writhe of the trivial braid is `0`. -/
@[simp] theorem artinBraidWrithe_one (n : ℕ) : artinBraidWrithe (1 : BraidGroup n) = 0 := by
  rw [artinBraidWrithe_def, map_one, toAdd_one]
/-- The writhe is additive under braid multiplication. -/
@[simp] theorem artinBraidWrithe_mul {n : ℕ} (b c : BraidGroup n) :
    artinBraidWrithe (b * c) = artinBraidWrithe b + artinBraidWrithe c := by
  simp [artinBraidWrithe_def]
/-- The writhe negates under braid inversion. -/
@[simp] theorem artinBraidWrithe_inv {n : ℕ} (b : BraidGroup n) :
    artinBraidWrithe b⁻¹ = -artinBraidWrithe b := by simp [artinBraidWrithe_def]
/-- Every positive Artin generator has writhe `1`. -/
@[simp] theorem artinBraidWrithe_sigma {n : ℕ} (i : Fin (n - 1)) :
    artinBraidWrithe (sigma i) = 1 := by rw [artinBraidWrithe_def, exponentSum_sigma, toAdd_ofAdd]
/-- Natural-number powers scale the writhe linearly. -/
@[simp] theorem artinBraidWrithe_pow {n : ℕ} (b : BraidGroup n) (k : ℕ) :
    artinBraidWrithe (b ^ k) = (k : ℤ) * artinBraidWrithe b := by simp [artinBraidWrithe_def]
/-- Integer powers scale the writhe linearly. -/
@[simp] theorem artinBraidWrithe_zpow {n : ℕ} (b : BraidGroup n) (k : ℤ) :
    artinBraidWrithe (b ^ k) = k * artinBraidWrithe b := by simp [artinBraidWrithe_def]
/-- Writhe is invariant under conjugation in `BraidGroup n`. -/
theorem artinBraidWrithe_conj {n : ℕ} (b c : BraidGroup n) :
    artinBraidWrithe (c * b * c⁻¹) = artinBraidWrithe b := by simp
end ArtinPresentation

/-! ### 2. Unreduced and Reduced Burau Representations and Squier's Hermitian Form -/

section BurauSection
variable {R S : Type*} [CommRing R] [CommRing S]
/-- The unreduced `n × n` Burau matrix of a braid `b : BraidGroup n` over `R[T;T⁻¹]`. -/
noncomputable def unreducedBurauMatrix {n : ℕ} (b : BraidGroup n) :
    Matrix (Fin n) (Fin n) R[T;T⁻¹] := (burau n (genericUnit R) b : Matrix (Fin n) (Fin n) R[T;T⁻¹])
/-- The reduced `(n - 1) × (n - 1)` Burau matrix of `b : BraidGroup n` over `R[T;T⁻¹]`. -/
noncomputable def reducedBurauMatrix {n : ℕ} (b : BraidGroup n) :
    Matrix (Fin (n - 1)) (Fin (n - 1)) R[T;T⁻¹] :=
  (reducedBurauCol n (genericUnit R) b : Matrix (Fin (n - 1)) (Fin (n - 1)) R[T;T⁻¹])
/-- Definitional unfolding of `unreducedBurauMatrix`. -/
theorem unreducedBurauMatrix_def {n : ℕ} (b : BraidGroup n) : unreducedBurauMatrix (R := R) b =
    (burau n (genericUnit R) b : Matrix (Fin n) (Fin n) R[T;T⁻¹]) := by rfl
/-- Definitional unfolding of `reducedBurauMatrix`. -/
theorem reducedBurauMatrix_def {n : ℕ} (b : BraidGroup n) : reducedBurauMatrix (R := R) b =
    (reducedBurauCol n (genericUnit R) b : Matrix (Fin (n - 1)) (Fin (n - 1)) R[T;T⁻¹]) := by rfl
/-- The unreduced Burau matrix of the trivial braid is `1`. -/
@[simp] theorem unreducedBurauMatrix_one (n : ℕ) :
    unreducedBurauMatrix (R := R) (1 : BraidGroup n) = 1 := by simp [unreducedBurauMatrix_def]
/-- The unreduced Burau matrix is multiplicative. -/
@[simp] theorem unreducedBurauMatrix_mul {n : ℕ} (b c : BraidGroup n) :
    unreducedBurauMatrix (R := R) (b * c) = unreducedBurauMatrix b * unreducedBurauMatrix c := by
  simp [unreducedBurauMatrix_def]
/-- The unreduced Burau matrix sends braid inverses to matrix inverses. -/
@[simp] theorem unreducedBurauMatrix_inv {n : ℕ} (b : BraidGroup n) : unreducedBurauMatrix
    (R := R) b⁻¹ = (unreducedBurauMatrix b)⁻¹ := by simp [unreducedBurauMatrix_def]
/-- Evaluation of `unreducedBurauMatrix` on an Artin generator. -/
@[simp] theorem unreducedBurauMatrix_sigma {n : ℕ} (i : Fin (n - 1)) :
    unreducedBurauMatrix (R := R) (sigma i) = burauMatrix (T 1 : R[T;T⁻¹]) i := by
  simp [unreducedBurauMatrix_def, burau_sigma, coe_burauGL, genericUnit_val]
/-- The reduced Burau matrix of the trivial braid is `1`. -/
@[simp] theorem reducedBurauMatrix_one (n : ℕ) :
    reducedBurauMatrix (R := R) (1 : BraidGroup n) = 1 := by simp [reducedBurauMatrix_def]
/-- The reduced Burau matrix is multiplicative. -/
@[simp] theorem reducedBurauMatrix_mul {n : ℕ} (b c : BraidGroup n) :
    reducedBurauMatrix (R := R) (b * c) = reducedBurauMatrix b * reducedBurauMatrix c := by
  simp [reducedBurauMatrix_def]
/-- The reduced Burau matrix sends braid inverses to matrix inverses. -/
@[simp] theorem reducedBurauMatrix_inv {n : ℕ} (b : BraidGroup n) : reducedBurauMatrix
    (R := R) b⁻¹ = (reducedBurauMatrix b)⁻¹ := by simp [reducedBurauMatrix_def]
/-- Evaluation of `reducedBurauMatrix` on an Artin generator. -/
@[simp] theorem reducedBurauMatrix_sigma {n : ℕ} (i : Fin (n - 1)) :
    reducedBurauMatrix (R := R) (sigma i) = reducedBurauColMatrix (T 1 : R[T;T⁻¹]) i := by
  simp [reducedBurauMatrix_def, genericUnit_val]
/-- Far-commutativity of the unreduced Burau generator matrices. -/
theorem unreducedBurauMatrix_farComm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) : unreducedBurauMatrix (R := R) (sigma i) *
      unreducedBurauMatrix (sigma j) = unreducedBurauMatrix (sigma j) * unreducedBurauMatrix
      (sigma i) := by simp only [← unreducedBurauMatrix_mul, sigma_mul_sigma_comm h]
/-- Yang–Baxter braid triple relation for the unreduced Burau generator matrices. -/
theorem unreducedBurauMatrix_braid {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) : unreducedBurauMatrix (R := R) (sigma i) *
      unreducedBurauMatrix (sigma j) * unreducedBurauMatrix (sigma i) =
      unreducedBurauMatrix (sigma j) * unreducedBurauMatrix (sigma i) *
      unreducedBurauMatrix (sigma j) := by simp only [← unreducedBurauMatrix_mul, sigma_braid h]
/-- Far-commutativity of the reduced Burau generator matrices. -/
theorem reducedBurauMatrix_farComm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) : reducedBurauMatrix (R := R) (sigma i) *
      reducedBurauMatrix (sigma j) = reducedBurauMatrix (sigma j) * reducedBurauMatrix (sigma i)
    := by simp only [← reducedBurauMatrix_mul, sigma_mul_sigma_comm h]
/-- Yang–Baxter braid triple relation for the reduced Burau generator matrices. -/
theorem reducedBurauMatrix_braid {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) : reducedBurauMatrix (R := R) (sigma i) *
      reducedBurauMatrix (sigma j) * reducedBurauMatrix (sigma i) = reducedBurauMatrix (sigma j)
      * reducedBurauMatrix (sigma i) * reducedBurauMatrix (sigma j) := by
  simp only [← reducedBurauMatrix_mul, sigma_braid h]
/-- Hecke quadratic relation for the reduced Burau generator matrices. -/
theorem reducedBurauMatrix_hecke_quadratic {n : ℕ} (i : Fin (n - 1)) :
    reducedBurauMatrix (R := R) (sigma i) * reducedBurauMatrix (R := R) (sigma i) =
      (1 - (T 1 : R[T;T⁻¹])) • reducedBurauMatrix (R := R) (sigma i) + (T 1 : R[T;T⁻¹]) • 1 := by
  rw [reducedBurauMatrix_sigma]; exact reducedBurauColMatrix_mul_self (T 1 : R[T;T⁻¹]) i
/-- Intertwining between the unreduced and reduced Burau matrices via `burauColMatrix`. -/
theorem unreducedBurauMatrix_mul_burauColMatrix {n : ℕ} (b : BraidGroup n) :
    unreducedBurauMatrix (R := R) b * burauColMatrix n (T 1 : R[T;T⁻¹]) =
      burauColMatrix n (T 1 : R[T;T⁻¹]) * reducedBurauMatrix (R := R) b := by
  simpa only [unreducedBurauMatrix_def, reducedBurauMatrix_def, genericUnit_val] using
    burau_mul_burauColMatrix (genericUnit R) b
/-- Coordinate extraction recovering `reducedBurauMatrix` from `unreducedBurauMatrix`. -/
theorem reducedBurauMatrix_eq_coord_mul_unreduced_mul_col {n : ℕ} (b : BraidGroup n) :
    reducedBurauMatrix (R := R) b = burauCoordMatrix n (T 1 : R[T;T⁻¹]) *
      unreducedBurauMatrix (R := R) b * burauColMatrix n (T 1 : R[T;T⁻¹]) := by
  simpa only [unreducedBurauMatrix_def, reducedBurauMatrix_def, genericUnit_val] using
    reducedBurauCol_eq (genericUnit R) b
private theorem reducedBurauColRow_eq {A : Type*} [Ring A] {n : ℕ} (t : A) (i j : Fin (n - 1)) :
    reducedBurauColRow t i j = if i = j then t + 1 else if (i : ℕ) + 1 = j then -t
      else if (j : ℕ) + 1 = i then -1 else 0 := by
  rcases eq_or_ne i j with rfl | hij; · simp [reducedBurauColRow_self]
  have hv : (i : ℕ) ≠ j := fun h ↦ hij (Fin.ext h)
  rcases (by omega : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i ∨
      ((i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i)) with h1 | h2 | hna
  · simp [hij, h1, reducedBurauColRow_of_succ t h1]
  · simp [hij, show ¬((i : ℕ) + 1 = j) by omega, h2, reducedBurauColRow_of_succ_rev t h2]
  · simp [hij, show ¬((i : ℕ) + 1 = j) by omega, show ¬((j : ℕ) + 1 = i) by omega,
      reducedBurauColRow_of_not_adjacent t hna]
private theorem map_gl_inv {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : R →+* S) (U : GL ι R)
    (V : GL ι S) (h : (U : Matrix ι ι R).map φ = V) :
    ((U⁻¹ : GL ι R) : Matrix ι ι R).map φ = (V⁻¹ : GL ι S) := by
  have hm : (V : Matrix ι ι S) * ((U⁻¹ : GL ι R) : Matrix ι ι R).map φ = 1 := by
    rw [← h, ← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel]; simp
  rw [← Matrix.one_mul (((U⁻¹ : GL ι R) : Matrix ι ι R).map φ), ← Units.val_one,
    ← inv_mul_cancel V, Units.val_mul, Matrix.mul_assoc, hm, Matrix.mul_one]
private theorem map_coe_reducedBurauCol (φ : R →+* S) {n : ℕ} (t : Rˣ) (t' : Sˣ)
    (ht : φ (t : R) = (t' : S)) (b : BraidGroup n) : (reducedBurauCol n t b :
      Matrix (Fin (n - 1)) (Fin (n - 1)) R).map φ =
      (reducedBurauCol n t' b : Matrix (Fin (n - 1)) (Fin (n - 1)) S) := by
  induction b using sigma_induction_on with
  | sigma i =>
    rw [coe_reducedBurauCol_sigma, coe_reducedBurauCol_sigma]; ext a b
    simp only [Matrix.map_apply, reducedBurauColMatrix_apply, reducedBurauColRow_eq]
    split_ifs <;> simp [ht]
  | one => simp [Matrix.map_one]
  | mul _ _ ih₁ ih₂ => simp only [map_mul, Units.val_mul, Matrix.map_mul, ih₁, ih₂]
  | inv _ ih => simpa only [map_inv] using map_gl_inv φ _ _ ih
/-- Specializing `unreducedBurauMatrix` along `eval₂ f t` recovers `burau n t b`. -/
theorem map_eval₂_unreducedBurauMatrix (f : R →+* S) (t : Sˣ) {n : ℕ} (b : BraidGroup n) :
    (unreducedBurauMatrix (R := R) b).map (eval₂ f t) =
      (burau n t b : Matrix (Fin n) (Fin n) S) := by
  induction b using sigma_induction_on with
  | sigma i =>
    rw [unreducedBurauMatrix_sigma, burau_sigma, coe_burauGL]; ext a b
    simp only [Matrix.map_apply, burauMatrix_apply, burauCol_apply, burauRow_apply]
    split_ifs <;> simp
  | one => simp [Matrix.map_one]
  | mul _ _ h₁ h₂ => rw [unreducedBurauMatrix_mul, Matrix.map_mul, h₁, h₂, map_mul, Units.val_mul]
  | inv _ ih => simpa only [unreducedBurauMatrix_def, map_inv] using map_gl_inv (eval₂ f t) _ _ ih
/-- Specializing `reducedBurauMatrix` along `eval₂ f t` recovers `reducedBurauCol n t b`. -/
theorem map_eval₂_reducedBurauMatrix (f : R →+* S) (t : Sˣ) {n : ℕ} (b : BraidGroup n) :
    (reducedBurauMatrix (R := R) b).map (eval₂ f t) = (reducedBurauCol n t b :
      Matrix (Fin (n - 1)) (Fin (n - 1)) S) :=
  map_coe_reducedBurauCol (eval₂ f t) (genericUnit R) t (by simp [genericUnit_val]) b
/-- Evaluating `unreducedBurauMatrix` at `T = 1` recovers the strand permutation matrix. -/
theorem map_eval₂_one_unreducedBurauMatrix {n : ℕ} (b : BraidGroup n) :
    (unreducedBurauMatrix (R := R) b).map (eval₂ (RingHom.id R) 1) =
      Matrix.permMatrixHom (permHom n b) := by
  rw [map_eval₂_unreducedBurauMatrix, coe_burau_one_eq_permMatrix]
/-- Determinant formula for the unreduced Burau matrix: `det Bₙ(b) = (-T)^{w(b)}`. -/
theorem det_unreducedBurauMatrix {n : ℕ} (b : BraidGroup n) :
    (unreducedBurauMatrix (R := R) b).det =
      ((((-genericUnit R) ^ artinBraidWrithe b : (R[T;T⁻¹])ˣ) : R[T;T⁻¹])) := by
  simpa [unreducedBurauMatrix_def, artinBraidWrithe_def] using
    congrArg Units.val (det_burau (genericUnit R) b)
/-- Determinant formula for the reduced Burau matrix: `det B̄ₙ(b) = (-T)^{w(b)}`. -/
theorem det_reducedBurauMatrix {n : ℕ} (b : BraidGroup n) : (reducedBurauMatrix (R := R) b).det =
    ((((-genericUnit R) ^ artinBraidWrithe b : (R[T;T⁻¹])ˣ) : R[T;T⁻¹])) := by
  simpa [reducedBurauMatrix_def, artinBraidWrithe_def] using
    congrArg Units.val (det_reducedBurauCol (genericUnit R) b)
/-- The unreduced and reduced Burau matrices have identical determinants. -/
theorem det_unreducedBurauMatrix_eq_det_reducedBurauMatrix {n : ℕ} (b : BraidGroup n) :
    (unreducedBurauMatrix (R := R) b).det = (reducedBurauMatrix (R := R) b).det := by
  rw [det_unreducedBurauMatrix, det_reducedBurauMatrix]
/-- The tridiagonal `m × m` bilinear form matrix `Qₘ(t)` on the reduced Burau module. -/
def reducedBurauBilinearMatrix {A : Type*} [Ring A] (m : ℕ) (t : A) : Matrix (Fin m) (Fin m) A :=
  Matrix.of fun i j : Fin m ↦ if i = j then t + 1 else if (i : ℕ) + 1 = (j : ℕ) then -t
    else if (j : ℕ) + 1 = (i : ℕ) then -1 else 0
/-- Definitional unfolding of `reducedBurauBilinearMatrix`. -/
theorem reducedBurauBilinearMatrix_def {A : Type*} [Ring A] (m : ℕ) (t : A) :
    reducedBurauBilinearMatrix m t = Matrix.of fun i j : Fin m ↦ if i = j then t + 1
      else if (i : ℕ) + 1 = (j : ℕ) then -t else if (j : ℕ) + 1 = (i : ℕ) then -1 else 0 := by rfl
/-- Entry formula for `reducedBurauBilinearMatrix`. -/
@[simp] theorem reducedBurauBilinearMatrix_apply {A : Type*} [Ring A] (m : ℕ) (t : A)
    (i j : Fin m) : reducedBurauBilinearMatrix m t i j = if i = j then t + 1
      else if (i : ℕ) + 1 = (j : ℕ) then -t else if (j : ℕ) + 1 = (i : ℕ) then -1 else 0 := by rfl
/-- Squier's tridiagonal matrix `Jₘ(s)` at a unit `s : Rˣ`. -/
def burauSquierMatrix (m : ℕ) (s : Rˣ) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j : Fin m ↦ if i = j then (s : R) + ((s⁻¹ : Rˣ) : R) else if
    (i : ℕ) + 1 = (j : ℕ) then -(s : R) else if (j : ℕ) + 1 = (i : ℕ) then -((s⁻¹ : Rˣ) : R) else 0
/-- Definitional unfolding of `burauSquierMatrix`. -/
theorem burauSquierMatrix_def (m : ℕ) (s : Rˣ) : burauSquierMatrix m s = Matrix.of fun i j : Fin m
    ↦ if i = j then (s : R) + ((s⁻¹ : Rˣ) : R) else if (i : ℕ) + 1 = (j : ℕ) then -(s : R)
      else if (j : ℕ) + 1 = (i : ℕ) then -((s⁻¹ : Rˣ) : R) else 0 := by rfl
/-- Entry formula for `burauSquierMatrix`. -/
@[simp] theorem burauSquierMatrix_apply (m : ℕ) (s : Rˣ) (i j : Fin m) :
    burauSquierMatrix m s i j = if i = j then (s : R) + ((s⁻¹ : Rˣ) : R) else if
      (i : ℕ) + 1 = (j : ℕ) then -(s : R)
      else if (j : ℕ) + 1 = (i : ℕ) then -((s⁻¹ : Rˣ) : R) else 0 := by rfl
/-- Star-free bilinear form invariance: `B̄(t⁻¹; b)ᵀ Q(t) B̄(t; b) = Q(t)`. -/
theorem reducedBurau_bilinearForm_invariant (m : ℕ) (t : Rˣ) (b : BraidGroup (m + 1)) :
    (reducedBurauCol (m + 1) t⁻¹ b : Matrix (Fin (m + 1 - 1)) (Fin (m + 1 - 1)) R)ᵀ *
      reducedBurauBilinearMatrix (m + 1 - 1) (t : R) *
      (reducedBurauCol (m + 1) t b : Matrix (Fin (m + 1 - 1)) (Fin (m + 1 - 1)) R) =
      reducedBurauBilinearMatrix (m + 1 - 1) (t : R) := by
  set M := Matrix (Fin (m + 1 - 1)) (Fin (m + 1 - 1)) R
  set Q := reducedBurauBilinearMatrix (m + 1 - 1) (t : R)
  have hrow (i : Fin (m + 1 - 1)) : (Pi.single i 1 : Fin (m + 1 - 1) → R) ᵥ* Q =
      reducedBurauColRow (n := m + 1) (t : R) i :=
    funext fun j ↦ by simp [Q, Matrix.single_vecMul, reducedBurauColRow_eq]
  have hcol (i : Fin (m + 1 - 1)) : Q *ᵥ (Pi.single i 1 : Fin (m + 1 - 1) → R) =
      (t : R) • reducedBurauColRow (n := m + 1) ((t⁻¹ : Rˣ) : R) i := by
    funext j; rw [Matrix.mulVec_single_one, Matrix.col_apply, Pi.smul_apply, smul_eq_mul]
    simp only [Q, reducedBurauBilinearMatrix_apply, reducedBurauColRow_eq,
      show j = i ↔ i = j from eq_comm]
    split_ifs <;> first | omega | simp [mul_add, Units.mul_inv, add_comm]
  induction b using sigma_induction_on with
  | sigma i =>
    simp only [coe_reducedBurauCol_sigma, reducedBurauColMatrix_def, Matrix.transpose_sub,
      Matrix.transpose_one, Matrix.transpose_vecMulVec, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, Matrix.vecMulVec_mul, Matrix.mul_vecMulVec, Matrix.sub_mulVec,
      Matrix.vecMulVec_mulVec, hrow, hcol, op_smul_eq_smul, dotProduct_single_one,
      reducedBurauColRow_self]
    rw [add_smul, one_smul, sub_add_eq_sub_sub, sub_self, zero_sub, Matrix.neg_vecMulVec,
      sub_neg_eq_add, sub_add_cancel]
  | one => simp
  | mul a c ha hc =>
    simp only [map_mul, Units.val_mul, Matrix.transpose_mul] at ha hc ⊢
    rw [← Matrix.mul_assoc _ _ (reducedBurauCol (m + 1) t c : M),
      Matrix.mul_assoc (reducedBurauCol (m + 1) t⁻¹ c : M)ᵀ, Matrix.mul_assoc
      (reducedBurauCol (m + 1) t⁻¹ c : M)ᵀ, ha, hc]
  | inv a ha =>
    have hL : (reducedBurauCol (m + 1) t⁻¹ a⁻¹ : M)ᵀ *
        (reducedBurauCol (m + 1) t⁻¹ a : M)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel]; simp
    have hR : (reducedBurauCol (m + 1) t a : M) * (reducedBurauCol (m + 1) t a⁻¹ : M) = 1 := by
      rw [← Units.val_mul, ← map_mul, mul_inv_cancel]; simp
    nth_rw 1 [← ha]
    rw [← Matrix.mul_assoc _ _ (reducedBurauCol (m + 1) t a : M), ← Matrix.mul_assoc _ _ Q, hL,
      Matrix.one_mul, Matrix.mul_assoc, hR, Matrix.mul_one]
/-- Squier's sesquilinear transpose invariance: `B̄(s⁻²; b)ᵀ J(s) B̄(s²; b) = J(s)`. -/
theorem reducedBurau_squierForm_transpose_invariant (m : ℕ) (s : Rˣ) (b : BraidGroup (m + 1)) :
    (reducedBurauCol (m + 1) (s ^ 2)⁻¹ b : Matrix (Fin (m + 1 - 1)) (Fin (m + 1 - 1)) R)ᵀ *
      burauSquierMatrix (m + 1 - 1) s *
      (reducedBurauCol (m + 1) (s ^ 2) b : Matrix (Fin (m + 1 - 1)) (Fin (m + 1 - 1)) R) =
      burauSquierMatrix (m + 1 - 1) s := by
  have hsq : burauSquierMatrix (m + 1 - 1) s =
      ((s⁻¹ : Rˣ) : R) • reducedBurauBilinearMatrix (m + 1 - 1) ((s ^ 2 : Rˣ) : R) := by
    ext i j; simp only [Matrix.smul_apply, smul_eq_mul, burauSquierMatrix_apply,
      reducedBurauBilinearMatrix_apply, Units.val_pow_eq_pow_val]
    split_ifs <;> simp [mul_add, sq, ← mul_assoc]
  rw [hsq, Matrix.mul_smul, Matrix.smul_mul, reducedBurau_bilinearForm_invariant]
/-- Squier's sesquilinear Hermitian invariance when `star s = s⁻¹`. -/
theorem reducedBurau_squierForm_hermitian_invariant [StarRing R] (m : ℕ) (s : Rˣ)
    (hs : star (s : R) = ((s⁻¹ : Rˣ) : R)) (b : BraidGroup (m + 1)) :
    (reducedBurauCol (m + 1) (s ^ 2) b : Matrix (Fin (m + 1 - 1)) (Fin (m + 1 - 1)) R)ᴴ *
      burauSquierMatrix (m + 1 - 1) s *
      (reducedBurauCol (m + 1) (s ^ 2) b : Matrix (Fin (m + 1 - 1)) (Fin (m + 1 - 1)) R) =
      burauSquierMatrix (m + 1 - 1) s := by
  have hmap := map_coe_reducedBurauCol (starRingEnd R) (s ^ 2) (s ^ 2)⁻¹
    (by simp [starRingEnd_apply, hs]) b
  have hconj : (reducedBurauCol (m + 1) (s ^ 2) b : Matrix (Fin (m + 1 - 1)) (Fin (m + 1 - 1)) R)ᴴ =
      (reducedBurauCol (m + 1) (s ^ 2)⁻¹ b : Matrix (Fin (m + 1 - 1)) (Fin (m + 1 - 1)) R)ᵀ := by
    ext i j; simp [← hmap, starRingEnd_apply]
  rw [hconj]; exact reducedBurau_squierForm_transpose_invariant m s b
/-- Hermiticity of Squier's matrix `Jₘ(s)` when `star s = s⁻¹`. -/
theorem isHermitian_burauSquierMatrix [StarRing R] (m : ℕ) (s : Rˣ)
    (hs : star (s : R) = ((s⁻¹ : Rˣ) : R)) : (burauSquierMatrix m s).IsHermitian := by
  have hsinv : star ((s⁻¹ : Rˣ) : R) = (s : R) := by rw [← hs, star_star]
  ext i j; rw [Matrix.conjTranspose_apply, burauSquierMatrix_apply, burauSquierMatrix_apply]
  simp only [show j = i ↔ i = j from eq_comm]
  split_ifs <;> first | omega | simp [hs, hsinv, add_comm]
end BurauSection

/-! ### 3. Faithfulness of the Reduced and Unreduced Burau Representations on `B₃` -/

section B3Faithfulness
private abbrev s0 : BraidGroup 3 := sigma 0
private abbrev s1 : BraidGroup 3 := sigma 1
private abbrev gA : BraidGroup 3 := s0 * s1 * s0
private abbrev gB : BraidGroup 3 := s0 * s1
private abbrev gC : BraidGroup 3 := gA ^ 2
private theorem s010_eq : s0 * s1 * s0 = s1 * s0 * s1 := sigma_braid (Or.inl rfl)
private theorem gB_cube : gB ^ 3 = gC := by
  change (s0 * s1) ^ 3 = (s0 * s1 * s0) ^ 2
  rw [pow_succ, pow_two, show s0 * s1 * (s0 * s1) * (s0 * s1) = (s0 * s1 * s0) * (s1 * s0 * s1) by
    group, ← s010_eq, sq]
private theorem gA_s0 : gA * s0 = s1 * gA := by change (s0 * s1 * s0) * s0 = _; rw [s010_eq]; group
private theorem gA_s1 : gA * s1 = s0 * gA := by
  rw [show gA * s1 = s0 * (s1 * s0 * s1) by group, ← s010_eq]
private theorem gC_zpow_mul (k : ℤ) (x : BraidGroup 3) : gC ^ k * x = x * gC ^ k := by
  refine Commute.zpow_left ?_ k
  induction x using sigma_induction_on with
  | sigma i =>
    fin_cases i
    · change gA ^ 2 * s0 = s0 * gA ^ 2; rw [sq, mul_assoc, gA_s0, ← mul_assoc, gA_s1, mul_assoc]
    · change gA ^ 2 * s1 = s1 * gA ^ 2; rw [sq, mul_assoc, gA_s1, ← mul_assoc, gA_s0, mul_assoc]
  | one => exact Commute.one_right _ | mul _ _ hx hy => exact hx.mul_right hy
  | inv _ hx => exact hx.inv_right
private inductive W3 : Bool → Type
  | nil (a : Bool) : W3 a | cA (t : W3 false) : W3 true | cB (p : Bool) (t : W3 true) : W3 false
private def W3.eval : {f : Bool} → W3 f → BraidGroup 3
  | _, .nil _ => 1 | _, .cA t => gA * t.eval
  | _, .cB true t => gB * t.eval | _, .cB false t => gB⁻¹ * t.eval
private def HasAlt (g : BraidGroup 3) : Prop := ∃ (k : ℤ) (f : Bool) (w : W3 f), g = gC ^ k * w.eval
private theorem hasAlt_gA {g : BraidGroup 3} : HasAlt g → HasAlt (gA * g) := by
  rintro ⟨k, _, w, rfl⟩; cases w with
  | nil _ => exact ⟨k, true, .cA (.nil false), by simp [W3.eval, ← gC_zpow_mul]⟩
  | cA t => exact ⟨k + 1, false, t, by simp only [W3.eval]; rw [← mul_assoc, ← gC_zpow_mul,
      mul_assoc, ← mul_assoc gA gA, ← sq, ← mul_assoc, zpow_add_one]⟩
  | cB p t => exact ⟨k, true, .cA (.cB p t), by simp [W3.eval, ← mul_assoc, ← gC_zpow_mul]⟩
private theorem hasAlt_gB (pos : Bool) {g : BraidGroup 3} :
    HasAlt g → HasAlt ((if pos then gB else gB⁻¹) * g) := by
  rintro ⟨k, _, w, rfl⟩; cases w with
  | nil _ => exact ⟨k, false, .cB pos (.nil true), by cases pos <;> simp [W3.eval, ← gC_zpow_mul]⟩
  | cA t =>
    exact ⟨k, false, .cB pos (.cA t), by cases pos <;> simp [W3.eval, ← mul_assoc, ← gC_zpow_mul]⟩
  | cB p t =>
    cases pos <;> cases p
    · have hb : gB⁻¹ * gB⁻¹ = gC⁻¹ * gB :=
        eq_mul_of_mul_inv_eq (by rw [← gB_cube, ← inv_pow, pow_succ, pow_two])
      refine ⟨k - 1, false, .cB true t, ?_⟩; simp only [W3.eval, Bool.false_eq_true, ↓reduceIte]
      rw [← mul_assoc, ← gC_zpow_mul, mul_assoc, ← mul_assoc gB⁻¹ gB⁻¹, hb, zpow_sub_one]; group
    · exact ⟨k, true, t, by simp [W3.eval, ← mul_assoc, ← gC_zpow_mul]⟩
    · exact ⟨k, true, t, by simp [W3.eval, ← mul_assoc, ← gC_zpow_mul]⟩
    · have hb : gB * gB = gC * gB⁻¹ := by rw [← gB_cube, pow_succ, pow_two, mul_inv_cancel_right]
      refine ⟨k + 1, false, .cB false t, ?_⟩; simp only [W3.eval, ↓reduceIte]
      rw [← mul_assoc, ← gC_zpow_mul, mul_assoc, ← mul_assoc gB gB, hb, zpow_add_one]; group
private theorem hasAlt_all (g : BraidGroup 3) : HasAlt g := by
  have hs0 : s0 = gB⁻¹ * gA := by change s0 = (s0 * s1)⁻¹ * (s0 * s1 * s0); group
  have hs1 : s1 = gA * gB⁻¹ := by change s1 = (s0 * s1 * s0) * (s0 * s1)⁻¹; rw [s010_eq]; group
  have hs0i : s0⁻¹ = gC⁻¹ * gA * gB := (eq_inv_of_mul_eq_one_left (by
    rw [show (gC⁻¹ * gA * gB) * s0 = gC⁻¹ * gA ^ 2 by rw [sq]; group, inv_mul_cancel])).symm
  have hs1i : s1⁻¹ = gC⁻¹ * gB * gA := (eq_inv_of_mul_eq_one_left (by
    rw [mul_assoc (gC⁻¹ * gB), gA_s1, ← mul_assoc, mul_assoc gC⁻¹ gB s0, show gB * s0 = gA from rfl,
      mul_assoc gC⁻¹, ← sq, inv_mul_cancel])).symm
  have hci {x : BraidGroup 3} : HasAlt x → HasAlt (gC⁻¹ * x) := fun ⟨k, f, w, hw⟩ ↦ ⟨k - 1, f, w,
    by rw [hw, ← mul_assoc, ← zpow_neg_one, ← zpow_add, show (-1 : ℤ) + k = k - 1 by omega]⟩
  have hboth (b : BraidGroup 3) :
      (∀ x, HasAlt x → HasAlt (b * x)) ∧ (∀ x, HasAlt x → HasAlt (b⁻¹ * x)) := by
    induction b using sigma_induction_on with
    | sigma i =>
      fin_cases i <;> refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · change HasAlt (s0 * x); rw [hs0, mul_assoc]; simpa using hasAlt_gB false (hasAlt_gA hx)
      · change HasAlt (s0⁻¹ * x); rw [hs0i, mul_assoc, mul_assoc]
        exact hci (hasAlt_gA (by simpa using hasAlt_gB true hx))
      · change HasAlt (s1 * x); rw [hs1, mul_assoc]
        exact hasAlt_gA (by simpa using hasAlt_gB false hx)
      · change HasAlt (s1⁻¹ * x); rw [hs1i, mul_assoc, mul_assoc]
        exact hci (by simpa using hasAlt_gB true (hasAlt_gA hx))
    | one => exact ⟨fun _ hx ↦ by simpa using hx, fun _ hx ↦ by simpa using hx⟩
    | mul _ _ hx hy => exact ⟨fun _ hz ↦ by rw [mul_assoc]; exact hx.1 _ (hy.1 _ hz),
        fun _ hz ↦ by rw [mul_inv_rev, mul_assoc]; exact hy.2 _ (hx.2 _ hz)⟩
    | inv _ ih => exact ⟨ih.2, fun _ hz ↦ by simpa only [inv_inv] using ih.1 _ hz⟩
  simpa using (hboth g).1 1 ⟨0, true, .nil true, by simp [W3.eval]⟩
private noncomputable def rN (g : BraidGroup 3) : Matrix (Fin 2) (Fin 2) ℤ :=
  reducedBurauCol 3 (-1 : ℤˣ) g
private theorem rN_mul (a b : BraidGroup 3) : rN (a * b) = rN a * rN b := by simp [rN]
private theorem rN_s0 : rN s0 = !![(1 : ℤ), -1; 0, 1] := by
  rw [rN, coe_reducedBurauCol_sigma]; simpa using reducedBurauColMatrix_three_zero (R := ℤ) (-1)
private theorem rN_gB : rN gB = !![(0 : ℤ), -1; 1, 1] := by
  have hs1 : rN s1 = !![(1 : ℤ), 0; 1, 1] := by
    rw [rN, coe_reducedBurauCol_sigma]; simpa using reducedBurauColMatrix_three_one (R := ℤ) (-1)
  change rN (s0 * s1) = _; rw [rN_mul, rN_s0, hs1]; ext i j; fin_cases i <;> fin_cases j <;> decide
private theorem rN_gA : rN gA = !![(0 : ℤ), -1; 1, 0] := by
  change rN (gB * s0) = _
  rw [rN_mul, rN_gB, rN_s0]; ext i j; fin_cases i <;> fin_cases j <;> decide
private theorem rN_gBi : rN gB⁻¹ = !![(1 : ℤ), 1; -1, 0] := by
  have hm : !![(1 : ℤ), 1; -1, 0] * rN gB = 1 := by
    rw [rN_gB]; ext i j; fin_cases i <;> fin_cases j <;> decide
  rw [← Matrix.one_mul (rN gB⁻¹), ← hm, Matrix.mul_assoc, ← rN_mul, mul_inv_cancel]; simp [rN]
private def vN (v : Fin 2 → ℤ) : ℕ := (v 0).natAbs + (v 1).natAbs
private theorem pp_gA (v : Fin 2 → ℤ) (hv : v 0 * v 1 < 0) :
    0 < (rN gA *ᵥ v) 0 * (rN gA *ᵥ v) 1 ∧ vN (rN gA *ᵥ v) = vN v := by
  rw [rN_gA]; simp only [Matrix.mulVec, dotProduct, vN, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, neg_mul, one_mul,
    zero_add, add_zero, Int.natAbs_neg]; exact ⟨by nlinarith, add_comm _ _⟩
private theorem pp_gB (pos : Bool) (v : Fin 2 → ℤ) (hv : 0 < v 0 * v 1) :
    (rN (if pos then gB else gB⁻¹) *ᵥ v) 0 * (rN (if pos then gB else gB⁻¹) *ᵥ v) 1 < 0 ∧
      vN v < vN (rN (if pos then gB else gB⁻¹) *ᵥ v) := by
  have hnz : v 0 ≠ 0 ∧ v 1 ≠ 0 := ⟨fun h ↦ by simp [h] at hv, fun h ↦ by simp [h] at hv⟩
  have habs : (v 0 + v 1).natAbs = (v 0).natAbs + (v 1).natAbs := by
    zify; cases abs_cases (v 0) <;> cases abs_cases (v 1) <;>
      cases abs_cases (v 0 + v 1) <;> nlinarith
  have hp0 := Int.natAbs_pos.mpr hnz.1; have hp1 := Int.natAbs_pos.mpr hnz.2
  cases pos <;> simp only [Bool.false_eq_true, ↓reduceIte, rN_gBi, rN_gB, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, vN]
  · refine ⟨by simp; nlinarith [mul_self_pos.mpr hnz.1], by simp [Int.natAbs_neg, habs]; omega⟩
  · refine ⟨by simp; nlinarith [mul_self_pos.mpr hnz.2], by simp [Int.natAbs_neg, habs]; omega⟩
private theorem pp_alt : ∀ {f : Bool} (w : W3 f), (match w with | .nil _ => False | _ => True) →
    match f with
    | true => ∃ v : Fin 2 → ℤ, 0 < (rN w.eval *ᵥ v) 0 * (rN w.eval *ᵥ v) 1 ∧
        vN v ≤ vN (rN w.eval *ᵥ v) ∧ (v 0 * v 1 < 0 ∨ vN v < vN (rN w.eval *ᵥ v))
    | false => ∃ v : Fin 2 → ℤ, (rN w.eval *ᵥ v) 0 * (rN w.eval *ᵥ v) 1 < 0 ∧
        vN v < vN (rN w.eval *ᵥ v)
  | _, .nil _, h => h.elim
  | _, .cA (.nil _), _ => ⟨![1, -1], by
    have hv : (![(1 : ℤ), -1] 0) * (![(1 : ℤ), -1] 1) < 0 := by decide
    have ha := pp_gA ![1, -1] hv; simpa only [W3.eval, mul_one] using ⟨ha.1, ha.2.ge, Or.inl hv⟩⟩
  | _, .cA (.cB p t'), _ => by
    rcases pp_alt (.cB p t') trivial with ⟨v, hneg, hlt⟩; have ha := pp_gA _ hneg; refine ⟨v, ?_⟩
    rw [show rN (W3.cA (.cB p t')).eval *ᵥ v = rN gA *ᵥ (rN (W3.cB p t').eval *ᵥ v) by
      simp only [W3.eval, rN_mul, Matrix.mulVec_mulVec]]
    exact ⟨ha.1, (lt_of_lt_of_eq hlt ha.2.symm).le, Or.inr (lt_of_lt_of_eq hlt ha.2.symm)⟩
  | _, .cB p (.nil _), _ => ⟨![1, 1], by
    have hb := pp_gB p ![1, 1] (by decide); cases p <;> simpa [W3.eval] using hb⟩
  | _, .cB p (.cA t'), _ => by
    rcases pp_alt (.cA t') trivial with ⟨v, hpos, hle, _⟩; have hb := pp_gB p _ hpos; refine ⟨v, ?_⟩
    rw [show rN (W3.cB p (.cA t')).eval *ᵥ v = rN (if p then gB else gB⁻¹) *ᵥ
      (rN (W3.cA t').eval *ᵥ v) by cases p <;> simp [W3.eval, rN_mul, Matrix.mulVec_mulVec]]
    exact ⟨hb.1, lt_of_le_of_lt hle hb.2⟩
private theorem eq_one_B3 {g : BraidGroup 3} (hg : reducedBurauMatrix (R := ℤ) g = 1) : g = 1 := by
  rcases hasAlt_all g with ⟨k, f, w, rfl⟩
  have hmap := congrArg (Matrix.map · (eval₂ (RingHom.id ℤ) (-1))) hg
  rw [map_eval₂_reducedBurauMatrix, Matrix.map_one _ (map_zero _) (map_one _)] at hmap
  change rN (gC ^ k * w.eval) = 1 at hmap; rw [rN_mul] at hmap
  have hcg : reducedBurauCol 3 (-1 : ℤˣ) gC = (-1 : GL (Fin 2) ℤ) := Units.ext (by
    change rN (gA ^ 2) = -1; rw [sq, rN_mul, rN_gA]
    ext i j; fin_cases i <;> fin_cases j <;> decide)
  have hsq : (-1 : GL (Fin 2) ℤ) ^ (2 : ℤ) = 1 := Units.ext (by norm_num)
  have hpm : rN w.eval = 1 ∨ rN w.eval = -1 := by
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left; simpa [rN, hcg, ← two_mul, zpow_mul, hsq] using hmap
    · have hc : rN (gC ^ (2 * m + 1)) = -1 := by simp [rN, hcg, zpow_add, zpow_mul]
      rw [hc, Matrix.neg_mul, Matrix.one_mul] at hmap; exact Or.inr (neg_eq_iff_eq_neg.mp hmap)
  have hw : w.eval = 1 := by
    have hact (v : Fin 2 → ℤ) : (rN w.eval *ᵥ v) 0 * (rN w.eval *ᵥ v) 1 = v 0 * v 1 ∧
        vN (rN w.eval *ᵥ v) = vN v := by rcases hpm with h1 | hm1 <;>
      [rw [h1, Matrix.one_mulVec]; rw [hm1, Matrix.neg_mulVec, Matrix.one_mulVec]] <;> simp [vN]
    cases w with
    | nil _ => rfl
    | cA t =>
      rcases pp_alt (.cA t) trivial with ⟨v, hpos, _, hd⟩; rcases hact v with ⟨hp, hn⟩
      rw [hp] at hpos; rw [hn] at hd
      rcases hd with hneg | hlt <;> [exact absurd hpos (not_lt.mpr hneg.le); omega]
    | cB p t => rcases pp_alt (.cB p t) trivial with ⟨v, _, hlt⟩; rw [(hact v).2] at hlt; omega
  rw [hw, mul_one] at hg ⊢; have hdet := congrArg Matrix.det hg
  rw [det_reducedBurauMatrix, Matrix.det_one, show artinBraidWrithe (gC ^ k) = 6 * k by
    simp [gC, gA]; ring] at hdet
  have hu : ((-genericUnit ℤ) ^ (6 * k) : (ℤ[T;T⁻¹])ˣ) = (genericUnit ℤ) ^ (6 * k) := by
    rw [show -genericUnit ℤ = -1 * genericUnit ℤ by simp, mul_zpow,
      show (6 : ℤ) * k = 2 * (3 * k) by ring, zpow_mul, zpow_two]; simp
  rw [hu, genericUnit_zpow_val] at hdet; suffices k = 0 by rw [this, zpow_zero]
  by_contra hne; exact T_sub_T_ne_zero (R := ℤ) (mul_ne_zero (by norm_num : (6 : ℤ) ≠ 0) hne)
    (by rw [T_zero, hdet, sub_self])
end B3Faithfulness

/-- Exact faithfulness of reduced and unreduced Burau representations on `B₃` over `ℤ[T;T⁻¹]`. -/
theorem burauRepresentation_faithful_B3 :
    Function.Injective (fun b : BraidGroup 3 ↦ reducedBurauMatrix (R := ℤ) b) ∧
    Function.Injective (fun b : BraidGroup 3 ↦ unreducedBurauMatrix (R := ℤ) b) := by
  have hred : Function.Injective (fun b : BraidGroup 3 ↦ reducedBurauMatrix (R := ℤ) b) :=
    fun b₁ b₂ h ↦ mul_inv_eq_one.mp <| eq_one_B3 <| by
      have hgl : reducedBurauCol 3 (genericUnit ℤ) b₁ = reducedBurauCol 3 (genericUnit ℤ) b₂ :=
        Units.ext (by simpa only [reducedBurauMatrix_def] using h)
      rw [reducedBurauMatrix_def, map_mul, map_inv, hgl, mul_inv_cancel, Units.val_one]
  refine ⟨hred, fun b₁ b₂ h ↦ hred ?_⟩; dsimp only at h ⊢
  rw [reducedBurauMatrix_eq_coord_mul_unreduced_mul_col,
    reducedBurauMatrix_eq_coord_mul_unreduced_mul_col, h]

/-! ### 4. Garside Fundamental Half-Twist, Full Twist, and Braid Group Center -/

section GarsideAndCenter
private def sNat (n k : ℕ) : BraidGroup n := if hk : k < n - 1 then sigma ⟨k, hk⟩ else 1
private theorem sNat_eq {n k : ℕ} (hk : k < n - 1) : sNat n k = sigma ⟨k, hk⟩ := by simp [sNat, hk]
private theorem sNat_comm {n i j : ℕ} (h : i + 2 ≤ j ∨ j + 2 ≤ i) :
    sNat n i * sNat n j = sNat n j * sNat n i := by
  by_cases hi : i < n - 1 <;> by_cases hj : j < n - 1
  · rw [sNat_eq hi, sNat_eq hj]; exact sigma_mul_sigma_comm h
  all_goals simp [sNat, hi, hj]
private theorem sNat_braid {n k : ℕ} (hk : k + 1 < n - 1) :
    sNat n k * sNat n (k + 1) * sNat n k = sNat n (k + 1) * sNat n k * sNat n (k + 1) := by
  rw [sNat_eq (by omega), sNat_eq hk]; exact sigma_braid (Or.inl rfl)
private def dSweep (n i : ℕ) : ℕ → BraidGroup n | 0 => 1 | l + 1 => sNat n (i + l) * dSweep n i l
private theorem dSweep_add (n i l₁ l₂ : ℕ) :
    dSweep n i (l₁ + l₂) = dSweep n (i + l₁) l₂ * dSweep n i l₁ := by
  induction l₂ with
  | zero => simp [dSweep] | succ l₂ ih => rw [← add_assoc, dSweep, ih, dSweep, add_assoc, mul_assoc]
private def pHT (n : ℕ) : ℕ → BraidGroup n | 0 => 1 | k + 1 => pHT n k * dSweep n 0 k
/-- The Garside fundamental positive half-twist `Δₙ` in `BraidGroup n`. -/
def garsideHalfTwist (n : ℕ) : BraidGroup n := pHT n n
/-- The Garside central full twist `Δₙ²` in `BraidGroup n`. -/
def garsideFullTwist (n : ℕ) : BraidGroup n := garsideHalfTwist n ^ 2
/-- The Garside full twist is the square of the Garside half-twist. -/
theorem garsideFullTwist_eq_sq (n : ℕ) : garsideFullTwist n = garsideHalfTwist n ^ 2 := by rfl
/-- On `3` strands, `Δ₃ = σ₀ σ₁ σ₀`. -/
theorem garsideHalfTwist_three : garsideHalfTwist 3 = sigma (n := 3) 0 * sigma 1 * sigma 0 := by
  simp only [garsideHalfTwist, pHT, dSweep, one_mul, mul_one, zero_add,
    sNat_eq (by decide : 0 < 3 - 1), sNat_eq (by decide : 1 < 3 - 1)]; rw [← mul_assoc]; rfl
private theorem sNat_comm_dSweep {n i j len : ℕ} (h : i + len < j) :
    sNat n j * dSweep n i len = dSweep n i len * sNat n j := by
  induction len with
  | zero => simp [dSweep]
  | succ l ih =>
    rw [dSweep, ← mul_assoc, sNat_comm (Or.inr (by omega)), mul_assoc, ih (by omega), ← mul_assoc]
private theorem sNat_comm_pHT {n j k : ℕ} (h : k ≤ j) :
    sNat n j * pHT n k = pHT n k * sNat n j := by
  induction k with
  | zero => simp [pHT]
  | succ k ih =>
    rw [pHT, ← mul_assoc, ih (by omega), mul_assoc, sNat_comm_dSweep (by omega), ← mul_assoc]
private theorem sNat_mul_dSweep {n i k len : ℕ} (hk : k + 1 < len) (hlen : i + len < n) :
    sNat n (i + k) * dSweep n i len = dSweep n i len * sNat n (i + k + 1) := by
  induction len with
  | zero => omega
  | succ len ih =>
    obtain hlt | rfl := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk)
    · rw [dSweep, ← mul_assoc, sNat_comm (Or.inl (by omega)), mul_assoc, ih hlt (by omega),
        ← mul_assoc]
    · have hc := sNat_comm_dSweep (n := n) (i := i) (j := i + k + 1) (len := k) (by omega)
      rw [dSweep, dSweep, ← mul_assoc, ← mul_assoc, Nat.add_assoc,
        show i + (k + 1) = i + k + 1 by omega, sNat_braid (by omega)]; simp only [mul_assoc, hc]
private theorem dSweep_mul_dSweep {n r m : ℕ} (hr : r < m) (hm : m < n) :
    dSweep n 0 r * dSweep n 0 m = dSweep n 0 m * dSweep n 1 r := by
  induction r with
  | zero => simp [dSweep]
  | succ r ih =>
    have hs := sNat_mul_dSweep (n := n) (i := 0) (k := r) (len := m) (by omega) (by omega)
    rw [zero_add, Nat.add_comm r 1] at hs
    rw [dSweep, zero_add, mul_assoc, ih (by omega), ← mul_assoc, hs, mul_assoc, ← dSweep]
private theorem sNat_mul_pHT {n j k : ℕ} (hj : j + 1 < k) (hk : k ≤ n) :
    sNat n j * pHT n k = pHT n k * sNat n (k - 2 - j) := by
  induction k with
  | zero => omega
  | succ k ih =>
    obtain hlt | rfl := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)
    · have hs := sNat_mul_dSweep (n := n) (i := 0) (k := k - 2 - j) (len := k) (by omega) (by omega)
      rw [zero_add, show k - 2 - j + 1 = k + 1 - 2 - j by omega] at hs
      rw [pHT, ← mul_assoc, ih hlt (by omega), mul_assoc, hs, ← mul_assoc]
    · have hsp : dSweep n 0 (j + 1) = dSweep n 1 j * sNat n 0 := by
        simpa only [Nat.add_comm 1 j, zero_add, dSweep, mul_one] using dSweep_add n 0 1 j
      rw [pHT, pHT, ← mul_assoc, ← mul_assoc, sNat_comm_pHT le_rfl, mul_assoc (pHT n j),
        show sNat n j * dSweep n 0 j = dSweep n 0 (j + 1) by rw [dSweep, zero_add], mul_assoc]
      nth_rw 2 [hsp]; rw [← mul_assoc (dSweep n 0 (j + 1)),
        ← dSweep_mul_dSweep (Nat.lt_succ_self j) (by omega), show j + 2 - 2 - j = 0 by omega]
      simp only [mul_assoc]
/-- Intertwining of the Garside half-twist with Artin generators: `Δₙ σᵢ = σ_{n-2-i} Δₙ`. -/
theorem garsideHalfTwist_mul_sigma (n : ℕ) (i : Fin (n - 1)) :
    garsideHalfTwist n * sigma i = sigma i.rev * garsideHalfTwist n := by
  have hrel := sNat_mul_pHT (n := n) (j := i.rev) (k := n) (by omega) le_rfl
  rw [sNat_eq i.rev.isLt, sNat_eq (by omega), show (⟨n - 2 - (i.rev : ℕ), by omega⟩ : Fin (n - 1))
    = i from Fin.ext (by simp only [Fin.val_rev]; omega), ← garsideHalfTwist] at hrel
  exact hrel.symm
/-- Garside conjugation on Artin generators: `Δₙ σᵢ Δₙ⁻¹ = σ_{n-2-i}`. -/
theorem garsideHalfTwist_conj_sigma (n : ℕ) (i : Fin (n - 1)) :
    garsideHalfTwist n * sigma i * (garsideHalfTwist n)⁻¹ = sigma i.rev := by
  rw [garsideHalfTwist_mul_sigma, mul_inv_cancel_right]
/-- The Garside full twist commutes with every braid in `BraidGroup n`. -/
theorem commute_garsideFullTwist (n : ℕ) (b : BraidGroup n) : Commute (garsideFullTwist n) b := by
  induction b using sigma_induction_on with
  | sigma i =>
    rw [commute_iff_eq, garsideFullTwist, sq, mul_assoc, garsideHalfTwist_mul_sigma,
      ← mul_assoc, garsideHalfTwist_mul_sigma, Fin.rev_rev, mul_assoc]
  | one => exact Commute.one_right _ | mul _ _ hx hy => exact hx.mul_right hy
  | inv _ hx => exact hx.inv_right
/-- The Garside full twist lies in the center of `BraidGroup n`. -/
theorem garsideFullTwist_mem_center (n : ℕ) : garsideFullTwist n ∈ Subgroup.center (BraidGroup n) :=
  Subgroup.mem_center_iff.mpr fun b ↦ (commute_garsideFullTwist n b).symm.eq
/-- The algebraic writhe of the Garside half-twist `Δₙ` is `n.choose 2`. -/
theorem artinBraidWrithe_garsideHalfTwist (n : ℕ) :
    artinBraidWrithe (garsideHalfTwist n) = (Nat.choose n 2 : ℤ) := by
  have hdesc (i len : ℕ) (h : i + len ≤ n - 1) : artinBraidWrithe (dSweep n i len) = (len : ℤ) := by
    induction len with
    | zero => simp [dSweep]
    | succ l ih => rw [dSweep, artinBraidWrithe_mul, sNat_eq (by omega), artinBraidWrithe_sigma,
        ih (by omega)]; omega
  have hpart (k : ℕ) (hk : k ≤ n) : artinBraidWrithe (pHT n k) = (Nat.choose k 2 : ℤ) := by
    induction k with
    | zero => simp [pHT]
    | succ k ih => rw [pHT, artinBraidWrithe_mul, ih (by omega), hdesc 0 k (by omega),
        Nat.choose_succ_succ k 1, Nat.choose_one_right, Nat.add_comm, Nat.cast_add]
  exact hpart n le_rfl
/-- The algebraic writhe of the Garside full twist `Δₙ²` is `2 * n.choose 2`. -/
theorem artinBraidWrithe_garsideFullTwist (n : ℕ) :
    artinBraidWrithe (garsideFullTwist n) = 2 * (Nat.choose n 2 : ℤ) := by
  rw [garsideFullTwist, sq, artinBraidWrithe_mul, artinBraidWrithe_garsideHalfTwist, two_mul]
private theorem hTwist_zpow_ne_one {n : ℕ} (hn : 2 ≤ n) {k : ℤ} (hk : k ≠ 0) :
    garsideHalfTwist n ^ k ≠ 1 := fun h ↦ by
  have hw := congrArg artinBraidWrithe h
  rw [artinBraidWrithe_zpow, artinBraidWrithe_garsideHalfTwist, artinBraidWrithe_one] at hw
  exact mul_ne_zero hk (Int.natCast_ne_zero.mpr (Nat.choose_pos hn).ne') hw
/-- For `n ≥ 2`, the Garside full twist has infinite order (`orderOf = 0`). -/
theorem orderOf_garsideFullTwist {n : ℕ} (hn : 2 ≤ n) : orderOf (garsideFullTwist n) = 0 :=
  orderOf_eq_zero_iff'.mpr fun k hk h ↦ by
    rw [garsideFullTwist, ← zpow_natCast (garsideHalfTwist n) 2, ← zpow_natCast _ k,
      ← zpow_mul] at h
    exact hTwist_zpow_ne_one hn (mul_ne_zero (by decide) (Int.natCast_ne_zero.mpr hk.ne')) h
private def oPref (n : ℕ) : ℕ → FreeGroup (Fin n)
  | 0 => 1 | r + 1 => if hr : r < n then oPref n r * FreeGroup.of ⟨r, hr⟩ else oPref n r
private theorem oPref_self (n : ℕ) : oPref n n = orderedGenProd n := by
  have hcast (m r : ℕ) (hr : r ≤ m) : oPref (m + 1) r = FreeGroup.map Fin.castSucc (oPref m r) := by
    induction r with
    | zero => rfl
    | succ s ih => simp only [oPref, show s < m by omega, show s < m + 1 by omega, ↓reduceDIte,
        map_mul, FreeGroup.map.of, ih (by omega)]; rfl
  induction n with
  | zero => rw [orderedGenProd_zero]; rfl
  | succ m ih =>
    simp only [oPref, Nat.lt_succ_self m, ↓reduceDIte]
    rw [hcast m m le_rfl, ih, orderedGenProd_succ_castSucc]; rfl
private theorem artinRep_pHT_spec (n : ℕ) : ∀ k ≤ n,
    (∀ r ≤ k, artinRep n (pHT n k) (oPref n r) = oPref n k * (oPref n (k - r))⁻¹) ∧
    (∀ j : Fin n, artinRep n (pHT n k) (FreeGroup.of j) =
      if j.1 < k then oPref n (k - j.1) * (oPref n (k - 1 - j.1))⁻¹ else FreeGroup.of j)
  | 0, _ => ⟨fun r hr ↦ by cases Nat.le_zero.mp hr; simp [pHT, oPref], fun j ↦ by simp [pHT]⟩
  | k + 1, hk => by
    obtain ⟨hp, hj_ih⟩ := artinRep_pHT_spec n k (by omega)
    have hdesc (l : ℕ) (hl : l < n) (j : Fin n) :
        artinRep n (dSweep n 0 l) (FreeGroup.of j) = if j.1 = 0 then oPref n (l + 1) * (oPref n l)⁻¹
          else if j.1 ≤ l then FreeGroup.of ⟨j.1 - 1, by omega⟩ else FreeGroup.of j := by
      induction l generalizing j with
      | zero =>
        by_cases hj : j.1 = 0
        · obtain rfl : j = ⟨0, hl⟩ := Fin.ext hj; simp [dSweep, oPref, hl]
        · simp [dSweep, hj]
      | succ l ihl =>
        have hl' : l < n - 1 := Nat.lt_pred_iff.mpr hl; set s : Fin (n - 1) := ⟨l, hl'⟩
        have hsig_prod (r : ℕ) (hr : r ≤ l) : artinRep n (sNat n l) (oPref n r) = oPref n r := by
          induction r with
          | zero => simp [oPref]
          | succ u ih =>
            simp only [oPref, show u < n by omega, ↓reduceDIte, map_mul, ih (by omega)]
            rw [sNat_eq hl', artinRep_sigma_of_ne ⟨l, hl'⟩ (Fin.ne_of_val_ne (by
              simp [val_strand]; omega)) (Fin.ne_of_val_ne (by simp [val_strandSucc]; omega))]
        have hfix (x : Fin n) (h1 : x.1 ≠ l) (h2 : x.1 ≠ l + 1) :
            artinRep n (sNat n l) (FreeGroup.of x) = FreeGroup.of x := (sNat_eq hl').symm ▸
          artinRep_sigma_of_ne s (Fin.ne_of_val_ne ((val_strand s).symm ▸ h1))
            (Fin.ne_of_val_ne ((val_strandSucc s).symm ▸ h2))
        rw [dSweep, zero_add, map_mul, MulAut.mul_apply, ihl (by omega) j]; by_cases hj0 : j.1 = 0
        · have hs_str : (⟨l, by omega⟩ : Fin n) = strand s := Fin.ext (val_strand s).symm
          have hs_succ : strandSucc s = ⟨l + 1, hl⟩ := Fin.ext (val_strandSucc s)
          simp only [hj0, ↓reduceIte, oPref, show l < n by omega, hl, ↓reduceDIte]
          rw [sNat_eq hl', map_mul, map_mul, map_inv, ← sNat_eq hl', hsig_prod l le_rfl,
            sNat_eq hl', hs_str, artinRep_sigma_strand, hs_succ, ← hs_str]; group
        · by_cases hjl : j.1 ≤ l
          · simp only [hj0, ↓reduceIte, hjl, show j.1 ≤ l + 1 by omega]
            exact hfix _ (by dsimp; omega) (by dsimp; omega)
          · by_cases hj_eq : j.1 = l + 1
            · have hjs : j = strandSucc s := Fin.ext (by rw [val_strandSucc]; simp [s, hj_eq])
              simp only [hj0, ↓reduceIte, hjl, show j.1 ≤ l + 1 by omega]
              rw [sNat_eq hl', hjs, artinRep_sigma_strandSucc]
              exact congrArg FreeGroup.of (Fin.ext (by rw [val_strand]; simp [s]))
            · simp only [hj0, ↓reduceIte, hjl, show ¬(j.1 ≤ l + 1) by omega]
              exact hfix _ (by omega) (by omega)
    have hj (j : Fin n) : artinRep n (pHT n (k + 1)) (FreeGroup.of j) =
        if j.1 < k + 1 then oPref n (k + 1 - j.1) * (oPref n (k + 1 - 1 - j.1))⁻¹
        else FreeGroup.of j := by
      rw [pHT, map_mul, MulAut.mul_apply, hdesc k (by omega) j]; by_cases hj0 : j.1 = 0
      · simp only [hj0, ↓reduceIte, Nat.zero_lt_succ, Nat.sub_zero, Nat.add_sub_cancel, oPref,
          Nat.lt_of_succ_le hk, ↓reduceDIte]
        rw [map_mul, map_mul, map_inv, hp k le_rfl, hj_ih ⟨k, Nat.lt_of_succ_le hk⟩,
          ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl k)]
        simp only [oPref, Nat.sub_self]; group
      · by_cases hjk : j.1 < k + 1
        · simp only [hj0, ↓reduceIte, show j.1 ≤ k by omega, hjk, hj_ih, show j.1 - 1 < k by omega]
          rw [show k - (j.1 - 1) = k + 1 - j.1 by omega,
            show k - 1 - (j.1 - 1) = k + 1 - 1 - j.1 by omega]
        · simp only [hj0, ↓reduceIte, show ¬j.1 ≤ k by omega, hjk, hj_ih, show ¬j.1 < k by omega]
    refine ⟨fun r hr ↦ ?_, hj⟩
    induction r with
    | zero => simp [oPref]
    | succ r ihr =>
      simp only [oPref, show r < n by omega, ↓reduceDIte, map_mul, ihr (by omega), hj ⟨r, by omega⟩,
        show r < k + 1 by omega, ↓reduceIte]
      rw [show k + 1 - 1 - r = k + 1 - (r + 1) by omega]; group
private theorem artinRep_fTwist_zpow (n : ℕ) (r : ℤ) :
    artinRep n (garsideFullTwist n ^ r) = MulAut.conj (orderedGenProd n ^ r) := by
  have h1 : artinRep n (garsideFullTwist n) = MulAut.conj (orderedGenProd n) := by
    apply MulEquiv.toMonoidHom_injective; ext j
    obtain ⟨hp, hj_act⟩ := artinRep_pHT_spec n n le_rfl; have hj := j.isLt
    simp only [MulEquiv.coe_toMonoidHom, garsideFullTwist, sq, map_mul, MulAut.mul_apply,
      MulAut.conj_apply]
    change artinRep n (garsideHalfTwist n) (artinRep n (pHT n n) (FreeGroup.of j)) = _
    rw [hj_act j, ite_eq_left_iff.mpr fun h ↦ absurd hj h, map_mul, map_inv, garsideHalfTwist,
      hp _ (Nat.sub_le _ _), hp _ (by omega), oPref_self, show n - (n - j.1) = j.1 by omega,
      show n - (n - 1 - j.1) = j.1 + 1 by omega]; simp only [oPref, hj, ↓reduceDIte, Fin.eta]; group
  rw [map_zpow, h1, ← map_zpow]
/-- The Garside full twist is a pure braid. -/
theorem garsideFullTwist_mem_pureSubgroup (n : ℕ) : garsideFullTwist n ∈ pureSubgroup n :=
  mem_pureSubgroup_of_artinRep_eq_conj (by simpa using artinRep_fTwist_zpow n 1)

private def aSweep (n i : ℕ) : ℕ → BraidGroup n | 0 => 1 | l + 1 => aSweep n i l * sNat n (i + l)
private theorem aSweep_add (n i l₁ k : ℕ) :
    aSweep n i (l₁ + k) = aSweep n i l₁ * aSweep n (i + l₁) k := by
  induction k with
  | zero => simp [aSweep] | succ k ih => rw [← add_assoc, aSweep, ih, aSweep, add_assoc, mul_assoc]
private theorem castSuccHom_aSweep (n i l : ℕ) (h : i + l ≤ n - 1) :
    castSuccHom n (aSweep n i l) = aSweep (n + 1) i l := by
  induction l with
  | zero => simp [aSweep]
  | succ l ih =>
    rw [aSweep, aSweep, map_mul, ih (by omega)]; congr 1
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [sNat_eq (by omega), sNat_eq (by omega), castSuccHom_succ, strandIncl_sigma]; rfl
private theorem artinRep_aSweep_add {m : ℕ} (i l : ℕ) (h : i + l < m + 1) :
    artinRep (m + 1) (aSweep (m + 1) i l) (FreeGroup.of ⟨i + l, h⟩) =
      FreeGroup.of ⟨i, by omega⟩ := by
  induction l with
  | zero => simp [aSweep]
  | succ t ih =>
    have ht : i + t < (m + 1) - 1 := by omega
    rw [aSweep, sNat_eq ht, map_mul, MulAut.mul_apply, show (⟨i + (t + 1), h⟩ : Fin (m + 1)) =
        strandSucc ⟨i + t, ht⟩ from Fin.ext (by rw [val_strandSucc]; simp; omega),
      artinRep_sigma_strandSucc, show strand (n := m + 1) ⟨i + t, ht⟩ = ⟨i + t, by omega⟩ from
        Fin.ext (val_strand _), ih (by omega)]
private def htL {n : ℕ} (k : Fin n) : BraidGroup (n + 1) := aSweep (n + 1) k.1 (n - 1 - k.1) *
  sigma ⟨n - 1, by have := k.2; omega⟩ * (aSweep (n + 1) k.1 (n - 1 - k.1))⁻¹
private def pGen {n : ℕ} (k : Fin n) : BraidGroup (n + 1) := (htL k)⁻¹ ^ 2
private def pHom (n : ℕ) : FreeGroup (Fin n) →* BraidGroup (n + 1) := FreeGroup.lift pGen
private theorem pHom_mem_pure {n : ℕ} (u : FreeGroup (Fin n)) :
    pHom n u ∈ pureSubgroup (n + 1) := by
  induction u using FreeGroup.induction_on with
  | one => simp
  | of k =>
    rw [pHom, FreeGroup.lift_apply_of, show pGen k = aSweep (n + 1) k.1 (n - 1 - k.1) *
      ((sigma (n := n + 1) ⟨n - 1, by have := k.2; omega⟩)⁻¹ ^ 2) *
      (aSweep (n + 1) k.1 (n - 1 - k.1))⁻¹ by simp only [pGen, htL, sq]; group]
    exact (inferInstance : (pureSubgroup (n + 1)).Normal).conj_mem _ (by
      simpa only [sq, mul_inv_rev] using inv_mem (sigma_sq_mem_pureSubgroup _)) _
  | inv_of _ hk => rw [map_inv]; exact inv_mem hk
  | mul _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
private theorem htL_step {n : ℕ} {k : Fin n} (hk : k.1 + 1 < n) :
    htL k = sigma ⟨k.1, by omega⟩ * htL ⟨k.1 + 1, hk⟩ * (sigma ⟨k.1, by omega⟩)⁻¹ := by
  have hs : aSweep (n + 1) k.1 (n - 1 - k.1) =
      sigma ⟨k.1, by omega⟩ * aSweep (n + 1) (k.1 + 1) (n - 1 - (k.1 + 1)) := by
    simpa only [Nat.add_comm 1 _, show n - 1 - (k.1 + 1) + 1 = n - 1 - k.1 by omega, aSweep,
      one_mul, add_zero, sNat_eq (by omega : k.1 < (n + 1) - 1)] using
      aSweep_add (n + 1) k.1 1 (n - 1 - (k.1 + 1))
  rw [htL, hs, htL]; group
private theorem htL_step_val {n i : ℕ} (hi : i + 1 < n) (k k1 : Fin n) (hk : k.1 = i)
    (hk1 : k1.1 = i + 1) :
    htL k = sigma (n := n + 1) ⟨i, by omega⟩ * htL k1 * (sigma (n := n + 1) ⟨i, by omega⟩)⁻¹ := by
  have h : htL k = htL ⟨i, by omega⟩ := congrArg htL (Fin.ext hk)
  have h1 : htL k1 = htL ⟨i + 1, hi⟩ := congrArg htL (Fin.ext hk1)
  rw [h, h1]; exact htL_step hi
private theorem htL_comm_gt {n : ℕ} (r : Fin (n - 1)) (k : Fin n) (hkr : r.1 + 2 ≤ k.1) :
    Commute (sigma ⟨r.1, by omega⟩) (htL k) := by
  set r' : Fin ((n + 1) - 1) := ⟨r.1, by omega⟩
  have h1 : Commute (sigma r') (aSweep (n + 1) k.1 (n - 1 - k.1)) := by
    induction n - 1 - k.1 with
    | zero => simp [aSweep]
    | succ t ih =>
      rw [aSweep, commute_iff_eq, ← mul_assoc, ih.eq, mul_assoc, ← sNat_eq r'.2,
        sNat_comm (Or.inl (by simp [r']; omega)), mul_assoc]
  exact (h1.mul_right (sigma_mul_sigma_comm (Or.inl (by simp [r']; have := k.2; omega)))).mul_right
    h1.inv_right
private theorem htL_braid {n : ℕ} : ∀ (d : ℕ) (r : Fin (n - 1)), n - 2 - r.1 = d →
    sigma ⟨r.1, by omega⟩ * htL (strandSucc r) * sigma ⟨r.1, by omega⟩ =
      htL (strandSucc r) * sigma ⟨r.1, by omega⟩ * htL (strandSucc r)
  | 0, r, _ => by
    rw [htL, show n - 1 - (strandSucc r).1 = 0 by rw [val_strandSucc]; have := r.2; omega, aSweep,
      one_mul, inv_one, mul_one]; exact sigma_braid (Or.inl (by simp; have := r.2; omega))
  | d + 1, r, _ => by
    have hr2 : r.1 + 2 < n := by have := r.2; omega
    set r1 : Fin (n - 1) := ⟨r.1 + 1, by omega⟩; have hsr := val_strandSucc r
    have hsr1 : (strandSucc r1).1 = r.1 + 2 := (val_strandSucc r1).trans (by simp [r1])
    set a := sigma (n := n + 1) ⟨r.1, by omega⟩; set b := sigma (n := n + 1) ⟨r.1 + 1, by omega⟩
    set c := htL (strandSucc r1)
    have hstep : htL (strandSucc r) = b * c * b⁻¹ := htL_step_val (by omega) _ _ hsr hsr1
    have hbc : b * c * b = c * b * c := htL_braid d r1 (by simp [r1]; omega)
    have hy : b * c * b⁻¹ = c⁻¹ * b * c :=
      mul_left_cancel (a := c) (by rw [← mul_assoc c, ← mul_assoc c b, ← hbc]; group)
    have hac : Commute a c := htL_comm_gt r (strandSucc r1) (by rw [hsr1])
    have hab : a * b * a = b * a * b := sigma_braid (Or.inl rfl)
    rw [hstep, hy, show a * (c⁻¹ * b * c) * a = c⁻¹ * (a * b * a) * c by
      simp only [mul_assoc]; rw [← mul_assoc a c⁻¹, hac.inv_right.eq]
      simp only [mul_assoc, hac.symm.eq], hab]
    nth_rw 2 [← (by rw [mul_assoc, ← hac.symm.eq]; group : c⁻¹ * a * c = a)]; group
private theorem htL_comm_lt {n : ℕ} :
    ∀ (d : ℕ) (r : Fin (n - 1)) (k : Fin n), k.1 < r.1 → r.1 - k.1 = d →
      Commute (sigma ⟨r.1, by omega⟩) (htL k)
  | 0, _, _, _, hd => absurd hd (by omega)
  | 1, r, k, _, _ => by
    have hk2 : k.1 + 2 < n := by have := r.2; omega
    rw [commute_iff_eq, htL_step (k := k) (by omega), htL_step (k := ⟨k.1 + 1, by omega⟩) hk2]
    set a : BraidGroup (n + 1) := sigma ⟨k.1, by omega⟩
    set b : BraidGroup (n + 1) := sigma ⟨k.1 + 1, by omega⟩; set c := htL ⟨k.1 + 2, hk2⟩
    have hab : a * b * a = b * a * b := sigma_braid (Or.inl (by simp))
    have hac : Commute a c := htL_comm_gt ⟨k.1, by omega⟩ ⟨k.1 + 2, hk2⟩ (by simp)
    rw [show (sigma ⟨r.1, by omega⟩ : BraidGroup (n + 1)) = b from congrArg sigma
      (Fin.ext (by simp; omega))]; apply mul_right_cancel (b := b⁻¹)
    rw [show b * (a * (b * c * b⁻¹) * a⁻¹) * b⁻¹ = (b * a * b) * c * (b * a * b)⁻¹ by group, ← hab,
      show a * b * a * c * (a * b * a)⁻¹ = a * b * (a * c) * a⁻¹ * b⁻¹ * a⁻¹ by group, hac.eq]
    group
  | d + 2, r, k, _, _ => by
    have hk1 : k.1 + 1 < n := by have := r.2; omega
    have hc1 : Commute (sigma (n := n + 1) ⟨r.1, by omega⟩) (sigma ⟨k.1, by omega⟩) :=
      sigma_mul_sigma_comm (Or.inr (by simp; omega))
    rw [htL_step hk1]; exact (hc1.mul_right (htL_comm_lt (d + 1) r ⟨k.1 + 1, hk1⟩ (by simp; omega)
      (by simp; omega))).mul_right hc1.inv_right
private theorem castSuccHom_mul_pHom_mul_inv (n : ℕ) (b : BraidGroup n) (u : FreeGroup (Fin n)) :
    castSuccHom n b * pHom n u * (castSuccHom n b)⁻¹ = pHom n (artinRep n b u) := by
  have hsig (r : Fin (n - 1)) (k : Fin n) : castSuccHom n (sigma r) * pGen k *
      (castSuccHom n (sigma r))⁻¹ = pHom n (artinRep n (sigma r) (FreeGroup.of k)) := by
    rw [castSuccHom_sigma, pGen]; set s : BraidGroup (n + 1) := sigma ⟨r.1, by omega⟩
    have hstep : htL (strand r) = s * htL (strandSucc r) * s⁻¹ :=
      htL_step_val (by have := r.2; omega) _ _ (val_strand r) (val_strandSucc r)
    by_cases hk1 : k = strand r
    · subst hk1; rw [artinRep_sigma_strand, map_mul, map_mul, map_inv, pHom,
        FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, pGen, pGen, hstep]
      set a := s; set b' := htL (strandSucc r); set x := a * b' * a⁻¹
      have hbr : a * b' * a = b' * a * b' := htL_braid (n - 2 - r.1) r rfl
      have hyx : b' * x = a * b' := by
        simp only [x]; rw [← mul_assoc b' (a * b') a⁻¹, ← mul_assoc b' a b', ← hbr]; group
      have h1 : x * x * a = a * b' * b' := by simp only [x]; group
      have hmid : b' * (b' * a * b') * b' = a * b' * b' * x * x := by
        have h2 : b' * (b' * a * b') * b' = (a * b' * a) * (b' * x) := by
          rw [← hbr, show b' * (a * b' * a) * b' = (b' * a * b') * (a * b') by group, ← hbr, hyx]
        rw [h2, show (a * b' * a) * (b' * x) = a * b' * (a * b') * x by group, ← hyx]; group
      simp only [sq]; apply mul_left_cancel (a := b' * b' * (x * x))
      apply mul_right_cancel (b := a * (x * x))
      rw [show (b' * b' * (x * x)) * (a * (x⁻¹ * x⁻¹) * a⁻¹) * (a * (x * x)) =
        b' * b' * (x * x * a) by group, h1, show b' * b' * (a * b' * b') =
        b' * (b' * a * b') * b' by group, hmid, ← h1]; simp only [mul_inv_rev, inv_inv]; group
    · by_cases hk2 : k = strandSucc r
      · subst hk2; rw [artinRep_sigma_strandSucc, pHom, FreeGroup.lift_apply_of, pGen, hstep]
        simp only [sq]; group
      · rw [artinRep_sigma_of_ne r hk1 hk2, pHom, FreeGroup.lift_apply_of, pGen]
        have hne1 : k.1 ≠ r.1 := fun h ↦ hk1 (Fin.ext (h.trans (val_strand r).symm))
        have hne2 : k.1 ≠ r.1 + 1 := fun h ↦ hk2 (Fin.ext (h.trans (val_strandSucc r).symm))
        have hc : Commute s (htL k) := if hlt : k.1 < r.1 then
          htL_comm_lt (r.1 - k.1) r k hlt rfl else htL_comm_gt r k (by omega)
        rw [(hc.inv_right.pow_right 2).eq, mul_inv_cancel_right]
  induction b using sigma_induction_on generalizing u with
  | sigma r => exact DFunLike.congr_fun (FreeGroup.ext_hom
      ((MulAut.conj (castSuccHom n (sigma r))).toMonoidHom.comp (pHom n))
      ((pHom n).comp (artinRep n (sigma r)).toMonoidHom) fun k ↦ by simpa [pHom] using hsig r k) u
  | one => simp
  | mul _ _ hx hy => simp only [map_mul, MulAut.mul_apply]; rw [← hx, ← hy]; group
  | inv x hx =>
    have h := hx ((artinRep n x)⁻¹ u)
    rw [← MulAut.mul_apply, mul_inv_cancel, MulAut.one_apply] at h
    rw [map_inv (castSuccHom n), map_inv (artinRep n)]; nth_rw 1 [← h]; group
private def mHom (n : ℕ) : FreeGroup (Fin n) ⋊[artinRep n] BraidGroup n →* BraidGroup (n + 1) :=
  SemidirectProduct.lift (pHom n) (castSuccHom n) fun b ↦ by
    ext k; simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    exact (castSuccHom_mul_pHom_mul_inv n b (FreeGroup.of k)).symm
private def ct (n : ℕ) (k : Fin (n + 1)) : BraidGroup (n + 1) := dSweep (n + 1) k.1 (n - k.1)
private theorem ct_cast {n : ℕ} (k : Fin n) :
    ct n k.castSucc = ct n k.succ * sigma ⟨k.1, by have := k.2; omega⟩ := by
  have hadd := dSweep_add (n + 1) k.1 1 (n - (k.1 + 1))
  rw [dSweep, add_zero, dSweep, mul_one, sNat_eq (by have := k.2; omega)] at hadd
  simpa only [ct, Fin.val_castSucc, show n - k.1 = 1 + (n - (k.1 + 1)) by
    have := k.2; omega, Fin.val_succ] using hadd
private theorem ct_comm {n : ℕ} (k : Fin (n + 1)) (t : Fin n) (ht : t.1 + 1 < k.1) :
    Commute (ct n k) (sigma ⟨t.1, by omega⟩) := by
  rw [ct]; have ht_lt : t.1 < (n + 1) - 1 := by have := t.2; omega
  induction n - k.1 with
  | zero => simp [dSweep]
  | succ l ih =>
    rw [dSweep, commute_iff_eq, mul_assoc, ih.eq, ← mul_assoc, ← sNat_eq ht_lt,
      sNat_comm (Or.inr (by omega)), mul_assoc]
private theorem ct_slide {n : ℕ} (k : Fin (n + 1)) (t : Fin n) (hkt : k.1 < t.1) :
    ct n k * sigma ⟨t.1, by omega⟩ = sigma ⟨t.1 - 1, by omega⟩ * ct n k := by
  have h := (sNat_mul_dSweep (n := n + 1) (i := k.1) (k := t.1 - 1 - k.1) (len := n - k.1)
    (by have := t.2; omega) (by omega)).symm
  rwa [show k.1 + (t.1 - 1 - k.1) + 1 = t.1 by omega, show k.1 + (t.1 - 1 - k.1) = t.1 - 1 by
    omega, sNat_eq (by have := t.2; omega), sNat_eq (by have := t.2; omega)] at h
private theorem ct_sq {n : ℕ} : ∀ (d : ℕ) (k : Fin n), n - 1 - k.1 = d →
    ct n k.succ * sigma ⟨k.1, by have := k.2; omega⟩ ^ 2 * (ct n k.succ)⁻¹ ∈ (mHom n).range
  | 0, k, hd => by
    rw [show k.succ = Fin.last n from Fin.ext (by simp; have := k.2; omega), ct, Fin.val_last,
      Nat.sub_self, dSweep, one_mul, inv_one, mul_one, show sigma ⟨k.1, by have := k.2; omega⟩ ^ 2
        = (pGen k)⁻¹ by simp [pGen, htL, hd, aSweep, (Fin.ext (by simp; omega) :
          (⟨n - 1, by have := k.2; omega⟩ : Fin ((n + 1) - 1)) = ⟨k.1, by have := k.2; omega⟩)]]
    exact ⟨SemidirectProduct.inl (FreeGroup.of k)⁻¹, by simp [mHom, pHom]⟩
  | d + 1, k, hd => by
    set k1 : Fin n := ⟨k.1 + 1, by omega⟩; rw [show k.succ = k1.castSucc from rfl, ct_cast]
    set a : BraidGroup (n + 1) := sigma ⟨k.1, by omega⟩
    set b : BraidGroup (n + 1) := sigma ⟨k1.1, by omega⟩; set C := ct n k1.succ
    have hab : a * b * a = b * a * b := sigma_braid (Or.inl (by simp [k1]))
    have hconj_ab : b * a ^ 2 * b⁻¹ = a⁻¹ * b ^ 2 * a := mul_left_cancel (a := a) (by
      rw [sq, sq, show a * (b * (a * a) * b⁻¹) = (a * b * a) * a * b⁻¹ by group, hab,
        show b * a * b * a * b⁻¹ = b * (a * b * a) * b⁻¹ by group, hab]; group)
    have hc : Commute C a := ct_comm k1.succ k (by simp [k1])
    have ha : a ∈ (mHom n).range :=
      ⟨SemidirectProduct.inr (sigma ⟨k.1, by omega⟩), by simp [mHom, castSuccHom_sigma, a]⟩
    rw [show (C * b) * a ^ 2 * (C * b)⁻¹ = C * (b * a ^ 2 * b⁻¹) * C⁻¹ by group, hconj_ab,
      show C * (a⁻¹ * b ^ 2 * a) * C⁻¹ = (C * a⁻¹) * b ^ 2 * (a * C⁻¹) by group, hc.inv_right.eq,
      hc.symm.inv_right.eq, show a⁻¹ * C * b ^ 2 * (C⁻¹ * a) = a⁻¹ * (C * b ^ 2 * C⁻¹) * a by group]
    exact mul_mem (mul_mem (inv_mem ha) (ct_sq d k1 (by simp [k1]; omega))) ha
private theorem mem_range_mHom_iff (n : ℕ) (g : BraidGroup (n + 1)) :
    g ∈ (mHom n).range ↔ permHom (n + 1) g (Fin.last n) = Fin.last n := by
  have hlast (x : FreeGroup (Fin n) ⋊[artinRep n] BraidGroup n) :
      permHom (n + 1) (mHom n x) (Fin.last n) = Fin.last n := by
    simp [show mHom n x = pHom n x.left * castSuccHom n x.right from rfl,
      permHom_castSuccHom_last, mem_pureSubgroup.mp (pHom_mem_pure x.left)]
  refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ hlast x, fun hfix ↦ ?_⟩
  have hstep (k : Fin (n + 1)) (t : Fin n) :
      (∃ u ∈ (mHom n).range, ∃ j, ct n k * sigma ⟨t.1, by omega⟩ = u * ct n j) ∧
      (∃ u ∈ (mHom n).range, ∃ j, ct n k * (sigma ⟨t.1, by omega⟩)⁻¹ = u * ct n j) := by
    have hsmem : ∀ r : Fin (n - 1), (sigma ⟨r.1, by omega⟩ : BraidGroup (n + 1)) ∈ (mHom n).range :=
      fun r ↦ ⟨SemidirectProduct.inr (sigma r), by simp [mHom, castSuccHom_sigma]⟩
    by_cases hlt : t.1 + 1 < k.1
    · have hc := ct_comm k t hlt; have hm := hsmem ⟨t.1, by have := t.2; omega⟩
      exact ⟨⟨_, hm, k, hc.eq⟩, ⟨_, inv_mem hm, k, hc.inv_right.eq⟩⟩
    · by_cases heq1 : t.1 + 1 = k.1
      · obtain rfl : k = t.succ := Fin.ext (by simp; omega)
        exact ⟨⟨1, one_mem _, t.castSucc, by rw [one_mul, ct_cast t]⟩,
          ⟨_, inv_mem (ct_sq (n - 1 - t.1) t rfl), t.castSucc, by rw [ct_cast t, sq]; group⟩⟩
      · by_cases heq0 : t.1 = k.1
        · obtain rfl : k = t.castSucc := Fin.ext (by simp; omega)
          exact ⟨⟨_, ct_sq (n - 1 - t.1) t rfl, t.succ, by rw [ct_cast t, sq]; group⟩,
            ⟨1, one_mem _, t.succ, by rw [ct_cast t, one_mul]; group⟩⟩
        · have hs := ct_slide k t (by omega); have hm := hsmem ⟨t.1 - 1, by have := t.2; omega⟩
          exact ⟨⟨_, hm, k, hs⟩, ⟨_, inv_mem hm, k,
            by rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← hs, mul_inv_cancel_right]⟩⟩
  have hright (b : BraidGroup (n + 1)) : (∀ k, ∃ v ∈ (mHom n).range, ∃ j, ct n k * b = v * ct n j)
      ∧ (∀ k, ∃ v ∈ (mHom n).range, ∃ j, ct n k * b⁻¹ = v * ct n j) := by
    induction b using sigma_induction_on with
    | one => exact ⟨fun k ↦ ⟨1, one_mem _, k, by simp⟩, fun k ↦ ⟨1, one_mem _, k, by simp⟩⟩
    | sigma i => exact ⟨fun k ↦ (hstep k ⟨i.1, by omega⟩).1, fun k ↦ (hstep k ⟨i.1, by omega⟩).2⟩
    | inv _ ih => exact ⟨ih.2, fun k ↦ by simpa only [inv_inv] using ih.1 k⟩
    | mul _ _ ih₁ ih₂ =>
      refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
      · obtain ⟨v₁, hv₁, j₁, h₁⟩ := ih₁.1 k; obtain ⟨v₂, hv₂, j₂, h₂⟩ := ih₂.1 j₁
        exact ⟨v₁ * v₂, mul_mem hv₁ hv₂, j₂, by rw [← mul_assoc, h₁, mul_assoc, h₂]; group⟩
      · rw [mul_inv_rev]; obtain ⟨v₁, hv₁, j₁, h₁⟩ := ih₂.2 k; obtain ⟨v₂, hv₂, j₂, h₂⟩ := ih₁.2 j₁
        exact ⟨v₁ * v₂, mul_mem hv₁ hv₂, j₂, by rw [← mul_assoc, h₁, mul_assoc, h₂]; group⟩
  obtain ⟨v, ⟨x, rfl⟩, k, hg⟩ := (hright g).1 (Fin.last n)
  have hlast_ct : ct n (Fin.last n) = 1 := by simp [ct, dSweep]
  rw [hlast_ct, one_mul] at hg
  have hperm_ct (j : Fin (n + 1)) : permHom (n + 1) (ct n j) j = Fin.last n := by
    induction hd : n - j.1 generalizing j with
    | zero =>
      obtain rfl : j = Fin.last n := Fin.ext (by have := j.2; simp; omega); simp [ct, dSweep]
    | succ d ih =>
      set j0 : Fin n := ⟨j.1, by omega⟩
      rw [show j = j0.castSucc from rfl, ct_cast, map_mul, Equiv.Perm.mul_apply, permHom_sigma,
        transposition_eq_swap, show j0.castSucc = strand (n := n + 1) ⟨j0.1, by omega⟩ from
          Fin.ext (val_strand (n := n + 1) ⟨j0.1, by omega⟩).symm, Equiv.swap_apply_left,
        show strandSucc (n := n + 1) ⟨j0.1, by omega⟩ = j0.succ from
          Fin.ext (val_strandSucc (n := n + 1) ⟨j0.1, by omega⟩)]
      exact ih j0.succ (by simp [j0]; omega)
  have hk : k = Fin.last n := (permHom (n + 1) g).injective <| by
    rw [hfix, hg, map_mul, Equiv.Perm.mul_apply, hperm_ct, hlast]
  subst hk; exact ⟨x, by rw [hg, hlast_ct, mul_one]⟩
private theorem pureSubgroup_le_range_mHom (n : ℕ) : pureSubgroup (n + 1) ≤ (mHom n).range :=
  fun g hg ↦ by rw [mem_range_mHom_iff, mem_pureSubgroup.mp hg, Equiv.Perm.one_apply]

section Magnus
open SemidirectProduct (inl inr lift_inl lift_inr left_inl right_inl right_inr mul_left mul_right
  inv_left mk_eq_inl_mul_inr rightHom)
private abbrev MB (n : ℕ) := FreeGroup (Fin n) → Multiplicative ℤ
private def mAct (n : ℕ) : FreeGroup (Fin n) →* MulAut (MB n) where
  toFun g := ⟨⟨fun f h ↦ f (g⁻¹ * h), fun f h ↦ f (g * h), fun _ ↦ by ext; simp,
    fun _ ↦ by ext; simp⟩, fun _ _ ↦ rfl⟩
  map_one' := by ext f h; simp
  map_mul' _ _ := by ext f h; simp [mul_assoc]
private abbrev MW (n : ℕ) := MB n ⋊[mAct n] FreeGroup (Fin n)
private def mDel {n : ℕ} (u : FreeGroup (Fin n)) : MB n := fun h ↦ if h = u then ofAdd 1 else 1
private theorem mDel_inj {n : ℕ} : Function.Injective (mDel (n := n)) := by
  classical
  intro u v huv; have hu := congrFun huv u; simp only [mDel, ↓reduceIte] at hu
  split_ifs at hu with h <;> first | exact h | exact absurd (congrArg toAdd hu) (by simp)
private def mProj (n : ℕ) : FreeGroup (Fin (n + 1)) →* MW n :=
  FreeGroup.lift (Fin.lastCases (inl (mDel 1)) fun k ↦ inr (FreeGroup.of k))
private def mAut {n : ℕ} (φ : MulAut (FreeGroup (Fin n))) : MulAut (MW n) where
  toFun x := ⟨fun h ↦ x.left (φ.symm h), φ x.right⟩
  invFun x := ⟨fun h ↦ x.left (φ h), φ.symm x.right⟩
  left_inv x := SemidirectProduct.ext (by ext; simp) (by simp)
  right_inv x := SemidirectProduct.ext (by ext; simp) (by simp)
  map_mul' x y := SemidirectProduct.ext (funext fun h ↦ by
    change x.left (φ.symm h) * y.left (x.right⁻¹ * φ.symm h) =
      x.left (φ.symm h) * y.left (φ.symm ((φ x.right)⁻¹ * h))
    rw [map_mul, map_inv, MulEquiv.symm_apply_apply]) (map_mul φ x.right y.right)
private theorem mAut_inl {n : ℕ} (φ : MulAut (FreeGroup (Fin n))) (u : FreeGroup (Fin n)) :
    mAut φ (inl (mDel u)) = inl (mDel (φ u)) := SemidirectProduct.ext
  (funext fun h ↦ by simp [mAut, mDel, MulEquiv.symm_apply_eq]) (by simp [mAut])
private theorem mProj_castSucc {n : ℕ} (b : BraidGroup n) (z : FreeGroup (Fin (n + 1))) :
    mProj n (artinRep (n + 1) (castSuccHom n b) z) = mAut (artinRep n b) (mProj n z) := by
  suffices (mProj n).comp (artinRep (n + 1) (castSuccHom n b)).toMonoidHom =
      (mAut (artinRep n b)).toMonoidHom.comp (mProj n) from DFunLike.congr_fun this z
  refine FreeGroup.ext_hom _ _ <| Fin.lastCases (by simp [mProj, mAut_inl]) fun j ↦ ?_
  have hcast : ∀ w, mProj n (FreeGroup.map Fin.castSucc w) = inr w := DFunLike.congr_fun
    (FreeGroup.ext_hom ((mProj n).comp (FreeGroup.map Fin.castSucc)) inr fun i ↦ by simp [mProj])
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [← FreeGroup.map.of, artinRep_castSuccHom_map_castSucc, hcast, hcast]
  exact SemidirectProduct.ext (by funext h; simp [mAut]) (by simp [mAut])
private theorem exists_mEnd_pHom (n : ℕ) (w : FreeGroup (Fin n)) :
    ∃ E : MW n →* MW n, (∀ z, mProj n (artinRep (n + 1) (pHom n w) z) = E (mProj n z)) ∧
      (∀ u, E (inl (mDel u)) = inl (mDel (u * w⁻¹))) ∧ (∀ x, (E x).right = x.right) := by
  rcases n with _ | m
  · obtain rfl : w = 1 := by induction w using FreeGroup.induction_on with
      | one => rfl | of i => exact i.elim0 | inv_of i _ => exact i.elim0
      | mul _ _ x y => rw [x, y, one_mul]
    exact ⟨MonoidHom.id _, fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ rfl⟩
  let y : FreeGroup (Fin (m + 1)) := FreeGroup.of (Fin.last m)
  let s_top : Fin ((m + 2) - 1) := ⟨m, Nat.lt_succ_self m⟩
  have hact_d (g u) : mAct (m + 1) g (mDel u) = mDel (g * u) := by
    ext h; simp [mAct, mDel, inv_mul_eq_iff_eq_mul]
  have hconj_inl (v : MW (m + 1)) (f : MB (m + 1)) :
      v * inl f * v⁻¹ = inl (mAct (m + 1) v.right f) := SemidirectProduct.ext (funext fun h ↦ by
    simp [MulAut.inv_def, mul_comm (v.left h) _]) (by simp)
  let mkHom (s : FreeGroup (Fin (m + 1))) (d : MB (m + 1)) : MW (m + 1) →* MW (m + 1) :=
    let μ : MB (m + 1) →* MW (m + 1) := inl.comp ⟨⟨fun f h ↦ f (h * s), rfl⟩, fun _ _ ↦ rfl⟩
    let τ : FreeGroup (Fin (m + 1)) →* MW (m + 1) :=
      FreeGroup.lift fun k ↦ if k = Fin.last m then ⟨d, y⟩ else inr (FreeGroup.of k)
    SemidirectProduct.lift μ τ fun g ↦ MonoidHom.ext fun f ↦ by
      have hτr : (τ g).right = g := DFunLike.congr_fun (FreeGroup.ext_hom (rightHom.comp τ)
        (MonoidHom.id _) fun k ↦ by by_cases hk : k = Fin.last m <;> simp [τ, hk, y]) g
      change μ (mAct (m + 1) g f) = τ g * μ f * (τ g)⁻¹; dsimp only [μ, MonoidHom.comp_apply]
      rw [hconj_inl, hτr]; congr 1; funext h; simp [mAct, mul_assoc]
  have hmk_d (s d u) : mkHom s d (inl (mDel u)) = inl (mDel (u * s⁻¹)) := SemidirectProduct.ext
    (funext fun h ↦ by simp [mkHom, mDel, eq_mul_inv_iff_mul_eq]) rfl
  have hmk_inr (s d) (k : Fin (m + 1)) : mkHom s d (inr (FreeGroup.of k)) =
      if k = Fin.last m then inl d * inr y else inr (FreeGroup.of k) := by
    simp only [mkHom, lift_inr, FreeGroup.lift_apply_of]
    split_ifs <;> exact mk_eq_inl_mul_inr (G := FreeGroup (Fin (m + 1))) _ _
  have hmk_r (s d x) : (mkHom s d x).right = x.right := DFunLike.congr_fun
    (SemidirectProduct.hom_ext (MonoidHom.ext fun _ ↦ by simp [mkHom]) (FreeGroup.ext_hom _ _
      fun k ↦ by by_cases hk : k = Fin.last m <;> simp [hmk_inr, hk, y]) :
      rightHom.comp (mkHom s d) = rightHom) x
  have hmk_comp (s1 s2 d1 d2) (hs : s2 * s1 = 1) (hd : mkHom s2 d2 (inl d1 * inr y) = inr y) :
      (mkHom s2 d2).comp (mkHom s1 d1) = MonoidHom.id _ := SemidirectProduct.hom_ext
    (MonoidHom.ext fun f ↦ SemidirectProduct.ext (by funext h; simp [mkHom, mul_assoc, hs]) rfl)
    (FreeGroup.ext_hom _ _ fun k ↦ if hk : k = Fin.last m then
      by subst hk; simpa [hmk_inr, y] using hd else by simp [hmk_inr, hk])
  let sPos := mkHom y⁻¹ (mDel y * (mDel (y ^ 2))⁻¹); let sNeg := mkHom y ((mDel 1)⁻¹ * mDel y)
  let SPos : MulAut (MW (m + 1)) := MonoidHom.toMulEquiv sPos sNeg
    (hmk_comp _ _ _ _ (mul_inv_cancel y) (by
      simp only [map_mul, map_inv, hmk_d, hmk_inr, ↓reduceIte, mul_inv_cancel, sq,
        mul_inv_cancel_right, y]; ext <;> simp; abel))
    (hmk_comp _ _ _ _ (inv_mul_cancel y) (by
      simp only [map_mul, map_inv, hmk_d, hmk_inr, ↓reduceIte, inv_inv, one_mul, ← sq, y]
      ext <;> simp; abel))
  have hSPos_d (u) : SPos (inl (mDel u)) = inl (mDel (u * y)) := by
    simpa [SPos, sPos] using hmk_d y⁻¹ _ u
  have hSPos_i (z : FreeGroup (Fin (m + 2))) :
      mProj (m + 1) (artinRep (m + 2) (sigma s_top ^ 2) z) = SPos (mProj (m + 1) z) := by
    refine DFunLike.congr_fun (FreeGroup.ext_hom ((mProj (m + 1)).comp (artinRep (m + 2)
      (sigma s_top ^ 2)).toMonoidHom) (SPos.toMonoidHom.comp (mProj (m + 1))) fun j ↦ ?_) z
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, sq, map_mul, MulAut.mul_apply]
    have hR : Fin.last (m + 1) = strandSucc s_top := Fin.ext (val_strandSucc s_top).symm
    have hL : (Fin.last m).castSucc = strand s_top := Fin.ext (val_strand s_top).symm
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [hR, artinRep_sigma_strandSucc, artinRep_sigma_strand, ← hL, ← hR]
      simp only [mProj, FreeGroup.lift_apply_of, Fin.lastCases_last, Fin.lastCases_castSucc,
        map_mul, map_inv, hSPos_d, one_mul, hconj_inl, right_inr, hact_d, mul_one, y]
    · by_cases hi : i = Fin.last m
      · subst hi; nth_rw 1 [hL]; rw [artinRep_sigma_strand]; simp only [map_mul, map_inv]
        rw [artinRep_sigma_strand, artinRep_sigma_strandSucc, ← hL, ← hR]
        simp only [mProj, FreeGroup.lift_apply_of, Fin.lastCases_last, Fin.lastCases_castSucc,
          map_mul, map_inv, hconj_inl, right_inr, hact_d, mul_one]
        change _ = sPos (inr (FreeGroup.of (Fin.last m))); simp only [sPos, hmk_inr, ↓reduceIte]
        rw [show inl (mDel y) * inr y * (inl (mDel y))⁻¹ = inl (mDel y) * ((inr y : MW (m + 1)) *
            (inl (mDel y))⁻¹ * (inr y)⁻¹) * inr y by group, ← map_inv inl, hconj_inl, right_inr,
          map_inv, hact_d, ← sq, ← map_mul]
      · have h1 : i.castSucc ≠ strand s_top := Fin.ne_of_val_ne (by
          rw [val_strand]; dsimp only [s_top]; exact Fin.val_ne_of_ne hi)
        have h2 : i.castSucc ≠ strandSucc s_top := Fin.ne_of_val_ne (by
          rw [val_strandSucc, Fin.val_castSucc]; dsimp only [s_top]; have := i.isLt; omega)
        rw [artinRep_sigma_of_ne s_top h1 h2, artinRep_sigma_of_ne s_top h1 h2]
        simp [SPos, sPos, mProj, hmk_inr, hi]
  have hEk (k : Fin (m + 1)) : ∃ E : MulAut (MW (m + 1)),
      (∀ z, mProj (m + 1) (artinRep (m + 2) (pGen k)⁻¹ z) = E (mProj (m + 1) z)) ∧
      (∀ u, E (inl (mDel u)) = inl (mDel (u * FreeGroup.of k))) ∧
      (∀ x, (E x).right = x.right) := by
    let gk : BraidGroup (m + 1) := aSweep (m + 1) k.1 (m - k.1)
    have hgk : artinRep (m + 1) gk y = FreeGroup.of k := by
      rw [show y = FreeGroup.of ⟨k.1 + (m - k.1), by have := k.2; omega⟩ from
        congrArg FreeGroup.of (Fin.ext (by simp; omega)), artinRep_aSweep_add]
    have hck : (pGen k)⁻¹ = castSuccHom (m + 1) gk * (sigma s_top ^ 2) *
        (castSuccHom (m + 1) gk)⁻¹ := by
      rw [pGen, inv_pow, inv_inv, htL]
      simp only [show m + 1 - 1 - k.1 = m - k.1 by omega, show (⟨m + 1 - 1, by omega⟩ :
        Fin ((m + 2) - 1)) = s_top from Fin.ext (by simp [s_top]), gk,
        ← castSuccHom_aSweep (m + 1) k.1 (m - k.1) (by have := k.2; omega), sq]; group
    refine ⟨mAut (artinRep (m + 1) gk) * SPos * mAut (artinRep (m + 1) gk⁻¹), fun z ↦ ?_,
      fun u ↦ ?_, fun x ↦ ?_⟩
    · rw [hck, ← map_inv (castSuccHom (m + 1))]
      simp only [map_mul, MulAut.mul_apply, mProj_castSucc, hSPos_i]
    · simp only [MulAut.mul_apply, mAut_inl, hSPos_d, map_mul]
      rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply, hgk]
    · change artinRep (m + 1) gk (sPos (mAut (artinRep (m + 1) gk⁻¹) x)).right = x.right
      dsimp only [sPos]; rw [hmk_r _ _]; change artinRep (m + 1) gk (artinRep (m + 1) gk⁻¹ _) = _
      rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
  induction w using FreeGroup.induction_on with
  | one => exact ⟨MonoidHom.id _, fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ rfl⟩
  | of k =>
    obtain ⟨E, hEi, hEd, hEr⟩ := hEk k; refine ⟨E.symm.toMonoidHom, fun z ↦ ?_, fun u ↦ ?_,
      fun x ↦ by have := hEr (E.symm x); rw [E.apply_symm_apply] at this; exact this.symm⟩
    · rw [pHom, FreeGroup.lift_apply_of, eq_comm, MulEquiv.coe_toMonoidHom,
        MulEquiv.symm_apply_eq, ← hEi, ← MulAut.mul_apply, ← map_mul, inv_mul_cancel]; simp
    · rw [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_eq, hEd, inv_mul_cancel_right]
  | inv_of k _ =>
    obtain ⟨E, hEi, hEd, hEr⟩ := hEk k
    exact ⟨E.toMonoidHom, by simpa [pHom] using hEi, by simpa using hEd, hEr⟩
  | mul _ _ ih₁ ih₂ =>
    obtain ⟨E₁, hE₁_i, hE₁_d, hE₁_r⟩ := ih₁; obtain ⟨E₂, hE₂_i, hE₂_d, hE₂_r⟩ := ih₂
    exact ⟨E₁.comp E₂, fun z ↦ by simp [map_mul, MulAut.mul_apply, hE₁_i, hE₂_i],
      fun u ↦ by simp [hE₂_d, hE₁_d, mul_inv_rev, mul_assoc], fun x ↦ by simp [hE₁_r, hE₂_r]⟩
private theorem artinRep_pHom_inj (n : ℕ) :
    Function.Injective ((artinRep (n + 1)).comp (pHom n)) := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]; intro w hw
  have h1 : artinRep (n + 1) (pHom n w) (FreeGroup.of (Fin.last n)) =
      FreeGroup.of (Fin.last n) := congrArg (fun φ : MulAut _ ↦ φ (FreeGroup.of (Fin.last n))) hw
  obtain ⟨E, hE_i, hE_d, _⟩ := exists_mEnd_pHom n w; exact inv_eq_one.mp <| mDel_inj <| by
    have hp : inl (mDel w⁻¹) = mProj n (FreeGroup.of (Fin.last n)) := by
      rw [← h1, hE_i]; simpa [mProj] using (hE_d 1).symm
    simpa [mProj] using congrArg SemidirectProduct.left hp
private theorem artinRep_inj (n : ℕ) : Function.Injective (artinRep n) := by
  induction n with
  | zero =>
    have : Subsingleton (BraidGroup 0) := ⟨fun a b ↦ by
      suffices ∀ x : BraidGroup 0, x = 1 from (this a).trans (this b).symm
      intro x; induction x using sigma_induction_on with
      | sigma i => exact i.elim0 | one => rfl | mul _ _ x y => simp [x, y] | inv _ x => simp [x]⟩
    exact Function.injective_of_subsingleton (f := artinRep 0)
  | succ m ih =>
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]; intro b hb
    obtain ⟨x, rfl⟩ := pureSubgroup_le_range_mHom m
      (mem_pureSubgroup_of_artinRep_eq_conj (c := 1) (by simpa using hb))
    have hright : x.right = 1 := ih <| (MulEquiv.toMonoidHom_injective (by
      ext k; obtain ⟨E, hE_i, _, hE_r⟩ := exists_mEnd_pHom m x.left
      have hz := congrArg (fun z ↦ (mProj m z).right)
        (congrArg (fun φ : MulAut _ ↦ φ (FreeGroup.of k.castSucc)) hb)
      rw [MulAut.one_apply, show mHom m x = pHom m x.left * castSuccHom m x.right from rfl,
        map_mul, MulAut.mul_apply, hE_i, hE_r, mProj_castSucc] at hz
      simpa [mProj, mAut] using hz)).trans (map_one (artinRep m)).symm
    have hx_eq : mHom m x = pHom m x.left := by
      rw [show x = ⟨x.left, x.right⟩ from rfl, hright, mHom]; simp
    have hx_left : x.left = 1 := artinRep_pHom_inj m (by simpa [hx_eq] using hb)
    rw [hx_eq, hx_left, map_one]
end Magnus
private theorem comm_ogp_iff_zpow {n : ℕ} (hn : 2 ≤ n) (c : FreeGroup (Fin n)) :
    Commute c (orderedGenProd n) ↔ c ∈ Subgroup.zpowers (orderedGenProd n) := by
  refine ⟨fun hc ↦ ?_, fun ⟨m, hm⟩ ↦ hm ▸ Commute.zpow_left rfl m⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let f : Fin (m + 2) → FreeGroup (Fin (m + 2)) :=
    Fin.lastCases (orderedGenProd (m + 2)) fun j ↦ FreeGroup.of j.castSucc
  let g : Fin (m + 2) → FreeGroup (Fin (m + 2)) := Fin.lastCases ((FreeGroup.map Fin.castSucc
    (orderedGenProd (m + 1)))⁻¹ * FreeGroup.of (Fin.last (m + 1))) fun j ↦ FreeGroup.of j.castSucc
  have hcst (h : Fin (m + 2) → FreeGroup (Fin (m + 2)))
      (hh : ∀ j : Fin (m + 1), h j.castSucc = FreeGroup.of j.castSucc) (w) :
      FreeGroup.lift h (FreeGroup.map Fin.castSucc w) = FreeGroup.map Fin.castSucc w :=
    DFunLike.congr_fun (FreeGroup.ext_hom ((FreeGroup.lift h).comp (FreeGroup.map Fin.castSucc))
      (FreeGroup.map Fin.castSucc) fun j ↦ by simp [hh j]) w
  let e : FreeGroup (Fin (m + 2)) ≃* FreeGroup (Fin (m + 2)) := MonoidHom.toMulEquiv
    (FreeGroup.lift f) (FreeGroup.lift g) (FreeGroup.ext_hom _ _ <| Fin.lastCases (by
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, FreeGroup.lift_apply_of]
      dsimp only [f]; rw [Fin.lastCases_last, orderedGenProd_succ_castSucc, map_mul,
        hcst g (fun j ↦ by simp [g]), FreeGroup.lift_apply_of]; simp [g]) fun j ↦ by simp [f, g])
    (FreeGroup.ext_hom _ _ <| Fin.lastCases (by
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, FreeGroup.lift_apply_of]
      dsimp only [g]; rw [Fin.lastCases_last, map_mul, map_inv, FreeGroup.lift_apply_of,
        hcst f (fun j ↦ by simp [f])]; simp only [f, Fin.lastCases_last]
      rw [orderedGenProd_succ_castSucc (n := m + 1)]; group) fun j ↦ by simp [f, g])
  have he : e (FreeGroup.of (Fin.last (m + 1))) = orderedGenProd (m + 2) := by simp [e, f]
  have hcm : Commute (e.symm c) (FreeGroup.of (Fin.last (m + 1))) :=
    (commute_iff_eq _ _).mpr <| e.injective <| by simpa [map_mul, he] using hc.eq
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (FreeGroup.mem_zpowers_of_of_commute hcm)
  exact ⟨k, by dsimp only; rw [← he, ← map_zpow e _ k, hk, e.apply_symm_apply]⟩
private theorem mHom_eq_zpow_of_comm_pHom {m : ℕ} (hm2 : 2 ≤ m)
    (x : FreeGroup (Fin m) ⋊[artinRep m] BraidGroup m)
    (hcomm : ∀ u : FreeGroup (Fin m), mHom m x * pHom m u = pHom m u * mHom m x) :
    ∃ k : ℤ, x = ⟨orderedGenProd m ^ (-k), garsideFullTwist m ^ k⟩ := by
  have hp_inj := Function.Injective.of_comp (f := artinRep (m + 1)) (artinRep_pHom_inj m)
  have hconj : artinRep m x.right = MulAut.conj x.left⁻¹ := MulEquiv.ext fun u ↦ by
    have hc := hcomm u; rw [show mHom m x = pHom m x.left * castSuccHom m x.right from rfl] at hc
    have h1 : castSuccHom m x.right * pHom m u * (castSuccHom m x.right)⁻¹ =
        (pHom m x.left)⁻¹ * pHom m u * pHom m x.left :=
      mul_left_cancel (a := pHom m x.left) (by rw [← mul_assoc, ← mul_assoc, hc]; group)
    rw [castSuccHom_mul_pHom_mul_inv, ← map_inv, ← map_mul, ← map_mul] at h1
    simpa [MulAut.conj_apply] using hp_inj h1
  have hcomm_ogp : Commute x.left⁻¹ (orderedGenProd m) := (commute_iff_eq _ _).mpr <|
    eq_mul_of_mul_inv_eq <| by rw [← MulAut.conj_apply x.left⁻¹, ← hconj, artinRep_orderedGenProd]
  obtain ⟨k, hlk⟩ := Subgroup.mem_zpowers_iff.mp ((comm_ogp_iff_zpow hm2 x.left⁻¹).mp hcomm_ogp)
  have hk : x.right = garsideFullTwist m ^ k := mul_inv_eq_one.mp <| artinRep_inj m <| by
    rw [map_mul, map_inv, hconj, ← hlk, artinRep_fTwist_zpow, mul_inv_cancel, map_one]
  have hmem : (orderedGenProd m ^ k)⁻¹ * x.left⁻¹ ∈ Subgroup.center (FreeGroup (Fin m)) := by
    refine Subgroup.mem_center_iff.mpr fun g ↦ ?_
    have hg := congrArg (fun φ : MulAut _ ↦ φ g) (by rw [map_mul, map_inv, ← artinRep_fTwist_zpow,
      ← hk, hconj, inv_mul_cancel] : MulAut.conj ((orderedGenProd m ^ k)⁻¹ * x.left⁻¹) = 1)
    simp only [MulAut.conj_apply, MulAut.one_apply] at hg; nth_rw 1 [← hg]; group
  have : Nontrivial (Fin m) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.ne_of_val_ne (by simp)⟩
  rw [FreeGroup.center_eq_bot_of_nontrivial, Subgroup.mem_bot] at hmem
  exact ⟨k, SemidirectProduct.ext (by rw [← inv_inv x.left, ← inv_mul_eq_one.mp hmem, zpow_neg]) hk⟩
private theorem zpow_ogp_inv_fTwist (m : ℕ) (r : ℤ) :
    (⟨(orderedGenProd m)⁻¹, garsideFullTwist m⟩ : FreeGroup (Fin m) ⋊[artinRep m] BraidGroup m) ^ r
      = ⟨orderedGenProd m ^ (-r), garsideFullTwist m ^ r⟩ := by
  let φ : Multiplicative ℤ →* FreeGroup (Fin m) ⋊[artinRep m] BraidGroup m :=
    ⟨⟨fun k ↦ ⟨orderedGenProd m ^ (-toAdd k), garsideFullTwist m ^ toAdd k⟩, by ext <;> simp⟩,
      fun a b ↦ SemidirectProduct.ext (by
        simp only [toAdd_mul, neg_add, zpow_add, SemidirectProduct.mul_left, artinRep_fTwist_zpow,
          MulAut.conj_apply]; group) (zpow_add _ _ _)⟩
  have hφ1 : φ (ofAdd 1) = ⟨(orderedGenProd m)⁻¹, garsideFullTwist m⟩ := by ext <;> simp [φ]
  rw [← hφ1, ← map_zpow]; exact SemidirectProduct.ext
    (by change orderedGenProd m ^ (-toAdd (ofAdd 1 ^ r)) = _; simp)
    (by change garsideFullTwist m ^ toAdd (ofAdd 1 ^ r) = _; simp)
private theorem fTwist_succ_eq_mHom {m : ℕ} (hm2 : 2 ≤ m) :
    garsideFullTwist (m + 1) = mHom m ⟨(orderedGenProd m)⁻¹, garsideFullTwist m⟩ := by
  obtain ⟨xft, hxft⟩ := pureSubgroup_le_range_mHom m (garsideFullTwist_mem_pureSubgroup (m + 1))
  obtain ⟨kft, hkft⟩ := mHom_eq_zpow_of_comm_pHom hm2 xft fun u ↦ by
    rw [hxft]; exact (Subgroup.mem_center_iff.mp (garsideFullTwist_mem_center (m + 1)) _).symm
  have hw_of (k) (i : Fin k) : artinBraidWrithe (pGen i) = -2 := by simp [pGen, htL]
  have hw_prod (k : ℕ) : artinBraidWrithe (pHom k (orderedGenProd k)) = -2 * (k : ℤ) := by
    induction k with
    | zero => simp [orderedGenProd_zero]
    | succ k ih =>
      have hmap (w : FreeGroup (Fin k)) : artinBraidWrithe (pHom (k + 1)
          (FreeGroup.map Fin.castSucc w)) = artinBraidWrithe (pHom k w) := by
        induction w using FreeGroup.induction_on with
        | one => simp | of _ => simp [pHom, hw_of] | inv_of _ _ => simp [pHom, hw_of]
        | mul _ _ hx hy => simp [hx, hy]
      rw [orderedGenProd_succ_castSucc, map_mul, artinBraidWrithe_mul, hmap, ih, pHom,
        FreeGroup.lift_apply_of, hw_of]; push_cast; ring
  have hz0 : artinBraidWrithe (mHom m ⟨(orderedGenProd m)⁻¹, garsideFullTwist m⟩) =
      2 * (Nat.choose (m + 1) 2 : ℤ) := by
    rw [show mHom m ⟨(orderedGenProd m)⁻¹, garsideFullTwist m⟩ = pHom m (orderedGenProd m)⁻¹ *
        castSuccHom m (garsideFullTwist m) from rfl, artinBraidWrithe_mul, map_inv,
      artinBraidWrithe_inv, hw_prod, artinBraidWrithe_def (castSuccHom m _),
      exponentSum_castSuccHom, ← artinBraidWrithe_def, artinBraidWrithe_garsideFullTwist,
      show (Nat.choose (m + 1) 2 : ℤ) = (Nat.choose m 2 : ℤ) + m by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, add_comm]]; ring
  have hft : artinBraidWrithe (mHom m ⟨orderedGenProd m ^ (-kft), garsideFullTwist m ^ kft⟩) =
      2 * (Nat.choose (m + 1) 2 : ℤ) := by rw [← hkft, hxft, artinBraidWrithe_garsideFullTwist]
  rw [← zpow_ogp_inv_fTwist m kft, map_zpow, artinBraidWrithe_zpow, hz0] at hft
  obtain rfl : kft = 1 := mul_right_cancel₀
    (by have := Nat.choose_pos (show 2 ≤ m + 1 by omega); omega) (hft.trans (one_mul _).symm)
  rw [← hxft, hkft]; simp
private theorem center_eq_zpowers_fTwist {n : ℕ} (hn : 3 ≤ n) :
    Subgroup.center (BraidGroup n) = Subgroup.zpowers (garsideFullTwist n) := by
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr (garsideFullTwist_mem_center n))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; intro b hb
  have hfix_last : permHom (m + 1) b (Fin.last m) = Fin.last m := by
    by_contra hne; let k := permHom (m + 1) b (Fin.last m)
    have hk_lt : k.1 < m := by have := k.2; have h := Fin.val_ne_of_ne hne; simp at h; omega
    let s : Fin ((m + 1) - 1) := ⟨if k.1 = 0 then 0 else k.1 - 1, by split_ifs <;> omega⟩
    have hs_last : transposition s (Fin.last m) = Fin.last m := transposition_eq_swap s ▸
      Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by
        rw [val_strand, Fin.val_last]; dsimp only [s]; split_ifs <;> omega)) (Fin.ne_of_val_ne (by
        rw [val_strandSucc, Fin.val_last]; dsimp only [s]; split_ifs <;> omega))
    have hs_move : transposition s k ≠ k := by
      rw [transposition_eq_swap]; by_cases hk0 : k.1 = 0
      · rw [show k = strand s from Fin.ext (by rw [val_strand]; simp [s, hk0]),
          Equiv.swap_apply_left]; exact (strand_ne_strandSucc s).symm
      · rw [show k = strandSucc s from Fin.ext (by rw [val_strandSucc]; simp [s, hk0]; omega),
          Equiv.swap_apply_right]; exact strand_ne_strandSucc s
    have happ := congrArg (fun π : Equiv.Perm (Fin (m + 1)) ↦ π (Fin.last m)) (by
      rw [← permHom_sigma, ← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hb (sigma s)] :
      transposition s * permHom (m + 1) b = permHom (m + 1) b * transposition s)
    simp only [Equiv.Perm.mul_apply, hs_last] at happ; exact hs_move happ
  obtain ⟨xb, hxb⟩ := (mem_range_mHom_iff m b).mpr hfix_last
  obtain ⟨kb, hkb⟩ := mHom_eq_zpow_of_comm_pHom (by omega) xb fun u ↦ by
    rw [hxb]; exact (Subgroup.mem_center_iff.mp hb (pHom m u)).symm
  exact Subgroup.mem_zpowers_iff.mpr ⟨kb, by
    rw [fTwist_succ_eq_mHom (by omega), ← map_zpow, zpow_ogp_inv_fTwist m kb, ← hkb, hxb]⟩
end GarsideAndCenter

/-- Chow–Garside center and conjugation theorem for `n ≥ 3`. -/
theorem garsideFundamentalDelta_centerSq {n : ℕ} (hn : 3 ≤ n) :
    garsideHalfTwist n ^ 2 = garsideFullTwist n ∧
    garsideFullTwist n ∈ Subgroup.center (BraidGroup n) ∧
    Subgroup.center (BraidGroup n) = Subgroup.zpowers (garsideHalfTwist n ^ 2) ∧
    ∀ i : Fin (n - 1), garsideHalfTwist n * sigma i * (garsideHalfTwist n)⁻¹ = sigma i.rev :=
  ⟨(garsideFullTwist_eq_sq n).symm, garsideFullTwist_mem_center n,
    center_eq_zpowers_fTwist hn, garsideHalfTwist_conj_sigma n⟩
/-- Explicit `B₃` specialization of the Garside fundamental element. -/
theorem garsideFundamentalDelta_three : garsideHalfTwist 3 = sigma (n := 3) 0 * sigma (n := 3) 1 *
    sigma (n := 3) 0 ∧ Subgroup.center (BraidGroup 3) = Subgroup.zpowers (garsideHalfTwist 3 ^ 2) ∧
    garsideHalfTwist 3 ∉ Subgroup.center (BraidGroup 3) := by
  refine ⟨garsideHalfTwist_three, (garsideFundamentalDelta_centerSq (n := 3) le_rfl).2.2.1,
    fun h ↦ ?_⟩
  have hc := Subgroup.mem_center_iff.mp h (sigma (0 : Fin 2))
  rw [garsideHalfTwist_mul_sigma, show (0 : Fin 2).rev = 1 from rfl] at hc
  have hp := congrArg (fun b ↦ (permHom 3 b 0 : ℕ)) (mul_right_cancel hc)
  simp [permHom_sigma, val_transposition_apply] at hp

/-! ### 5. Explicit `B₃` Matrices and Non-Vacuity Witnesses -/

/-- Explicit `2 × 2` reduced Burau matrix of `σ₀` in `B₃` over `R[T;T⁻¹]`. -/
theorem reducedBurauMatrix_three_sigma_zero {R : Type*} [CommRing R] : reducedBurauMatrix (R := R)
    (sigma (n := 3) 0) = !![-(T 1 : R[T;T⁻¹]), (T 1 : R[T;T⁻¹]); 0, 1] := by
  rw [reducedBurauMatrix_sigma]; exact reducedBurauColMatrix_three_zero (T 1 : R[T;T⁻¹])
/-- Explicit `2 × 2` reduced Burau matrix of `σ₁` in `B₃` over `R[T;T⁻¹]`. -/
theorem reducedBurauMatrix_three_sigma_one {R : Type*} [CommRing R] : reducedBurauMatrix (R := R)
    (sigma (n := 3) 1) = !![1, 0; 1, -(T 1 : R[T;T⁻¹])] := by
  rw [reducedBurauMatrix_sigma]; exact reducedBurauColMatrix_three_one (T 1 : R[T;T⁻¹])
/-- Non-triviality witness for `artinBraidRel` on `B₃`: `artinBraidRel` holds and `σ₀ ≠ σ₁`. -/
theorem artinBraidRel_sigma_three_nontrivial :
    artinBraidRel 3 (sigma (n := 3)) ∧ sigma (n := 3) 0 ≠ sigma (n := 3) 1 := by
  refine ⟨artinBraidRel_sigma 3, fun h ↦ ?_⟩; have hp := congrArg (fun b ↦ (permHom 3 b 0 : ℕ)) h
  simp [permHom_sigma, val_transposition_apply] at hp
/-- Pure-braid separation witness in `B₃`: `σ₀² ∈ P₃` while `σ₀ ∉ P₃`. -/
theorem pureSubgroup_three_nontrivial :
    sigma (n := 3) 0 ^ 2 ∈ pureSubgroup 3 ∧ sigma (n := 3) 0 ∉ pureSubgroup 3 :=
  ⟨sigma_sq_mem_pureSubgroup (n := 3) 0, sigma_not_mem_pureSubgroup (n := 3) 0⟩
/-- Separation witness for the reduced Burau representation on `B₃`: `B̄₃(σ₀) ≠ B̄₃(σ₁)`. -/
theorem reducedBurauMatrix_sigma_zero_ne_sigma_one_B3 : reducedBurauMatrix (R := ℤ)
    (sigma (n := 3) 0) ≠ reducedBurauMatrix (R := ℤ) (sigma (n := 3) 1) := by
  intro h; have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹] ↦ M 1 0) h
  rw [reducedBurauMatrix_three_sigma_zero, reducedBurauMatrix_three_sigma_one] at h10; simp at h10
/-- Non-triviality witness for the Garside half-twist on `3` strands: `Δ₃ ≠ 1`. -/
theorem garsideHalfTwist_three_ne_one : garsideHalfTwist 3 ≠ 1 := by
  simpa only [zpow_one] using hTwist_zpow_ne_one (n := 3) (by decide) one_ne_zero
/-- Non-triviality witness for the Garside full twist on `3` strands: `Δ₃² ≠ 1`. -/
theorem garsideFullTwist_three_ne_one : garsideFullTwist 3 ≠ 1 := by
  rw [garsideFullTwist, ← zpow_natCast]; exact hTwist_zpow_ne_one (n := 3) (by decide) (by norm_num)

end KnotTheory.BraidSeifertHomfly
