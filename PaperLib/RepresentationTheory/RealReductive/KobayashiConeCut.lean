module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Finiteness.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kobayashi's Asymptotic K-Cone Criterion and Unitary Discrete Branching

Develops Toshiyuki Kobayashi's microlocal asymptotic K-support criterion for `K'`-admissibility
and algebraic discrete decomposability of restricted cohomologically induced representations
`A_𝔮(λ)|_{G'}` for unitary reductive pairs `U(p₀, q₀) ≤ U(p₁, q₁)` (Kobayashi 1994,
*Invent. Math.* 117, Theorem 1.2, and 1998, *Invent. Math.* 131, Theorem 4.1, *Ann. of Math.* (2)
147, Theorem 4.1), covering signature Cartan involutions, dual compact projections, pointed
asymptotic K-cones, Blattner multiplicity fibers, separating hyperplanes, corank-one universal
decomposability, and converse ray obstructions for bistrict unitary rank inequalities.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace RepresentationTheory.RealReductive.KobayashiConeCut

/-! ### 1. Indefinite Unitary Signature, Cartan Involution, and Noncompact Root Vectors -/

/-- Indefinite Hermitian signature vector `(+1, …, +1, -1, …, -1)` on `Fin p₁ ⊕ Fin q₁`. -/
def signatureDiag (p₁ q₁ : ℕ) (R : Type*) [Ring R] : Fin p₁ ⊕ Fin q₁ → R :=
  Sum.elim (fun _ => (1 : R)) (fun _ => (-1 : R))

/-- Evaluation of `signatureDiag` on a positive-definite block index `Sum.inl i`. -/
@[scoped simp]
theorem signatureDiag_inl (p₁ q₁ : ℕ) (R : Type*) [Ring R] (i : Fin p₁) :
    signatureDiag p₁ q₁ R (Sum.inl i) = 1 := rfl

/-- Evaluation of `signatureDiag` on a negative-definite block index `Sum.inr j`. -/
@[scoped simp]
theorem signatureDiag_inr (p₁ q₁ : ℕ) (R : Type*) [Ring R] (j : Fin q₁) :
    signatureDiag p₁ q₁ R (Sum.inr j) = -1 := rfl

/-- Every coordinate entry of `signatureDiag` squares to `1`. -/
theorem signatureDiag_mul_self (p₁ q₁ : ℕ) (R : Type*) [Ring R] (k : Fin p₁ ⊕ Fin q₁) :
    signatureDiag p₁ q₁ R k * signatureDiag p₁ q₁ R k = 1 :=
  Sum.casesOn k (fun _ => by simp [signatureDiag]) (fun _ => by simp [signatureDiag])

/-- Diagonal indefinite unitary signature matrix `I_{p₁,q₁}` on `Fin p₁ ⊕ Fin q₁`. -/
def signatureMatrix (p₁ q₁ : ℕ) (R : Type*) [Ring R] :
    Matrix (Fin p₁ ⊕ Fin q₁) (Fin p₁ ⊕ Fin q₁) R :=
  Matrix.diagonal (signatureDiag p₁ q₁ R)

/-- The indefinite signature matrix `I_{p₁,q₁}` is involutory: `I_{p₁,q₁}^2 = 1`. -/
theorem signatureMatrix_mul_self (p₁ q₁ : ℕ) (R : Type*) [Ring R] :
    signatureMatrix p₁ q₁ R * signatureMatrix p₁ q₁ R = 1 := by
  have hdiag : (fun k => signatureDiag p₁ q₁ R k * signatureDiag p₁ q₁ R k) = fun _ => 1 :=
    funext (signatureDiag_mul_self p₁ q₁ R)
  rw [signatureMatrix, Matrix.diagonal_mul_diagonal, hdiag, Matrix.diagonal_one]

/-- Determinant formula `det(I_{p₁,q₁}) = (-1)^{q₁}` and unit invertibility of the determinant. -/
theorem det_signatureMatrix (p₁ q₁ : ℕ) (R : Type*) [CommRing R] :
    (signatureMatrix p₁ q₁ R).det = (-1 : R) ^ q₁ ∧ IsUnit (signatureMatrix p₁ q₁ R).det := by
  have hdet : (signatureMatrix p₁ q₁ R).det = (-1 : R) ^ q₁ := by
    rw [signatureMatrix, Matrix.det_diagonal, Fintype.prod_sum_type]
    simp [signatureDiag]
  exact ⟨hdet, hdet ▸ IsUnit.pow q₁ isUnit_neg_one⟩

/-- Cartan involution `θ(X) = I_{p₁,q₁} X I_{p₁,q₁}` as an `R`-linear map on matrices. -/
def cartanInvolution (p₁ q₁ : ℕ) (R : Type*) [CommRing R] :
    Matrix (Fin p₁ ⊕ Fin q₁) (Fin p₁ ⊕ Fin q₁) R →ₗ[R]
      Matrix (Fin p₁ ⊕ Fin q₁) (Fin p₁ ⊕ Fin q₁) R where
  toFun X := signatureMatrix p₁ q₁ R * X * signatureMatrix p₁ q₁ R
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by simp

/-- Entrywise formula `θ(X)_{a,b} = s_a * X_{a,b} * s_b` for `cartanInvolution`. -/
theorem cartanInvolution_apply (p₁ q₁ : ℕ) (R : Type*) [CommRing R]
    (X : Matrix (Fin p₁ ⊕ Fin q₁) (Fin p₁ ⊕ Fin q₁) R) (a b : Fin p₁ ⊕ Fin q₁) :
    cartanInvolution p₁ q₁ R X a b =
      signatureDiag p₁ q₁ R a * X a b * signatureDiag p₁ q₁ R b := by
  change (Matrix.diagonal (signatureDiag p₁ q₁ R) * X *
    Matrix.diagonal (signatureDiag p₁ q₁ R)) a b = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Block action of `cartanInvolution`: fixes compact blocks and negates noncompact blocks. -/
theorem cartanInvolution_blocks (p₁ q₁ : ℕ) (R : Type*) [CommRing R]
    (X : Matrix (Fin p₁ ⊕ Fin q₁) (Fin p₁ ⊕ Fin q₁) R) (i i' : Fin p₁) (j j' : Fin q₁) :
    cartanInvolution p₁ q₁ R X (Sum.inl i) (Sum.inl i') = X (Sum.inl i) (Sum.inl i') ∧
      cartanInvolution p₁ q₁ R X (Sum.inr j) (Sum.inr j') = X (Sum.inr j) (Sum.inr j') ∧
      cartanInvolution p₁ q₁ R X (Sum.inl i) (Sum.inr j) = -X (Sum.inl i) (Sum.inr j) ∧
      cartanInvolution p₁ q₁ R X (Sum.inr j) (Sum.inl i) = -X (Sum.inr j) (Sum.inl i) := by
  simp [cartanInvolution_apply, signatureDiag]

/-- `cartanInvolution` is an involution: `θ(θ(X)) = X`. -/
theorem cartanInvolution_involutive (p₁ q₁ : ℕ) (R : Type*) [CommRing R]
    (X : Matrix (Fin p₁ ⊕ Fin q₁) (Fin p₁ ⊕ Fin q₁) R) :
    cartanInvolution p₁ q₁ R (cartanInvolution p₁ q₁ R X) = X := by
  ext a b
  simp only [cartanInvolution_apply]
  have h := fun k => signatureDiag_mul_self p₁ q₁ R k
  calc signatureDiag p₁ q₁ R a *
        (signatureDiag p₁ q₁ R a * X a b * signatureDiag p₁ q₁ R b) * signatureDiag p₁ q₁ R b
      = (signatureDiag p₁ q₁ R a * signatureDiag p₁ q₁ R a) * X a b *
          (signatureDiag p₁ q₁ R b * signatureDiag p₁ q₁ R b) := by ring
    _ = X a b := by simp [h]

/-- `cartanInvolution` is a Lie algebra automorphism with respect to matrix commutator. -/
theorem cartanInvolution_commutator (p₁ q₁ : ℕ) (R : Type*) [CommRing R]
    (X Y : Matrix (Fin p₁ ⊕ Fin q₁) (Fin p₁ ⊕ Fin q₁) R) :
    cartanInvolution p₁ q₁ R (X * Y - Y * X) =
      cartanInvolution p₁ q₁ R X * cartanInvolution p₁ q₁ R Y -
        cartanInvolution p₁ q₁ R Y * cartanInvolution p₁ q₁ R X := by
  have hmul : ∀ A B : Matrix (Fin p₁ ⊕ Fin q₁) (Fin p₁ ⊕ Fin q₁) R,
      cartanInvolution p₁ q₁ R (A * B) =
        cartanInvolution p₁ q₁ R A * cartanInvolution p₁ q₁ R B := fun A B => by
    dsimp [cartanInvolution]
    calc signatureMatrix p₁ q₁ R * (A * B) * signatureMatrix p₁ q₁ R
        = signatureMatrix p₁ q₁ R * A *
            (signatureMatrix p₁ q₁ R * signatureMatrix p₁ q₁ R) * B *
            signatureMatrix p₁ q₁ R := by simp [signatureMatrix_mul_self, Matrix.mul_assoc]
      _ = _ := by simp [Matrix.mul_assoc]
  rw [map_sub, hmul X Y, hmul Y X]

/-- Compact diagonal Cartan matrix `diag(h.1, h.2)` for `h ∈ (Fin p₁ → R) × (Fin q₁ → R)`. -/
def compactDiag {p₁ q₁ : ℕ} {R : Type*} [Zero R] (h : (Fin p₁ → R) × (Fin q₁ → R)) :
    Matrix (Fin p₁ ⊕ Fin q₁) (Fin p₁ ⊕ Fin q₁) R :=
  Matrix.diagonal (Sum.elim h.1 h.2)

/-- Every compact Cartan matrix `compactDiag h` is fixed by `cartanInvolution`. -/
theorem cartanInvolution_compactDiag {p₁ q₁ : ℕ} {R : Type*} [CommRing R]
    (h : (Fin p₁ → R) × (Fin q₁ → R)) :
    cartanInvolution p₁ q₁ R (compactDiag h) = compactDiag h := by
  ext a b
  rw [cartanInvolution_apply, compactDiag]
  by_cases hab : a = b
  · subst hab
    rw [mul_assoc, mul_comm (Matrix.diagonal _ a a), ← mul_assoc, signatureDiag_mul_self, one_mul]
  · simp [Matrix.diagonal_apply_ne _ hab]

/-- Canonical bilinear pairing on `(Fin p₁ → R) × (Fin q₁ → R)` summing over both blocks. -/
def torusPairing {p₁ q₁ : ℕ} {R : Type*} [CommRing R] (w h : (Fin p₁ → R) × (Fin q₁ → R)) : R :=
  (∑ i : Fin p₁, w.1 i * h.1 i) + (∑ j : Fin q₁, w.2 j * h.2 j)

/-- Linearity of `torusPairing` in the left weight argument. -/
theorem torusPairing_add_left {p₁ q₁ : ℕ} {R : Type*} [CommRing R]
    (w₁ w₂ h : (Fin p₁ → R) × (Fin q₁ → R)) :
    torusPairing (w₁ + w₂) h = torusPairing w₁ h + torusPairing w₂ h := by
  simp only [torusPairing, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul,
    Finset.sum_add_distrib]
  ring

/-- Scalar linearity of `torusPairing` in the left weight argument. -/
theorem torusPairing_smul_left {p₁ q₁ : ℕ} {R : Type*} [CommRing R]
    (c : R) (w h : (Fin p₁ → R) × (Fin q₁ → R)) :
    torusPairing (c • w) h = c * torusPairing w h := by
  simp only [torusPairing, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    mul_assoc, ← Finset.mul_sum]
  ring

/-- Negation in the left weight argument of `torusPairing`. -/
theorem torusPairing_neg_left {p₁ q₁ : ℕ} {R : Type*} [CommRing R]
    (w h : (Fin p₁ → R) × (Fin q₁ → R)) : torusPairing (-w) h = -torusPairing w h := by
  simpa using torusPairing_smul_left (-1 : R) w h

/-- Finite-sum linearity of `torusPairing` in the left weight argument. -/
theorem torusPairing_sum_left {p₁ q₁ : ℕ} {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (f : ι → (Fin p₁ → R) × (Fin q₁ → R)) (h : (Fin p₁ → R) × (Fin q₁ → R)) :
    torusPairing (∑ x ∈ s, f x) h = ∑ x ∈ s, torusPairing (f x) h := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [torusPairing]
  | @insert a s ha ih => rw [Finset.sum_insert ha, torusPairing_add_left, ih, Finset.sum_insert ha]

/-- Signed noncompact root vector `±(e_i - f_j) ∈ (Fin p₁ → R) × (Fin q₁ → R)` indexed by `r`. -/
def noncompactRoot {p₁ q₁ : ℕ} (R : Type*) [Ring R]
    (r : Bool × Fin p₁ × Fin q₁) : (Fin p₁ → R) × (Fin q₁ → R) :=
  if r.1 then (Pi.single r.2.1 (1 : R), -Pi.single r.2.2 (1 : R))
  else (-Pi.single r.2.1 (1 : R), Pi.single r.2.2 (1 : R))

/-- Pairing a signed noncompact root `r` with a Cartan vector `h` yields `±(h_i - h'_j)`. -/
@[scoped simp]
theorem torusPairing_noncompactRoot {p₁ q₁ : ℕ} {R : Type*} [CommRing R]
    (r : Bool × Fin p₁ × Fin q₁) (h : (Fin p₁ → R) × (Fin q₁ → R)) :
    torusPairing (noncompactRoot R r) h =
      if r.1 then h.1 r.2.1 - h.2 r.2.2 else h.2 r.2.2 - h.1 r.2.1 := by
  rcases r with ⟨b, i, j⟩
  cases b
  · simp [noncompactRoot, torusPairing, Pi.single_apply, sub_eq_neg_add]
  · simp [noncompactRoot, torusPairing, Pi.single_apply, sub_eq_add_neg]

/-- Flipping the sign component `!r.1` negates `noncompactRoot R r`. -/
theorem noncompactRoot_flip {p₁ q₁ : ℕ} (R : Type*) [Ring R] (r : Bool × Fin p₁ × Fin q₁) :
    noncompactRoot R (!r.1, r.2.1, r.2.2) = -noncompactRoot R r := by
  rcases r with ⟨b, i, j⟩
  cases b
  · exact Prod.ext (funext fun _ => by simp [noncompactRoot])
      (funext fun _ => by simp [noncompactRoot])
  · exact Prod.ext (funext fun _ => by simp [noncompactRoot])
      (funext fun _ => by simp [noncompactRoot])

/-- Every signed noncompact root vector `noncompactRoot R r` is nonzero over a nontrivial ring. -/
theorem noncompactRoot_ne_zero {p₁ q₁ : ℕ} (R : Type*) [Ring R] [Nontrivial R]
    (r : Bool × Fin p₁ × Fin q₁) : noncompactRoot R r ≠ 0 := by
  intro hzero
  rcases r with ⟨b, i, j⟩
  cases b
  · simpa [noncompactRoot] using congr_fun (congr_arg Prod.snd hzero) j
  · simpa [noncompactRoot] using congr_fun (congr_arg Prod.fst hzero) i

/-- Elementary off-diagonal noncompact root matrix `E_r` in `Matrix (Fin p₁ ⊕ Fin q₁) _ R`. -/
def rootMatrix (p₁ q₁ : ℕ) (R : Type*) [Zero R] [One R] (r : Bool × Fin p₁ × Fin q₁) :
    Matrix (Fin p₁ ⊕ Fin q₁) (Fin p₁ ⊕ Fin q₁) R :=
  if r.1 then Matrix.single (Sum.inl r.2.1) (Sum.inr r.2.2) 1
  else Matrix.single (Sum.inr r.2.2) (Sum.inl r.2.1) 1

private theorem rootMatrix_apply_of_ne {p₁ q₁ : ℕ} (R : Type*) [Zero R] [One R]
    (b : Bool) (i : Fin p₁) (j : Fin q₁) (a c : Fin p₁ ⊕ Fin q₁)
    (hne : ¬(if b then a = Sum.inl i ∧ c = Sum.inr j else a = Sum.inr j ∧ c = Sum.inl i)) :
    rootMatrix p₁ q₁ R (b, i, j) a c = 0 := by
  cases b
  · simp only [rootMatrix, Bool.false_eq_true, ↓reduceIte, Matrix.single, Matrix.of_apply]
    exact ite_eq_right_iff.2 fun ⟨h1, h2⟩ => False.elim (hne ⟨h1.symm, h2.symm⟩)
  · simp only [rootMatrix, ↓reduceIte, Matrix.single, Matrix.of_apply]
    exact ite_eq_right_iff.2 fun ⟨h1, h2⟩ => False.elim (hne ⟨h1.symm, h2.symm⟩)

/-- Every noncompact root matrix `rootMatrix p₁ q₁ R r` lies in the `-1`-eigenspace `𝔭_ℂ`. -/
theorem cartanInvolution_rootMatrix (p₁ q₁ : ℕ) (R : Type*) [CommRing R]
    (r : Bool × Fin p₁ × Fin q₁) :
    cartanInvolution p₁ q₁ R (rootMatrix p₁ q₁ R r) = -rootMatrix p₁ q₁ R r := by
  rcases r with ⟨b, i, j⟩
  ext a c
  rw [cartanInvolution_apply, Matrix.neg_apply]
  by_cases hac : if b then a = Sum.inl i ∧ c = Sum.inr j else a = Sum.inr j ∧ c = Sum.inl i
  · cases b
    · simp [hac.1, hac.2, rootMatrix]
    · simp [hac.1, hac.2, rootMatrix]
  · rw [rootMatrix_apply_of_ne R b i j a c hac]
    ring

/-- Adjoint root-eigenvalue identity `[compactDiag h, rootMatrix r] = ⟨β_r, h⟩ • rootMatrix r`. -/
theorem commutator_compactDiag_rootMatrix {p₁ q₁ : ℕ} {R : Type*} [CommRing R]
    (h : (Fin p₁ → R) × (Fin q₁ → R)) (r : Bool × Fin p₁ × Fin q₁) :
    compactDiag h * rootMatrix p₁ q₁ R r - rootMatrix p₁ q₁ R r * compactDiag h =
      torusPairing (noncompactRoot R r) h • rootMatrix p₁ q₁ R r := by
  rcases r with ⟨b, i, j⟩
  ext a c
  rw [Matrix.sub_apply, compactDiag, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.smul_apply, smul_eq_mul, torusPairing_noncompactRoot]
  by_cases hac : if b then a = Sum.inl i ∧ c = Sum.inr j else a = Sum.inr j ∧ c = Sum.inl i
  · cases b
    · simp [hac.1, hac.2, rootMatrix]
    · simp [hac.1, hac.2, rootMatrix]
  · rw [rootMatrix_apply_of_ne R b i j a c hac]
    ring

/-! ### 2. Subpair Embeddings, Compact Dual Projection, and Complementary Kernel -/

/-- Block-coordinate maps `(Fin p₀ → Fin p₁)` and `(Fin q₀ → Fin q₁)` for unitary subpairs. -/
structure SubpairMap (p₀ q₀ p₁ q₁ : ℕ) where
  /-- Coordinate map from the `p₀`-block into the ambient `p₁`-block. -/
  posIdx : Fin p₀ → Fin p₁
  /-- Coordinate map from the `q₀`-block into the ambient `q₁`-block. -/
  negIdx : Fin q₀ → Fin q₁

/-- Well-formedness of a reductive unitary subpair: `1 ≤ p₀ + q₀` and blockwise injectivity. -/
def IsInjectiveSubpair {p₀ q₀ p₁ q₁ : ℕ} (emb : SubpairMap p₀ q₀ p₁ q₁) : Prop :=
  1 ≤ p₀ + q₀ ∧ Function.Injective emb.posIdx ∧ Function.Injective emb.negIdx

/-- Any `IsInjectiveSubpair` forces signature inequalities `p₀ ≤ p₁` and `q₀ ≤ q₁`. -/
theorem rank_le_of_isInjectiveSubpair {p₀ q₀ p₁ q₁ : ℕ} {emb : SubpairMap p₀ q₀ p₁ q₁}
    (hemb : IsInjectiveSubpair emb) : p₀ ≤ p₁ ∧ q₀ ≤ q₁ :=
  ⟨by simpa using Fintype.card_le_of_injective emb.posIdx hemb.2.1,
    by simpa using Fintype.card_le_of_injective emb.negIdx hemb.2.2⟩

/-- Canonical upper-left block inclusion `Fin.castLE hp` and `Fin.castLE hq`. -/
def standardSubpair {p₀ q₀ p₁ q₁ : ℕ} (hp : p₀ ≤ p₁) (hq : q₀ ≤ q₁) : SubpairMap p₀ q₀ p₁ q₁ :=
  ⟨Fin.castLE hp, Fin.castLE hq⟩

/-- `standardSubpair hp hq` satisfies `IsInjectiveSubpair` whenever `1 ≤ p₀ + q₀`. -/
theorem isInjectiveSubpair_standardSubpair {p₀ q₀ p₁ q₁ : ℕ}
    (hp : p₀ ≤ p₁) (hq : q₀ ≤ q₁) (hrank : 1 ≤ p₀ + q₀) :
    IsInjectiveSubpair (standardSubpair hp hq) :=
  ⟨hrank, Fin.castLE_injective hp, Fin.castLE_injective hq⟩

/-- Ground subpair map for `U(2, 2) ≤ U(3, 2)` with `posIdx = ![0, 2]` and `negIdx = ![1, 0]`. -/
def holomorphicSubpair : SubpairMap 2 2 3 2 := ⟨![0, 2], ![1, 0]⟩

/-- Ground subpair map for `U(2, 2) ≤ U(2, 3)` with `posIdx = ![1, 0]` and `negIdx = ![0, 2]`. -/
def antiholomorphicSubpair : SubpairMap 2 2 2 3 := ⟨![1, 0], ![0, 2]⟩

/-- Ground bistrict subpair map for `U(2, 2) ≤ U(3, 3)` with `![0, 2]` and `![2, 0]`. -/
def bistrictSubpair : SubpairMap 2 2 3 3 := ⟨![0, 2], ![2, 0]⟩

private theorem injective_pair_fin {N : ℕ} {x y : Fin N} (hxy : x ≠ y) :
    Function.Injective ![x, y] := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ heq
  match a, b with
  | 0, 0 | 1, 1 => rfl
  | 0, 1 => exact False.elim (hxy heq)
  | 1, 0 => exact False.elim (hxy heq.symm)
  | _ + 2, _ | _, _ + 2 => omega

/-- Ground verification that `holomorphicSubpair` is an injective unitary subpair. -/
theorem isInjectiveSubpair_holomorphicSubpair : IsInjectiveSubpair holomorphicSubpair :=
  ⟨by omega, injective_pair_fin (by simp), injective_pair_fin (by simp)⟩

/-- Ground verification that `antiholomorphicSubpair` is an injective unitary subpair. -/
theorem isInjectiveSubpair_antiholomorphic : IsInjectiveSubpair antiholomorphicSubpair :=
  ⟨by omega, injective_pair_fin (by simp), injective_pair_fin (by simp)⟩

/-- Ground verification that `bistrictSubpair` is an injective unitary subpair. -/
theorem isInjectiveSubpair_bistrictSubpair : IsInjectiveSubpair bistrictSubpair :=
  ⟨by omega, injective_pair_fin (by simp), injective_pair_fin (by simp)⟩

/-- Compact Cartan dual restriction `pr_{𝔨* → (𝔨')*} : (𝔱₁)* →ₗ[R] (𝔱₀)*`. -/
def compactProj {p₀ q₀ p₁ q₁ : ℕ} (emb : SubpairMap p₀ q₀ p₁ q₁) (R : Type*) [Semiring R] :
    ((Fin p₁ → R) × (Fin q₁ → R)) →ₗ[R] ((Fin p₀ → R) × (Fin q₀ → R)) where
  toFun w := (fun i₀ => w.1 (emb.posIdx i₀), fun j₀ => w.2 (emb.negIdx j₀))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- First-block coordinate evaluation of `compactProj`. -/
@[scoped simp]
theorem compactProj_fst {p₀ q₀ p₁ q₁ : ℕ} (emb : SubpairMap p₀ q₀ p₁ q₁)
    (R : Type*) [Semiring R] (w : (Fin p₁ → R) × (Fin q₁ → R)) (i₀ : Fin p₀) :
    (compactProj emb R w).1 i₀ = w.1 (emb.posIdx i₀) := rfl

/-- Second-block coordinate evaluation of `compactProj`. -/
@[scoped simp]
theorem compactProj_snd {p₀ q₀ p₁ q₁ : ℕ} (emb : SubpairMap p₀ q₀ p₁ q₁)
    (R : Type*) [Semiring R] (w : (Fin p₁ → R) × (Fin q₁ → R)) (j₀ : Fin q₀) :
    (compactProj emb R w).2 j₀ = w.2 (emb.negIdx j₀) := rfl

/-- Compact torus Lie algebra inclusion `𝔱₀ →ₗ[R] 𝔱₁` pushforward dual to `compactProj`. -/
def compactIncl {p₀ q₀ p₁ q₁ : ℕ} (emb : SubpairMap p₀ q₀ p₁ q₁) (R : Type*) [CommRing R] :
    ((Fin p₀ → R) × (Fin q₀ → R)) →ₗ[R] ((Fin p₁ → R) × (Fin q₁ → R)) where
  toFun h₀ :=
    (fun i => ∑ i₀ : Fin p₀, if emb.posIdx i₀ = i then h₀.1 i₀ else 0,
      fun j => ∑ j₀ : Fin q₀, if emb.negIdx j₀ = j then h₀.2 j₀ else 0)
  map_add' _ _ := Prod.ext (funext fun _ => by simp [ite_add_zero, Finset.sum_add_distrib])
    (funext fun _ => by simp [ite_add_zero, Finset.sum_add_distrib])
  map_smul' _ _ := Prod.ext (funext fun _ => by simp [Finset.mul_sum, mul_ite])
    (funext fun _ => by simp [Finset.mul_sum, mul_ite])

private theorem sum_mul_ite_idx {m n : ℕ} {R : Type*} [CommRing R]
    (idx : Fin m → Fin n) (u : Fin n → R) (v : Fin m → R) :
    (∑ i : Fin n, u i * ∑ i₀ : Fin m, if idx i₀ = i then v i₀ else 0) =
      ∑ i₀ : Fin m, u (idx i₀) * v i₀ := by
  have h1 : ∀ i : Fin n, (u i * ∑ i₀ : Fin m, if idx i₀ = i then v i₀ else 0) =
      ∑ i₀ : Fin m, if idx i₀ = i then u i * v i₀ else 0 := fun i => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by simp [mul_ite]
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => by simp

/-- Transpose duality `⟨w, compactIncl h₀⟩ = ⟨compactProj w, h₀⟩` between `𝔱₀ ↪ 𝔱₁` and `pr`. -/
theorem torusPairing_compactIncl {p₀ q₀ p₁ q₁ : ℕ} (emb : SubpairMap p₀ q₀ p₁ q₁)
    {R : Type*} [CommRing R] (w : (Fin p₁ → R) × (Fin q₁ → R))
    (h₀ : (Fin p₀ → R) × (Fin q₀ → R)) :
    torusPairing w (compactIncl emb R h₀) = torusPairing (compactProj emb R w) h₀ := by
  simp only [torusPairing, compactIncl, LinearMap.coe_mk, AddHom.coe_mk,
    compactProj_fst, compactProj_snd, sum_mul_ite_idx]

/-- `compactIncl` is a right inverse to `compactProj` when `emb` is injective, proving
surjectivity of `compactProj`. -/
theorem compactProj_compactIncl {p₀ q₀ p₁ q₁ : ℕ} {emb : SubpairMap p₀ q₀ p₁ q₁}
    (hemb : IsInjectiveSubpair emb) (R : Type*) [CommRing R] (h₀ : (Fin p₀ → R) × (Fin q₀ → R)) :
    compactProj emb R (compactIncl emb R h₀) = h₀ := by
  refine Prod.ext (funext fun i₀ => ?_) (funext fun j₀ => ?_)
  · simp only [compactProj_fst, compactIncl, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single i₀]
    · simp
    · exact fun _ _ hne => by simp [hemb.2.1.ne hne]
    · exact fun h => False.elim (h (Finset.mem_univ i₀))
  · simp only [compactProj_snd, compactIncl, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single j₀]
    · simp
    · exact fun _ _ hne => by simp [hemb.2.2.ne hne]
    · exact fun h => False.elim (h (Finset.mem_univ j₀))

/-- Kernel submodule `ker(pr_{𝔨* → (𝔨')*}) ≤ (Fin p₁ → R) × (Fin q₁ → R)` of compact restriction. -/
def projKernel {p₀ q₀ p₁ q₁ : ℕ} (emb : SubpairMap p₀ q₀ p₁ q₁) (R : Type*) [Semiring R] :
    Submodule R ((Fin p₁ → R) × (Fin q₁ → R)) :=
  LinearMap.ker (compactProj emb R)

/-- Explicit complementary-coordinate characterization of `projKernel`. -/
theorem mem_projKernel_iff {p₀ q₀ p₁ q₁ : ℕ} (emb : SubpairMap p₀ q₀ p₁ q₁)
    (R : Type*) [Semiring R] (w : (Fin p₁ → R) × (Fin q₁ → R)) :
    w ∈ projKernel emb R ↔
      (∀ i₀ : Fin p₀, w.1 (emb.posIdx i₀) = 0) ∧ (∀ j₀ : Fin q₀, w.2 (emb.negIdx j₀) = 0) := by
  rw [projKernel, LinearMap.mem_ker, Prod.ext_iff]
  simp [funext_iff]

/-- Combinatorial predicate stating that `r` meets the embedded `U(p₀) × U(q₀)` block. -/
def HitsSubpair {p₀ q₀ p₁ q₁ : ℕ} (emb : SubpairMap p₀ q₀ p₁ q₁)
    (r : Bool × Fin p₁ × Fin q₁) : Prop :=
  (∃ i₀ : Fin p₀, emb.posIdx i₀ = r.2.1) ∨ (∃ j₀ : Fin q₀, emb.negIdx j₀ = r.2.2)

/-- Over any nontrivial ring, `noncompactRoot R r ∈ projKernel emb R ↔ ¬ HitsSubpair emb r`. -/
theorem noncompactRoot_mem_projKernel_iff {p₀ q₀ p₁ q₁ : ℕ} (emb : SubpairMap p₀ q₀ p₁ q₁)
    (R : Type*) [Ring R] [Nontrivial R] (r : Bool × Fin p₁ × Fin q₁) :
    noncompactRoot R r ∈ projKernel emb R ↔ ¬ HitsSubpair emb r := by
  rw [mem_projKernel_iff, HitsSubpair]
  rcases r with ⟨b, i, j⟩
  cases b
  · refine ⟨fun ⟨h1, h2⟩ hhit => ?_, fun hnot =>
      ⟨fun i₀ => by simp [noncompactRoot, Pi.single_eq_of_ne (fun h => hnot (Or.inl ⟨i₀, h⟩))],
        fun j₀ => by simp [noncompactRoot, Pi.single_eq_of_ne (fun h => hnot (Or.inr ⟨j₀, h⟩))]⟩⟩
    rcases hhit with ⟨i₀, rfl⟩ | ⟨j₀, rfl⟩
    · have hv := h1 i₀
      simp [noncompactRoot] at hv
    · have hv := h2 j₀
      simp [noncompactRoot] at hv
  · refine ⟨fun ⟨h1, h2⟩ hhit => ?_, fun hnot =>
      ⟨fun i₀ => by simp [noncompactRoot, Pi.single_eq_of_ne (fun h => hnot (Or.inl ⟨i₀, h⟩))],
        fun j₀ => by simp [noncompactRoot, Pi.single_eq_of_ne (fun h => hnot (Or.inr ⟨j₀, h⟩))]⟩⟩
    rcases hhit with ⟨i₀, rfl⟩ | ⟨j₀, rfl⟩
    · have hv := h1 i₀
      simp [noncompactRoot] at hv
    · have hv := h2 j₀
      simp [noncompactRoot] at hv

/-! ### 3. Ordered Levi Block Gradings, θ-Stable Parabolics, and the Asymptotic K-Cone -/

/-- Integral Cartan grading levels defining a θ-stable parabolic subalgebra `𝔮 = 𝔩_ℂ ⊕ 𝔲`. -/
structure LeviGrading (p₁ q₁ : ℕ) where
  /-- Integral grading eigenvalues on the positive-definite `Fin p₁` block. -/
  posLevel : Fin p₁ → ℤ
  /-- Integral grading eigenvalues on the negative-definite `Fin q₁` block. -/
  negLevel : Fin q₁ → ℤ

/-- Cast an integral weight `(Fin p₁ → ℤ) × (Fin q₁ → ℤ)` into coefficients in `R`. -/
def intCastWeight {p₁ q₁ : ℕ} (R : Type*) [Ring R]
    (w : (Fin p₁ → ℤ) × (Fin q₁ → ℤ)) : (Fin p₁ → R) × (Fin q₁ → R) :=
  (fun i => (w.1 i : R), fun j => (w.2 j : R))

/-- `intCastWeight` preserves addition of integral weights. -/
theorem intCastWeight_add {p₁ q₁ : ℕ} (R : Type*) [Ring R] (w₁ w₂ : (Fin p₁ → ℤ) × (Fin q₁ → ℤ)) :
    intCastWeight R (w₁ + w₂) = intCastWeight R w₁ + intCastWeight R w₂ :=
  Prod.ext (funext fun _ => by simp [intCastWeight]) (funext fun _ => by simp [intCastWeight])

/-- `intCastWeight` preserves subtraction of integral weights. -/
theorem intCastWeight_sub {p₁ q₁ : ℕ} (R : Type*) [Ring R] (w₁ w₂ : (Fin p₁ → ℤ) × (Fin q₁ → ℤ)) :
    intCastWeight R (w₁ - w₂) = intCastWeight R w₁ - intCastWeight R w₂ :=
  Prod.ext (funext fun _ => by simp [intCastWeight]) (funext fun _ => by simp [intCastWeight])

private theorem intCast_single_one {N : ℕ} (R : Type*) [Ring R] (i k : Fin N) :
    (((Pi.single i (1 : ℤ) : Fin N → ℤ) k : ℤ) : R) = (Pi.single i (1 : R) : Fin N → R) k := by
  by_cases hk : k = i
  · simp [hk]
  · simp [Pi.single_eq_of_ne hk]

/-- Cast of an integral `noncompactRoot` equals `noncompactRoot R r`. -/
theorem intCastWeight_noncompactRoot {p₁ q₁ : ℕ} (R : Type*) [Ring R] (r : Bool × Fin p₁ × Fin q₁) :
    intCastWeight R (noncompactRoot ℤ r) = noncompactRoot R r := by
  rcases r with ⟨b, i, j⟩
  cases b
  · exact Prod.ext (funext fun _ => by simp [intCastWeight, noncompactRoot, intCast_single_one R])
      (funext fun _ => by simp [intCastWeight, noncompactRoot, intCast_single_one R])
  · exact Prod.ext (funext fun _ => by simp [intCastWeight, noncompactRoot, intCast_single_one R])
      (funext fun _ => by simp [intCastWeight, noncompactRoot, intCast_single_one R])

/-- Ambient Cartan grading vector `(posLevel, negLevel)` cast into `R`-coordinates. -/
def gradingVector {p₁ q₁ : ℕ} (q : LeviGrading p₁ q₁) (R : Type*) [Ring R] :
    (Fin p₁ → R) × (Fin q₁ → R) := intCastWeight R (q.posLevel, q.negLevel)

/-- Integral eigenvalue `⟨β_r, H_𝔮⟩` of `ad(H_𝔮)` on the noncompact root `r`. -/
def gradingEval {p₁ q₁ : ℕ} (q : LeviGrading p₁ q₁) (r : Bool × Fin p₁ × Fin q₁) : ℤ :=
  if r.1 then q.posLevel r.2.1 - q.negLevel r.2.2 else q.negLevel r.2.2 - q.posLevel r.2.1

/-- Cast of `gradingEval q r` into `R` coincides with `torusPairing (noncompactRoot R r)`. -/
theorem gradingEval_cast_eq_pairing {p₁ q₁ : ℕ} (q : LeviGrading p₁ q₁)
    (R : Type*) [CommRing R] (r : Bool × Fin p₁ × Fin q₁) :
    (gradingEval q r : R) = torusPairing (noncompactRoot R r) (gradingVector q R) := by
  rcases r with ⟨b, i, j⟩
  cases b
  · simp [gradingEval, gradingVector, intCastWeight]
  · simp [gradingEval, gradingVector, intCastWeight]

/-- Finite set `Δ(𝔲 ∩ 𝔭_ℂ)` of noncompact nilradical roots on which `gradingEval q > 0`. -/
def nilradicalRoots {p₁ q₁ : ℕ} (q : LeviGrading p₁ q₁) : Finset (Bool × Fin p₁ × Fin q₁) :=
  Finset.univ.filter fun r => 0 < gradingEval q r

/-- Membership in `nilradicalRoots q` is equivalent to strict positivity `0 < gradingEval q r`. -/
@[scoped simp]
theorem mem_nilradicalRoots {p₁ q₁ : ℕ} (q : LeviGrading p₁ q₁) (r : Bool × Fin p₁ × Fin q₁) :
    r ∈ nilradicalRoots q ↔ 0 < gradingEval q r := by simp [nilradicalRoots]

/-- Every noncompact nilradical root `r ∈ nilradicalRoots q` has integral grading `≥ 1`. -/
theorem one_le_gradingEval_of_mem {p₁ q₁ : ℕ} {q : LeviGrading p₁ q₁}
    {r : Bool × Fin p₁ × Fin q₁} (hr : r ∈ nilradicalRoots q) : 1 ≤ gradingEval q r := by
  have hpos := (mem_nilradicalRoots q r).1 hr
  omega

/-- Chamber antisymmetry: `r` and `(!r.1, r.2.1, r.2.2)` cannot both lie in `nilradicalRoots q`. -/
theorem opposite_not_mem_nilradicalRoots {p₁ q₁ : ℕ} {q : LeviGrading p₁ q₁}
    {r : Bool × Fin p₁ × Fin q₁} (hr : r ∈ nilradicalRoots q) :
    (!r.1, r.2.1, r.2.2) ∉ nilradicalRoots q := fun hopp => by
  have h1 := (mem_nilradicalRoots q r).1 hr
  have h2 := (mem_nilradicalRoots q (!r.1, r.2.1, r.2.2)).1 hopp
  rcases r with ⟨b, i, j⟩
  cases b
  · simp only [gradingEval, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at h1 h2
    omega
  · simp only [gradingEval, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at h1 h2
    omega

/-- Ordered Levi block condition: antitone block levels and nonempty `Δ(𝔲 ∩ 𝔭_ℂ)`. -/
def IsOrderedLevi {p₁ q₁ : ℕ} (q : LeviGrading p₁ q₁) : Prop :=
  Antitone q.posLevel ∧ Antitone q.negLevel ∧ (nilradicalRoots q).Nonempty

/-- Ground holomorphic Levi grading on `U(3, 2)` with levels `![4, 3, 2]` and `![-1, -3]`. -/
def holomorphicGrading : LeviGrading 3 2 := ⟨![4, 3, 2], ![-1, -3]⟩

/-- Ground antiholomorphic Levi grading on `U(2, 3)` with levels `![-2, -4]` and `![5, 3, 1]`. -/
def antiholomorphicGrading : LeviGrading 2 3 := ⟨![-2, -4], ![5, 3, 1]⟩

/-- Ground mixed non-holomorphic Levi grading on `U(3, 3)` with `![5, 2, -1]` and `![4, 0, -3]`. -/
def bistrictGrading : LeviGrading 3 3 := ⟨![5, 2, -1], ![4, 0, -3]⟩

private theorem antitone_vec2 {x y : ℤ} (hxy : y ≤ x) : Antitone ![x, y] := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ (hab : a ≤ b)
  match a, b with
  | 0, 0 | 1, 1 => exact le_rfl
  | 0, 1 => exact hxy
  | 1, 0 | _ + 2, _ | _, _ + 2 => omega

private theorem antitone_vec3 {x y z : ℤ} (hxy : y ≤ x) (hyz : z ≤ y) : Antitone ![x, y, z] := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ (hab : a ≤ b)
  match a, b with
  | 0, 0 | 1, 1 | 2, 2 => exact le_rfl
  | 0, 1 => exact hxy
  | 0, 2 => exact le_trans hyz hxy
  | 1, 2 => exact hyz
  | 1, 0 | 2, 0 | 2, 1 | _ + 3, _ | _, _ + 3 => omega

/-- Ground verification that `holomorphicGrading` satisfies `IsOrderedLevi`. -/
theorem isOrderedLevi_holomorphicGrading : IsOrderedLevi holomorphicGrading :=
  ⟨antitone_vec3 (by omega) (by omega), antitone_vec2 (by omega),
    ⟨(true, 0, 0), by simp [holomorphicGrading, gradingEval]⟩⟩

/-- Ground verification that `antiholomorphicGrading` satisfies `IsOrderedLevi`. -/
theorem isOrderedLevi_antiholomorphic : IsOrderedLevi antiholomorphicGrading :=
  ⟨antitone_vec2 (by omega), antitone_vec3 (by omega) (by omega),
    ⟨(false, 0, 0), by simp [antiholomorphicGrading, gradingEval]⟩⟩

/-- Ground verification that `bistrictGrading` satisfies `IsOrderedLevi`. -/
theorem isOrderedLevi_bistrictGrading : IsOrderedLevi bistrictGrading :=
  ⟨antitone_vec3 (by omega) (by omega), antitone_vec3 (by omega) (by omega),
    ⟨(true, 1, 1), by simp [bistrictGrading, gradingEval]⟩⟩

/-- Set of noncompact nilradical root vectors `{β_r : r ∈ Δ(𝔲 ∩ 𝔭_ℂ)}` in `(𝔱₁)*`. -/
def nilradicalWeightSet {p₁ q₁ : ℕ} (q : LeviGrading p₁ q₁) (R : Type*) [Ring R] :
    Set ((Fin p₁ → R) × (Fin q₁ → R)) :=
  (fun r => noncompactRoot R r) '' (nilradicalRoots q : Set (Bool × Fin p₁ × Fin q₁))

/-- Every root `r ∈ nilradicalRoots q` belongs to `nilradicalWeightSet q R`. -/
theorem noncompactRoot_mem_weightSet {p₁ q₁ : ℕ} {q : LeviGrading p₁ q₁} (R : Type*) [Ring R]
    {r : Bool × Fin p₁ × Fin q₁} (hr : r ∈ nilradicalRoots q) :
    noncompactRoot R r ∈ nilradicalWeightSet q R := ⟨r, hr, rfl⟩

/-- Closed convex asymptotic K-cone `C_K(A_𝔮(λ)) = cone_{≥ 0}(Δ(𝔲 ∩ 𝔭_ℂ))` as a `PointedCone`. -/
def asymptoticCone {p₁ q₁ : ℕ} (q : LeviGrading p₁ q₁)
    (R : Type*) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] :
    PointedCone R ((Fin p₁ → R) × (Fin q₁ → R)) :=
  PointedCone.hull R (nilradicalWeightSet q R)

/-- Every root `r ∈ nilradicalRoots q` defines a generator inside `asymptoticCone q R`. -/
theorem noncompactRoot_mem_asymptoticCone {p₁ q₁ : ℕ} {q : LeviGrading p₁ q₁}
    (R : Type*) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {r : Bool × Fin p₁ × Fin q₁} (hr : r ∈ nilradicalRoots q) :
    noncompactRoot R r ∈ asymptoticCone q R :=
  PointedCone.subset_hull (noncompactRoot_mem_weightSet R hr)

/-- Explicit linear combination `∑_{r ∈ Δ(𝔲 ∩ 𝔭_ℂ)} c_r • β_r` of noncompact nilradical roots. -/
def coneCombo {p₁ q₁ : ℕ} (q : LeviGrading p₁ q₁) {R : Type*} [Ring R]
    (c : (Bool × Fin p₁ × Fin q₁) → R) : (Fin p₁ → R) × (Fin q₁ → R) :=
  ∑ r ∈ nilradicalRoots q, c r • noncompactRoot R r

/-- Exact finite-cone characterization of membership in `asymptoticCone q R`. -/
theorem mem_asymptoticCone_iff {p₁ q₁ : ℕ} (q : LeviGrading p₁ q₁)
    (R : Type*) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (w : (Fin p₁ → R) × (Fin q₁ → R)) :
    w ∈ asymptoticCone q R ↔
      ∃ c : (Bool × Fin p₁ × Fin q₁) → R,
        (∀ r ∈ nilradicalRoots q, 0 ≤ c r) ∧ coneCombo q c = w := by
  constructor
  · intro hw
    let C : PointedCone R ((Fin p₁ → R) × (Fin q₁ → R)) :=
      { carrier := { u | ∃ c, (∀ r ∈ nilradicalRoots q, 0 ≤ c r) ∧ coneCombo q c = u }
        zero_mem' := ⟨0, fun _ _ => le_rfl, by simp [coneCombo]⟩
        add_mem' := fun ⟨c₁, hc₁, h₁⟩ ⟨c₂, hc₂, h₂⟩ =>
          ⟨c₁ + c₂, fun r hr => add_nonneg (hc₁ r hr) (hc₂ r hr), by
            simp [← h₁, ← h₂, coneCombo, add_smul, Finset.sum_add_distrib]⟩
        smul_mem' := fun ⟨t, ht⟩ _ ⟨c, hc, h⟩ =>
          ⟨fun r => t * c r, fun r hr => mul_nonneg ht (hc r hr), by
            rw [← h, coneCombo, coneCombo, Finset.smul_sum]
            exact Finset.sum_congr rfl fun _ _ => mul_smul _ _ _⟩ }
    have hle : asymptoticCone q R ≤ C := Submodule.span_le.2 fun u ⟨r₀, hr₀, hu⟩ => by
      refine ⟨Pi.single r₀ 1, fun r _ => ?_, ?_⟩
      · by_cases hrr : r = r₀
        · simp [hrr]
        · simp [Pi.single_eq_of_ne hrr]
      · rw [← hu, coneCombo, Finset.sum_eq_single r₀]
        · simp
        · exact fun r _ hne => by simp [Pi.single_eq_of_ne hne]
        · exact fun habs => False.elim (habs hr₀)
    exact hle hw
  · rintro ⟨c, hc, rfl⟩
    exact Submodule.sum_mem (asymptoticCone q R) fun r hr =>
      Submodule.smul_mem (asymptoticCone q R) (⟨c r, hc r hr⟩ : {x : R // 0 ≤ x})
        (noncompactRoot_mem_asymptoticCone R hr)

/-- Grading lower bound `∑ c_r ≤ ⟨coneCombo q c, H_𝔮⟩` for nonnegative `c`. -/
theorem sum_coeff_le_grading_pairing {p₁ q₁ : ℕ} (q : LeviGrading p₁ q₁)
    {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {c : (Bool × Fin p₁ × Fin q₁) → R} (hc : ∀ r ∈ nilradicalRoots q, 0 ≤ c r) :
    ∑ r ∈ nilradicalRoots q, c r ≤ torusPairing (coneCombo q c) (gradingVector q R) := by
  rw [coneCombo, torusPairing_sum_left]
  refine Finset.sum_le_sum fun r hr => ?_
  rw [torusPairing_smul_left, ← gradingEval_cast_eq_pairing]
  simpa using mul_le_mul_of_nonneg_left
    (by exact_mod_cast one_le_gradingEval_of_mem hr : (1 : R) ≤ (gradingEval q r : R)) (hc r hr)

/-- Strict pointedness (salience) of `C_K(A_𝔮(λ))`: `C_K ∩ (-C_K) = {0}`. -/
theorem asymptoticCone_salient {p₁ q₁ : ℕ} (q : LeviGrading p₁ q₁)
    (R : Type*) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {w : (Fin p₁ → R) × (Fin q₁ → R)}
    (hw : w ∈ asymptoticCone q R) (hneg : -w ∈ asymptoticCone q R) : w = 0 := by
  rcases (mem_asymptoticCone_iff q R w).1 hw with ⟨c₁, hc₁, rfl⟩
  rcases (mem_asymptoticCone_iff q R (-coneCombo q c₁)).1 hneg with ⟨c₂, hc₂, hw₂⟩
  have hle₁ := sum_coeff_le_grading_pairing q hc₁
  have hle₂ := sum_coeff_le_grading_pairing q hc₂
  rw [hw₂, torusPairing_neg_left] at hle₂
  have hge₁ := Finset.sum_nonneg hc₁
  have hge₂ := Finset.sum_nonneg hc₂
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg hc₁).1 (by linarith)
  exact Finset.sum_eq_zero fun r hr => by simp [hall_zero r hr]

/-! ### 4. Blattner K-Type Shifts, K-Admissibility, and Asymptotic K-Support -/

/-- Sum `2ρ(𝔲 ∩ 𝔭_ℂ) = ∑_{r ∈ Δ(𝔲 ∩ 𝔭_ℂ)} β_r` of noncompact nilradical roots. -/
def twoRhoNilradical {p₁ q₁ : ℕ} (q : LeviGrading p₁ q₁) : (Fin p₁ → ℤ) × (Fin q₁ → ℤ) :=
  ∑ r ∈ nilradicalRoots q, noncompactRoot ℤ r

/-- Lowest K-type Blattner base parameter `μ_B(λ) = λ + 2ρ(𝔲 ∩ 𝔭_ℂ)`. -/
def blattnerBase {p₁ q₁ : ℕ} (q : LeviGrading p₁ q₁)
    (lam : (Fin p₁ → ℤ) × (Fin q₁ → ℤ)) : (Fin p₁ → ℤ) × (Fin q₁ → ℤ) :=
  lam + twoRhoNilradical q

/-- At `λ = 0`, `blattnerBase q 0` equals `twoRhoNilradical q`. -/
@[scoped simp]
theorem blattnerBase_zero {p₁ q₁ : ℕ} (q : LeviGrading p₁ q₁) :
    blattnerBase q 0 = twoRhoNilradical q := zero_add (twoRhoNilradical q)

/-- Shifted Blattner K-weight `μ_B(λ) + ∑_{r ∈ Δ(𝔲 ∩ 𝔭_ℂ)} n_r β_r` attached to `n`. -/
def blattnerShift {p₁ q₁ : ℕ} (q : LeviGrading p₁ q₁) (lam : (Fin p₁ → ℤ) × (Fin q₁ → ℤ))
    (n : (Bool × Fin p₁ × Fin q₁) →₀ ℕ) : (Fin p₁ → ℤ) × (Fin q₁ → ℤ) :=
  blattnerBase q lam + ∑ r ∈ nilradicalRoots q, (n r : ℤ) • noncompactRoot ℤ r

/-- Zero partition multi-index yields `blattnerBase q lam`. -/
@[scoped simp]
theorem blattnerShift_zero {p₁ q₁ : ℕ} (q : LeviGrading p₁ q₁)
    (lam : (Fin p₁ → ℤ) × (Fin q₁ → ℤ)) : blattnerShift q lam 0 = blattnerBase q lam := by
  simp [blattnerShift]

/-- Total partition degree `∑_{r ∈ Δ(𝔲 ∩ 𝔭_ℂ)} n_r` of a multi-index `n`. -/
def partitionDegree {p₁ q₁ : ℕ} (q : LeviGrading p₁ q₁) (n : (Bool × Fin p₁ × Fin q₁) →₀ ℕ) : ℕ :=
  ∑ r ∈ nilradicalRoots q, n r

/-- `partitionDegree q n` is bounded above by the grading pairing of the Blattner shift. -/
theorem partitionDegree_le_grading {p₁ q₁ : ℕ} (q : LeviGrading p₁ q₁)
    (lam : (Fin p₁ → ℤ) × (Fin q₁ → ℤ)) (n : (Bool × Fin p₁ × Fin q₁) →₀ ℕ) :
    (partitionDegree q n : ℤ) ≤
      torusPairing (blattnerShift q lam n - blattnerBase q lam) (gradingVector q ℤ) := by
  have hsub : blattnerShift q lam n - blattnerBase q lam = coneCombo q (fun r => (n r : ℤ)) := by
    simp [blattnerShift, coneCombo]
  rw [hsub]
  simpa [partitionDegree] using
    sum_coeff_le_grading_pairing q (R := ℤ) (c := fun r => (n r : ℤ)) fun r _ => Nat.cast_nonneg _

/-- Finite set of nilradical-supported `Finsupp` multi-indices of coordinate height `≤ B`. -/
noncomputable def boundedMultiIndices {p₁ q₁ : ℕ} (q : LeviGrading p₁ q₁) (B : ℕ) :
    Finset ((Bool × Fin p₁ × Fin q₁) →₀ ℕ) :=
  (Fintype.piFinset fun r : Bool × Fin p₁ × Fin q₁ =>
    if r ∈ nilradicalRoots q then Finset.range (B + 1) else {0}).map
    Finsupp.equivFunOnFinite.symm.toEmbedding

/-- Exact membership characterization of `boundedMultiIndices q B`. -/
theorem mem_boundedMultiIndices_iff {p₁ q₁ : ℕ} (q : LeviGrading p₁ q₁) (B : ℕ)
    (n : (Bool × Fin p₁ × Fin q₁) →₀ ℕ) :
    n ∈ boundedMultiIndices q B ↔
      n.support ⊆ nilradicalRoots q ∧ ∀ r ∈ nilradicalRoots q, n r ≤ B := by
  simp only [boundedMultiIndices, Finset.mem_map, Equiv.toEmbedding_apply, Fintype.mem_piFinset]
  refine ⟨fun ⟨f, hf, hfn⟩ => ?_, fun ⟨hsupp, hle⟩ =>
    ⟨n, fun r => ?_, Finsupp.equivFunOnFinite.symm_apply_apply n⟩⟩
  · subst hfn
    exact ⟨fun r hr => by_contra fun hnot =>
        (Finsupp.mem_support_iff.1 hr) (by simpa [hnot] using hf r),
      fun r hr => Nat.le_of_lt_succ (by simpa [hr] using hf r)⟩
  · by_cases hr : r ∈ nilradicalRoots q
    · simpa [hr] using Nat.lt_succ_of_le (hle r hr)
    · simpa [hr] using Finsupp.notMem_support_iff.1 fun hs => hr (hsupp hs)

/-- Zero multi-index belongs to `boundedMultiIndices q B` for every height `B`. -/
theorem zero_mem_boundedMultiIndices {p₁ q₁ : ℕ} (q : LeviGrading p₁ q₁) (B : ℕ) :
    (0 : (Bool × Fin p₁ × Fin q₁) →₀ ℕ) ∈ boundedMultiIndices q B :=
  (mem_boundedMultiIndices_iff q B 0).2 ⟨by simp, fun _ _ => Nat.zero_le B⟩

/-- Finite fiber of Blattner multi-indices realizing a target K-weight `mu`. -/
noncomputable def blattnerFiber {p₁ q₁ : ℕ} (q : LeviGrading p₁ q₁)
    (lam mu : (Fin p₁ → ℤ) × (Fin q₁ → ℤ)) : Finset ((Bool × Fin p₁ × Fin q₁) →₀ ℕ) :=
  (boundedMultiIndices q
    (torusPairing (mu - blattnerBase q lam) (gradingVector q ℤ)).natAbs).filter
    fun n => blattnerShift q lam n = mu

/-- Membership in `blattnerFiber q lam mu`, constructively proving finite K-multiplicity. -/
theorem mem_blattnerFiber_iff {p₁ q₁ : ℕ} (q : LeviGrading p₁ q₁)
    (lam mu : (Fin p₁ → ℤ) × (Fin q₁ → ℤ)) (n : (Bool × Fin p₁ × Fin q₁) →₀ ℕ) :
    n ∈ blattnerFiber q lam mu ↔
      n.support ⊆ nilradicalRoots q ∧ blattnerShift q lam n = mu := by
  simp only [blattnerFiber, Finset.mem_filter, mem_boundedMultiIndices_iff]
  refine ⟨fun ⟨⟨hs, _⟩, hm⟩ => ⟨hs, hm⟩, fun ⟨hs, hmu⟩ => ?_⟩
  subst hmu
  refine ⟨⟨hs, fun r hr => ?_⟩, rfl⟩
  have hnr : n r ≤ partitionDegree q n := Finset.single_le_sum (fun x _ => Nat.zero_le (n x)) hr
  have hdeg := (partitionDegree_le_grading q lam n).trans (Int.le_natAbs)
  omega

/-- Partition-counted Blattner K-multiplicity bound `(blattnerFiber q lam mu).card`. -/
noncomputable def blattnerCount {p₁ q₁ : ℕ} (q : LeviGrading p₁ q₁)
    (lam mu : (Fin p₁ → ℤ) × (Fin q₁ → ℤ)) : ℕ :=
  (blattnerFiber q lam mu).card

/-- Lowest K-type `blattnerBase q lam` has unit Blattner multiplicity `blattnerCount = 1`. -/
theorem blattnerCount_base_eq_one {p₁ q₁ : ℕ} (q : LeviGrading p₁ q₁)
    (lam : (Fin p₁ → ℤ) × (Fin q₁ → ℤ)) : blattnerCount q lam (blattnerBase q lam) = 1 := by
  have heq : blattnerFiber q lam (blattnerBase q lam) = {0} := by
    ext n
    rw [Finset.mem_singleton, mem_blattnerFiber_iff]
    refine ⟨fun ⟨hsupp, hshift⟩ => ?_, fun h0 => h0 ▸ ⟨by simp, blattnerShift_zero q lam⟩⟩
    have hdeg := partitionDegree_le_grading q lam n
    rw [hshift, sub_self] at hdeg
    simp only [torusPairing, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero] at hdeg
    have hdeg0 : partitionDegree q n = 0 := by omega
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => Nat.zero_le (n r)).1 hdeg0
    ext r
    exact if hr : r ∈ nilradicalRoots q then hall0 r hr
      else Finsupp.notMem_support_iff.1 fun hs => hr (hsupp hs)
  simp [blattnerCount, heq]

/-- Coordinate `ℓ¹`-norm on `(Fin p₁ → R) × (Fin q₁ → R)`. -/
def weightNorm {p₁ q₁ : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    (w : (Fin p₁ → R) × (Fin q₁ → R)) : R :=
  (∑ i : Fin p₁, |w.1 i|) + (∑ j : Fin q₁, |w.2 j|)

/-- `weightNorm` is nonnegative and vanishes if and only if `w = 0`. -/
theorem weightNorm_nonneg_and_eq_zero {p₁ q₁ : ℕ} {R : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (w : (Fin p₁ → R) × (Fin q₁ → R)) :
    0 ≤ weightNorm w ∧ (weightNorm w = 0 ↔ w = 0) := by
  have h1 : 0 ≤ ∑ i : Fin p₁, |w.1 i| := Finset.sum_nonneg fun i _ => abs_nonneg (w.1 i)
  have h2 : 0 ≤ ∑ j : Fin q₁, |w.2 j| := Finset.sum_nonneg fun j _ => abs_nonneg (w.2 j)
  refine ⟨add_nonneg h1 h2, ⟨fun hz => ?_, fun h0 => by simp [h0, weightNorm]⟩⟩
  simp only [weightNorm] at hz
  have hw1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg (w.1 i)).1 (by linarith)
  have hw2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => abs_nonneg (w.2 j)).1 (by linarith)
  exact Prod.ext (funext fun i => abs_eq_zero.1 (hw1 i (Finset.mem_univ i)))
    (funext fun j => abs_eq_zero.1 (hw2 j (Finset.mem_univ j)))

private theorem intCastWeight_sum_nsmul {p₁ q₁ : ℕ} (R : Type*) [Ring R]
    (s : Finset (Bool × Fin p₁ × Fin q₁)) (f : (Bool × Fin p₁ × Fin q₁) → ℕ) :
    intCastWeight R (∑ r ∈ s, (f r : ℤ) • noncompactRoot ℤ r) =
      ∑ r ∈ s, (f r : R) • noncompactRoot R r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact Prod.ext (funext fun _ => by simp [intCastWeight])
      (funext fun _ => by simp [intCastWeight])
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, intCastWeight_add, ih, Finset.sum_insert ha]
    congr 1
    exact Prod.ext (funext fun _ => by simp [intCastWeight, ← intCastWeight_noncompactRoot R])
      (funext fun _ => by simp [intCastWeight, ← intCastWeight_noncompactRoot R])

/-- Rescaled Blattner cone membership and quantitative `ℓ¹` asymptotic K-support bound. -/
theorem rescaled_blattner_cone_approx {p₁ q₁ : ℕ} (q : LeviGrading p₁ q₁)
    (lam : (Fin p₁ → ℤ) × (Fin q₁ → ℤ)) (n : (Bool × Fin p₁ × Fin q₁) →₀ ℕ)
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {M : R} (hM : 0 < M) :
    M⁻¹ • (intCastWeight R (blattnerShift q lam n) - intCastWeight R (blattnerBase q lam)) ∈
        asymptoticCone q R ∧
      weightNorm (M⁻¹ • intCastWeight R (blattnerShift q lam n) -
          M⁻¹ • (intCastWeight R (blattnerShift q lam n) -
            intCastWeight R (blattnerBase q lam))) =
        M⁻¹ * weightNorm (intCastWeight R (blattnerBase q lam)) := by
  have hMinv : 0 ≤ M⁻¹ := inv_nonneg.2 (le_of_lt hM)
  refine ⟨(mem_asymptoticCone_iff q R _).2
    ⟨fun r => M⁻¹ * (n r : R), fun r _ => mul_nonneg hMinv (Nat.cast_nonneg (n r)), ?_⟩, ?_⟩
  · rw [← intCastWeight_sub]
    have hdiff : blattnerShift q lam n - blattnerBase q lam =
        ∑ r ∈ nilradicalRoots q, (n r : ℤ) • noncompactRoot ℤ r := by simp [blattnerShift]
    rw [hdiff, intCastWeight_sum_nsmul, coneCombo, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_smul _ _ _
  · rw [smul_sub, sub_sub_cancel]
    simp only [weightNorm, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      abs_mul, abs_of_nonneg hMinv, ← Finset.mul_sum, mul_add]

/-! ### 5. Kobayashi's Discrete Decomposability Criterion and Unitary Block Characterizations -/

/-- Kobayashi's cone-kernel disjointness condition `C_K(A_𝔮(λ)) ∩ ker(pr_{𝔨* → (𝔨')*}) = {0}`. -/
def IsKernelDisjoint {p₀ q₀ p₁ q₁ : ℕ} (emb : SubpairMap p₀ q₀ p₁ q₁) (q : LeviGrading p₁ q₁)
    (R : Type*) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] : Prop :=
  ∀ w : (Fin p₁ → R) × (Fin q₁ → R),
    w ∈ asymptoticCone q R → w ∈ projKernel emb R → w = 0

/-- Existence of a compactly factored separating functional `ξ₀ ∈ 𝔱₀` strictly positive (`≥ 1`)
on every projected nilradical root `pr(β_r)` for `r ∈ Δ(𝔲 ∩ 𝔭_ℂ)`. -/
def HasCompactSeparator {p₀ q₀ p₁ q₁ : ℕ} (emb : SubpairMap p₀ q₀ p₁ q₁) (q : LeviGrading p₁ q₁)
    (R : Type*) [CommRing R] [LinearOrder R] : Prop :=
  ∃ xi₀ : (Fin p₀ → R) × (Fin q₀ → R),
    ∀ r ∈ nilradicalRoots q, (1 : R) ≤ torusPairing (compactProj emb R (noncompactRoot R r)) xi₀

/-- Combinatorial condition that every root in `Δ(𝔲 ∩ 𝔭_ℂ)` meets the `U(p₀) × U(q₀)` block. -/
def AllRootsHitSubpair {p₀ q₀ p₁ q₁ : ℕ} (emb : SubpairMap p₀ q₀ p₁ q₁)
    (q : LeviGrading p₁ q₁) : Prop :=
  ∀ r ∈ nilradicalRoots q, HitsSubpair emb r

/-- `K'`-admissibility of the restricted Blattner spectrum over every `K'`-weight `tau`. -/
def IsAdmissibleBranching {p₀ q₀ p₁ q₁ : ℕ} (emb : SubpairMap p₀ q₀ p₁ q₁)
    (q : LeviGrading p₁ q₁) (lam : (Fin p₁ → ℤ) × (Fin q₁ → ℤ)) : Prop :=
  ∀ tau : (Fin p₀ → ℤ) × (Fin q₀ → ℤ),
    { n : (Bool × Fin p₁ × Fin q₁) →₀ ℕ |
      n.support ⊆ nilradicalRoots q ∧ compactProj emb ℤ (blattnerShift q lam n) = tau }.Finite

/-- Projected linear-functional coercivity `∑ c_r ≤ ⟨pr(coneCombo q c), ξ₀⟩` for `c ≥ 0`. -/
theorem sum_coeff_le_projected_pairing {p₀ q₀ p₁ q₁ : ℕ}
    (emb : SubpairMap p₀ q₀ p₁ q₁) (q : LeviGrading p₁ q₁)
    {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {xi₀ : (Fin p₀ → R) × (Fin q₀ → R)}
    (hxi : ∀ r ∈ nilradicalRoots q,
      (1 : R) ≤ torusPairing (compactProj emb R (noncompactRoot R r)) xi₀)
    {c : (Bool × Fin p₁ × Fin q₁) → R} (hc : ∀ r ∈ nilradicalRoots q, 0 ≤ c r) :
    ∑ r ∈ nilradicalRoots q, c r ≤ torusPairing (compactProj emb R (coneCombo q c)) xi₀ := by
  rw [coneCombo, map_sum, torusPairing_sum_left]
  refine Finset.sum_le_sum fun r hr => ?_
  rw [map_smul, torusPairing_smul_left]
  simpa using mul_le_mul_of_nonneg_left (hxi r hr) (hc r hr)

/-- Any compact separator `HasCompactSeparator emb q R` implies `IsKernelDisjoint emb q R`. -/
theorem isKernelDisjoint_of_separator {p₀ q₀ p₁ q₁ : ℕ}
    {emb : SubpairMap p₀ q₀ p₁ q₁} {q : LeviGrading p₁ q₁}
    {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (hsep : HasCompactSeparator emb q R) : IsKernelDisjoint emb q R := by
  rcases hsep with ⟨xi₀, hxi⟩
  intro w hw hker
  rcases (mem_asymptoticCone_iff q R w).1 hw with ⟨c, hc, rfl⟩
  have hproj0 : compactProj emb R (coneCombo q c) = 0 := hker
  have hle := sum_coeff_le_projected_pairing emb q hxi hc
  rw [hproj0] at hle
  simp only [torusPairing, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero] at hle
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hc).1 (le_antisymm hle (Finset.sum_nonneg hc))
  rw [coneCombo]
  exact Finset.sum_eq_zero fun r hr => by simp [hall0 r hr]

/-- `IsKernelDisjoint emb q R` forces `AllRootsHitSubpair emb q`. -/
theorem allRootsHit_of_kernelDisjoint {p₀ q₀ p₁ q₁ : ℕ}
    {emb : SubpairMap p₀ q₀ p₁ q₁} {q : LeviGrading p₁ q₁}
    {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (hdisj : IsKernelDisjoint emb q R) : AllRootsHitSubpair emb q := by
  intro r hr
  by_contra hnot
  exact noncompactRoot_ne_zero R r (hdisj (noncompactRoot R r)
    (noncompactRoot_mem_asymptoticCone R hr)
    ((noncompactRoot_mem_projKernel_iff emb R r).2 hnot))

private theorem sum_mul_le_sum_abs {n : ℕ} (u v : Fin n → ℤ) {M : ℤ}
    (hM : ∀ k : Fin n, |v k| ≤ M) :
    (∑ k : Fin n, u k * v k) ≤ M * ∑ k : Fin n, |u k| := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [mul_comm (u k)]
  exact (le_abs_self _).trans ((abs_mul _ _).trans_le
    (mul_le_mul_of_nonneg_right (hM k) (abs_nonneg _)))

private theorem abs_torusPairing_le_norm {p₀ q₀ : ℕ} (u xi₀ : (Fin p₀ → ℤ) × (Fin q₀ → ℤ)) :
    torusPairing u xi₀ ≤ weightNorm xi₀ * weightNorm u := by
  have hs1 := sum_mul_le_sum_abs u.1 xi₀.1 (M := weightNorm xi₀) fun i₀ =>
    le_add_of_le_of_nonneg
      (Finset.single_le_sum (fun k _ => abs_nonneg (xi₀.1 k)) (Finset.mem_univ i₀))
      (Finset.sum_nonneg fun k _ => abs_nonneg (xi₀.2 k))
  have hs2 := sum_mul_le_sum_abs u.2 xi₀.2 (M := weightNorm xi₀) fun j₀ =>
    le_add_of_nonneg_of_le (Finset.sum_nonneg fun k _ => abs_nonneg (xi₀.1 k))
      (Finset.single_le_sum (fun k _ => abs_nonneg (xi₀.2 k)) (Finset.mem_univ j₀))
  simpa only [torusPairing, weightNorm, mul_add] using add_le_add hs1 hs2

/-- Finite set of Blattner multi-indices projecting into the closed `ℓ¹`-ball of radius `B`
around `tau₀`, given a compact separator `xi₀`. -/
noncomputable def restrictedBallFiber {p₀ q₀ p₁ q₁ : ℕ} (emb : SubpairMap p₀ q₀ p₁ q₁)
    (q : LeviGrading p₁ q₁) (lam : (Fin p₁ → ℤ) × (Fin q₁ → ℤ))
    (xi₀ tau₀ : (Fin p₀ → ℤ) × (Fin q₀ → ℤ)) (B : ℕ) :
    Finset ((Bool × Fin p₁ × Fin q₁) →₀ ℕ) :=
  (boundedMultiIndices q
    (weightNorm xi₀ *
      ((B : ℤ) + weightNorm (tau₀ - compactProj emb ℤ (blattnerBase q lam)))).natAbs).filter
    fun n => weightNorm (compactProj emb ℤ (blattnerShift q lam n) - tau₀) ≤ (B : ℤ)

/-- Exact bounded-ball finiteness theorem for `restrictedBallFiber`. -/
theorem mem_restrictedBallFiber_iff {p₀ q₀ p₁ q₁ : ℕ}
    (emb : SubpairMap p₀ q₀ p₁ q₁) (q : LeviGrading p₁ q₁)
    (lam : (Fin p₁ → ℤ) × (Fin q₁ → ℤ)) {xi₀ : (Fin p₀ → ℤ) × (Fin q₀ → ℤ)}
    (hxi : ∀ r ∈ nilradicalRoots q,
      (1 : ℤ) ≤ torusPairing (compactProj emb ℤ (noncompactRoot ℤ r)) xi₀)
    (tau₀ : (Fin p₀ → ℤ) × (Fin q₀ → ℤ)) (B : ℕ) (n : (Bool × Fin p₁ × Fin q₁) →₀ ℕ) :
    n ∈ restrictedBallFiber emb q lam xi₀ tau₀ B ↔
      n.support ⊆ nilradicalRoots q ∧
        weightNorm (compactProj emb ℤ (blattnerShift q lam n) - tau₀) ≤ (B : ℤ) := by
  simp only [restrictedBallFiber, Finset.mem_filter, mem_boundedMultiIndices_iff]
  refine ⟨fun ⟨⟨hs, _⟩, hb⟩ => ⟨hs, hb⟩, fun ⟨hsupp, hball⟩ => ⟨⟨hsupp, fun r hr => ?_⟩, hball⟩⟩
  have hnr : (n r : ℤ) ≤ ∑ x ∈ nilradicalRoots q, (n x : ℤ) :=
    Finset.single_le_sum (fun x _ => Nat.cast_nonneg (n x)) hr
  have hcombo : compactProj emb ℤ (coneCombo q (fun x => (n x : ℤ))) =
      (compactProj emb ℤ (blattnerShift q lam n) - tau₀) +
        (tau₀ - compactProj emb ℤ (blattnerBase q lam)) := by
    have hsub : coneCombo q (fun x => (n x : ℤ)) = blattnerShift q lam n - blattnerBase q lam := by
      simp [blattnerShift, coneCombo]
    rw [hsub, map_sub]
    abel
  have hcoerc := sum_coeff_le_projected_pairing emb q hxi
    (c := fun x => (n x : ℤ)) (fun x _ => Nat.cast_nonneg (n x))
  rw [hcombo, torusPairing_add_left] at hcoerc
  have hb1 := abs_torusPairing_le_norm (compactProj emb ℤ (blattnerShift q lam n) - tau₀) xi₀
  have hb2 := abs_torusPairing_le_norm (tau₀ - compactProj emb ℤ (blattnerBase q lam)) xi₀
  have hmul := mul_le_mul_of_nonneg_left hball (weightNorm_nonneg_and_eq_zero xi₀).1
  have htot : (n r : ℤ) ≤ weightNorm xi₀ *
      ((B : ℤ) + weightNorm (tau₀ - compactProj emb ℤ (blattnerBase q lam))) := by linarith
  have htot_abs := htot.trans Int.le_natAbs
  omega

/-- Kobayashi's `K'`-admissibility criterion: existence of a compact separator implies finite
multiplicity of every restricted `K'`-weight `tau` and every bounded `ℓ¹`-ball around `tau₀`. -/
theorem admissible_of_separator {p₀ q₀ p₁ q₁ : ℕ}
    {emb : SubpairMap p₀ q₀ p₁ q₁} {q : LeviGrading p₁ q₁}
    (lam : (Fin p₁ → ℤ) × (Fin q₁ → ℤ)) (hsep : HasCompactSeparator emb q ℤ) :
    IsAdmissibleBranching emb q lam ∧
      ∀ (tau₀ : (Fin p₀ → ℤ) × (Fin q₀ → ℤ)) (B : ℕ),
        { n : (Bool × Fin p₁ × Fin q₁) →₀ ℕ |
          n.support ⊆ nilradicalRoots q ∧
            weightNorm (compactProj emb ℤ (blattnerShift q lam n) - tau₀) ≤ (B : ℤ) }.Finite := by
  rcases hsep with ⟨xi₀, hxi⟩
  have hball : ∀ (tau₀ : (Fin p₀ → ℤ) × (Fin q₀ → ℤ)) (B : ℕ),
      { n : (Bool × Fin p₁ × Fin q₁) →₀ ℕ |
        n.support ⊆ nilradicalRoots q ∧
          weightNorm (compactProj emb ℤ (blattnerShift q lam n) - tau₀) ≤ (B : ℤ) }.Finite :=
    fun tau₀ B => (restrictedBallFiber emb q lam xi₀ tau₀ B).finite_toSet.subset fun n hn =>
      (mem_restrictedBallFiber_iff emb q lam hxi tau₀ B n).2 hn
  exact ⟨fun tau => (hball tau 0).subset fun n ⟨hsupp, htau⟩ =>
    ⟨hsupp, by simp [htau, weightNorm]⟩, hball⟩

/-- Formal basis index subtype `{n // n.support ⊆ nilradicalRoots q}` of Blattner K-shifts. -/
def BlattnerBasis {p₁ q₁ : ℕ} (q : LeviGrading p₁ q₁) : Type :=
  { n : (Bool × Fin p₁ × Fin q₁) →₀ ℕ // n.support ⊆ nilradicalRoots q }

/-- `K'`-isotypic linear projection on `BlattnerBasis q →₀ R` at restricted weight `tau`. -/
noncomputable def isotypicProj {p₀ q₀ p₁ q₁ : ℕ} (emb : SubpairMap p₀ q₀ p₁ q₁)
    (q : LeviGrading p₁ q₁) (lam : (Fin p₁ → ℤ) × (Fin q₁ → ℤ)) (R : Type*) [Semiring R]
    (tau : (Fin p₀ → ℤ) × (Fin q₀ → ℤ)) : (BlattnerBasis q →₀ R) →ₗ[R] (BlattnerBasis q →₀ R) where
  toFun v := v.filter fun b => compactProj emb ℤ (blattnerShift q lam b.1) = tau
  map_add' _ _ := Finsupp.filter_add
  map_smul' _ _ := Finsupp.filter_smul

/-- Evaluation of `isotypicProj` at a basis element `b`. -/
theorem isotypicProj_apply {p₀ q₀ p₁ q₁ : ℕ} (emb : SubpairMap p₀ q₀ p₁ q₁)
    (q : LeviGrading p₁ q₁) (lam : (Fin p₁ → ℤ) × (Fin q₁ → ℤ)) (R : Type*) [Semiring R]
    (tau : (Fin p₀ → ℤ) × (Fin q₀ → ℤ)) (v : BlattnerBasis q →₀ R) (b : BlattnerBasis q) :
    isotypicProj emb q lam R tau v b =
      if compactProj emb ℤ (blattnerShift q lam b.1) = tau then v b else 0 :=
  Finsupp.filter_apply _ v b

/-- `K'`-isotypic submodule `V_{𝔮,λ}[tau]` inside the formal Blattner module. -/
noncomputable def isotypicSubmodule {p₀ q₀ p₁ q₁ : ℕ} (emb : SubpairMap p₀ q₀ p₁ q₁)
    (q : LeviGrading p₁ q₁) (lam : (Fin p₁ → ℤ) × (Fin q₁ → ℤ)) (R : Type*) [Semiring R]
    (tau : (Fin p₀ → ℤ) × (Fin q₀ → ℤ)) : Submodule R (BlattnerBasis q →₀ R) :=
  LinearMap.range (isotypicProj emb q lam R tau)

/-- Zero vector belongs to `isotypicSubmodule emb q lam R tau` for every `tau`. -/
theorem zero_mem_isotypicSubmodule {p₀ q₀ p₁ q₁ : ℕ} (emb : SubpairMap p₀ q₀ p₁ q₁)
    (q : LeviGrading p₁ q₁) (lam : (Fin p₁ → ℤ) × (Fin q₁ → ℤ)) (R : Type*) [Semiring R]
    (tau : (Fin p₀ → ℤ) × (Fin q₀ → ℤ)) :
    (0 : BlattnerBasis q →₀ R) ∈ isotypicSubmodule emb q lam R tau :=
  Submodule.zero_mem (isotypicSubmodule emb q lam R tau)

/-- Algebraic direct-sum discrete decomposability of the formal Blattner `(𝔱', K')`-module:
exhaustive finite `K'`-isotypic reconstruction `∑ tau, Π_tau(v) = v` (zero remainder), pairwise
disjoint isotypic submodules, and finite generation `Submodule.FG` of every `K'`-isotypic block. -/
def HasDiscreteBranching {p₀ q₀ p₁ q₁ : ℕ} (emb : SubpairMap p₀ q₀ p₁ q₁)
    (q : LeviGrading p₁ q₁) (lam : (Fin p₁ → ℤ) × (Fin q₁ → ℤ))
    (R : Type*) [Semiring R] : Prop :=
  (∀ v : BlattnerBasis q →₀ R,
    ∑ tau ∈ v.support.image (fun b => compactProj emb ℤ (blattnerShift q lam b.1)),
      isotypicProj emb q lam R tau v = v) ∧
    (∀ tau₁ tau₂ : (Fin p₀ → ℤ) × (Fin q₀ → ℤ), tau₁ ≠ tau₂ →
      Disjoint (isotypicSubmodule emb q lam R tau₁) (isotypicSubmodule emb q lam R tau₂)) ∧
    ∀ tau : (Fin p₀ → ℤ) × (Fin q₀ → ℤ), (isotypicSubmodule emb q lam R tau).FG

/-- Kobayashi's algebraic discrete decomposability theorem: `HasCompactSeparator emb q ℤ`
implies `HasDiscreteBranching emb q lam R` over any commutative ring `R`. -/
theorem discreteBranching_of_separator {p₀ q₀ p₁ q₁ : ℕ}
    {emb : SubpairMap p₀ q₀ p₁ q₁} {q : LeviGrading p₁ q₁}
    (lam : (Fin p₁ → ℤ) × (Fin q₁ → ℤ)) (R : Type*) [CommRing R]
    (hsep : HasCompactSeparator emb q ℤ) : HasDiscreteBranching emb q lam R := by
  have hadm : IsAdmissibleBranching emb q lam := (admissible_of_separator lam hsep).1
  have hsum_app : ∀ {ι : Type} (s : Finset ι) (g : ι → (BlattnerBasis q →₀ R))
      (b' : BlattnerBasis q), (∑ x ∈ s, g x) b' = ∑ x ∈ s, g x b' := fun s g b' => by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]
  refine ⟨fun v => ?_, fun tau₁ tau₂ hne => ?_, fun tau => ?_⟩
  · ext b
    rw [hsum_app (v.support.image _) (fun tau => isotypicProj emb q lam R tau v) b]
    by_cases hb : b ∈ v.support
    · rw [Finset.sum_eq_single (compactProj emb ℤ (blattnerShift q lam b.1))]
      · simp [isotypicProj_apply]
      · exact fun _ _ hne => by simp [isotypicProj_apply, hne.symm]
      · exact fun habs => False.elim (habs (Finset.mem_image_of_mem _ hb))
    · have hv0 : v b = 0 := Finsupp.notMem_support_iff.1 hb
      rw [hv0, Finset.sum_eq_zero fun _ _ => by simp [isotypicProj_apply, hv0]]
  · rw [Submodule.disjoint_def]
    rintro v ⟨u₁, rfl⟩ ⟨u₂, hu₂⟩
    ext b
    have h2 := congr_arg (fun f => f b) hu₂
    simp only [isotypicProj_apply] at h2 ⊢
    by_cases hb1 : compactProj emb ℤ (blattnerShift q lam b.1) = tau₁
    · simpa [hb1, hne] using h2.symm
    · simp [hb1]
  · classical
    have hfin_sub : { b : BlattnerBasis q |
        compactProj emb ℤ (blattnerShift q lam b.1) = tau }.Finite :=
      Set.Finite.of_finite_image ((hadm tau).subset fun _ ⟨b, hb, hw⟩ => hw ▸ ⟨b.2, hb⟩)
        Subtype.val_injective.injOn
    let F : Finset (BlattnerBasis q) := hfin_sub.toFinset
    refine ⟨F.image fun b => Finsupp.single b (1 : R), le_antisymm (Submodule.span_le.2 ?_) ?_⟩
    · intro w hw
      rcases Finset.mem_image.1 (Finset.mem_coe.1 hw) with ⟨b, hbF, rfl⟩
      have hbtau : compactProj emb ℤ (blattnerShift q lam b.1) = tau :=
        (Set.Finite.mem_toFinset hfin_sub).1 hbF
      refine ⟨Finsupp.single b 1, Finsupp.ext fun b' => ?_⟩
      by_cases hbb : b' = b
      · subst hbb
        simp [isotypicProj_apply, hbtau]
      · simp [isotypicProj_apply, Ne.symm hbb]
    · rintro w ⟨u, rfl⟩
      have hdecomp : isotypicProj emb q lam R tau u =
          ∑ b ∈ F, isotypicProj emb q lam R tau u b • Finsupp.single b (1 : R) := by
        ext b'
        rw [hsum_app F (fun b => isotypicProj emb q lam R tau u b • Finsupp.single b (1 : R)) b']
        by_cases hb' : b' ∈ F
        · rw [Finset.sum_eq_single b']
          · simp
          · exact fun _ _ hne => by simp [hne]
          · exact fun h => False.elim (h hb')
        · have hne_tau : compactProj emb ℤ (blattnerShift q lam b'.1) ≠ tau :=
            fun htau => hb' ((Set.Finite.mem_toFinset hfin_sub).2 htau)
          rw [Finset.sum_eq_zero fun b hbF => by simp [show b ≠ b' from fun e => hb' (e ▸ hbF)]]
          simp [isotypicProj_apply, hne_tau]
      rw [hdecomp]
      exact Submodule.sum_mem _ fun b hbF =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem _ hbF))

/-- Holomorphic chamber condition: every noncompact nilradical root lies in `𝔭⁺` (`r.1 = true`). -/
def IsHolomorphicChamber {p₁ q₁ : ℕ} (q : LeviGrading p₁ q₁) : Prop :=
  ∀ r ∈ nilradicalRoots q, r.1 = true

/-- Antiholomorphic chamber condition: every noncompact nilradical root lies in `𝔭⁻`. -/
def IsAntiholomorphic {p₁ q₁ : ℕ} (q : LeviGrading p₁ q₁) : Prop :=
  ∀ r ∈ nilradicalRoots q, r.1 = false

/-- Ground verification that `holomorphicGrading` is a holomorphic chamber. -/
theorem isHolomorphic_holomorphicGrading : IsHolomorphicChamber holomorphicGrading := by
  rintro ⟨b, ⟨iv, hiv⟩, ⟨jv, hjv⟩⟩ hr
  cases b
  · exfalso
    have hpos := (mem_nilradicalRoots holomorphicGrading _).1 hr
    simp only [gradingEval, Bool.false_eq_true, ↓reduceIte] at hpos
    match iv, jv with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1 => simp [holomorphicGrading] at hpos
    | _ + 3, _ | _, _ + 2 => omega
  · rfl

/-- Ground verification that `antiholomorphicGrading` is an antiholomorphic chamber. -/
theorem isAntiholomorphic_ground : IsAntiholomorphic antiholomorphicGrading := by
  rintro ⟨b, ⟨iv, hiv⟩, ⟨jv, hjv⟩⟩ hr
  cases b
  · rfl
  · exfalso
    have hpos := (mem_nilradicalRoots antiholomorphicGrading _).1 hr
    simp only [gradingEval, ↓reduceIte] at hpos
    match iv, jv with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 => simp [antiholomorphicGrading] at hpos
    | _ + 2, _ | _, _ + 3 => omega

private theorem single_one_nonneg {N : ℕ} {R : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (a x : Fin N) :
    (0 : R) ≤ (Pi.single a (1 : R) : Fin N → R) x := by
  by_cases h : x = a
  · simp [h]
  · simp [Pi.single_eq_of_ne h]

private theorem hits_holomorphic_root_pairing {p₀ q₀ p₁ q₁ : ℕ} (emb : SubpairMap p₀ q₀ p₁ q₁)
    (R : Type*) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {i : Fin p₁} {j : Fin q₁} (hhit : HitsSubpair emb (true, i, j)) :
    (1 : R) ≤ torusPairing (compactProj emb R (noncompactRoot R (true, i, j)))
      (fun _ => 1, fun _ => -1) := by
  simp only [torusPairing, compactProj_fst, compactProj_snd, noncompactRoot, ↓reduceIte,
    Pi.neg_apply, mul_one, mul_neg, neg_neg]
  rcases hhit with ⟨i₀, hi₀⟩ | ⟨j₀, hj₀⟩
  · have h1 : (1 : R) = (Pi.single i (1 : R) : Fin p₁ → R) (emb.posIdx i₀) := by simp [hi₀]
    exact le_add_of_le_of_nonneg (h1.trans_le
      (Finset.single_le_sum (fun k _ => single_one_nonneg i (emb.posIdx k)) (Finset.mem_univ i₀)))
      (Finset.sum_nonneg fun k _ => single_one_nonneg j (emb.negIdx k))
  · have h2 : (1 : R) = (Pi.single j (1 : R) : Fin q₁ → R) (emb.negIdx j₀) := by simp [hj₀]
    exact le_add_of_nonneg_of_le
      (Finset.sum_nonneg fun k _ => single_one_nonneg i (emb.posIdx k)) (h2.trans_le
        (Finset.single_le_sum (fun k _ => single_one_nonneg j (emb.negIdx k))
          (Finset.mem_univ j₀)))

/-- Unitary holomorphic block criterion constructing compact separator `ξ₀ = (1, -1) ∈ 𝔱₀`. -/
theorem separator_of_holomorphic_hits {p₀ q₀ p₁ q₁ : ℕ}
    {emb : SubpairMap p₀ q₀ p₁ q₁} {q : LeviGrading p₁ q₁}
    (R : Type*) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (hq : IsHolomorphicChamber q) (hhit : AllRootsHitSubpair emb q) :
    HasCompactSeparator emb q R :=
  ⟨(fun _ => 1, fun _ => -1), fun ⟨b, i, j⟩ hr => by
    obtain rfl : b = true := hq (b, i, j) hr
    exact hits_holomorphic_root_pairing emb R (hhit (true, i, j) hr)⟩

/-- Unitary antiholomorphic block criterion constructing compact separator `ξ₀ = (-1, 1) ∈ 𝔱₀`. -/
theorem separator_of_antiholomorphic {p₀ q₀ p₁ q₁ : ℕ}
    {emb : SubpairMap p₀ q₀ p₁ q₁} {q : LeviGrading p₁ q₁}
    (R : Type*) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (hq : IsAntiholomorphic q) (hhit : AllRootsHitSubpair emb q) :
    HasCompactSeparator emb q R :=
  ⟨(fun _ => -1, fun _ => 1), fun ⟨b, i, j⟩ hr => by
    obtain rfl : b = false := hq (b, i, j) hr
    have heq : torusPairing (compactProj emb R (noncompactRoot R (false, i, j)))
        (fun _ => -1, fun _ => 1) =
        torusPairing (compactProj emb R (noncompactRoot R (true, i, j)))
          (fun _ => 1, fun _ => -1) := by
      rw [← Bool.not_true, noncompactRoot_flip R (true, i, j), map_neg, torusPairing_neg_left]
      simp only [torusPairing, mul_neg, mul_one, Finset.sum_neg_distrib]
      ring
    exact heq ▸ hits_holomorphic_root_pairing emb R (hhit (false, i, j) hr)⟩

/-- Surjectivity on either signature block guarantees `HitsSubpair emb r` for every root `r`. -/
theorem hitsSubpair_of_surjective {p₀ q₀ p₁ q₁ : ℕ} {emb : SubpairMap p₀ q₀ p₁ q₁}
    (hsurj : Function.Surjective emb.posIdx ∨ Function.Surjective emb.negIdx)
    (r : Bool × Fin p₁ × Fin q₁) : HitsSubpair emb r :=
  hsurj.elim (fun hp => Or.inl (hp r.2.1)) (fun hn => Or.inr (hn r.2.2))

/-- Equal negative rank `q₀ = q₁` on an injective subpair yields `AllRootsHitSubpair`. -/
theorem allRootsHit_of_eq_neg_rank {p₀ q₀ p₁ : ℕ}
    {emb : SubpairMap p₀ q₀ p₁ q₀} (hemb : IsInjectiveSubpair emb) (q : LeviGrading p₁ q₀) :
    AllRootsHitSubpair emb q :=
  fun r _ => hitsSubpair_of_surjective (Or.inr (Finite.injective_iff_surjective.1 hemb.2.2)) r

/-- Equal positive rank `p₀ = p₁` on an injective subpair yields `AllRootsHitSubpair`. -/
theorem allRootsHit_of_eq_pos_rank {p₀ q₀ q₁ : ℕ}
    {emb : SubpairMap p₀ q₀ p₀ q₁} (hemb : IsInjectiveSubpair emb) (q : LeviGrading p₀ q₁) :
    AllRootsHitSubpair emb q :=
  fun r _ => hitsSubpair_of_surjective (Or.inl (Finite.injective_iff_surjective.1 hemb.2.1)) r

/-- Universal corank-one discrete decomposability (Kobayashi 1994, Corollary 3.4):
every θ-stable parabolic `q : LeviGrading (p₀ + 1) q₀` is `K'`-admissible and discretely
decomposable upon restriction along any injective subpair `U(p₀, q₀) ≤ U(p₀ + 1, q₀)`. -/
theorem corank_one_pos_discrete {p₀ q₀ : ℕ}
    {emb : SubpairMap p₀ q₀ (p₀ + 1) q₀} (hemb : IsInjectiveSubpair emb)
    (q : LeviGrading (p₀ + 1) q₀) (lam : (Fin (p₀ + 1) → ℤ) × (Fin q₀ → ℤ))
    (R : Type*) [CommRing R] :
    HasCompactSeparator emb q ℤ ∧ IsKernelDisjoint emb q ℤ ∧
      IsAdmissibleBranching emb q lam ∧ HasDiscreteBranching emb q lam R := by
  have hcard_lt :
      (Finset.univ.image emb.posIdx).card < (Finset.univ : Finset (Fin (p₀ + 1))).card := by
    simp [Finset.card_image_of_injective _ hemb.2.1]
  obtain ⟨i_c, _, hic_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  have hcard_sdiff : (Finset.univ \ Finset.univ.image emb.posIdx).card = 1 := by
    rw [Finset.card_sdiff]
    simp [Finset.card_image_of_injective _ hemb.2.1]
  have puniq : ∀ i : Fin (p₀ + 1), (∀ i₀ : Fin p₀, emb.posIdx i₀ ≠ i) → i = i_c := fun i hi => by
    rcases Finset.card_eq_one.1 hcard_sdiff with ⟨x, hx⟩
    have hmi : i ∈ ({x} : Finset _) := hx ▸ by simp [hi]
    have hmc : i_c ∈ ({x} : Finset _) := hx ▸ by simpa using hic_not
    exact (Finset.mem_singleton.1 hmi).trans (Finset.mem_singleton.1 hmc).symm
  have hneg_surj : Function.Surjective emb.negIdx := Finite.injective_iff_surjective.1 hemb.2.2
  let xi₀ : (Fin p₀ → ℤ) × (Fin q₀ → ℤ) :=
    (fun i₀ => q.posLevel (emb.posIdx i₀) - q.posLevel i_c,
      fun j₀ => q.negLevel (emb.negIdx j₀) - q.posLevel i_c)
  have hincl : compactIncl emb ℤ xi₀ =
      (fun i => q.posLevel i - q.posLevel i_c, fun j => q.negLevel j - q.posLevel i_c) := by
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · simp only [compactIncl, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hex : ∃ i₀ : Fin p₀, emb.posIdx i₀ = i
      · rcases hex with ⟨i₀, rfl⟩
        rw [Finset.sum_eq_single i₀]
        · simp [xi₀]
        · exact fun _ _ hne => by simp [hemb.2.1.ne hne]
        · exact fun habs => False.elim (habs (Finset.mem_univ i₀))
      · have hall : ∀ i₀ : Fin p₀, emb.posIdx i₀ ≠ i := fun i₀ hi₀ => hex ⟨i₀, hi₀⟩
        rw [Finset.sum_eq_zero fun i₀ _ => by simp [hall i₀], puniq i hall, sub_self]
    · simp only [compactIncl, LinearMap.coe_mk, AddHom.coe_mk]
      obtain ⟨j₀, rfl⟩ := hneg_surj j
      rw [Finset.sum_eq_single j₀]
      · simp [xi₀]
      · exact fun _ _ hne => by simp [hemb.2.2.ne hne]
      · exact fun habs => False.elim (habs (Finset.mem_univ j₀))
  have hsep : HasCompactSeparator emb q ℤ := ⟨xi₀, fun r hr => by
    rw [← torusPairing_compactIncl, hincl, torusPairing_noncompactRoot]
    have hge := one_le_gradingEval_of_mem hr
    rcases r with ⟨b, i, j⟩
    cases b
    · simp only [gradingEval, Bool.false_eq_true, ↓reduceIte] at hge ⊢
      linarith
    · simp only [gradingEval, ↓reduceIte] at hge ⊢
      linarith⟩
  exact ⟨hsep, isKernelDisjoint_of_separator hsep,
    (admissible_of_separator lam hsep).1, discreteBranching_of_separator lam R hsep⟩

/-! ### 6. Converse Ray Obstruction, Bistrict Rank Failure, and Ground Verifications -/

/-- Ray multi-index `m • δ_{r₀}` supported on a single noncompact root `r₀`. -/
noncomputable def rayMultiIndex {p₁ q₁ : ℕ} (r₀ : Bool × Fin p₁ × Fin q₁) (m : ℕ) :
    (Bool × Fin p₁ × Fin q₁) →₀ ℕ :=
  Finsupp.single r₀ m

/-- Exact Blattner shift along `rayMultiIndex r₀ m` for `r₀ ∈ nilradicalRoots q`. -/
theorem blattnerShift_rayMultiIndex {p₁ q₁ : ℕ} {q : LeviGrading p₁ q₁}
    (lam : (Fin p₁ → ℤ) × (Fin q₁ → ℤ))
    {r₀ : Bool × Fin p₁ × Fin q₁} (hr₀ : r₀ ∈ nilradicalRoots q) (m : ℕ) :
    blattnerShift q lam (rayMultiIndex r₀ m) =
      blattnerBase q lam + (m : ℤ) • noncompactRoot ℤ r₀ := by
  simp only [blattnerShift, rayMultiIndex]
  congr 1
  rw [Finset.sum_eq_single r₀]
  · simp
  · exact fun r _ hne => by simp [hne.symm]
  · exact fun habs => False.elim (habs hr₀)

/-- Distinct ray multiplicities `m₁ ≠ m₂` produce distinct Blattner K-weights. -/
theorem injective_blattnerShift_ray {p₁ q₁ : ℕ} {q : LeviGrading p₁ q₁}
    (lam : (Fin p₁ → ℤ) × (Fin q₁ → ℤ))
    {r₀ : Bool × Fin p₁ × Fin q₁} (hr₀ : r₀ ∈ nilradicalRoots q) :
    Function.Injective fun m : ℕ => blattnerShift q lam (rayMultiIndex r₀ m) := by
  intro m₁ m₂ heq
  simp only [blattnerShift_rayMultiIndex lam hr₀, add_right_inj] at heq
  rcases r₀ with ⟨b, i, j⟩
  cases b
  · simpa [noncompactRoot] using congr_fun (congr_arg Prod.snd heq) j
  · simpa [noncompactRoot] using congr_fun (congr_arg Prod.fst heq) i

/-- Converse ray obstruction: a null root `r₀ ∈ nilradicalRoots q` with `¬ HitsSubpair emb r₀`
produces infinitely many Blattner multi-indices over `pr(μ_B(λ))`, refuting admissibility. -/
theorem not_admissible_of_null_root {p₀ q₀ p₁ q₁ : ℕ}
    {emb : SubpairMap p₀ q₀ p₁ q₁} {q : LeviGrading p₁ q₁}
    (lam : (Fin p₁ → ℤ) × (Fin q₁ → ℤ)) {r₀ : Bool × Fin p₁ × Fin q₁}
    (hr₀ : r₀ ∈ nilradicalRoots q) (hnull : ¬ HitsSubpair emb r₀) :
    { n : (Bool × Fin p₁ × Fin q₁) →₀ ℕ |
      n.support ⊆ nilradicalRoots q ∧
        compactProj emb ℤ (blattnerShift q lam n) =
          compactProj emb ℤ (blattnerBase q lam) }.Infinite ∧
      ¬ IsAdmissibleBranching emb q lam := by
  have hker : noncompactRoot ℤ r₀ ∈ projKernel emb ℤ :=
    (noncompactRoot_mem_projKernel_iff emb ℤ r₀).2 hnull
  have hinj : Function.Injective (rayMultiIndex r₀) := fun m₁ m₂ hm =>
    injective_blattnerShift_ray lam hr₀ (congr_arg (blattnerShift q lam) hm)
  have hinf : { n : (Bool × Fin p₁ × Fin q₁) →₀ ℕ |
      n.support ⊆ nilradicalRoots q ∧
        compactProj emb ℤ (blattnerShift q lam n) =
          compactProj emb ℤ (blattnerBase q lam) }.Infinite :=
    Set.infinite_of_injective_forall_mem hinj fun m => ⟨fun r hr => by
      have hreq : r = r₀ := ((Finsupp.mem_support_single r r₀ m).1 hr).1
      rwa [hreq], by
      rw [blattnerShift_rayMultiIndex lam hr₀, map_add, map_smul]
      have hz : compactProj emb ℤ (noncompactRoot ℤ r₀) = 0 := hker
      simp [hz]⟩
  exact ⟨hinf, fun hadm => hinf (hadm (compactProj emb ℤ (blattnerBase q lam)))⟩

/-- Complete holomorphic necessary-and-sufficient equivalence across all four criteria. -/
theorem holomorphic_admissible_iff_disjoint {p₀ q₀ p₁ q₁ : ℕ}
    {emb : SubpairMap p₀ q₀ p₁ q₁} {q : LeviGrading p₁ q₁}
    (hq : IsHolomorphicChamber q) (lam : (Fin p₁ → ℤ) × (Fin q₁ → ℤ)) :
    (IsAdmissibleBranching emb q lam ↔ IsKernelDisjoint emb q ℤ) ∧
      (IsKernelDisjoint emb q ℤ ↔ HasCompactSeparator emb q ℤ) ∧
      (HasCompactSeparator emb q ℤ ↔ AllRootsHitSubpair emb q) := by
  have h_disj_sep : IsKernelDisjoint emb q ℤ ↔ HasCompactSeparator emb q ℤ :=
    ⟨fun hd => separator_of_holomorphic_hits ℤ hq (allRootsHit_of_kernelDisjoint hd),
      isKernelDisjoint_of_separator⟩
  have h_sep_hit : HasCompactSeparator emb q ℤ ↔ AllRootsHitSubpair emb q :=
    ⟨fun hs => allRootsHit_of_kernelDisjoint (isKernelDisjoint_of_separator hs),
      separator_of_holomorphic_hits ℤ hq⟩
  refine ⟨⟨fun hadm => h_disj_sep.2 (h_sep_hit.2 fun r hr => ?_),
    fun hd => (admissible_of_separator lam (h_disj_sep.1 hd)).1⟩, h_disj_sep, h_sep_hit⟩
  by_contra hnull
  exact (not_admissible_of_null_root lam hr hnull).2 hadm

/-- Universal bistrict rank failure: when `p₀ < p₁` and `q₀ < q₁`, any grading with disjoint
block levels (`∀ i j, q.posLevel i ≠ q.negLevel j`) violates `IsKernelDisjoint` and
`IsAdmissibleBranching`. -/
theorem bistrict_ranks_not_admissible {p₀ q₀ p₁ q₁ : ℕ} (hp : p₀ < p₁) (hq : q₀ < q₁)
    (emb : SubpairMap p₀ q₀ p₁ q₁) (q : LeviGrading p₁ q₁)
    (hdisj_lev : ∀ (i : Fin p₁) (j : Fin q₁), q.posLevel i ≠ q.negLevel j)
    (lam : (Fin p₁ → ℤ) × (Fin q₁ → ℤ)) :
    ¬ IsKernelDisjoint emb q ℤ ∧ ¬ IsAdmissibleBranching emb q lam := by
  have hcp : (Finset.univ.image emb.posIdx).card < (Finset.univ : Finset (Fin p₁)).card :=
    lt_of_le_of_lt Finset.card_image_le (by simpa using hp)
  have hcq : (Finset.univ.image emb.negIdx).card < (Finset.univ : Finset (Fin q₁)).card :=
    lt_of_le_of_lt Finset.card_image_le (by simpa using hq)
  obtain ⟨i_c, _, hic⟩ := Finset.exists_mem_notMem_of_card_lt_card hcp
  obtain ⟨j_c, _, hjc⟩ := Finset.exists_mem_notMem_of_card_lt_card hcq
  have hne := hdisj_lev i_c j_c
  let r_c : Bool × Fin p₁ × Fin q₁ := (decide (q.negLevel j_c < q.posLevel i_c), i_c, j_c)
  have hrc_mem : r_c ∈ nilradicalRoots q := by
    rw [mem_nilradicalRoots]
    by_cases hlt : q.negLevel j_c < q.posLevel i_c
    · simp only [r_c, hlt, decide_true, gradingEval, ↓reduceIte]
      omega
    · simp only [r_c, hlt, decide_false, gradingEval, Bool.false_eq_true, ↓reduceIte]
      omega
  have hrc_null : ¬ HitsSubpair emb r_c := by
    rintro (⟨i₀, hi₀⟩ | ⟨j₀, hj₀⟩)
    · dsimp [r_c] at hi₀
      exact hic (hi₀ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i₀))
    · dsimp [r_c] at hj₀
      exact hjc (hj₀ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j₀))
  exact ⟨fun hkd => hrc_null (allRootsHit_of_kernelDisjoint hkd r_c hrc_mem),
    (not_admissible_of_null_root lam hrc_mem hrc_null).2⟩

/-- Closed ground verification for `U(2, 2) ≤ U(3, 2)` on `holomorphicSubpair`. -/
theorem ground_holomorphic_discrete :
    IsKernelDisjoint holomorphicSubpair holomorphicGrading ℤ ∧
      IsAdmissibleBranching holomorphicSubpair holomorphicGrading 0 ∧
      HasDiscreteBranching holomorphicSubpair holomorphicGrading 0 ℤ := by
  have hsep : HasCompactSeparator holomorphicSubpair holomorphicGrading ℤ :=
    separator_of_holomorphic_hits ℤ isHolomorphic_holomorphicGrading
      (allRootsHit_of_eq_neg_rank isInjectiveSubpair_holomorphicSubpair holomorphicGrading)
  exact ⟨isKernelDisjoint_of_separator hsep,
    (admissible_of_separator 0 hsep).1, discreteBranching_of_separator 0 ℤ hsep⟩

/-- Closed ground verification for `U(2, 2) ≤ U(2, 3)` (`antiholomorphicSubpair`,
`antiholomorphicGrading`). -/
theorem ground_antiholomorphic_discrete :
    IsKernelDisjoint antiholomorphicSubpair antiholomorphicGrading ℤ ∧
      IsAdmissibleBranching antiholomorphicSubpair antiholomorphicGrading 0 ∧
      HasDiscreteBranching antiholomorphicSubpair antiholomorphicGrading 0 ℤ := by
  have hsep : HasCompactSeparator antiholomorphicSubpair antiholomorphicGrading ℤ :=
    separator_of_antiholomorphic ℤ isAntiholomorphic_ground
      (allRootsHit_of_eq_pos_rank isInjectiveSubpair_antiholomorphic antiholomorphicGrading)
  exact ⟨isKernelDisjoint_of_separator hsep,
    (admissible_of_separator 0 hsep).1, discreteBranching_of_separator 0 ℤ hsep⟩

/-- Closed ground counterexample for `U(2, 2) ≤ U(3, 3)` (`bistrictSubpair`, `bistrictGrading`). -/
theorem ground_bistrict_inadmissible :
    (true, (1 : Fin 3), (1 : Fin 3)) ∈ nilradicalRoots bistrictGrading ∧
      noncompactRoot ℤ (true, (1 : Fin 3), (1 : Fin 3)) ∈ projKernel bistrictSubpair ℤ ∧
      ¬ IsKernelDisjoint bistrictSubpair bistrictGrading ℤ ∧
      ¬ IsAdmissibleBranching bistrictSubpair bistrictGrading 0 := by
  have hmem : (true, (1 : Fin 3), (1 : Fin 3)) ∈ nilradicalRoots bistrictGrading := by
    simp [bistrictGrading, gradingEval]
  have hnull : ¬ HitsSubpair bistrictSubpair (true, (1 : Fin 3), (1 : Fin 3)) := by
    rintro (⟨⟨i₀, hi₀⟩, heq⟩ | ⟨⟨j₀, hj₀⟩, heq⟩)
    · match i₀ with
      | 0 | 1 => simp [bistrictSubpair] at heq
      | _ + 2 => omega
    · match j₀ with
      | 0 | 1 => simp [bistrictSubpair] at heq
      | _ + 2 => omega
  exact ⟨hmem, (noncompactRoot_mem_projKernel_iff bistrictSubpair ℤ _).2 hnull,
    fun hkd => hnull (allRootsHit_of_kernelDisjoint hkd _ hmem),
    (not_admissible_of_null_root 0 hmem hnull).2⟩

end RepresentationTheory.RealReductive.KobayashiConeCut
