module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Full Monodromy Local-Global Compatibility and Weight-Monodromy Purity away from p

Formalization of the algebraic, combinatorial, and matrix-theoretic core of Ana Caraiani's full
monodromy local-global compatibility and weight-monodromy purity theorem away from `p` for
regular algebraic polarized cuspidal automorphic representations of `GL_n` over CM fields:
1. **Weil-Deligne Conjugacy & Polarization**: `WeilDeligneRep`, `IsIntertwinedWD`,
   `IsPolarizedPairingWD`, `WeilDeligneEquiv`, scaling laws, and trace/det/charpoly invariance.
2. **Jordan Partitions & Bernstein-Zelevinsky Segments**: `nilpotentShiftMat`, power and nilpotency
   theorems, `ZelevinskySegmentRep`, segment linking, diagonal intertwiners, and Steinberg models.
3. **Monodromy Filtrations & Weight Purity**: `frobEndo`, `monodromyEndo`, filtration stability,
   eigenvalue scaling, non-torsion disjointness, and Deligne `+2k` weight shift and palindrome law.
4. **Igusa Depth Bounds & Zelevinsky Dual Squeeze**: `HasNilpotencyDepth`, dominance antisymmetry,
   conjugate kernel profiles, Macdonald reversal, Caraiani's squeeze, and `n = 2, 3` classification.
5. **Closed Ground Realizations**: Rank-`2` and rank-`3` certificates over `ℚ`, `ZMod 7`, `ZMod 11`.

## References

* A. Caraiani (2012), *Local-global compatibility and the action of monodromy on nearby cycles*,
  Duke Math. J. 161 (12), 2311-2413, Theorem 1.1 and Corollary 1.2.
-/

@[expose] public section

namespace NumberTheory.GaloisRepresentations.CaraianiLneqpWd

private theorem fin2_all {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1

private theorem fin3_all {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

/-! ## Section 1: Frobenius-Monodromy Weil-Deligne Representations and Polarized Conjugacy -/

/-- Concrete algebraic Weil-Deligne representation of rank `n` over `R`. -/
structure WeilDeligneRep (n : ℕ) (R : Type*) where
  /-- Matrix action of a geometric or arithmetic Frobenius lift. -/
  frobMat : Matrix (Fin n) (Fin n) R
  /-- Matrix action of the nilpotent monodromy operator. -/
  monodromyMat : Matrix (Fin n) (Fin n) R
  /-- Local residue-cardinality or cyclotomic norm scalar intertwining Frobenius and monodromy. -/
  normScalar : R

/-- Extensionality for `WeilDeligneRep` triples. -/
theorem weilDeligneRep_ext {n : ℕ} {R : Type*} {W₁ W₂ : WeilDeligneRep n R}
    (hf : W₁.frobMat = W₂.frobMat) (hm : W₁.monodromyMat = W₂.monodromyMat)
    (hq : W₁.normScalar = W₂.normScalar) : W₁ = W₂ := by
  cases W₁
  cases W₂
  simp only [WeilDeligneRep.mk.injEq] at *
  exact ⟨hf, hm, hq⟩

/-- Unramified scalar twist of a `WeilDeligneRep` multiplying Frobenius by `α`. -/
def scalarTwistWD {n : ℕ} {R : Type*} [Semiring R] (α : R)
    (W : WeilDeligneRep n R) : WeilDeligneRep n R :=
  { frobMat := α • W.frobMat, monodromyMat := W.monodromyMat, normScalar := W.normScalar }

@[scoped simp] theorem scalarTwistWD_frobMat {n : ℕ} {R : Type*} [Semiring R] (α : R)
    (W : WeilDeligneRep n R) : (scalarTwistWD α W).frobMat = α • W.frobMat := rfl
@[scoped simp] theorem scalarTwistWD_monodromyMat {n : ℕ} {R : Type*} [Semiring R] (α : R)
    (W : WeilDeligneRep n R) : (scalarTwistWD α W).monodromyMat = W.monodromyMat := rfl
@[scoped simp] theorem scalarTwistWD_normScalar {n : ℕ} {R : Type*} [Semiring R] (α : R)
    (W : WeilDeligneRep n R) : (scalarTwistWD α W).normScalar = W.normScalar := rfl

/-- Matrix conjugation of a `WeilDeligneRep` by transition matrices `P` and `Q`. -/
def conjugateWD {n : ℕ} {R : Type*} [Semiring R]
    (P Q : Matrix (Fin n) (Fin n) R) (W : WeilDeligneRep n R) : WeilDeligneRep n R :=
  { frobMat := P * W.frobMat * Q, monodromyMat := P * W.monodromyMat * Q,
    normScalar := W.normScalar }

@[scoped simp] theorem conjugateWD_frobMat {n : ℕ} {R : Type*} [Semiring R]
    (P Q : Matrix (Fin n) (Fin n) R) (W : WeilDeligneRep n R) :
    (conjugateWD P Q W).frobMat = P * W.frobMat * Q := rfl
@[scoped simp] theorem conjugateWD_monodromyMat {n : ℕ} {R : Type*} [Semiring R]
    (P Q : Matrix (Fin n) (Fin n) R) (W : WeilDeligneRep n R) :
    (conjugateWD P Q W).monodromyMat = P * W.monodromyMat * Q := rfl

/-- Well-formedness predicate: `Φ N = q (N Φ)`, `N^n = 0`, unit `det Φ`, and unit `q`. -/
def IsIntertwinedWD {n : ℕ} {R : Type*} [CommRing R] (W : WeilDeligneRep n R) : Prop :=
  W.frobMat * W.monodromyMat = W.normScalar • (W.monodromyMat * W.frobMat) ∧
    W.monodromyMat ^ n = 0 ∧ IsUnit W.frobMat.det ∧ IsUnit W.normScalar

/-- Conjugate-self-dual / polarized pairing compatibility with pairing `J` and multiplier `c`. -/
def IsPolarizedPairingWD {n : ℕ} {R : Type*} [CommRing R]
    (W : WeilDeligneRep n R) (J : Matrix (Fin n) (Fin n) R) (c : R) : Prop :=
  IsUnit J.det ∧ IsUnit c ∧ W.frobMat.transpose * J * W.frobMat = c • J ∧
    W.monodromyMat.transpose * J + J * W.monodromyMat = 0

/-- Simultaneous invertible basis-change intertwining predicate `P W₁ = W₂ P`. -/
def IntertwinesWD {n : ℕ} {R : Type*} [CommRing R]
    (P : Matrix (Fin n) (Fin n) R) (W₁ W₂ : WeilDeligneRep n R) : Prop :=
  IsUnit P.det ∧ W₁.normScalar = W₂.normScalar ∧
    P * W₁.frobMat = W₂.frobMat * P ∧ P * W₁.monodromyMat = W₂.monodromyMat * P

/-- Isomorphism of Weil-Deligne representations via an invertible simultaneous intertwiner `P`. -/
def WeilDeligneEquiv {n : ℕ} {R : Type*} [CommRing R] (W₁ W₂ : WeilDeligneRep n R) : Prop :=
  W₁.normScalar = W₂.normScalar ∧ ∃ P : Matrix (Fin n) (Fin n) R, IntertwinesWD P W₁ W₂

/-- Induction scaling law `Φ N^k = q^k (N^k Φ)` for any `k : ℕ`. -/
theorem frob_mul_monodromy_pow {n : ℕ} {R : Type*} [CommSemiring R] (W : WeilDeligneRep n R)
    (hcomm : W.frobMat * W.monodromyMat = W.normScalar • (W.monodromyMat * W.frobMat)) (k : ℕ) :
    W.frobMat * (W.monodromyMat ^ k) =
      (W.normScalar ^ k) • (W.monodromyMat ^ k * W.frobMat) := by
  induction k with
  | zero => simp only [pow_zero, Matrix.mul_one, Matrix.one_mul, one_smul]
  | succ k ih =>
    calc
      W.frobMat * (W.monodromyMat ^ (k + 1))
        = (W.normScalar ^ k) •
            ((W.monodromyMat ^ k) * (W.normScalar • (W.monodromyMat * W.frobMat))) := by
            rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.smul_mul, Matrix.mul_assoc, hcomm]
      _ = (W.normScalar ^ (k + 1)) • (W.monodromyMat ^ (k + 1) * W.frobMat) := by
            rw [Matrix.mul_smul, smul_smul, ← pow_succ, ← Matrix.mul_assoc, ← pow_succ]

/-- Induction scaling law `Φ^r N = q^r (N Φ^r)` for any `r : ℕ`. -/
theorem frob_pow_mul_monodromy {n : ℕ} {R : Type*} [CommSemiring R] (W : WeilDeligneRep n R)
    (hcomm : W.frobMat * W.monodromyMat = W.normScalar • (W.monodromyMat * W.frobMat)) (r : ℕ) :
    (W.frobMat ^ r) * W.monodromyMat =
      (W.normScalar ^ r) • (W.monodromyMat * (W.frobMat ^ r)) := by
  induction r with
  | zero => simp only [pow_zero, Matrix.one_mul, Matrix.mul_one, one_smul]
  | succ r ih =>
    calc
      (W.frobMat ^ (r + 1)) * W.monodromyMat
        = W.normScalar • (((W.normScalar ^ r) • (W.monodromyMat * (W.frobMat ^ r))) *
            W.frobMat) := by
            rw [pow_succ, Matrix.mul_assoc, hcomm, Matrix.mul_smul, ← Matrix.mul_assoc, ih]
      _ = (W.normScalar ^ (r + 1)) • (W.monodromyMat * (W.frobMat ^ (r + 1))) := by
            rw [Matrix.smul_mul, smul_smul, mul_comm W.normScalar (W.normScalar ^ r),
              ← pow_succ, Matrix.mul_assoc, ← pow_succ]

/-- Double-power commutation law `Φ^r N^k = q^(r * k) (N^k Φ^r)` for all `r, k : ℕ`. -/
theorem frob_pow_mul_monodromy_pow {n : ℕ} {R : Type*} [CommSemiring R] (W : WeilDeligneRep n R)
    (hcomm : W.frobMat * W.monodromyMat = W.normScalar • (W.monodromyMat * W.frobMat))
    (r k : ℕ) :
    (W.frobMat ^ r) * (W.monodromyMat ^ k) =
      (W.normScalar ^ (r * k)) • ((W.monodromyMat ^ k) * (W.frobMat ^ r)) := by
  let Wpow : WeilDeligneRep n R :=
    { frobMat := W.frobMat ^ r, monodromyMat := W.monodromyMat, normScalar := W.normScalar ^ r }
  simpa only [Wpow, pow_mul] using
    frob_mul_monodromy_pow Wpow (frob_pow_mul_monodromy W hcomm r) k

/-- Alternating-sign transpose duality `(N^k)ᵀ J = (-1)^k • (J N^k)` across monodromy powers. -/
theorem polarized_monodromy_pow_transpose {n : ℕ} {R : Type*} [CommRing R]
    {W : WeilDeligneRep n R} {J : Matrix (Fin n) (Fin n) R} {c : R}
    (hpol : IsPolarizedPairingWD W J c) (k : ℕ) :
    (W.monodromyMat ^ k).transpose * J = (-1 : R) ^ k • (J * (W.monodromyMat ^ k)) := by
  have hskew : W.monodromyMat.transpose * J = -(J * W.monodromyMat) :=
    eq_neg_of_add_eq_zero_left hpol.2.2.2
  induction k with
  | zero => simp only [pow_zero, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, one_smul]
  | succ k ih =>
    calc
      (W.monodromyMat ^ (k + 1)).transpose * J
        = (-1 : R) ^ k • (-(J * W.monodromyMat) * (W.monodromyMat ^ k)) := by
            rw [pow_succ, Matrix.transpose_mul, Matrix.mul_assoc, ih, Matrix.mul_smul,
              ← Matrix.mul_assoc, hskew]
      _ = (-1 : R) ^ (k + 1) • (J * (W.monodromyMat ^ (k + 1))) := by
            rw [Matrix.neg_mul, smul_neg, ← neg_smul, pow_succ, mul_neg_one,
              Matrix.mul_assoc, ← pow_succ']

/-- Compatibility identity scaling the skew-adjoint defect `Nᵀ J + J N` under Frobenius. -/
theorem polarized_skew_frob_compat {n : ℕ} {R : Type*} [CommRing R]
    (W : WeilDeligneRep n R) (J : Matrix (Fin n) (Fin n) R) (c : R)
    (hcomm : W.frobMat * W.monodromyMat = W.normScalar • (W.monodromyMat * W.frobMat))
    (hfrob : W.frobMat.transpose * J * W.frobMat = c • J) :
    W.normScalar •
        (W.frobMat.transpose * (W.monodromyMat.transpose * J + J * W.monodromyMat) * W.frobMat) =
      c • (W.monodromyMat.transpose * J + J * W.monodromyMat) := by
  have hcommT : W.normScalar • (W.frobMat.transpose * W.monodromyMat.transpose) =
      W.monodromyMat.transpose * W.frobMat.transpose := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_smul] using
      (congrArg Matrix.transpose hcomm).symm
  have h1 : W.normScalar • (W.frobMat.transpose * (W.monodromyMat.transpose * J) * W.frobMat) =
      W.monodromyMat.transpose * (W.frobMat.transpose * J * W.frobMat) := by
    rw [← Matrix.mul_assoc W.frobMat.transpose, ← Matrix.smul_mul, ← Matrix.smul_mul, hcommT]
    simp only [Matrix.mul_assoc]
  have h2 : W.normScalar • (W.frobMat.transpose * (J * W.monodromyMat) * W.frobMat) =
      (W.frobMat.transpose * J * W.frobMat) * W.monodromyMat := by
    calc
      W.normScalar • (W.frobMat.transpose * (J * W.monodromyMat) * W.frobMat)
        = W.frobMat.transpose * J * (W.normScalar • (W.monodromyMat * W.frobMat)) := by
            simp only [Matrix.mul_smul, Matrix.mul_assoc]
      _ = (W.frobMat.transpose * J * W.frobMat) * W.monodromyMat := by
            rw [← hcomm]
            simp only [Matrix.mul_assoc]
  rw [Matrix.mul_add, Matrix.add_mul, smul_add, h1, h2, hfrob, Matrix.mul_smul, Matrix.smul_mul,
    smul_add]

/-- Scalar twisting by a unit `α` preserves `IsIntertwinedWD`. -/
theorem isIntertwinedWD_scalarTwist {n : ℕ} {R : Type*} [CommRing R]
    {α : R} {W : WeilDeligneRep n R} (hα : IsUnit α) (hW : IsIntertwinedWD W) :
    IsIntertwinedWD (scalarTwistWD α W) := by
  refine ⟨?_, hW.2.1, ?_, hW.2.2.2⟩
  · simp only [scalarTwistWD_frobMat, scalarTwistWD_monodromyMat, scalarTwistWD_normScalar,
      Matrix.smul_mul, Matrix.mul_smul]
    rw [hW.1, smul_comm]
  · simp only [scalarTwistWD_frobMat, Matrix.det_smul, Fintype.card_fin]
    exact IsUnit.mul (hα.pow n) hW.2.2.1

/-- Scalar twisting by a unit `α` preserves `IsPolarizedPairingWD` with multiplier `α^2 * c`. -/
theorem isPolarizedPairingWD_scalarTwist {n : ℕ} {R : Type*} [CommRing R]
    {α c : R} {W : WeilDeligneRep n R} {J : Matrix (Fin n) (Fin n) R}
    (hα : IsUnit α) (hpol : IsPolarizedPairingWD W J c) :
    IsPolarizedPairingWD (scalarTwistWD α W) J (α ^ 2 * c) := by
  refine ⟨hpol.1, IsUnit.mul (hα.pow 2) hpol.2.1, ?_, hpol.2.2.2⟩
  simp only [scalarTwistWD_frobMat, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul]
  rw [hpol.2.2.1, smul_smul, smul_smul, sq, mul_assoc]

/-- Inverse of a nonsingular intertwiner intertwines in the reverse direction. -/
theorem intertwinesWD_symm {n : ℕ} {R : Type*} [CommRing R]
    {P : Matrix (Fin n) (Fin n) R} {W₁ W₂ : WeilDeligneRep n R}
    (hP : IntertwinesWD P W₁ W₂) : IntertwinesWD P⁻¹ W₂ W₁ := by
  have hinv : ∀ A B : Matrix (Fin n) (Fin n) R, P * A = B * P → P⁻¹ * B = A * P⁻¹ := fun A B h ↦ by
    rw [← Matrix.mul_one (P⁻¹ * B), ← Matrix.mul_nonsing_inv P hP.1, ← Matrix.mul_assoc,
      Matrix.mul_assoc P⁻¹ B P, ← h, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul P hP.1,
      Matrix.one_mul]
  exact ⟨Matrix.isUnit_nonsing_inv_det P hP.1, hP.2.1.symm, hinv _ _ hP.2.2.1, hinv _ _ hP.2.2.2⟩

/-- Nonsingular matrix `P` intertwines `W` with `conjugateWD P P⁻¹ W`. -/
theorem intertwinesWD_conjugateWD {n : ℕ} {R : Type*} [CommRing R]
    {P : Matrix (Fin n) (Fin n) R} (hP : IsUnit P.det) (W : WeilDeligneRep n R) :
    IntertwinesWD P W (conjugateWD P P⁻¹ W) :=
  ⟨hP, rfl, by simp only [conjugateWD_frobMat, Matrix.mul_assoc, Matrix.nonsing_inv_mul P hP,
    Matrix.mul_one], by simp only [conjugateWD_monodromyMat, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul P hP, Matrix.mul_one]⟩

/-- Reflexivity of `WeilDeligneEquiv`. -/
theorem weilDeligneEquiv_refl {n : ℕ} {R : Type*} [CommRing R] (W : WeilDeligneRep n R) :
    WeilDeligneEquiv W W :=
  ⟨rfl, 1, by simp only [Matrix.det_one, isUnit_one], rfl,
    by rw [Matrix.one_mul, Matrix.mul_one], by rw [Matrix.one_mul, Matrix.mul_one]⟩
/-- Symmetry of `WeilDeligneEquiv`. -/
theorem weilDeligneEquiv_symm {n : ℕ} {R : Type*} [CommRing R]
    {W₁ W₂ : WeilDeligneRep n R} (h : WeilDeligneEquiv W₁ W₂) : WeilDeligneEquiv W₂ W₁ :=
  ⟨h.1.symm, h.2.choose⁻¹, intertwinesWD_symm h.2.choose_spec⟩
/-- Transitivity of `WeilDeligneEquiv`. -/
theorem weilDeligneEquiv_trans {n : ℕ} {R : Type*} [CommRing R]
    {W₁ W₂ W₃ : WeilDeligneRep n R}
    (h₁₂ : WeilDeligneEquiv W₁ W₂) (h₂₃ : WeilDeligneEquiv W₂ W₃) : WeilDeligneEquiv W₁ W₃ := by
  rcases h₁₂ with ⟨hq₁₂, P₁, hP₁⟩
  rcases h₂₃ with ⟨hq₂₃, P₂, hP₂⟩
  refine ⟨hq₁₂.trans hq₂₃, P₂ * P₁, ?_, hP₁.2.1.trans hP₂.2.1, ?_, ?_⟩
  · rw [Matrix.det_mul]
    exact IsUnit.mul hP₂.1 hP₁.1
  · rw [Matrix.mul_assoc, hP₁.2.2.1, ← Matrix.mul_assoc, hP₂.2.2.1, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, hP₁.2.2.2, ← Matrix.mul_assoc, hP₂.2.2.2, Matrix.mul_assoc]

private theorem matrix_pow_intertwine {n : ℕ} {R : Type*} [Semiring R]
    {P A B : Matrix (Fin n) (Fin n) R} (hAB : P * A = B * P) (k : ℕ) :
    P * (A ^ k) = (B ^ k) * P := by
  induction k with
  | zero => simp only [pow_zero, Matrix.mul_one, Matrix.one_mul]
  | succ k ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hAB, ← Matrix.mul_assoc, ← pow_succ]

/-- Intertwining passes to mixed Frobenius-monodromy powers `P (Φ₁^r N₁^k) = (Φ₂^r N₂^k) P`. -/
theorem intertwinesWD_prod_pow {n : ℕ} {R : Type*} [CommRing R]
    {P : Matrix (Fin n) (Fin n) R} {W₁ W₂ : WeilDeligneRep n R}
    (hP : IntertwinesWD P W₁ W₂) (r k : ℕ) :
    P * (W₁.frobMat ^ r * W₁.monodromyMat ^ k) =
      (W₂.frobMat ^ r * W₂.monodromyMat ^ k) * P := by
  rw [← Matrix.mul_assoc, matrix_pow_intertwine hP.2.2.1 r, Matrix.mul_assoc,
    matrix_pow_intertwine hP.2.2.2 k, ← Matrix.mul_assoc]

private theorem conj_eq_of_intertwine {n : ℕ} {R : Type*} [CommRing R]
    {P A B : Matrix (Fin n) (Fin n) R} (hdet : IsUnit P.det) (hAB : P * A = B * P) :
    B = P * A * P⁻¹ := by
  rw [← Matrix.mul_one B, ← Matrix.mul_nonsing_inv P hdet, ← Matrix.mul_assoc, ← hAB]

/-- Mixed Frobenius-monodromy power traces `Tr(Φ^r N^k)` are invariant under `WeilDeligneEquiv`. -/
theorem weilDeligneEquiv_trace_pow_eq {n : ℕ} {R : Type*} [CommRing R]
    {W₁ W₂ : WeilDeligneRep n R} (heq : WeilDeligneEquiv W₁ W₂) (r k : ℕ) :
    Matrix.trace (W₁.frobMat ^ r * W₁.monodromyMat ^ k) =
      Matrix.trace (W₂.frobMat ^ r * W₂.monodromyMat ^ k) := by
  rcases heq with ⟨_, P, hP⟩
  conv_rhs =>
    rw [conj_eq_of_intertwine hP.1 (intertwinesWD_prod_pow hP r k), Matrix.trace_mul_comm,
      ← Matrix.mul_assoc, Matrix.nonsing_inv_mul P hP.1, Matrix.one_mul]
/-- Frobenius determinant `det(Φ)` is invariant under `WeilDeligneEquiv`. -/
theorem weilDeligneEquiv_det_frob_eq {n : ℕ} {R : Type*} [CommRing R]
    {W₁ W₂ : WeilDeligneRep n R} (heq : WeilDeligneEquiv W₁ W₂) :
    W₁.frobMat.det = W₂.frobMat.det := by
  rcases heq with ⟨_, P, hP⟩
  have hdetP : P.det * P⁻¹.det = 1 := by
    rw [← Matrix.det_mul, Matrix.mul_nonsing_inv P hP.1, Matrix.det_one]
  rw [conj_eq_of_intertwine hP.1 hP.2.2.1, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
    hdetP, one_mul]
/-- Frobenius characteristic polynomial `charpoly(Φ)` is invariant under `WeilDeligneEquiv`. -/
theorem weilDeligneEquiv_charpoly_frob_eq {n : ℕ} {R : Type*} [CommRing R]
    {W₁ W₂ : WeilDeligneRep n R} (heq : WeilDeligneEquiv W₁ W₂) :
    W₁.frobMat.charpoly = W₂.frobMat.charpoly := by
  rcases heq with ⟨_, P, hP⟩
  conv_rhs =>
    rw [conj_eq_of_intertwine hP.1 hP.2.2.1, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul P hP.1, Matrix.one_mul]

/-- Well-formedness `IsIntertwinedWD` is preserved under `WeilDeligneEquiv`. -/
theorem isIntertwinedWD_of_equiv {n : ℕ} {R : Type*} [CommRing R]
    {W₁ W₂ : WeilDeligneRep n R} (heq : WeilDeligneEquiv W₁ W₂)
    (h₁ : IsIntertwinedWD W₁) : IsIntertwinedWD W₂ := by
  have hdet_eq : W₁.frobMat.det = W₂.frobMat.det := weilDeligneEquiv_det_frob_eq heq
  rcases heq with ⟨hq, P, hP⟩
  refine ⟨?_, ?_, hdet_eq ▸ h₁.2.2.1, hq ▸ h₁.2.2.2⟩
  · have hmul : ∀ A B : Matrix (Fin n) (Fin n) R,
        (P * A * P⁻¹) * (P * B * P⁻¹) = P * (A * B) * P⁻¹ := fun A B ↦ by
      calc
        (P * A * P⁻¹) * (P * B * P⁻¹)
          = P * A * (P⁻¹ * P) * B * P⁻¹ := by simp only [Matrix.mul_assoc]
        _ = P * (A * B) * P⁻¹ := by
          rw [Matrix.nonsing_inv_mul P hP.1, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    rw [conj_eq_of_intertwine hP.1 hP.2.2.1, conj_eq_of_intertwine hP.1 hP.2.2.2, hmul, hmul,
      h₁.1, ← hq, Matrix.mul_smul, Matrix.smul_mul]
  · rw [conj_eq_of_intertwine hP.1 (matrix_pow_intertwine hP.2.2.2 n), h₁.2.1, Matrix.mul_zero,
      Matrix.zero_mul]

/-! ## Section 2: Nilpotent Jordan Block Partitions and Bernstein-Zelevinsky Segments -/

/-- Upper-triangular single-step nilpotent shift matrix of rank `n` over `R`. -/
def nilpotentShiftMat (n : ℕ) (R : Type*) [Semiring R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i.val + 1 = j.val then 1 else 0

@[scoped simp] theorem nilpotentShiftMat_apply (n : ℕ) (R : Type*) [Semiring R] (i j : Fin n) :
    nilpotentShiftMat n R i j = if i.val + 1 = j.val then 1 else 0 := rfl

/-- Closed entry formula for the `k`-th power of `nilpotentShiftMat n R`. -/
theorem nilpotentShiftMat_pow_apply (n k : ℕ) (R : Type*) [Semiring R] (i j : Fin n) :
    ((nilpotentShiftMat n R) ^ k) i j = if i.val + k = j.val then 1 else 0 := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, Nat.add_zero, Matrix.one_apply]
    by_cases h : i = j
    · subst h
      simp only [↓reduceIte]
    · have hval : i.val ≠ j.val := fun hv ↦ h (Fin.ext hv)
      simp only [h, hval, ↓reduceIte]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    by_cases h : i.val + (k + 1) = j.val
    · simp only [h, ↓reduceIte]
      let m₀ : Fin n := ⟨i.val + k, by omega⟩
      rw [Finset.sum_eq_single m₀]
      · have hm₀ : i.val + k = m₀.val := rfl
        have hm₁ : m₀.val + 1 = j.val := by
          change (i.val + k) + 1 = j.val
          omega
        simp only [ih i m₀, nilpotentShiftMat_apply, hm₀, hm₁, ↓reduceIte, mul_one]
      · intro m _ hne
        have hval : i.val + k ≠ m.val := fun hv ↦ hne (Fin.ext hv.symm)
        simp only [ih i m, nilpotentShiftMat_apply, hval, ↓reduceIte, zero_mul]
      · exact fun habs ↦ False.elim (habs (Finset.mem_univ m₀))
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [ih i m, nilpotentShiftMat_apply]
      by_cases hm : i.val + k = m.val
      · have hm2 : m.val + 1 ≠ j.val := by omega
        simp only [hm2, ↓reduceIte, mul_zero]
      · simp only [hm, ↓reduceIte, zero_mul]

/-- Every power `k ≥ n` of `nilpotentShiftMat n R` vanishes identically. -/
theorem nilpotentShiftMat_pow_eq_zero_of_le (n k : ℕ) (R : Type*) [Semiring R] (hk : n ≤ k) :
    (nilpotentShiftMat n R) ^ k = 0 := by
  ext i j
  have hne : i.val + k ≠ j.val := by
    have hj : j.val < n := j.isLt
    omega
  simp only [nilpotentShiftMat_pow_apply, Matrix.zero_apply, hne, ↓reduceIte]

/-- Exact nilpotency `(nilpotentShiftMat n R)^n = 0` at exponent `n`. -/
theorem nilpotentShiftMat_pow_self (n : ℕ) (R : Type*) [Semiring R] :
    (nilpotentShiftMat n R) ^ n = 0 :=
  nilpotentShiftMat_pow_eq_zero_of_le n n R (le_refl n)

/-- Sharpness: `(nilpotentShiftMat (m + 2) R)^(m + 1) ≠ 0` over any nontrivial semiring `R`. -/
theorem nilpotentShiftMat_pow_pred_ne_zero (m : ℕ) (R : Type*) [Semiring R] [Nontrivial R] :
    (nilpotentShiftMat (m + 2) R) ^ (m + 1) ≠ 0 := fun hzero ↦ by
  let i₀ : Fin (m + 2) := ⟨0, by omega⟩
  let j₀ : Fin (m + 2) := ⟨m + 1, by omega⟩
  have hentry := congrFun (congrFun hzero i₀) j₀
  have hpos : i₀.val + (m + 1) = j₀.val := by
    change 0 + (m + 1) = m + 1
    omega
  simp only [nilpotentShiftMat_pow_apply, Matrix.zero_apply, hpos, ↓reduceIte] at hentry
  exact one_ne_zero hentry

/-- Every positive power of `nilpotentShiftMat n R` has zero trace. -/
theorem trace_nilpotentShiftMat_pow_pos (n k : ℕ) (R : Type*) [Semiring R] (hk : 1 ≤ k) :
    Matrix.trace ((nilpotentShiftMat n R) ^ k) = 0 := by
  rw [Matrix.trace]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hne : i.val + k ≠ i.val := by omega
  simp only [Matrix.diag_apply, nilpotentShiftMat_pow_apply, hne, ↓reduceIte]

/-- Segmented Bernstein-Zelevinsky Weil-Deligne representation of rank `n` over `R`. -/
structure ZelevinskySegmentRep (n : ℕ) (R : Type*) where
  /-- Diagonal Frobenius eigenvalue vector along the ordered Jordan basis. -/
  baseTwist : Fin n → R
  /-- Superdiagonal monodromy transition weights (`1` inside a segment, `0` across segment cuts). -/
  superdiagLink : Fin n → R
  /-- Local norm scalar intertwining Frobenius and monodromy along linked steps. -/
  normScalar : R

/-- Superdiagonal segmented monodromy matrix attached to a `ZelevinskySegmentRep`. -/
def bzSegmentMonodromy {n : ℕ} {R : Type*} [Semiring R]
    (S : ZelevinskySegmentRep n R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i.val + 1 = j.val then S.superdiagLink i else 0

/-- Underlying `WeilDeligneRep` realized by a `ZelevinskySegmentRep`. -/
def bzToWeilDeligne {n : ℕ} {R : Type*} [Semiring R]
    (S : ZelevinskySegmentRep n R) : WeilDeligneRep n R :=
  { frobMat := Matrix.diagonal S.baseTwist, monodromyMat := bzSegmentMonodromy S,
    normScalar := S.normScalar }

@[scoped simp] theorem bzSegmentMonodromy_apply {n : ℕ} {R : Type*} [Semiring R]
    (S : ZelevinskySegmentRep n R) (i j : Fin n) :
    bzSegmentMonodromy S i j = if i.val + 1 = j.val then S.superdiagLink i else 0 := rfl
@[scoped simp] theorem bzToWeilDeligne_frobMat {n : ℕ} {R : Type*} [Semiring R]
    (S : ZelevinskySegmentRep n R) :
    (bzToWeilDeligne S).frobMat = Matrix.diagonal S.baseTwist := rfl
@[scoped simp] theorem bzToWeilDeligne_monodromyMat {n : ℕ} {R : Type*} [Semiring R]
    (S : ZelevinskySegmentRep n R) :
    (bzToWeilDeligne S).monodromyMat = bzSegmentMonodromy S := rfl

/-- Closed two-step entry formula for `(bzSegmentMonodromy S)^2`. -/
theorem bzSegmentMonodromy_sq_apply {n : ℕ} {R : Type*} [Semiring R]
    (S : ZelevinskySegmentRep n R) (i j : Fin n) :
    ((bzSegmentMonodromy S) ^ 2) i j =
      if h : i.val + 2 = j.val then
        S.superdiagLink i * S.superdiagLink ⟨i.val + 1, by omega⟩
      else 0 := by
  rw [pow_two, Matrix.mul_apply]
  split_ifs with h
  · let m₀ : Fin n := ⟨i.val + 1, by omega⟩
    rw [Finset.sum_eq_single m₀]
    · have hm₀ : i.val + 1 = m₀.val := rfl
      have hm₁ : m₀.val + 1 = j.val := by
        change (i.val + 1) + 1 = j.val
        omega
      simp only [bzSegmentMonodromy_apply, hm₀, hm₁, ↓reduceIte]
    · intro m _ hne
      have hval : i.val + 1 ≠ m.val := fun hv ↦ hne (Fin.ext hv.symm)
      simp only [bzSegmentMonodromy_apply, hval, ↓reduceIte, zero_mul]
    · exact fun habs ↦ False.elim (habs (Finset.mem_univ m₀))
  · refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hm : i.val + 1 = m.val
    · have hm2 : m.val + 1 ≠ j.val := by omega
      simp only [bzSegmentMonodromy_apply, hm2, ↓reduceIte, mul_zero]
    · simp only [bzSegmentMonodromy_apply, hm, ↓reduceIte, zero_mul]

private theorem bzSegmentMonodromy_pow_eq_zero_of_ne {n : ℕ} {R : Type*} [Semiring R]
    (S : ZelevinskySegmentRep n R) (k : ℕ) (i j : Fin n) (hne : i.val + k ≠ j.val) :
    ((bzSegmentMonodromy S) ^ k) i j = 0 := by
  induction k generalizing i j with
  | zero =>
    have hij : i ≠ j := fun h ↦ hne (h ▸ Nat.add_zero i.val)
    simp only [pow_zero, Matrix.one_apply, hij, ↓reduceIte]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hm : i.val + k = m.val
    · have hm2 : m.val + 1 ≠ j.val := by omega
      simp only [bzSegmentMonodromy_apply, hm2, ↓reduceIte, mul_zero]
    · rw [ih i m hm, zero_mul]

/-- Unconditional nilpotency `(bzSegmentMonodromy S)^n = 0` for every `ZelevinskySegmentRep`. -/
theorem bzSegmentMonodromy_pow_self {n : ℕ} {R : Type*} [Semiring R]
    (S : ZelevinskySegmentRep n R) : (bzSegmentMonodromy S) ^ n = 0 :=
  Matrix.ext fun i j ↦ bzSegmentMonodromy_pow_eq_zero_of_ne S n i j (by
    have hj : j.val < n := j.isLt
    omega)

/-- Diagonal basis rescaling criterion intertwining two `ZelevinskySegmentRep` realizations. -/
theorem diagonal_intertwines_bzSegment {n : ℕ} {R : Type*} [CommRing R]
    {S₁ S₂ : ZelevinskySegmentRep n R} (d : Fin n → R)
    (hd : ∀ i : Fin n, IsUnit (d i)) (htwist : S₁.baseTwist = S₂.baseTwist)
    (hnorm : S₁.normScalar = S₂.normScalar)
    (hlink : ∀ i j : Fin n, i.val + 1 = j.val →
      d i * S₁.superdiagLink i = S₂.superdiagLink i * d j) :
    IntertwinesWD (Matrix.diagonal d) (bzToWeilDeligne S₁) (bzToWeilDeligne S₂) := by
  refine ⟨?_, hnorm, ?_, ?_⟩
  · rw [Matrix.det_diagonal]
    exact Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one (fun i _ ↦ hd i)
  · simp only [bzToWeilDeligne_frobMat, htwist, Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i ↦ mul_comm (d i) (S₂.baseTwist i))
  · ext i j
    simp only [bzToWeilDeligne_monodromyMat, Matrix.diagonal_mul, Matrix.mul_diagonal,
      bzSegmentMonodromy_apply]
    by_cases hij : i.val + 1 = j.val
    · simp only [hij, ↓reduceIte, hlink i j hij]
    · simp only [hij, ↓reduceIte, mul_zero, zero_mul]

/-- Bernstein-Zelevinsky segment linking predicate `(λ_i - q λ_{i+1}) e_i = 0` with unit data. -/
def IsLinkedBZSegment {n : ℕ} {R : Type*} [CommRing R] (S : ZelevinskySegmentRep n R) : Prop :=
  IsUnit S.normScalar ∧ (∀ i : Fin n, IsUnit (S.baseTwist i)) ∧
    ∀ i j : Fin n, i.val + 1 = j.val →
      (S.baseTwist i - S.normScalar * S.baseTwist j) * S.superdiagLink i = 0

/-- Every linked Bernstein-Zelevinsky segment yields a well-formed `IsIntertwinedWD`. -/
theorem bzToWeilDeligne_isIntertwined {n : ℕ} {R : Type*} [CommRing R]
    {S : ZelevinskySegmentRep n R} (hS : IsLinkedBZSegment S) :
    IsIntertwinedWD (bzToWeilDeligne S) := by
  refine ⟨?_, bzSegmentMonodromy_pow_self S, ?_, hS.1⟩
  · ext i j
    simp only [bzToWeilDeligne_frobMat, bzToWeilDeligne_monodromyMat, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, bzSegmentMonodromy_apply]
    by_cases hij : i.val + 1 = j.val
    · simp only [hij, ↓reduceIte]
      change S.baseTwist i * S.superdiagLink i = S.normScalar * (S.superdiagLink i * S.baseTwist j)
      linear_combination hS.2.2 i j hij
    · simp only [hij, ↓reduceIte, mul_zero, zero_mul]
  · simp only [bzToWeilDeligne_frobMat, Matrix.det_diagonal]
    exact Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one
      (fun i _ ↦ hS.2.1 i)

/-- Converse segment-cut annihilation over an integral domain when `λ_i ≠ q λ_{i+1}`. -/
theorem bzSegment_link_zero_of_unlinked {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    {S : ZelevinskySegmentRep n R}
    (hcomm : (bzToWeilDeligne S).frobMat * (bzToWeilDeligne S).monodromyMat =
      S.normScalar • ((bzToWeilDeligne S).monodromyMat * (bzToWeilDeligne S).frobMat))
    {i j : Fin n} (hij : i.val + 1 = j.val)
    (hne : S.baseTwist i ≠ S.normScalar * S.baseTwist j) : S.superdiagLink i = 0 := by
  have hentry := congrFun (congrFun hcomm i) j
  simp only [bzToWeilDeligne_frobMat, bzToWeilDeligne_monodromyMat, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, bzSegmentMonodromy_apply,
    hij, ↓reduceIte] at hentry
  have hsub : (S.baseTwist i - S.normScalar * S.baseTwist j) * S.superdiagLink i = 0 := by
    linear_combination hentry
  exact (mul_eq_zero.mp hsub).resolve_left fun hf ↦ hne (sub_eq_zero.mp hf)

/-- Single-block Steinberg `ZelevinskySegmentRep` of rank `n` with base twist `α` and norm `q`. -/
def steinbergSegmentRep (n : ℕ) {R : Type*} [Semiring R] (α q : R) : ZelevinskySegmentRep n R :=
  { baseTwist := fun i ↦ α * q ^ (n - (i.val + 1)), superdiagLink := fun _ ↦ 1, normScalar := q }
/-- Diagonal Steinberg Frobenius matrix `diag(α q^(n-1), α q^(n-2), ..., α)`. -/
def steinbergFrobMat (n : ℕ) {R : Type*} [Semiring R] (α q : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.diagonal fun i : Fin n ↦ α * q ^ (n - (i.val + 1))
/-- Rank-`n` Steinberg `WeilDeligneRep` realized from `steinbergSegmentRep n α q`. -/
def steinbergWD (n : ℕ) {R : Type*} [Semiring R] (α q : R) : WeilDeligneRep n R :=
  bzToWeilDeligne (steinbergSegmentRep n α q)
@[scoped simp] theorem steinbergWD_frobMat (n : ℕ) {R : Type*} [Semiring R] (α q : R) :
    (steinbergWD n α q).frobMat = steinbergFrobMat n α q := rfl
@[scoped simp] theorem bzSegmentMonodromy_steinberg (n : ℕ) {R : Type*} [Semiring R] (α q : R) :
    bzSegmentMonodromy (steinbergSegmentRep n α q) = nilpotentShiftMat n R := rfl

/-- Exact Frobenius-monodromy commutation `Φ_St N = q • (N Φ_St)` over any commutative semiring. -/
theorem steinbergFrobMat_intertwines_shift (n : ℕ) {R : Type*} [CommSemiring R] (α q : R) :
    steinbergFrobMat n α q * nilpotentShiftMat n R =
      q • (nilpotentShiftMat n R * steinbergFrobMat n α q) := by
  ext i j
  simp only [steinbergFrobMat, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
    smul_eq_mul, nilpotentShiftMat_apply]
  by_cases hij : i.val + 1 = j.val
  · have hj : j.val < n := j.isLt
    have hexp : n - (i.val + 1) = (n - (j.val + 1)) + 1 := by omega
    rw [hexp, pow_succ]
    simp only [hij, ↓reduceIte]
    ring
  · simp only [hij, ↓reduceIte, mul_zero, zero_mul]

/-- Whenever `α` and `q` are units, `steinbergSegmentRep n α q` satisfies `IsLinkedBZSegment`. -/
theorem steinbergSegmentRep_isLinked (n : ℕ) {R : Type*} [CommRing R]
    {α q : R} (hα : IsUnit α) (hq : IsUnit q) :
    IsLinkedBZSegment (steinbergSegmentRep n α q) := by
  refine ⟨hq, fun i ↦ IsUnit.mul hα (hq.pow (n - (i.val + 1))), fun i j hij ↦ ?_⟩
  simp only [steinbergSegmentRep, mul_one]
  have hj : j.val < n := j.isLt
  have hexp : n - (i.val + 1) = (n - (j.val + 1)) + 1 := by omega
  rw [hexp, pow_succ]
  ring

/-- Whenever `α` and `q` are units, `steinbergWD n α q` satisfies `IsIntertwinedWD`. -/
theorem steinbergWD_isIntertwined (n : ℕ) {R : Type*} [CommRing R]
    {α q : R} (hα : IsUnit α) (hq : IsUnit q) : IsIntertwinedWD (steinbergWD n α q) :=
  bzToWeilDeligne_isIntertwined (steinbergSegmentRep_isLinked n hα hq)

/-! ## Section 3: Monodromy Kernel-Image Powers and Deligne Weight Filtration Purity -/

/-- Linear Frobenius endomorphism on `Fin n → R` attached to `W`. -/
def frobEndo {n : ℕ} {R : Type*} [CommRing R]
    (W : WeilDeligneRep n R) : Module.End R (Fin n → R) := Matrix.toLin' W.frobMat
/-- Linear monodromy endomorphism on `Fin n → R` attached to `W`. -/
def monodromyEndo {n : ℕ} {R : Type*} [CommRing R]
    (W : WeilDeligneRep n R) : Module.End R (Fin n → R) := Matrix.toLin' W.monodromyMat
/-- `k`-th monodromy kernel step `ker(N^k)` inside `Fin n → R`. -/
def monodromyKerPow {n : ℕ} {R : Type*} [CommRing R]
    (W : WeilDeligneRep n R) (k : ℕ) : Submodule R (Fin n → R) :=
  LinearMap.ker ((monodromyEndo W) ^ k)
/-- `k`-th monodromy image step `im(N^k)` inside `Fin n → R`. -/
def monodromyRangePow {n : ℕ} {R : Type*} [CommRing R]
    (W : WeilDeligneRep n R) (k : ℕ) : Submodule R (Fin n → R) :=
  LinearMap.range ((monodromyEndo W) ^ k)

/-- Matrix-power compatibility `(monodromyEndo W)^k = Matrix.toLin' (W.monodromyMat^k)`. -/
theorem monodromyEndo_pow_eq_toLin {n : ℕ} {R : Type*} [CommRing R]
    (W : WeilDeligneRep n R) (k : ℕ) :
    (monodromyEndo W) ^ k = Matrix.toLin' (W.monodromyMat ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.toLin'_one]
    rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, Module.End.mul_eq_comp, ih, monodromyEndo, ← Matrix.toLin'_mul]

/-- Linear-endomorphism commutation `Φ ∘ N^k = q^k • (N^k ∘ Φ)`. -/
theorem frobEndo_comp_monodromyEndo_pow {n : ℕ} {R : Type*} [CommRing R]
    {W : WeilDeligneRep n R} (hW : IsIntertwinedWD W) (k : ℕ) :
    (frobEndo W).comp ((monodromyEndo W) ^ k) =
      (W.normScalar ^ k) • (((monodromyEndo W) ^ k).comp (frobEndo W)) := by
  rw [monodromyEndo_pow_eq_toLin, frobEndo, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul,
    frob_mul_monodromy_pow W hW.1 k, LinearEquiv.map_smul]

/-- Ascending monotonicity and rank-`n` exhaustion `ker(N^n) = ⊤` of `monodromyKerPow`. -/
theorem monodromyKerPow_filtration {n : ℕ} {R : Type*} [CommRing R]
    {W : WeilDeligneRep n R} (hW : IsIntertwinedWD W) {k m : ℕ} (hkm : k ≤ m) :
    monodromyKerPow W k ≤ monodromyKerPow W m ∧ monodromyKerPow W n = ⊤ := by
  refine ⟨fun u hu ↦ ?_, eq_top_iff.mpr fun u _ ↦ ?_⟩
  · rw [monodromyKerPow, LinearMap.mem_ker] at hu ⊢
    rw [(Nat.sub_add_cancel hkm).symm, pow_add, mul_apply_eq_comp, hu, map_zero]
  · rw [monodromyKerPow, LinearMap.mem_ker, monodromyEndo_pow_eq_toLin, hW.2.1,
      LinearEquiv.map_zero, LinearMap.zero_apply]

/-- Descending antitonicity and rank-`n` vanishing `im(N^n) = ⊥` of `monodromyRangePow`. -/
theorem monodromyRangePow_filtration {n : ℕ} {R : Type*} [CommRing R]
    {W : WeilDeligneRep n R} (hW : IsIntertwinedWD W) {k m : ℕ} (hkm : k ≤ m) :
    monodromyRangePow W m ≤ monodromyRangePow W k ∧ monodromyRangePow W n = ⊥ := by
  refine ⟨?_, eq_bot_iff.mpr ?_⟩
  · rintro v ⟨u, rfl⟩
    refine ⟨(((monodromyEndo W) ^ (m - k)) u), ?_⟩
    conv_rhs => rw [(Nat.add_sub_of_le hkm).symm, pow_add, mul_apply_eq_comp]
  · rintro v ⟨u, rfl⟩
    rw [monodromyEndo_pow_eq_toLin, hW.2.1, LinearEquiv.map_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem ⊥

/-- Frobenius stability of every monodromy kernel step `ker(N^k)` and image step `im(N^k)`. -/
theorem frobEndo_maps_ker_and_range {n : ℕ} {R : Type*} [CommRing R]
    {W : WeilDeligneRep n R} (hW : IsIntertwinedWD W) (k : ℕ) :
    (∀ {u : Fin n → R}, u ∈ monodromyKerPow W k → frobEndo W u ∈ monodromyKerPow W k) ∧
      (∀ {v : Fin n → R}, v ∈ monodromyRangePow W k → frobEndo W v ∈ monodromyRangePow W k) := by
  refine ⟨fun {u} hu ↦ ?_, ?_⟩
  · rw [monodromyKerPow, LinearMap.mem_ker] at hu ⊢
    rcases (hW.2.2.2.pow k) with ⟨qk, hqk⟩
    have hcomm := LinearMap.congr_fun (frobEndo_comp_monodromyEndo_pow hW k) u
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, hu, map_zero] at hcomm
    calc
      ((monodromyEndo W) ^ k) (frobEndo W u)
        = (↑qk⁻¹ : R) • ((W.normScalar ^ k) • (((monodromyEndo W) ^ k) (frobEndo W u))) := by
            rw [← mul_smul, ← hqk, Units.inv_mul, one_smul]
      _ = 0 := by rw [← hcomm, smul_zero]
  · rintro v ⟨u, rfl⟩
    have hcomm := LinearMap.congr_fun (frobEndo_comp_monodromyEndo_pow hW k) u
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hcomm
    rw [hcomm, ← map_smul]
    exact ⟨(W.normScalar ^ k) • frobEndo W u, rfl⟩

/-- Nonzero Frobenius eigenvector predicate `Φ u = μ • u` with `u ≠ 0`. -/
def IsFrobEigenvector {n : ℕ} {R : Type*} [CommRing R]
    (W : WeilDeligneRep n R) (μ : R) (u : Fin n → R) : Prop :=
  u ≠ 0 ∧ frobEndo W u = μ • u

/-- Eigenvalue scaling across monodromy powers: `Φ u = μ • u → Φ (N^k u) = (q^k * μ) • (N^k u)`. -/
theorem frobEndo_monodromyEndo_pow_eigen {n : ℕ} {R : Type*} [CommRing R]
    {W : WeilDeligneRep n R} (hW : IsIntertwinedWD W) {μ : R} {u : Fin n → R}
    (hu : frobEndo W u = μ • u) (k : ℕ) :
    frobEndo W (((monodromyEndo W) ^ k) u) =
      (W.normScalar ^ k * μ) • (((monodromyEndo W) ^ k) u) := by
  have hcomm := LinearMap.congr_fun (frobEndo_comp_monodromyEndo_pow hW k) u
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hcomm
  rw [hcomm, hu, map_smul, smul_smul]

/-- Non-vanishing monodromy image `N^k u ≠ 0` of a `μ`-eigenvector is a `(q^k * μ)`-eigenvector. -/
theorem isFrobEigenvector_monodromyEndo_pow {n : ℕ} {R : Type*} [CommRing R]
    {W : WeilDeligneRep n R} (hW : IsIntertwinedWD W) {μ : R} {u : Fin n → R}
    (hu : IsFrobEigenvector W μ u) {k : ℕ} (hnz : ((monodromyEndo W) ^ k) u ≠ 0) :
    IsFrobEigenvector W (W.normScalar ^ k * μ) (((monodromyEndo W) ^ k) u) :=
  ⟨hnz, frobEndo_monodromyEndo_pow_eigen hW hu.2 k⟩

/-- Strict disjointness of Frobenius eigenspaces across non-torsion monodromy steps `q^k ≠ 1`. -/
theorem frob_eigenspace_disjoint_of_pow_ne_one {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    {W : WeilDeligneRep n R} {μ : R} {k : ℕ} {v : Fin n → R}
    (hμ : μ ≠ 0) (hqk : W.normScalar ^ k ≠ 1)
    (hv₁ : frobEndo W v = μ • v) (hv₂ : frobEndo W v = (W.normScalar ^ k * μ) • v) :
    v = 0 := by
  ext i
  have hdiff : ((W.normScalar ^ k - 1) * μ) * v i = 0 := by
    have hi := congrFun (hv₁.symm.trans hv₂) i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    linear_combination -hi
  rcases mul_eq_zero.mp hdiff with hcoeff | hvi
  · exact False.elim ((mul_eq_zero.mp hcoeff).elim (fun hq ↦ hqk (sub_eq_zero.mp hq)) hμ)
  · exact hvi

/-- Over an integral domain, if `q^k ≠ 1` and `μ ≠ 0`, `N^k u = c • u` on an eigenvector forces
`c = 0`. -/
theorem frobEigen_not_collinear_monodromy_pow {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    {W : WeilDeligneRep n R} (hW : IsIntertwinedWD W) {μ c : R} {k : ℕ} {u : Fin n → R}
    (hu : IsFrobEigenvector W μ u) (hμ : μ ≠ 0) (hqk : W.normScalar ^ k ≠ 1)
    (hcol : ((monodromyEndo W) ^ k) u = c • u) : c = 0 := by
  by_contra hc
  have hv₁ : frobEndo W (c • u) = μ • (c • u) := by rw [map_smul, hu.2, smul_comm]
  have hv₂ : frobEndo W (c • u) = (W.normScalar ^ k * μ) • (c • u) := by
    rw [← hcol]
    exact frobEndo_monodromyEndo_pow_eigen hW hu.2 k
  have hzero : c • u = 0 := frob_eigenspace_disjoint_of_pow_ne_one hμ hqk hv₁ hv₂
  apply hu.1
  ext i
  have hi := congrFun hzero i
  simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi
  exact (mul_eq_zero.mp hi).resolve_left hc

/-- Motivic / archimedean weight `w₀ + 2k` produced by applying `k` powers of monodromy. -/
def shiftedMonodromyWeight (w₀ : ℤ) (k : ℕ) : ℤ := w₀ + 2 * (k : ℤ)
/-- Pure Deligne weight-monodromy grading `w₀ + (m - 1) - 2j` on a length-`m` Jordan block. -/
def jordanBlockPurityWeight (w₀ : ℤ) (m : ℕ) (j : Fin m) : ℤ :=
  w₀ + (m : ℤ) - 1 - 2 * (j.val : ℤ)
@[scoped simp] theorem shiftedMonodromyWeight_zero (w₀ : ℤ) : shiftedMonodromyWeight w₀ 0 = w₀ := by
  simp only [shiftedMonodromyWeight, Nat.cast_zero, mul_zero, add_zero]
/-- Additivity of `shiftedMonodromyWeight` across iterated monodromy steps `k + r`. -/
theorem shiftedMonodromyWeight_add (w₀ : ℤ) (k r : ℕ) :
    shiftedMonodromyWeight (shiftedMonodromyWeight w₀ k) r =
      shiftedMonodromyWeight w₀ (k + r) := by
  simp only [shiftedMonodromyWeight, Nat.cast_add]
  ring
/-- Moving `k` monodromy steps up a Jordan block (`i + k = j`) increases weight by `+2k`. -/
theorem jordanBlockPurityWeight_step (w₀ : ℤ) (m : ℕ) {i j : Fin m} {k : ℕ}
    (hstep : i.val + k = j.val) :
    jordanBlockPurityWeight w₀ m i =
      shiftedMonodromyWeight (jordanBlockPurityWeight w₀ m j) k := by
  simp only [jordanBlockPurityWeight, shiftedMonodromyWeight]
  omega
/-- Deligne weight-monodromy palindrome symmetry around central weight `w₀`. -/
theorem jordanBlockPurityWeight_palindrome (w₀ : ℤ) (m : ℕ) (j : Fin m) :
    jordanBlockPurityWeight w₀ m j +
      jordanBlockPurityWeight w₀ m ⟨m - (j.val + 1), by omega⟩ = 2 * w₀ := by
  simp only [jordanBlockPurityWeight]
  have hj : j.val < m := j.isLt
  omega

/-- Explicit action of `frobEndo (steinbergWD m α q)` on the `j`-th standard basis vector. -/
theorem steinbergWD_basis_frobEndo_apply (m : ℕ) {R : Type*} [CommRing R] (α q : R) (j : Fin m) :
    frobEndo (steinbergWD m α q) (Pi.single j 1) =
      (α * q ^ (m - (j.val + 1))) • Pi.single j 1 := by
  ext i
  simp only [frobEndo, steinbergWD_frobMat, steinbergFrobMat, Matrix.toLin'_apply,
    Matrix.mulVec_single_one, Matrix.col_apply, Matrix.diagonal_apply, Pi.smul_apply,
    Pi.single_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one]
  · simp only [hij, ↓reduceIte, mul_zero]

/-- Explicit action `N^k e_j = e_i` of `(monodromyEndo (steinbergWD m α q))^k` for `i + k = j`. -/
theorem steinbergWD_basis_monodromy_pow_apply (m k : ℕ) {R : Type*} [CommRing R]
    (α q : R) {i j : Fin m} (hstep : i.val + k = j.val) :
    ((monodromyEndo (steinbergWD m α q)) ^ k) (Pi.single j 1) = Pi.single i 1 := by
  rw [monodromyEndo_pow_eq_toLin]
  ext t
  simp only [steinbergWD, bzToWeilDeligne_monodromyMat, bzSegmentMonodromy_steinberg,
    Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col_apply, nilpotentShiftMat_pow_apply,
    Pi.single_apply]
  by_cases hti : t = i
  · subst hti
    simp only [hstep, ↓reduceIte]
  · have htstep : t.val + k ≠ j.val := fun heq ↦ hti (Fin.ext (by omega))
    simp only [htstep, hti, ↓reduceIte]

/-! ## Section 4: Nearby Cycles, Igusa Strata Depth Bounds, and Zelevinsky Dual Squeeze -/

/-- Mantovan-Igusa / Rapoport-Zink nilpotency depth predicate `N^r = 0` on a `WeilDeligneRep`. -/
def HasNilpotencyDepth {n : ℕ} {R : Type*} [CommRing R] (W : WeilDeligneRep n R) (r : ℕ) : Prop :=
  W.monodromyMat ^ r = 0

/-- Monotonicity of `HasNilpotencyDepth` in the nilpotency exponent `r ≤ s`. -/
theorem hasNilpotencyDepth_mono {n : ℕ} {R : Type*} [CommRing R]
    {W : WeilDeligneRep n R} {r s : ℕ} (hrs : r ≤ s) (hr : HasNilpotencyDepth W r) :
    HasNilpotencyDepth W s := by
  rw [HasNilpotencyDepth] at hr ⊢
  rw [(Nat.add_sub_of_le hrs).symm, pow_add, hr, zero_mul]

/-- Invariance of `HasNilpotencyDepth` under `WeilDeligneEquiv`. -/
theorem hasNilpotencyDepth_of_equiv {n : ℕ} {R : Type*} [CommRing R]
    {W₁ W₂ : WeilDeligneRep n R} {r : ℕ} (heq : WeilDeligneEquiv W₁ W₂)
    (h₁ : HasNilpotencyDepth W₁ r) : HasNilpotencyDepth W₂ r := by
  rcases heq with ⟨_, P, hP⟩
  rw [HasNilpotencyDepth] at h₁ ⊢
  rw [conj_eq_of_intertwine hP.1 (matrix_pow_intertwine hP.2.2.2 r), h₁, Matrix.mul_zero,
    Matrix.zero_mul]

/-- Total weight `∑_i μ_i` of a length-`m` integer partition vector `μ : Fin m → ℕ`. -/
def partitionWeight {m : ℕ} (μ : Fin m → ℕ) : ℕ := ∑ i : Fin m, μ i
/-- Prefix partial sum `∑_{i < k} μ_i` of `μ : Fin m → ℕ`. -/
def partitionPartialSum {m : ℕ} (μ : Fin m → ℕ) (k : ℕ) : ℕ :=
  ∑ i : Fin m, if i.val < k then μ i else 0
/-- Decreasing Jordan partition predicate of total weight `n` padded to `m` parts. -/
def JordanPartition {m : ℕ} (n : ℕ) (μ : Fin m → ℕ) : Prop :=
  Antitone μ ∧ partitionWeight μ = n
/-- Dominance partial order `μ ⊴ ν` on `Fin m → ℕ` via equal weight and prefix-sum dominance. -/
def IsDominatedPartition {m : ℕ} (μ ν : Fin m → ℕ) : Prop :=
  partitionWeight μ = partitionWeight ν ∧
    ∀ k : ℕ, k ≤ m → partitionPartialSum μ k ≤ partitionPartialSum ν k
/-- Young-diagram transpose (Zelevinsky dual) partition `μ^t_j = #{i | j + 1 ≤ μ_i}`. -/
def conjugatePartition (m : ℕ) (μ : Fin m → ℕ) : Fin m → ℕ :=
  fun j ↦ Finset.card (Finset.univ.filter fun i : Fin m ↦ j.val + 1 ≤ μ i)
/-- Nilpotent kernel dimension profile `∑_i min(μ_i, r)` giving `dim ker(N^r)`. -/
def nilpotentKernelProfile (m : ℕ) (μ : Fin m → ℕ) (r : ℕ) : ℕ := ∑ i : Fin m, min (μ i) r

/-- Step recurrence `partitionPartialSum μ (j + 1) = partitionPartialSum μ j + μ j`. -/
theorem partitionPartialSum_succ {m : ℕ} (μ : Fin m → ℕ) (j : Fin m) :
    partitionPartialSum μ (j.val + 1) = partitionPartialSum μ j.val + μ j := by
  have hpoint : ∀ i : Fin m, (if i.val < j.val + 1 then μ i else 0) =
      (if i.val < j.val then μ i else 0) + (if i = j then μ i else 0) := fun i ↦ by
    by_cases hij : i = j
    · subst hij
      simp only [lt_add_iff_pos_right, zero_lt_one, ↓reduceIte, lt_irrefl, zero_add]
    · have hval : i.val ≠ j.val := fun hv ↦ hij (Fin.ext hv)
      have hlt_iff : (i.val < j.val + 1) = (i.val < j.val) := propext (by omega)
      simp only [hij, hlt_iff, ↓reduceIte, add_zero]
  simp only [partitionPartialSum, hpoint, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- Reflexivity and transitivity of `IsDominatedPartition`. -/
theorem isDominatedPartition_refl_and_trans {m : ℕ} (μ : Fin m → ℕ) :
    IsDominatedPartition μ μ ∧
      ∀ {ν η : Fin m → ℕ}, IsDominatedPartition μ ν → IsDominatedPartition ν η →
        IsDominatedPartition μ η :=
  ⟨⟨rfl, fun _ _ ↦ le_refl _⟩,
    fun h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, fun k hk ↦ le_trans (h₁.2 k hk) (h₂.2 k hk)⟩⟩

/-- Antisymmetry of partition dominance: mutual prefix-sum dominance forces `μ = ν`. -/
theorem isDominatedPartition_antisymm {m : ℕ} {μ ν : Fin m → ℕ}
    (h₁ : IsDominatedPartition μ ν) (h₂ : IsDominatedPartition ν μ) : μ = ν := by
  ext j
  have heq₀ : partitionPartialSum μ j.val = partitionPartialSum ν j.val :=
    Nat.le_antisymm (h₁.2 j.val (le_of_lt j.isLt)) (h₂.2 j.val (le_of_lt j.isLt))
  have heq₁ : partitionPartialSum μ (j.val + 1) = partitionPartialSum ν (j.val + 1) :=
    Nat.le_antisymm (h₁.2 (j.val + 1) j.isLt) (h₂.2 (j.val + 1) j.isLt)
  rw [partitionPartialSum_succ, partitionPartialSum_succ, heq₀] at heq₁
  omega

private theorem sum_fin_lt_one (m c : ℕ) (hc : c ≤ m) :
    (∑ j : Fin m, if j.val < c then (1 : ℕ) else 0) = c := by
  induction c with
  | zero => simp only [Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero]
  | succ c ih =>
    let j₀ : Fin m := ⟨c, hc⟩
    have hp : ∀ j : Fin m, (if j.val < c + 1 then (1 : ℕ) else 0) =
        (if j.val < c then 1 else 0) + (if j = j₀ then 1 else 0) := fun j ↦ by
      by_cases hjj : j = j₀
      · subst hjj
        change (if c < c + 1 then 1 else 0) = (if c < c then 1 else 0) + (if j₀ = j₀ then 1 else 0)
        simp only [lt_add_iff_pos_right, zero_lt_one, ↓reduceIte, lt_irrefl, zero_add]
      · have hval : j.val ≠ c := fun hv ↦ hjj (Fin.ext hv)
        simp only [hjj, propext (by omega : (j.val < c + 1) ↔ (j.val < c)), ↓reduceIte, add_zero]
    simp only [hp, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      ih (Nat.le_of_succ_le hc)]

/-- Conjugate partial sums equal nilpotent kernel profiles for `r ≤ m`. -/
theorem conjPartition_partialSum_eq_profile (m : ℕ) (μ : Fin m → ℕ) {r : ℕ} (hr : r ≤ m) :
    partitionPartialSum (conjugatePartition m μ) r = nilpotentKernelProfile m μ r := by
  have hinner : ∀ j : Fin m,
      (if j.val < r then conjugatePartition m μ j else 0) =
        ∑ i : Fin m, if j.val < min (μ i) r then 1 else 0 := fun j ↦ by
    simp only [conjugatePartition, Finset.card_filter]
    by_cases hj : j.val < r
    · simp only [hj, ↓reduceIte]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [propext (by omega : (j.val + 1 ≤ μ i) ↔ (j.val < min (μ i) r))]
    · simp only [hj, ↓reduceIte]
      exact (Finset.sum_eq_zero fun i _ ↦ by
        have hnot : ¬ j.val < min (μ i) r := by omega
        simp only [hnot, ↓reduceIte]).symm
  rw [partitionPartialSum, Finset.sum_congr rfl fun j _ ↦ hinner j, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦
    sum_fin_lt_one m (min (μ i) r) (le_trans (Nat.min_le_right (μ i) r) hr)

/-- Total weight preservation `partitionWeight (conjugatePartition m μ) = partitionWeight μ`. -/
theorem partitionWeight_conjugatePartition (m : ℕ) (μ : Fin m → ℕ)
    (hbdd : ∀ i : Fin m, μ i ≤ m) :
    partitionWeight (conjugatePartition m μ) = partitionWeight μ := by
  have hfull : partitionPartialSum (conjugatePartition m μ) m =
      partitionWeight (conjugatePartition m μ) := by
    simp only [partitionPartialSum, partitionWeight, Fin.is_lt, ↓reduceIte]
  rw [← hfull, conjPartition_partialSum_eq_profile m μ (le_refl m), nilpotentKernelProfile]
  exact Finset.sum_congr rfl fun i _ ↦ Nat.min_eq_left (hbdd i)

private theorem exists_cutoff_of_antitone :
    ∀ {m : ℕ} (μ : Fin m → ℕ), Antitone μ → ∀ r : ℕ,
      ∃ k : ℕ, k ≤ m ∧ (∀ i : Fin m, i.val < k → r ≤ μ i) ∧ (∀ i : Fin m, k ≤ i.val → μ i < r)
  | 0, _, _, _ => ⟨0, le_refl 0, fun i ↦ False.elim (Nat.not_lt_zero i.val i.isLt),
      fun i ↦ False.elim (Nat.not_lt_zero i.val i.isLt)⟩
  | m + 1, μ, hant, r => by
    by_cases h0 : r ≤ μ 0
    · rcases exists_cutoff_of_antitone (fun i : Fin m ↦ μ i.succ)
        (fun a b hab ↦ hant (Fin.succ_le_succ_iff.mpr hab)) r with ⟨k', hk', hge', hlt'⟩
      refine ⟨k' + 1, Nat.succ_le_succ hk', ?_, ?_⟩
      · rintro ⟨_ | t, hit⟩ hi
        · exact h0
        · exact hge' ⟨t, Nat.lt_of_succ_lt_succ hit⟩ (Nat.lt_of_succ_lt_succ hi)
      · rintro ⟨_ | t, hit⟩ hi
        · exact False.elim (Nat.not_succ_le_zero k' hi)
        · exact hlt' ⟨t, Nat.lt_of_succ_lt_succ hit⟩ (Nat.le_of_succ_le_succ hi)
    · refine ⟨0, Nat.zero_le _, fun i hi ↦ False.elim (Nat.not_lt_zero _ hi), fun i _ ↦ ?_⟩
      have hi0 : μ i ≤ μ 0 := hant (Fin.zero_le i)
      omega

private theorem sum_split_lt {m : ℕ} (f : Fin m → ℕ) (k : ℕ) :
    (∑ i : Fin m, f i) = (∑ i : Fin m, if i.val < k then f i else 0) +
      (∑ i : Fin m, if i.val < k then 0 else f i) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : i.val < k
  · simp only [h, ↓reduceIte, add_zero]
  · simp only [h, ↓reduceIte, zero_add]

/-- Macdonald's Young-conjugate dominance reversal: `μ ⊴ ν → ν^t ⊴ μ^t`. -/
theorem conjugatePartition_dominance_rev (m : ℕ) {μ ν : Fin m → ℕ}
    (hant : Antitone μ) (hbμ : ∀ i : Fin m, μ i ≤ m) (hbν : ∀ i : Fin m, ν i ≤ m)
    (hdom : IsDominatedPartition μ ν) :
    IsDominatedPartition (conjugatePartition m ν) (conjugatePartition m μ) := by
  refine ⟨by rw [partitionWeight_conjugatePartition m ν hbν,
    partitionWeight_conjugatePartition m μ hbμ, hdom.1], fun r hr ↦ ?_⟩
  rw [conjPartition_partialSum_eq_profile m ν hr, conjPartition_partialSum_eq_profile m μ hr]
  rcases exists_cutoff_of_antitone μ hant r with ⟨k, hk, hge, hlt⟩
  have hhead : (∑ i : Fin m, if i.val < k then min (ν i) r else 0) ≤
      (∑ i : Fin m, if i.val < k then min (μ i) r else 0) :=
    Finset.sum_le_sum fun i _ ↦ by
      split_ifs with hik
      · simp only [Nat.min_eq_right (hge i hik), Nat.min_le_right]
      · exact le_refl 0
  have htail_ν : (∑ i : Fin m, if i.val < k then 0 else min (ν i) r) ≤
      (∑ i : Fin m, if i.val < k then 0 else ν i) :=
    Finset.sum_le_sum fun i _ ↦ by
      split_ifs
      · exact le_refl 0
      · exact Nat.min_le_left (ν i) r
  have htail_μ : (∑ i : Fin m, if i.val < k then 0 else min (μ i) r) =
      (∑ i : Fin m, if i.val < k then 0 else μ i) :=
    Finset.sum_congr rfl fun i _ ↦ by
      split_ifs with hik
      · rfl
      · exact Nat.min_eq_left (le_of_lt (hlt i (Nat.not_lt.mp hik)))
  have hsplit_μ : partitionWeight μ =
      partitionPartialSum μ k + ∑ i : Fin m, if i.val < k then 0 else μ i := sum_split_lt μ k
  have hsplit_ν : partitionWeight ν =
      partitionPartialSum ν k + ∑ i : Fin m, if i.val < k then 0 else ν i := sum_split_lt ν k
  have hpart := hdom.2 k hk
  have hw := hdom.1
  rw [nilpotentKernelProfile, nilpotentKernelProfile, sum_split_lt (fun i ↦ min (ν i) r) k,
    sum_split_lt (fun i ↦ min (μ i) r) k, htail_μ]
  omega

/-- Young-transpose involution `conjugatePartition m (conjugatePartition m μ) = μ`. -/
theorem conjugatePartition_involutive (m : ℕ) {μ : Fin m → ℕ}
    (hant : Antitone μ) (hbμ : ∀ i : Fin m, μ i ≤ m) :
    conjugatePartition m (conjugatePartition m μ) = μ := by
  ext i
  have hiff : ∀ j : Fin m, (i.val + 1 ≤ conjugatePartition m μ j) ↔ (j.val + 1 ≤ μ i) := fun j ↦ by
    constructor
    · intro hcard
      by_contra hnot
      have hbad : conjugatePartition m μ j ≤
          Finset.card (Finset.univ.filter fun t : Fin m ↦ t.val < i.val) :=
        Finset.card_le_card fun t ht ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          by_contra hti
          have hle : μ t ≤ μ i := hant (Fin.le_def.mpr (Nat.not_lt.mp hti))
          omega
      rw [Finset.card_filter, sum_fin_lt_one m i.val (le_of_lt i.isLt)] at hbad
      omega
    · intro hji
      have hsub : Finset.card (Finset.univ.filter fun t : Fin m ↦ t.val < i.val + 1) ≤
          conjugatePartition m μ j :=
        Finset.card_le_card fun t ht ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          have hti : μ i ≤ μ t := hant (Fin.le_def.mpr (Nat.lt_succ_iff.mp ht))
          omega
      rw [Finset.card_filter, sum_fin_lt_one m (i.val + 1) i.isLt] at hsub
      omega
  have hsum : (∑ j : Fin m, if i.val + 1 ≤ conjugatePartition m μ j then 1 else 0) =
      ∑ j : Fin m, if j.val < μ i then 1 else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by
      have hj : (i.val + 1 ≤ conjugatePartition m μ j) = (j.val < μ i) :=
        propext ((hiff j).trans (by omega))
      simp only [hj]
  rw [conjugatePartition, Finset.card_filter, hsum]
  exact sum_fin_lt_one m (μ i) (hbμ i)

/-- Caraiani's two-sided Zelevinsky dual squeeze theorem: `μ ⊴ ν ∧ μ^t ⊴ ν^t → μ = ν`. -/
theorem caraiani_zelevinsky_squeeze_eq (m n : ℕ) {μ ν : Fin m → ℕ}
    (hμ : JordanPartition n μ) (hν : JordanPartition n ν)
    (hbμ : ∀ i : Fin m, μ i ≤ m) (hbν : ∀ i : Fin m, ν i ≤ m)
    (hdirect : IsDominatedPartition μ ν)
    (hdual : IsDominatedPartition (conjugatePartition m μ) (conjugatePartition m ν)) :
    μ = ν := by
  have hconj_eq := isDominatedPartition_antisymm hdual
    (conjugatePartition_dominance_rev m hμ.1 hbμ hbν hdirect)
  calc
    μ = conjugatePartition m (conjugatePartition m μ) :=
        (conjugatePartition_involutive m hμ.1 hbμ).symm
    _ = conjugatePartition m (conjugatePartition m ν) := by rw [hconj_eq]
    _ = ν := conjugatePartition_involutive m hν.1 hbν

/-- Subregular `(2, 1)` Bernstein-Zelevinsky segment representation of rank `3`. -/
def subregularGL3SegmentRep {R : Type*} [Semiring R] (α β q : R) : ZelevinskySegmentRep 3 R :=
  { baseTwist := ![α * q, α, β], superdiagLink := ![1, 0, 0], normScalar := q }

/-- Every subregular `(2, 1)` representation has nilpotency depth `2` (`N^2 = 0`). -/
theorem subregularGL3_hasDepthTwo {R : Type*} [CommRing R] (α β q : R) :
    HasNilpotencyDepth (bzToWeilDeligne (subregularGL3SegmentRep α β q)) 2 := by
  rw [HasNilpotencyDepth]
  ext i j
  simp only [bzToWeilDeligne_monodromyMat, bzSegmentMonodromy_sq_apply, Matrix.zero_apply]
  split_ifs with h
  · have hm1 : (⟨i.val + 1, by omega⟩ : Fin 3) = 1 := Fin.ext (by
      have hj : j.val < 3 := j.isLt
      change i.val + 1 = 1
      omega)
    rw [hm1]
    simp only [subregularGL3SegmentRep, Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero]
  · rfl

/-- Strict separation of rank-`3` Steinberg and subregular Weil-Deligne representations sharing the
exact same Frobenius matrix `diag(β q^2, β q, β)` over any nontrivial commutative ring. -/
theorem not_equiv_steinberg_subregular_gl3 {R : Type*} [CommRing R] [Nontrivial R] (β q : R) :
    ¬ WeilDeligneEquiv (bzToWeilDeligne (subregularGL3SegmentRep (β * q) β q))
        (steinbergWD 3 β q) := fun heq ↦
  nilpotentShiftMat_pow_pred_ne_zero 1 R
    (hasNilpotencyDepth_of_equiv heq (subregularGL3_hasDepthTwo (β * q) β q))

private theorem diag_comm_entry_zero {n : ℕ} {K : Type*} [Field K]
    {d : Fin n → K} {N : Matrix (Fin n) (Fin n) K} {q : K}
    (hcomm : Matrix.diagonal d * N = q • (N * Matrix.diagonal d))
    (i j : Fin n) (hne : d i ≠ q * d j) : N i j = 0 := by
  have hentry := congrFun (congrFun hcomm i) j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul] at hentry
  have hsub : (d i - q * d j) * N i j = 0 := by linear_combination hentry
  exact (mul_eq_zero.mp hsub).resolve_left fun hbad ↦ hne (sub_eq_zero.mp hbad)

private theorem steinberg_zero_of_factor {n : ℕ} {K : Type*} [Field K]
    {N : Matrix (Fin n) (Fin n) K} {α q : K}
    (hcomm : steinbergFrobMat n α q * N = q • (N * steinbergFrobMat n α q))
    (i j : Fin n) (e₁ e₂ : ℕ) {a b : K} (ha : a ≠ 0) (hb : b ≠ 1)
    (he₁ : n - (i.val + 1) = e₁ := by decide) (he₂ : n - (j.val + 1) = e₂ := by decide)
    (heq : α * q ^ e₁ - q * (α * q ^ e₂) = a * (1 - b) := by ring) : N i j = 0 :=
  diag_comm_entry_zero hcomm i j fun h ↦ by
    rw [he₁, he₂, ← sub_eq_zero, heq] at h
    exact hb (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ha)).symm

/-- Full rank-`2` Weil-Deligne classification onto `steinbergWD 2 α q`. -/
theorem weilDeligneEquiv_gl2_steinberg_diag {K : Type*} [Field K]
    {W : WeilDeligneRep 2 K} {α q : K}
    (hW : IsIntertwinedWD W) (hq : W.normScalar = q)
    (hfrob : W.frobMat = steinbergFrobMat 2 α q)
    (hq1 : q ≠ 1) (hq2 : q ^ 2 ≠ 1) (hN : W.monodromyMat ≠ 0) :
    WeilDeligneEquiv W (steinbergWD 2 α q) := by
  have hdet : IsUnit (steinbergFrobMat 2 α q).det := hfrob ▸ hW.2.2.1
  simp only [steinbergFrobMat, Matrix.det_diagonal, Fin.prod_univ_two, Fin.val_zero, Fin.val_one,
    Nat.reduceAdd, Nat.reduceSub, pow_one, pow_zero, mul_one, isUnit_iff_ne_zero] at hdet
  have hα : α ≠ 0 := right_ne_zero_of_mul hdet
  have hq0 : q ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hdet)
  have hcomm : steinbergFrobMat 2 α q * W.monodromyMat =
      q • (W.monodromyMat * steinbergFrobMat 2 α q) := by simpa only [hfrob, hq] using hW.1
  have h00 := steinberg_zero_of_factor hcomm 0 0 1 1 (mul_ne_zero hα hq0) hq1
  have h10 := steinberg_zero_of_factor hcomm 1 0 0 1 hα hq2
  have h11 := steinberg_zero_of_factor hcomm 1 1 0 0 hα hq1
  let S₁ : ZelevinskySegmentRep 2 K :=
    { baseTwist := (steinbergSegmentRep 2 α q).baseTwist
      superdiagLink := fun _ ↦ W.monodromyMat 0 1, normScalar := q }
  have hWS₁ : W = bzToWeilDeligne S₁ :=
    weilDeligneRep_ext hfrob (Matrix.ext (fin2_all (fin2_all h00 rfl) (fin2_all h10 h11))) hq
  have hu : W.monodromyMat 0 1 ≠ 0 := fun hu0 ↦ hN (by
    rw [hWS₁]
    exact Matrix.ext (fin2_all (fin2_all rfl hu0) (fin2_all rfl rfl)))
  rw [hWS₁]
  refine ⟨rfl, Matrix.diagonal ![1, W.monodromyMat 0 1],
    diagonal_intertwines_bzSegment ![1, W.monodromyMat 0 1]
      (fin2_all isUnit_one (Ne.isUnit hu)) rfl rfl ?_⟩
  refine fin2_all (fin2_all (fun h ↦ absurd h (by decide)) fun _ ↦ ?_)
    (fin2_all (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide)))
  simp only [S₁, steinbergSegmentRep, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]

/-- Full rank-`3` Steinberg Weil-Deligne classification onto `steinbergWD 3 α q`. -/
theorem weilDeligneEquiv_gl3_steinberg_diag {K : Type*} [Field K]
    {W : WeilDeligneRep 3 K} {α q : K}
    (hW : IsIntertwinedWD W) (hq : W.normScalar = q)
    (hfrob : W.frobMat = steinbergFrobMat 3 α q)
    (hq1 : q ≠ 1) (hq2 : q ^ 2 ≠ 1) (hq3 : q ^ 3 ≠ 1) (hN2 : W.monodromyMat ^ 2 ≠ 0) :
    WeilDeligneEquiv W (steinbergWD 3 α q) := by
  have hdet : IsUnit (steinbergFrobMat 3 α q).det := hfrob ▸ hW.2.2.1
  simp only [steinbergFrobMat, Matrix.det_diagonal, Fin.prod_univ_three, Fin.val_zero, Fin.val_one,
    Fin.val_two, Nat.reduceAdd, Nat.reduceSub, pow_one, pow_zero, mul_one,
    isUnit_iff_ne_zero] at hdet
  have hα : α ≠ 0 := right_ne_zero_of_mul hdet
  have hq0 : q ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul (left_ne_zero_of_mul hdet))
  have hcomm : steinbergFrobMat 3 α q * W.monodromyMat =
      q • (W.monodromyMat * steinbergFrobMat 3 α q) := by simpa only [hfrob, hq] using hW.1
  have h00 := steinberg_zero_of_factor hcomm 0 0 2 2 (mul_ne_zero hα (pow_ne_zero 2 hq0)) hq1
  have h02 := steinberg_zero_of_factor hcomm 0 2 2 0 (neg_ne_zero.mpr (mul_ne_zero hα hq0)) hq1
  have h10 := steinberg_zero_of_factor hcomm 1 0 1 2 (mul_ne_zero hα hq0) hq2
  have h11 := steinberg_zero_of_factor hcomm 1 1 1 1 (mul_ne_zero hα hq0) hq1
  have h20 := steinberg_zero_of_factor hcomm 2 0 0 2 hα hq3
  have h21 := steinberg_zero_of_factor hcomm 2 1 0 1 hα hq2
  have h22 := steinberg_zero_of_factor hcomm 2 2 0 0 hα hq1
  let S₁ : ZelevinskySegmentRep 3 K :=
    { baseTwist := (steinbergSegmentRep 3 α q).baseTwist
      superdiagLink := ![W.monodromyMat 0 1, W.monodromyMat 1 2, 0], normScalar := q }
  have hWS₁ : W = bzToWeilDeligne S₁ :=
    weilDeligneRep_ext hfrob
      (Matrix.ext (fin3_all (fin3_all h00 rfl h02) (fin3_all h10 h11 rfl) (fin3_all h20 h21 h22)))
      hq
  have huv : W.monodromyMat 0 1 * W.monodromyMat 1 2 ≠ 0 := fun huv0 ↦ hN2 (by
    rw [hWS₁]
    ext i j
    simp only [bzToWeilDeligne_monodromyMat, bzSegmentMonodromy_sq_apply, Matrix.zero_apply]
    split_ifs with hij
    · have hjlt : j.val < 3 := j.isLt
      have hi0 : i = 0 := Fin.ext (by omega)
      have hm1 : (⟨i.val + 1, by omega⟩ : Fin 3) = 1 := Fin.ext (by
        change i.val + 1 = 1
        omega)
      exact hm1 ▸ hi0 ▸ huv0
    · rfl)
  rw [hWS₁]
  let d : Fin 3 → K := ![1, W.monodromyMat 0 1, W.monodromyMat 0 1 * W.monodromyMat 1 2]
  refine ⟨rfl, Matrix.diagonal d, diagonal_intertwines_bzSegment d
    (fin3_all isUnit_one (Ne.isUnit (left_ne_zero_of_mul huv)) (Ne.isUnit huv)) rfl rfl ?_⟩
  refine fin3_all
    (fin3_all (fun h ↦ absurd h (by decide)) (fun _ ↦ ?_) (fun h ↦ absurd h (by decide)))
    (fin3_all (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide)) fun _ ↦ ?_)
    (fin3_all (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide))
      (fun h ↦ absurd h (by decide)))
  · simp only [d, S₁, steinbergSegmentRep, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
  · simp only [d, S₁, steinbergSegmentRep, Matrix.cons_val_one, one_mul]
    rfl

/-- Two-sided Galois-automorphic local-global `WeilDeligneEquiv` matching in rank `3`. -/
theorem caraiani_gl3_steinberg_equiv {K : Type*} [Field K]
    {W₁ W₂ : WeilDeligneRep 3 K} {Q₁ Q₂ : Matrix (Fin 3) (Fin 3) K} {α q : K}
    (hW₁ : IsIntertwinedWD W₁) (hW₂ : IsIntertwinedWD W₂)
    (hq₁ : W₁.normScalar = q) (hq₂ : W₂.normScalar = q)
    (hQ₁ : IsUnit Q₁.det) (hQ₂ : IsUnit Q₂.det)
    (hd₁ : Q₁ * W₁.frobMat * Q₁⁻¹ = steinbergFrobMat 3 α q)
    (hd₂ : Q₂ * W₂.frobMat * Q₂⁻¹ = steinbergFrobMat 3 α q)
    (hq1 : q ≠ 1) (hq2 : q ^ 2 ≠ 1) (hq3 : q ^ 3 ≠ 1)
    (hN₁ : W₁.monodromyMat ^ 2 ≠ 0) (hN₂ : W₂.monodromyMat ^ 2 ≠ 0) :
    WeilDeligneEquiv W₁ W₂ := by
  have heq₁ : WeilDeligneEquiv W₁ (conjugateWD Q₁ Q₁⁻¹ W₁) :=
    ⟨rfl, Q₁, intertwinesWD_conjugateWD hQ₁ W₁⟩
  have heq₂ : WeilDeligneEquiv W₂ (conjugateWD Q₂ Q₂⁻¹ W₂) :=
    ⟨rfl, Q₂, intertwinesWD_conjugateWD hQ₂ W₂⟩
  have hN₁' : (conjugateWD Q₁ Q₁⁻¹ W₁).monodromyMat ^ 2 ≠ 0 := fun hz ↦
    hN₁ (hasNilpotencyDepth_of_equiv (weilDeligneEquiv_symm heq₁) hz)
  have hN₂' : (conjugateWD Q₂ Q₂⁻¹ W₂).monodromyMat ^ 2 ≠ 0 := fun hz ↦
    hN₂ (hasNilpotencyDepth_of_equiv (weilDeligneEquiv_symm heq₂) hz)
  exact weilDeligneEquiv_trans
    (weilDeligneEquiv_trans heq₁
      (weilDeligneEquiv_gl3_steinberg_diag (isIntertwinedWD_of_equiv heq₁ hW₁) hq₁ hd₁ hq1 hq2 hq3
        hN₁'))
    (weilDeligneEquiv_symm
      (weilDeligneEquiv_trans heq₂
        (weilDeligneEquiv_gl3_steinberg_diag (isIntertwinedWD_of_equiv heq₂ hW₂) hq₂ hd₂ hq1 hq2
          hq3 hN₂')))

/-! ## Section 5: Concrete Closed Ground Instances and Certificate Theorems (`n ≥ 2`) -/

/-- Standard rank-`2` symplectic pairing matrix `[[0, 1], [-1, 0]]`. -/
def symplecticPairingGL2 (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 1 then 1 else if i.val = 1 ∧ j.val = 0 then -1 else 0
/-- Alternating anti-diagonal rank-`3` symmetric pairing `[[0, 0, 1], [0, -1, 0], [1, 0, 0]]`. -/
def antidiagPairingGL3 (R : Type*) [Ring R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 2 then 1 else if i.val = 1 ∧ j.val = 1 then -1
    else if i.val = 2 ∧ j.val = 0 then 1 else 0
/-- Block-diagonal `(2, 1)` pairing matrix `[[0, 1, 0], [-1, 0, 0], [0, 0, 1]]`. -/
def subregularPairingGL3 (R : Type*) [Ring R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 1 then 1 else if i.val = 1 ∧ j.val = 0 then -1
    else if i.val = 2 ∧ j.val = 2 then 1 else 0
/-- Closed rank-`2` rational Steinberg `ZelevinskySegmentRep` (`α = 3`, `q = 2`). -/
def steinbergGL2RatSegment : ZelevinskySegmentRep 2 ℚ := steinbergSegmentRep 2 (3 : ℚ) (2 : ℚ)
/-- Closed rank-`3` rational Steinberg `ZelevinskySegmentRep` (`α = 3`, `q = 2`). -/
def steinbergGL3RatSegment : ZelevinskySegmentRep 3 ℚ := steinbergSegmentRep 3 (3 : ℚ) (2 : ℚ)
/-- Closed rank-`3` mod-`11` subregular `(2, 1)` `ZelevinskySegmentRep` (`α = 1, β = 2, q = 4`). -/
def subregularGL3Mod11Segment : ZelevinskySegmentRep 3 (ZMod 11) :=
  subregularGL3SegmentRep (1 : ZMod 11) (2 : ZMod 11) (4 : ZMod 11)
/-- Closed rank-`2` rational Steinberg `WeilDeligneRep` (`α = 3`, `q = 2`). -/
def steinbergGL2RatWD : WeilDeligneRep 2 ℚ := steinbergWD 2 (3 : ℚ) (2 : ℚ)
/-- Closed rank-`2` mod-`7` Steinberg `WeilDeligneRep` (`α = 3`, `q = 2`). -/
def steinbergGL2Mod7WD : WeilDeligneRep 2 (ZMod 7) := steinbergWD 2 (3 : ZMod 7) (2 : ZMod 7)
/-- Closed unipotent upper-triangular change-of-basis matrix `[[1, 2], [0, 1]]` over `ZMod 7`. -/
def unipotentConjMatGL2Mod7 : Matrix (Fin 2) (Fin 2) (ZMod 7) :=
  Matrix.of fun i j ↦ if i = j then 1 else if i.val = 0 ∧ j.val = 1 then 2 else 0
/-- Explicit inverse `[[1, 5], [0, 1]]` of `unipotentConjMatGL2Mod7` over `ZMod 7`. -/
def unipotentInvMatGL2Mod7 : Matrix (Fin 2) (Fin 2) (ZMod 7) :=
  Matrix.of fun i j ↦ if i = j then 1 else if i.val = 0 ∧ j.val = 1 then 5 else 0
/-- Closed non-diagonal conjugated rank-`2` Steinberg `WeilDeligneRep` over `ZMod 7`. -/
def conjSteinbergGL2Mod7WD : WeilDeligneRep 2 (ZMod 7) :=
  conjugateWD unipotentConjMatGL2Mod7 unipotentInvMatGL2Mod7 steinbergGL2Mod7WD
/-- Closed rank-`3` rational Steinberg `WeilDeligneRep` (`α = 3`, `q = 2`). -/
def steinbergGL3RatWD : WeilDeligneRep 3 ℚ := steinbergWD 3 (3 : ℚ) (2 : ℚ)
/-- Closed rank-`3` mod-`11` Steinberg `WeilDeligneRep` (`α = 3`, `q = 2`). -/
def steinbergGL3Mod11WD : WeilDeligneRep 3 (ZMod 11) := steinbergWD 3 (3 : ZMod 11) (2 : ZMod 11)
/-- Closed diagonal rescaling matrix `diag(1, 2, 6)` over `ℚ`. -/
def scaledDiagMatGL3Rat : Matrix (Fin 3) (Fin 3) ℚ := Matrix.diagonal ![1, 2, 6]
/-- Closed rank-`3` rational Steinberg `WeilDeligneRep` with rescaled superdiagonal links `2, 3`. -/
def scaledSteinbergGL3RatWD : WeilDeligneRep 3 ℚ :=
  bzToWeilDeligne
    { baseTwist := (steinbergSegmentRep 3 (3 : ℚ) (2 : ℚ)).baseTwist
      superdiagLink := ![2, 3, 0]
      normScalar := 2 }
/-- Closed rank-`3` mod-`11` subregular `(2, 1)` `WeilDeligneRep` (`α = 1, β = 2, q = 4`). -/
def subregularGL3Mod11WD : WeilDeligneRep 3 (ZMod 11) :=
  bzToWeilDeligne subregularGL3Mod11Segment
/-- Regular Steinberg Jordan partition `(3, 0, 0)` of `3`. -/
def steinbergPartition3 : Fin 3 → ℕ := ![3, 0, 0]
/-- Subregular Jordan partition `(2, 1, 0)` of `3`. -/
def subregularPartition3 : Fin 3 → ℕ := ![2, 1, 0]
/-- Unramified principal-series Jordan partition `(1, 1, 1)` of `3`. -/
def unramifiedPartition3 : Fin 3 → ℕ := ![1, 1, 1]
/-- Ground certificate: `steinbergGL2RatSegment` satisfies `IsLinkedBZSegment`. -/
theorem steinbergGL2RatSegment_isLinked : IsLinkedBZSegment steinbergGL2RatSegment :=
  steinbergSegmentRep_isLinked 2 (by norm_num) (by norm_num)
/-- Ground certificate: `steinbergGL3RatSegment` satisfies `IsLinkedBZSegment`. -/
theorem steinbergGL3RatSegment_isLinked : IsLinkedBZSegment steinbergGL3RatSegment :=
  steinbergSegmentRep_isLinked 3 (by norm_num) (by norm_num)
/-- Ground certificate: `subregularGL3Mod11Segment` satisfies `IsLinkedBZSegment`. -/
theorem subregularGL3Mod11Segment_isLinked : IsLinkedBZSegment subregularGL3Mod11Segment :=
  ⟨⟨⟨4, 3, by decide, by decide⟩, rfl⟩,
    fin3_all ⟨⟨4, 3, by decide, by decide⟩, by decide⟩ isUnit_one
      ⟨⟨2, 6, by decide, by decide⟩, rfl⟩, by decide⟩
/-- Ground certificate: `steinbergGL2RatWD` satisfies `IsIntertwinedWD`. -/
theorem steinbergGL2RatWD_isIntertwined : IsIntertwinedWD steinbergGL2RatWD :=
  bzToWeilDeligne_isIntertwined steinbergGL2RatSegment_isLinked
/-- Ground certificate: `steinbergGL2Mod7WD` satisfies `IsIntertwinedWD`. -/
theorem steinbergGL2Mod7WD_isIntertwined : IsIntertwinedWD steinbergGL2Mod7WD :=
  steinbergWD_isIntertwined 2 ⟨⟨3, 5, by decide, by decide⟩, rfl⟩
    ⟨⟨2, 4, by decide, by decide⟩, rfl⟩
/-- Ground certificate: `steinbergGL3RatWD` satisfies `IsIntertwinedWD`. -/
theorem steinbergGL3RatWD_isIntertwined : IsIntertwinedWD steinbergGL3RatWD :=
  bzToWeilDeligne_isIntertwined steinbergGL3RatSegment_isLinked
/-- Ground certificate: `subregularGL3Mod11WD` satisfies `IsIntertwinedWD`. -/
theorem subregularGL3Mod11WD_isIntertwined : IsIntertwinedWD subregularGL3Mod11WD :=
  bzToWeilDeligne_isIntertwined subregularGL3Mod11Segment_isLinked
/-- Ground certificate: `steinbergGL2RatWD` is polarized by `symplecticPairingGL2 ℚ`. -/
theorem steinbergGL2RatWD_isPolarized :
    IsPolarizedPairingWD steinbergGL2RatWD (symplecticPairingGL2 ℚ) 18 := by
  refine ⟨by norm_num [Matrix.det_fin_two, symplecticPairingGL2], by norm_num,
    Matrix.ext (fin2_all (fin2_all ?_ ?_) (fin2_all ?_ ?_)),
    Matrix.ext (fin2_all (fin2_all ?_ ?_) (fin2_all ?_ ?_))⟩
  all_goals
    norm_num [steinbergGL2RatWD, steinbergWD, steinbergSegmentRep, steinbergFrobMat,
      symplecticPairingGL2, Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.mul_apply]
/-- Ground certificate: `steinbergGL2Mod7WD` is polarized by `symplecticPairingGL2 (ZMod 7)`. -/
theorem steinbergGL2Mod7WD_isPolarized :
    IsPolarizedPairingWD steinbergGL2Mod7WD (symplecticPairingGL2 (ZMod 7)) 4 := by
  refine ⟨?_, ⟨⟨4, 2, by decide, by decide⟩, rfl⟩, by decide, by decide⟩
  have hdet : (symplecticPairingGL2 (ZMod 7)).det = 1 := by decide
  exact hdet ▸ isUnit_one
/-- Ground certificate: `steinbergGL3Mod11WD` is polarized by `antidiagPairingGL3 (ZMod 11)`. -/
theorem steinbergGL3Mod11WD_isPolarized :
    IsPolarizedPairingWD steinbergGL3Mod11WD (antidiagPairingGL3 (ZMod 11)) 3 := by
  refine ⟨?_, ⟨⟨3, 4, by decide, by decide⟩, rfl⟩, by decide, by decide⟩
  have hdet : (antidiagPairingGL3 (ZMod 11)).det = 1 := by decide
  exact hdet ▸ isUnit_one
/-- Ground certificate: `subregularGL3Mod11WD` is polarized by `subregularPairingGL3 (ZMod 11)`. -/
theorem subregularGL3Mod11WD_isPolarized :
    IsPolarizedPairingWD subregularGL3Mod11WD (subregularPairingGL3 (ZMod 11)) 4 := by
  refine ⟨?_, ⟨⟨4, 3, by decide, by decide⟩, rfl⟩, by decide, by decide⟩
  have hdet : (subregularPairingGL3 (ZMod 11)).det = 1 := by decide
  exact hdet ▸ isUnit_one
/-- Inverse matrix certificate for `unipotentConjMatGL2Mod7` and `unipotentInvMatGL2Mod7`. -/
theorem unipotentGL2Mod7_mul_inv :
    unipotentConjMatGL2Mod7 * unipotentInvMatGL2Mod7 = 1 := by decide
/-- Non-diagonal unipotent basis-change certificate on `steinbergGL2Mod7WD`. -/
theorem unipotentGL2Mod7_intertwinesWD :
    IntertwinesWD unipotentConjMatGL2Mod7 steinbergGL2Mod7WD conjSteinbergGL2Mod7WD := by
  refine ⟨?_, rfl, by decide, by decide⟩
  have hdet : unipotentConjMatGL2Mod7.det = 1 := by decide
  exact hdet ▸ isUnit_one
/-- Diagonal rescaling certificate intertwining `scaledSteinbergGL3RatWD` with Steinberg. -/
theorem scaledDiagGL3Rat_intertwinesWD :
    IntertwinesWD scaledDiagMatGL3Rat scaledSteinbergGL3RatWD steinbergGL3RatWD := by
  refine diagonal_intertwines_bzSegment ![1, 2, 6]
    (fin3_all (by norm_num) (by norm_num) (by norm_num)) rfl rfl ?_
  refine fin3_all
    (fin3_all (fun h ↦ absurd h (by decide)) (fun _ ↦ by norm_num [steinbergSegmentRep])
      (fun h ↦ absurd h (by decide)))
    (fin3_all (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide))
      (fun _ ↦ by norm_num [steinbergSegmentRep]))
    (fin3_all (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide))
      (fun h ↦ absurd h (by decide)))
/-- Ground certificate: `steinbergGL2Mod7WD` and `conjSteinbergGL2Mod7WD` are equivalent. -/
theorem steinbergGL2Mod7_equiv_conj :
    WeilDeligneEquiv steinbergGL2Mod7WD conjSteinbergGL2Mod7WD :=
  ⟨rfl, unipotentConjMatGL2Mod7, unipotentGL2Mod7_intertwinesWD⟩
/-- Ground certificate: `scaledSteinbergGL3RatWD` and `steinbergGL3RatWD` are equivalent. -/
theorem scaledSteinbergGL3Rat_equiv :
    WeilDeligneEquiv scaledSteinbergGL3RatWD steinbergGL3RatWD :=
  ⟨rfl, scaledDiagMatGL3Rat, scaledDiagGL3Rat_intertwinesWD⟩
/-- Ground eigenvector certificate for `steinbergGL2RatWD` at top weight eigenvalue `6`. -/
theorem steinbergGL2Rat_top_isFrobEigenvector :
    IsFrobEigenvector steinbergGL2RatWD 6 (Pi.single 0 1) := by
  refine ⟨by decide, ?_⟩
  change frobEndo (steinbergWD 2 (3 : ℚ) 2) (Pi.single 0 1) = (6 : ℚ) • Pi.single 0 1
  rw [steinbergWD_basis_frobEndo_apply 2 (3 : ℚ) (2 : ℚ) 0]
  norm_num
/-- Ground eigenvector certificate for `steinbergGL3RatWD` at top weight eigenvalue `12`. -/
theorem steinbergGL3Rat_top_isFrobEigenvector :
    IsFrobEigenvector steinbergGL3RatWD 12 (Pi.single 0 1) := by
  refine ⟨by decide, ?_⟩
  change frobEndo (steinbergWD 3 (3 : ℚ) 2) (Pi.single 0 1) = (12 : ℚ) • Pi.single 0 1
  rw [steinbergWD_basis_frobEndo_apply 3 (3 : ℚ) (2 : ℚ) 0]
  norm_num
/-- Ground nilpotency depth certificate: `steinbergGL2RatWD` has nilpotency depth `2`. -/
theorem steinbergGL2RatWD_hasDepthTwo : HasNilpotencyDepth steinbergGL2RatWD 2 :=
  nilpotentShiftMat_pow_self 2 ℚ
/-- Ground nilpotency depth certificate: `subregularGL3Mod11WD` has nilpotency depth `2`. -/
theorem subregularGL3Mod11WD_hasDepthTwo : HasNilpotencyDepth subregularGL3Mod11WD 2 :=
  subregularGL3_hasDepthTwo 1 2 4
/-- Ground nilpotency depth certificate: `steinbergGL3RatWD` has nilpotency depth `3`. -/
theorem steinbergGL3RatWD_hasDepthThree : HasNilpotencyDepth steinbergGL3RatWD 3 :=
  nilpotentShiftMat_pow_self 3 ℚ

/-- Ground partition certificate: `steinbergPartition3` is a Jordan partition of `3`. -/
theorem steinbergPartition3_isJordan : JordanPartition 3 steinbergPartition3 :=
  ⟨by decide, by decide⟩
/-- Ground partition certificate: `subregularPartition3` is a Jordan partition of `3`. -/
theorem subregularPartition3_isJordan : JordanPartition 3 subregularPartition3 :=
  ⟨by decide, by decide⟩
/-- Ground partition certificate: `unramifiedPartition3` is a Jordan partition of `3`. -/
theorem unramifiedPartition3_isJordan : JordanPartition 3 unramifiedPartition3 :=
  ⟨by decide, by decide⟩
/-- Ground dominance certificate: `unramifiedPartition3 ⊴ subregularPartition3`. -/
theorem unramified_dom_subregular3 :
    IsDominatedPartition unramifiedPartition3 subregularPartition3 :=
  ⟨by decide, by decide⟩
/-- Ground dominance certificate: `subregularPartition3 ⊴ steinbergPartition3`. -/
theorem subregular_dom_steinberg3 :
    IsDominatedPartition subregularPartition3 steinbergPartition3 :=
  ⟨by decide, by decide⟩
/-- Ground Young-transpose and partition-weight certificate in rank `3`. -/
theorem ground_conjugate_partition_certs :
    conjugatePartition 3 steinbergPartition3 = unramifiedPartition3 ∧
      conjugatePartition 3 subregularPartition3 = subregularPartition3 ∧
      partitionWeight steinbergPartition3 = 3 :=
  ⟨by decide, by decide, by decide⟩

end NumberTheory.GaloisRepresentations.CaraianiLneqpWd
