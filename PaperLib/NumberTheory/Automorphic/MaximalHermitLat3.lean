module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximal Rank-3 Hermitian Lattices, Local Single-Class Coherence, and Compact Unitary Stabilizers

Algebraic, local, and Archimedean foundations for positive-definite maximal rank-3 Hermitian
lattices following Jacobowitz (1962, *Amer. J. Math.* 84, 441-465) and Shimura (1964, *Amer. J.
Math.* 86, 107-175, Sections 2-5): quadratic involution rings, rank-3 Hermitian congruence,
Jacobi-Sylvester completion of squares, prime discriminant bounds, split and unramified inert
single-class coherence, compact Archimedean `U(3)` stabilizers, Gaussian order `384 = 4³ · 3!`,
and four `¬`-free sharpness counterexamples.
-/
@[expose] public section
namespace NumberTheory.Automorphic.MaximalHermitLat3
open scoped Matrix ComplexOrder

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i
  exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
theorem mat3_ext {α : Type*} {A B : Matrix (Fin 3) (Fin 3) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2)
    (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) : A = B := by
  ext i j
  rcases fin3_cases i with rfl | rfl | rfl
  all_goals fin_cases j
  exacts [h00, h01, h02, h10, h11, h12, h20, h21, h22]
/-- Explicit `3 × 3` matrix constructor from nine entries in row-major order. -/
def mat3 {α : Type*} (a00 a01 a02 a10 a11 a12 a20 a21 a22 : α) : Matrix (Fin 3) (Fin 3) α :=
  Matrix.of ![![a00, a01, a02], ![a10, a11, a12], ![a20, a21, a22]]
theorem mat3_apply_diag {α : Type*} (a00 a01 a02 a10 a11 a12 a20 a21 a22 : α) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 0 0 = a00 ∧
      mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 1 1 = a11 ∧
      mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 2 2 = a22 := ⟨rfl, rfl, rfl⟩

/-! ### Quadratic Involution Rings and Rank-3 Hermitian Congruence -/

/-- Commutative ring equipped with ring endomorphism `conjHom` and generator `gen`. -/
structure InvolutionRing (R : Type*) [CommRing R] where
  /-- Ring endomorphism representing the quadratic involution `σ : R →+* R`. -/
  conjHom : R →+* R
  /-- Distinguished algebraic generator `θ ∈ R` witnessing non-triviality when `σ(θ) ≠ θ`. -/
  gen : R
section AlgebraicInvolution
variable {R : Type*} [CommRing R]
@[scoped ext] theorem involutionRing_ext {I₁ I₂ : InvolutionRing R}
    (hconj : I₁.conjHom = I₂.conjHom) (hgen : I₁.gen = I₂.gen) : I₁ = I₂ :=
  match I₁, I₂ with | ⟨_, _⟩, ⟨_, _⟩ => by congr
/-- Predicate asserting that `I.conjHom` is involutive (`σ(σ(x)) = x` for all `x`). -/
def IsInvolutiveRing (I : InvolutionRing R) : Prop := ∀ x : R, I.conjHom (I.conjHom x) = x
/-- Predicate asserting that `I` is an involutive ring with non-fixed generator `σ(gen) ≠ gen`. -/
def IsNontrivialCM (I : InvolutionRing R) : Prop := IsInvolutiveRing I ∧ I.conjHom I.gen ≠ I.gen
/-- Relative norm `N(x) = x * σ(x)` attached to `I : InvolutionRing R`. -/
def invNorm (I : InvolutionRing R) (x : R) : R := x * I.conjHom x
theorem invNorm_def (I : InvolutionRing R) (x : R) : invNorm I x = x * I.conjHom x := rfl
@[scoped simp] theorem invNorm_zero (I : InvolutionRing R) : invNorm I 0 = 0 := zero_mul _
@[scoped simp] theorem invNorm_one (I : InvolutionRing R) : invNorm I 1 = 1 := by simp [invNorm]
@[scoped simp] theorem invNorm_mul (I : InvolutionRing R) (x y : R) :
    invNorm I (x * y) = invNorm I x * invNorm I y := by
  simp only [invNorm_def, map_mul]
  ring
/-- Relative trace `Tr(x) = x + σ(x)` attached to `I : InvolutionRing R`. -/
def invTrace (I : InvolutionRing R) (x : R) : R := x + I.conjHom x
theorem invTrace_def (I : InvolutionRing R) (x : R) : invTrace I x = x + I.conjHom x := rfl
theorem conjHom_invNorm {I : InvolutionRing R} (hI : IsInvolutiveRing I) (x : R) :
    I.conjHom (invNorm I x) = invNorm I x := by
  rw [invNorm_def, map_mul, hI x, mul_comm, ← invNorm_def]
theorem conjHom_invTrace {I : InvolutionRing R} (hI : IsInvolutiveRing I) (x : R) :
    I.conjHom (invTrace I x) = invTrace I x := by
  rw [invTrace_def, map_add, hI x, add_comm, ← invTrace_def]
/-- Conjugate transpose `M†` (`(i, j) ↦ σ(M j i)`) on `3 × 3` matrices over `R`. -/
def conjTrans3 (I : InvolutionRing R) (M : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin 3) (Fin 3) R :=
  fun i j ↦ I.conjHom (M j i)
@[scoped simp] theorem conjTrans3_apply (I : InvolutionRing R) (M : Matrix (Fin 3) (Fin 3) R)
    (i j : Fin 3) : conjTrans3 I M i j = I.conjHom (M j i) := rfl
@[scoped simp] theorem conjTrans3_one (I : InvolutionRing R) : conjTrans3 I 1 = 1 :=
  Matrix.ext fun i j ↦ by
    by_cases h : j = i
    exacts [h ▸ by simp, by simp [Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h)]]
@[scoped simp] theorem conjTrans3_mul (I : InvolutionRing R) (A B : Matrix (Fin 3) (Fin 3) R) :
    conjTrans3 I (A * B) = conjTrans3 I B * conjTrans3 I A :=
  Matrix.ext fun _ _ ↦ by
    simp only [conjTrans3_apply, Matrix.mul_apply, map_sum, map_mul, mul_comm]
theorem conjTrans3_conjTrans3 {I : InvolutionRing R} (hI : IsInvolutiveRing I)
    (M : Matrix (Fin 3) (Fin 3) R) : conjTrans3 I (conjTrans3 I M) = M :=
  Matrix.ext fun i j ↦ hI (M i j)
@[scoped simp] theorem det_conjTrans3 (I : InvolutionRing R) (M : Matrix (Fin 3) (Fin 3) R) :
    (conjTrans3 I M).det = I.conjHom M.det := by
  simp only [Matrix.det_fin_three, conjTrans3_apply, map_sub, map_add, map_mul]
  ring
private theorem conjTrans3_adjugate (I : InvolutionRing R) (M : Matrix (Fin 3) (Fin 3) R) :
    conjTrans3 I M.adjugate = (conjTrans3 I M).adjugate := by
  have htr : ∀ A : Matrix (Fin 3) (Fin 3) R, conjTrans3 I A = (A.map I.conjHom)ᵀ :=
    fun _ ↦ Matrix.ext fun _ _ ↦ by simp
  simp only [htr, ← Matrix.adjugate_transpose, ← RingHom.mapMatrix_apply, RingHom.map_adjugate]
/-- Predicate asserting that `H ∈ M₃(R)` is Hermitian with respect to `I` (`H† = H`). -/
def IsHermitian3 (I : InvolutionRing R) (H : Matrix (Fin 3) (Fin 3) R) : Prop := conjTrans3 I H = H
theorem isHermitian3_one (I : InvolutionRing R) : IsHermitian3 I 1 := conjTrans3_one I
theorem isHermitian3_diagonal_of_fixed (I : InvolutionRing R) {d : Fin 3 → R}
    (hd : ∀ i : Fin 3, I.conjHom (d i) = d i) : IsHermitian3 I (Matrix.diagonal d) :=
  Matrix.ext fun i j ↦ by
    by_cases hij : j = i
    exacts [hij ▸ by simp [Matrix.diagonal_apply_eq, hd j],
      by simp [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]]
private theorem conjHom_diag_of_isHermitian3 {I : InvolutionRing R} {H : Matrix (Fin 3) (Fin 3) R}
    (hH : IsHermitian3 I H) (i : Fin 3) : I.conjHom (H i i) = H i i := congrFun (congrFun hH i) i
theorem conjHom_det_of_isHermitian3 {I : InvolutionRing R} {H : Matrix (Fin 3) (Fin 3) R}
    (hH : IsHermitian3 I H) : I.conjHom H.det = H.det := by rw [← det_conjTrans3 I H, hH]
theorem isHermitian3_adjugate {I : InvolutionRing R} {H : Matrix (Fin 3) (Fin 3) R}
    (hH : IsHermitian3 I H) : IsHermitian3 I H.adjugate :=
  (conjTrans3_adjugate I H).trans (congrArg Matrix.adjugate hH)
/-- Matrix congruence action `congrAct3 I g H = g† * H * g` on `M₃(R)`. -/
def congrAct3 (I : InvolutionRing R) (g H : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin 3) (Fin 3) R :=
  conjTrans3 I g * H * g
theorem congrAct3_def (I : InvolutionRing R) (g H : Matrix (Fin 3) (Fin 3) R) :
    congrAct3 I g H = conjTrans3 I g * H * g := rfl
@[scoped simp] theorem congrAct3_one (I : InvolutionRing R) (H : Matrix (Fin 3) (Fin 3) R) :
    congrAct3 I 1 H = H := by rw [congrAct3_def, conjTrans3_one, Matrix.one_mul, Matrix.mul_one]
@[scoped simp] theorem congrAct3_mul (I : InvolutionRing R) (g₁ g₂ H : Matrix (Fin 3) (Fin 3) R) :
    congrAct3 I (g₁ * g₂) H = congrAct3 I g₂ (congrAct3 I g₁ H) := by
  simp only [congrAct3_def, conjTrans3_mul, Matrix.mul_assoc]
/-- Left congruence action `glCongrAct3 I g H = (g⁻¹)† * H * g⁻¹` of `GL₃(R)` on `M₃(R)`. -/
def glCongrAct3 (I : InvolutionRing R) (g : Matrix.GeneralLinearGroup (Fin 3) R)
    (H : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin 3) (Fin 3) R :=
  congrAct3 I (g⁻¹ : Matrix.GeneralLinearGroup (Fin 3) R).val H
theorem glCongrAct3_def (I : InvolutionRing R) (g : Matrix.GeneralLinearGroup (Fin 3) R)
    (H : Matrix (Fin 3) (Fin 3) R) :
    glCongrAct3 I g H = congrAct3 I (g⁻¹ : Matrix.GeneralLinearGroup (Fin 3) R).val H := rfl
@[scoped simp] theorem glCongrAct3_one (I : InvolutionRing R) (H : Matrix (Fin 3) (Fin 3) R) :
    glCongrAct3 I 1 H = H := by rw [glCongrAct3_def, inv_one, Units.val_one, congrAct3_one]
@[scoped simp] theorem glCongrAct3_mul (I : InvolutionRing R)
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin 3) R) (H : Matrix (Fin 3) (Fin 3) R) :
    glCongrAct3 I (g₁ * g₂) H = glCongrAct3 I g₁ (glCongrAct3 I g₂ H) := by
  rw [glCongrAct3_def, mul_inv_rev, Units.val_mul, congrAct3_mul, ← glCongrAct3_def,
    ← glCongrAct3_def]
@[scoped simp] theorem congrAct3_gl_inv_cancel (I : InvolutionRing R)
    (g : Matrix.GeneralLinearGroup (Fin 3) R) (H : Matrix (Fin 3) (Fin 3) R) :
    congrAct3 I (g⁻¹ : Matrix.GeneralLinearGroup (Fin 3) R).val (congrAct3 I g.val H) = H := by
  rw [← congrAct3_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, congrAct3_one]
theorem isHermitian3_congrAct3 {I : InvolutionRing R} (hI : IsInvolutiveRing I)
    {H : Matrix (Fin 3) (Fin 3) R} (hH : IsHermitian3 I H) (g : Matrix (Fin 3) (Fin 3) R) :
    IsHermitian3 I (congrAct3 I g H) := by
  unfold IsHermitian3 at hH ⊢
  rw [congrAct3_def, conjTrans3_mul, conjTrans3_mul, conjTrans3_conjTrans3 hI, hH,
    Matrix.mul_assoc]
theorem det_congrAct3 (I : InvolutionRing R) (g H : Matrix (Fin 3) (Fin 3) R) :
    (congrAct3 I g H).det = invNorm I g.det * H.det := by
  rw [congrAct3_def, Matrix.det_mul, Matrix.det_mul, det_conjTrans3, invNorm_def]
  ring
/-- The unitary stabilizer subgroup `{g ∈ GL₃(R) | g† * H * g = H}` of `H ∈ M₃(R)`. -/
def unitaryStab3 (I : InvolutionRing R) (H : Matrix (Fin 3) (Fin 3) R) :
    Subgroup (Matrix.GeneralLinearGroup (Fin 3) R) where
  carrier := {g | congrAct3 I g.val H = H}
  one_mem' := congrAct3_one I H
  mul_mem' {a b} ha hb := by
    change congrAct3 I (a.val * b.val) H = H
    rw [congrAct3_mul, ha, hb]
  inv_mem' {g} hg := by
    have h := congrArg (congrAct3 I (g⁻¹ : Matrix.GeneralLinearGroup (Fin 3) R).val) hg
    rwa [congrAct3_gl_inv_cancel, eq_comm] at h
@[scoped simp] theorem mem_unitaryStab3_iff {I : InvolutionRing R} {H : Matrix (Fin 3) (Fin 3) R}
    {g : Matrix.GeneralLinearGroup (Fin 3) R} :
    g ∈ unitaryStab3 I H ↔ congrAct3 I g.val H = H := Iff.rfl
theorem invNorm_det_of_mem_unitaryStab3 [IsDomain R] {I : InvolutionRing R}
    {H : Matrix (Fin 3) (Fin 3) R} (hdet : H.det ≠ 0)
    {g : Matrix.GeneralLinearGroup (Fin 3) R} (hg : g ∈ unitaryStab3 I H) :
    invNorm I g.val.det = 1 :=
  mul_right_cancel₀ hdet (((det_congrAct3 I g.val H).symm.trans (congrArg Matrix.det hg)).trans
    (one_mul H.det).symm)
end AlgebraicInvolution
theorem eq_trace_half_add_skew_half {K : Type*} [Field K] [CharZero K]
    {I : InvolutionRing K} (hI : IsInvolutiveRing I) (x : K) :
    x = invTrace I x / 2 + (x - I.conjHom x) / 2 ∧
      I.conjHom (invTrace I x / 2) = invTrace I x / 2 ∧
      I.conjHom ((x - I.conjHom x) / 2) = -((x - I.conjHom x) / 2) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  refine ⟨by rw [invTrace_def]
             field_simp
             ring,
    by rw [map_div₀, map_ofNat, conjHom_invTrace hI],
    by rw [map_div₀, map_sub, map_ofNat, hI x]
       ring⟩
/-- Ground quadratic involution ring on Gaussian integers `ℤ[i]` with generator `i = ⟨0, 1⟩`. -/
def gaussianInvRing : InvolutionRing GaussianInt := ⟨starRingEnd GaussianInt, ⟨0, 1⟩⟩
theorem gaussianInvRing_fields :
    gaussianInvRing.conjHom = starRingEnd GaussianInt ∧
      gaussianInvRing.gen = (⟨0, 1⟩ : GaussianInt) := ⟨rfl, rfl⟩
theorem isNontrivialCM_gaussianInvRing : IsNontrivialCM gaussianInvRing :=
  ⟨fun x ↦ star_star x, fun h ↦ absurd (congrArg Zsqrtd.im h : (-1 : ℤ) = 1) (by decide)⟩
theorem isInvolutiveRing_gaussianInvRing : IsInvolutiveRing gaussianInvRing :=
  isNontrivialCM_gaussianInvRing.1
theorem invNorm_gaussianInvRing_eq_norm (z : GaussianInt) :
    invNorm gaussianInvRing z = (z.norm : GaussianInt) := (Zsqrtd.norm_eq_mul_conj z).symm
/-- Ground quadratic involution ring on `ℂ` with complex conjugation and generator `Complex.I`. -/
noncomputable def complexInvRing : InvolutionRing ℂ := ⟨starRingEnd ℂ, Complex.I⟩
theorem complexInvRing_fields :
    complexInvRing.conjHom = starRingEnd ℂ ∧ complexInvRing.gen = Complex.I := ⟨rfl, rfl⟩
theorem isNontrivialCM_complexInvRing : IsNontrivialCM complexInvRing :=
  ⟨fun z ↦ star_star z, fun h ↦ by
    have him := congrArg Complex.im h
    simp [complexInvRing] at him
    linarith⟩
@[scoped simp] theorem conjTrans3_complexInvRing (M : Matrix (Fin 3) (Fin 3) ℂ) :
    conjTrans3 complexInvRing M = Mᴴ := Matrix.ext fun _ _ ↦ rfl
private theorem complex_re_eq_of_conj {z : ℂ} (hz : complexInvRing.conjHom z = z) :
    (z.re : ℂ) = z := by
  have hi := congrArg Complex.im hz
  simp [complexInvRing] at hi
  exact Complex.ext (by simp) (by simp [show z.im = 0 by linarith])
private theorem isHermitian3_gaussian_diag (a b c : ℤ) :
    IsHermitian3 gaussianInvRing (Matrix.diagonal ![(a : GaussianInt), b, c]) :=
  isHermitian3_diagonal_of_fixed gaussianInvRing fun i ↦ by
    rcases fin3_cases i with rfl | rfl | rfl
    all_goals exact Zsqrtd.ext rfl (by simp [gaussianInvRing])
theorem mat3_decide_eq {A B : Matrix (Fin 3) (Fin 3) GaussianInt}
    (h : ∀ i : Fin 3, A i 0 = B i 0 ∧ A i 1 = B i 1 ∧ A i 2 = B i 2) : A = B :=
  mat3_ext (h 0).1 (h 0).2.1 (h 0).2.2 (h 1).1 (h 1).2.1 (h 1).2.2 (h 2).1 (h 2).2.1 (h 2).2.2

/-! ### Rank-3 Sylvester Positive-Definiteness and Completion of Squares -/

section SylvesterSection
variable {R : Type*} [CommRing R]
/-- First leading principal minor `Δ₁(H) = H 0 0`. -/
def sylvesterMinor1 (H : Matrix (Fin 3) (Fin 3) R) : R := H 0 0
/-- Second leading principal minor `Δ₂(H) = (H 0 0) * H 1 1 - N(H 0 1)`. -/
def sylvesterMinor2 (I : InvolutionRing R) (H : Matrix (Fin 3) (Fin 3) R) : R :=
  (H 0 0) * H 1 1 - invNorm I (H 0 1)
/-- Third leading principal minor `Δ₃(H) = det H`. -/
def sylvesterMinor3 (H : Matrix (Fin 3) (Fin 3) R) : R := H.det
/-- Rank-3 Hermitian quadratic evaluation `v† H v = ∑ i j, σ(v i) * H i j * v j`. -/
def hermitianQuad3 (I : InvolutionRing R) (H : Matrix (Fin 3) (Fin 3) R) (v : Fin 3 → R) : R :=
  ∑ i : Fin 3, ∑ j : Fin 3, I.conjHom (v i) * H i j * v j
@[scoped simp] theorem hermitianQuad3_zero (I : InvolutionRing R) (H : Matrix (Fin 3) (Fin 3) R) :
    hermitianQuad3 I H 0 = 0 := by simp [hermitianQuad3]
theorem hermitianQuad3_congrAct3 (I : InvolutionRing R) (g H : Matrix (Fin 3) (Fin 3) R)
    (v : Fin 3 → R) : hermitianQuad3 I (congrAct3 I g H) v = hermitianQuad3 I H (g *ᵥ v) := by
  simp only [hermitianQuad3, congrAct3_def, Matrix.mul_apply, conjTrans3_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three, map_add, map_mul]
  ring
theorem conjHom_hermitianQuad3 {I : InvolutionRing R} (hI : IsInvolutiveRing I)
    {H : Matrix (Fin 3) (Fin 3) R} (hH : IsHermitian3 I H) (v : Fin 3 → R) :
    I.conjHom (hermitianQuad3 I H v) = hermitianQuad3 I H v := by
  have hent : ∀ i j : Fin 3, I.conjHom (H i j) = H j i := fun i j ↦ congrFun (congrFun hH j) i
  simp only [hermitianQuad3, Fin.sum_univ_three, map_add, map_mul, hent]
  rw [hI (v 0), hI (v 1), hI (v 2)]
  ring
/-- First Jacobi-Sylvester linear form `w₀(H, v) = (H 0 0) * v 0 + H 0 1 * v 1 + H 0 2 * v 2`. -/
def sylvesterLin0 (H : Matrix (Fin 3) (Fin 3) R) (v : Fin 3 → R) : R :=
  (H 0 0) * v 0 + H 0 1 * v 1 + H 0 2 * v 2
/-- Schur cross-cofactor `β(H) = (H 0 0) * H 1 2 - (H 1 0) * H 0 2`. -/
def sylvesterBeta (H : Matrix (Fin 3) (Fin 3) R) : R := (H 0 0) * H 1 2 - (H 1 0) * H 0 2
/-- Second Jacobi-Sylvester linear form `w₁(H, v) = Δ₂(H) * v 1 + β(H) * v 2`. -/
def sylvesterLin1 (I : InvolutionRing R) (H : Matrix (Fin 3) (Fin 3) R) (v : Fin 3 → R) : R :=
  sylvesterMinor2 I H * v 1 + sylvesterBeta H * v 2
theorem sylvester_det_identity3 {I : InvolutionRing R} {H : Matrix (Fin 3) (Fin 3) R}
    (hH : IsHermitian3 I H) :
    sylvesterMinor2 I H * ((H 0 0) * H 2 2 - invNorm I (H 0 2)) -
        invNorm I (sylvesterBeta H) = sylvesterMinor1 H * sylvesterMinor3 H := by
  have hent : ∀ i j : Fin 3, I.conjHom (H i j) = H j i := fun i j ↦ congrFun (congrFun hH j) i
  simp only [sylvesterMinor1, sylvesterMinor2, sylvesterMinor3, sylvesterBeta, invNorm_def,
    Matrix.det_fin_three, map_sub, map_mul, hent]
  ring
theorem jacobi_sylvester_identity3 {I : InvolutionRing R} {H : Matrix (Fin 3) (Fin 3) R}
    (hH : IsHermitian3 I H) (v : Fin 3 → R) :
    sylvesterMinor1 H * sylvesterMinor2 I H * hermitianQuad3 I H v =
      sylvesterMinor2 I H * invNorm I (sylvesterLin0 H v) + invNorm I (sylvesterLin1 I H v) +
        sylvesterMinor1 H * sylvesterMinor3 H * invNorm I (v 2) := by
  have hent : ∀ i j : Fin 3, I.conjHom (H i j) = H j i := fun i j ↦ congrFun (congrFun hH j) i
  simp only [sylvesterMinor1, sylvesterMinor2, sylvesterMinor3, sylvesterLin0, sylvesterLin1,
    sylvesterBeta, hermitianQuad3, invNorm_def, Fin.sum_univ_three, Matrix.det_fin_three, map_add,
    map_sub, map_mul, hent]
  ring
end SylvesterSection
theorem rational_completion_of_squares3 {K : Type*} [Field K]
    {I : InvolutionRing K} {H : Matrix (Fin 3) (Fin 3) K} (hH : IsHermitian3 I H)
    (h1 : sylvesterMinor1 H ≠ 0) (h2 : sylvesterMinor2 I H ≠ 0) (v : Fin 3 → K) :
    hermitianQuad3 I H v = invNorm I (sylvesterLin0 H v) / sylvesterMinor1 H +
      invNorm I (sylvesterLin1 I H v) / (sylvesterMinor1 H * sylvesterMinor2 I H) +
      (sylvesterMinor3 H / sylvesterMinor2 I H) * invNorm I (v 2) := by
  have hid := jacobi_sylvester_identity3 hH v
  field_simp [h1, h2]
  linear_combination hid
/-- Bundled `3 × 3` Hermitian Gram record pairing `(inv, gram)` with Sylvester minors in `R₀`. -/
structure HermitianGram3 (R R₀ : Type*) [CommRing R] [CommRing R₀] where
  /-- Underlying quadratic involution ring on `R`. -/
  inv : InvolutionRing R
  /-- Underlying `3 × 3` Gram matrix over `R`. -/
  gram : Matrix (Fin 3) (Fin 3) R
  /-- First leading principal minor in `R₀`. -/
  minor1 : R₀
  /-- Second leading principal minor in `R₀`. -/
  minor2 : R₀
  /-- Third leading principal minor (determinant) in `R₀`. -/
  minor3 : R₀
@[scoped ext] theorem hermitianGram3_ext {R R₀ : Type*} [CommRing R] [CommRing R₀]
    {G₁ G₂ : HermitianGram3 R R₀} (hinv : G₁.inv = G₂.inv) (hgram : G₁.gram = G₂.gram)
    (hm1 : G₁.minor1 = G₂.minor1) (hm2 : G₁.minor2 = G₂.minor2) (hm3 : G₁.minor3 = G₂.minor3) :
    G₁ = G₂ := match G₁, G₂ with | ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩ => by congr
/-- Coherence of a `HermitianGram3` record with respect to `ι : R₀ →+* R`. -/
def IsCoherentGram3 {R R₀ : Type*} [CommRing R] [CommRing R₀] (ι : R₀ →+* R)
    (G : HermitianGram3 R R₀) : Prop :=
  IsInvolutiveRing G.inv ∧ IsHermitian3 G.inv G.gram ∧
    (ι G.minor1, ι G.minor2, ι G.minor3) =
      (sylvesterMinor1 G.gram, sylvesterMinor2 G.inv G.gram, sylvesterMinor3 G.gram)
/-- Strict positivity of all three Sylvester minors `0 < minor1, 0 < minor2, 0 < minor3`. -/
def IsSylvesterPos3 {R R₀ : Type*} [CommRing R] [CommRing R₀] [Preorder R₀]
    (G : HermitianGram3 R R₀) : Prop := 0 < G.minor1 ∧ 0 < G.minor2 ∧ 0 < G.minor3
/-- Ordered norm-subring compatibility between `(R, I)` and an ordered fixed subring `R₀`. -/
def IsOrderedNormSubring {R R₀ : Type*} [CommRing R] [CommRing R₀] [Preorder R₀]
    (I : InvolutionRing R) (ι : R₀ →+* R) (norm₀ retract₀ : R → R₀) : Prop :=
  Function.LeftInverse retract₀ ι ∧ (∀ x : R, ι (norm₀ x) = invNorm I x) ∧
    (∀ x : R, x ≠ 0 → 0 < norm₀ x)
/-- Quadratic positivity of `H ∈ M₃(R)`: every nonzero `v ∈ R³` has `v† H v = ι q` with `0 < q`. -/
def IsQuadPos3 {R R₀ : Type*} [CommRing R] [CommRing R₀] [Preorder R₀]
    (I : InvolutionRing R) (ι : R₀ →+* R) (H : Matrix (Fin 3) (Fin 3) R) : Prop :=
  ∀ v : Fin 3 → R, v ≠ 0 → ∃ q : R₀, 0 < q ∧ ι q = hermitianQuad3 I H v
private theorem norm0_nonneg {R R₀ : Type*} [CommRing R] [CommRing R₀] [LinearOrder R₀]
    {I : InvolutionRing R} {ι : R₀ →+* R} {norm₀ retract₀ : R → R₀}
    (hord : IsOrderedNormSubring I ι norm₀ retract₀) (x : R) : 0 ≤ norm₀ x := by
  by_cases hx : x = 0
  exacts [hx ▸ (hord.1.injective (by rw [hord.2.1 0, invNorm_zero, map_zero])).ge,
    (hord.2.2 x hx).le]
theorem sylvesterPos3_iff_quad_pos {R R₀ : Type*} [CommRing R] [IsDomain R]
    [CommRing R₀] [LinearOrder R₀] [IsStrictOrderedRing R₀]
    {ι : R₀ →+* R} {norm₀ retract₀ : R → R₀} {G : HermitianGram3 R R₀}
    (hcoh : IsCoherentGram3 ι G) (hord : IsOrderedNormSubring G.inv ι norm₀ retract₀)
    (hqfixed : ∀ v : Fin 3 → R, ∃ q : R₀, ι q = hermitianQuad3 G.inv G.gram v) :
    IsSylvesterPos3 G ↔ IsQuadPos3 G.inv ι G.gram := by
  have hinj : Function.Injective ι := hord.1.injective
  have hH : IsHermitian3 G.inv G.gram := hcoh.2.1
  have hm1 : ι G.minor1 = G.gram 0 0 := congrArg Prod.fst hcoh.2.2
  have hm2 : ι G.minor2 = sylvesterMinor2 G.inv G.gram := congrArg (fun p ↦ p.2.1) hcoh.2.2
  have hm3 : ι G.minor3 = sylvesterMinor3 G.gram := congrArg (fun p ↦ p.2.2) hcoh.2.2
  have hne_pos : ∀ {m : R₀} {x : R}, 0 < m → ι m = x → x ≠ 0 :=
    fun hm hx h0 ↦ hm.ne' (hinj ((hx.trans h0).trans (map_zero ι).symm))
  constructor
  · rintro ⟨hd1, hd2, hd3⟩ v hv
    obtain ⟨q, hq⟩ := hqfixed v
    refine ⟨q, pos_of_mul_pos_right ?_ (mul_pos hd1 hd2).le, hq⟩
    have hid := jacobi_sylvester_identity3 hH v
    rw [show sylvesterMinor1 G.gram = ι G.minor1 from hm1.symm, ← hm2, ← hm3, ← hq,
      ← hord.2.1 (sylvesterLin0 G.gram v), ← hord.2.1 (sylvesterLin1 G.inv G.gram v),
      ← hord.2.1 (v 2)] at hid
    repeat rw [← map_mul] at hid
    repeat rw [← map_add] at hid
    have hn0 := norm0_nonneg hord (sylvesterLin0 G.gram v)
    have hn1 := norm0_nonneg hord (sylvesterLin1 G.inv G.gram v)
    have hn2 := norm0_nonneg hord (v 2)
    rw [hinj hid]
    by_cases hv2 : v 2 = 0
    · by_cases hv1 : v 1 = 0
      · have hv0 : v 0 ≠ 0 := fun hv0 ↦ hv <| funext fun i ↦ by
          rcases fin3_cases i with rfl | rfl | rfl
          exacts [hv0, hv1, hv2]
        have hw0 : sylvesterLin0 G.gram v ≠ 0 := by
          simpa [sylvesterLin0, hv1, hv2] using mul_ne_zero (hne_pos hd1 hm1) hv0
        linarith [mul_pos hd2 (hord.2.2 _ hw0), mul_nonneg (mul_nonneg hd1.le hd3.le) hn2]
      · have hw1 : sylvesterLin1 G.inv G.gram v ≠ 0 := by
          simpa [sylvesterLin1, hv2] using mul_ne_zero (hne_pos hd2 hm2) hv1
        linarith [hord.2.2 _ hw1, mul_nonneg hd2.le hn0, mul_nonneg (mul_nonneg hd1.le hd3.le) hn2]
    · linarith [mul_pos (mul_pos hd1 hd3) (hord.2.2 (v 2) hv2),
        add_nonneg (mul_nonneg hd2.le hn0) hn1]
  · intro hpos
    have h00 := conjHom_diag_of_isHermitian3 hH 0
    have h01 : G.inv.conjHom (G.gram 0 1) = G.gram 1 0 := congrFun (congrFun hH 1) 0
    have hd1 : 0 < G.minor1 := by
      obtain ⟨q, hqpos, hqeq⟩ := hpos ![1, 0, 0] (fun h ↦ one_ne_zero (congrFun h 0))
      have hval : hermitianQuad3 G.inv G.gram ![1, 0, 0] = ι G.minor1 := by
        simp only [hermitianQuad3, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_one, map_zero, hm1]
        ring
      rwa [← hinj (hqeq.trans hval)]
    have hd2 : 0 < G.minor2 := by
      let u1 : Fin 3 → R := ![-G.gram 0 1, G.gram 0 0, 0]
      obtain ⟨q, hqpos, hqeq⟩ := hpos u1 (fun h ↦ hne_pos hd1 hm1 (congrFun h 1))
      have hval : hermitianQuad3 G.inv G.gram u1 = ι (G.minor1 * G.minor2) := by
        rw [map_mul, hm1, hm2]
        simp only [u1, sylvesterMinor2, invNorm_def, hermitianQuad3, Fin.sum_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, map_neg, map_zero, h00, h01]
        ring
      exact pos_of_mul_pos_right (hinj (hqeq.trans hval) ▸ hqpos) hd1.le
    have hd3 : 0 < G.minor3 := by
      let u2 : Fin 3 → R := ![G.gram 0 1 * G.gram 1 2 - G.gram 1 1 * G.gram 0 2,
        -sylvesterBeta G.gram, sylvesterMinor2 G.inv G.gram]
      obtain ⟨q, hqpos, hqeq⟩ := hpos u2 (fun h ↦ hne_pos hd2 hm2 (congrFun h 2))
      have hw0 : sylvesterLin0 G.gram u2 = 0 := by
        simp only [u2, sylvesterLin0, sylvesterMinor2, sylvesterBeta, invNorm_def,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, h01]
        ring
      have hw1 : sylvesterLin1 G.inv G.gram u2 = 0 := by
        simp only [u2, sylvesterLin1, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        ring
      have hid := jacobi_sylvester_identity3 hH u2
      rw [hw0, hw1, invNorm_zero, mul_zero, zero_add, zero_add] at hid
      have hfix : G.inv.conjHom (ι G.minor2) = ι G.minor2 := by
        rw [hm2, sylvesterMinor2, map_sub, map_mul, h00, conjHom_diag_of_isHermitian3 hH 1,
          conjHom_invNorm hcoh.1]
      have hnm2 : invNorm G.inv (u2 2) = ι (G.minor2 * G.minor2) := by
        change invNorm G.inv (sylvesterMinor2 G.inv G.gram) = ι (G.minor2 * G.minor2)
        rw [← hm2, invNorm_def, hfix, ← map_mul]
      have hm1' : sylvesterMinor1 G.gram = ι G.minor1 := hm1.symm
      rw [hnm2, hm1', ← hm2, ← hm3, ← hqeq] at hid
      repeat rw [← map_mul] at hid
      have hlhs : 0 < G.minor1 * G.minor3 * (G.minor2 * G.minor2) :=
        hinj hid ▸ mul_pos (mul_pos hd1 hd2) hqpos
      exact pos_of_mul_pos_right (pos_of_mul_pos_left hlhs (mul_pos hd2 hd2).le) hd1.le
    exact ⟨hd1, hd2, hd3⟩
theorem isQuadPos3_congrAct3_gl {R R₀ : Type*} [CommRing R] [CommRing R₀] [Preorder R₀]
    {I : InvolutionRing R} {ι : R₀ →+* R} {H : Matrix (Fin 3) (Fin 3) R}
    (hpos : IsQuadPos3 I ι H) (g : Matrix.GeneralLinearGroup (Fin 3) R) :
    IsQuadPos3 I ι (congrAct3 I g.val H) := fun v hv ↦ by
  have hgv : g.val *ᵥ v ≠ 0 := fun h0 ↦ hv <| by
    have hinv := congrArg ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 3) R).val *ᵥ ·) h0
    rwa [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
  obtain ⟨q, hqpos, hqeq⟩ := hpos (g.val *ᵥ v) hgv
  exact ⟨q, hqpos, hqeq.trans (hermitianQuad3_congrAct3 I g.val H v).symm⟩
theorem isOrderedNormSubring_complex :
    IsOrderedNormSubring complexInvRing Complex.ofRealHom Complex.normSq Complex.re :=
  ⟨Complex.ofReal_re, fun z ↦ (Complex.mul_conj z).symm, fun _ hz ↦ Complex.normSq_pos.mpr hz⟩
theorem posDef_complex_iff_sylvester_minors {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : H.IsHermitian) :
    H.PosDef ↔ 0 < (H 0 0).re ∧
      0 < ((H 0 0) * H 1 1 - invNorm complexInvRing (H 0 1)).re ∧ 0 < H.det.re := by
  have hH3 : IsHermitian3 complexInvRing H := (conjTrans3_complexInvRing H).trans hH
  have hInv : IsInvolutiveRing complexInvRing := isNontrivialCM_complexInvRing.1
  let G : HermitianGram3 ℂ ℝ := ⟨complexInvRing, H, (sylvesterMinor1 H).re,
    (sylvesterMinor2 complexInvRing H).re, (sylvesterMinor3 H).re⟩
  have hcoh : IsCoherentGram3 Complex.ofRealHom G :=
    ⟨hInv, hH3, Prod.ext (complex_re_eq_of_conj (conjHom_diag_of_isHermitian3 hH3 0))
      (Prod.ext (complex_re_eq_of_conj (by
        rw [sylvesterMinor2, map_sub, map_mul, conjHom_diag_of_isHermitian3 hH3 0,
          conjHom_diag_of_isHermitian3 hH3 1, conjHom_invNorm hInv]))
        (complex_re_eq_of_conj (conjHom_det_of_isHermitian3 hH3)))⟩
  have hqf : ∀ v : Fin 3 → ℂ, ∃ q : ℝ,
      Complex.ofRealHom q = hermitianQuad3 complexInvRing H v := fun v ↦
    ⟨_, complex_re_eq_of_conj (conjHom_hermitianQuad3 hInv hH3 v)⟩
  change H.PosDef ↔ IsSylvesterPos3 G
  rw [sylvesterPos3_iff_quad_pos hcoh isOrderedNormSubring_complex hqf,
    Matrix.posDef_iff_dotProduct_mulVec]
  have hqe : ∀ v : Fin 3 → ℂ, star v ⬝ᵥ (H *ᵥ v) = hermitianQuad3 complexInvRing H v := fun v ↦ by
    simp only [dotProduct, Matrix.mulVec, hermitianQuad3, complexInvRing, Fin.sum_univ_three,
      Pi.star_apply, Complex.star_def]
    ring
  refine ⟨fun ⟨_, hpd⟩ v hv ↦ ?_, fun hqp ↦ ⟨hH, fun v hv ↦ ?_⟩⟩
  · obtain ⟨q, hq⟩ := hqf v
    have hqre : q = (hermitianQuad3 complexInvRing H v).re := by simpa using congrArg Complex.re hq
    exact ⟨q, hqre ▸ (RCLike.pos_iff.mp (hqe v ▸ hpd hv)).1, hq⟩
  · obtain ⟨q, hqpos, hqeq⟩ := hqp v hv
    exact hqe v ▸ hqeq ▸ RCLike.pos_iff.mpr ⟨by simpa using hqpos, by simp⟩
theorem isOrderedNormSubring_gaussian :
    IsOrderedNormSubring gaussianInvRing (Int.castRingHom GaussianInt) Zsqrtd.norm Zsqrtd.re :=
  ⟨Zsqrtd.re_intCast, fun z ↦ (invNorm_gaussianInvRing_eq_norm z).symm,
    fun _ hz ↦ GaussianInt.norm_pos.mpr hz⟩
/-- Ground `HermitianGram3` realization 1: standard Gaussian Gram matrix `I₃` over `ℤ[i]`. -/
def gaussianStdGram3 : HermitianGram3 GaussianInt ℤ := ⟨gaussianInvRing, 1, 1, 1, 1⟩
theorem gaussianStdGram3_fields : gaussianStdGram3.inv = gaussianInvRing ∧
    gaussianStdGram3.gram = 1 ∧ (gaussianStdGram3.minor1, gaussianStdGram3.minor2,
      gaussianStdGram3.minor3) = (1, 1, 1) := ⟨rfl, rfl, rfl⟩
@[scoped simp] theorem det_gaussianStdGram3 : gaussianStdGram3.gram.det = 1 := Matrix.det_one
theorem sylvesterPos3_gaussianStdGram3 :
    IsCoherentGram3 (Int.castRingHom GaussianInt) gaussianStdGram3 ∧
      IsSylvesterPos3 gaussianStdGram3 :=
  ⟨⟨isInvolutiveRing_gaussianInvRing, isHermitian3_one gaussianInvRing,
      by simp [gaussianStdGram3, sylvesterMinor1, sylvesterMinor2, sylvesterMinor3]⟩,
    by simp [IsSylvesterPos3, gaussianStdGram3]⟩
/-- Non-diagonal unimodular `3 × 3` Hermitian matrix over `ℤ[i]` with off-diagonal `1 + i`. -/
def gaussianSkewMat3 : Matrix (Fin 3) (Fin 3) GaussianInt :=
  mat3 1 ⟨1, 1⟩ 0 ⟨1, -1⟩ 3 ⟨1, 1⟩ 0 ⟨1, -1⟩ 3
/-- Upper-triangular unipotent congruence in `GL₃(ℤ[i])` carrying `I₃` to `gaussianSkewMat3`. -/
def gaussianSkewIsoGL : Matrix.GeneralLinearGroup (Fin 3) GaussianInt :=
  ⟨mat3 1 ⟨1, 1⟩ 0 0 1 ⟨1, 1⟩ 0 0 1, mat3 1 ⟨-1, -1⟩ ⟨0, 2⟩ 0 1 ⟨-1, -1⟩ 0 0 1,
    mat3_decide_eq (by decide), mat3_decide_eq (by decide)⟩
theorem congrAct3_gaussianSkewIsoGL :
    congrAct3 gaussianInvRing gaussianSkewIsoGL.val 1 = gaussianSkewMat3 ∧
      gaussianSkewMat3 0 1 = ⟨1, 1⟩ := by
  refine ⟨?_, rfl⟩
  rw [congrAct3_def, Matrix.mul_one]
  exact mat3_decide_eq (by decide)
/-- Ground `HermitianGram3` realization 2: skew unimodular Gaussian Gram matrix. -/
def gaussianSkewGram3 : HermitianGram3 GaussianInt ℤ :=
  ⟨gaussianInvRing, gaussianSkewMat3, 1, 1, 1⟩
theorem gaussianSkewGram3_fields : gaussianSkewGram3.inv = gaussianInvRing ∧
    gaussianSkewGram3.gram = gaussianSkewMat3 ∧ (gaussianSkewGram3.minor1,
      gaussianSkewGram3.minor2, gaussianSkewGram3.minor3) = (1, 1, 1) := ⟨rfl, rfl, rfl⟩
@[scoped simp] theorem det_gaussianSkewMat3 : gaussianSkewMat3.det = 1 := by
  have hd : gaussianSkewIsoGL.val.det = 1 := by decide
  rw [← congrAct3_gaussianSkewIsoGL.1, det_congrAct3, hd, invNorm_one, Matrix.det_one, mul_one]
theorem sylvesterPos3_gaussianSkewGram3 :
    IsCoherentGram3 (Int.castRingHom GaussianInt) gaussianSkewGram3 ∧
      IsSylvesterPos3 gaussianSkewGram3 ∧
      IsQuadPos3 gaussianInvRing (Int.castRingHom GaussianInt) gaussianSkewMat3 := by
  have hH : IsHermitian3 gaussianInvRing gaussianSkewMat3 :=
    congrAct3_gaussianSkewIsoGL.1 ▸ isHermitian3_congrAct3 isInvolutiveRing_gaussianInvRing
      (isHermitian3_one gaussianInvRing) _
  have hcoh : IsCoherentGram3 (Int.castRingHom GaussianInt) gaussianSkewGram3 :=
    ⟨isInvolutiveRing_gaussianInvRing, hH, Prod.ext rfl (Prod.ext (by decide)
      det_gaussianSkewMat3.symm)⟩
  have hsylv : IsSylvesterPos3 gaussianSkewGram3 := by simp [IsSylvesterPos3, gaussianSkewGram3]
  have hqf : ∀ v : Fin 3 → GaussianInt, ∃ q : ℤ,
      Int.castRingHom GaussianInt q = hermitianQuad3 gaussianInvRing gaussianSkewMat3 v :=
    fun v ↦ ⟨(hermitianQuad3 gaussianInvRing gaussianSkewMat3 v).re, Zsqrtd.ext (by simp) <| by
      have him := congrArg Zsqrtd.im (conjHom_hermitianQuad3 isInvolutiveRing_gaussianInvRing hH v)
      rw [gaussianInvRing_fields.1, starRingEnd_apply] at him
      simp at him ⊢
      omega⟩
  exact ⟨hcoh, hsylv, (sylvesterPos3_iff_quad_pos hcoh isOrderedNormSubring_gaussian hqf).mp hsylv⟩

/-! ### Maximal Hermitian Lattices and Jacobowitz-Shimura Dual Discriminant Bounds -/

/-- Unimodularity predicate `IsUnit H.det` for a rank-3 Gram matrix `H ∈ M₃(R)`. -/
def IsUnimodularGram3 {R : Type*} [CommRing R] (H : Matrix (Fin 3) (Fin 3) R) : Prop :=
  IsUnit H.det
theorem isUnimodularGram3_gaussianSkewMat3 : IsUnimodularGram3 gaussianSkewMat3 :=
  show IsUnit gaussianSkewMat3.det from det_gaussianSkewMat3.symm ▸ isUnit_one
theorem dualInverse_of_isUnimodularGram3 {R : Type*} [CommRing R] {I : InvolutionRing R}
    {H : Matrix (Fin 3) (Fin 3) R} (hH : IsHermitian3 I H) {u : Rˣ} (hu : (u : R) = H.det) :
    IsHermitian3 I (((u⁻¹ : Rˣ) : R) • H.adjugate) ∧
      H * (((u⁻¹ : Rˣ) : R) • H.adjugate) = 1 ∧ (((u⁻¹ : Rˣ) : R) • H.adjugate) * H = 1 := by
  have hu_fixed : I.conjHom ((u⁻¹ : Rˣ) : R) = ((u⁻¹ : Rˣ) : R) := by
    have h1 := congrArg I.conjHom (Units.inv_mul u)
    rw [map_mul, map_one, hu, conjHom_det_of_isHermitian3 hH, ← hu] at h1
    simpa [mul_assoc] using congrArg (· * ((u⁻¹ : Rˣ) : R)) h1
  refine ⟨Matrix.ext fun i j ↦ ?_, ?_, ?_⟩
  · have hadj : I.conjHom (H.adjugate j i) = H.adjugate i j :=
      congrFun (congrFun (isHermitian3_adjugate hH) i) j
    change I.conjHom (((u⁻¹ : Rˣ) : R) * H.adjugate j i) = ((u⁻¹ : Rˣ) : R) * H.adjugate i j
    rw [map_mul, hu_fixed, hadj]
  · rw [Matrix.mul_smul, Matrix.mul_adjugate, ← hu, smul_smul, Units.inv_mul, one_smul]
  · rw [Matrix.smul_mul, Matrix.adjugate_mul, ← hu, smul_smul, Units.inv_mul, one_smul]
/-- Norm-maximality of an integral Hermitian Gram matrix `H ∈ M₃(R)`. -/
def IsNormMaximalGram3 {R : Type*} [CommRing R] (I : InvolutionRing R)
    (H : Matrix (Fin 3) (Fin 3) R) : Prop :=
  IsHermitian3 I H ∧
    ∀ T H' : Matrix (Fin 3) (Fin 3) R, IsHermitian3 I H' → H = congrAct3 I T H' → IsUnit T.det
theorem isNormMaximalGram3_of_isUnimodular {R : Type*} [CommRing R] {I : InvolutionRing R}
    {H : Matrix (Fin 3) (Fin 3) R} (hH : IsHermitian3 I H) (hunim : IsUnimodularGram3 H) :
    IsNormMaximalGram3 I H := by
  refine ⟨hH, fun T H' _ hEq ↦ ?_⟩
  rcases hunim with ⟨u, hu⟩
  refine IsUnit.of_mul_eq_one (I.conjHom T.det * H'.det * ((u⁻¹ : Rˣ) : R)) ?_
  rw [← mul_assoc, ← mul_assoc, ← invNorm_def, ← det_congrAct3, ← hEq, ← hu, Units.mul_inv]
/-- Discrete prime discriminant valuation axioms on `(R, I)`. -/
def IsPrimeDiscVal {R : Type*} [CommRing R] (I : InvolutionRing R) (val : R → ℕ) : Prop :=
  (∀ x y : R, x ≠ 0 → y ≠ 0 → val (x * y) = val x + val y) ∧
    (∀ u : Rˣ, val u.val = 0) ∧ (∀ x : R, val (I.conjHom x) = val x)
theorem val_invNorm_eq_two_mul {R : Type*} [CommRing R] {I : InvolutionRing R}
    (hI : IsInvolutiveRing I) {val : R → ℕ} (hval : IsPrimeDiscVal I val)
    {x : R} (hx : x ≠ 0) : val (invNorm I x) = 2 * val x := by
  have hcx : I.conjHom x ≠ 0 := fun hc ↦ hx (by rw [← hI x, hc, map_zero])
  rw [invNorm_def, hval.1 x (I.conjHom x) hx hcx, hval.2.2 x, two_mul]
theorem val_det_congrAct3 {R : Type*} [CommRing R] {I : InvolutionRing R}
    (hI : IsInvolutiveRing I) {val : R → ℕ} (hval : IsPrimeDiscVal I val)
    {T H' : Matrix (Fin 3) (Fin 3) R} (hdet : (congrAct3 I T H').det ≠ 0) :
    val (congrAct3 I T H').det = 2 * val T.det + val H'.det := by
  rw [det_congrAct3] at hdet ⊢
  have hnT : invNorm I T.det ≠ 0 := left_ne_zero_of_mul hdet
  have hT : T.det ≠ 0 := fun h0 ↦ hnT (by rw [h0, invNorm_zero])
  rw [hval.1 _ _ hnT (right_ne_zero_of_mul hdet), val_invNorm_eq_two_mul hI hval hT]
theorem val_det_overlattice_zero_of_le_one {R : Type*} [CommRing R]
    {I : InvolutionRing R} (hI : IsInvolutiveRing I) {val : R → ℕ} (hval : IsPrimeDiscVal I val)
    {H T H' : Matrix (Fin 3) (Fin 3) R} (hdet : H.det ≠ 0) (hle : val H.det ≤ 1)
    (hEq : H = congrAct3 I T H') : val T.det = 0 ∧ val H'.det = val H.det := by
  have hv := val_det_congrAct3 hI hval (hEq ▸ hdet)
  rw [← hEq] at hv
  omega
theorem isNormMaximalGram3_of_local_val_le_one {R : Type*} [CommRing R]
    {I : InvolutionRing R} (hI : IsInvolutiveRing I) {val : R → ℕ} (hval : IsPrimeDiscVal I val)
    (hunit : ∀ x : R, x ≠ 0 → val x = 0 → IsUnit x)
    {H : Matrix (Fin 3) (Fin 3) R} (hH : IsHermitian3 I H) (hdet : H.det ≠ 0)
    (hle : val H.det ≤ 1) : IsNormMaximalGram3 I H :=
  ⟨hH, fun T _ _ hEq ↦ hunit T.det
    (fun h0 ↦ hdet (by rw [hEq, det_congrAct3, h0, invNorm_zero, zero_mul]))
    (val_det_overlattice_zero_of_le_one hI hval hdet hle hEq).1⟩
/-- Ramified `(1 + i)`-adic valuation on `ℤ[i]` defined by `v_{1+i}(z) = ord₂(|N(z)|)`. -/
def gaussianVal1PlusI (z : GaussianInt) : ℕ := (z.norm.natAbs).factorization 2
private theorem gaussian_unit_norm_natAbs (u : GaussianIntˣ) : u.val.norm.natAbs = 1 := by
  have hm : u.val.norm.natAbs * (u⁻¹ : GaussianIntˣ).val.norm.natAbs = 1 := by
    rw [← Int.natAbs_mul, ← Zsqrtd.norm_mul, Units.mul_inv]
    rfl
  exact Nat.eq_one_of_mul_eq_one_right hm
theorem isPrimeDiscVal_gaussianVal1PlusI :
    IsPrimeDiscVal gaussianInvRing gaussianVal1PlusI ∧
      (gaussianVal1PlusI ⟨1, 1⟩ = 1 ∧ gaussianVal1PlusI 2 = 2) := by
  refine ⟨⟨fun x y hx hy ↦ ?_, fun u ↦ ?_, fun x ↦ ?_⟩,
    Nat.Prime.factorization_self Nat.prime_two, ?_⟩
  · have hnx : x.norm.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (GaussianInt.norm_eq_zero.not.mpr hx)
    have hny : y.norm.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (GaussianInt.norm_eq_zero.not.mpr hy)
    simp only [gaussianVal1PlusI, Zsqrtd.norm_mul, Int.natAbs_mul]
    rw [Nat.factorization_mul hnx hny, Finsupp.add_apply]
  · simp [gaussianVal1PlusI, gaussian_unit_norm_natAbs u]
  · have hc : (gaussianInvRing.conjHom x).norm = x.norm := by
      rw [gaussianInvRing_fields.1, starRingEnd_apply]
      simp [Zsqrtd.norm]
    simp [gaussianVal1PlusI, hc]
  · rw [gaussianVal1PlusI, show (2 : GaussianInt).norm.natAbs = 2 ^ 2 from rfl,
      Nat.factorization_pow_self Nat.prime_two]
/-- Bundled maximal rank-3 Hermitian lattice record storing `(gramForm, dualAdj, discExp)`. -/
structure MaximalLattice3 (R R₀ : Type*) [CommRing R] [CommRing R₀] where
  /-- Underlying `3 × 3` Hermitian Gram structure. -/
  gramForm : HermitianGram3 R R₀
  /-- Classical adjugate matrix representing the dual lattice Gram matrix scaled by `det H`. -/
  dualAdj : Matrix (Fin 3) (Fin 3) R
  /-- Prime discriminant valuation exponent `0 ≤ discExp ≤ 1` at a distinguished prime. -/
  discExp : ℕ
@[scoped ext] theorem maximalLattice3_ext {R R₀ : Type*} [CommRing R] [CommRing R₀]
    {L₁ L₂ : MaximalLattice3 R R₀} (hg : L₁.gramForm = L₂.gramForm)
    (hd : L₁.dualAdj = L₂.dualAdj) (he : L₁.discExp = L₂.discExp) : L₁ = L₂ :=
  match L₁, L₂ with | ⟨_, _, _⟩, ⟨_, _, _⟩ => by congr
/-- Coherence, Sylvester positivity, adjugate duality, and norm-maximality of `MaximalLattice3`. -/
def IsDualCoherentMax3 {R R₀ : Type*} [CommRing R] [CommRing R₀] [Preorder R₀]
    (ι : R₀ →+* R) (L : MaximalLattice3 R R₀) : Prop :=
  IsCoherentGram3 ι L.gramForm ∧ IsSylvesterPos3 L.gramForm ∧
    (L.dualAdj = L.gramForm.gram.adjugate ∧ L.discExp ≤ 1) ∧
    IsNormMaximalGram3 L.gramForm.inv L.gramForm.gram
/-- Ground `MaximalLattice3` realization 1: standard unimodular Gaussian lattice `I₃`. -/
def gaussianStdLat3 : MaximalLattice3 GaussianInt ℤ := ⟨gaussianStdGram3, 1, 0⟩
theorem gaussianStdLat3_fields : gaussianStdLat3.gramForm = gaussianStdGram3 ∧
    gaussianStdLat3.dualAdj = 1 ∧ gaussianStdLat3.discExp = 0 := ⟨rfl, rfl, rfl⟩
/-- Ground `MaximalLattice3` realization 2: skew unimodular Gaussian lattice. -/
def gaussianSkewLat3 : MaximalLattice3 GaussianInt ℤ :=
  ⟨gaussianSkewGram3, gaussianSkewMat3.adjugate, 0⟩
theorem gaussianSkewLat3_fields : gaussianSkewLat3.gramForm = gaussianSkewGram3 ∧
    gaussianSkewLat3.dualAdj = gaussianSkewMat3.adjugate ∧ gaussianSkewLat3.discExp = 0 :=
  ⟨rfl, rfl, rfl⟩
theorem isDualCoherentMax3_gaussianStdLat3 :
    IsDualCoherentMax3 (Int.castRingHom GaussianInt) gaussianStdLat3 :=
  ⟨sylvesterPos3_gaussianStdGram3.1, sylvesterPos3_gaussianStdGram3.2,
    ⟨Matrix.adjugate_one.symm, Nat.zero_le 1⟩,
    isNormMaximalGram3_of_isUnimodular (isHermitian3_one gaussianInvRing)
      (by simp [IsUnimodularGram3, gaussianStdLat3])⟩
theorem isDualCoherentMax3_gaussianSkewLat3 :
    IsDualCoherentMax3 (Int.castRingHom GaussianInt) gaussianSkewLat3 :=
  ⟨sylvesterPos3_gaussianSkewGram3.1, sylvesterPos3_gaussianSkewGram3.2.1,
    ⟨rfl, Nat.zero_le 1⟩,
    isNormMaximalGram3_of_isUnimodular sylvesterPos3_gaussianSkewGram3.1.2.1
      isUnimodularGram3_gaussianSkewMat3⟩

/-! ### Local Single-Isometry-Class Coherence at Split and Unramified Inert Places -/

/-- Split quadratic involution ring on `R₀ × R₀` with coordinate swap `(x, y) ↦ (y, x)`. -/
def swapInvRing (R₀ : Type*) [CommRing R₀] : InvolutionRing (R₀ × R₀) :=
  ⟨RingHom.prod (RingHom.snd R₀ R₀) (RingHom.fst R₀ R₀), (1, 0)⟩
/-- Ground `InvolutionRing` realization 3: split integer involution ring `ℤ × ℤ`. -/
def swapIntInvRing : InvolutionRing (ℤ × ℤ) := swapInvRing ℤ
theorem swapIntInvRing_fields :
    swapIntInvRing = swapInvRing ℤ ∧ swapIntInvRing.gen = ((1 : ℤ), (0 : ℤ)) := ⟨rfl, rfl⟩
theorem isInvolutiveRing_swapInvRing (R₀ : Type*) [CommRing R₀] :
    IsInvolutiveRing (swapInvRing R₀) := fun _ ↦ Prod.ext rfl rfl
theorem isNontrivialCM_swapIntInvRing : IsNontrivialCM swapIntInvRing :=
  ⟨isInvolutiveRing_swapInvRing ℤ, fun h ↦ absurd (congrArg Prod.fst h : (0 : ℤ) = 1) (by decide)⟩
/-- Pair two `3 × 3` matrices over `R₀` into a `3 × 3` matrix over `R₀ × R₀`. -/
def splitPairMat3 {R₀ : Type*} (A B : Matrix (Fin 3) (Fin 3) R₀) :
    Matrix (Fin 3) (Fin 3) (R₀ × R₀) := fun i j ↦ (A i j, B i j)
/-- Canonical split Hermitian `3 × 3` matrix `(A, Aᵀ)` attached to `A ∈ M₃(R₀)`. -/
def splitHermMat3 {R₀ : Type*} (A : Matrix (Fin 3) (Fin 3) R₀) :
    Matrix (Fin 3) (Fin 3) (R₀ × R₀) := splitPairMat3 A Aᵀ
@[scoped simp] theorem conjTrans3_splitPairMat3 {R₀ : Type*} [CommRing R₀]
    (A B : Matrix (Fin 3) (Fin 3) R₀) :
    conjTrans3 (swapInvRing R₀) (splitPairMat3 A B) = splitPairMat3 Bᵀ Aᵀ :=
  Matrix.ext fun _ _ ↦ rfl
theorem isHermitian3_splitPairMat3_iff {R₀ : Type*} [CommRing R₀]
    {A B : Matrix (Fin 3) (Fin 3) R₀} :
    IsHermitian3 (swapInvRing R₀) (splitPairMat3 A B) ↔ B = Aᵀ := by
  unfold IsHermitian3
  rw [conjTrans3_splitPairMat3]
  exact ⟨fun h ↦ Matrix.ext fun i j ↦ (congrArg Prod.snd (congrFun (congrFun h i) j)).symm,
    fun h ↦ by rw [h, Matrix.transpose_transpose]⟩
@[scoped simp] theorem splitPairMat3_one {R₀ : Type*} [CommRing R₀] :
    splitPairMat3 (1 : Matrix (Fin 3) (Fin 3) R₀) 1 = 1 :=
  Matrix.ext fun i j ↦ by
    by_cases h : i = j
    exacts [h ▸ by simp [splitPairMat3], by simp [splitPairMat3, Matrix.one_apply_ne h]]
@[scoped simp] theorem splitPairMat3_mul {R₀ : Type*} [CommRing R₀]
    (A₁ B₁ A₂ B₂ : Matrix (Fin 3) (Fin 3) R₀) :
    splitPairMat3 A₁ B₁ * splitPairMat3 A₂ B₂ = splitPairMat3 (A₁ * A₂) (B₁ * B₂) :=
  Matrix.ext fun _ _ ↦ Prod.ext (by simp [splitPairMat3, Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [splitPairMat3, Matrix.mul_apply, Fin.sum_univ_three])
theorem congrAct3_splitPairMat3 {R₀ : Type*} [CommRing R₀]
    (g₁ g₂ H₁ H₂ : Matrix (Fin 3) (Fin 3) R₀) :
    congrAct3 (swapInvRing R₀) (splitPairMat3 g₁ g₂) (splitPairMat3 H₁ H₂) =
      splitPairMat3 (g₂ᵀ * H₁ * g₁) (g₁ᵀ * H₂ * g₂) := by
  rw [congrAct3_def, conjTrans3_splitPairMat3, splitPairMat3_mul, splitPairMat3_mul]
/-- Pair two elements of `GL₃(R₀)` into an element of `GL₃(R₀ × R₀)`. -/
def splitPairGL3 {R₀ : Type*} [CommRing R₀] (g₁ g₂ : Matrix.GeneralLinearGroup (Fin 3) R₀) :
    Matrix.GeneralLinearGroup (Fin 3) (R₀ × R₀) :=
  ⟨splitPairMat3 g₁.val g₂.val,
    splitPairMat3 (g₁⁻¹ : Matrix.GeneralLinearGroup (Fin 3) R₀).val
      (g₂⁻¹ : Matrix.GeneralLinearGroup (Fin 3) R₀).val,
    by rw [splitPairMat3_mul, Units.mul_inv, Units.mul_inv, splitPairMat3_one],
    by rw [splitPairMat3_mul, Units.inv_mul, Units.inv_mul, splitPairMat3_one]⟩
@[scoped simp] theorem val_splitPairGL3 {R₀ : Type*} [CommRing R₀]
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin 3) R₀) :
    (splitPairGL3 g₁ g₂).val = splitPairMat3 g₁.val g₂.val := rfl
theorem split_hermitian_congruent_one {R₀ : Type*} [CommRing R₀]
    (A : Matrix.GeneralLinearGroup (Fin 3) R₀) :
    congrAct3 (swapInvRing R₀) (splitPairGL3 A⁻¹ 1).val (splitHermMat3 A.val) = 1 := by
  have htr : (A⁻¹ : Matrix.GeneralLinearGroup (Fin 3) R₀).valᵀ * A.valᵀ = 1 := by
    rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  unfold splitHermMat3
  rw [val_splitPairGL3, Units.val_one, congrAct3_splitPairMat3, Matrix.transpose_one,
    Matrix.one_mul, Units.mul_inv, Matrix.mul_one, htr, splitPairMat3_one]
theorem split_invertible_unique_class {R₀ : Type*} [CommRing R₀]
    {H₁ H₂ : Matrix (Fin 3) (Fin 3) (R₀ × R₀)}
    (hH₁ : IsHermitian3 (swapInvRing R₀) H₁) (hu₁ : IsUnit H₁)
    (hH₂ : IsHermitian3 (swapInvRing R₀) H₂) (hu₂ : IsUnit H₂) :
    ∃ g : Matrix.GeneralLinearGroup (Fin 3) (R₀ × R₀),
      congrAct3 (swapInvRing R₀) g.val H₁ = H₂ := by
  rcases hu₁ with ⟨u₁, rfl⟩
  rcases hu₂ with ⟨u₂, rfl⟩
  let A₁ := Matrix.GeneralLinearGroup.map (RingHom.fst R₀ R₀) u₁
  let A₂ := Matrix.GeneralLinearGroup.map (RingHom.fst R₀ R₀) u₂
  have hpair₁ : u₁.val = splitHermMat3 A₁.val := Matrix.ext fun i j ↦
    Prod.ext rfl (congrArg Prod.snd (congrFun (congrFun hH₁ i) j)).symm
  have hpair₂ : u₂.val = splitHermMat3 A₂.val := Matrix.ext fun i j ↦
    Prod.ext rfl (congrArg Prod.snd (congrFun (congrFun hH₂ i) j)).symm
  refine ⟨splitPairGL3 A₁⁻¹ 1 * (splitPairGL3 A₂⁻¹ 1)⁻¹, ?_⟩
  rw [Units.val_mul, congrAct3_mul, hpair₁, split_hermitian_congruent_one, hpair₂,
    ← split_hermitian_congruent_one A₂, congrAct3_gl_inv_cancel]
/-- Contragredient automorphism `g ↦ (gᵀ)⁻¹` on `GL₃(R₀)`. -/
def transposeInvGL3 {R₀ : Type*} [CommRing R₀]
    (g : Matrix.GeneralLinearGroup (Fin 3) R₀) : Matrix.GeneralLinearGroup (Fin 3) R₀ :=
  ⟨(g⁻¹ : Matrix.GeneralLinearGroup (Fin 3) R₀).valᵀ, g.valᵀ,
    by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩
theorem val_transposeInvGL3 {R₀ : Type*} [CommRing R₀]
    (g : Matrix.GeneralLinearGroup (Fin 3) R₀) :
    (transposeInvGL3 g).val = (g⁻¹ : Matrix.GeneralLinearGroup (Fin 3) R₀).valᵀ := rfl
/-- Subgroup of `GL₃(R₀) × GL₃(R₀)` stabilizing `(I₃, I₃)` under split Hermitian congruence. -/
def splitProdStabSubgroup (R₀ : Type*) [CommRing R₀] :
    Subgroup (Matrix.GeneralLinearGroup (Fin 3) R₀ × Matrix.GeneralLinearGroup (Fin 3) R₀) where
  carrier := {p | p.2.valᵀ * p.1.val = 1 ∧ p.1.valᵀ * p.2.val = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := ⟨by
      have h : (a.2 * b.2).valᵀ * (a.1 * b.1).val = b.2.valᵀ * (a.2.valᵀ * a.1.val) * b.1.val := by
        simp only [Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [Prod.snd_mul, Prod.fst_mul, h, ha.1, Matrix.mul_one, hb.1],
    by
      have h : (a.1 * b.1).valᵀ * (a.2 * b.2).val = b.1.valᵀ * (a.1.valᵀ * a.2.val) * b.2.val := by
        simp only [Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [Prod.fst_mul, Prod.snd_mul, h, ha.2, Matrix.mul_one, hb.2]⟩
  inv_mem' {p} hp := by
    have h2 : p.2 = transposeInvGL3 p.1 := Units.ext <| by
      have hm := congrArg (· * (p.1⁻¹ : Matrix.GeneralLinearGroup (Fin 3) R₀).val) hp.1
      rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one, Matrix.one_mul] at hm
      exact Matrix.transpose_inj.mp (hm.trans (Matrix.transpose_transpose _))
    have hi : ((transposeInvGL3 p.1)⁻¹ : Matrix.GeneralLinearGroup (Fin 3) R₀).val =
      p.1.valᵀ := rfl
    exact ⟨by rw [Prod.fst_inv, Prod.snd_inv, h2, hi, Matrix.transpose_transpose, Units.mul_inv],
      by rw [Prod.fst_inv, Prod.snd_inv, h2, hi, ← Matrix.transpose_mul, Units.mul_inv,
        Matrix.transpose_one]⟩
/-- Canonical `MulEquiv` `GL₃(R₀) ≃* splitProdStabSubgroup R₀` via `g ↦ (g, (gᵀ)⁻¹)`. -/
def splitProdStabMulEquiv (R₀ : Type*) [CommRing R₀] :
    Matrix.GeneralLinearGroup (Fin 3) R₀ ≃* splitProdStabSubgroup R₀ where
  toFun g := ⟨(g, transposeInvGL3 g),
    by rw [val_transposeInvGL3, Matrix.transpose_transpose, Units.inv_mul],
    by rw [val_transposeInvGL3, ← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩
  invFun p := p.1.1
  left_inv _ := rfl
  right_inv p := Subtype.ext <| Prod.ext rfl <| Units.ext <| by
    have hm := congrArg (· * (p.1.1⁻¹ : Matrix.GeneralLinearGroup (Fin 3) R₀).val) p.2.1
    rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one, Matrix.one_mul] at hm
    exact (Matrix.transpose_inj.mp (hm.trans (Matrix.transpose_transpose _))).symm
  map_mul' _ _ := Subtype.ext <| Prod.ext rfl <| Units.ext <| by
    simp only [Subgroup.coe_mul, Prod.snd_mul, Units.val_mul, val_transposeInvGL3, mul_inv_rev,
      Matrix.transpose_mul]
theorem splitStabMulEquiv_formulas {R₀ : Type*} [CommRing R₀]
    (g : Matrix.GeneralLinearGroup (Fin 3) R₀) :
    (splitProdStabMulEquiv R₀ g).1 = (g, transposeInvGL3 g) ∧
      splitPairGL3 g (transposeInvGL3 g) ∈ unitaryStab3 (swapInvRing R₀) 1 ∧
      (g, transposeInvGL3 g) ∈ splitProdStabSubgroup R₀ := by
  have hp : (transposeInvGL3 g).valᵀ * g.val = 1 ∧ g.valᵀ * (transposeInvGL3 g).val = 1 :=
    (splitProdStabMulEquiv R₀ g).2
  refine ⟨rfl, ?_, hp⟩
  rw [mem_unitaryStab3_iff, val_splitPairGL3, ← splitPairMat3_one, congrAct3_splitPairMat3,
    Matrix.mul_one, Matrix.mul_one, hp.1, hp.2]
/-- Surjectivity of the unit norm `N : Rˣ → R₀ˣ` along `ι : R₀ →+* R`. -/
def HasSurjectiveUnitNorm {R R₀ : Type*} [CommRing R] [CommRing R₀]
    (I : InvolutionRing R) (ι : R₀ →+* R) : Prop := ∀ u : R₀ˣ, ∃ α : Rˣ, invNorm I α.val = ι u.val
theorem diag3_mul_inv {R : Type*} [CommRing R] (α₀ α₁ α₂ : Rˣ) :
    Matrix.diagonal ![α₀.val, α₁.val, α₂.val] *
      Matrix.diagonal ![(α₀⁻¹ : Rˣ).val, (α₁⁻¹ : Rˣ).val, (α₂⁻¹ : Rˣ).val] = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  refine Matrix.ext fun i j ↦ ?_
  by_cases h : i = j
  · subst h
    rcases fin3_cases i with rfl | rfl | rfl
    all_goals simp
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
/-- Diagonal matrix `diag(α₀, α₁, α₂)` bundled in `GL₃(R)` for units `α₀, α₁, α₂ : Rˣ`. -/
def diagUnitGL3 {R : Type*} [CommRing R] (α₀ α₁ α₂ : Rˣ) : Matrix.GeneralLinearGroup (Fin 3) R :=
  ⟨Matrix.diagonal ![α₀.val, α₁.val, α₂.val],
    Matrix.diagonal ![(α₀⁻¹ : Rˣ).val, (α₁⁻¹ : Rˣ).val, (α₂⁻¹ : Rˣ).val],
    diag3_mul_inv α₀ α₁ α₂, by simpa using diag3_mul_inv α₀⁻¹ α₁⁻¹ α₂⁻¹⟩
@[scoped simp] theorem val_diagUnitGL3 {R : Type*} [CommRing R] (α₀ α₁ α₂ : Rˣ) :
    (diagUnitGL3 α₀ α₁ α₂).val = Matrix.diagonal ![α₀.val, α₁.val, α₂.val] := rfl
private theorem congrAct3_diagUnit_inv {R R₀ : Type*} [CommRing R] [CommRing R₀]
    {I : InvolutionRing R} {ι : R₀ →+* R} {u₀ u₁ u₂ : R₀ˣ} {α₀ α₁ α₂ : Rˣ}
    (h₀ : invNorm I α₀.val = ι u₀.val) (h₁ : invNorm I α₁.val = ι u₁.val)
    (h₂ : invNorm I α₂.val = ι u₂.val) :
    congrAct3 I (diagUnitGL3 α₀⁻¹ α₁⁻¹ α₂⁻¹).val
      (Matrix.diagonal ![ι u₀.val, ι u₁.val, ι u₂.val]) = 1 := by
  have hc : ∀ {u : R₀ˣ} {α : Rˣ}, invNorm I α.val = ι u.val →
      I.conjHom (α⁻¹ : Rˣ).val * ι u.val * (α⁻¹ : Rˣ).val = 1 := fun {u α} hα ↦ by
    rw [← hα, invNorm_def]
    calc I.conjHom (α⁻¹ : Rˣ).val * (α.val * I.conjHom α.val) * (α⁻¹ : Rˣ).val
        = ((α⁻¹ : Rˣ).val * α.val) * I.conjHom ((α⁻¹ : Rˣ).val * α.val) := by
          rw [map_mul]
          ring
      _ = 1 := by simp
  have htr : conjTrans3 I (Matrix.diagonal ![(α₀⁻¹ : Rˣ).val, (α₁⁻¹ : Rˣ).val, (α₂⁻¹ : Rˣ).val]) =
      Matrix.diagonal ![I.conjHom (α₀⁻¹ : Rˣ).val, I.conjHom (α₁⁻¹ : Rˣ).val,
        I.conjHom (α₂⁻¹ : Rˣ).val] := Matrix.ext fun i j ↦ by
    by_cases hij : j = i
    · subst hij
      rcases fin3_cases j with rfl | rfl | rfl
      all_goals simp
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
  rw [congrAct3_def, val_diagUnitGL3, htr, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  refine Matrix.ext fun i j ↦ ?_
  by_cases h : i = j
  · subst h
    rcases fin3_cases i with rfl | rfl | rfl
    exacts [by simpa using hc h₀, by simpa using hc h₁, by simpa using hc h₂]
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
theorem unramified_det_unit_absorbed {R R₀ : Type*} [CommRing R] [CommRing R₀]
    {I : InvolutionRing R} {ι : R₀ →+* R} {u : R₀ˣ} {α : Rˣ}
    (hnorm : invNorm I α.val = ι u.val) :
    congrAct3 I (diagUnitGL3 α⁻¹ 1 1).val (Matrix.diagonal ![ι u.val, 1, 1]) = 1 := by
  have h1 : invNorm I (1 : Rˣ).val = ι (1 : R₀ˣ).val := by simp
  simpa using congrAct3_diagUnit_inv hnorm h1 h1
/-- Orthogonalizability of a unimodular rank-3 Hermitian matrix over `(R, R₀)`. -/
def IsOrthUnimodular3 {R R₀ : Type*} [CommRing R] [CommRing R₀]
    (I : InvolutionRing R) (ι : R₀ →+* R) (H : Matrix (Fin 3) (Fin 3) R) : Prop :=
  ∃ (g₀ : Matrix.GeneralLinearGroup (Fin 3) R) (u₀ u₁ u₂ : R₀ˣ),
    congrAct3 I g₀.val H = Matrix.diagonal ![ι u₀.val, ι u₁.val, ι u₂.val]
theorem unramified_orthUnimodular_congruent_one {R R₀ : Type*} [CommRing R] [CommRing R₀]
    {I : InvolutionRing R} {ι : R₀ →+* R} (hsurj : HasSurjectiveUnitNorm I ι)
    {H : Matrix (Fin 3) (Fin 3) R} (horth : IsOrthUnimodular3 I ι H) :
    ∃ g : Matrix.GeneralLinearGroup (Fin 3) R, congrAct3 I g.val H = 1 := by
  rcases horth with ⟨g₀, u₀, u₁, u₂, hg₀⟩
  obtain ⟨α₀, hα₀⟩ := hsurj u₀
  obtain ⟨α₁, hα₁⟩ := hsurj u₁
  obtain ⟨α₂, hα₂⟩ := hsurj u₂
  refine ⟨g₀ * diagUnitGL3 α₀⁻¹ α₁⁻¹ α₂⁻¹, ?_⟩
  rw [Units.val_mul, congrAct3_mul, hg₀, congrAct3_diagUnit_inv hα₀ hα₁ hα₂]
/-- Ground `InvolutionRing` realization 4: Frobenius conjugation on `𝔽₉ = 𝔽₃[j]/(j² + 1)`. -/
def f9InvRing : InvolutionRing (QuadraticAlgebra (ZMod 3) (-1) 0) :=
  ⟨starRingEnd (QuadraticAlgebra (ZMod 3) (-1) 0), ⟨0, 1⟩⟩
theorem f9InvRing_fields :
    f9InvRing.conjHom = starRingEnd (QuadraticAlgebra (ZMod 3) (-1) 0) ∧
      f9InvRing.gen = ⟨0, 1⟩ := ⟨rfl, rfl⟩
theorem isNontrivialCM_f9InvRing : IsNontrivialCM f9InvRing :=
  ⟨fun x ↦ star_star x, fun h ↦ absurd (congrArg QuadraticAlgebra.im h : (-1 : ZMod 3) = 1)
    (by decide)⟩
theorem hasSurjectiveUnitNorm_f9InvRing :
    HasSurjectiveUnitNorm f9InvRing (algebraMap (ZMod 3) (QuadraticAlgebra (ZMod 3) (-1) 0)) ∧
      IsOrthUnimodular3 f9InvRing (algebraMap (ZMod 3) (QuadraticAlgebra (ZMod 3) (-1) 0))
        (Matrix.diagonal ![algebraMap (ZMod 3) _ 2, 1, 1]) ∧
      (∃ g : Matrix.GeneralLinearGroup (Fin 3) (QuadraticAlgebra (ZMod 3) (-1) 0),
        congrAct3 f9InvRing g.val (Matrix.diagonal ![algebraMap (ZMod 3) _ 2, 1, 1]) = 1) := by
  let α2 : (QuadraticAlgebra (ZMod 3) (-1) 0)ˣ := ⟨⟨1, 1⟩, ⟨2, 1⟩, by decide, by decide⟩
  let u2 : (ZMod 3)ˣ := ⟨2, 2, by decide, by decide⟩
  have hα2 : invNorm f9InvRing (⟨1, 1⟩ : QuadraticAlgebra (ZMod 3) (-1) 0) =
      algebraMap (ZMod 3) _ 2 := by decide
  have hall : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have hsurj : HasSurjectiveUnitNorm f9InvRing
      (algebraMap (ZMod 3) (QuadraticAlgebra (ZMod 3) (-1) 0)) := fun u ↦ by
    rcases hall u.val with hu0 | hu1 | hu2
    exacts [absurd (hu0 ▸ Units.mul_inv u : (0 : ZMod 3) * (u⁻¹ : (ZMod 3)ˣ).val = 1) (by simp),
      ⟨1, by rw [Units.val_one, invNorm_one, hu1, map_one]⟩, ⟨α2, hu2 ▸ hα2⟩]
  have horth : IsOrthUnimodular3 f9InvRing
      (algebraMap (ZMod 3) (QuadraticAlgebra (ZMod 3) (-1) 0))
      (Matrix.diagonal ![algebraMap (ZMod 3) _ 2, 1, 1]) :=
    ⟨1, u2, 1, 1, by rw [Units.val_one, congrAct3_one, Units.val_one, map_one]⟩
  exact ⟨hsurj, horth, unramified_orthUnimodular_congruent_one hsurj horth⟩

/-! ### Compact Archimedean Stabilizer, Gaussian Order `384`, and Sharpness Theorems -/

private theorem pos_real_sqrt_complex {z : ℂ} (hz : complexInvRing.conjHom z = z) (hp : 0 < z.re) :
    ∃ s : ℂ, s ≠ 0 ∧ (starRingEnd ℂ) s = s ∧ s * s = z :=
  ⟨(Real.sqrt z.re : ℂ), Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne',
    Complex.conj_ofReal _, by rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp.le,
      complex_re_eq_of_conj hz]⟩
theorem exists_gl3_congrAct_complex_eq_one {H : Matrix (Fin 3) (Fin 3) ℂ} (hpos : H.PosDef) :
    ∃ C : Matrix.GeneralLinearGroup (Fin 3) ℂ, congrAct3 complexInvRing C.val H = 1 := by
  have hH : H.IsHermitian := hpos.isHermitian
  have hH3 : IsHermitian3 complexInvRing H := (conjTrans3_complexInvRing H).trans hH
  obtain ⟨hd1, hd2, hd3⟩ := (posDef_complex_iff_sylvester_minors hH).mp hpos
  obtain ⟨r1, hr1_ne, hr1_c, hr1_sq⟩ :=
    pos_real_sqrt_complex (conjHom_diag_of_isHermitian3 hH3 0) hd1
  obtain ⟨r2, hr2_ne, hr2_c, hr2_sq⟩ := pos_real_sqrt_complex (by
    rw [map_sub, map_mul, conjHom_diag_of_isHermitian3 hH3 0,
      conjHom_diag_of_isHermitian3 hH3 1, conjHom_invNorm isNontrivialCM_complexInvRing.1]) hd2
  have hr2_sq' : r2 * r2 = sylvesterMinor2 complexInvRing H := hr2_sq
  obtain ⟨r3, hr3_ne, hr3_c, hr3_sq⟩ := pos_real_sqrt_complex (conjHom_det_of_isHermitian3 hH3) hd3
  let s2 : ℂ := r2 / r1
  let s3 : ℂ := r3 / r2
  have hs2_ne : s2 ≠ 0 := div_ne_zero hr2_ne hr1_ne
  have hs3_ne : s3 ≠ 0 := div_ne_zero hr3_ne hr2_ne
  have hs2_c : (starRingEnd ℂ) s2 = s2 := by simp [s2, hr1_c, hr2_c]
  have hs3_c : (starRingEnd ℂ) s3 = s3 := by simp [s3, hr2_c, hr3_c]
  have h00_ne : H 0 0 ≠ 0 := hr1_sq ▸ mul_ne_zero hr1_ne hr1_ne
  have hs2_mul : s2 * s2 * H 0 0 = sylvesterMinor2 complexInvRing H := by
    rw [← hr1_sq, ← hr2_sq']
    dsimp only [s2]
    field_simp [hr1_ne]
  have hs3_mul : s3 * s3 * sylvesterMinor2 complexInvRing H = sylvesterMinor3 H := by
    rw [← hr2_sq', show sylvesterMinor3 H = r3 * r3 from hr3_sq.symm]
    dsimp only [s3]
    field_simp [hr2_ne]
  have h00_c : (starRingEnd ℂ) (H 0 0) = H 0 0 := congrFun (congrFun hH 0) 0
  have h01 : (starRingEnd ℂ) (H 0 1) = H 1 0 := congrFun (congrFun hH 1) 0
  have h02 : (starRingEnd ℂ) (H 0 2) = H 2 0 := congrFun (congrFun hH 2) 0
  have h12 : (starRingEnd ℂ) (H 1 2) = H 2 1 := congrFun (congrFun hH 2) 1
  let Rmat : Matrix (Fin 3) (Fin 3) ℂ :=
    mat3 r1 (H 0 1 / r1) (H 0 2 / r1) 0 s2 (sylvesterBeta H / ((H 0 0) * s2)) 0 0 s3
  have hd : Rmat.det = r1 * s2 * s3 := by
    simp only [Rmat, mat3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have huR : IsUnit Rmat := (Matrix.isUnit_iff_isUnit_det Rmat).mpr
    (isUnit_iff_ne_zero.mpr (hd ▸ mul_ne_zero (mul_ne_zero hr1_ne hs2_ne) hs3_ne))
  have hchol : congrAct3 complexInvRing Rmat 1 = H := by
    rw [congrAct3_def, conjTrans3_complexInvRing, Matrix.mul_one]
    have hsylv := sylvester_det_identity3 hH3
    have hnb : (starRingEnd ℂ) (sylvesterBeta H) * sylvesterBeta H =
        invNorm complexInvRing (sylvesterBeta H) := mul_comm _ _
    have hn01 : (H 1 0) * H 0 1 = invNorm complexInvRing (H 0 1) := h01 ▸ mul_comm _ _
    have hn02 : (H 2 0) * H 0 2 = invNorm complexInvRing (H 0 2) := h02 ▸ mul_comm _ _
    have h11 : (Rmatᴴ * Rmat) 1 1 = H 1 1 := by
      simp only [Rmat, mat3, Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Complex.star_def, map_div₀, map_zero, hr1_c, hs2_c,
        h01, mul_zero, add_zero]
      rw [div_mul_div_comm, hr1_sq, hn01]
      unfold sylvesterMinor2 at hs2_mul
      field_simp [h00_ne]
      linear_combination hs2_mul
    have h12_ent : (Rmatᴴ * Rmat) 1 2 = H 1 2 := by
      simp only [Rmat, mat3, Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Complex.star_def, map_div₀, map_zero, hr1_c, hs2_c,
        h01, zero_mul, add_zero]
      rw [div_mul_div_comm, hr1_sq]
      unfold sylvesterBeta
      field_simp [h00_ne, hs2_ne]
      ring
    have h21_ent : (Rmatᴴ * Rmat) 2 1 = H 2 1 := by
      have h := congrArg (starRingEnd ℂ) h12_ent
      rwa [← Complex.star_def, ← Matrix.conjTranspose_apply, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Complex.star_def, h12] at h
    have h22_ent : (Rmatᴴ * Rmat) 2 2 = H 2 2 := by
      simp only [Rmat, mat3, Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Complex.star_def, map_div₀, map_mul, hr1_c, hs2_c,
        hs3_c, h00_c, h02]
      change sylvesterMinor2 complexInvRing H *
          ((H 0 0) * H 2 2 - invNorm complexInvRing (H 0 2)) -
          invNorm complexInvRing (sylvesterBeta H) = (H 0 0) * sylvesterMinor3 H at hsylv
      field_simp [hr1_ne, hs2_ne, h00_ne]
      linear_combination (-H 2 0) * H 0 2 * (H 0 0) * s2 * s2 * hr1_sq +
        r1 * r1 * ((H 2 0) * H 0 2 + (H 0 0) * s3 * s3 - (H 0 0) * H 2 2) * hs2_mul +
        r1 * r1 * (H 0 0) * hs3_mul + r1 * r1 * sylvesterMinor2 complexInvRing H * hn02 +
        r1 * r1 * hnb - r1 * r1 * hsylv
    exact mat3_ext
      (by simp [Rmat, mat3, Matrix.mul_apply, Fin.sum_univ_three, hr1_c, hr1_sq])
      (by simp [Rmat, mat3, Matrix.mul_apply, Fin.sum_univ_three, hr1_c, mul_div_cancel₀ _ hr1_ne])
      (by simp [Rmat, mat3, Matrix.mul_apply, Fin.sum_univ_three, hr1_c, mul_div_cancel₀ _ hr1_ne])
      (by simp [Rmat, mat3, Matrix.mul_apply, Fin.sum_univ_three, hr1_c, h01,
        div_mul_cancel₀ _ hr1_ne]) h11 h12_ent
      (by simp [Rmat, mat3, Matrix.mul_apply, Fin.sum_univ_three, hr1_c, h02,
        div_mul_cancel₀ _ hr1_ne]) h21_ent h22_ent
  exact ⟨huR.unit⁻¹, hchol ▸ congrAct3_gl_inv_cancel complexInvRing huR.unit 1⟩
/-- Product Archimedean involution ring `ℂ^ι` over any index type `ι` of real places of `F⁺`. -/
noncomputable def archInvRing (ι : Type*) : InvolutionRing (ι → ℂ) :=
  ⟨RingHom.pi fun v ↦ (starRingEnd ℂ).comp (Pi.evalRingHom (fun _ : ι ↦ ℂ) v), fun _ ↦ Complex.I⟩
theorem isInvolutiveRing_archInvRing (ι : Type*) : IsInvolutiveRing (archInvRing ι) :=
  fun f ↦ funext fun v ↦ star_star (f v)
/-- Coordinate evaluation `M₃(ℂ^ι) → M₃(ℂ)` at a place `v : ι`. -/
def archSliceMat3 {ι : Type*} (M : Matrix (Fin 3) (Fin 3) (ι → ℂ)) (v : ι) :
    Matrix (Fin 3) (Fin 3) ℂ := fun i j ↦ M i j v
@[scoped simp] theorem archSliceMat3_one {ι : Type*} (v : ι) :
    archSliceMat3 (1 : Matrix (Fin 3) (Fin 3) (ι → ℂ)) v = 1 :=
  Matrix.ext fun i j ↦ by
    by_cases h : i = j
    exacts [h ▸ by simp [archSliceMat3], by simp [archSliceMat3, Matrix.one_apply_ne h]]
@[scoped simp] theorem archSliceMat3_mul {ι : Type*} (A B : Matrix (Fin 3) (Fin 3) (ι → ℂ))
    (v : ι) : archSliceMat3 (A * B) v = archSliceMat3 A v * archSliceMat3 B v :=
  Matrix.ext fun _ _ ↦ by simp [archSliceMat3, Matrix.mul_apply, Fin.sum_univ_three]
@[scoped simp] theorem archSliceMat3_conjTrans3 {ι : Type*}
    (A : Matrix (Fin 3) (Fin 3) (ι → ℂ)) (v : ι) :
    archSliceMat3 (conjTrans3 (archInvRing ι) A) v = star (archSliceMat3 A v) :=
  Matrix.ext fun _ _ ↦ rfl
/-- Reassemble a family of `U(3)` matrices `(ι → unitaryGroup (Fin 3) ℂ)` into `GL₃(ℂ^ι)`. -/
def archUnitaryToGL3 {ι : Type*} (u : ι → Matrix.unitaryGroup (Fin 3) ℂ) :
    Matrix.GeneralLinearGroup (Fin 3) (ι → ℂ) :=
  ⟨fun i j v ↦ (u v).1 i j, fun i j v ↦ (star (u v).1) i j,
    Matrix.ext fun i j ↦ funext fun v ↦ (congrFun (congrFun (u v).2.2 i) j).trans
      (congrFun (congrFun (archSliceMat3_one v) i) j).symm,
    Matrix.ext fun i j ↦ funext fun v ↦ (congrFun (congrFun (u v).2.1 i) j).trans
      (congrFun (congrFun (archSliceMat3_one v) i) j).symm⟩
theorem archSlice_mem_unitaryGroup3 {ι : Type*}
    {H : Matrix (Fin 3) (Fin 3) (ι → ℂ)} {C : Matrix.GeneralLinearGroup (Fin 3) (ι → ℂ)}
    (hC : congrAct3 (archInvRing ι) C.val H = 1) (g : unitaryStab3 (archInvRing ι) H) (v : ι) :
    archSliceMat3 (C⁻¹ * g.1 * C).val v ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hH_eq : H = congrAct3 (archInvRing ι)
      (C⁻¹ : Matrix.GeneralLinearGroup (Fin 3) (ι → ℂ)).val 1 := by
    rw [← hC, congrAct3_gl_inv_cancel]
  have h1 : congrAct3 (archInvRing ι) (C⁻¹ * g.1 * C).val 1 = 1 := by
    rw [Units.val_mul, Units.val_mul, congrAct3_mul, congrAct3_mul, ← hH_eq, g.2, hC]
  have hv := congrArg (fun M ↦ archSliceMat3 M v) h1
  rwa [congrAct3_def, Matrix.mul_one, archSliceMat3_mul, archSliceMat3_conjTrans3,
    archSliceMat3_one] at hv
/-- **Archimedean Unitary Group Isomorphism** `U(H) ≃* (ι → unitaryGroup (Fin 3) ℂ)`. -/
noncomputable def archUnitaryMulEquiv {ι : Type*}
    {H : Matrix (Fin 3) (Fin 3) (ι → ℂ)} {C : Matrix.GeneralLinearGroup (Fin 3) (ι → ℂ)}
    (hC : congrAct3 (archInvRing ι) C.val H = 1) :
    unitaryStab3 (archInvRing ι) H ≃* (ι → Matrix.unitaryGroup (Fin 3) ℂ) where
  toFun g := fun v ↦ ⟨archSliceMat3 (C⁻¹ * g.1 * C).val v, archSlice_mem_unitaryGroup3 hC g v⟩
  invFun u := ⟨C * archUnitaryToGL3 u * C⁻¹, by
    have hH_eq : H = congrAct3 (archInvRing ι)
        (C⁻¹ : Matrix.GeneralLinearGroup (Fin 3) (ι → ℂ)).val 1 := by
      rw [← hC, congrAct3_gl_inv_cancel]
    have hu1 : congrAct3 (archInvRing ι) (archUnitaryToGL3 u).val 1 = 1 := by
      rw [congrAct3_def, Matrix.mul_one]
      refine Matrix.ext fun i j ↦ funext fun v ↦ ?_
      have hs : archSliceMat3 (conjTrans3 (archInvRing ι) (archUnitaryToGL3 u).val *
          (archUnitaryToGL3 u).val) v = 1 :=
        (archSliceMat3_mul _ _ v).trans ((congrArg (· * _)
          (archSliceMat3_conjTrans3 _ v)).trans (u v).2.1)
      exact (congrFun (congrFun hs i) j).trans (congrFun (congrFun (archSliceMat3_one v) i) j).symm
    rw [mem_unitaryStab3_iff, Units.val_mul, Units.val_mul, congrAct3_mul, congrAct3_mul, hC,
      hu1, ← hH_eq]⟩
  left_inv g := Subtype.ext <| by
    dsimp only
    rw [show archUnitaryToGL3 (fun v ↦ ⟨archSliceMat3 (C⁻¹ * g.1 * C).val v,
      archSlice_mem_unitaryGroup3 hC g v⟩) = C⁻¹ * g.1 * C from
      Units.ext (Matrix.ext fun _ _ ↦ funext fun _ ↦ rfl)]
    group
  right_inv u := funext fun v ↦ Subtype.ext <| by
    dsimp only
    rw [show C⁻¹ * (C * archUnitaryToGL3 u * C⁻¹) * C = archUnitaryToGL3 u by group]
    exact Matrix.ext fun _ _ ↦ rfl
  map_mul' a b := funext fun v ↦ Subtype.ext <| by
    dsimp only
    change archSliceMat3 (C⁻¹ * (a.1 * b.1) * C).val v =
      archSliceMat3 (C⁻¹ * a.1 * C).val v * archSliceMat3 (C⁻¹ * b.1 * C).val v
    rw [show C⁻¹ * (a.1 * b.1) * C = (C⁻¹ * a.1 * C) * (C⁻¹ * b.1 * C) by group,
      Units.val_mul, archSliceMat3_mul]
theorem archUnitaryMulEquiv_formulas {ι : Type*}
    {H : Matrix (Fin 3) (Fin 3) (ι → ℂ)} {C : Matrix.GeneralLinearGroup (Fin 3) (ι → ℂ)}
    (hC : congrAct3 (archInvRing ι) C.val H = 1)
    (g : unitaryStab3 (archInvRing ι) H) (u : ι → Matrix.unitaryGroup (Fin 3) ℂ) (v : ι) :
    (archUnitaryMulEquiv hC g v).1 = archSliceMat3 (C⁻¹ * g.1 * C).val v ∧
      ((archUnitaryMulEquiv hC).symm u).1 = C * archUnitaryToGL3 u * C⁻¹ := ⟨rfl, rfl⟩
theorem unitaryGroup3_col_norm_sq_sum (U : Matrix.unitaryGroup (Fin 3) ℂ) (j : Fin 3) :
    ∑ i : Fin 3, ‖(U : Matrix (Fin 3) (Fin 3) ℂ) i j‖ ^ 2 = 1 := by
  have hj := congrArg Complex.re (congrFun (congrFun U.2.1 j) j)
  simp only [Matrix.one_apply_eq, Complex.one_re, Matrix.star_eq_conjTranspose, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.re_sum] at hj
  have hterm : ∀ i : Fin 3,
      (star ((U : Matrix (Fin 3) (Fin 3) ℂ) i j) * (U : Matrix (Fin 3) (Fin 3) ℂ) i j).re =
        ‖(U : Matrix (Fin 3) (Fin 3) ℂ) i j‖ ^ 2 := fun i ↦ by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  simpa only [hterm] using hj
theorem unitaryGroup3_entry_norm_le_one (U : Matrix.unitaryGroup (Fin 3) ℂ) (i j : Fin 3) :
    ‖(U : Matrix (Fin 3) (Fin 3) ℂ) i j‖ ^ 2 ≤ 1 ∧
      ‖(U : Matrix (Fin 3) (Fin 3) ℂ) i j‖ ≤ 1 := by
  have hsq : ‖(U : Matrix (Fin 3) (Fin 3) ℂ) i j‖ ^ 2 ≤ 1 :=
    unitaryGroup3_col_norm_sq_sum U j ▸ Finset.single_le_sum
      (f := fun k : Fin 3 ↦ ‖(U : Matrix (Fin 3) (Fin 3) ℂ) k j‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  exact ⟨hsq, by nlinarith [norm_nonneg ((U : Matrix (Fin 3) (Fin 3) ℂ) i j)]⟩
theorem unitaryGroup3_frobenius_norm_sq (U : Matrix.unitaryGroup (Fin 3) ℂ) :
    ∑ i : Fin 3, ∑ j : Fin 3, ‖(U : Matrix (Fin 3) (Fin 3) ℂ) i j‖ ^ 2 = 3 := by
  rw [Finset.sum_comm]
  simp only [unitaryGroup3_col_norm_sq_sum]
  norm_num
theorem archUnitary3_total_frobenius_sq {ι : Type*} [Fintype ι]
    (U : ι → Matrix.unitaryGroup (Fin 3) ℂ) :
    ∑ v : ι, ∑ i : Fin 3, ∑ j : Fin 3, ‖(U v : Matrix (Fin 3) (Fin 3) ℂ) i j‖ ^ 2 =
      3 * (Fintype.card ι : ℝ) := by
  simp only [unitaryGroup3_frobenius_norm_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring
theorem isCompact_unitaryGroup3 :
    IsCompact (Matrix.unitaryGroup (Fin 3) ℂ : Set (Matrix (Fin 3) (Fin 3) ℂ)) := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin 3 ↦
      Set.pi Set.univ fun _ : Fin 3 ↦ Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ ProperSpace.isCompact_closedBall (0 : ℂ) 1
  have hcont : Continuous (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ star M * M) := by
    have hij : ∀ a b : Fin 3, Continuous (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M a b) :=
      fun a b ↦ (continuous_apply b).comp (continuous_apply a)
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have ht : ∀ k : Fin 3, Continuous (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ star (M k i) * M k j) :=
      fun k ↦ ((hij k i).star).mul (hij k j)
    change Continuous (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ ∑ k : Fin 3, star (M k i) * M k j)
    simp only [Fin.sum_univ_three]
    exact ((ht 0).add (ht 1)).add (ht 2)
  have heq : (Matrix.unitaryGroup (Fin 3) ℂ : Set (Matrix (Fin 3) (Fin 3) ℂ)) =
      (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ star M * M) ⁻¹' {1} :=
    Set.ext fun _ ↦ Matrix.mem_unitaryGroup_iff'
  exact hbox.of_isClosed_subset (heq ▸ isClosed_singleton.preimage hcont) fun M hM i _ j _ ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using
      (unitaryGroup3_entry_norm_le_one ⟨M, hM⟩ i j).2
scoped instance instCompactSpaceUnitaryGroup3 : CompactSpace (Matrix.unitaryGroup (Fin 3) ℂ) :=
  isCompact_iff_compactSpace.mp isCompact_unitaryGroup3
theorem isCompact_univ_archUnitary3 {ι : Type*} :
    IsCompact (Set.univ : Set (ι → Matrix.unitaryGroup (Fin 3) ℂ)) := isCompact_univ
theorem finite_of_closed_discrete_archUnitary3 {ι : Type*}
    {S : Set (ι → Matrix.unitaryGroup (Fin 3) ℂ)} (hclosed : IsClosed S)
    (hdisc : DiscreteTopology S) : S.Finite :=
  hclosed.isCompact.finite (isDiscrete_iff_discreteTopology.mpr hdisc)
/-- Enumeration of the four units `{1, -1, i, -i}` of `GaussianInt`. -/
def gaussianUnit4 : Fin 4 → GaussianIntˣ
  | 0 => 1
  | 1 => -1
  | 2 => ⟨⟨0, 1⟩, ⟨0, -1⟩, Zsqrtd.ext rfl rfl, Zsqrtd.ext rfl rfl⟩
  | 3 => ⟨⟨0, -1⟩, ⟨0, 1⟩, Zsqrtd.ext rfl rfl, Zsqrtd.ext rfl rfl⟩
theorem gaussianUnit4_bijective : Function.Bijective gaussianUnit4 := by
  have hinj : ∀ a b : Fin 4, ((gaussianUnit4 a).val.re, (gaussianUnit4 a).val.im) =
      ((gaussianUnit4 b).val.re, (gaussianUnit4 b).val.im) → a = b := by decide
  refine ⟨fun a b hab ↦ hinj a b (by rw [hab]), fun u ↦ ?_⟩
  have hn : u.val.re * u.val.re + u.val.im * u.val.im = 1 := by
    have h1 : (u.val.norm.natAbs : ℤ) = 1 := by simp [gaussian_unit_norm_natAbs u]
    rw [GaussianInt.abs_natCast_norm] at h1
    change u.val.re * u.val.re - (-1) * u.val.im * u.val.im = 1 at h1
    linarith
  have hsq_re := mul_self_nonneg u.val.re
  have hsq_im := mul_self_nonneg u.val.im
  by_cases hre0 : u.val.re = 0
  · rw [hre0, zero_mul, zero_add] at hn
    rcases mul_self_eq_one_iff.mp hn with him1 | him1
    exacts [⟨2, Units.ext (Zsqrtd.ext hre0.symm him1.symm)⟩,
      ⟨3, Units.ext (Zsqrtd.ext hre0.symm him1.symm)⟩]
  · have hre_pos : 1 ≤ u.val.re * u.val.re :=
      Int.add_one_le_iff.mpr (lt_of_le_of_ne hsq_re (mul_ne_zero hre0 hre0).symm)
    have him0 : u.val.im = 0 := mul_self_eq_zero.mp (by linarith)
    rw [him0, zero_mul, add_zero] at hn
    rcases mul_self_eq_one_iff.mp hn with hre1 | hre1
    exacts [⟨0, Units.ext (Zsqrtd.ext hre1.symm him0.symm)⟩,
      ⟨1, Units.ext (Zsqrtd.ext hre1.symm him0.symm)⟩]
/-- Explicit equivalence `GaussianIntˣ ≃ Fin 4`. -/
noncomputable def gaussianUnitsEquivFin4 : GaussianIntˣ ≃ Fin 4 :=
  (Equiv.ofBijective gaussianUnit4 gaussianUnit4_bijective).symm
theorem natCard_gaussianUnits_and_unit4 :
    Nat.card GaussianIntˣ = 4 ∧ gaussianUnitsEquivFin4 (gaussianUnit4 0) = 0 ∧
      (gaussianUnit4 2).val = ⟨0, 1⟩ :=
  ⟨by rw [Nat.card_congr gaussianUnitsEquivFin4, Nat.card_fin],
    (Equiv.ofBijective gaussianUnit4 gaussianUnit4_bijective).symm_apply_apply 0, rfl⟩
/-- Signed/monomial `3 × 3` Gaussian unitary matrix attached to `(π, u)`. -/
def gaussianMonomialGL3 (π : Equiv.Perm (Fin 3)) (u : Fin 3 → GaussianIntˣ) :
    unitaryStab3 gaussianInvRing 1 :=
  ⟨⟨Matrix.of fun i j ↦ if i = π j then (u j).val else 0,
    Matrix.of fun i j ↦ if j = π i then ((u i)⁻¹ : GaussianIntˣ).val else 0,
    Matrix.ext fun i j ↦ by
      simp only [Matrix.mul_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single (π.symm i)]
      · by_cases hij : i = j
        exacts [hij ▸ by simp,
          by simp [Equiv.apply_symm_apply, Ne.symm hij, Matrix.one_apply_ne hij]]
      · exact fun k _ hk ↦ by simp [show i ≠ π k from fun h ↦ hk (by rw [h, π.symm_apply_apply])]
      · exact fun h ↦ absurd (Finset.mem_univ _) h,
    Matrix.ext fun i j ↦ by
      simp only [Matrix.mul_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single (π i)]
      · by_cases hij : i = j
        exacts [hij ▸ by simp,
          by simp [show π i ≠ π j from fun h ↦ hij (π.injective h), Matrix.one_apply_ne hij]]
      · exact fun k _ hk ↦ by simp [hk]
      · exact fun h ↦ absurd (Finset.mem_univ _) h⟩,
    by
      rw [mem_unitaryStab3_iff, congrAct3_def, Matrix.mul_one]
      refine Matrix.ext fun i j ↦ ?_
      simp only [Matrix.mul_apply, conjTrans3_apply, Matrix.of_apply]
      by_cases hij : i = j
      · subst hij
        rw [Finset.sum_eq_single (π i)]
        · simp only [↓reduceIte, Matrix.one_apply_eq]
          rw [mul_comm, ← invNorm_def, invNorm_gaussianInvRing_eq_norm]
          have hna := gaussian_unit_norm_natAbs (u i)
          have hnn := GaussianInt.norm_nonneg (u i).val
          rw [show (u i).val.norm = 1 by omega, Int.cast_one]
        · exact fun k _ hk ↦ by simp [hk]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      · rw [Matrix.one_apply_ne hij]
        exact Finset.sum_eq_zero fun k _ ↦ by
          by_cases hki : k = π i
          exacts [by simp [hki, hij], by simp [hki]]⟩
private theorem fin3_unit_norm_unique (v : Fin 3 → GaussianInt)
    (hsum : (v 0).norm + (v 1).norm + (v 2).norm = 1) :
    ∃ i : Fin 3, (v i).norm.natAbs = 1 ∧ ∀ k : Fin 3, k ≠ i → v k = 0 := by
  have hn : ∀ k : Fin 3, 0 ≤ (v k).norm := fun k ↦ GaussianInt.norm_nonneg (v k)
  have h0 := hn 0
  have h1 := hn 1
  have h2 := hn 2
  by_cases hz0 : (v 0).norm = 0
  · by_cases hz1 : (v 1).norm = 0
    · refine ⟨2, by omega, fun k hk ↦ GaussianInt.norm_eq_zero.mp ?_⟩
      rcases fin3_cases k with rfl | rfl | rfl
      exacts [hz0, hz1, absurd rfl hk]
    · refine ⟨1, by omega, fun k hk ↦ GaussianInt.norm_eq_zero.mp ?_⟩
      rcases fin3_cases k with rfl | rfl | rfl
      exacts [hz0, absurd rfl hk, by omega]
  · refine ⟨0, by omega, fun k hk ↦ GaussianInt.norm_eq_zero.mp ?_⟩
    rcases fin3_cases k with rfl | rfl | rfl
    exacts [absurd rfl hk, by omega, by omega]
theorem gaussianMonomialGL3_bijective :
    Function.Bijective
      (fun p : Equiv.Perm (Fin 3) × (Fin 3 → GaussianIntˣ) ↦ gaussianMonomialGL3 p.1 p.2) := by
  refine ⟨fun ⟨π₁, u₁⟩ ⟨π₂, u₂⟩ h ↦ ?_, fun g ↦ ?_⟩
  · have hmat : ∀ i j : Fin 3,
        (if i = π₁ j then (u₁ j).val else 0) = (if i = π₂ j then (u₂ j).val else 0) := fun i j ↦ by
      simpa [gaussianMonomialGL3] using
        congrFun (congrFun (congrArg (fun x : unitaryStab3 gaussianInvRing 1 ↦ x.1.val) h) i) j
    have hπ : π₁ = π₂ := Equiv.ext fun j ↦ by
      by_contra heq
      exact Units.ne_zero (u₁ j) (by simpa [heq] using hmat (π₁ j) j)
    subst hπ
    exact Prod.ext rfl (funext fun j ↦ Units.ext (by simpa using hmat (π₁ j) j))
  · have hstab : conjTrans3 gaussianInvRing g.1.val * g.1.val = 1 := by
      have hg : congrAct3 gaussianInvRing g.1.val 1 = 1 := g.2
      rwa [congrAct3_def, Matrix.mul_one] at hg
    have hcol : ∀ j : Fin 3, ∃ i : Fin 3,
        (g.1.val i j).norm.natAbs = 1 ∧ ∀ k : Fin 3, k ≠ i → g.1.val k j = 0 := fun j ↦ by
      have hdiag := congrArg Zsqrtd.re (congrFun (congrFun hstab j) j)
      have ht : ∀ k : Fin 3, (gaussianInvRing.conjHom (g.1.val k j) * g.1.val k j).re =
          (g.1.val k j).norm := fun k ↦ by
        rw [mul_comm, ← invNorm_def, invNorm_gaussianInvRing_eq_norm, Zsqrtd.re_intCast]
      simp only [Matrix.mul_apply, conjTrans3_apply, Fin.sum_univ_three, Zsqrtd.re_add, ht,
        Matrix.one_apply_eq, Zsqrtd.re_one] at hdiag
      exact fin3_unit_norm_unique (fun i ↦ g.1.val i j) hdiag
    let f : Fin 3 → Fin 3 := fun j ↦ (hcol j).choose
    have hf_spec := fun j ↦ (hcol j).choose_spec
    have hinj : Function.Injective f := fun j₁ j₂ hfj ↦ by
      by_contra hne
      have hoff := congrFun (congrFun hstab j₁) j₂
      rw [Matrix.one_apply_ne hne, Matrix.mul_apply, Finset.sum_eq_single (f j₁)] at hoff
      · rw [conjTrans3_apply, hfj] at hoff
        have hu1 : IsUnit (g.1.val (f j₂) j₁) := Zsqrtd.norm_eq_one_iff.mp (hfj ▸ (hf_spec j₁).1)
        have hu2 : IsUnit (g.1.val (f j₂) j₂) := Zsqrtd.norm_eq_one_iff.mp (hf_spec j₂).1
        have hcn : gaussianInvRing.conjHom (g.1.val (f j₂) j₁) ≠ 0 := fun hc ↦ hu1.ne_zero
          (by rw [← isInvolutiveRing_gaussianInvRing (g.1.val (f j₂) j₁), hc, map_zero])
        exact mul_ne_zero hcn hu2.ne_zero hoff
      · exact fun k _ hk ↦ by rw [conjTrans3_apply, (hf_spec j₁).2 k hk, map_zero, zero_mul]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    let π : Equiv.Perm (Fin 3) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
    let u : Fin 3 → GaussianIntˣ := fun j ↦ (Zsqrtd.norm_eq_one_iff.mp (hf_spec j).1).unit
    refine ⟨(π, u), Subtype.ext (Units.ext (Matrix.ext fun i j ↦ ?_))⟩
    dsimp only [gaussianMonomialGL3]
    rw [Matrix.of_apply, show π j = f j from rfl]
    by_cases hif : i = f j
    · subst hif
      simp only [↓reduceIte]
      exact IsUnit.unit_spec (Zsqrtd.norm_eq_one_iff.mp (hf_spec j).1)
    · simp [hif, (hf_spec j).2 i hif]
/-- Explicit monomial equivalence `(Perm (Fin 3) × (Fin 3 → GaussianIntˣ)) ≃ U(I₃)(ℤ[i])`. -/
noncomputable def gaussianStdStabEquiv :
    (Equiv.Perm (Fin 3) × (Fin 3 → GaussianIntˣ)) ≃ unitaryStab3 gaussianInvRing 1 :=
  Equiv.ofBijective _ gaussianMonomialGL3_bijective
theorem natCard_gaussianStdStab3 : Nat.card (unitaryStab3 gaussianInvRing 1) = 384 := by
  rw [Nat.card_congr gaussianStdStabEquiv.symm, Nat.card_prod, Nat.card_perm, Nat.card_fin,
    Nat.card_fun, natCard_gaussianUnits_and_unit4.1]
  norm_num [Nat.factorial]
theorem gaussianStdStabEquiv_monomial :
    gaussianStdStabEquiv (1, 1) = gaussianMonomialGL3 1 1 ∧
      (gaussianMonomialGL3 1 1).1 = 1 := by
  refine ⟨rfl, Units.ext (Matrix.ext fun i j ↦ ?_)⟩
  by_cases h : i = j
  exacts [h ▸ by simp [gaussianMonomialGL3],
    by simp [gaussianMonomialGL3, h, Matrix.one_apply_ne h]]
/-- Explicit `MulEquiv` identifying `U(I₃)(ℤ[i])` with `U(gaussianSkewMat3)(ℤ[i])`. -/
def gaussianSkewStabMulEquiv :
    unitaryStab3 gaussianInvRing 1 ≃* unitaryStab3 gaussianInvRing gaussianSkewMat3 where
  toFun g := ⟨gaussianSkewIsoGL⁻¹ * g.1 * gaussianSkewIsoGL, by
    rw [mem_unitaryStab3_iff, Units.val_mul, Units.val_mul, congrAct3_mul, congrAct3_mul,
      ← congrAct3_gaussianSkewIsoGL.1, congrAct3_gl_inv_cancel, g.2]⟩
  invFun g := ⟨gaussianSkewIsoGL * g.1 * gaussianSkewIsoGL⁻¹, by
    let gM : Matrix (Fin 3) (Fin 3) GaussianInt := g.1.val
    have hg : congrAct3 gaussianInvRing gM gaussianSkewMat3 = gaussianSkewMat3 := g.2
    rw [← congrAct3_gaussianSkewIsoGL.1] at hg
    rw [mem_unitaryStab3_iff, Units.val_mul, Units.val_mul, congrAct3_mul, congrAct3_mul]
    change congrAct3 gaussianInvRing (gaussianSkewIsoGL⁻¹ :
        Matrix.GeneralLinearGroup (Fin 3) GaussianInt).val
      (congrAct3 gaussianInvRing gM (congrAct3 gaussianInvRing gaussianSkewIsoGL.val 1)) = 1
    rw [hg, congrAct3_gl_inv_cancel]⟩
  left_inv _ := Subtype.ext (by dsimp only
                                group)
  right_inv _ := Subtype.ext (by dsimp only
                                 group)
  map_mul' a b := Subtype.ext <| by
    dsimp only
    change gaussianSkewIsoGL⁻¹ * (a.1 * b.1) * gaussianSkewIsoGL =
      (gaussianSkewIsoGL⁻¹ * a.1 * gaussianSkewIsoGL) *
        (gaussianSkewIsoGL⁻¹ * b.1 * gaussianSkewIsoGL)
    group
theorem natCard_gaussianSkewStab3 :
    Nat.card (unitaryStab3 gaussianInvRing gaussianSkewMat3) = 384 := by
  rw [Nat.card_congr gaussianSkewStabMulEquiv.symm.toEquiv, natCard_gaussianStdStab3]
theorem gaussianSkewStabMulEquiv_conj : ∀ g : unitaryStab3 gaussianInvRing 1,
    (gaussianSkewStabMulEquiv g).1 = gaussianSkewIsoGL⁻¹ * g.1 * gaussianSkewIsoGL :=
  fun _ ↦ rfl
/-- Indefinite signature-`(2, 1)` unimodular Hermitian matrix over `ℤ[i]`. -/
def gaussianIndef21Mat3 : Matrix (Fin 3) (Fin 3) GaussianInt := mat3 1 0 0 0 0 1 0 1 0
theorem det_gaussianIndef21Mat3 :
    IsHermitian3 gaussianInvRing gaussianIndef21Mat3 ∧ gaussianIndef21Mat3.det = -1 :=
  ⟨mat3_decide_eq (by decide), by decide⟩
theorem unip12_mul_neg (n : ℤ) :
    mat3 (1 : GaussianInt) 0 0 0 1 ⟨0, n⟩ 0 0 1 * mat3 1 0 0 0 1 ⟨0, -n⟩ 0 0 1 = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i
  all_goals fin_cases j
  all_goals ext
  all_goals simp [mat3, Matrix.mul_apply, Fin.sum_univ_three]
/-- Infinite injective unipotent automorphism family stabilizing `gaussianIndef21Mat3`. -/
def gaussianIndef21Unip (n : ℤ) : unitaryStab3 gaussianInvRing gaussianIndef21Mat3 :=
  ⟨⟨mat3 1 0 0 0 1 ⟨0, n⟩ 0 0 1, mat3 1 0 0 0 1 ⟨0, -n⟩ 0 0 1, unip12_mul_neg n,
    by simpa using unip12_mul_neg (-n)⟩, by
      rw [mem_unitaryStab3_iff, congrAct3_def]
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i
      all_goals fin_cases j
      all_goals ext
      all_goals simp [mat3, gaussianIndef21Mat3, gaussianInvRing, starRingEnd_apply,
        Matrix.mul_apply, Fin.sum_univ_three]⟩
theorem indefinite21_injective_automorphism_family :
    Function.Injective gaussianIndef21Unip ∧
      ∃ (H : Matrix (Fin 3) (Fin 3) GaussianInt) (f : ℤ → unitaryStab3 gaussianInvRing H),
        IsHermitian3 gaussianInvRing H ∧ IsUnit H.det ∧ Function.Injective f := by
  have hinj : Function.Injective gaussianIndef21Unip := fun m n h ↦
    congrArg Zsqrtd.im (show (gaussianIndef21Unip m).1.val 1 2 =
      (gaussianIndef21Unip n).1.val 1 2 by rw [h])
  exact ⟨hinj, gaussianIndef21Mat3, gaussianIndef21Unip, det_gaussianIndef21Mat3.1,
    det_gaussianIndef21Mat3.2 ▸ isUnit_neg_one, hinj⟩
theorem neg_unit_det_congrAct_det_re_lt_one :
    ∃ H : Matrix (Fin 3) (Fin 3) GaussianInt,
      IsHermitian3 gaussianInvRing H ∧ IsUnit H.det ∧
        ∀ g : Matrix (Fin 3) (Fin 3) GaussianInt,
          ((congrAct3 gaussianInvRing g H).det).re <
            ((1 : Matrix (Fin 3) (Fin 3) GaussianInt).det).re := by
  let H : Matrix (Fin 3) (Fin 3) GaussianInt := Matrix.diagonal ![((-1 : ℤ) : GaussianInt), 1, 1]
  have hdet : H.det = -1 := by simp [H, Matrix.det_diagonal, Fin.prod_univ_three]
  refine ⟨H, isHermitian3_gaussian_diag (-1) 1 1, hdet ▸ isUnit_neg_one, fun g ↦ ?_⟩
  rw [det_congrAct3, hdet, invNorm_gaussianInvRing_eq_norm, mul_neg_one, Zsqrtd.re_neg,
    Zsqrtd.re_intCast, Matrix.det_one, Zsqrtd.re_one]
  have hn := GaussianInt.norm_nonneg g.det
  omega
theorem sylvester_indefinite_minor3_negative_value :
    ∃ (H : Matrix (Fin 3) (Fin 3) GaussianInt) (v : Fin 3 → GaussianInt),
      IsHermitian3 gaussianInvRing H ∧ 0 < (sylvesterMinor1 H).re ∧
        0 < (sylvesterMinor2 gaussianInvRing H).re ∧
        (hermitianQuad3 gaussianInvRing H v).re < 0 :=
  ⟨Matrix.diagonal ![(1 : GaussianInt), 1, (-1 : ℤ)], ![0, 0, 1],
    isHermitian3_gaussian_diag 1 1 (-1), by decide, by decide, by decide⟩
theorem ramified_even_val_proper_overlattice :
    ∃ H T : Matrix (Fin 3) (Fin 3) GaussianInt,
      IsHermitian3 gaussianInvRing H ∧ 1 < gaussianVal1PlusI H.det ∧
        H = congrAct3 gaussianInvRing T 1 ∧ 1 < (invNorm gaussianInvRing T.det).re := by
  let H : Matrix (Fin 3) (Fin 3) GaussianInt := Matrix.diagonal ![((2 : ℤ) : GaussianInt), 1, 1]
  let T : Matrix (Fin 3) (Fin 3) GaussianInt := Matrix.diagonal ![⟨1, 1⟩, 1, 1]
  have hdH : H.det = 2 := by simp [H, Matrix.det_diagonal, Fin.prod_univ_three]
  have hdT : T.det = ⟨1, 1⟩ := by simp [T, Matrix.det_diagonal, Fin.prod_univ_three]
  refine ⟨H, T, isHermitian3_gaussian_diag 2 1 1, ?_, ?_, ?_⟩
  · rw [hdH, isPrimeDiscVal_gaussianVal1PlusI.2.2]
    omega
  · rw [congrAct3_def, Matrix.mul_one]
    exact (mat3_decide_eq (by decide)).symm
  · rw [hdT, invNorm_gaussianInvRing_eq_norm, Zsqrtd.re_intCast]
    decide

end NumberTheory.Automorphic.MaximalHermitLat3
