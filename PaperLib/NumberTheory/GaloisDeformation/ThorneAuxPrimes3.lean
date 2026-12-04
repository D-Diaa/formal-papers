module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic

/-!
# Polarized Rank-Three Taylor-Wiles Primes and Dual Selmer Killing

Algebraic foundations of split Taylor-Wiles prime families, polarized conjugate-dual adjoint trace
pairings on rank-three matrices, isolated simple Frobenius projectors, tame diamond augmentation
ideals, and Chebotarev dual Selmer killing after J. Thorne (*J. Inst. Math. Jussieu* 11, 2012,
Prop. 4.4) and Guralnick-Herzig-Taylor-Thorne (*J. Inst. Math. Jussieu* 11, 2012, Thm. 9).
-/
@[expose] public section
namespace NumberTheory.GaloisDeformation.ThorneAuxPrimes3

private theorem mat3_ext {α : Type*} {A B : Matrix (Fin 3) (Fin 3) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2)
    (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) : A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    exacts [h00, h01, h02]
  · fin_cases j
    exacts [h10, h11, h12]
  · fin_cases j
    exacts [h20, h21, h22]
private theorem zmod2_dichotomy (ε : ZMod 2) : ε = 0 ∨ ε = 1 := by
  fin_cases ε
  exacts [Or.inl rfl, Or.inr rfl]
private theorem zmod2_one_ne_zero : (1 : ZMod 2) ≠ 0 := fun h ↦ by
  have hv : (1 : ℕ) = 0 := congr_arg ZMod.val h
  omega
private theorem zmod2_add_self (ε : ZMod 2) : ε + ε = 0 := by
  rcases zmod2_dichotomy ε with h0 | h1
  · rw [h0]
    rfl
  · rw [h1]
    rfl

/-! ### 1. Polarized Rank-Three Group Elements, Adjoint Pairing, and Spectral Projectors -/

/-- Twisted contragredient `(μ, g) ↦ μ (g⁻¹)ᵀ` on `GL₃(k)` governing the polarized group `𝒢₃(k)`. -/
def conjDualGL3 {k : Type*} [CommRing k] (μ : kˣ)
    (g : Matrix.GeneralLinearGroup (Fin 3) k) : Matrix.GeneralLinearGroup (Fin 3) k where
  val := μ.val • g.inv.transpose
  inv := μ.inv • g.val.transpose
  val_inv := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, μ.val_inv, one_smul,
      ← Matrix.transpose_mul, g.val_inv, Matrix.transpose_one]
  inv_val := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, μ.inv_val, one_smul,
      ← Matrix.transpose_mul, g.inv_val, Matrix.transpose_one]
/-- Underlying `3 × 3` matrix of `conjDualGL3 μ g`. -/
@[scoped simp] theorem conjDualGL3_val {k : Type*} [CommRing k] (μ : kˣ)
    (g : Matrix.GeneralLinearGroup (Fin 3) k) :
    (conjDualGL3 μ g).val = μ.val • g.inv.transpose := rfl
/-- Underlying inverse `3 × 3` matrix of `conjDualGL3 μ g`. -/
@[scoped simp] theorem conjDualGL3_inv {k : Type*} [CommRing k] (μ : kˣ)
    (g : Matrix.GeneralLinearGroup (Fin 3) k) :
    (conjDualGL3 μ g).inv = μ.inv • g.val.transpose := rfl
/-- Involution and joint multiplicativity laws for the twisted contragredient `conjDualGL3`. -/
theorem conjDualGL3_involutive_and_mul {k : Type*} [CommRing k] (μ₁ μ₂ : kˣ)
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin 3) k) :
    conjDualGL3 μ₁ (conjDualGL3 μ₁ g₁) = g₁ ∧
      conjDualGL3 (μ₁ * μ₂) (g₁ * g₂) = conjDualGL3 μ₁ g₁ * conjDualGL3 μ₂ g₂ := by
  refine ⟨?_, ?_⟩
  · apply Matrix.GeneralLinearGroup.ext
    intro r c
    simp only [conjDualGL3_val, conjDualGL3_inv, Matrix.transpose_smul, Matrix.transpose_transpose,
      smul_smul, μ₁.val_inv, one_smul]
  · apply Matrix.GeneralLinearGroup.ext
    intro r c
    have hinv : (g₁ * g₂).inv = g₂.inv * g₁.inv := rfl
    have hmat : (μ₁ * μ₂).val • (g₁ * g₂).inv.transpose =
        (μ₁.val • g₁.inv.transpose) * (μ₂.val • g₂.inv.transpose) := by
      rw [hinv, Matrix.transpose_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.val_mul]
    exact congr_fun (congr_fun hmat r) c

/-- Element `(g, μ, ε)` of the Clozel-Harris-Taylor / Thorne polarized group `𝒢₃(k)`. -/
@[scoped ext] structure PolElem3 (k : Type*) [CommRing k] where
  /-- Invertible rank-three matrix component in `GL₃(k)`. -/
  mat : Matrix.GeneralLinearGroup (Fin 3) k
  /-- Neutral-component similitude scalar in `kˣ`. -/
  mult : kˣ
  /-- Component parity in `ℤ/2ℤ` (`0` on `𝒢₃⁰(k)`, `1` on the `j`-coset). -/
  parity : ZMod 2
/-- Identity element `(I₃, 1, 0)` of `PolElem3 k`. -/
def polId3 (k : Type*) [CommRing k] : PolElem3 k := ⟨1, 1, 0⟩
/-- Canonical odd involution `j = (I₃, 1, 1)` of `PolElem3 k`. -/
def polJ3 (k : Type*) [CommRing k] : PolElem3 k := ⟨1, 1, 1⟩
/-- Semidirect multiplication on `PolElem3 k` for `(GL₃(k) × kˣ) ⋊ (ℤ/2ℤ)`. -/
def polMul3 {k : Type*} [CommRing k] (x y : PolElem3 k) : PolElem3 k where
  mat := if x.parity = 0 then x.mat * y.mat else x.mat * conjDualGL3 y.mult y.mat
  mult := x.mult * y.mult
  parity := x.parity + y.parity
/-- Odd Clozel-Harris-Taylor multiplier character `ν : 𝒢₃(k) → kˣ` sending `j ↦ -1`. -/
def polMultiplier3 {k : Type*} [CommRing k] (x : PolElem3 k) : kˣ :=
  if x.parity = 0 then x.mult else -x.mult
/-- Simp projection for the similitude and parity coordinates of `polMul3 x y`. -/
@[scoped simp] theorem polMul3_mult_and_parity {k : Type*} [CommRing k] (x y : PolElem3 k) :
    (polMul3 x y).mult = x.mult * y.mult ∧ (polMul3 x y).parity = x.parity + y.parity :=
  ⟨rfl, rfl⟩
/-- Identity laws, involution law `j · j = 1`, and multiplicativity of `polMultiplier3`. -/
theorem polMul3_laws_and_multiplier {k : Type*} [CommRing k] (x y : PolElem3 k) :
    polMul3 (polId3 k) x = x ∧ polMul3 x (polId3 k) = x ∧
      polMul3 (polJ3 k) (polJ3 k) = polId3 k ∧
      polMultiplier3 (polMul3 x y) = polMultiplier3 x * polMultiplier3 y := by
  have hne := zmod2_one_ne_zero
  have hd1 : conjDualGL3 (1 : kˣ) (1 : Matrix.GeneralLinearGroup (Fin 3) k) = 1 := by
    apply Matrix.GeneralLinearGroup.ext
    intro r c
    simp [conjDualGL3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext : 1
    all_goals simp [polMul3, polId3]
  · ext : 1
    · rcases zmod2_dichotomy x.parity with h0 | h1
      · simp [polMul3, polId3, h0]
      · simp [polMul3, polId3, h1, hd1]
    · exact mul_one x.mult
    · exact add_zero x.parity
  · ext : 1
    all_goals simp [polMul3, polJ3, polId3, hd1, zmod2_add_self]
  · rcases zmod2_dichotomy x.parity with hx0 | hx1
    · rcases zmod2_dichotomy y.parity with hy0 | hy1
      · simp [polMultiplier3, hx0, hy0]
      · simp [polMultiplier3, hx0, hy1, hne]
    · rcases zmod2_dichotomy y.parity with hy0 | hy1
      · simp [polMultiplier3, hx1, hy0, hne]
      · have h11 : (1 : ZMod 2) + 1 = 0 := rfl
        simp [polMultiplier3, hx1, hy1, hne, h11]

/-- Thorne's polarized adjoint action of `x : PolElem3 k` on `Matrix (Fin 3) (Fin 3) k`. -/
def polAdjointAct3 {k : Type*} [CommRing k] (x : PolElem3 k)
    (X : Matrix (Fin 3) (Fin 3) k) : Matrix (Fin 3) (Fin 3) k :=
  if x.parity = 0 then x.mat.val * X * x.mat.inv else -(x.mat.val * X.transpose * x.mat.inv)
/-- Polarized adjoint action on the neutral component `x.parity = 0`. -/
@[scoped simp] theorem polAdjointAct3_of_parity_zero {k : Type*} [CommRing k]
    (g : Matrix.GeneralLinearGroup (Fin 3) k) (μ : kˣ) (X : Matrix (Fin 3) (Fin 3) k) :
    polAdjointAct3 ⟨g, μ, 0⟩ X = g.val * X * g.inv := by simp [polAdjointAct3]
/-- Polarized adjoint action on the odd coset `x.parity = 1`. -/
@[scoped simp] theorem polAdjointAct3_of_parity_one {k : Type*} [CommRing k]
    (g : Matrix.GeneralLinearGroup (Fin 3) k) (μ : kˣ) (X : Matrix (Fin 3) (Fin 3) k) :
    polAdjointAct3 ⟨g, μ, 1⟩ X = -(g.val * X.transpose * g.inv) := by simp [polAdjointAct3]
/-- Multiplicativity and `k`-linearity of Thorne's polarized adjoint representation on `M₃(k)`. -/
theorem polAdjointAct3_mul_and_linear {k : Type*} [CommRing k] (x y : PolElem3 k) (c : k)
    (X Y : Matrix (Fin 3) (Fin 3) k) :
    polAdjointAct3 (polMul3 x y) X = polAdjointAct3 x (polAdjointAct3 y X) ∧
      polAdjointAct3 x (X + Y) = polAdjointAct3 x X + polAdjointAct3 x Y ∧
      polAdjointAct3 x (c • X) = c • polAdjointAct3 x X := by
  have hne := zmod2_one_ne_zero
  have hval : (x.mat * y.mat).val = x.mat.val * y.mat.val := rfl
  have hinv : (x.mat * y.mat).inv = y.mat.inv * x.mat.inv := rfl
  have hd_val : (x.mat * conjDualGL3 y.mult y.mat).val =
      x.mat.val * (y.mult.val • y.mat.inv.transpose) := rfl
  have hd_inv : (x.mat * conjDualGL3 y.mult y.mat).inv =
      (y.mult.inv • y.mat.val.transpose) * x.mat.inv := rfl
  refine ⟨?_, ?_, ?_⟩
  · rcases zmod2_dichotomy x.parity with hx | hx
    · rcases zmod2_dichotomy y.parity with hy | hy
      · simp only [polAdjointAct3, polMul3, hx, hy, add_zero, ↓reduceIte, hval, hinv,
          Matrix.mul_assoc]
      · simp only [polAdjointAct3, polMul3, hx, hy, zero_add, hne, ↓reduceIte, hval, hinv,
          Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    · rcases zmod2_dichotomy y.parity with hy | hy
      · simp only [polAdjointAct3, polMul3, hx, hy, add_zero, hne, ↓reduceIte, hd_val, hd_inv,
          Matrix.mul_smul, Matrix.smul_mul, smul_smul, y.mult.inv_val, one_smul,
          Matrix.transpose_mul, Matrix.mul_assoc]
      · have h11 : (1 : ZMod 2) + 1 = 0 := rfl
        simp only [polAdjointAct3, polMul3, hx, hy, h11, hne, ↓reduceIte, hd_val, hd_inv,
          Matrix.transpose_neg, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_smul,
          Matrix.smul_mul, smul_smul, y.mult.inv_val, one_smul, Matrix.transpose_mul,
          Matrix.transpose_transpose, Matrix.mul_assoc]
  · rcases zmod2_dichotomy x.parity with hx | hx
    · simp only [polAdjointAct3, hx, ↓reduceIte, Matrix.mul_add, Matrix.add_mul]
    · simp only [polAdjointAct3, hx, hne, ↓reduceIte, Matrix.transpose_add, Matrix.mul_add,
        Matrix.add_mul]
      abel
  · rcases zmod2_dichotomy x.parity with hx | hx
    · simp only [polAdjointAct3, hx, ↓reduceIte, Matrix.mul_smul, Matrix.smul_mul]
    · simp only [polAdjointAct3, hx, hne, ↓reduceIte, Matrix.transpose_smul, Matrix.mul_smul,
        Matrix.smul_mul, smul_neg]

/-- Adjoint trace pairing `⟨X, Y⟩ = tr(X Y)` on `Matrix (Fin 3) (Fin 3) k`. -/
def adjTracePair3 {k : Type*} [CommRing k] (X Y : Matrix (Fin 3) (Fin 3) k) : k := (X * Y).trace
/-- Bilinear `k`-linear map presentation of the rank-three adjoint trace pairing. -/
def adjTraceBilin3 (k : Type*) [CommRing k] :
    Matrix (Fin 3) (Fin 3) k →ₗ[k] Matrix (Fin 3) (Fin 3) k →ₗ[k] k where
  toFun X := { toFun := fun Y ↦ adjTracePair3 X Y
               map_add' := fun Y₁ Y₂ ↦ by simp [adjTracePair3, Matrix.mul_add]
               map_smul' := fun c Y ↦ by simp [adjTracePair3] }
  map_add' X₁ X₂ := LinearMap.ext fun Y ↦ by simp [adjTracePair3, Matrix.add_mul]
  map_smul' c X := LinearMap.ext fun Y ↦ by simp [adjTracePair3]
/-- Simp evaluation of `adjTraceBilin3`. -/
@[scoped simp] theorem adjTraceBilin3_apply {k : Type*} [CommRing k]
    (X Y : Matrix (Fin 3) (Fin 3) k) : adjTraceBilin3 k X Y = adjTracePair3 X Y := rfl
/-- Symmetry, `𝒢₃(k)`-invariance, and coordinate nondegeneracy of `adjTracePair3`. -/
theorem adjTracePair3_invariance_and_nondeg {k : Type*} [CommRing k] (x : PolElem3 k)
    (X Y : Matrix (Fin 3) (Fin 3) k) :
    adjTracePair3 X Y = adjTracePair3 Y X ∧
      adjTracePair3 (polAdjointAct3 x X) (polAdjointAct3 x Y) = adjTracePair3 X Y ∧
      ((∀ i j : Fin 3, adjTracePair3 X (Matrix.single j i 1) = 0) → X = 0) := by
  refine ⟨Matrix.trace_mul_comm X Y, ?_, fun hall ↦ ?_⟩
  · rcases zmod2_dichotomy x.parity with hx | hx
    · simp only [polAdjointAct3, adjTracePair3, hx, ↓reduceIte]
      have hmid : (x.mat.val * X * x.mat.inv) * (x.mat.val * Y * x.mat.inv) =
          x.mat.val * (X * Y) * x.mat.inv := by
        calc
          (x.mat.val * X * x.mat.inv) * (x.mat.val * Y * x.mat.inv)
              = x.mat.val * X * (x.mat.inv * x.mat.val) * Y * x.mat.inv := by
                simp only [Matrix.mul_assoc]
          _ = x.mat.val * (X * Y) * x.mat.inv := by
                rw [x.mat.inv_val, Matrix.mul_one]
                simp only [Matrix.mul_assoc]
      rw [hmid, Matrix.trace_mul_comm, ← Matrix.mul_assoc, x.mat.inv_val, Matrix.one_mul]
    · simp only [polAdjointAct3, adjTracePair3, hx, zmod2_one_ne_zero, ↓reduceIte, neg_mul_neg]
      have hmid : (x.mat.val * X.transpose * x.mat.inv) * (x.mat.val * Y.transpose * x.mat.inv) =
          x.mat.val * (Y * X).transpose * x.mat.inv := by
        calc
          (x.mat.val * X.transpose * x.mat.inv) * (x.mat.val * Y.transpose * x.mat.inv)
              = x.mat.val * X.transpose * (x.mat.inv * x.mat.val) * Y.transpose * x.mat.inv := by
                simp only [Matrix.mul_assoc]
          _ = x.mat.val * (Y * X).transpose * x.mat.inv := by
                rw [x.mat.inv_val, Matrix.mul_one,
                  Matrix.mul_assoc x.mat.val X.transpose Y.transpose, ← Matrix.transpose_mul]
      rw [hmid, Matrix.trace_mul_comm, ← Matrix.mul_assoc, x.mat.inv_val, Matrix.one_mul,
        Matrix.trace_transpose, Matrix.trace_mul_comm]
  · ext i j
    have htr : adjTracePair3 X (Matrix.single j i 1) = X i j := by
      fin_cases i
      all_goals
        fin_cases j
        all_goals simp [adjTracePair3, Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply]
    exact htr ▸ hall i j

/-- Traceless Lie subalgebra `𝔰𝔩₃(k) = ker(tr)` inside `Matrix (Fin 3) (Fin 3) k`. -/
def tracelessSubmod3 (k : Type*) [CommRing k] : Submodule k (Matrix (Fin 3) (Fin 3) k) :=
  LinearMap.ker (Matrix.traceLinearMap (Fin 3) k k)
/-- Simp characterization of membership in `tracelessSubmod3 k`. -/
@[scoped simp] theorem mem_tracelessSubmod3_iff {k : Type*} [CommRing k]
    (X : Matrix (Fin 3) (Fin 3) k) : X ∈ tracelessSubmod3 k ↔ X.trace = 0 := Iff.rfl
/-- Stability of `tracelessSubmod3 k` under the entire polarized group `PolElem3 k`. -/
theorem polAdjointAct3_mem_tracelessSubmod3 {k : Type*} [CommRing k] (x : PolElem3 k)
    {X : Matrix (Fin 3) (Fin 3) k} (hX : X ∈ tracelessSubmod3 k) :
    polAdjointAct3 x X ∈ tracelessSubmod3 k := by
  rw [mem_tracelessSubmod3_iff] at hX ⊢
  rcases zmod2_dichotomy x.parity with hx | hx
  · simp only [polAdjointAct3, hx, ↓reduceIte]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, x.mat.inv_val, Matrix.one_mul, hX]
  · simp only [polAdjointAct3, hx, zmod2_one_ne_zero, ↓reduceIte, Matrix.trace_neg]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, x.mat.inv_val, Matrix.one_mul,
      Matrix.trace_transpose, hX, neg_zero]

/-- Algebraic rank-one idempotent projector predicate `P² = P` and `tr(P) = 1` on `M₃(k)`. -/
def IsRankOneProj3 {k : Type*} [CommRing k] (P : Matrix (Fin 3) (Fin 3) k) : Prop :=
  P * P = P ∧ P.trace = 1
/-- Standard `i`-th diagonal coordinate projector `E_{i i}` in `Matrix (Fin 3) (Fin 3) k`. -/
def coordProj3 (k : Type*) [CommRing k] (i : Fin 3) : Matrix (Fin 3) (Fin 3) k :=
  Matrix.single i i 1
/-- Conjugated spectral coordinate projector `g E_{i i} g⁻¹` in `Matrix (Fin 3) (Fin 3) k`. -/
def conjRankOneProj3 {k : Type*} [CommRing k] (g : Matrix.GeneralLinearGroup (Fin 3) k)
    (i : Fin 3) : Matrix (Fin 3) (Fin 3) k := g.val * coordProj3 k i * g.inv
/-- Conjugation `g M g⁻¹` inside `Matrix.GeneralLinearGroup (Fin 3) k`. -/
def conjGL3 {k : Type*} [CommRing k]
    (g M : Matrix.GeneralLinearGroup (Fin 3) k) : Matrix.GeneralLinearGroup (Fin 3) k where
  val := g.val * M.val * g.inv
  inv := g.val * M.inv * g.inv
  val_inv := by
    have h : g.val * M.val * (g.inv * g.val) * M.inv * g.inv = 1 := by
      rw [g.inv_val, Matrix.mul_one, Matrix.mul_assoc g.val M.val M.inv, M.val_inv,
        Matrix.mul_one, g.val_inv]
    simpa only [Matrix.mul_assoc] using h
  inv_val := by
    have h : g.val * M.inv * (g.inv * g.val) * M.val * g.inv = 1 := by
      rw [g.inv_val, Matrix.mul_one, Matrix.mul_assoc g.val M.inv M.val, M.inv_val,
        Matrix.mul_one, g.val_inv]
    simpa only [Matrix.mul_assoc] using h
/-- Diagonal `GL₃(k)` element `diag(u₀, u₁, u₂)` built from three explicit units in `kˣ`. -/
def diagGL3 {k : Type*} [CommRing k] (u₀ u₁ u₂ : kˣ) : Matrix.GeneralLinearGroup (Fin 3) k where
  val := Matrix.diagonal ![u₀.val, u₁.val, u₂.val]
  inv := Matrix.diagonal ![u₀.inv, u₁.inv, u₂.inv]
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    exact mat3_ext u₀.val_inv rfl rfl rfl u₁.val_inv rfl rfl rfl u₂.val_inv
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    exact mat3_ext u₀.inv_val rfl rfl rfl u₁.inv_val rfl rfl rfl u₂.inv_val
/-- Upper unitriangular `GL₃(k)` element with superdiagonal entries `(a, b)`. -/
def upperUnitriGL3 {k : Type*} [CommRing k] (a b : k) :
    Matrix.GeneralLinearGroup (Fin 3) k where
  val := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else if j = 1 then a else 0)
    else if i = 1 then (if j = 1 then 1 else if j = 2 then b else 0)
    else if j = 2 then 1 else 0
  inv := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else if j = 1 then -a else a * b)
    else if i = 1 then (if j = 1 then 1 else if j = 2 then -b else 0)
    else if j = 2 then 1 else 0
  val_inv := by
    refine mat3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp [Matrix.mul_apply, Fin.sum_univ_three]
  inv_val := by
    refine mat3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp [Matrix.mul_apply, Fin.sum_univ_three]
/-- Superdiagonal entries, corner inverse entry, and unit determinant of `upperUnitriGL3 a b`. -/
theorem upperUnitriGL3_entries_and_det {k : Type*} [CommRing k] (a b : k) :
    (upperUnitriGL3 a b).val 0 1 = a ∧ (upperUnitriGL3 a b).val 1 2 = b ∧
      (upperUnitriGL3 a b).inv 0 2 = a * b ∧ (upperUnitriGL3 a b).val.det = 1 := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp [upperUnitriGL3, Matrix.det_fin_three]
/-- Orthogonal idempotent identities and partition of unity `E₀₀ + E₁₁ + E₂₂ = I₃`. -/
theorem coordProj3_orthogonal_and_sum (k : Type*) [CommRing k] (i j : Fin 3) :
    IsRankOneProj3 (coordProj3 k i) ∧
      (i ≠ j → coordProj3 k i * coordProj3 k j = 0) ∧
      coordProj3 k 0 + coordProj3 k 1 + coordProj3 k 2 = 1 := by
  refine ⟨⟨by simp [coordProj3], ?_⟩, fun hij ↦ by simp [coordProj3, hij], ?_⟩
  · fin_cases i
    all_goals simp [coordProj3, Matrix.trace]
  · refine mat3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp [coordProj3]
/-- Every conjugated coordinate projector `g E_{i i} g⁻¹` satisfies `IsRankOneProj3`. -/
theorem isRankOneProj3_conjRankOneProj3 {k : Type*} [CommRing k]
    (g : Matrix.GeneralLinearGroup (Fin 3) k) (i : Fin 3) :
    IsRankOneProj3 (conjRankOneProj3 g i) := by
  obtain ⟨⟨hsq, htr⟩, _, _⟩ := coordProj3_orthogonal_and_sum k i i
  refine ⟨?_, ?_⟩
  · have h : g.val * coordProj3 k i * (g.inv * g.val) * coordProj3 k i * g.inv =
        conjRankOneProj3 g i := by
      rw [g.inv_val, Matrix.mul_one,
        Matrix.mul_assoc g.val (coordProj3 k i) (coordProj3 k i), hsq]
      rfl
    simpa only [conjRankOneProj3, Matrix.mul_assoc] using h
  · simp only [conjRankOneProj3]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, g.inv_val, Matrix.one_mul, htr]

/-! ### 2. Isolated Simple Frobenius Eigenvalues and Canonical `(1, 2)`-Eigenspace Splitting -/

/-- Rank-one outer-product matrix `v ⊗ wᵀ` in `Matrix (Fin 3) (Fin 3) k`. -/
def rankOneOuter3 {k : Type*} [CommRing k] (v w : Fin 3 → k) : Matrix (Fin 3) (Fin 3) k :=
  Matrix.of fun r c ↦ v r * w c
/-- Entrywise evaluation of `rankOneOuter3 v w`. -/
@[scoped simp] theorem rankOneOuter3_apply {k : Type*} [CommRing k]
    (v w : Fin 3 → k) (r c : Fin 3) : rankOneOuter3 v w r c = v r * w c := rfl
/-- Trace and composition law `(v₁ ⊗ w₁ᵀ)(v₂ ⊗ w₂ᵀ) = (w₁ ⬝ᵥ v₂) (v₁ ⊗ w₂ᵀ)`. -/
theorem rankOneOuter3_trace_and_mul {k : Type*} [CommRing k] (v₁ w₁ v₂ w₂ : Fin 3 → k) :
    (rankOneOuter3 v₁ w₁).trace = dotProduct w₁ v₁ ∧
      rankOneOuter3 v₁ w₁ * rankOneOuter3 v₂ w₂ =
        dotProduct w₁ v₂ • rankOneOuter3 v₁ w₂ ∧
      (dotProduct w₁ v₁ = 1 → IsRankOneProj3 (rankOneOuter3 v₁ w₁)) := by
  have htr : (rankOneOuter3 v₁ w₁).trace = dotProduct w₁ v₁ := by
    simp only [Matrix.trace, Matrix.diag, dotProduct, rankOneOuter3_apply, Fin.sum_univ_three]
    ring
  have hmul : ∀ u₁ u₂ : Fin 3 → k, rankOneOuter3 v₁ w₁ * rankOneOuter3 u₁ u₂ =
      dotProduct w₁ u₁ • rankOneOuter3 v₁ u₂ := fun u₁ u₂ ↦ by
    ext r c
    simp only [Matrix.mul_apply, rankOneOuter3_apply, Matrix.smul_apply, smul_eq_mul,
      dotProduct, Fin.sum_univ_three]
    ring
  refine ⟨htr, hmul v₂ w₂, fun hdot ↦ ⟨?_, htr.trans hdot⟩⟩
  rw [hmul v₁ w₁, hdot, one_smul]

/-- Isolated simple Frobenius eigenvalue datum `(F, α, v, w)` with invertible complement block. -/
def IsIsolatedSimple3 {k : Type*} [CommRing k] (F : Matrix.GeneralLinearGroup (Fin 3) k)
    (α : kˣ) (v w : Fin 3 → k) : Prop :=
  dotProduct w v = 1 ∧ F.val * rankOneOuter3 v w = α.val • rankOneOuter3 v w ∧
    rankOneOuter3 v w * F.val = α.val • rankOneOuter3 v w ∧
    IsUnit ((1 - rankOneOuter3 v w) * (F.val - α.val • 1) + rankOneOuter3 v w).det
/-- Eigenvector equation `F v = α v` and left eigencovector equation `Fᵀ w = α w`. -/
theorem mulVec_eigvec_of_isIsolatedSimple3 {k : Type*} [CommRing k]
    {F : Matrix.GeneralLinearGroup (Fin 3) k} {α : kˣ} {v w : Fin 3 → k}
    (hIso : IsIsolatedSimple3 F α v w) :
    Matrix.mulVec F.val v = α.val • v ∧ Matrix.vecMul w F.val = α.val • w := by
  obtain ⟨hdot, hFπ, hπF, _⟩ := hIso
  have hdot' : w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three] using hdot
  have hmul_v : Matrix.mulVec (rankOneOuter3 v w) v = v := funext fun r ↦ by
    simp only [Matrix.mulVec, dotProduct, rankOneOuter3_apply, Fin.sum_univ_three]
    linear_combination v r * hdot'
  have hvec_w : Matrix.vecMul w (rankOneOuter3 v w) = w := funext fun c ↦ by
    simp only [Matrix.vecMul, dotProduct, rankOneOuter3_apply, Fin.sum_univ_three]
    linear_combination w c * hdot'
  exact ⟨by rw [← hmul_v, Matrix.mulVec_mulVec, hFπ, Matrix.smul_mulVec, hmul_v],
    by rw [← hvec_w, Matrix.vecMul_vecMul, hπF, Matrix.vecMul_smul, hvec_w]⟩
private theorem comm_shifted_proj {k : Type*} [CommRing k] {F P : Matrix (Fin 3) (Fin 3) k}
    {a : k} (hFP : F * P = a • P) (hPF : P * F = a • P) :
    (F - a • 1) * (1 - P) = (1 - P) * (F - a • 1) := by
  calc
    (F - a • 1) * (1 - P) = (F - a • P) - a • (1 - P) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, hFP, Matrix.smul_mul, Matrix.one_mul]
    _ = (1 - P) * (F - a • 1) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, hPF, Matrix.mul_smul, Matrix.mul_one]
private theorem left_absorb_of_isIsolatedSimple3 {k : Type*} [CommRing k]
    {F : Matrix.GeneralLinearGroup (Fin 3) k} {α : kˣ} {v w : Fin 3 → k}
    (hIso : IsIsolatedSimple3 F α v w) {Y : Matrix (Fin 3) (Fin 3) k}
    (hFY : F.val * Y = α.val • Y) : Y = rankOneOuter3 v w * Y := by
  obtain ⟨hdot, hFπ, hπF, hU⟩ := hIso
  have hπ_sq := ((rankOneOuter3_trace_and_mul v w v w).2.2 hdot).1
  have hdiff : (F.val - α.val • 1) * Y = 0 := by
    rw [Matrix.sub_mul, hFY, Matrix.smul_mul, Matrix.one_mul, sub_self]
  have horth : rankOneOuter3 v w * ((1 - rankOneOuter3 v w) * Y) = 0 := by
    rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, hπ_sq, sub_self, Matrix.zero_mul]
  have hU_zero : ((1 - rankOneOuter3 v w) * (F.val - α.val • 1) + rankOneOuter3 v w) *
      ((1 - rankOneOuter3 v w) * Y) = 0 := by
    rw [Matrix.add_mul, horth, add_zero,
      Matrix.mul_assoc (1 - rankOneOuter3 v w) (F.val - α.val • 1) ((1 - rankOneOuter3 v w) * Y),
      ← Matrix.mul_assoc (F.val - α.val • 1) (1 - rankOneOuter3 v w) Y, comm_shifted_proj hFπ hπF,
      Matrix.mul_assoc (1 - rankOneOuter3 v w) (F.val - α.val • 1) Y, hdiff, Matrix.mul_zero,
      Matrix.mul_zero]
  have hker : (1 - rankOneOuter3 v w) * Y = 0 := by
    calc
      (1 - rankOneOuter3 v w) * Y
          = (((1 - rankOneOuter3 v w) * (F.val - α.val • 1) + rankOneOuter3 v w)⁻¹ *
              ((1 - rankOneOuter3 v w) * (F.val - α.val • 1) + rankOneOuter3 v w)) *
              ((1 - rankOneOuter3 v w) * Y) := by rw [Matrix.nonsing_inv_mul _ hU, Matrix.one_mul]
      _ = 0 := by rw [Matrix.mul_assoc, hU_zero, Matrix.mul_zero]
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hker
  exact hker
/-- Canonical Hensel absorption and projector uniqueness for an isolated simple eigenvalue `α`. -/
theorem isolatedSimple3_absorption_and_unique {k : Type*} [CommRing k]
    {F : Matrix.GeneralLinearGroup (Fin 3) k} {α : kˣ} {v₁ w₁ : Fin 3 → k}
    (h₁ : IsIsolatedSimple3 F α v₁ w₁) :
    (∀ Y : Matrix (Fin 3) (Fin 3) k, F.val * Y = α.val • Y → Y = rankOneOuter3 v₁ w₁ * Y) ∧
      (∀ v₂ w₂ : Fin 3 → k, IsIsolatedSimple3 F α v₂ w₂ →
        rankOneOuter3 v₁ w₁ = rankOneOuter3 v₂ w₂) := by
  refine ⟨fun Y hFY ↦ left_absorb_of_isIsolatedSimple3 h₁ hFY, fun v₂ w₂ h₂ ↦ ?_⟩
  have hπ₁_sq := ((rankOneOuter3_trace_and_mul v₁ w₁ v₁ w₁).2.2 h₁.1).1
  have hleft₂ := left_absorb_of_isIsolatedSimple3 h₂ h₁.2.1
  have hcomm_r := (comm_shifted_proj h₁.2.1 h₁.2.2.1).symm
  have hdiff₂ : rankOneOuter3 v₂ w₂ * (F.val - α.val • 1) = 0 := by
    rw [Matrix.mul_sub, h₂.2.2.1, Matrix.mul_smul, Matrix.mul_one, sub_self]
  have horth_r : (rankOneOuter3 v₂ w₂ * (1 - rankOneOuter3 v₁ w₁)) * rankOneOuter3 v₁ w₁ = 0 := by
    rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, hπ₁_sq, sub_self, Matrix.mul_zero]
  have hU_r : (rankOneOuter3 v₂ w₂ * (1 - rankOneOuter3 v₁ w₁)) *
      ((1 - rankOneOuter3 v₁ w₁) * (F.val - α.val • 1) + rankOneOuter3 v₁ w₁) = 0 := by
    rw [Matrix.mul_add, horth_r, add_zero, hcomm_r,
      Matrix.mul_assoc (rankOneOuter3 v₂ w₂) (1 - rankOneOuter3 v₁ w₁)
        ((F.val - α.val • 1) * (1 - rankOneOuter3 v₁ w₁)),
      ← Matrix.mul_assoc (1 - rankOneOuter3 v₁ w₁) (F.val - α.val • 1) (1 - rankOneOuter3 v₁ w₁),
      hcomm_r, ← Matrix.mul_assoc (rankOneOuter3 v₂ w₂),
      ← Matrix.mul_assoc (rankOneOuter3 v₂ w₂) (F.val - α.val • 1), hdiff₂,
      Matrix.zero_mul, Matrix.zero_mul]
  have hker_r : rankOneOuter3 v₂ w₂ * (1 - rankOneOuter3 v₁ w₁) = 0 := by
    calc
      rankOneOuter3 v₂ w₂ * (1 - rankOneOuter3 v₁ w₁)
          = (rankOneOuter3 v₂ w₂ * (1 - rankOneOuter3 v₁ w₁)) *
              (((1 - rankOneOuter3 v₁ w₁) * (F.val - α.val • 1) + rankOneOuter3 v₁ w₁) *
                ((1 - rankOneOuter3 v₁ w₁) * (F.val - α.val • 1) + rankOneOuter3 v₁ w₁)⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ h₁.2.2.2, Matrix.mul_one]
      _ = 0 := by rw [← Matrix.mul_assoc, hU_r, Matrix.zero_mul]
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hker_r
  exact hleft₂.trans hker_r.symm
/-- Canonical rank-one `α`-eigenline `im(v ⊗ wᵀ)` inside `Fin 3 → k`. -/
def eigenLine3 {k : Type*} [CommRing k] (v w : Fin 3 → k) : Submodule k (Fin 3 → k) :=
  LinearMap.range (Matrix.toLin' (rankOneOuter3 v w))
/-- Complementary rank-two `F`-stable hyperplane `ker(v ⊗ wᵀ)` inside `Fin 3 → k`. -/
def complPlane3 {k : Type*} [CommRing k] (v w : Fin 3 → k) : Submodule k (Fin 3 → k) :=
  LinearMap.ker (Matrix.toLin' (rankOneOuter3 v w))
/-- Canonical `(1, 2)` direct-sum decomposition `k³ = eigenLine3 ⊕ complPlane3`, identification
of `eigenLine3` with `{x | F x = α x}`, and free rank-one equivalence `k ≃ₗ[k] eigenLine3`. -/
theorem eigenLine3_compl_and_equiv {k : Type*} [CommRing k]
    {F : Matrix.GeneralLinearGroup (Fin 3) k} {α : kˣ} {v w : Fin 3 → k}
    (hIso : IsIsolatedSimple3 F α v w) :
    IsCompl (eigenLine3 v w) (complPlane3 v w) ∧
      (∀ x : Fin 3 → k, x ∈ eigenLine3 v w ↔ Matrix.mulVec F.val x = α.val • x) ∧
      Nonempty (k ≃ₗ[k] eigenLine3 v w) := by
  have hproj_mul : ∀ x : Fin 3 → k, Matrix.mulVec (rankOneOuter3 v w) x =
      dotProduct w x • v := fun x ↦ funext fun r ↦ by
    simp only [Matrix.mulVec, dotProduct, rankOneOuter3_apply, Pi.smul_apply, smul_eq_mul,
      Fin.sum_univ_three]
    ring
  have hproj_idem : ∀ x : Fin 3 → k,
      Matrix.mulVec (rankOneOuter3 v w) (Matrix.mulVec (rankOneOuter3 v w) x) =
        Matrix.mulVec (rankOneOuter3 v w) x := fun x ↦ by
    rw [Matrix.mulVec_mulVec, ((rankOneOuter3_trace_and_mul v w v w).2.2 hIso.1).1]
  refine ⟨⟨?_, ?_⟩, fun x ↦ ⟨fun ⟨y, hy⟩ ↦ ?_, fun hFx ↦ ?_⟩, ?_⟩
  · rw [disjoint_iff]
    ext x
    simp only [Submodule.mem_inf, eigenLine3, complPlane3, LinearMap.mem_range, LinearMap.mem_ker,
      Matrix.toLin'_apply, Submodule.mem_bot]
    exact ⟨fun ⟨⟨y, hy⟩, hzy⟩ ↦ by rw [← hy, ← hproj_idem y, hy, hzy],
      fun hx ↦ ⟨⟨0, by rw [hx, Matrix.mulVec_zero]⟩, by rw [hx, Matrix.mulVec_zero]⟩⟩
  · rw [codisjoint_iff]
    ext x
    simp only [Submodule.mem_sup, eigenLine3, complPlane3, LinearMap.mem_range, LinearMap.mem_ker,
      Matrix.toLin'_apply, Submodule.mem_top, iff_true]
    exact ⟨Matrix.mulVec (rankOneOuter3 v w) x, ⟨x, rfl⟩,
      x - Matrix.mulVec (rankOneOuter3 v w) x, by rw [Matrix.mulVec_sub, hproj_idem, sub_self],
      add_sub_cancel _ _⟩
  · change Matrix.mulVec (rankOneOuter3 v w) y = x at hy
    rw [← hy, Matrix.mulVec_mulVec, hIso.2.1, Matrix.smul_mulVec]
  · let Y : Matrix (Fin 3) (Fin 3) k := Matrix.of fun r _ ↦ x r
    have hFY : F.val * Y = α.val • Y := Matrix.ext fun r _ ↦ by
      simpa [Y, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
        congr_fun hFx r
    have hY := left_absorb_of_isIsolatedSimple3 hIso hFY
    exact ⟨x, funext fun r ↦ by
      simpa [Y, Matrix.toLin'_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three] using (congr_fun (congr_fun hY r) 0).symm⟩
  · refine ⟨{ toFun := fun c ↦ ⟨c • v, ⟨c • v, ?_⟩⟩
              map_add' := fun c₁ c₂ ↦ Subtype.ext (add_smul c₁ c₂ v)
              map_smul' := fun r c ↦ Subtype.ext (mul_smul r c v)
              invFun := fun y ↦ dotProduct w y.1
              left_inv := fun c ↦ by simp [dotProduct_smul, hIso.1]
              right_inv := fun y ↦ ?_ }⟩
    · change Matrix.mulVec (rankOneOuter3 v w) (c • v) = c • v
      rw [hproj_mul, dotProduct_smul, hIso.1, smul_eq_mul, mul_one]
    · obtain ⟨z, hz⟩ := y.2
      apply Subtype.ext
      have hz' : Matrix.mulVec (rankOneOuter3 v w) z = y.1 := hz
      calc
        dotProduct w y.1 • v = Matrix.mulVec (rankOneOuter3 v w) y.1 := (hproj_mul y.1).symm
        _ = y.1 := by rw [← hz', hproj_idem]
/-- Constructive diagonalizable Frobenius criterion for `conjGL3 g (diagGL3 (u 0) (u 1) (u 2))`
when `u j - u i` is invertible for all `j ≠ i`. -/
theorem isIsolatedSimple3_conjDiag {k : Type*} [CommRing k]
    (g : Matrix.GeneralLinearGroup (Fin 3) k) (u : Fin 3 → kˣ) (i : Fin 3)
    (hsep : ∀ j : Fin 3, j ≠ i → IsUnit ((u j).val - (u i).val)) :
    IsIsolatedSimple3 (conjGL3 g (diagGL3 (u 0) (u 1) (u 2))) (u i)
      (fun r ↦ g.val r i) (fun c ↦ g.inv i c) := by
  have houter : rankOneOuter3 (fun r ↦ g.val r i) (fun c ↦ g.inv i c) = conjRankOneProj3 g i := by
    ext r c
    fin_cases i
    all_goals simp [rankOneOuter3, conjRankOneProj3, coordProj3, Matrix.mul_apply,
      Fin.sum_univ_three]
  have hdot : dotProduct (fun c ↦ g.inv i c) (fun r ↦ g.val r i) = 1 := by
    simpa [Matrix.mul_apply, dotProduct] using congr_fun (congr_fun g.inv_val i) i
  let D := (diagGL3 (u 0) (u 1) (u 2)).val
  have hDE : D * coordProj3 k i = (u i).val • coordProj3 k i ∧
      coordProj3 k i * D = (u i).val • coordProj3 k i := by
    fin_cases i
    all_goals
      refine ⟨mat3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, mat3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
      all_goals simp [D, diagGL3, coordProj3]
  have hF_val : (conjGL3 g (diagGL3 (u 0) (u 1) (u 2))).val = g.val * D * g.inv := rfl
  refine ⟨hdot, ?_, ?_, ?_⟩
  · rw [houter, hF_val]
    have h : g.val * D * (g.inv * g.val) * coordProj3 k i * g.inv =
        (u i).val • conjRankOneProj3 g i := by
      rw [g.inv_val, Matrix.mul_one, Matrix.mul_assoc g.val D (coordProj3 k i), hDE.1,
        Matrix.mul_smul, Matrix.smul_mul]
      rfl
    simpa only [conjRankOneProj3, Matrix.mul_assoc] using h
  · rw [houter, hF_val]
    have h : g.val * coordProj3 k i * (g.inv * g.val) * D * g.inv =
        (u i).val • conjRankOneProj3 g i := by
      rw [g.inv_val, Matrix.mul_one, Matrix.mul_assoc g.val (coordProj3 k i) D, hDE.2,
        Matrix.mul_smul, Matrix.smul_mul]
      rfl
    simpa only [conjRankOneProj3, Matrix.mul_assoc] using h
  · rw [houter, hF_val]
    let d : Fin 3 → k := fun j ↦ if j = i then 1 else (u j).val - (u i).val
    have hdiag_eq : (1 - coordProj3 k i) * (D - (u i).val • 1) + coordProj3 k i =
        Matrix.diagonal d := by
      fin_cases i
      all_goals
        refine mat3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        all_goals simp [D, d, diagGL3, coordProj3, Matrix.mul_apply, Fin.sum_univ_three]
    have hconj_eq : (1 - conjRankOneProj3 g i) * (g.val * D * g.inv - (u i).val • 1) +
        conjRankOneProj3 g i = g.val * Matrix.diagonal d * g.inv := by
      have h1 : 1 - conjRankOneProj3 g i = g.val * (1 - coordProj3 k i) * g.inv := by
        simp only [conjRankOneProj3, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, g.val_inv]
      have h2 : g.val * D * g.inv - (u i).val • 1 = g.val * (D - (u i).val • 1) * g.inv := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, g.val_inv]
      rw [h1, h2, ← hdiag_eq]
      have hm : g.val * (1 - coordProj3 k i) * (g.inv * g.val) * (D - (u i).val • 1) * g.inv +
          g.val * coordProj3 k i * g.inv =
          g.val * ((1 - coordProj3 k i) * (D - (u i).val • 1) + coordProj3 k i) * g.inv := by
        rw [g.inv_val, Matrix.mul_one]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      simpa only [conjRankOneProj3, Matrix.mul_assoc] using hm
    have hdet_eq : ((1 - conjRankOneProj3 g i) * (g.val * D * g.inv - (u i).val • 1) +
        conjRankOneProj3 g i).det = (Matrix.diagonal d).det := by
      rw [hconj_eq, Matrix.det_mul, Matrix.det_mul, mul_comm (Matrix.det g.val), mul_assoc,
        ← Matrix.det_mul, g.val_inv, Matrix.det_one, mul_one]
    have hd_unit : ∀ j : Fin 3, IsUnit (d j) := fun j ↦ by
      by_cases hji : j = i
      · simp only [d, hji, ↓reduceIte, isUnit_one]
      · simp only [d, hji, ↓reduceIte]
        exact hsep j hji
    rw [hdet_eq, Matrix.det_diagonal, Fin.prod_univ_three]
    exact ((hd_unit 0).mul (hd_unit 1)).mul (hd_unit 2)

/-! ### 3. Split Taylor-Wiles Primes at Level `ℓ^N` and the Tame Diamond Group `Δ_{Q_N}` -/

/-- Split Taylor-Wiles auxiliary prime specification at residual coefficient ring `k`. -/
@[scoped ext] structure SplitAuxPrime3 (k : Type*) [CommRing k] where
  /-- Absolute norm `Nm(w) = |k(w)|` of the split place `w`. -/
  normNat : ℕ
  /-- Unramified residual Frobenius image `r̄(Frob_w) ∈ GL₃(k)`. -/
  frob : Matrix.GeneralLinearGroup (Fin 3) k
  /-- Selected isolated simple eigenvalue `α_w ∈ kˣ` of `r̄(Frob_w)`. -/
  eigval : kˣ
  /-- Generating `α_w`-eigenvector `v_w ∈ k³`. -/
  eigvec : Fin 3 → k
  /-- Dual `α_w`-eigencovector `ϕ_w ∈ (k³)*` normalized by `ϕ_w ⬝ᵥ v_w = 1`. -/
  covec : Fin 3 → k
/-- Rank-one spectral projector `π_w = v_w ⊗ ϕ_wᵀ` attached to `w : SplitAuxPrime3 k`. -/
def auxProj3 {k : Type*} [CommRing k] (w : SplitAuxPrime3 k) : Matrix (Fin 3) (Fin 3) k :=
  rankOneOuter3 w.eigvec w.covec
/-- Simp entrywise formula for `auxProj3 w`. -/
@[scoped simp] theorem auxProj3_apply {k : Type*} [CommRing k]
    (w : SplitAuxPrime3 k) (r c : Fin 3) : auxProj3 w r c = w.eigvec r * w.covec c := rfl
/-- Thorne's level-`ℓ^N` split Taylor-Wiles prime predicate (`Nm(w) ≡ 1 (mod ℓ^N)`, `N ≥ 1`). -/
def IsSplitAuxPrime3 {k : Type*} [CommRing k] (ℓ N : ℕ) (w : SplitAuxPrime3 k) : Prop :=
  Nat.Prime w.normNat ∧ 1 ≤ N ∧ ℓ ^ N ∣ w.normNat - 1 ∧
    IsIsolatedSimple3 w.frob w.eigval w.eigvec w.covec
/-- Rank-one idempotence of `auxProj3 w` and level-lowering monotonicity `1 ≤ M ≤ N`. -/
theorem isSplitAuxPrime3_proj_and_level_mono {k : Type*} [CommRing k] {ℓ N M : ℕ}
    {w : SplitAuxPrime3 k} (hw : IsSplitAuxPrime3 ℓ N w) (hM1 : 1 ≤ M) (hMN : M ≤ N) :
    IsRankOneProj3 (auxProj3 w) ∧ IsSplitAuxPrime3 ℓ M w :=
  ⟨(rankOneOuter3_trace_and_mul w.eigvec w.covec w.eigvec w.covec).2.2 hw.2.2.2.1,
    ⟨hw.1, hM1, dvd_trans (Nat.pow_dvd_pow ℓ hMN) hw.2.2.1, hw.2.2.2⟩⟩

/-- Canonical quotient homomorphism from cyclic tame inertia `ZMod m` onto `ZMod (ℓ ^ N)`. -/
def tameInertiaQuotHom (ℓ N m : ℕ) (hdvd : ℓ ^ N ∣ m) : ZMod m →+* ZMod (ℓ ^ N) :=
  ZMod.castHom hdvd (ZMod (ℓ ^ N))
/-- Every valid `SplitAuxPrime3` admits a surjective tame inertia quotient onto `ZMod (ℓ ^ N)`. -/
theorem tameInertiaQuotHom_surjective_of_split {k : Type*} [CommRing k] {ℓ N : ℕ}
    {w : SplitAuxPrime3 k} (hw : IsSplitAuxPrime3 ℓ N w) :
    1 ≤ w.normNat ∧ Function.Surjective (tameInertiaQuotHom ℓ N (w.normNat - 1) hw.2.2.1) :=
  ⟨hw.1.one_le, ZMod.castHom_surjective hw.2.2.1⟩

/-- Standard `i`-th coordinate generator `e_i` of the tame diamond group `Fin q → ZMod (ℓ ^ N)`. -/
def diamondBasisGen (ℓ N q : ℕ) (i : Fin q) : Fin q → ZMod (ℓ ^ N) := Pi.single i 1
/-- Exact cardinality `ℓ ^ (N * q)`, exponent `ℓ ^ N` annihilation, and coordinate basis
expansion of the tame diamond group `Δ_{Q_N} = Fin q → ZMod (ℓ ^ N)`. -/
theorem tameDiamond_card_exp_and_decomp {ℓ : ℕ} (hℓ : 0 < ℓ) (N q : ℕ)
    (x : Fin q → ZMod (ℓ ^ N)) :
    have : NeZero (ℓ ^ N) := ⟨Nat.pos_iff_ne_zero.mp (Nat.pow_pos hℓ)⟩
    Fintype.card (Fin q → ZMod (ℓ ^ N)) = ℓ ^ (N * q) ∧
      (ℓ ^ N) • x = 0 ∧
      x = ∑ i : Fin q, (x i).val • diamondBasisGen ℓ N q i := by
  let _inst : NeZero (ℓ ^ N) := ⟨Nat.pos_iff_ne_zero.mp (Nat.pow_pos hℓ)⟩
  refine ⟨by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul], ?_, ?_⟩
  · ext i
    change (ℓ ^ N) • x i = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  · ext j
    simp only [Finset.sum_apply, Pi.smul_apply, diamondBasisGen]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij.symm]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))

/-- Canonical augmentation `k`-algebra homomorphism `ε : k[Δ_{Q_N}] →ₐ[k] k`. -/
noncomputable def diamondAugHom (k : Type*) [CommRing k] (ℓ N q : ℕ) :
    AddMonoidAlgebra k (Fin q → ZMod (ℓ ^ N)) →ₐ[k] k :=
  AddMonoidAlgebra.lift k k (Fin q → ZMod (ℓ ^ N)) 1
/-- Augmentation ideal `𝔞_{Q_N} = ker(ε)` in `AddMonoidAlgebra k (Fin q → ZMod (ℓ ^ N))`. -/
noncomputable def diamondAugIdeal (k : Type*) [CommRing k] (ℓ N q : ℕ) :
    Ideal (AddMonoidAlgebra k (Fin q → ZMod (ℓ ^ N))) :=
  RingHom.ker (diamondAugHom k ℓ N q).toRingHom
/-- `i`-th augmentation generator `[e_i] - 1` of `diamondAugIdeal k ℓ N q`. -/
noncomputable def diamondAugGen (k : Type*) [CommRing k] (ℓ N q : ℕ) (i : Fin q) :
    AddMonoidAlgebra k (Fin q → ZMod (ℓ ^ N)) :=
  AddMonoidAlgebra.single (diamondBasisGen ℓ N q i) 1 - 1
/-- Simp evaluation of `diamondAugHom` on basis elements `AddMonoidAlgebra.single x c`. -/
@[scoped simp] theorem diamondAugHom_single {k : Type*} [CommRing k] (ℓ N q : ℕ)
    (x : Fin q → ZMod (ℓ ^ N)) (c : k) :
    diamondAugHom k ℓ N q (AddMonoidAlgebra.single x c) = c := by simp [diamondAugHom]
/-- Exact `q`-generator presentation of `diamondAugIdeal k ℓ N q` by `{[e_i] - 1 | i : Fin q}`. -/
theorem diamondAugIdeal_eq_span_gens (k : Type*) [CommRing k] {ℓ : ℕ} (hℓ : 0 < ℓ) (N q : ℕ) :
    diamondAugIdeal k ℓ N q = Ideal.span (Set.range (diamondAugGen k ℓ N q)) := by
  let J := Ideal.span (Set.range (diamondAugGen k ℓ N q))
  apply le_antisymm
  · intro f hf
    rw [diamondAugIdeal, RingHom.mem_ker] at hf
    change diamondAugHom k ℓ N q f = 0 at hf
    have h0_mem : AddMonoidAlgebra.single (0 : Fin q → ZMod (ℓ ^ N)) (1 : k) - 1 ∈ J := by
      change (1 : AddMonoidAlgebra k (Fin q → ZMod (ℓ ^ N))) - 1 ∈ J
      rw [sub_self]
      exact J.zero_mem
    have hadd_mem : ∀ a b : Fin q → ZMod (ℓ ^ N),
        AddMonoidAlgebra.single a (1 : k) - 1 ∈ J →
        AddMonoidAlgebra.single b (1 : k) - 1 ∈ J →
        AddMonoidAlgebra.single (a + b) (1 : k) - 1 ∈ J := fun a b ha hb ↦ by
      have hprod : AddMonoidAlgebra.single (a + b) (1 : k) - 1 =
          (AddMonoidAlgebra.single a (1 : k) - 1) * AddMonoidAlgebra.single b 1 +
            (AddMonoidAlgebra.single b (1 : k) - 1) := by
        rw [sub_mul, one_mul, AddMonoidAlgebra.single_mul_single, one_mul]
        abel
      exact hprod ▸ J.add_mem (J.mul_mem_right _ ha) hb
    have hpow_mem : ∀ (g : Fin q → ZMod (ℓ ^ N)), AddMonoidAlgebra.single g (1 : k) - 1 ∈ J →
        ∀ m : ℕ, AddMonoidAlgebra.single (m • g) (1 : k) - 1 ∈ J := fun g hg m ↦ by
      induction m with
      | zero =>
        rw [zero_smul]
        exact h0_mem
      | succ m ih =>
        rw [add_smul, one_smul]
        exact hadd_mem (m • g) g ih hg
    have hsum_mem : ∀ (s : Finset (Fin q)) (F : Fin q → (Fin q → ZMod (ℓ ^ N))),
        (∀ i ∈ s, AddMonoidAlgebra.single (F i) (1 : k) - 1 ∈ J) →
        AddMonoidAlgebra.single (∑ i ∈ s, F i) (1 : k) - 1 ∈ J := by
      classical
      intro s F hs
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty]
        exact h0_mem
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact hadd_mem (F a) (∑ i ∈ s, F i) (hs a (Finset.mem_insert_self a s))
          (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))
    have hall_g : ∀ x : Fin q → ZMod (ℓ ^ N), AddMonoidAlgebra.single x (1 : k) - 1 ∈ J := by
      intro x
      rw [(tameDiamond_card_exp_and_decomp hℓ N q x).2.2]
      exact hsum_mem Finset.univ _ fun i _ ↦
        hpow_mem (diamondBasisGen ℓ N q i) (Ideal.subset_span ⟨i, rfl⟩) (x i).val
    have hmod_aug : ∀ p : AddMonoidAlgebra k (Fin q → ZMod (ℓ ^ N)),
        p - AddMonoidAlgebra.single 0 (diamondAugHom k ℓ N q p) ∈ J := fun p ↦ by
      refine AddMonoidAlgebra.induction_on
        (motive := fun q_alg ↦ q_alg - AddMonoidAlgebra.single 0 (diamondAugHom k ℓ N q q_alg) ∈ J)
        p ?_ ?_ ?_
      · intro x
        change AddMonoidAlgebra.single x (1 : k) -
          AddMonoidAlgebra.single 0 (diamondAugHom k ℓ N q (AddMonoidAlgebra.single x 1)) ∈ J
        rw [diamondAugHom_single]
        exact hall_g x
      · intro p₁ p₂ hp₁ hp₂
        rw [map_add, AddMonoidAlgebra.single_add]
        have hsplit : p₁ + p₂ - (AddMonoidAlgebra.single 0 (diamondAugHom k ℓ N q p₁) +
            AddMonoidAlgebra.single 0 (diamondAugHom k ℓ N q p₂)) =
            (p₁ - AddMonoidAlgebra.single 0 (diamondAugHom k ℓ N q p₁)) +
              (p₂ - AddMonoidAlgebra.single 0 (diamondAugHom k ℓ N q p₂)) := by abel
        exact hsplit ▸ J.add_mem hp₁ hp₂
      · intro r p₁ hp₁
        have hsmul : r • p₁ - AddMonoidAlgebra.single 0 (diamondAugHom k ℓ N q (r • p₁)) =
            algebraMap k (AddMonoidAlgebra k (Fin q → ZMod (ℓ ^ N))) r *
              (p₁ - AddMonoidAlgebra.single 0 (diamondAugHom k ℓ N q p₁)) := by
          rw [map_smul, ← Algebra.smul_def, smul_sub]
          simp [Algebra.smul_def, AddMonoidAlgebra.single_mul_single]
        exact hsmul ▸ J.mul_mem_left _ hp₁
    have hf_mem := hmod_aug f
    rw [hf, AddMonoidAlgebra.single_zero, sub_zero] at hf_mem
    exact hf_mem
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, diamondAugIdeal, RingHom.mem_ker]
    change diamondAugHom k ℓ N q (diamondAugGen k ℓ N q i) = 0
    simp [diamondAugGen]

/-! ### 4. Local Frobenius-Projector Evaluation and Single-Prime Dual Selmer Rank Drop -/

/-- Local Taylor-Wiles Frobenius-projector linear functional `ψ ↦ tr(loc(ψ) · P)` on `D`. -/
def frobProjFunctional3 {k D : Type*} [CommRing k] [AddCommGroup D] [Module k D]
    (loc : D →ₗ[k] Matrix (Fin 3) (Fin 3) k) (P : Matrix (Fin 3) (Fin 3) k) : D →ₗ[k] k where
  toFun ψ := adjTracePair3 (loc ψ) P
  map_add' ψ₁ ψ₂ := by simp [adjTracePair3, Matrix.add_mul]
  map_smul' c ψ := by simp [adjTracePair3]
/-- Simp evaluation of `frobProjFunctional3 loc P ψ`. -/
@[scoped simp] theorem frobProjFunctional3_apply {k D : Type*} [CommRing k]
    [AddCommGroup D] [Module k D] (loc : D →ₗ[k] Matrix (Fin 3) (Fin 3) k)
    (P : Matrix (Fin 3) (Fin 3) k) (ψ : D) :
    frobProjFunctional3 loc P ψ = adjTracePair3 (loc ψ) P := rfl
/-- Single-prime restricted dual Selmer subspace `U ⊓ ker(frobProjFunctional3 loc P)`. -/
def dualSelmerStep3 {k D : Type*} [CommRing k] [AddCommGroup D] [Module k D]
    (loc : D →ₗ[k] Matrix (Fin 3) (Fin 3) k) (P : Matrix (Fin 3) (Fin 3) k)
    (U : Submodule k D) : Submodule k D := U ⊓ LinearMap.ker (frobProjFunctional3 loc P)
/-- Simp membership characterization for `dualSelmerStep3 loc P U`. -/
@[scoped simp] theorem mem_dualSelmerStep3_iff {k D : Type*} [CommRing k]
    [AddCommGroup D] [Module k D] (loc : D →ₗ[k] Matrix (Fin 3) (Fin 3) k)
    (P : Matrix (Fin 3) (Fin 3) k) (U : Submodule k D) (ψ : D) :
    ψ ∈ dualSelmerStep3 loc P U ↔ ψ ∈ U ∧ frobProjFunctional3 loc P ψ = 0 := Iff.rfl

/-- Thorne's spectral-projector non-vanishing theorem (full `M₃(k)` and traceless `𝔰𝔩₃(k)`). -/
theorem exists_proj_trace_ne_zero_of_span {k ι : Type*} [CommRing k]
    (P : ι → Matrix (Fin 3) (Fin 3) k) (X : Matrix (Fin 3) (Fin 3) k) (hX : X ≠ 0) :
    (Submodule.span k (Set.range P) = ⊤ → ∃ j : ι, adjTracePair3 X (P j) ≠ 0) ∧
      (X ∈ tracelessSubmod3 k →
        Submodule.span k (Set.range P) ⊔
          LinearMap.range (Algebra.linearMap k (Matrix (Fin 3) (Fin 3) k)) = ⊤ →
        ∃ j : ι, adjTracePair3 X (P j) ≠ 0) := by
  have hnot_all_zero : ¬ (∀ Y : Matrix (Fin 3) (Fin 3) k, adjTracePair3 X Y = 0) :=
    fun hall ↦ hX ((adjTracePair3_invariance_and_nondeg (polId3 k) X 0).2.2 (fun i j ↦ hall _))
  have hspan_zero : (∀ j : ι, adjTracePair3 X (P j) = 0) →
      ∀ Z ∈ Submodule.span k (Set.range P), adjTraceBilin3 k X Z = 0 := by
    intro hnone Z hZ
    refine Submodule.span_induction (p := fun M _ ↦ adjTraceBilin3 k X M = 0) ?_
      (map_zero (adjTraceBilin3 k X)) ?_ ?_ hZ
    · rintro _ ⟨j, rfl⟩
      exact hnone j
    · intro M₁ M₂ _ _ h₁ h₂
      rw [map_add, h₁, h₂, add_zero]
    · intro a M _ hM
      rw [map_smul, hM, smul_zero]
  refine ⟨?_, ?_⟩
  · intro hspan
    by_contra hnone
    have hnone' : ∀ j : ι, adjTracePair3 X (P j) = 0 := fun j ↦ by
      by_contra hj
      exact hnone ⟨j, hj⟩
    exact hnot_all_zero fun Y ↦ hspan_zero hnone' Y (hspan.symm ▸ Submodule.mem_top)
  · intro hXtr hspan
    by_contra hnone
    have hnone' : ∀ j : ι, adjTracePair3 X (P j) = 0 := fun j ↦ by
      by_contra hj
      exact hnone ⟨j, hj⟩
    apply hnot_all_zero
    intro Y
    have hY : Y ∈ Submodule.span k (Set.range P) ⊔
        LinearMap.range (Algebra.linearMap k (Matrix (Fin 3) (Fin 3) k)) :=
      hspan.symm ▸ Submodule.mem_top
    rw [Submodule.mem_sup] at hY
    rcases hY with ⟨Z, hZ, _, ⟨c, rfl⟩, rfl⟩
    have hsc : Algebra.linearMap k (Matrix (Fin 3) (Fin 3) k) c = c • 1 :=
      Algebra.algebraMap_eq_smul_one c
    have hW0 : adjTraceBilin3 k X (Algebra.linearMap k (Matrix (Fin 3) (Fin 3) k) c) = 0 := by
      change (X * Algebra.linearMap k (Matrix (Fin 3) (Fin 3) k) c).trace = 0
      rw [hsc, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
        (mem_tracelessSubmod3_iff X).mp hXtr, smul_zero]
    change adjTraceBilin3 k X (Z + Algebra.linearMap k (Matrix (Fin 3) (Fin 3) k) c) = 0
    rw [map_add, hspan_zero hnone' Z hZ, hW0, add_zero]

/-- Single-prime dual Selmer rank drop: if `ψ ∈ U` has `frobProjFunctional3 loc P ψ ≠ 0`, then
`dualSelmerStep3 loc P U < U` with dimension drop `finrank(dualSelmerStep3) + 1 = finrank(U)`. -/
theorem finrank_dualSelmerStep3_add_one {k D : Type*} [Field k] [AddCommGroup D] [Module k D]
    [FiniteDimensional k D] (loc : D →ₗ[k] Matrix (Fin 3) (Fin 3) k)
    (P : Matrix (Fin 3) (Fin 3) k) (U : Submodule k D) {ψ : D} (hψU : ψ ∈ U)
    (hψ_ne : frobProjFunctional3 loc P ψ ≠ 0) :
    dualSelmerStep3 loc P U < U ∧
      Module.finrank k (dualSelmerStep3 loc P U) + 1 = Module.finrank k U := by
  have hlt : dualSelmerStep3 loc P U < U :=
    lt_of_le_of_ne inf_le_left fun heq ↦
      hψ_ne ((mem_dualSelmerStep3_iff loc P U ψ).mp (heq.symm ▸ hψU)).2
  let φ : U →ₗ[k] k := (frobProjFunctional3 loc P).domRestrict U
  have hsurj : LinearMap.range φ = ⊤ := eq_top_iff.mpr fun a _ ↦
    ⟨(a * (frobProjFunctional3 loc P ψ)⁻¹) • ⟨ψ, hψU⟩, by
      simp only [φ, LinearMap.domRestrict_apply, map_smul, smul_eq_mul]
      rw [mul_assoc, inv_mul_cancel₀ hψ_ne, mul_one]⟩
  have hrange_rk : Module.finrank k (LinearMap.range φ) = 1 := by
    rw [hsurj, finrank_top, Module.finrank_self]
  let e : LinearMap.ker φ ≃ₗ[k] dualSelmerStep3 loc P U :=
    { toFun := fun x ↦ ⟨x.1.1, ⟨x.1.2, x.2⟩⟩, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl, invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hker_rk := LinearEquiv.finrank_eq e
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  exact ⟨hlt, by omega⟩

/-! ### 5. Thorne Proposition 4.4: Inductive Adequate Chebotarev Dual Selmer Killing -/

/-- Candidate Chebotarev supply of split Taylor-Wiles primes and Frobenius evaluations on `D`. -/
@[scoped ext] structure ChebotarevSupply3 (k D : Type*) [CommRing k]
    [AddCommGroup D] [Module k D] where
  /-- Cardinality of the candidate split Taylor-Wiles prime pool. -/
  numCand : ℕ
  /-- Indexed family of candidate split Taylor-Wiles primes. -/
  candPrime : Fin numCand → SplitAuxPrime3 k
  /-- Local Frobenius cocycle evaluation linear maps `D →ₗ[k] M₃(k)` at each candidate prime. -/
  locMap : Fin numCand → (D →ₗ[k] Matrix (Fin 3) (Fin 3) k)
/-- Projected Frobenius functional `D →ₗ[k] k` at index `j` of `S : ChebotarevSupply3 k D`. -/
def supplyFunctional3 {k D : Type*} [CommRing k] [AddCommGroup D] [Module k D]
    (S : ChebotarevSupply3 k D) (j : Fin S.numCand) : D →ₗ[k] k :=
  frobProjFunctional3 (S.locMap j) (auxProj3 (S.candPrime j))
/-- Simp formula for `supplyFunctional3 S j ψ`. -/
@[scoped simp] theorem supplyFunctional3_apply {k D : Type*} [CommRing k]
    [AddCommGroup D] [Module k D] (S : ChebotarevSupply3 k D) (j : Fin S.numCand) (ψ : D) :
    supplyFunctional3 S j ψ = frobProjFunctional3 (S.locMap j) (auxProj3 (S.candPrime j)) ψ := rfl
/-- Adequate Chebotarev supply predicate separating every nonzero `ψ ∈ D` at level `ℓ^N`. -/
def IsAdequateSupply3 {k D : Type*} [CommRing k] [AddCommGroup D] [Module k D]
    (ℓ N : ℕ) (S : ChebotarevSupply3 k D) : Prop :=
  2 ≤ S.numCand ∧ (∀ j : Fin S.numCand, IsSplitAuxPrime3 ℓ N (S.candPrime j)) ∧
    ∀ ψ : D, ψ ≠ 0 → ∃ j : Fin S.numCand, supplyFunctional3 S j ψ ≠ 0
/-- GHTT adequacy producer for `IsAdequateSupply3` from projector spanning modulo `k · I₃`. -/
theorem isAdequateSupply3_of_projector_span {k D : Type*} [CommRing k] [AddCommGroup D] [Module k D]
    {ℓ N : ℕ} (S : ChebotarevSupply3 k D) (ev : D →ₗ[k] Matrix (Fin 3) (Fin 3) k)
    (h2 : 2 ≤ S.numCand) (hsplit : ∀ j : Fin S.numCand, IsSplitAuxPrime3 ℓ N (S.candPrime j))
    (hloc : ∀ j : Fin S.numCand, S.locMap j = ev) (hinj : Function.Injective ev)
    (htr : ∀ ψ : D, ev ψ ∈ tracelessSubmod3 k)
    (hspan : Submodule.span k (Set.range (fun j ↦ auxProj3 (S.candPrime j))) ⊔
      LinearMap.range (Algebra.linearMap k (Matrix (Fin 3) (Fin 3) k)) = ⊤) :
    IsAdequateSupply3 ℓ N S := by
  refine ⟨h2, hsplit, fun ψ hψ ↦ ?_⟩
  have hev_ne : ev ψ ≠ 0 := fun hz ↦ hψ (hinj (hz.trans (map_zero ev).symm))
  obtain ⟨j, hj⟩ :=
    (exists_proj_trace_ne_zero_of_span (fun j ↦ auxProj3 (S.candPrime j)) (ev ψ) hev_ne).2
      (htr ψ) hspan
  exact ⟨j, by simpa [supplyFunctional3, hloc j, frobProjFunctional3] using hj⟩
/-- Auxiliary `q`-element Taylor-Wiles prime family on a dual Selmer space `D`. -/
@[scoped ext] structure AuxPrimeFamily3 (k D : Type*) [CommRing k]
    [AddCommGroup D] [Module k D] (q : ℕ) where
  /-- Chosen `q`-tuple of split Taylor-Wiles primes. -/
  primeAt : Fin q → SplitAuxPrime3 k
  /-- Local Frobenius evaluation maps at the `q` chosen primes. -/
  locAt : Fin q → (D →ₗ[k] Matrix (Fin 3) (Fin 3) k)
/-- Bundled joint Frobenius-projector evaluation map `D →ₗ[k] (Fin q → k)` of `Q`. -/
def familyEvalMap3 {k D : Type*} [CommRing k] [AddCommGroup D] [Module k D] {q : ℕ}
    (Q : AuxPrimeFamily3 k D q) : D →ₗ[k] (Fin q → k) :=
  LinearMap.pi fun i ↦ frobProjFunctional3 (Q.locAt i) (auxProj3 (Q.primeAt i))
/-- Joint dual Selmer subspace `H¹_{ℒ^⊥}(G_{F⁺, S ∪ Q_N}, ad r̄(1)) = ker(familyEvalMap3 Q)`. -/
def jointDualSelmer3 {k D : Type*} [CommRing k] [AddCommGroup D] [Module k D] {q : ℕ}
    (Q : AuxPrimeFamily3 k D q) : Submodule k D := LinearMap.ker (familyEvalMap3 Q)
/-- Simp characterization of membership in `jointDualSelmer3 Q`. -/
@[scoped simp] theorem mem_jointDualSelmer3_iff {k D : Type*} [CommRing k]
    [AddCommGroup D] [Module k D] {q : ℕ} (Q : AuxPrimeFamily3 k D q) (ψ : D) :
    ψ ∈ jointDualSelmer3 Q ↔
      ∀ i : Fin q, frobProjFunctional3 (Q.locAt i) (auxProj3 (Q.primeAt i)) ψ = 0 := by
  simp [jointDualSelmer3, familyEvalMap3, funext_iff]
/-- Predicate that `Q : AuxPrimeFamily3 k D q` consists of `q` pairwise distinct level-`ℓ^N` split
Taylor-Wiles primes annihilating the dual Selmer space (`jointDualSelmer3 Q = ⊥`). -/
def IsKilledAuxFamily3 {k D : Type*} [CommRing k] [AddCommGroup D] [Module k D]
    (ℓ N : ℕ) {q : ℕ} (Q : AuxPrimeFamily3 k D q) : Prop :=
  (∀ i : Fin q, IsSplitAuxPrime3 ℓ N (Q.primeAt i)) ∧
    Function.Injective Q.primeAt ∧ jointDualSelmer3 Q = ⊥

private theorem finset_killing_step {k D : Type*} [Field k] [AddCommGroup D] [Module k D]
    [FiniteDimensional k D] {ℓ N : ℕ} {S : ChebotarevSupply3 k D}
    (hS : IsAdequateSupply3 ℓ N S) :
    ∀ m ≤ S.numCand, ∃ J : Finset (Fin S.numCand), J.card = m ∧
      (J.inf (fun j ↦ LinearMap.ker (supplyFunctional3 S j)) = ⊥ ∨
        Module.finrank k ↥(J.inf (fun j ↦ LinearMap.ker (supplyFunctional3 S j))) + m =
          Module.finrank k D) := by
  intro m hm
  induction m with
  | zero => exact ⟨∅, Finset.card_empty, Or.inr (by rw [Finset.inf_empty, finrank_top, add_zero])⟩
  | succ m ih =>
    obtain ⟨J, hJcard, hJinv⟩ := ih (Nat.le_of_succ_le hm)
    let U : Submodule k D := J.inf (fun j ↦ LinearMap.ker (supplyFunctional3 S j))
    by_cases hUbot : U = ⊥
    · have hlt : J.card < (Finset.univ : Finset (Fin S.numCand)).card := by
        rw [hJcard, Finset.card_univ, Fintype.card_fin]
        exact hm
      obtain ⟨j₀, _, hj₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      refine ⟨insert j₀ J, Finset.card_insert_of_notMem hj₀_not ▸ congr_arg Nat.succ hJcard,
        Or.inl ?_⟩
      rw [Finset.inf_insert]
      change LinearMap.ker (supplyFunctional3 S j₀) ⊓ U = ⊥
      rw [hUbot, inf_bot_eq]
    · have hJrk : Module.finrank k U + m = Module.finrank k D := hJinv.resolve_left hUbot
      obtain ⟨ψ, hψU, hψ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hUbot
      obtain ⟨j₀, hj₀_ne⟩ := hS.2.2 ψ hψ0
      have hj₀_not : j₀ ∉ J := fun hj₀J ↦ hj₀_ne ((Submodule.mem_finsetInf.mp hψU) j₀ hj₀J)
      refine ⟨insert j₀ J, Finset.card_insert_of_notMem hj₀_not ▸ congr_arg Nat.succ hJcard,
        Or.inr ?_⟩
      have hinf_eq : (insert j₀ J).inf (fun j ↦ LinearMap.ker (supplyFunctional3 S j)) =
          dualSelmerStep3 (S.locMap j₀) (auxProj3 (S.candPrime j₀)) U := by
        rw [Finset.inf_insert, inf_comm]
        rfl
      have hdrop :=
        (finrank_dualSelmerStep3_add_one (S.locMap j₀) (auxProj3 (S.candPrime j₀)) U hψU hj₀_ne).2
      rw [hinf_eq]
      omega

/-- Automatic rank bound: an adequate Chebotarev supply on `D` has `finrank k D ≤ S.numCand`. -/
theorem finrank_le_numCand_of_isAdequateSupply3 {k D : Type*} [Field k] [AddCommGroup D]
    [Module k D] [FiniteDimensional k D] {ℓ N : ℕ} {S : ChebotarevSupply3 k D}
    (hS : IsAdequateSupply3 ℓ N S) : Module.finrank k D ≤ S.numCand := by
  have hker : LinearMap.ker (LinearMap.pi (supplyFunctional3 S)) = ⊥ := eq_bot_iff.mpr fun ψ hψ ↦ by
    rw [Submodule.mem_bot]
    by_contra hne
    obtain ⟨j, hj⟩ := hS.2.2 ψ hne
    exact hj (congr_fun (LinearMap.mem_ker.mp hψ) j)
  have hrn := LinearMap.finrank_range_add_finrank_ker (LinearMap.pi (supplyFunctional3 S))
  rw [hker, finrank_bot, add_zero] at hrn
  have hle := Submodule.finrank_le (LinearMap.range (LinearMap.pi (supplyFunctional3 S)))
  rw [Module.finrank_fin_fun] at hle
  omega

/-- Thorne Proposition 4.4 (J. Inst. Math. Jussieu 11, 2012): for balanced Selmer dimension
`q ≥ finrank_k(D)` and adequate Chebotarev supply `S` with `q ≤ S.numCand`, there exists a split
family `Q : AuxPrimeFamily3 k D q` of `q` distinct primes with `jointDualSelmer3 Q = ⊥`. -/
theorem thorne_prop44_exists_split_auxPrimeFamily3 {k D : Type*} [Field k] [AddCommGroup D]
    [Module k D] [FiniteDimensional k D] {ℓ N q : ℕ} {S : ChebotarevSupply3 k D}
    (hS : IsAdequateSupply3 ℓ N S) (hinj : Function.Injective S.candPrime)
    (hd : Module.finrank k D ≤ q) (hq : q ≤ S.numCand) :
    ∃ Q : AuxPrimeFamily3 k D q,
      IsKilledAuxFamily3 ℓ N Q ∧
        (∀ i : Fin q, IsRankOneProj3 (auxProj3 (Q.primeAt i))) ∧
        (∀ i : Fin q, ∃ j : Fin S.numCand,
          Q.primeAt i = S.candPrime j ∧ Q.locAt i = S.locMap j) := by
  obtain ⟨J, hJcard, hJinv⟩ := finset_killing_step hS q hq
  let U : Submodule k D := J.inf (fun j ↦ LinearMap.ker (supplyFunctional3 S j))
  have hU_bot : U = ⊥ := by
    rcases hJinv with hbot | hrk
    · exact hbot
    · change Module.finrank k U + q = Module.finrank k D at hrk
      have hrk0 : Module.finrank k U = 0 := by omega
      exact Submodule.finrank_eq_zero.mp hrk0
  let emb := J.orderEmbOfFin hJcard
  let Q : AuxPrimeFamily3 k D q := ⟨fun i ↦ S.candPrime (emb i), fun i ↦ S.locMap (emb i)⟩
  refine ⟨Q, ⟨fun i ↦ hS.2.1 (emb i), hinj.comp emb.injective, ?_⟩,
    fun i ↦ (isSplitAuxPrime3_proj_and_level_mono (hS.2.1 (emb i)) (hS.2.1 (emb i)).2.1
      (le_refl N)).1, fun i ↦ ⟨emb i, rfl, rfl⟩⟩
  rw [eq_bot_iff]
  intro ψ hψ
  rw [Submodule.mem_bot]
  have hψU : ψ ∈ U := by
    rw [Submodule.mem_finsetInf]
    intro j hj
    have hj_range : j ∈ Set.range emb := Finset.range_orderEmbOfFin J hJcard ▸ hj
    obtain ⟨i, rfl⟩ := hj_range
    exact (mem_jointDualSelmer3_iff Q ψ).mp hψ i
  rw [hU_bot, Submodule.mem_bot] at hψU
  exact hψU

/-- Exact Finset cardinality `q` of `Q_N` and linear bijectivity `D ≃ k^q` of `familyEvalMap3 Q`
when the balanced Selmer dimension satisfies `Module.finrank k D = q`. -/
theorem thorne_prop44_card_and_bijective_eval {k D : Type*} [Field k] [AddCommGroup D]
    [Module k D] [FiniteDimensional k D] {ℓ N q : ℕ} {Q : AuxPrimeFamily3 k D q}
    (hQ : IsKilledAuxFamily3 ℓ N Q) :
    (Finset.univ.map ⟨Q.primeAt, hQ.2.1⟩).card = q ∧
      Function.Injective (familyEvalMap3 Q) ∧
      (Module.finrank k D = q → Function.Bijective (familyEvalMap3 Q)) := by
  have hinj_ev : Function.Injective (familyEvalMap3 Q) := LinearMap.ker_eq_bot.mp hQ.2.2
  refine ⟨by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin], hinj_ev, fun hdim ↦
    ⟨hinj_ev, ?_⟩⟩
  rw [← LinearMap.range_eq_top]
  have hrn := LinearMap.finrank_range_add_finrank_ker (familyEvalMap3 Q)
  have hker_zero : LinearMap.ker (familyEvalMap3 Q) = ⊥ := hQ.2.2
  rw [hker_zero, finrank_bot, add_zero, hdim] at hrn
  exact Submodule.eq_top_of_finrank_eq (hrn.trans (Module.finrank_fin_fun (R := k) (n := q)).symm)

/-! ### 6. Closed Ground Realizations at `ℓ = 11` (`N = 1, 2`) and `ℓ = 13` (`N = 1`) -/

/-- Closed neutral-component polarized element in `PolElem3 (ZMod 11)`. -/
def groundPolEven11 : PolElem3 (ZMod 11) := ⟨upperUnitriGL3 1 2, ⟨3, 4, rfl, rfl⟩, 0⟩
/-- Closed odd-coset polarized element in `PolElem3 (ZMod 13)`. -/
def groundPolOdd13 : PolElem3 (ZMod 13) := ⟨upperUnitriGL3 2 3, ⟨2, 7, rfl, rfl⟩, 1⟩
/-- Ground verification exercising every field of `groundPolEven11` and `groundPolOdd13`. -/
theorem groundPolElem3_verified :
    groundPolEven11.mat.val 0 1 = 1 ∧ (polMultiplier3 groundPolEven11).val = 3 ∧
      groundPolOdd13.mat.val 1 2 = 3 ∧ (polMultiplier3 groundPolOdd13).val = 11 := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp [groundPolOdd13, polMultiplier3]
  rfl

/-- First split Taylor-Wiles prime at `ℓ = 11, N = 1` with prime norm `23 ≡ 1 (mod 11)`. -/
def auxPrime11N1A : SplitAuxPrime3 (ZMod 11) :=
  ⟨23, conjGL3 (upperUnitriGL3 1 2) (diagGL3 1 ⟨2, 6, rfl, rfl⟩ ⟨4, 3, rfl, rfl⟩),
    ⟨2, 6, rfl, rfl⟩, ![1, 1, 0], ![0, 1, 9]⟩
/-- Second split Taylor-Wiles prime at `ℓ = 11, N = 1` with prime norm `67 ≡ 1 (mod 11)`. -/
def auxPrime11N1B : SplitAuxPrime3 (ZMod 11) :=
  ⟨67, conjGL3 (upperUnitriGL3 2 3) (diagGL3 1 ⟨2, 6, rfl, rfl⟩ ⟨4, 3, rfl, rfl⟩),
    ⟨2, 6, rfl, rfl⟩, ![2, 1, 0], ![0, 1, 8]⟩
/-- Third split Taylor-Wiles prime at `ℓ = 11, N = 1` with prime norm `89 ≡ 1 (mod 11)`. -/
def auxPrime11N1C : SplitAuxPrime3 (ZMod 11) :=
  ⟨89, conjGL3 (upperUnitriGL3 4 1) (diagGL3 1 ⟨4, 3, rfl, rfl⟩ ⟨2, 6, rfl, rfl⟩),
    ⟨4, 3, rfl, rfl⟩, ![4, 1, 0], ![0, 1, 10]⟩
/-- Level-two split Taylor-Wiles prime at `ℓ = 11, N = 2` (`11² = 121`) with prime norm `727`. -/
def auxPrime11N2 : SplitAuxPrime3 (ZMod 11) :=
  ⟨727, conjGL3 (upperUnitriGL3 3 2) (diagGL3 1 ⟨4, 3, rfl, rfl⟩ ⟨2, 6, rfl, rfl⟩),
    ⟨4, 3, rfl, rfl⟩, ![3, 1, 0], ![0, 1, 9]⟩
/-- First split Taylor-Wiles prime at `ℓ = 13, N = 1` with prime norm `53 ≡ 1 (mod 13)`. -/
def auxPrime13N1A : SplitAuxPrime3 (ZMod 13) :=
  ⟨53, conjGL3 (upperUnitriGL3 1 2) (diagGL3 1 ⟨3, 9, rfl, rfl⟩ ⟨9, 3, rfl, rfl⟩),
    ⟨3, 9, rfl, rfl⟩, ![1, 1, 0], ![0, 1, 11]⟩
/-- Second split Taylor-Wiles prime at `ℓ = 13, N = 1` with prime norm `79 ≡ 1 (mod 13)`. -/
def auxPrime13N1B : SplitAuxPrime3 (ZMod 13) :=
  ⟨79, conjGL3 (upperUnitriGL3 2 3) (diagGL3 1 ⟨9, 3, rfl, rfl⟩ ⟨3, 9, rfl, rfl⟩),
    ⟨9, 3, rfl, rfl⟩, ![2, 1, 0], ![0, 1, 10]⟩
private theorem isIsolated_sheared_mid {k : Type*} [CommRing k] (a b c : k) (hc : c + b = 0)
    (u₁ u₂ : kˣ) (h0 : IsUnit (1 - u₁.val)) (h2 : IsUnit (u₂.val - u₁.val)) :
    IsIsolatedSimple3 (conjGL3 (upperUnitriGL3 a b) (diagGL3 1 u₁ u₂)) u₁
      ![a, 1, 0] ![0, 1, c] := by
  have hc' : c = -b := eq_neg_of_add_eq_zero_left hc
  have hcol : (fun r : Fin 3 ↦ (upperUnitriGL3 a b).val r 1) = ![a, 1, 0] := funext fun r ↦ by
    fin_cases r
    all_goals simp [upperUnitriGL3]
  have hrow : (fun j : Fin 3 ↦ (upperUnitriGL3 a b).inv 1 j) = ![0, 1, c] := by
    rw [hc']
    refine funext fun j ↦ ?_
    fin_cases j
    all_goals simp [upperUnitriGL3]
  rw [← hcol, ← hrow]
  refine isIsolatedSimple3_conjDiag (upperUnitriGL3 a b) ![1, u₁, u₂] 1 fun j hj ↦ ?_
  fin_cases j
  · simpa using h0
  · exact False.elim (hj rfl)
  · simpa using h2
/-- Ground verification of `auxPrime11N1A`, `auxPrime11N1B`, `auxPrime11N1C`, `auxPrime11N2`. -/
theorem splitAuxPrimes11_verified :
    IsSplitAuxPrime3 11 1 auxPrime11N1A ∧ IsSplitAuxPrime3 11 1 auxPrime11N1B ∧
      IsSplitAuxPrime3 11 1 auxPrime11N1C ∧ IsSplitAuxPrime3 11 2 auxPrime11N2 := by
  have hu20 : IsUnit ((1 : ZMod 11) - 2) := isUnit_iff_exists_inv.mpr ⟨10, rfl⟩
  have hu42 : IsUnit ((4 : ZMod 11) - 2) := isUnit_iff_exists_inv.mpr ⟨6, rfl⟩
  have hu40 : IsUnit ((1 : ZMod 11) - 4) := isUnit_iff_exists_inv.mpr ⟨7, rfl⟩
  have hu24 : IsUnit ((2 : ZMod 11) - 4) := isUnit_iff_exists_inv.mpr ⟨5, rfl⟩
  exact ⟨⟨by norm_num [auxPrime11N1A], le_refl 1, by norm_num [auxPrime11N1A],
      isIsolated_sheared_mid 1 2 9 rfl ⟨2, 6, rfl, rfl⟩ ⟨4, 3, rfl, rfl⟩ hu20 hu42⟩,
    ⟨by norm_num [auxPrime11N1B], le_refl 1, by norm_num [auxPrime11N1B],
      isIsolated_sheared_mid 2 3 8 rfl ⟨2, 6, rfl, rfl⟩ ⟨4, 3, rfl, rfl⟩ hu20 hu42⟩,
    ⟨by norm_num [auxPrime11N1C], le_refl 1, by norm_num [auxPrime11N1C],
      isIsolated_sheared_mid 4 1 10 rfl ⟨4, 3, rfl, rfl⟩ ⟨2, 6, rfl, rfl⟩ hu40 hu24⟩,
    ⟨by norm_num [auxPrime11N2], by norm_num, by norm_num [auxPrime11N2],
      isIsolated_sheared_mid 3 2 9 rfl ⟨4, 3, rfl, rfl⟩ ⟨2, 6, rfl, rfl⟩ hu40 hu24⟩⟩
/-- Ground verification for `auxPrime13N1A` and `auxPrime13N1B` and explicit field readouts. -/
theorem splitAuxPrimes13_and_fields_verified :
    IsSplitAuxPrime3 13 1 auxPrime13N1A ∧ IsSplitAuxPrime3 13 1 auxPrime13N1B ∧
      auxPrime11N2.normNat = 727 ∧ auxPrime13N1B.eigvec 0 + auxPrime13N1B.covec 2 = 12 := by
  have hu30 : IsUnit ((1 : ZMod 13) - 3) := isUnit_iff_exists_inv.mpr ⟨6, rfl⟩
  have hu93 : IsUnit ((9 : ZMod 13) - 3) := isUnit_iff_exists_inv.mpr ⟨11, rfl⟩
  have hu90 : IsUnit ((1 : ZMod 13) - 9) := isUnit_iff_exists_inv.mpr ⟨8, rfl⟩
  have hu39 : IsUnit ((3 : ZMod 13) - 9) := isUnit_iff_exists_inv.mpr ⟨2, rfl⟩
  exact ⟨⟨by norm_num [auxPrime13N1A], le_refl 1, by norm_num [auxPrime13N1A],
      isIsolated_sheared_mid 1 2 11 rfl ⟨3, 9, rfl, rfl⟩ ⟨9, 3, rfl, rfl⟩ hu30 hu93⟩,
    ⟨by norm_num [auxPrime13N1B], le_refl 1, by norm_num [auxPrime13N1B],
      isIsolated_sheared_mid 2 3 10 rfl ⟨9, 3, rfl, rfl⟩ ⟨3, 9, rfl, rfl⟩ hu90 hu39⟩,
    rfl, rfl⟩
/-- Twisted traceless localization linear map `(x₀, x₁) ↦ x₀ E₁₀ + (s x₀ + x₁)(E₁₁ - E₂₂)`. -/
def locEmbedTwisted3 {k : Type*} [CommRing k] (s : k) :
    (Fin 2 → k) →ₗ[k] Matrix (Fin 3) (Fin 3) k where
  toFun x := x 0 • Matrix.single 1 0 1 +
    (s * x 0 + x 1) • (Matrix.single 1 1 1 - Matrix.single 2 2 1)
  map_add' x y := Matrix.ext fun r c ↦ by
    simp only [Pi.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  map_smul' r x := Matrix.ext fun i j ↦ by
    simp only [Pi.smul_apply, RingHom.id_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, smul_eq_mul]
    ring
/-- Tracelessness of `locEmbedTwisted3 s x` and closed sheared Frobenius-projector pairing. -/
theorem locEmbedTwisted3_traceless_and_eval {k : Type*} [CommRing k] (s a b : k) (x : Fin 2 → k) :
    locEmbedTwisted3 s x ∈ tracelessSubmod3 k ∧
      frobProjFunctional3 (locEmbedTwisted3 s) (rankOneOuter3 ![a, 1, 0] ![0, 1, b]) x =
        (a + s) * x 0 + x 1 := by
  refine ⟨?_, ?_⟩
  · rw [mem_tracelessSubmod3_iff]
    simp only [locEmbedTwisted3, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace, Matrix.diag,
      Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.single,
      smul_eq_mul]
    norm_num
  · simp only [frobProjFunctional3_apply, adjTracePair3, locEmbedTwisted3, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, rankOneOuter3_apply, Matrix.single,
      smul_eq_mul]
    norm_num
    ring
private theorem ker_locEmbedTwisted3_pair {k : Type*} [CommRing k] {b₀ b₁ inv2 : k}
    (hinv2 : inv2 * 2 = 1) {ψ : Fin 2 → k}
    (h0 : frobProjFunctional3 (locEmbedTwisted3 0) (rankOneOuter3 ![1, 1, 0] ![0, 1, b₀]) ψ = 0)
    (h1 : frobProjFunctional3 (locEmbedTwisted3 1) (rankOneOuter3 ![2, 1, 0] ![0, 1, b₁]) ψ = 0) :
    ψ = 0 := by
  have e0 := (locEmbedTwisted3_traceless_and_eval 0 1 b₀ ψ).2.symm.trans h0
  have e1 := (locEmbedTwisted3_traceless_and_eval 1 2 b₁ ψ).2.symm.trans h1
  have hdiff : (2 : k) * ψ 0 = 0 := by linear_combination e1 - e0
  have hψ0 : ψ 0 = 0 := by linear_combination inv2 * hdiff - ψ 0 * hinv2
  have hψ1 : ψ 1 = 0 := by linear_combination e0 - hψ0
  ext t
  fin_cases t
  exacts [hψ0, hψ1]
private theorem supply_and_family_of_two_indices {k D : Type*} [CommRing k]
    [AddCommGroup D] [Module k D] {ℓ N : ℕ} (S : ChebotarevSupply3 k D)
    (h2 : 2 ≤ S.numCand) (hsplit : ∀ j : Fin S.numCand, IsSplitAuxPrime3 ℓ N (S.candPrime j))
    (hinj : Function.Injective S.candPrime) (i0 i1 : Fin S.numCand)
    (hker : ∀ ψ : D, supplyFunctional3 S i0 ψ = 0 → supplyFunctional3 S i1 ψ = 0 → ψ = 0) :
    IsAdequateSupply3 ℓ N S ∧ IsKilledAuxFamily3 ℓ N ⟨S.candPrime, S.locMap⟩ := by
  refine ⟨⟨h2, hsplit, fun ψ hψ ↦ ?_⟩, ⟨hsplit, hinj, eq_bot_iff.mpr fun ψ hψ ↦ ?_⟩⟩
  · by_contra hnone
    have hall : ∀ j : Fin S.numCand, supplyFunctional3 S j ψ = 0 := fun j ↦ by
      by_contra hj
      exact hnone ⟨j, hj⟩
    exact hψ (hker ψ (hall i0) (hall i1))
  · have hm := (mem_jointDualSelmer3_iff ⟨S.candPrime, S.locMap⟩ ψ).mp hψ
    exact hker ψ (hm i0) (hm i1)
/-- Closed Chebotarev supply on `(ZMod 11)²` with `3` distinct primes `(23, 67, 89)`. -/
def supply11Dim2 : ChebotarevSupply3 (ZMod 11) (Fin 2 → ZMod 11) :=
  ⟨3, ![auxPrime11N1A, auxPrime11N1B, auxPrime11N1C],
    ![locEmbedTwisted3 0, locEmbedTwisted3 1, locEmbedTwisted3 2]⟩
/-- Closed Chebotarev supply on `(ZMod 13)²` with `2` distinct primes `(53, 79)`. -/
def supply13Dim2 : ChebotarevSupply3 (ZMod 13) (Fin 2 → ZMod 13) :=
  ⟨2, ![auxPrime13N1A, auxPrime13N1B], ![locEmbedTwisted3 0, locEmbedTwisted3 1]⟩
/-- Closed `q = 3` auxiliary prime family killing `D = (ZMod 11)²` (`q = 3 > 2 = finrank D`). -/
def auxFamily11Q3 : AuxPrimeFamily3 (ZMod 11) (Fin 2 → ZMod 11) 3 :=
  ⟨supply11Dim2.candPrime, supply11Dim2.locMap⟩
/-- Closed `q = 2` auxiliary prime family killing `D = (ZMod 13)²` (`q = 2 = finrank D`). -/
def auxFamily13Q2 : AuxPrimeFamily3 (ZMod 13) (Fin 2 → ZMod 13) 2 :=
  ⟨supply13Dim2.candPrime, supply13Dim2.locMap⟩

/-- Ground verification of `IsAdequateSupply3` and `IsKilledAuxFamily3` at `ℓ = 11` (`q = 3`). -/
theorem groundSupplyAndFamily11_verified :
    IsAdequateSupply3 11 1 supply11Dim2 ∧ IsKilledAuxFamily3 11 1 auxFamily11Q3 ∧
      Fintype.card (Fin 3 → ZMod (11 ^ 1)) = 1331 ∧ supply11Dim2.numCand = 3 := by
  obtain ⟨hA, hB, hC, _⟩ := splitAuxPrimes11_verified
  let i0 : Fin supply11Dim2.numCand := ⟨0, by norm_num [supply11Dim2]⟩
  let i1 : Fin supply11Dim2.numCand := ⟨1, by norm_num [supply11Dim2]⟩
  have hker : ∀ ψ : Fin 2 → ZMod 11, supplyFunctional3 supply11Dim2 i0 ψ = 0 →
      supplyFunctional3 supply11Dim2 i1 ψ = 0 → ψ = 0 := fun ψ h0 h1 ↦ by
    have h0' : frobProjFunctional3 (locEmbedTwisted3 0)
        (rankOneOuter3 ![1, 1, 0] ![0, 1, 9]) ψ = 0 := h0
    have h1' : frobProjFunctional3 (locEmbedTwisted3 1)
        (rankOneOuter3 ![2, 1, 0] ![0, 1, 8]) ψ = 0 := h1
    exact ker_locEmbedTwisted3_pair (inv2 := (6 : ZMod 11)) rfl h0' h1'
  have hpair := supply_and_family_of_two_indices supply11Dim2 (by norm_num [supply11Dim2])
    (fun j ↦ by
      fin_cases j
      exacts [hA, hB, hC])
    (fun i j hij ↦ by
      have hn := congr_arg SplitAuxPrime3.normNat hij
      fin_cases i
      all_goals
        fin_cases j
        all_goals simp [supply11Dim2, auxPrime11N1A, auxPrime11N1B, auxPrime11N1C] at hn ⊢)
    i0 i1 hker
  have hcard : Fintype.card (Fin 3 → ZMod (11 ^ 1)) = 1331 := by
    rw [(tameDiamond_card_exp_and_decomp (by norm_num : 0 < 11) 1 3 0).1]
    norm_num
  exact ⟨hpair.1, hpair.2, hcard, rfl⟩
/-- Ground verification of `IsAdequateSupply3` and `IsKilledAuxFamily3` at `ℓ = 13` (`q = 2`). -/
theorem groundSupplyAndFamily13_verified :
    IsAdequateSupply3 13 1 supply13Dim2 ∧ IsKilledAuxFamily3 13 1 auxFamily13Q2 ∧
      Fintype.card (Fin 2 → ZMod (13 ^ 1)) = 169 ∧ (auxFamily13Q2.locAt 1 ![1, 0]) 1 1 = 1 := by
  obtain ⟨hA, hB, _, _⟩ := splitAuxPrimes13_and_fields_verified
  let i0 : Fin supply13Dim2.numCand := ⟨0, by norm_num [supply13Dim2]⟩
  let i1 : Fin supply13Dim2.numCand := ⟨1, by norm_num [supply13Dim2]⟩
  have hker : ∀ ψ : Fin 2 → ZMod 13, supplyFunctional3 supply13Dim2 i0 ψ = 0 →
      supplyFunctional3 supply13Dim2 i1 ψ = 0 → ψ = 0 := fun ψ h0 h1 ↦ by
    have h0' : frobProjFunctional3 (locEmbedTwisted3 0)
        (rankOneOuter3 ![1, 1, 0] ![0, 1, 11]) ψ = 0 := h0
    have h1' : frobProjFunctional3 (locEmbedTwisted3 1)
        (rankOneOuter3 ![2, 1, 0] ![0, 1, 10]) ψ = 0 := h1
    exact ker_locEmbedTwisted3_pair (inv2 := (7 : ZMod 13)) rfl h0' h1'
  have hpair := supply_and_family_of_two_indices supply13Dim2 (by norm_num [supply13Dim2])
    (fun j ↦ by
      fin_cases j
      exacts [hA, hB])
    (fun i j hij ↦ by
      have hn := congr_arg SplitAuxPrime3.normNat hij
      fin_cases i
      all_goals
        fin_cases j
        all_goals simp [supply13Dim2, auxPrime13N1A, auxPrime13N1B] at hn ⊢)
    i0 i1 hker
  have hcard : Fintype.card (Fin 2 → ZMod (13 ^ 1)) = 169 := by
    rw [(tameDiamond_card_exp_and_decomp (by norm_num : 0 < 13) 1 2 0).1]
    norm_num
  refine ⟨hpair.1, hpair.2, hcard, ?_⟩
  simp [auxFamily13Q2, supply13Dim2, locEmbedTwisted3]

/-! ### 7. Four Concrete Hypothesis-Sharpness Theorems -/

/-- Sharpness 1 (Norm congruence failure at higher level `N = 2`): `auxPrime11N1A` (`Nm = 23`)
is split at `(11, 1)` yet `11² ∤ 23 - 1`, obstructing level-two tame inertia surjectivity. -/
theorem nonSplit_levelTwo_norm23_obstruction :
    IsSplitAuxPrime3 11 1 auxPrime11N1A ∧ ¬ (11 ^ 2 ∣ auxPrime11N1A.normNat - 1) ∧
      ¬ IsSplitAuxPrime3 11 2 auxPrime11N1A ∧
      ¬ ∃ φ : ZMod 22 →+ ZMod 121, Function.Surjective φ := by
  refine ⟨splitAuxPrimes11_verified.1, ?_, ?_, ?_⟩
  · change ¬ (11 ^ 2 ∣ 23 - 1)
    norm_num
  · intro h2
    have hdvd : 11 ^ 2 ∣ 23 - 1 := h2.2.2.1
    norm_num at hdvd
  · rintro ⟨φ, hsurj⟩
    have hle := Fintype.card_le_of_surjective φ hsurj
    rw [ZMod.card 121, ZMod.card 22] at hle
    omega
/-- Frobenius matrix `diag(2, 2, 5) ∈ GL₃(ZMod 11)` with repeated eigenvalue `2` and simple `5`. -/
def repFrob11 : Matrix.GeneralLinearGroup (Fin 3) (ZMod 11) :=
  diagGL3 ⟨2, 6, rfl, rfl⟩ ⟨2, 6, rfl, rfl⟩ ⟨5, 9, rfl, rfl⟩
/-- The simple eigenvalue `5` of `repFrob11 = diag(2, 2, 5)` satisfies `IsIsolatedSimple3`. -/
theorem repFrob11_simpleFive_isolated :
    IsIsolatedSimple3 repFrob11 ⟨5, 9, rfl, rfl⟩ ![0, 0, 1] ![0, 0, 1] := by
  refine ⟨by simp [dotProduct, Fin.sum_univ_three], ?_, ?_, ?_⟩
  · refine mat3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp [repFrob11, diagGL3, rankOneOuter3, Matrix.mul_apply, Fin.sum_univ_three]
  · refine mat3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp [repFrob11, diagGL3, rankOneOuter3, Matrix.mul_apply, Fin.sum_univ_three]
  · have hd : ((1 - rankOneOuter3 (![0, 0, 1] : Fin 3 → ZMod 11) ![0, 0, 1]) *
        (repFrob11.val - (5 : ZMod 11) • 1) +
        rankOneOuter3 ![0, 0, 1] ![0, 0, 1]).det = 9 := by
      simp [repFrob11, diagGL3, rankOneOuter3, Matrix.det_fin_three, Matrix.mul_apply,
        Fin.sum_univ_three]
      rfl
    rw [hd]
    exact isUnit_iff_exists_inv.mpr ⟨5, rfl⟩
/-- Sharpness 2 (Repeated Frobenius eigenvalues & scalar projectors): `repFrob11 = diag(2, 2, 5)`
admits no isolated simple rank-one projector at its repeated eigenvalue `2`, and scalar projectors
`c • I₃` pair to `0` against every traceless cocycle `ψ ∈ tracelessSubmod3 k`. -/
theorem repeatedEigenvalue_and_scalar_failure :
    (∀ v w : Fin 3 → ZMod 11, ¬ IsIsolatedSimple3 repFrob11 ⟨2, 6, rfl, rfl⟩ v w) ∧
      (∀ (k : Type*) [CommRing k] (c : k) (ψ : Matrix (Fin 3) (Fin 3) k),
        ψ ∈ tracelessSubmod3 k → adjTracePair3 ψ (c • (1 : Matrix (Fin 3) (Fin 3) k)) = 0) := by
  refine ⟨fun v w hIso ↦ ?_, fun k _ c ψ hψ ↦ ?_⟩
  · have hdet : ((1 - rankOneOuter3 v w) * (repFrob11.val - (2 : ZMod 11) • 1) +
        rankOneOuter3 v w).det = 0 := by
      simp only [repFrob11, diagGL3, Matrix.det_fin_three, Matrix.add_apply, Matrix.sub_apply,
        Matrix.mul_apply, Fin.sum_univ_three, rankOneOuter3_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul]
      norm_num
      ring
    obtain ⟨u, hu⟩ := hdet ▸ hIso.2.2.2
    have h01 : (0 : ZMod 11) = 1 := by
      calc
        (0 : ZMod 11) = 0 * u.inv := (zero_mul u.inv).symm
        _ = u.val * u.inv := by rw [hu]
        _ = 1 := u.val_inv
    have hv : (0 : ℕ) = 1 := congr_arg ZMod.val h01
    omega
  · simp only [adjTracePair3, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      (mem_tracelessSubmod3_iff ψ).mp hψ, smul_zero]

/-- Underdetermined `q = 2` auxiliary family on `D = Fin 3 → ZMod 11` (`finrank = 3 > 2`). -/
def underFamily11Q2 : AuxPrimeFamily3 (ZMod 11) (Fin 3 → ZMod 11) 2 where
  primeAt := ![auxPrime11N1A, auxPrime11N1B]
  locAt := ![
    { toFun := fun x ↦ x 0 • Matrix.single 1 1 1
      map_add' := fun x y ↦ by simp [add_smul]
      map_smul' := fun r x ↦ by simp [mul_smul] },
    { toFun := fun x ↦ x 1 • Matrix.single 1 1 1
      map_add' := fun x y ↦ by simp [add_smul]
      map_smul' := fun r x ↦ by simp [mul_smul] }]
/-- Sharpness 3 (Insufficient auxiliary cardinality `q < finrank_k(D)`): fewer than `finrank_k(D)`
auxiliary primes always leave a nontrivial dual Selmer kernel `jointDualSelmer3 Q ≠ ⊥`. -/
theorem nontrivial_jointDualSelmer3_of_lt_finrank {k D : Type*} [Field k] [AddCommGroup D]
    [Module k D] [FiniteDimensional k D] {q : ℕ} (Q : AuxPrimeFamily3 k D q)
    (hq : q < Module.finrank k D) :
    Module.finrank k D ≤ q + Module.finrank k (jointDualSelmer3 Q) ∧
      jointDualSelmer3 Q ≠ ⊥ ∧ Nontrivial (jointDualSelmer3 Q) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (familyEvalMap3 Q)
  have hle := Submodule.finrank_le (LinearMap.range (familyEvalMap3 Q))
  rw [Module.finrank_fin_fun] at hle
  have hker_eq : LinearMap.ker (familyEvalMap3 Q) = jointDualSelmer3 Q := rfl
  rw [hker_eq] at hrn
  have hpos : 0 < Module.finrank k (jointDualSelmer3 Q) := by omega
  have hne_bot : jointDualSelmer3 Q ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hpos
    omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  exact ⟨by omega, hne_bot, ⟨⟨⟨v, hv_mem⟩, 0, fun hv0 ↦ hv_ne (congr_arg Subtype.val hv0)⟩⟩⟩
/-- Closed `0`-binder witness for Sharpness 3 on `underFamily11Q2` (`q = 2 < 3 = finrank D`). -/
theorem underFamily11Q2_nontrivial_kernel :
    (underFamily11Q2.primeAt 0).normNat = 23 ∧
      (![0, 0, 1] : Fin 3 → ZMod 11) ∈ jointDualSelmer3 underFamily11Q2 ∧
      (![0, 0, 1] : Fin 3 → ZMod 11) ≠ 0 ∧
      Nontrivial (jointDualSelmer3 underFamily11Q2) := by
  have hmem : (![0, 0, 1] : Fin 3 → ZMod 11) ∈ jointDualSelmer3 underFamily11Q2 := by
    rw [mem_jointDualSelmer3_iff]
    intro i
    fin_cases i
    all_goals simp [underFamily11Q2, frobProjFunctional3, adjTracePair3]
  have hne : (![0, 0, 1] : Fin 3 → ZMod 11) ≠ 0 := fun hz ↦ by
    have hv : (1 : ℕ) = 0 := congr_arg ZMod.val (congr_fun hz 2)
    omega
  exact ⟨rfl, hmem, hne, ⟨⟨⟨![0, 0, 1], hmem⟩, 0, fun h ↦ hne (congr_arg Subtype.val h)⟩⟩⟩

/-- Reducible upper-triangular subalgebra `{P | P 1 0 = 0 ∧ P 2 0 = 0 ∧ P 2 1 = 0} ≤ M₃(k)`. -/
def upperTriSubmod3 (k : Type*) [CommRing k] : Submodule k (Matrix (Fin 3) (Fin 3) k) where
  carrier := {P | P 1 0 = 0 ∧ P 2 0 = 0 ∧ P 2 1 = 0}
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1], by simp [ha.2.2, hb.2.2]⟩
  zero_mem' := ⟨rfl, rfl, rfl⟩
  smul_mem' c _ hP := ⟨by simp [hP.1], by simp [hP.2.1], by simp [hP.2.2]⟩
/-- Reducible hyperplane-stabilizing block subalgebra `{P | P 0 1 = 0 ∧ P 0 2 = 0} ≤ M₃(k)`. -/
def reducibleBlockSubmod3 (k : Type*) [CommRing k] : Submodule k (Matrix (Fin 3) (Fin 3) k) where
  carrier := {P | P 0 1 = 0 ∧ P 0 2 = 0}
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' c _ hP := ⟨by simp [hP.1], by simp [hP.2]⟩
/-- Nonzero lower off-diagonal traceless cocycle matrix `E₁₀ ∈ 𝔰𝔩₃(k)`. -/
def offDiagLower3 (k : Type*) [CommRing k] : Matrix (Fin 3) (Fin 3) k := Matrix.single 1 0 1
/-- Nonzero upper off-diagonal traceless cocycle matrix `E₀₁ ∈ 𝔰𝔩₃(k)`. -/
def offDiagUpper3 (k : Type*) [CommRing k] : Matrix (Fin 3) (Fin 3) k := Matrix.single 0 1 1
/-- Tracelessness and non-vanishing of the off-diagonal root matrices `E₀₁` and `E₁₀`. -/
theorem offDiag3_traceless_and_ne_zero {k : Type*} [CommRing k] [Nontrivial k] :
    offDiagUpper3 k ∈ tracelessSubmod3 k ∧ offDiagUpper3 k ≠ 0 ∧
      offDiagLower3 k ∈ tracelessSubmod3 k ∧ offDiagLower3 k ≠ 0 := by
  refine ⟨by simp [offDiagUpper3, Matrix.trace], ?_, by simp [offDiagLower3, Matrix.trace], ?_⟩
  · intro hz
    have h01 := congr_fun (congr_fun hz 0) 1
    simp [offDiagUpper3] at h01
  · intro hz
    have h10 := congr_fun (congr_fun hz 1) 0
    simp [offDiagLower3] at h10
/-- Sharpness 4 (Non-adequate reducible projector subalgebra failure): every `P ∈ upperTriSubmod3 k`
annihilates `E₀₁` and every `P ∈ reducibleBlockSubmod3 k` annihilates `E₁₀` via `adjTracePair3`. -/
theorem reducible_projector_subalgebra_failure (k : Type*) [CommRing k] :
    coordProj3 k 0 ∈ upperTriSubmod3 k ∧
      coordProj3 k 1 ∈ reducibleBlockSubmod3 k ∧
      (∀ P ∈ upperTriSubmod3 k, adjTracePair3 (offDiagUpper3 k) P = 0) ∧
      (∀ P ∈ reducibleBlockSubmod3 k, adjTracePair3 (offDiagLower3 k) P = 0) := by
  refine ⟨⟨by simp [coordProj3], by simp [coordProj3], by simp [coordProj3]⟩,
    ⟨by simp [coordProj3], by simp [coordProj3]⟩, ?_, ?_⟩
  · intro P hP
    have htr : adjTracePair3 (offDiagUpper3 k) P = P 1 0 := by
      simp [adjTracePair3, offDiagUpper3, Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply]
    exact htr.trans hP.1
  · intro P hP
    have htr : adjTracePair3 (offDiagLower3 k) P = P 0 1 := by
      simp [adjTracePair3, offDiagLower3, Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply]
    exact htr.trans hP.1

end NumberTheory.GaloisDeformation.ThorneAuxPrimes3
