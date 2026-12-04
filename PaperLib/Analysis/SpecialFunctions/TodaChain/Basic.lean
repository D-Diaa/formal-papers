module

public import PaperLib.Combinatorics.SignedPermutation.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Basic Structures for Quantum `GL_n` Toda Chains

This module provides reusable foundational definitions and elementary properties for the
Gauss-Givental integral representation of quantum `GL_n` Toda chains, hyperoctahedral Weyl group
coordinate actions, Gamma-function shorthand products, and the `GL_n` Sklyanin/Harish-Chandra
spectral measure. All results are proved under standard Lean axioms.

## Main declarations

* `TodaChain.gammaPm`, `TodaChain.gammaPmPm`: symmetric products of complex Gamma values and
  their sign, transposition, and conjugation symmetries.
* `TodaChain.coordSum`: coordinate sum on `Fin n → M` over an additive commutative monoid.
* `TodaChain.signedPermAct`: right action of the hyperoctahedral group `SignedPerm n` on
  `Fin n → R` over a ring `R`.
* `TodaChain.glRaisingKernel`, `TodaChain.glRaisingOp`, `TodaChain.glAuxRaisingKernel`,
  `TodaChain.glAuxRaisingOp`: Gauss-Givental raising kernels and integral operators.
* `TodaChain.glBaxterKernel`, `TodaChain.glBaxterOp`: Baxter Q-operator kernel and integral
  operator, together with `TodaChain.transposeIntegralOp` and `TodaChain.spatialReflect`.
* `TodaChain.glWaveFunction`: recursive Gauss-Givental wave function for the `GL_n` Toda chain,
  together with spectral shift, complex conjugation, and kernel norm bounds.
* `TodaChain.glSpectralMeasure`: the `GL_n` spectral measure density and its evaluation as a
  product of hyperbolic sines via Euler's reflection formula.
-/

public section

namespace TodaChain

open MeasureTheory

/-! ### Gamma-function shorthands -/

/-- Two-factor symmetric Gamma product `\Gamma(a + b) \Gamma(a - b)`. -/
noncomputable def gammaPm (a b : ℂ) : ℂ :=
  Complex.Gamma (a + b) * Complex.Gamma (a - b)

/-- Four-factor signed Gamma product
`\Gamma(a + b) \Gamma(a - b) \Gamma(-a + b) \Gamma(-a - b)`. -/
noncomputable def gammaPmPm (a b : ℂ) : ℂ :=
  Complex.Gamma (a + b) * Complex.Gamma (a - b) *
    Complex.Gamma (-a + b) * Complex.Gamma (-a - b)

theorem gammaPm_def (a b : ℂ) :
    gammaPm a b = Complex.Gamma (a + b) * Complex.Gamma (a - b) := by
  rfl

theorem gammaPmPm_def (a b : ℂ) :
    gammaPmPm a b =
      Complex.Gamma (a + b) * Complex.Gamma (a - b) *
        Complex.Gamma (-a + b) * Complex.Gamma (-a - b) := by
  rfl

/-- Symmetry of `gammaPm` under negating the second argument. -/
@[simp]
theorem gammaPm_neg_right (a b : ℂ) : gammaPm a (-b) = gammaPm a b := by
  rw [gammaPm_def, gammaPm_def, sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]

/-- Complex conjugation equivariance of `gammaPm`. -/
theorem gammaPm_conj (a b : ℂ) : star (gammaPm a b) = gammaPm (star a) (star b) := by
  simp only [gammaPm_def, Complex.star_def, map_mul, ← Complex.Gamma_conj, map_add, map_sub]

/-- Factorization of `gammaPmPm` into two `gammaPm` factors. -/
theorem gammaPmPm_eq_mul_gammaPm (a b : ℂ) :
    gammaPmPm a b = gammaPm a b * gammaPm (-a) b := by
  rw [gammaPmPm_def, gammaPm_def, gammaPm_def]
  ring

/-- Symmetry of `gammaPmPm` under swapping its arguments. -/
theorem gammaPmPm_comm (a b : ℂ) : gammaPmPm a b = gammaPmPm b a := by
  rw [gammaPmPm_def, gammaPmPm_def]
  have h1 : a + b = b + a := add_comm a b
  have h2 : a - b = -b + a := by ring
  have h3 : -a + b = b - a := by ring
  have h4 : -a - b = -b - a := by ring
  rw [h1, h2, h3, h4]
  ring

/-- Symmetry of `gammaPmPm` under negating the first argument. -/
@[simp]
theorem gammaPmPm_neg_left (a b : ℂ) : gammaPmPm (-a) b = gammaPmPm a b := by
  rw [gammaPmPm_eq_mul_gammaPm, gammaPmPm_eq_mul_gammaPm, neg_neg, mul_comm]

/-- Symmetry of `gammaPmPm` under negating the second argument. -/
@[simp]
theorem gammaPmPm_neg_right (a b : ℂ) : gammaPmPm a (-b) = gammaPmPm a b := by
  rw [gammaPmPm_eq_mul_gammaPm, gammaPmPm_eq_mul_gammaPm, gammaPm_neg_right, gammaPm_neg_right]

/-- Complex conjugation equivariance of `gammaPmPm`. -/
theorem gammaPmPm_conj (a b : ℂ) : star (gammaPmPm a b) = gammaPmPm (star a) (star b) := by
  rw [gammaPmPm_eq_mul_gammaPm, gammaPmPm_eq_mul_gammaPm, star_mul',
    gammaPm_conj, gammaPm_conj, star_neg]

/-! ### Coordinate sum -/

section CoordSum

/-- Sum of the coordinates of a tuple `x : Fin n → M`. -/
def coordSum {n : ℕ} {M : Type*} [AddCommMonoid M] (x : Fin n → M) : M :=
  ∑ i : Fin n, x i

theorem coordSum_def {n : ℕ} {M : Type*} [AddCommMonoid M] (x : Fin n → M) :
    coordSum x = ∑ i : Fin n, x i := by
  rfl

@[simp]
theorem coordSum_zero {n : ℕ} {M : Type*} [AddCommMonoid M] :
    coordSum (0 : Fin n → M) = 0 := by
  simp [coordSum_def]

theorem coordSum_add {n : ℕ} {M : Type*} [AddCommMonoid M] (x y : Fin n → M) :
    coordSum (x + y) = coordSum x + coordSum y := by
  simp [coordSum_def, Finset.sum_add_distrib]

theorem coordSum_neg {n : ℕ} {G : Type*} [AddCommGroup G] (x : Fin n → G) :
    coordSum (-x) = -coordSum x := by
  simp [coordSum_def]

theorem coordSum_sub {n : ℕ} {G : Type*} [AddCommGroup G] (x y : Fin n → G) :
    coordSum (x - y) = coordSum x - coordSum y := by
  simp [coordSum_def, Finset.sum_sub_distrib]

theorem coordSum_smul {n : ℕ} {R M : Type*} [Monoid R] [AddCommMonoid M]
    [DistribMulAction R M] (c : R) (x : Fin n → M) :
    coordSum (c • x) = c • coordSum x := by
  simp [coordSum_def, Finset.smul_sum]

theorem coordSum_const {n : ℕ} {M : Type*} [AddCommMonoid M] (c : M) :
    coordSum (fun _ : Fin n ↦ c) = n • c := by
  simp [coordSum_def]

@[simp]
theorem coordSum_fin_zero {M : Type*} [AddCommMonoid M] (x : Fin 0 → M) :
    coordSum x = 0 := by
  simp [coordSum_def]

@[simp]
theorem coordSum_fin_one {M : Type*} [AddCommMonoid M] (x : Fin 1 → M) :
    coordSum x = x 0 := by
  simp [coordSum_def]

/-- Invariance of `coordSum` under permuting coordinates. -/
theorem coordSum_comp_perm {n : ℕ} {M : Type*} [AddCommMonoid M]
    (σ : Equiv.Perm (Fin n)) (x : Fin n → M) :
    coordSum (x ∘ σ) = coordSum x := by
  simp only [coordSum_def, Function.comp_apply]
  exact Fintype.sum_equiv σ (fun i ↦ x (σ i)) x (fun _ ↦ rfl)

/-- Compatibility of `coordSum` with coercion from `ℝ` to `ℂ`. -/
theorem coordSum_ofReal {n : ℕ} (x : Fin n → ℝ) :
    coordSum (fun i ↦ (x i : ℂ)) = ((coordSum x : ℝ) : ℂ) := by
  simp [coordSum_def]

end CoordSum

/-! ### Hyperoctahedral Weyl group right action -/

section SignedPermAct

/-- Right action of the hyperoctahedral group `SignedPerm n` on `Fin n → R` by signed coordinate
permutations: `(w, x) ↦ (k ↦ ± x (w.perm k))`. -/
def signedPermAct {n : ℕ} {R : Type*} [Ring R] (w : SignedPerm n) (x : Fin n → R) :
    Fin n → R :=
  fun k ↦ (if w.sign k then (-1 : R) else 1) * x (w.perm k)

theorem signedPermAct_def {n : ℕ} {R : Type*} [Ring R] (w : SignedPerm n) (x : Fin n → R) :
    signedPermAct w x = fun k ↦ (if w.sign k then (-1 : R) else 1) * x (w.perm k) := by
  rfl

@[simp]
theorem signedPermAct_apply {n : ℕ} {R : Type*} [Ring R]
    (w : SignedPerm n) (x : Fin n → R) (k : Fin n) :
    signedPermAct w x k = (if w.sign k then (-1 : R) else 1) * x (w.perm k) := by
  rfl

@[simp]
theorem signedPermAct_one {n : ℕ} {R : Type*} [Ring R] (x : Fin n → R) :
    signedPermAct (1 : SignedPerm n) x = x := by
  ext k
  simp [SignedPerm.one_sign, SignedPerm.one_perm]

/-- Right-action law for `signedPermAct`: acting by `a * b` acts first by `a` and then by `b`. -/
theorem signedPermAct_mul {n : ℕ} {R : Type*} [Ring R]
    (a b : SignedPerm n) (x : Fin n → R) :
    signedPermAct (a * b) x = signedPermAct b (signedPermAct a x) := by
  ext k
  simp only [signedPermAct_apply, SignedPerm.mul_sign, SignedPerm.mul_perm,
    Equiv.Perm.mul_apply, ← mul_assoc]
  by_cases ha : a.sign (b.perm k) <;> by_cases hb : b.sign k <;> simp [ha, hb]

@[simp]
theorem signedPermAct_inv_cancel {n : ℕ} {R : Type*} [Ring R]
    (w : SignedPerm n) (x : Fin n → R) :
    signedPermAct w⁻¹ (signedPermAct w x) = x := by
  rw [← signedPermAct_mul, mul_inv_cancel, signedPermAct_one]

@[simp]
theorem signedPermAct_cancel_inv {n : ℕ} {R : Type*} [Ring R]
    (w : SignedPerm n) (x : Fin n → R) :
    signedPermAct w (signedPermAct w⁻¹ x) = x := by
  rw [← signedPermAct_mul, inv_mul_cancel, signedPermAct_one]

/-- Each signed permutation acts bijectively on `Fin n → R`. -/
theorem signedPermAct_bijective {n : ℕ} {R : Type*} [Ring R] (w : SignedPerm n) :
    Function.Bijective (signedPermAct (R := R) w) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨signedPermAct w⁻¹, signedPermAct_inv_cancel w, signedPermAct_cancel_inv w⟩

theorem signedPermAct_add {n : ℕ} {R : Type*} [Ring R]
    (w : SignedPerm n) (x y : Fin n → R) :
    signedPermAct w (x + y) = signedPermAct w x + signedPermAct w y := by
  ext k
  simp [mul_add]

theorem signedPermAct_neg {n : ℕ} {R : Type*} [Ring R]
    (w : SignedPerm n) (x : Fin n → R) :
    signedPermAct w (-x) = -signedPermAct w x := by
  ext k
  simp [mul_neg]

theorem signedPermAct_smul {n : ℕ} {R S : Type*} [Ring R] [Monoid S]
    [DistribMulAction S R] [SMulCommClass S R R]
    (w : SignedPerm n) (c : S) (x : Fin n → R) :
    signedPermAct w (c • x) = c • signedPermAct w x := by
  ext k
  simp [mul_smul_comm]

/-- Compatibility of `signedPermAct` with real-to-complex coordinate coercion. -/
theorem signedPermAct_ofReal {n : ℕ} (w : SignedPerm n) (x : Fin n → ℝ) :
    signedPermAct w (fun i ↦ (x i : ℂ)) = fun i ↦ ((signedPermAct w x i : ℝ) : ℂ) := by
  ext k
  simp only [signedPermAct_apply]
  cases w.sign k <;> simp

/-- Action of a pure permutation (all signs positive). -/
theorem signedPermAct_ofPerm {n : ℕ} {R : Type*} [Ring R]
    (σ : Equiv.Perm (Fin n)) (x : Fin n → R) :
    signedPermAct ⟨σ, fun _ ↦ false⟩ x = x ∘ σ := by
  ext k
  simp

/-- Action of a single coordinate sign flip at index `i`. -/
theorem signedPermAct_signFlip {n : ℕ} {R : Type*} [Ring R]
    (i : Fin n) (x : Fin n → R) :
    signedPermAct ⟨1, fun k ↦ decide (k = i)⟩ x = fun k ↦ if k = i then -x k else x k := by
  ext k
  simp only [signedPermAct_apply, Equiv.Perm.one_apply]
  by_cases h : k = i <;> simp [h]

end SignedPermAct

/-! ### `GL_n` Toda kernels, operators, and wave functions -/

section GLToda

private lemma volume_fin_zero_univ :
    (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
  change Measure.pi (fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ = 1
  rw [show (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ ↦ Set.univ) by simp, Measure.pi_pi]
  simp

private lemma integral_fin_zero (f : (Fin 0 → ℝ) → ℂ) :
    ∫ y : Fin 0 → ℝ, f y = f Fin.elim0 := by
  have hcongr : f = fun _ ↦ f Fin.elim0 := by
    ext y
    congr 1
    exact Subsingleton.elim y Fin.elim0
  rw [hcongr, integral_const, Measure.real_def, volume_fin_zero_univ]
  simp

/-- Gauss-Givental raising integral kernel from `ℝ^n` to `ℝ^(n+1)` at spectral parameter `lam`. -/
noncomputable def glRaisingKernel (n : ℕ) (lam : ℂ)
    (x : Fin (n + 1) → ℝ) (y : Fin n → ℝ) : ℂ :=
  Complex.exp (Complex.I * lam * (((coordSum x : ℝ) : ℂ) - ((coordSum y : ℝ) : ℂ)) -
    ∑ j : Fin n, ((Real.exp (x j.castSucc - y j) + Real.exp (y j - x j.succ) : ℝ) : ℂ))

/-- Gauss-Givental raising integral operator `\Lambda_{n+1}(\lambda)`. -/
noncomputable def glRaisingOp (n : ℕ) (lam : ℂ)
    (φ : (Fin n → ℝ) → ℂ) (x : Fin (n + 1) → ℝ) : ℂ :=
  ∫ y : Fin n → ℝ, glRaisingKernel n lam x y * φ y

/-- Auxiliary raising kernel with the leading `x_0` phase factored out. -/
noncomputable def glAuxRaisingKernel (n : ℕ) (lam : ℂ)
    (x : Fin (n + 1) → ℝ) (y : Fin n → ℝ) : ℂ :=
  Complex.exp (-Complex.I * lam * (x 0 : ℂ)) * glRaisingKernel n lam x y

/-- Auxiliary raising operator with the leading `x_0` phase factored out. -/
noncomputable def glAuxRaisingOp (n : ℕ) (lam : ℂ)
    (φ : (Fin n → ℝ) → ℂ) (x : Fin (n + 1) → ℝ) : ℂ :=
  Complex.exp (-Complex.I * lam * (x 0 : ℂ)) * glRaisingOp n lam φ x

/-- Baxter `Q`-operator integral kernel on `ℝ^n × ℝ^n` at spectral parameter `lam`. -/
noncomputable def glBaxterKernel (n : ℕ) (lam : ℂ) (x y : Fin n → ℝ) : ℂ :=
  Complex.exp (Complex.I * lam * (((coordSum x : ℝ) : ℂ) - ((coordSum y : ℝ) : ℂ)) -
    (∑ j : Fin n, (Real.exp (x j - y j) : ℂ)) -
    (∑ j : Fin (n - 1), (Real.exp (y ⟨j.1, by omega⟩ - x ⟨j.1 + 1, by omega⟩) : ℂ)))

/-- Baxter `Q`-operator `Q_n(\lambda)` acting by integration against `glBaxterKernel`. -/
noncomputable def glBaxterOp (n : ℕ) (lam : ℂ)
    (φ : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) : ℂ :=
  ∫ y : Fin n → ℝ, glBaxterKernel n lam x y * φ y

/-- Formal transpose of an integral operator with kernel `K`. -/
noncomputable def transposeIntegralOp {m n : ℕ}
    (K : (Fin n → ℝ) → (Fin m → ℝ) → ℂ)
    (φ : (Fin n → ℝ) → ℂ) (x : Fin m → ℝ) : ℂ :=
  ∫ y : Fin n → ℝ, K y x * φ y

/-- Spatial reflection `(I_n φ)(x_0, ..., x_{n-1}) = φ(-x_{n-1}, ..., -x_0)`. -/
def spatialReflect {n : ℕ} {α : Type*} (φ : (Fin n → ℝ) → α) (x : Fin n → ℝ) : α :=
  φ (fun i ↦ -x i.rev)

/-- Recursive Gauss-Givental wave function `\Psi_n(\lambda; x)` for the quantum `GL_n` Toda
chain. -/
noncomputable def glWaveFunction : ∀ (n : ℕ), (Fin n → ℂ) → (Fin n → ℝ) → ℂ
  | 0 => fun _ _ ↦ 1
  | n + 1 => fun lam ↦
      glRaisingOp n (lam (Fin.last n)) (glWaveFunction n (fun j ↦ lam j.castSucc))

theorem glRaisingKernel_def (n : ℕ) (lam : ℂ)
    (x : Fin (n + 1) → ℝ) (y : Fin n → ℝ) :
    glRaisingKernel n lam x y =
      Complex.exp (Complex.I * lam * (((coordSum x : ℝ) : ℂ) - ((coordSum y : ℝ) : ℂ)) -
        ∑ j : Fin n,
          ((Real.exp (x j.castSucc - y j) + Real.exp (y j - x j.succ) : ℝ) : ℂ)) := by
  rfl

theorem glRaisingOp_def (n : ℕ) (lam : ℂ)
    (φ : (Fin n → ℝ) → ℂ) (x : Fin (n + 1) → ℝ) :
    glRaisingOp n lam φ x = ∫ y : Fin n → ℝ, glRaisingKernel n lam x y * φ y := by
  rfl

theorem glAuxRaisingKernel_def (n : ℕ) (lam : ℂ)
    (x : Fin (n + 1) → ℝ) (y : Fin n → ℝ) :
    glAuxRaisingKernel n lam x y =
      Complex.exp (-Complex.I * lam * (x 0 : ℂ)) * glRaisingKernel n lam x y := by
  rfl

theorem glAuxRaisingOp_def (n : ℕ) (lam : ℂ)
    (φ : (Fin n → ℝ) → ℂ) (x : Fin (n + 1) → ℝ) :
    glAuxRaisingOp n lam φ x =
      Complex.exp (-Complex.I * lam * (x 0 : ℂ)) * glRaisingOp n lam φ x := by
  rfl

theorem glBaxterKernel_def (n : ℕ) (lam : ℂ) (x y : Fin n → ℝ) :
    glBaxterKernel n lam x y =
      Complex.exp (Complex.I * lam * (((coordSum x : ℝ) : ℂ) - ((coordSum y : ℝ) : ℂ)) -
        (∑ j : Fin n, (Real.exp (x j - y j) : ℂ)) -
        (∑ j : Fin (n - 1),
          (Real.exp (y ⟨j.1, by omega⟩ - x ⟨j.1 + 1, by omega⟩) : ℂ))) := by
  rfl

theorem glBaxterOp_def (n : ℕ) (lam : ℂ) (φ : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) :
    glBaxterOp n lam φ x = ∫ y : Fin n → ℝ, glBaxterKernel n lam x y * φ y := by
  rfl

theorem transposeIntegralOp_def {m n : ℕ}
    (K : (Fin n → ℝ) → (Fin m → ℝ) → ℂ)
    (φ : (Fin n → ℝ) → ℂ) (x : Fin m → ℝ) :
    transposeIntegralOp K φ x = ∫ y : Fin n → ℝ, K y x * φ y := by
  rfl

theorem spatialReflect_def {n : ℕ} {α : Type*} (φ : (Fin n → ℝ) → α) :
    spatialReflect φ = fun x ↦ φ (fun i ↦ -x i.rev) := by
  rfl

@[simp]
theorem spatialReflect_apply {n : ℕ} {α : Type*}
    (φ : (Fin n → ℝ) → α) (x : Fin n → ℝ) :
    spatialReflect φ x = φ (fun i ↦ -x i.rev) := by
  rfl

@[simp]
theorem glRaisingKernel_zero (lam : ℂ) (x : Fin 1 → ℝ) (y : Fin 0 → ℝ) :
    glRaisingKernel 0 lam x y = Complex.exp (Complex.I * lam * (x 0 : ℂ)) := by
  simp [glRaisingKernel_def]

@[simp]
theorem glRaisingOp_zero (lam : ℂ) (φ : (Fin 0 → ℝ) → ℂ) (x : Fin 1 → ℝ) :
    glRaisingOp 0 lam φ x = Complex.exp (Complex.I * lam * (x 0 : ℂ)) * φ Fin.elim0 := by
  rw [glRaisingOp_def, integral_fin_zero, glRaisingKernel_zero]

@[simp]
theorem glWaveFunction_zero (lam : Fin 0 → ℂ) (x : Fin 0 → ℝ) :
    glWaveFunction 0 lam x = 1 := by
  rfl

theorem glWaveFunction_succ (n : ℕ) (lam : Fin (n + 1) → ℂ) (x : Fin (n + 1) → ℝ) :
    glWaveFunction (n + 1) lam x =
      glRaisingOp n (lam (Fin.last n)) (glWaveFunction n (fun j ↦ lam j.castSucc)) x := by
  rfl

@[simp]
theorem glWaveFunction_one (lam : Fin 1 → ℂ) (x : Fin 1 → ℝ) :
    glWaveFunction 1 lam x = Complex.exp (Complex.I * lam 0 * (x 0 : ℂ)) := by
  rw [glWaveFunction_succ, glRaisingOp_zero, glWaveFunction_zero, mul_one]
  rfl

/-- Additive spectral-parameter shift identity for the raising kernel. -/
theorem glRaisingKernel_add (n : ℕ) (lam rho : ℂ)
    (x : Fin (n + 1) → ℝ) (y : Fin n → ℝ) :
    glRaisingKernel n (lam + rho) x y =
      Complex.exp (Complex.I * rho * ((coordSum x : ℝ) : ℂ)) *
        glRaisingKernel n lam x y *
        Complex.exp (-Complex.I * rho * ((coordSum y : ℝ) : ℂ)) := by
  rw [glRaisingKernel_def, glRaisingKernel_def, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

/-- Additive spectral-parameter shift identity for the raising operator. -/
theorem glRaisingOp_add (n : ℕ) (lam rho : ℂ)
    (φ : (Fin n → ℝ) → ℂ) (x : Fin (n + 1) → ℝ) :
    glRaisingOp n (lam + rho) φ x =
      Complex.exp (Complex.I * rho * ((coordSum x : ℝ) : ℂ)) *
        glRaisingOp n lam
          (fun y ↦ Complex.exp (-Complex.I * rho * ((coordSum y : ℝ) : ℂ)) * φ y) x := by
  rw [glRaisingOp_def, glRaisingOp_def, ← integral_const_mul]
  congr 1
  ext y
  rw [glRaisingKernel_add]
  ring

/-- Translation equivariance of the `GL_n` Toda wave function under uniform spectral shifts. -/
theorem glWaveFunction_shift (n : ℕ) (lam : Fin n → ℂ) (rho : ℂ) (x : Fin n → ℝ) :
    glWaveFunction n (fun j ↦ lam j + rho) x =
      Complex.exp (Complex.I * rho * ((coordSum x : ℝ) : ℂ)) * glWaveFunction n lam x := by
  induction n generalizing rho with
  | zero =>
    simp [glWaveFunction_zero]
  | succ n ih =>
    rw [glWaveFunction_succ, glWaveFunction_succ, glRaisingOp_add]
    congr 1
    rw [glRaisingOp_def, glRaisingOp_def]
    congr 1
    ext y
    rw [ih (fun j ↦ lam j.castSucc) rho y]
    rw [← mul_assoc (Complex.exp (-Complex.I * rho * ((coordSum y : ℝ) : ℂ))), ← Complex.exp_add]
    have hzero :
        -Complex.I * rho * ((coordSum y : ℝ) : ℂ) +
          Complex.I * rho * ((coordSum y : ℝ) : ℂ) = 0 := by
      ring
    rw [hzero, Complex.exp_zero, one_mul]

/-- Complex conjugation of the raising kernel at a real spectral parameter flips the sign of
`lam`. -/
theorem glRaisingKernel_conj (n : ℕ) (lam : ℝ)
    (x : Fin (n + 1) → ℝ) (y : Fin n → ℝ) :
    star (glRaisingKernel n (lam : ℂ) x y) = glRaisingKernel n ((-lam : ℝ) : ℂ) x y := by
  rw [glRaisingKernel_def, glRaisingKernel_def, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal, map_sum,
    Complex.ofReal_neg]
  ring

/-- Complex conjugation of the `GL_n` wave function at real spectral parameters negates all
spectral parameters. -/
theorem glWaveFunction_conj (n : ℕ) (lam : Fin n → ℝ) (x : Fin n → ℝ) :
    star (glWaveFunction n (fun j ↦ (lam j : ℂ)) x) =
      glWaveFunction n (fun j ↦ ((-lam j : ℝ) : ℂ)) x := by
  induction n with
  | zero =>
    simp [glWaveFunction_zero]
  | succ n ih =>
    rw [glWaveFunction_succ, glWaveFunction_succ, glRaisingOp_def, glRaisingOp_def,
      Complex.star_def, ← integral_conj]
    congr 1
    ext y
    rw [map_mul, ← Complex.star_def, glRaisingKernel_conj, ih (fun j ↦ lam j.castSucc) y]

/-- Exact modulus of the raising kernel at a real spectral parameter, equal to the real part of
the zero-parameter kernel. -/
theorem glRaisingKernel_norm_eq_zero_re (n : ℕ) (lam : ℝ)
    (x : Fin (n + 1) → ℝ) (y : Fin n → ℝ) :
    ‖glRaisingKernel n (lam : ℂ) x y‖ = (glRaisingKernel n 0 x y).re := by
  rw [glRaisingKernel_def, glRaisingKernel_def, Complex.norm_exp]
  have hzero :
      (Complex.exp
        (Complex.I * 0 * (((coordSum x : ℝ) : ℂ) - ((coordSum y : ℝ) : ℂ)) -
          ∑ j : Fin n,
            ((Real.exp (x j.castSucc - y j) + Real.exp (y j - x j.succ) : ℝ) : ℂ))).re =
      Real.exp (-∑ j : Fin n, (Real.exp (x j.castSucc - y j) + Real.exp (y j - x j.succ))) := by
    have harg :
        Complex.I * 0 * (((coordSum x : ℝ) : ℂ) - ((coordSum y : ℝ) : ℂ)) -
          ∑ j : Fin n,
            ((Real.exp (x j.castSucc - y j) + Real.exp (y j - x j.succ) : ℝ) : ℂ) =
        ((-∑ j : Fin n,
          (Real.exp (x j.castSucc - y j) + Real.exp (y j - x j.succ)) : ℝ) : ℂ) := by
      simp
    rw [harg, ← Complex.ofReal_exp, Complex.ofReal_re]
  rw [hzero]
  congr 1
  have hre :
      (Complex.I * (lam : ℂ) * (((coordSum x : ℝ) : ℂ) - ((coordSum y : ℝ) : ℂ))).re = 0 := by
    have hmul :
        Complex.I * (lam : ℂ) * (((coordSum x : ℝ) : ℂ) - ((coordSum y : ℝ) : ℂ)) =
          ((lam * (coordSum x - coordSum y) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hmul, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  rw [Complex.sub_re, hre, zero_sub, Complex.re_sum]
  simp only [Complex.ofReal_re]

/-- Pointwise norm bound comparing the raising kernel at real `lam` to `lam = 0`. -/
theorem glRaisingKernel_norm_le_zero (n : ℕ) (lam : ℝ)
    (x : Fin (n + 1) → ℝ) (y : Fin n → ℝ) :
    ‖glRaisingKernel n (lam : ℂ) x y‖ ≤ ‖glRaisingKernel n 0 x y‖ := by
  rw [glRaisingKernel_norm_eq_zero_re]
  exact Complex.re_le_norm _

@[simp]
theorem glBaxterKernel_zero (lam : ℂ) (x y : Fin 0 → ℝ) :
    glBaxterKernel 0 lam x y = 1 := by
  simp [glBaxterKernel_def]

@[simp]
theorem glBaxterOp_zero (lam : ℂ) (φ : (Fin 0 → ℝ) → ℂ) (x : Fin 0 → ℝ) :
    glBaxterOp 0 lam φ x = φ Fin.elim0 := by
  rw [glBaxterOp_def, integral_fin_zero, glBaxterKernel_zero, one_mul]

/-- Spatial reflection is an involution. -/
theorem spatialReflect_involutive {n : ℕ} {α : Type*} :
    Function.Involutive (spatialReflect (n := n) (α := α)) := by
  intro φ
  ext x
  simp [spatialReflect_apply]

/-- Reflection-transpose symmetry of the Baxter kernel, expressing `Q_n^t(λ) = I_n Q_n(λ) I_n`. -/
theorem spatialReflect_glBaxterKernel (n : ℕ) (lam : ℂ) (x y : Fin n → ℝ) :
    glBaxterKernel n lam (fun i ↦ -y i.rev) (fun i ↦ -x i.rev) =
      glBaxterKernel n lam x y := by
  rw [glBaxterKernel_def, glBaxterKernel_def]
  congr 1
  have hcoord :
      coordSum (fun i : Fin n ↦ -y i.rev) - coordSum (fun i : Fin n ↦ -x i.rev) =
        coordSum x - coordSum y := by
    have hy : coordSum (fun i : Fin n ↦ -y i.rev) = -coordSum y := by
      have h1 : (fun i : Fin n ↦ -y i.rev) = -(y ∘ Fin.revPerm) := by
        ext i
        rfl
      rw [h1, coordSum_neg, coordSum_comp_perm]
    have hx : coordSum (fun i : Fin n ↦ -x i.rev) = -coordSum x := by
      have h1 : (fun i : Fin n ↦ -x i.rev) = -(x ∘ Fin.revPerm) := by
        ext i
        rfl
      rw [h1, coordSum_neg, coordSum_comp_perm]
    rw [hy, hx]
    ring
  have hsum1 :
      (∑ j : Fin n, (Real.exp (-y j.rev - -x j.rev) : ℂ)) =
        ∑ j : Fin n, (Real.exp (x j - y j) : ℂ) := by
    refine Fintype.sum_equiv Fin.revPerm _ _ (fun j ↦ ?_)
    congr 2
    simp only [Fin.revPerm_apply]
    ring
  have hsum2 :
      (∑ j : Fin (n - 1),
        (Real.exp (-x (⟨j.1, by omega⟩ : Fin n).rev -
          -y (⟨j.1 + 1, by omega⟩ : Fin n).rev) : ℂ)) =
        ∑ j : Fin (n - 1),
          (Real.exp (y ⟨j.1, by omega⟩ - x ⟨j.1 + 1, by omega⟩) : ℂ) := by
    refine Fintype.sum_equiv Fin.revPerm _ _ (fun j ↦ ?_)
    have hrev1 : (⟨j.1 + 1, by omega⟩ : Fin n).rev = ⟨j.rev.1, by omega⟩ := by
      ext
      simp only [Fin.val_rev]
      omega
    have hrev0 : (⟨j.1, by omega⟩ : Fin n).rev = ⟨j.rev.1 + 1, by omega⟩ := by
      ext
      simp only [Fin.val_rev]
      omega
    rw [hrev1, hrev0]
    congr 2
    change -x ⟨j.rev.1 + 1, _⟩ - -y ⟨j.rev.1, _⟩ = y ⟨j.rev.1, _⟩ - x ⟨j.rev.1 + 1, _⟩
    ring
  have hcoordC :
      ((coordSum (fun i : Fin n ↦ -y i.rev) : ℝ) : ℂ) -
        ((coordSum (fun i : Fin n ↦ -x i.rev) : ℝ) : ℂ) =
      ((coordSum x : ℝ) : ℂ) - ((coordSum y : ℝ) : ℂ) := by
    exact_mod_cast hcoord
  rw [hcoordC, hsum1, hsum2]

end GLToda

/-! ### `GL_n` spectral measure -/

section SpectralMeasure

/-- The `GL_n` Toda spectral measure density
`\hat{\mu}(\lambda) = (n! (2\pi)^n)^{-1} \prod_{j \ne k} \Gamma(i(\lambda_j - \lambda_k))^{-1}`.
-/
noncomputable def glSpectralMeasure {n : ℕ} (lam : Fin n → ℂ) : ℂ :=
  ((n.factorial : ℂ) * (2 * Real.pi) ^ n)⁻¹ *
    ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
      (Complex.Gamma (Complex.I * lam p.1 - Complex.I * lam p.2))⁻¹

theorem glSpectralMeasure_def {n : ℕ} (lam : Fin n → ℂ) :
    glSpectralMeasure lam =
      ((n.factorial : ℂ) * (2 * Real.pi) ^ n)⁻¹ *
        ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
          (Complex.Gamma (Complex.I * lam p.1 - Complex.I * lam p.2))⁻¹ := by
  rfl

@[simp]
theorem glSpectralMeasure_zero (lam : Fin 0 → ℂ) : glSpectralMeasure lam = 1 := by
  simp [glSpectralMeasure_def]

@[simp]
theorem glSpectralMeasure_one (lam : Fin 1 → ℂ) :
    glSpectralMeasure lam = (2 * (Real.pi : ℂ))⁻¹ := by
  have hempty :
      Finset.univ.filter (fun p : Fin 1 × Fin 1 ↦ p.1 ≠ p.2) = ∅ := by
    ext p
    simp [Subsingleton.elim p.1 p.2]
  simp [glSpectralMeasure_def, hempty]

/-- Sign-reversal invariance of the `GL_n` spectral measure. -/
theorem glSpectralMeasure_neg {n : ℕ} (lam : Fin n → ℂ) :
    glSpectralMeasure (-lam) = glSpectralMeasure lam := by
  rw [glSpectralMeasure_def, glSpectralMeasure_def]
  congr 1
  refine Finset.prod_equiv (Equiv.prodComm (Fin n) (Fin n)) (fun p ↦ ?_) (fun p _ ↦ ?_)
  · simp [ne_comm]
  · simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, Pi.neg_apply]
    congr 2
    ring

/-- Permutation invariance of the `GL_n` spectral measure. -/
theorem glSpectralMeasure_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (lam : Fin n → ℂ) :
    glSpectralMeasure (lam ∘ σ) = glSpectralMeasure lam := by
  rw [glSpectralMeasure_def, glSpectralMeasure_def]
  congr 1
  refine Finset.prod_equiv (Equiv.prodCongr σ σ) (fun p ↦ ?_) (fun p _ ↦ ?_)
  · simp
  · rfl

private lemma inv_gamma_mul_inv_gamma_neg_I (w : ℂ) :
    (Complex.Gamma (Complex.I * w))⁻¹ * (Complex.Gamma (-(Complex.I * w)))⁻¹ =
      w * Complex.sinh (Real.pi * w) / Real.pi := by
  set z : ℂ := Complex.I * w
  have hsin_eq : Complex.sin (Real.pi * z) = Complex.sinh (Real.pi * w) * Complex.I := by
    have harg : (Real.pi : ℂ) * z = ((Real.pi : ℂ) * w) * Complex.I := by
      dsimp [z]
      ring
    rw [harg, Complex.sin_mul_I]
  by_cases hsin : Complex.sin (Real.pi * z) = 0
  · have hsinh : Complex.sinh (Real.pi * w) = 0 := by
      have hmul : Complex.sinh (Real.pi * w) * Complex.I = 0 := hsin_eq ▸ hsin
      exact (mul_eq_zero.mp hmul).resolve_right Complex.I_ne_zero
    rw [hsinh, mul_zero, zero_div]
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp hsin
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hz : z = (k : ℂ) := mul_left_cancel₀ hpi (by rw [hk, mul_comm])
    by_cases hk0 : k ≤ 0
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = -(m : ℤ) := ⟨(-k).toNat, by omega⟩
      have hzm : z = -(m : ℂ) := by
        rw [hz, hm]
        push_cast
        rfl
      rw [hzm, Complex.Gamma_neg_nat_eq_zero, inv_zero, zero_mul]
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = (m : ℤ) := ⟨k.toNat, by omega⟩
      have hzm : -z = -(m : ℂ) := by
        rw [hz, hm]
        push_cast
        rfl
      rw [hzm, Complex.Gamma_neg_nat_eq_zero, inv_zero, mul_zero]
  · have hz0 : z ≠ 0 := by
      intro h
      apply hsin
      simp [h]
    have hrefl := Complex.Gamma_mul_Gamma_one_sub z
    have hadd : Complex.Gamma (1 - z) = (-z) * Complex.Gamma (-z) := by
      rw [show (1 : ℂ) - z = -z + 1 by ring]
      exact Complex.Gamma_add_one (-z) (neg_ne_zero.mpr hz0)
    rw [hadd] at hrefl
    have hprod :
        Complex.Gamma z * Complex.Gamma (-z) =
          (Real.pi : ℂ) / ((-z) * Complex.sin (Real.pi * z)) := by
      have h1 : (-z) * (Complex.Gamma z * Complex.Gamma (-z)) =
          (Real.pi : ℂ) / Complex.sin (Real.pi * z) := by
        linear_combination hrefl
      rw [eq_div_iff (mul_ne_zero (neg_ne_zero.mpr hz0) hsin)]
      have h2 :
          (Complex.Gamma z * Complex.Gamma (-z)) * (-z) * Complex.sin (Real.pi * z) =
            (Real.pi : ℂ) := by
        calc
          (Complex.Gamma z * Complex.Gamma (-z)) * (-z) * Complex.sin (Real.pi * z)
              = ((-z) * (Complex.Gamma z * Complex.Gamma (-z))) * Complex.sin (Real.pi * z) := by
                ring
          _ = ((Real.pi : ℂ) / Complex.sin (Real.pi * z)) * Complex.sin (Real.pi * z) := by
                rw [h1]
          _ = (Real.pi : ℂ) := div_mul_cancel₀ _ hsin
      linear_combination h2
    rw [← mul_inv, hprod, inv_div, hsin_eq]
    congr 1
    dsimp [z]
    calc
      -(Complex.I * w) * (Complex.sinh (Real.pi * w) * Complex.I)
          = -(Complex.I * Complex.I) * (w * Complex.sinh (Real.pi * w)) := by ring
      _ = w * Complex.sinh (Real.pi * w) := by rw [Complex.I_mul_I]; ring

/-- Evaluation of the `GL_n` spectral measure as a product of hyperbolic sines over ordered pairs
`i < j`, valid for all `lam : Fin n → ℂ` (including coincidences and poles). -/
theorem glSpectralMeasure_eq_sinh_prod {n : ℕ} (lam : Fin n → ℂ) :
    glSpectralMeasure lam =
      ((n.factorial : ℂ) * (2 * Real.pi) ^ n)⁻¹ *
        ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          ((lam p.1 - lam p.2) * Complex.sinh (Real.pi * (lam p.1 - lam p.2)) / Real.pi) := by
  rw [glSpectralMeasure_def]
  congr 1
  set S_lt := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  set S_gt := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1)
  have hunion :
      Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2) = S_lt ∪ S_gt := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S_lt, S_gt]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint S_lt S_gt := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_lt, S_gt] at h1 h2
    exact lt_asymm h1 h2
  rw [hunion, Finset.prod_union hdisj]
  have hgt :
      ∏ p ∈ S_gt, (Complex.Gamma (Complex.I * lam p.1 - Complex.I * lam p.2))⁻¹ =
        ∏ p ∈ S_lt, (Complex.Gamma (Complex.I * lam p.2 - Complex.I * lam p.1))⁻¹ := by
    refine Finset.prod_equiv (Equiv.prodComm (Fin n) (Fin n)) (fun p ↦ ?_) (fun p _ ↦ ?_)
    · simp [S_gt, S_lt]
    · rfl
  rw [hgt, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun p _ ↦ ?_)
  have h1 : Complex.I * lam p.1 - Complex.I * lam p.2 = Complex.I * (lam p.1 - lam p.2) := by
    ring
  have h2 :
      Complex.I * lam p.2 - Complex.I * lam p.1 = -(Complex.I * (lam p.1 - lam p.2)) := by
    ring
  rw [h1, h2]
  exact inv_gamma_mul_inv_gamma_neg_I (lam p.1 - lam p.2)

end SpectralMeasure

end TodaChain
