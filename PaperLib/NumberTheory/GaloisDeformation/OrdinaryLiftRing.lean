module

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ordinary Galois Lifting Rings, Inertial Types, and CHT Numerical Balance

Algebraic and linear-algebraic foundations of local ordinary Galois lifting rings at split places
above an odd prime and the global Clozel–Harris–Taylor numerical criterion:

1. Strictly decreasing regular Hodge–Tate weights, monotonicity and antitonicity of negated and
   reversed weight sequences, minimum span bounds, smooth finite-order inertial types, mixed local
   ordinary inertial characters, and the torsion-versus-cyclotomic separation theorem establishing
   unique weight recovery and pairwise distinctness of inertial eigenvalues.
2. Typed upper-triangular local ordinary lifts into `Matrix.GeneralLinearGroup (Fin n) R`,
   invariance under right multiplication of the frame by the upper-triangular Borel subgroup,
   inertial determinant and trace formulas, and generic Borel flag uniqueness over any integral
   domain when the cyclotomic character admits a torsion-free inertial element.
3. Local generic-fiber formal completion coordinate rings modeled on multivariate formal power
   series `MvPowerSeries (Fin D) K` of relative dimension `n ^ 2 + dv * (n * (n - 1) / 2)`, domain
   and local-ring structure, maximal-ideal characterization, surjective linear cotangent projection
   annihilating the square of the maximal ideal, and cotangent dimension formulas.
4. The Clozel–Harris–Taylor odd archimedean adjoint involution `X ↦ -Xᵀ` on `n × n` matrices over a
   characteristic-zero field, direct-sum decomposition into skew-symmetric and symmetric subspaces
   of dimensions `n * (n - 1) / 2` and `n * (n + 1) / 2`, exact global cancellation between local
   generic ordinary dimensions, framing variables, and archimedean odd invariants, patched
   generator balance, and sharpness under even archimedean sign or colliding weights.
5. Explicit non-scalar rank-2 and rank-3 typed ordinary lifts over `ℚ` and `ZMod 7` with
   nontrivial order-2 and order-3 inertial types and non-upper-triangular ambient frames.

## References

* T. Barnet-Lamb, T. Gee, and D. Geraghty, *The Sato–Tate conjecture for Hilbert modular forms*,
  J. Amer. Math. Soc. 24 (2011), 411–469, Sections 2–3.
* D. Geraghty, *Modularity lifting theorems for ordinary Galois representations*, Compos. Math.
  155 (2019), 181–241, Section 3.
* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some l-adic lifts of automorphic mod l
  Galois representations*, Publ. Math. Inst. Hautes Études Sci. 108 (2008), 1–181, Section 2.
-/

@[expose] public section

open scoped Matrix

namespace NumberTheory.GaloisDeformation.OrdinaryLiftRing

/-! ### 1. Regular Hodge–Tate Weights and Minimum Span Bounds -/

/-- A Hodge–Tate weight tuple `lam : Fin n → ℤ` is strictly regular if `i < j` implies
`lam j < lam i`. -/
def IsStrictRegWeight {n : ℕ} (lam : Fin n → ℤ) : Prop :=
  ∀ i j : Fin n, i < j → lam j < lam i

/-- Definitional unfolding of `IsStrictRegWeight`. -/
@[scoped simp] theorem isStrictRegWeight_iff {n : ℕ} {lam : Fin n → ℤ} :
    IsStrictRegWeight lam ↔ ∀ i j : Fin n, i < j → lam j < lam i := Iff.rfl

/-- A strictly regular Hodge–Tate weight tuple is strictly antitone on `Fin n`. -/
theorem strictAnti_of_regWeight {n : ℕ} {lam : Fin n → ℤ} (hlam : IsStrictRegWeight lam) :
    StrictAnti lam := fun i j hij ↦ hlam i j hij

/-- Under `IsStrictRegWeight lam`, the negated sequence `j ↦ -lam j` is strictly monotone. -/
theorem strictMono_neg_weight {n : ℕ} {lam : Fin n → ℤ} (hlam : IsStrictRegWeight lam) :
    StrictMono (fun j : Fin n ↦ -lam j) := fun i j hij ↦ neg_lt_neg (hlam i j hij)

/-- Under `IsStrictRegWeight lam`, `j ↦ lam (Fin.rev j)` is strictly monotone. -/
theorem strictMono_rev_weight {n : ℕ} {lam : Fin n → ℤ} (hlam : IsStrictRegWeight lam) :
    StrictMono (fun j : Fin n ↦ lam (Fin.rev j)) :=
  fun i j hij ↦ hlam (Fin.rev j) (Fin.rev i) (Fin.rev_lt_rev.mpr hij)

/-- Under `IsStrictRegWeight lam`, `j ↦ -lam (Fin.rev j)` is strictly antitone. -/
theorem strictAnti_neg_rev_weight {n : ℕ} {lam : Fin n → ℤ} (hlam : IsStrictRegWeight lam) :
    StrictAnti (fun j : Fin n ↦ -lam (Fin.rev j)) :=
  fun i j hij ↦ neg_lt_neg (hlam (Fin.rev j) (Fin.rev i) (Fin.rev_lt_rev.mpr hij))

/-- A strictly regular Hodge–Tate weight tuple is injective. -/
theorem injective_of_regWeight {n : ℕ} {lam : Fin n → ℤ} (hlam : IsStrictRegWeight lam) :
    Function.Injective lam := (strictAnti_of_regWeight hlam).injective

/-- Under `IsStrictRegWeight lam`, the Borel exponent `j ↦ -lam (Fin.rev j)` is injective. -/
theorem injective_neg_rev_weight {n : ℕ} {lam : Fin n → ℤ} (hlam : IsStrictRegWeight lam) :
    Function.Injective (fun j : Fin n ↦ -lam (Fin.rev j)) :=
  (strictAnti_neg_rev_weight hlam).injective

/-- Pairwise integer gap lower bound for a strictly regular weight tuple: if `i ≤ j` in `Fin n`,
then `j - i ≤ lam i - lam j`. -/
theorem regWeight_step_gap_le {n : ℕ} {lam : Fin n → ℤ}
    (hlam : IsStrictRegWeight lam) (i j : Fin n) (hij : i.val ≤ j.val) :
    ((j.val - i.val : ℕ) : ℤ) ≤ lam i - lam j := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
  induction d generalizing j with
  | zero =>
    have heq : i = j := Fin.ext (by omega)
    subst heq
    simp
  | succ k ih =>
    let j' : Fin n := ⟨i.val + k, by omega⟩
    have hj'val : j'.val = i.val + k := rfl
    have hprev : ((j'.val - i.val : ℕ) : ℤ) ≤ lam i - lam j' := ih j' (by omega) hj'val
    have hj'lt : j' < j := by
      rw [Fin.lt_def, hj'val]
      omega
    have hstep : lam j < lam j' := hlam j' j hj'lt
    have hdiff : j.val - i.val = (j'.val - i.val) + 1 := by
      rw [hj'val]
      omega
    rw [hdiff, Nat.cast_add, Nat.cast_one]
    omega

/-- Minimum total span of a strictly regular Hodge–Tate weight tuple in rank `2 ≤ n`:
`n - 1 ≤ lam 0 - lam (n - 1)`. -/
theorem regWeight_span_lower_bound {n : ℕ} (hn : 2 ≤ n) {lam : Fin n → ℤ}
    (hlam : IsStrictRegWeight lam) :
    ((n - 1 : ℕ) : ℤ) ≤ lam ⟨0, by omega⟩ - lam ⟨n - 1, by omega⟩ := by
  simpa using regWeight_step_gap_le hlam ⟨0, by omega⟩ ⟨n - 1, by omega⟩ (by simp)

/-- The canonical consecutive regular Hodge–Tate weight tuple `i ↦ (n - 1) - i`. -/
def stdRegWeight (n : ℕ) : Fin n → ℤ := fun i ↦ ((n : ℤ) - 1) - (i.val : ℤ)

/-- Evaluation of `stdRegWeight`. -/
@[scoped simp] theorem stdRegWeight_apply (n : ℕ) (i : Fin n) :
    stdRegWeight n i = ((n : ℤ) - 1) - (i.val : ℤ) := rfl

/-- The canonical weight tuple `stdRegWeight n` is strictly regular for every `n`. -/
theorem isStrictRegWeight_std (n : ℕ) : IsStrictRegWeight (stdRegWeight n) := by
  intro i j hij
  rw [Fin.lt_def] at hij
  simp only [stdRegWeight_apply]
  omega

/-- The canonical tuple `stdRegWeight n` attains the minimum span `n - 1` with equality. -/
theorem stdRegWeight_span_eq {n : ℕ} (hn : 2 ≤ n) :
    stdRegWeight n ⟨0, by omega⟩ - stdRegWeight n ⟨n - 1, by omega⟩ = ((n - 1 : ℕ) : ℤ) := by
  simp only [stdRegWeight_apply]
  omega

/-- Affine-dilated regular weight family `i ↦ shift + step * ((n - 1) - i)`. -/
def dilatedRegWeight (n : ℕ) (step shift : ℤ) : Fin n → ℤ :=
  fun i ↦ shift + step * (((n : ℤ) - 1) - (i.val : ℤ))

/-- Evaluation of `dilatedRegWeight`. -/
@[scoped simp] theorem dilatedRegWeight_apply (n : ℕ) (step shift : ℤ) (i : Fin n) :
    dilatedRegWeight n step shift i = shift + step * (((n : ℤ) - 1) - (i.val : ℤ)) := rfl

/-- For any positive integer step `1 ≤ step`, `dilatedRegWeight n step shift` is strictly
regular. -/
theorem isStrictRegWeight_dilated (n : ℕ) {step : ℤ} (shift : ℤ) (hstep : 1 ≤ step) :
    IsStrictRegWeight (dilatedRegWeight n step shift) := by
  intro i j hij
  rw [Fin.lt_def] at hij
  simp only [dilatedRegWeight_apply]
  have hmul : step * 1 ≤ step * ((j.val : ℤ) - (i.val : ℤ)) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hrew : (shift + step * (((n : ℤ) - 1) - (i.val : ℤ))) -
      (shift + step * (((n : ℤ) - 1) - (j.val : ℤ))) =
      step * ((j.val : ℤ) - (i.val : ℤ)) := by ring
  omega

/-! ### 2. Smooth Finite-Order Inertial Types and Torsion-vs-Cyclotomic Separation -/

/-- A family of inertial characters `tau : Fin n → (I →* Rˣ)` is a finite-order inertial type of
exponent `m` if `1 ≤ m` and every value `tau j σ` has multiplicative exponent dividing `m`. -/
def IsFiniteInertialType {n : ℕ} {I R : Type*} [Group I] [CommRing R]
    (m : ℕ) (tau : Fin n → (I →* Rˣ)) : Prop :=
  1 ≤ m ∧ ∀ (j : Fin n) (σ : I), (tau j σ) ^ m = 1

/-- Definitional unfolding of `IsFiniteInertialType`. -/
@[scoped simp] theorem isFiniteInertialType_iff {n : ℕ} {I R : Type*} [Group I] [CommRing R]
    {m : ℕ} {tau : Fin n → (I →* Rˣ)} :
    IsFiniteInertialType m tau ↔ 1 ≤ m ∧ ∀ (j : Fin n) (σ : I), (tau j σ) ^ m = 1 := Iff.rfl

/-- The `j`-th mixed local ordinary inertial character `σ ↦ tau_j(σ) * cyc(σ)^{-lam_{n - 1 - j}}`
governing the `j`-th diagonal quotient of an ordinary Galois lift at a split place. -/
def mixedInertialChar {n : ℕ} {I R : Type*} [Group I] [CommRing R]
    (cyc : I →* Rˣ) (lam : Fin n → ℤ) (tau : Fin n → (I →* Rˣ)) (j : Fin n) : I →* Rˣ where
  toFun σ := tau j σ * (cyc σ) ^ (-lam (Fin.rev j))
  map_one' := by simp
  map_mul' σ₁ σ₂ := by
    simp only [map_mul, mul_zpow]
    exact mul_mul_mul_comm (tau j σ₁) (tau j σ₂) _ _

/-- Evaluation of `mixedInertialChar`. -/
@[scoped simp] theorem mixedInertialChar_apply {n : ℕ} {I R : Type*} [Group I] [CommRing R]
    (cyc : I →* Rˣ) (lam : Fin n → ℤ) (tau : Fin n → (I →* Rˣ)) (j : Fin n) (σ : I) :
    mixedInertialChar cyc lam tau j σ = tau j σ * (cyc σ) ^ (-lam (Fin.rev j)) := rfl

/-- The trivial inertial type sending every index and inertial element to `1`. -/
def trivInertialType (n : ℕ) (I R : Type*) [Group I] [CommRing R] : Fin n → (I →* Rˣ) := fun _ ↦ 1

/-- Evaluation of `trivInertialType`. -/
@[scoped simp] theorem trivInertialType_apply (n : ℕ) (I R : Type*) [Group I] [CommRing R]
    (j : Fin n) (σ : I) : trivInertialType n I R j σ = 1 := rfl

/-- The trivial inertial type has finite exponent `m` for every `1 ≤ m`. -/
theorem isFiniteType_triv (n : ℕ) (I R : Type*) [Group I] [CommRing R] {m : ℕ} (hm : 1 ≤ m) :
    IsFiniteInertialType m (trivInertialType n I R) := ⟨hm, fun _ _ ↦ by simp⟩

/-- Exponent divisibility monotonicity for `IsFiniteInertialType`. -/
theorem isFiniteType_of_dvd {n : ℕ} {I R : Type*} [Group I] [CommRing R]
    {m m' : ℕ} {tau : Fin n → (I →* Rˣ)}
    (htau : IsFiniteInertialType m tau) (hdvd : m ∣ m') (hm' : 1 ≤ m') :
    IsFiniteInertialType m' tau := by
  refine ⟨hm', fun j σ ↦ ?_⟩
  rcases hdvd with ⟨k, rfl⟩
  rw [pow_mul, htau.2 j σ, one_pow]

/-- Torsion-vs-cyclotomic annihilation: raising `mixedInertialChar` to the finite exponent `m` of
the inertial type `tau` kills `tau_j(σ)` completely and isolates `(cyc σ)^(-m * lam_{n-1-j})`. -/
theorem mixedInertialChar_pow_order {n : ℕ} {I R : Type*} [Group I] [CommRing R]
    (cyc : I →* Rˣ) (lam : Fin n → ℤ) {m : ℕ} {tau : Fin n → (I →* Rˣ)}
    (htau : IsFiniteInertialType m tau) (j : Fin n) (σ : I) :
    (mixedInertialChar cyc lam tau j σ) ^ m = (cyc σ) ^ (-(m : ℤ) * lam (Fin.rev j)) := by
  rw [mixedInertialChar_apply, mul_pow, htau.2 j σ, one_mul, ← zpow_natCast, ← zpow_mul]
  congr 1
  ring

private theorem zpow_eq_imp_exp_eq {G : Type*} [Group G] {u : G}
    (hu : ∀ k : ℤ, u ^ k = 1 → k = 0) {a b : ℤ} (hab : u ^ a = u ^ b) :
    a = b := by
  have h1 : u ^ (a - b) = 1 := by rw [zpow_sub, hab, mul_inv_cancel]
  have h0 : a - b = 0 := hu (a - b) h1
  omega

/-- Unique pointwise weight recovery: at any inertial element `σ` where `cyc σ` is torsion-free,
equality of two mixed inertial characters with arbitrary finite-order inertial types `tau₁, tau₂`
forces equality of their Hodge–Tate weights at `Fin.rev j`. -/
theorem eq_weight_at_of_mixedChar_eq {n : ℕ} {I R : Type*} [Group I] [CommRing R]
    {cyc : I →* Rˣ} {lam₁ lam₂ : Fin n → ℤ} {m₁ m₂ : ℕ}
    {tau₁ tau₂ : Fin n → (I →* Rˣ)} {j : Fin n} {σ : I}
    (htau₁ : IsFiniteInertialType m₁ tau₁) (htau₂ : IsFiniteInertialType m₂ tau₂)
    (hcyc : ∀ k : ℤ, (cyc σ) ^ k = 1 → k = 0)
    (heq : mixedInertialChar cyc lam₁ tau₁ j σ = mixedInertialChar cyc lam₂ tau₂ j σ) :
    lam₁ (Fin.rev j) = lam₂ (Fin.rev j) := by
  have hm12 : 1 ≤ m₁ * m₂ := Nat.mul_pos htau₁.1 htau₂.1
  have ht1 := isFiniteType_of_dvd htau₁ (dvd_mul_right m₁ m₂) hm12
  have ht2 := isFiniteType_of_dvd htau₂ (dvd_mul_left m₂ m₁) hm12
  have hp := congrArg (fun u ↦ u ^ (m₁ * m₂)) heq
  rw [mixedInertialChar_pow_order cyc lam₁ ht1 j σ,
    mixedInertialChar_pow_order cyc lam₂ ht2 j σ] at hp
  have hexp := zpow_eq_imp_exp_eq hcyc hp
  have hmnz : ((m₁ * m₂ : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (by omega : m₁ * m₂ ≠ 0)
  have hsub : ((m₁ * m₂ : ℕ) : ℤ) * (lam₂ (Fin.rev j) - lam₁ (Fin.rev j)) = 0 := by
    calc ((m₁ * m₂ : ℕ) : ℤ) * (lam₂ (Fin.rev j) - lam₁ (Fin.rev j))
        = (-((m₁ * m₂ : ℕ) : ℤ) * lam₁ (Fin.rev j)) -
            (-((m₁ * m₂ : ℕ) : ℤ) * lam₂ (Fin.rev j)) := by ring
      _ = 0 := sub_eq_zero.mpr hexp
  have hdiff := (mul_eq_zero.mp hsub).resolve_left hmnz
  omega

/-- Global weight tuple uniqueness from inertial characters at a single torsion-free element `σ`. -/
theorem eq_weight_of_mixedChar_eq {n : ℕ} {I R : Type*} [Group I] [CommRing R]
    {cyc : I →* Rˣ} {lam₁ lam₂ : Fin n → ℤ} {m₁ m₂ : ℕ}
    {tau₁ tau₂ : Fin n → (I →* Rˣ)} {σ : I}
    (htau₁ : IsFiniteInertialType m₁ tau₁) (htau₂ : IsFiniteInertialType m₂ tau₂)
    (hcyc : ∀ k : ℤ, (cyc σ) ^ k = 1 → k = 0)
    (heq : ∀ j : Fin n,
      mixedInertialChar cyc lam₁ tau₁ j σ = mixedInertialChar cyc lam₂ tau₂ j σ) :
    lam₁ = lam₂ := by
  ext i
  simpa [Fin.rev_rev] using eq_weight_at_of_mixedChar_eq htau₁ htau₂ hcyc (heq (Fin.rev i))

/-- Torsion-vs-cyclotomic eigenvalue separation: under `IsStrictRegWeight lam`, any finite-order
inertial type `tau`, and torsion-free `cyc σ`, all `n` mixed inertial character values in `R` at `σ`
are pairwise distinct (`Function.Injective`), even when individual `tau_j` coincide. -/
theorem mixedInertialChar_val_injective {n : ℕ} {I R : Type*} [Group I] [CommRing R]
    {cyc : I →* Rˣ} {lam : Fin n → ℤ} {m : ℕ} {tau : Fin n → (I →* Rˣ)} {σ : I}
    (hlam : IsStrictRegWeight lam) (htau : IsFiniteInertialType m tau)
    (hcyc : ∀ k : ℤ, (cyc σ) ^ k = 1 → k = 0) :
    Function.Injective (fun j : Fin n ↦ ((mixedInertialChar cyc lam tau j σ : Rˣ) : R)) := by
  intro i j hij
  have hp := congrArg (fun u ↦ u ^ m) (Units.ext hij)
  rw [mixedInertialChar_pow_order cyc lam htau i σ,
    mixedInertialChar_pow_order cyc lam htau j σ] at hp
  have hexp := zpow_eq_imp_exp_eq hcyc hp
  have hmnz : (m : ℤ) ≠ 0 := by
    have hm1 := htau.1
    omega
  have hsub : (m : ℤ) * (lam (Fin.rev j) - lam (Fin.rev i)) = 0 := by
    calc (m : ℤ) * (lam (Fin.rev j) - lam (Fin.rev i))
        = (-(m : ℤ) * lam (Fin.rev i)) - (-(m : ℤ) * lam (Fin.rev j)) := by ring
      _ = 0 := sub_eq_zero.mpr hexp
  have hd := (mul_eq_zero.mp hsub).resolve_left hmnz
  exact Fin.rev_injective (injective_of_regWeight hlam (by omega))

/-- Constant non-regular weight tuple `i ↦ w` exhibiting eigenvalue collision when `2 ≤ n`. -/
def flatWeight (n : ℕ) (w : ℤ) : Fin n → ℤ := fun _ ↦ w

/-- For `2 ≤ n`, the constant weight `flatWeight n w` with `trivInertialType` produces identical
first and second mixed inertial characters at every `σ : I`. -/
theorem mixedChar_flatWeight_eq {n : ℕ} (hn : 2 ≤ n) {I R : Type*} [Group I] [CommRing R]
    (cyc : I →* Rˣ) (w : ℤ) (σ : I) :
    mixedInertialChar cyc (flatWeight n w) (trivInertialType n I R) ⟨0, by omega⟩ σ =
      mixedInertialChar cyc (flatWeight n w) (trivInertialType n I R) ⟨1, by omega⟩ σ := by
  simp [flatWeight]

/-- Sharpness of `IsStrictRegWeight` in `mixedInertialChar_val_injective`: for `2 ≤ n`, colliding
weights `flatWeight n w` with trivial inertial type fail eigenvalue injectivity for every `cyc`
and `σ`, even when `cyc σ` is torsion-free. -/
theorem char_noninjective_flatWeight {n : ℕ} (hn : 2 ≤ n) {I R : Type*} [Group I] [CommRing R]
    (cyc : I →* Rˣ) (w : ℤ) (σ : I) :
    ¬ Function.Injective
      (fun j : Fin n ↦
        ((mixedInertialChar cyc (flatWeight n w) (trivInertialType n I R) j σ : Rˣ) : R)) := by
  intro hinj
  have h01 : (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ :=
    hinj (congrArg Units.val (mixedChar_flatWeight_eq hn cyc w σ))
  have hval : (0 : ℕ) = 1 := congrArg Fin.val h01
  omega

/-! ### 3. Typed Upper-Triangular Ordinary Lifts, Borel Invariance, and Flag Uniqueness -/

/-- Pure data record for a framed local Galois lift of rank `n` over `R` equipped with an inertia
group homomorphism `I →* G`, Hodge–Tate weight tuple, inertial type, cyclotomic character, and
finite type exponent. -/
structure TypedOrdLocalLift (n : ℕ) (G I R : Type*) [Group G] [Group I] [CommRing R] where
  /-- The local Galois representation `G →* GL_n(R)`. -/
  rep : G →* Matrix.GeneralLinearGroup (Fin n) R
  /-- The inertia inclusion homomorphism `I →* G`. -/
  inertiaInc : I →* G
  /-- The framing basis matrix in `GL_n(R)` trivializing the ordinary Borel filtration. -/
  frame : Matrix.GeneralLinearGroup (Fin n) R
  /-- The Hodge–Tate weight tuple `Fin n → ℤ`. -/
  weight : Fin n → ℤ
  /-- The local inertial type `Fin n → (I →* Rˣ)`. -/
  inertType : Fin n → (I →* Rˣ)
  /-- The `l`-adic cyclotomic character restricted to inertia `I →* Rˣ`. -/
  cycChar : I →* Rˣ
  /-- Multiplicative exponent bound for `inertType`. -/
  typeOrder : ℕ

/-- The matrix `(L.frame⁻¹ * L.rep γ * L.frame).val` of `L.rep γ` in the framing basis `L.frame`. -/
def framedConjMat {n : ℕ} {G I R : Type*} [Group G] [Group I] [CommRing R]
    (L : TypedOrdLocalLift n G I R) (γ : G) : Matrix (Fin n) (Fin n) R :=
  (L.frame⁻¹ * L.rep γ * L.frame).val

/-- At the identity `1 : G`, `framedConjMat L 1` is the identity matrix. -/
@[scoped simp]
theorem framedConjMat_one {n : ℕ} {G I R : Type*} [Group G] [Group I] [CommRing R]
    (L : TypedOrdLocalLift n G I R) :
    framedConjMat L 1 = 1 := by simp [framedConjMat]

/-- Multiplicativity of `framedConjMat` in `γ : G`. -/
theorem framedConjMat_mul {n : ℕ} {G I R : Type*} [Group G] [Group I] [CommRing R]
    (L : TypedOrdLocalLift n G I R) (γ₁ γ₂ : G) :
    framedConjMat L (γ₁ * γ₂) = framedConjMat L γ₁ * framedConjMat L γ₂ := by
  have hgrp : L.frame⁻¹ * L.rep (γ₁ * γ₂) * L.frame =
      (L.frame⁻¹ * L.rep γ₁ * L.frame) * (L.frame⁻¹ * L.rep γ₂ * L.frame) := by
    rw [map_mul]
    simp [mul_assoc]
  exact congrArg Units.val hgrp

/-- Borel upper-triangularity on `G` and exact mixed-character inertial diagonal on `I`. -/
def IsBorelInertialFrame {n : ℕ} {G I R : Type*} [Group G] [Group I] [CommRing R]
    (L : TypedOrdLocalLift n G I R) : Prop :=
  (∀ γ : G, (framedConjMat L γ).IsUpperTriangular) ∧
    ∀ (σ : I) (j : Fin n),
      framedConjMat L (L.inertiaInc σ) j j =
        ((mixedInertialChar L.cycChar L.weight L.inertType j σ : Rˣ) : R)

/-- Predicate asserting that `L : TypedOrdLocalLift n G I R` is a valid rank-`n` (`2 ≤ n`) typed
ordinary local lift of regular weight `L.weight` and finite-order inertial type `L.inertType`. -/
def IsTypedOrdLift {n : ℕ} {G I R : Type*} [Group G] [Group I] [CommRing R]
    (L : TypedOrdLocalLift n G I R) : Prop :=
  2 ≤ n ∧ IsStrictRegWeight L.weight ∧
    IsFiniteInertialType L.typeOrder L.inertType ∧ IsBorelInertialFrame L

/-- Right multiplication of the framing basis of `L` by `b : GL_n(R)`. -/
def reframeLift {n : ℕ} {G I R : Type*} [Group G] [Group I] [CommRing R]
    (L : TypedOrdLocalLift n G I R) (b : Matrix.GeneralLinearGroup (Fin n) R) :
    TypedOrdLocalLift n G I R :=
  { L with frame := L.frame * b }

/-- Conjugated representation matrix after right reframing by `b : GL_n(R)`. -/
@[scoped simp]
theorem framedConjMat_reframeLift {n : ℕ} {G I R : Type*} [Group G] [Group I] [CommRing R]
    (L : TypedOrdLocalLift n G I R) (b : Matrix.GeneralLinearGroup (Fin n) R) (γ : G) :
    framedConjMat (reframeLift L b) γ = (b⁻¹).val * framedConjMat L γ * b.val := by
  have hgrp : (L.frame * b)⁻¹ * L.rep γ * (L.frame * b) =
      b⁻¹ * (L.frame⁻¹ * L.rep γ * L.frame) * b := by simp [mul_inv_rev, mul_assoc]
  exact congrArg Units.val hgrp

/-- Diagonal entries of a product of upper-triangular matrices are the products of their diagonal
entries. -/
theorem upperTri_mul_diag {n : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    {A B : Matrix (Fin n) (Fin n) R}
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) (j : Fin n) :
    (A * B) j j = A j j * B j j := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single j ?_ (by simp)
  intro k _ hkj
  rcases lt_or_gt_of_ne hkj with hlt | hgt
  · rw [hA hlt, zero_mul]
  · rw [hB hgt, mul_zero]

/-- The inverse in `GL_n(R)` of an upper-triangular invertible matrix is upper-triangular. -/
theorem upperTri_inv_gl {n : ℕ} {R : Type*} [CommRing R]
    {b : Matrix.GeneralLinearGroup (Fin n) R} (hb : b.val.IsUpperTriangular) :
    (b⁻¹).val.IsUpperTriangular := by
  let _ : Invertible b.val := b.invertible
  rw [Matrix.coe_units_inv]
  exact Matrix.blockTriangular_inv_of_blockTriangular hb

/-- Diagonal inverse identity for an upper-triangular matrix in `GL_n(R)`. -/
theorem upperTri_inv_diag_mul {n : ℕ} {R : Type*} [CommRing R]
    {b : Matrix.GeneralLinearGroup (Fin n) R} (hb : b.val.IsUpperTriangular) (j : Fin n) :
    (b⁻¹).val j j * b.val j j = 1 := by
  have hmul := upperTri_mul_diag (upperTri_inv_gl hb) hb j
  rw [Units.inv_mul, Matrix.one_apply_eq] at hmul
  exact hmul.symm

/-- Right Borel invariance of `IsBorelInertialFrame` under upper-triangular `b : GL_n(R)`. -/
theorem isBorelFrame_reframe {n : ℕ} {G I R : Type*} [Group G] [Group I] [CommRing R]
    {L : TypedOrdLocalLift n G I R} (hB : IsBorelInertialFrame L)
    {b : Matrix.GeneralLinearGroup (Fin n) R} (hb : b.val.IsUpperTriangular) :
    IsBorelInertialFrame (reframeLift L b) := by
  have hbinv : (b⁻¹).val.IsUpperTriangular := upperTri_inv_gl hb
  refine ⟨fun γ ↦ ?_, fun σ j ↦ ?_⟩
  · rw [framedConjMat_reframeLift]
    exact (hbinv.mul (hB.1 γ)).mul hb
  · rw [framedConjMat_reframeLift]
    dsimp only [reframeLift]
    rw [upperTri_mul_diag (hbinv.mul (hB.1 (L.inertiaInc σ))) hb j,
      upperTri_mul_diag hbinv (hB.1 (L.inertiaInc σ)) j]
    calc (b⁻¹).val j j * framedConjMat L (L.inertiaInc σ) j j * b.val j j
        = ((b⁻¹).val j j * b.val j j) * framedConjMat L (L.inertiaInc σ) j j := by ring
      _ = ((mixedInertialChar L.cycChar L.weight L.inertType j σ : Rˣ) : R) := by
        rw [upperTri_inv_diag_mul hb j, one_mul, hB.2 σ j]

/-- Right Borel framing invariance: replacing `L.frame` with `L.frame * b` for any upper-triangular
`b : GL_n(R)` preserves `IsTypedOrdLift`. -/
theorem isTypedOrdLift_reframe {n : ℕ} {G I R : Type*} [Group G] [Group I] [CommRing R]
    {L : TypedOrdLocalLift n G I R} (hL : IsTypedOrdLift L)
    {b : Matrix.GeneralLinearGroup (Fin n) R} (hb : b.val.IsUpperTriangular) :
    IsTypedOrdLift (reframeLift L b) :=
  ⟨hL.1, hL.2.1, hL.2.2.1, isBorelFrame_reframe hL.2.2.2 hb⟩

private theorem det_framedConjMat {n : ℕ} {G I R : Type*} [Group G] [Group I] [CommRing R]
    (L : TypedOrdLocalLift n G I R) (γ : G) :
    (L.rep γ).val.det = (framedConjMat L γ).det := by
  have h1 : (framedConjMat L γ).det =
      ((L.frame⁻¹).val.det * L.frame.val.det) * (L.rep γ).val.det := by
    simp only [framedConjMat, Units.val_mul, Matrix.det_mul]
    ring
  rw [h1, ← Matrix.det_mul, Units.inv_mul, Matrix.det_one, one_mul]

private theorem trace_framedConjMat {n : ℕ} {G I R : Type*} [Group G] [Group I] [CommRing R]
    (L : TypedOrdLocalLift n G I R) (γ : G) :
    (L.rep γ).val.trace = (framedConjMat L γ).trace := by
  simp only [framedConjMat, Units.val_mul]
  rw [Matrix.trace_mul_cycle (L.frame⁻¹).val (L.rep γ).val L.frame.val,
    Units.mul_inv, Matrix.one_mul]

/-- Inertial determinant formula: for any typed ordinary lift `L` and `σ : I`, the determinant of
`L.rep (L.inertiaInc σ)` equals the product of the `n` mixed inertial characters at `σ`. -/
theorem det_inertia_of_typedOrdLift {n : ℕ} {G I R : Type*} [Group G] [Group I] [CommRing R]
    {L : TypedOrdLocalLift n G I R} (hL : IsTypedOrdLift L) (σ : I) :
    (L.rep (L.inertiaInc σ)).val.det =
      ∏ j : Fin n, ((mixedInertialChar L.cycChar L.weight L.inertType j σ : Rˣ) : R) := by
  rw [det_framedConjMat L (L.inertiaInc σ),
    Matrix.det_of_isUpperTriangular (hL.2.2.2.1 (L.inertiaInc σ))]
  exact Finset.prod_congr rfl fun j _ ↦ hL.2.2.2.2 σ j

/-- Inertial trace formula: for any typed ordinary lift `L` and `σ : I`, the trace of
`L.rep (L.inertiaInc σ)` equals the sum of the `n` mixed inertial characters at `σ`. -/
theorem trace_inertia_of_typedOrdLift {n : ℕ} {G I R : Type*} [Group G] [Group I] [CommRing R]
    {L : TypedOrdLocalLift n G I R} (hL : IsTypedOrdLift L) (σ : I) :
    (L.rep (L.inertiaInc σ)).val.trace =
      ∑ j : Fin n, ((mixedInertialChar L.cycChar L.weight L.inertType j σ : Rˣ) : R) := by
  rw [trace_framedConjMat L (L.inertiaInc σ), Matrix.trace]
  exact Finset.sum_congr rfl fun j _ ↦ hL.2.2.2.2 σ j

/-- Pairwise distinctness of the framed inertial diagonal entries of `L` at any `σ : I` where
`L.cycChar σ` is torsion-free. -/
theorem inertia_diag_distinct_of_ordLift {n : ℕ} {G I R : Type*} [Group G] [Group I] [CommRing R]
    {L : TypedOrdLocalLift n G I R} (hL : IsTypedOrdLift L) {σ : I}
    (hcyc : ∀ k : ℤ, (L.cycChar σ) ^ k = 1 → k = 0) :
    Function.Injective (fun j : Fin n ↦ framedConjMat L (L.inertiaInc σ) j j) := by
  have heq : (fun j : Fin n ↦ framedConjMat L (L.inertiaInc σ) j j) =
      fun j : Fin n ↦ ((mixedInertialChar L.cycChar L.weight L.inertType j σ : Rˣ) : R) :=
    funext fun j ↦ hL.2.2.2.2 σ j
  rw [heq]
  exact mixedInertialChar_val_injective hL.2.1 hL.2.2.1 hcyc

private theorem upperTri_of_intertwine_distinct {n : ℕ} {K : Type*} [CommRing K] [IsDomain K]
    {U₁ U₂ C : Matrix (Fin n) (Fin n) K} {d : Fin n → K}
    (hU₁ : U₁.IsUpperTriangular) (hU₂ : U₂.IsUpperTriangular)
    (hd₁ : ∀ j : Fin n, U₁ j j = d j) (hd₂ : ∀ j : Fin n, U₂ j j = d j)
    (hd_inj : Function.Injective d) (hcomm : U₁ * C = C * U₂) :
    C.IsUpperTriangular := by
  suffices h : ∀ m : ℕ, ∀ i j : Fin n, (n - i.val) + j.val = m → j < i → C i j = 0 by
    intro i j hij
    exact h ((n - i.val) + j.val) i j rfl hij
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro i j hm hij
    have hentry : (U₁ * C) i j = (C * U₂) i j := congrFun (congrFun hcomm i) j
    have hlhs : (U₁ * C) i j = d i * C i j := by
      rw [Matrix.mul_apply, ← hd₁ i]
      refine Finset.sum_eq_single i ?_ (by simp)
      intro k _ hki
      rcases lt_or_gt_of_ne hki with hki_lt | hik_lt
      · rw [hU₁ hki_lt, zero_mul]
      · have hjk : j < k := lt_trans hij hik_lt
        have hmeas : (n - k.val) + j.val < m := by
          have hklt : k.val < n := k.isLt
          have hilt : i.val < k.val := hik_lt
          omega
        rw [ih ((n - k.val) + j.val) hmeas k j rfl hjk, mul_zero]
    have hrhs : (C * U₂) i j = C i j * d j := by
      rw [Matrix.mul_apply, ← hd₂ j]
      refine Finset.sum_eq_single j ?_ (by simp)
      intro k _ hkj
      rcases lt_or_gt_of_ne hkj with hkj_lt | hjk_lt
      · have hki : k < i := lt_trans hkj_lt hij
        have hmeas : (n - i.val) + k.val < m := by
          have hklt : k.val < j.val := hkj_lt
          omega
        rw [ih ((n - i.val) + k.val) hmeas i k rfl hki, zero_mul]
      · rw [hU₂ hjk_lt, mul_zero]
    rw [hlhs, hrhs] at hentry
    have hzero : (d i - d j) * C i j = 0 := by
      calc (d i - d j) * C i j = d i * C i j - C i j * d j := by ring
        _ = 0 := sub_eq_zero.mpr hentry
    have hne : d i - d j ≠ 0 := fun hsub ↦ (ne_of_gt hij) (hd_inj (sub_eq_zero.mp hsub))
    exact (mul_eq_zero.mp hzero).resolve_left hne

/-- Generic Borel flag uniqueness: over an integral domain `K`, if `L` is a typed ordinary lift,
`L.cycChar σ` is torsion-free for some `σ : I`, and `F₂ : GL_n(K)` is any frame for the same
underlying representation and inertial data, then `L.frame⁻¹ * F₂` is upper-triangular, so `F₂`
induces the exact same Borel filtration as `L.frame`. -/
theorem borel_flag_unique_of_torsionFree {n : ℕ} {G I K : Type*}
    [Group G] [Group I] [CommRing K] [IsDomain K]
    {L : TypedOrdLocalLift n G I K} (hL : IsTypedOrdLift L)
    {F₂ : Matrix.GeneralLinearGroup (Fin n) K}
    (hL₂ : IsTypedOrdLift { L with frame := F₂ })
    {σ : I} (hcyc : ∀ k : ℤ, (L.cycChar σ) ^ k = 1 → k = 0) :
    (L.frame⁻¹ * F₂).val.IsUpperTriangular := by
  have hcomm : framedConjMat L (L.inertiaInc σ) * (L.frame⁻¹ * F₂).val =
      (L.frame⁻¹ * F₂).val * framedConjMat { L with frame := F₂ } (L.inertiaInc σ) := by
    have hgrp : (L.frame⁻¹ * L.rep (L.inertiaInc σ) * L.frame) * (L.frame⁻¹ * F₂) =
        (L.frame⁻¹ * F₂) * (F₂⁻¹ * L.rep (L.inertiaInc σ) * F₂) := by simp [mul_assoc]
    exact congrArg Units.val hgrp
  exact upperTri_of_intertwine_distinct
    (hL.2.2.2.1 (L.inertiaInc σ)) (hL₂.2.2.2.1 (L.inertiaInc σ))
    (hL.2.2.2.2 σ) (hL₂.2.2.2.2 σ)
    (mixedInertialChar_val_injective hL.2.1 hL.2.2.1 hcyc) hcomm

/-- Complete characterization of ordinary frames over an integral domain `K` under a torsion-free
cyclotomic inertial element: `{ L with frame := F₂ }` is a typed ordinary lift if and only if
`L.frame⁻¹ * F₂` lies in the upper-triangular Borel subgroup of `GL_n(K)`. -/
theorem isTypedOrdLift_frame_iff {n : ℕ} {G I K : Type*}
    [Group G] [Group I] [CommRing K] [IsDomain K]
    {L : TypedOrdLocalLift n G I K} (hL : IsTypedOrdLift L)
    (F₂ : Matrix.GeneralLinearGroup (Fin n) K)
    {σ : I} (hcyc : ∀ k : ℤ, (L.cycChar σ) ^ k = 1 → k = 0) :
    IsTypedOrdLift { L with frame := F₂ } ↔ (L.frame⁻¹ * F₂).val.IsUpperTriangular := by
  refine ⟨fun hL₂ ↦ borel_flag_unique_of_torsionFree hL hL₂ hcyc, fun hb ↦ ?_⟩
  have hrew : ({ L with frame := F₂ } : TypedOrdLocalLift n G I K) =
      reframeLift L (L.frame⁻¹ * F₂) := by simp [reframeLift]
  rw [hrew]
  exact isTypedOrdLift_reframe hL hb

/-! ### 4. Local Generic-Fiber Power-Series Coordinate Ring and Cotangent Space -/

/-- Exact parity of `n * (n - 1)` for `1 ≤ n`. -/
theorem even_mul_pred {n : ℕ} (hn : 1 ≤ n) : Even (n * (n - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  exact Nat.even_mul_pred_self (m + 1)

/-- Exact parity of `n * (n + 1)` for all `n : ℕ`. -/
theorem even_mul_succ (n : ℕ) : Even (n * (n + 1)) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (2 * k + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (k + 1), by ring⟩

/-- Complementary triangular integer partition `n * (n - 1) / 2 + n * (n + 1) / 2 = n ^ 2` for
`1 ≤ n`. -/
theorem skew_add_symm_half {n : ℕ} (hn : 1 ≤ n) :
    n * (n - 1) / 2 + n * (n + 1) / 2 = n ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  have hev1 : 2 * ((m + 1) * m / 2) = (m + 1) * m := by
    simpa using Nat.mul_div_cancel' (Nat.even_mul_pred_self (m + 1)).two_dvd
  have hev2 : 2 * ((m + 1) * (m + 1 + 1) / 2) = (m + 1) * (m + 1 + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self (m + 1)).two_dvd
  have h2 : 2 * ((m + 1) * m / 2 + (m + 1) * (m + 1 + 1) / 2) = 2 * ((m + 1) ^ 2) := by
    calc 2 * ((m + 1) * m / 2 + (m + 1) * (m + 1 + 1) / 2)
        = 2 * ((m + 1) * m / 2) + 2 * ((m + 1) * (m + 1 + 1) / 2) := by ring
      _ = (m + 1) * m + (m + 1) * (m + 1 + 1) := by rw [hev1, hev2]
      _ = 2 * ((m + 1) ^ 2) := by ring
  omega

/-- Local generic-fiber Krull dimension `n ^ 2 + dv * (n * (n - 1) / 2)` of the framed ordinary
lifting ring at a split `l`-adic place of local degree `dv = [F⁺_v : ℚ_l]`. -/
def ordLocalGenDim (n dv : ℕ) : ℕ :=
  n ^ 2 + dv * (n * (n - 1) / 2)

/-- Explicit formula `ordLocalGenDim n dv = n ^ 2 + dv * (n * (n - 1) / 2)` for `1 ≤ n`. -/
@[scoped simp]
theorem ordLocalGenDim_eq {n : ℕ} (hn : 1 ≤ n) (dv : ℕ) :
    ordLocalGenDim n dv = n ^ 2 + dv * (n * (n - 1) / 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

/-- Integral `𝒪`-algebra Krull dimension `1 + ordLocalGenDim n dv` of the local framed ordinary
lifting ring at a split place of degree `dv`. -/
def ordLocalIntDim (n dv : ℕ) : ℕ :=
  1 + ordLocalGenDim n dv

/-- Explicit formula `ordLocalIntDim n dv = 1 + n ^ 2 + dv * (n * (n - 1) / 2)` for `1 ≤ n`. -/
theorem ordLocalIntDim_eq {n : ℕ} (hn : 1 ≤ n) (dv : ℕ) :
    ordLocalIntDim n dv = 1 + n ^ 2 + dv * (n * (n - 1) / 2) := by
  rw [ordLocalIntDim, ordLocalGenDim_eq hn dv, add_assoc]

/-- Characteristic-zero field cast identity for `ordLocalGenDim n dv` when `1 ≤ n`. -/
theorem cast_ordLocalGenDim (K : Type*) [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) (dv : ℕ) :
    (ordLocalGenDim n dv : K) =
      (n : K) ^ 2 + (dv : K) * ((n : K) * ((n : K) - 1) / 2) := by
  rw [ordLocalGenDim_eq hn dv]
  push_cast
  rw [Nat.cast_div (even_mul_pred hn).two_dvd (two_ne_zero : (2 : K) ≠ 0),
    Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one, Nat.cast_two]

/-- Under the Taylor–Wiles / CHT small-rank hypothesis `2 ≤ n` and `n < l` for a prime `l`, the
residue characteristic satisfies `3 ≤ l` and `Odd l`. -/
theorem three_le_and_odd_of_lt_prime {n l : ℕ} [Fact (Nat.Prime l)]
    (hn : 2 ≤ n) (hnl : n < l) :
    3 ≤ l ∧ Odd l :=
  ⟨by omega, (Fact.out : Nat.Prime l).odd_of_ne_two (by omega)⟩

/-- Under `1 ≤ n` and `n < l` for a prime `l`, `(n : ZMod l)` is nonzero and a unit in `ZMod l`,
splitting scalar matrices from trace-zero matrices in residual characteristic `l`. -/
theorem natCast_ne_zero_of_lt_prime {n l : ℕ} [Fact (Nat.Prime l)]
    (hn : 1 ≤ n) (hnl : n < l) :
    (n : ZMod l) ≠ 0 ∧ IsUnit (n : ZMod l) := by
  have hndvd : ¬ l ∣ n := fun hdvd ↦ by
    have hle : l ≤ n := Nat.le_of_dvd (by omega) hdvd
    omega
  have hne : (n : ZMod l) ≠ 0 := fun h0 ↦ hndvd ((ZMod.natCast_eq_zero_iff n l).mp h0)
  have hcop : Nat.Coprime n l :=
    ((Fact.out : Nat.Prime l).coprime_iff_not_dvd.mpr hndvd).symm
  exact ⟨hne, (ZMod.isUnit_iff_coprime n l).mpr hcop⟩

/-- Multivariate formal power series over an integral domain form an integral domain. -/
scoped instance instIsDomainMvPowerSeries {σ R : Type*} [CommRing R] [IsDomain R] :
    IsDomain (MvPowerSeries σ R) :=
  NoZeroDivisors.to_isDomain (MvPowerSeries σ R)

/-- The `K`-linear cotangent extraction map `MvPowerSeries (Fin D) K →ₗ[K] (Fin D → K)` reading off
the degree-`1` coordinate coefficients `coeff (Finsupp.single i 1)`. -/
noncomputable def mvLinearPart (D : ℕ) (K : Type*) [CommRing K] :
    MvPowerSeries (Fin D) K →ₗ[K] (Fin D → K) where
  toFun φ i := MvPowerSeries.coeff (Finsupp.single i 1) φ
  map_add' φ ψ := funext fun i ↦ map_add (MvPowerSeries.coeff (Finsupp.single i 1)) φ ψ
  map_smul' _ _ := funext fun _ ↦ by simp

/-- `mvLinearPart` sends the `i`-th coordinate variable `X i` to `Pi.single i 1`. -/
@[scoped simp] theorem mvLinearPart_X (D : ℕ) (K : Type*) [CommRing K] (i : Fin D) :
    mvLinearPart D K (MvPowerSeries.X i) = (Pi.single i 1 : Fin D → K) := by
  ext j
  change (MvPowerSeries.coeff (Finsupp.single j 1)) (MvPowerSeries.X i) =
    (Pi.single i 1 : Fin D → K) j
  rw [MvPowerSeries.coeff_X]
  by_cases hji : j = i
  · subst hji
    simp
  · have hne : Finsupp.single j (1 : ℕ) ≠ Finsupp.single i 1 := fun heq ↦ by
      have h1 := congrArg (fun f ↦ f j) heq
      simp [hji] at h1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, Pi.single_eq_of_ne hji]

/-- `mvLinearPart` vanishes identically on constant power series `MvPowerSeries.C c`. -/
@[scoped simp] theorem mvLinearPart_C (D : ℕ) (K : Type*) [CommRing K] (c : K) :
    mvLinearPart D K (MvPowerSeries.C c) = 0 := by
  ext i
  change (MvPowerSeries.coeff (Finsupp.single i 1)) (MvPowerSeries.C c) = 0
  rw [MvPowerSeries.coeff_C]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (Finsupp.single_ne_zero.mpr one_ne_zero)

/-- Over a field `K`, the maximal ideal of `MvPowerSeries (Fin D) K` is the kernel of
`MvPowerSeries.constantCoeff`. -/
theorem mem_maxIdeal_mvPowerSeries_iff (D : ℕ) (K : Type*) [Field K]
    (φ : MvPowerSeries (Fin D) K) :
    φ ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin D) K) ↔
      MvPowerSeries.constantCoeff φ = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
    isUnit_iff_ne_zero, not_not]

/-- Surjectivity of `mvLinearPart` restricted to the maximal ideal of `MvPowerSeries (Fin D) K`. -/
theorem mvLinearPart_surjective_maxIdeal (D : ℕ) (K : Type*) [Field K] (v : Fin D → K) :
    ∃ φ ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin D) K), mvLinearPart D K φ = v := by
  refine ⟨∑ i : Fin D, v i • MvPowerSeries.X i, ?_, ?_⟩
  · rw [mem_maxIdeal_mvPowerSeries_iff, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [MvPowerSeries.smul_eq_C_mul, map_mul, MvPowerSeries.constantCoeff_X, mul_zero]
  · rw [map_sum]
    ext j
    simp only [Finset.sum_apply, map_smul, mvLinearPart_X, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      rw [Pi.single_eq_of_ne (Ne.symm hij), mul_zero]
    · simp

/-- `mvLinearPart` vanishes on products in the maximal ideal, factoring through `𝔪 / 𝔪²`. -/
theorem mvLinearPart_mul_maxIdeal_zero (D : ℕ) (K : Type*) [Field K]
    {φ ψ : MvPowerSeries (Fin D) K}
    (hφ : φ ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin D) K))
    (hψ : ψ ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin D) K)) :
    mvLinearPart D K (φ * ψ) = 0 := by
  rw [mem_maxIdeal_mvPowerSeries_iff] at hφ hψ
  ext i
  change (MvPowerSeries.coeff (Finsupp.single i 1)) (φ * ψ) = 0
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  have hi : p.1 i + p.2 i = 1 := by
    simpa [Finsupp.add_apply] using congrArg (fun f : Fin D →₀ ℕ ↦ f i) hp
  have hoff : ∀ j : Fin D, j ≠ i → p.1 j + p.2 j = 0 := fun j hji ↦ by
    simpa [Finsupp.add_apply, Finsupp.single_apply, Ne.symm hji] using
      congrArg (fun f : Fin D →₀ ℕ ↦ f j) hp
  rcases (by omega : p.1 i = 0 ∨ p.2 i = 0) with h1 | h2
  · have hp1 : p.1 = 0 := Finsupp.ext fun j ↦
      if hji : j = i then hji ▸ h1 else by
        have h0 := hoff j hji
        change p.1 j = 0
        omega
    rw [hp1, MvPowerSeries.coeff_zero_eq_constantCoeff, hφ, zero_mul]
  · have hp2 : p.2 = 0 := Finsupp.ext fun j ↦
      if hji : j = i then hji ▸ h2 else by
        have h0 := hoff j hji
        change p.2 j = 0
        omega
    rw [hp2, MvPowerSeries.coeff_zero_eq_constantCoeff, hψ, mul_zero]

/-- Surjectivity of `mvLinearPart D K` and universal coordinate cotangent dimension `D` of the
formal power-series model `MvPowerSeries (Fin D) K` over `K`. -/
theorem finrank_cotangent_model (K : Type*) [Field K] (D : ℕ) :
    Function.Surjective (mvLinearPart D K) ∧ Module.finrank K (Fin D → K) = D := by
  refine ⟨fun v ↦ ?_, Module.finrank_fin_fun K⟩
  obtain ⟨φ, _, hφ⟩ := mvLinearPart_surjective_maxIdeal D K v
  exact ⟨φ, hφ⟩

/-- Exact generic-fiber coordinate tangent dimension
`Module.finrank K (Fin (ordLocalGenDim n dv) → K) = n ^ 2 + dv * (n * (n - 1) / 2)` for `1 ≤ n`. -/
theorem finrank_ordLocalGenTangent (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) (dv : ℕ) :
    Module.finrank K (Fin (ordLocalGenDim n dv) → K) = n ^ 2 + dv * (n * (n - 1) / 2) := by
  rw [Module.finrank_fin_fun, ordLocalGenDim_eq hn dv]

/-! ### 5. CHT Archimedean Oddness, Skew-Symmetric Tangent Subspace, and Numerical Balance -/

/-- The Clozel–Harris–Taylor odd archimedean adjoint involution `X ↦ -Xᵀ` on
`Matrix (Fin n) (Fin n) K` induced by complex conjugation with multiplier sign `ν(c_v) = -1`. -/
def chtOddAdjoint {K : Type*} [Ring K] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  -X.transpose

/-- The even archimedean adjoint involution `X ↦ Xᵀ` corresponding to multiplier sign
`ν(c_v) = +1`. -/
def chtEvenAdjoint {K : Type*} {n : ℕ}
    (X : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K := X.transpose

/-- `chtOddAdjoint` is an involution (`chtOddAdjoint (chtOddAdjoint X) = X`). -/
@[scoped simp] theorem chtOddAdjoint_involutive {K : Type*} [Ring K] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) K) : chtOddAdjoint (chtOddAdjoint X) = X := by simp [chtOddAdjoint]

/-- `chtEvenAdjoint` is an involution (`chtEvenAdjoint (chtEvenAdjoint X) = X`). -/
@[scoped simp] theorem chtEvenAdjoint_involutive {K : Type*} {n : ℕ}
    (X : Matrix (Fin n) (Fin n) K) : chtEvenAdjoint (chtEvenAdjoint X) = X := by
  simp [chtEvenAdjoint]

/-- `chtOddAdjoint` preserves the commutator Lie bracket `[X, Y] = X * Y - Y * X`. -/
theorem chtOddAdjoint_lie_bracket {K : Type*} [CommRing K] {n : ℕ}
    (X Y : Matrix (Fin n) (Fin n) K) :
    chtOddAdjoint (X * Y - Y * X) =
      chtOddAdjoint X * chtOddAdjoint Y - chtOddAdjoint Y * chtOddAdjoint X := by
  simp only [chtOddAdjoint, Matrix.transpose_sub, Matrix.transpose_mul, neg_mul, mul_neg, neg_neg,
    neg_sub]

/-- The `K`-submodule `𝔰𝔬_n(K)` of skew-symmetric `n × n` matrices `{X | Xᵀ = -X}`. -/
def skewSymmSubmodule (K : Type*) [CommRing K] (n : ℕ) :
    Submodule K (Matrix (Fin n) (Fin n) K) where
  carrier := {X | X.transpose = -X}
  add_mem' {X Y} hX hY := by
    change (X + Y).transpose = -(X + Y)
    rw [Matrix.transpose_add, hX, hY, neg_add]
  zero_mem' := by simp
  smul_mem' c {X} hX := by
    change (c • X).transpose = -(c • X)
    rw [Matrix.transpose_smul, hX, smul_neg]

/-- The `K`-submodule `Sym_n(K)` of symmetric `n × n` matrices `{X | Xᵀ = X}`. -/
def symmSubmodule (K : Type*) [CommRing K] (n : ℕ) :
    Submodule K (Matrix (Fin n) (Fin n) K) where
  carrier := {X | X.transpose = X}
  add_mem' {X Y} hX hY := by
    change (X + Y).transpose = X + Y
    rw [Matrix.transpose_add, hX, hY]
  zero_mem' := by simp
  smul_mem' c {X} hX := by
    change (c • X).transpose = c • X
    rw [Matrix.transpose_smul, hX]

/-- Membership characterization for `skewSymmSubmodule`. -/
@[scoped simp] theorem mem_skewSymmSubmodule_iff {K : Type*} [CommRing K] {n : ℕ}
    {X : Matrix (Fin n) (Fin n) K} : X ∈ skewSymmSubmodule K n ↔ X.transpose = -X := Iff.rfl

/-- Membership characterization for `symmSubmodule`. -/
@[scoped simp] theorem mem_symmSubmodule_iff {K : Type*} [CommRing K] {n : ℕ}
    {X : Matrix (Fin n) (Fin n) K} : X ∈ symmSubmodule K n ↔ X.transpose = X := Iff.rfl

/-- `skewSymmSubmodule K n` is the `(+1)`-fixed subspace `H^0(G_ℝ, ad r)` of `chtOddAdjoint`. -/
theorem mem_skewSymm_iff_chtOdd_fixed {K : Type*} [CommRing K] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) K) :
    X ∈ skewSymmSubmodule K n ↔ chtOddAdjoint X = X := by
  rw [mem_skewSymmSubmodule_iff, chtOddAdjoint]
  refine ⟨fun h ↦ by rw [h, neg_neg], fun h ↦ ?_⟩
  rw [← neg_eq_iff_eq_neg]
  exact h

/-- `symmSubmodule K n` is the `(-1)`-eigenspace of `chtOddAdjoint` and simultaneously the
`(+1)`-fixed subspace of `chtEvenAdjoint`. -/
theorem mem_symm_iff_chtAdjoint {K : Type*} [CommRing K] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) K) :
    (X ∈ symmSubmodule K n ↔ chtOddAdjoint X = -X) ∧
      (X ∈ symmSubmodule K n ↔ chtEvenAdjoint X = X) := by
  refine ⟨?_, Iff.rfl⟩
  rw [mem_symmSubmodule_iff, chtOddAdjoint, neg_inj]

/-- Over a characteristic-zero field `K`, every skew-symmetric matrix has trace `0`, so
`skewSymmSubmodule K n` lies inside the trace-zero Lie subalgebra `𝔰𝔩_n(K)`. -/
theorem trace_eq_zero_of_mem_skewSymm {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {X : Matrix (Fin n) (Fin n) K} (hX : X ∈ skewSymmSubmodule K n) :
    X.trace = 0 := by
  rw [Matrix.trace]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp only [Matrix.diag_apply]
  have hii : X i i = -X i i := congrFun (congrFun hX i) i
  have h2x : (2 : K) * X i i = 0 := by
    rw [two_mul]
    nth_rw 2 [hii]
    exact add_neg_cancel (X i i)
  exact (mul_eq_zero.mp h2x).resolve_left two_ne_zero

/-- Over a field `K` of characteristic zero, `skewSymmSubmodule K n` and `symmSubmodule K n` form a
direct-sum complement pair in `Matrix (Fin n) (Fin n) K` via
`X = 2⁻¹ • (X - Xᵀ) + 2⁻¹ • (X + Xᵀ)`. -/
theorem isCompl_skewSymm_symm (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    IsCompl (skewSymmSubmodule K n) (symmSubmodule K n) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · ext X
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨fun ⟨hskew, hsymm⟩ ↦ ?_, fun h0 ↦ ?_⟩
    · have hneg : -X = X := hskew.symm.trans hsymm
      ext i j
      have hij : -X i j = X i j := congrFun (congrFun hneg i) j
      have h2x : (2 : K) * X i j = 0 := by
        rw [two_mul]
        nth_rw 1 [← hij]
        exact neg_add_cancel (X i j)
      simpa using (mul_eq_zero.mp h2x).resolve_left h2
    · rw [h0]
      exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  · ext X
    simp only [Submodule.mem_top, iff_true]
    let A : Matrix (Fin n) (Fin n) K := (2 : K)⁻¹ • (X - X.transpose)
    let S : Matrix (Fin n) (Fin n) K := (2 : K)⁻¹ • (X + X.transpose)
    have hA : A ∈ skewSymmSubmodule K n := by
      change A.transpose = -A
      simp only [A, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose,
        ← smul_neg, neg_sub]
    have hS : S ∈ symmSubmodule K n := by
      change S.transpose = S
      simp only [S, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose,
        add_comm]
    have hsum : A + S = X := by
      ext i j
      simp only [A, S, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      have hcalc : (2 : K)⁻¹ * (X i j - X.transpose i j) +
          (2 : K)⁻¹ * (X i j + X.transpose i j) = ((2 : K)⁻¹ * 2) * X i j := by ring
      rw [hcalc, inv_mul_cancel₀ h2, one_mul]
    rw [← hsum]
    exact Submodule.add_mem_sup hA hS

private theorem card_strictUpperIdx (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 < p.2} = Nat.choose n 2 := by
  let U : Finset (Fin n × Fin n) := Finset.univ.filter (fun p ↦ p.1 < p.2)
  let L : Finset (Fin n × Fin n) := Finset.univ.filter (fun p ↦ p.2 < p.1)
  let D : Finset (Fin n × Fin n) := Finset.univ.image (fun i : Fin n ↦ (i, i))
  have hUL_disj : Disjoint U L := Finset.disjoint_left.mpr fun p hpU hpL ↦
    lt_asymm (Finset.mem_filter.mp hpU).2 (Finset.mem_filter.mp hpL).2
  have hULD_disj : Disjoint (U ∪ L) D := by
    rw [Finset.disjoint_left]
    intro p hpUL hpD
    rcases Finset.mem_image.mp hpD with ⟨i, _, rfl⟩
    rcases Finset.mem_union.mp hpUL with hpU | hpL
    · exact lt_irrefl i (Finset.mem_filter.mp hpU).2
    · exact lt_irrefl i (Finset.mem_filter.mp hpL).2
  have huniv : (U ∪ L) ∪ D = Finset.univ := by
    ext p
    simp only [U, L, D, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
      Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · exact Or.inr ⟨p.1, Prod.ext rfl heq⟩
    · exact Or.inl (Or.inr hgt)
  have hL_card : L.card = U.card :=
    Finset.card_bij (fun p _ ↦ p.swap)
      (fun p hp ↦ by simpa [L, U] using hp)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun p hp ↦ ⟨p.swap, by simpa [L, U] using hp, Prod.swap_swap p⟩)
  have hD_card : D.card = n := by
    rw [Finset.card_image_of_injective _ (fun i j h ↦ (Prod.mk.inj h).1),
      Finset.card_univ, Fintype.card_fin]
  have htotal : 2 * U.card + n = n * n := by
    have hc := congrArg Finset.card huniv
    rw [Finset.card_union_of_disjoint hULD_disj, Finset.card_union_of_disjoint hUL_disj,
      hL_card, hD_card, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hc
    omega
  rw [Fintype.card_of_subtype U (fun p ↦ by simp [U]), Nat.choose_two_right]
  rcases n with _ | m
  · omega
  · have hsq : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
    have hm : 2 * U.card = (m + 1) * m := by omega
    calc U.card = 2 * U.card / 2 := (Nat.mul_div_right U.card (by omega)).symm
      _ = (m + 1) * (m + 1 - 1) / 2 := by rw [hm, Nat.add_sub_cancel]

/-- `K`-linear isomorphism between `skewSymmSubmodule K n` and functions on the strict upper
triangle `{p : Fin n × Fin n // p.1 < p.2}`. -/
def skewUpperEquiv (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    skewSymmSubmodule K n ≃ₗ[K] ({p : Fin n × Fin n // p.1 < p.2} → K) where
  toFun X p := X.val p.val.1 p.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨Matrix.of fun i j ↦
    if hij : i < j then f ⟨(i, j), hij⟩
    else if hji : j < i then -f ⟨(j, i), hji⟩
    else 0, by
    change (Matrix.of _).transpose = -(Matrix.of _)
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply]
    by_cases hij : i < j
    · simp [hij, lt_asymm hij]
    · by_cases hji : j < i
      · simp [hij, hji]
      · simp [hij, hji]⟩
  left_inv X := by
    ext i j
    simp only [Matrix.of_apply]
    by_cases hij : i < j
    · simp [hij]
    · by_cases hji : j < i
      · have hX : X.val j i = -X.val i j := congrFun (congrFun X.property i) j
        simp [hij, hji, hX]
      · have heq : i = j := le_antisymm (not_lt.mp hji) (not_lt.mp hij)
        subst heq
        have hX : X.val i i = -X.val i i := congrFun (congrFun X.property i) i
        have h2x : (2 : K) * X.val i i = 0 := by
          rw [two_mul]
          nth_rw 2 [hX]
          exact add_neg_cancel (X.val i i)
        simp [(mul_eq_zero.mp h2x).resolve_left (two_ne_zero : (2 : K) ≠ 0)]
  right_inv f := by
    ext ⟨⟨i, j⟩, hij⟩
    simp [hij]

/-- Evaluation of `skewUpperEquiv` on a skew-symmetric matrix and strict-upper index pair. -/
@[scoped simp]
theorem skewUpperEquiv_apply (K : Type*) [Field K] [CharZero K] (n : ℕ)
    (X : skewSymmSubmodule K n) (p : {p : Fin n × Fin n // p.1 < p.2}) :
    skewUpperEquiv K n X p = X.val p.val.1 p.val.2 := rfl

/-- Exact skew-symmetric tangent dimension
`Module.finrank K (skewSymmSubmodule K n) = n * (n - 1) / 2` matching the Clozel–Harris–Taylor
archimedean oddness invariant `H^0(G_ℝ, ad r)` under `ν(c_v) = -1`. -/
theorem finrank_skewSymmSubmodule (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    Module.finrank K (skewSymmSubmodule K n) = n * (n - 1) / 2 := by
  rw [(skewUpperEquiv K n).finrank_eq, Module.finrank_pi, card_strictUpperIdx,
    Nat.choose_two_right]

/-- Exact symmetric subspace dimension `Module.finrank K (symmSubmodule K n) = n * (n + 1) / 2`
over a characteristic-zero field `K`. -/
theorem finrank_symmSubmodule (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    Module.finrank K (symmSubmodule K n) = n * (n + 1) / 2 := by
  have heq := (Submodule.prodEquivOfIsCompl (skewSymmSubmodule K n) (symmSubmodule K n)
    (isCompl_skewSymm_symm K n)).finrank_eq
  rw [Module.finrank_prod, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self,
    mul_one, finrank_skewSymmSubmodule] at heq
  rcases n with _ | m
  · simpa using heq
  · have hpart := skew_add_symm_half (n := m + 1) (by omega)
    have hsq : (m + 1) ^ 2 = (m + 1) * (m + 1) := sq (m + 1)
    omega

/-- Global local-ordinary generic dimension sum across `s` split `l`-adic places of `F⁺` with
local degrees `dv : Fin s → ℕ`:
`∑ i, ordLocalGenDim n (dv i) = s * n ^ 2 + (∑ i, dv i) * (n * (n - 1) / 2)`. -/
theorem sum_ordLocalGenDim {s n : ℕ} (hn : 1 ≤ n) (dv : Fin s → ℕ) :
    (∑ i : Fin s, ordLocalGenDim n (dv i)) =
      s * n ^ 2 + (∑ i : Fin s, dv i) * (n * (n - 1) / 2) := by
  have hcongr : (∑ i : Fin s, ordLocalGenDim n (dv i)) =
      ∑ i : Fin s, (n ^ 2 + dv i * (n * (n - 1) / 2)) :=
    Finset.sum_congr rfl fun i _ ↦ ordLocalGenDim_eq hn (dv i)
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, ← Finset.sum_mul]

/-- Total framing plus odd-archimedean global obstruction count
`s * n ^ 2 + (∑ i, dv i) * dim_K 𝔰𝔬_n(K)` under CHT multiplier sign `ν(c_v) = -1`. -/
noncomputable def chtOddObstruction (K : Type*) [Field K] (s n : ℕ) (dv : Fin s → ℕ) : ℕ :=
  s * n ^ 2 + (∑ i : Fin s, dv i) * Module.finrank K (skewSymmSubmodule K n)

/-- Hypothetical framing plus even-archimedean global obstruction count
`s * n ^ 2 + (∑ i, dv i) * dim_K Sym_n(K)` under even sign `ν(c_v) = +1`. -/
noncomputable def chtEvenObstruction (K : Type*) [Field K] (s n : ℕ) (dv : Fin s → ℕ) : ℕ :=
  s * n ^ 2 + (∑ i : Fin s, dv i) * Module.finrank K (symmSubmodule K n)

/-- Exact CHT–Geraghty global numerical balance: summing `ordLocalGenDim n (dv i)` over all `s`
split `l`-adic places of `F⁺` cancels identically against the `s * n ^ 2` framing variables plus
the `(∑ i, dv i)` archimedean odd invariants `dim_K 𝔰𝔬_n(K)`, giving expected unframed global
dimension `0`. -/
theorem cht_odd_global_balance (K : Type*) [Field K] [CharZero K]
    {s n : ℕ} (hn : 1 ≤ n) (dv : Fin s → ℕ) :
    (∑ i : Fin s, ordLocalGenDim n (dv i)) = chtOddObstruction K s n dv ∧
      ((∑ i : Fin s, ordLocalGenDim n (dv i) : ℕ) : ℤ) -
        (chtOddObstruction K s n dv : ℤ) = 0 := by
  have heq : (∑ i : Fin s, ordLocalGenDim n (dv i)) = chtOddObstruction K s n dv := by
    rw [sum_ordLocalGenDim hn dv, chtOddObstruction, finrank_skewSymmSubmodule]
  exact ⟨heq, by rw [heq, sub_self]⟩

/-- Taylor–Wiles–Kisin patched generator and Krull dimension balance: for `1 ≤ s`, `1 ≤ n`, and
Taylor–Wiles prime count `q` with `(∑ i, dv i) * dim_K 𝔰𝔬_n(K) + 1 ≤ q`, the diamond-plus-framing
power-series variable count `g = q + s * n ^ 2 - 1` satisfies `1 + g = q + s * n ^ 2` and matches
the integral Krull dimension of `R^loc ⟦x_1, ..., x_h⟧` over `𝒪`. -/
theorem cht_patched_dim_balance (K : Type*) [Field K] [CharZero K]
    {q s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) (dv : Fin s → ℕ)
    (hq : (∑ i : Fin s, dv i) * Module.finrank K (skewSymmSubmodule K n) + 1 ≤ q) :
    1 + (q + s * n ^ 2 - 1) = q + s * n ^ 2 ∧
      (1 + ∑ i : Fin s, ordLocalGenDim n (dv i)) +
        (q - (∑ i : Fin s, dv i) * Module.finrank K (skewSymmSubmodule K n) - 1) =
          1 + (q + s * n ^ 2 - 1) := by
  have hsn : 1 ≤ s * n ^ 2 := Nat.mul_pos hs (Nat.pow_pos hn)
  rw [(cht_odd_global_balance K hn dv).1, chtOddObstruction]
  omega

/-- Sharpness of CHT archimedean oddness (`ν(c_v) = -1`): under the even archimedean sign
`ν(c_v) = +1`, the fixed subspace `symmSubmodule K n` has dimension `n * (n + 1) / 2`, leaving a
strictly positive defect `d_{F⁺} * n > 0` for `1 ≤ n` and `1 ≤ d_{F⁺}`, so Taylor–Wiles numerical
balance fails. -/
theorem cht_even_sign_imbalance (K : Type*) [Field K] [CharZero K]
    {s n : ℕ} (hn : 1 ≤ n) (dv : Fin s → ℕ) (hd : 1 ≤ ∑ i : Fin s, dv i) :
    chtEvenObstruction K s n dv =
      (∑ i : Fin s, ordLocalGenDim n (dv i)) + (∑ i : Fin s, dv i) * n ∧
      0 < (∑ i : Fin s, dv i) * n ∧
      (∑ i : Fin s, ordLocalGenDim n (dv i)) < chtEvenObstruction K s n dv := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hev1 : 2 * ((m + 1) * m / 2) = (m + 1) * m := by
    simpa using Nat.mul_div_cancel' (Nat.even_mul_pred_self (m + 1)).two_dvd
  have hev2 : 2 * ((m + 1) * (m + 1 + 1) / 2) = (m + 1) * (m + 1 + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self (m + 1)).two_dvd
  have hgap : (m + 1) * (m + 1 + 1) / 2 = (m + 1) * (m + 1 - 1) / 2 + (m + 1) := by
    rw [Nat.add_sub_cancel]
    have h2 : 2 * ((m + 1) * (m + 1 + 1) / 2) = 2 * ((m + 1) * m / 2 + (m + 1)) := by
      calc 2 * ((m + 1) * (m + 1 + 1) / 2) = (m + 1) * (m + 1 + 1) := hev2
        _ = (m + 1) * m + 2 * (m + 1) := by ring
        _ = 2 * ((m + 1) * m / 2) + 2 * (m + 1) := by rw [hev1]
        _ = 2 * ((m + 1) * m / 2 + (m + 1)) := by ring
    omega
  have heq : chtEvenObstruction K s (m + 1) dv =
      (∑ i : Fin s, ordLocalGenDim (m + 1) (dv i)) + (∑ i : Fin s, dv i) * (m + 1) := by
    rw [chtEvenObstruction, finrank_symmSubmodule, sum_ordLocalGenDim (by omega) dv, hgap]
    ring
  have hpos : 0 < (∑ i : Fin s, dv i) * (m + 1) := Nat.mul_pos hd (by omega)
  exact ⟨heq, hpos, by omega⟩

/-! ### 6. Concrete Rank-2 and Rank-3 Non-Scalar Ground Producers (`ℚ` and `ZMod 7`) -/

/-- Canonical group homomorphism `Multiplicative ℤ →* G` sending `x` to `g ^ x.toAdd`. -/
def zpowUnitHom {G : Type*} [Group G] (g : G) : Multiplicative ℤ →* G where
  toFun x := g ^ Multiplicative.toAdd x
  map_one' := by simp
  map_mul' x y := by simp [toAdd_mul, zpow_add]

/-- Evaluation of `zpowUnitHom`. -/
@[scoped simp]
theorem zpowUnitHom_apply {G : Type*} [Group G] (g : G) (x : Multiplicative ℤ) :
    zpowUnitHom g x = g ^ Multiplicative.toAdd x := rfl

private theorem upperTri_zpow_gl {n : ℕ} {R : Type*} [CommRing R]
    {U : Matrix.GeneralLinearGroup (Fin n) R} (hU : U.val.IsUpperTriangular) (k : ℤ) :
    (U ^ k).val.IsUpperTriangular := by
  cases k with
  | ofNat m =>
    change (U ^ m).val.IsUpperTriangular
    rw [Units.val_pow_eq_pow_val]
    exact hU.pow m
  | negSucc m =>
    change ((U ^ (m + 1))⁻¹).val.IsUpperTriangular
    refine upperTri_inv_gl ?_
    rw [Units.val_pow_eq_pow_val]
    exact hU.pow (m + 1)

private theorem upperTri_pow_diag {n : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsUpperTriangular) (m : ℕ) (j : Fin n) :
    (A ^ m) j j = (A j j) ^ m := by
  induction m with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, upperTri_mul_diag (hA.pow k) hA j, ih]

private theorem upperTri_zpow_diag {n : ℕ} {R : Type*} [CommRing R]
    {U : Matrix.GeneralLinearGroup (Fin n) R} (hU : U.val.IsUpperTriangular)
    {d : Fin n → Rˣ} (hd : ∀ j : Fin n, U.val j j = (d j : R))
    (k : ℤ) (j : Fin n) :
    (U ^ k).val j j = (((d j) ^ k : Rˣ) : R) := by
  cases k with
  | ofNat m =>
    change (U ^ m).val j j = (((d j) ^ m : Rˣ) : R)
    rw [Units.val_pow_eq_pow_val, upperTri_pow_diag hU m j, hd j, Units.val_pow_eq_pow_val]
  | negSucc m =>
    change ((U ^ (m + 1))⁻¹).val j j = ((((d j) ^ (m + 1))⁻¹ : Rˣ) : R)
    have hpow : (U ^ (m + 1)).val.IsUpperTriangular := by
      rw [Units.val_pow_eq_pow_val]
      exact hU.pow (m + 1)
    have hmul := upperTri_inv_diag_mul hpow j
    rw [Units.val_pow_eq_pow_val, upperTri_pow_diag hU (m + 1) j, hd j,
      ← Units.val_pow_eq_pow_val] at hmul
    have hright : ((U ^ (m + 1))⁻¹).val j j =
        (((U ^ (m + 1))⁻¹).val j j * (((d j) ^ (m + 1) : Rˣ) : R)) *
          ((((d j) ^ (m + 1))⁻¹ : Rˣ) : R) := by
      rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    rw [hright, hmul, one_mul]

/-- Cyclic local lift constructor on `Multiplicative ℤ` conjugating an upper-triangular generator
`U : GL_n(R)` by a framing basis `F : GL_n(R)`. -/
def cyclicOrdLift {n : ℕ} {R : Type*} [CommRing R]
    (U F : Matrix.GeneralLinearGroup (Fin n) R)
    (lam : Fin n → ℤ) (t : Fin n → Rˣ) (c : Rˣ) (m : ℕ) :
    TypedOrdLocalLift n (Multiplicative ℤ) (Multiplicative ℤ) R where
  rep := zpowUnitHom (F * U * F⁻¹)
  inertiaInc := MonoidHom.id (Multiplicative ℤ)
  frame := F
  weight := lam
  inertType := fun j ↦ zpowUnitHom (t j)
  cycChar := zpowUnitHom c
  typeOrder := m

/-- Framed conjugation of `cyclicOrdLift` recovers integer powers of `U`. -/
@[scoped simp]
theorem framedConjMat_cyclicOrdLift {n : ℕ} {R : Type*} [CommRing R]
    (U F : Matrix.GeneralLinearGroup (Fin n) R)
    (lam : Fin n → ℤ) (t : Fin n → Rˣ) (c : Rˣ) (m : ℕ) (x : Multiplicative ℤ) :
    framedConjMat (cyclicOrdLift U F lam t c m) x = (U ^ Multiplicative.toAdd x).val := by
  have hconj : F⁻¹ * (F * U * F⁻¹) ^ Multiplicative.toAdd x * F = U ^ Multiplicative.toAdd x := by
    have h1 : F⁻¹ * (F * U * F⁻¹) ^ Multiplicative.toAdd x * F =
        (MulAut.conj F⁻¹) ((F * U * F⁻¹) ^ Multiplicative.toAdd x) := by simp [mul_assoc]
    have h2 : (MulAut.conj F⁻¹) (F * U * F⁻¹) = U := by simp [mul_assoc]
    rw [h1, map_zpow, h2]
  exact congrArg Units.val hconj

/-- Sufficient criterion for `cyclicOrdLift U F lam t c m` to satisfy `IsTypedOrdLift`. -/
theorem isTypedOrdLift_cyclic {n : ℕ} {R : Type*} [CommRing R]
    {U F : Matrix.GeneralLinearGroup (Fin n) R}
    {lam : Fin n → ℤ} {t : Fin n → Rˣ} {c : Rˣ} {m : ℕ}
    (hn : 2 ≤ n) (hlam : IsStrictRegWeight lam) (hm : 1 ≤ m)
    (ht : ∀ j : Fin n, (t j) ^ m = 1) (hU : U.val.IsUpperTriangular)
    (hd : ∀ j : Fin n, U.val j j = ((t j * c ^ (-lam (Fin.rev j)) : Rˣ) : R)) :
    IsTypedOrdLift (cyclicOrdLift U F lam t c m) := by
  refine ⟨hn, hlam, ⟨hm, fun j x ↦ ?_⟩, ⟨fun x ↦ ?_, fun x j ↦ ?_⟩⟩
  · simp only [cyclicOrdLift, zpowUnitHom_apply]
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ht j, one_zpow]
  · rw [framedConjMat_cyclicOrdLift]
    exact upperTri_zpow_gl hU (Multiplicative.toAdd x)
  · dsimp only [cyclicOrdLift, MonoidHom.id_apply]
    change framedConjMat (cyclicOrdLift U F lam t c m) x j j = _
    rw [framedConjMat_cyclicOrdLift, upperTri_zpow_diag hU hd (Multiplicative.toAdd x) j]
    congr 1
    simp only [mixedInertialChar_apply, zpowUnitHom_apply]
    rw [mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm (-lam (Fin.rev j)) (Multiplicative.toAdd x)]

private theorem two_rat_unit_torsionFree (k : ℤ)
    (hk : (Units.mk0 (2 : ℚ) (by norm_num)) ^ k = 1) :
    k = 0 := by
  have hval : (2 : ℚ) ^ k = 1 := by
    simpa [Units.val_zpow_eq_zpow_val] using congrArg Units.val hk
  rcases lt_trichotomy k 0 with hlt | rfl | hgt
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = -((m + 1 : ℕ) : ℤ) := ⟨(-k - 1).toNat, by omega⟩
    rw [hm, zpow_neg, zpow_natCast] at hval
    have hinv : ((2 : ℚ) ^ (m + 1))⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) (by omega))
    rw [hval] at hinv
    exact False.elim (lt_irrefl (1 : ℚ) hinv)
  · rfl
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = ((m + 1 : ℕ) : ℤ) := ⟨(k - 1).toNat, by omega⟩
    rw [hm, zpow_natCast] at hval
    have hgt1 : (1 : ℚ) < (2 : ℚ) ^ (m + 1) := one_lt_pow₀ (by norm_num) (by omega)
    rw [hval] at hgt1
    exact False.elim (lt_irrefl (1 : ℚ) hgt1)

/-- Closed non-scalar rank-2 typed ordinary local lift over `ℚ` with regular Hodge–Tate weights
`(4, 1)`, nontrivial quadratic inertial type `(-1, 1)` of order `2`, torsion-free cyclotomic
generator `2`, unipotent Borel shear `3`, and non-upper-triangular frame `![![1, 0], ![1, 1]]`. -/
def rank2OrdLiftRat : TypedOrdLocalLift 2 (Multiplicative ℤ) (Multiplicative ℤ) ℚ :=
  cyclicOrdLift
    { val := Matrix.of ![![(-1 / 2 : ℚ), 3], ![0, 1 / 16]]
      inv := Matrix.of ![![(-2 : ℚ), 96], ![0, 16]]
      val_inv := Matrix.ext (by norm_num [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two])
      inv_val := Matrix.ext (by norm_num [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two]) }
    { val := Matrix.of ![![(1 : ℚ), 0], ![1, 1]]
      inv := Matrix.of ![![(1 : ℚ), 0], ![-1, 1]]
      val_inv := Matrix.ext (by norm_num [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two])
      inv_val := Matrix.ext (by norm_num [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two]) }
    ![(4 : ℤ), 1]
    ![Units.mk0 (-1 : ℚ) (by norm_num), 1]
    (Units.mk0 (2 : ℚ) (by norm_num))
    2

/-- `rank2OrdLiftRat` is a genuine typed ordinary lift whose ambient matrix at `ofAdd 1` has
nonzero lower-left entry `-57 / 16` and upper-right entry `3`, with nontrivial order-`2` type. -/
theorem isTypedOrdLift_rank2Rat :
    IsTypedOrdLift rank2OrdLiftRat ∧
      (TypedOrdLocalLift.rep rank2OrdLiftRat (Multiplicative.ofAdd 1)).val 1 0 = -57 / 16 ∧
      (TypedOrdLocalLift.rep rank2OrdLiftRat (Multiplicative.ofAdd 1)).val 0 1 = 3 ∧
      TypedOrdLocalLift.inertType rank2OrdLiftRat 0 (Multiplicative.ofAdd 1) ≠ 1 := by
  have hord : IsTypedOrdLift rank2OrdLiftRat := by
    refine isTypedOrdLift_cyclic (by decide) ?_ (by decide) ?_ ?_ ?_
    · norm_num [IsStrictRegWeight, Fin.forall_fin_two]
    · rw [Fin.forall_fin_two]
      exact ⟨Units.ext (by norm_num), Units.ext (by norm_num)⟩
    · norm_num [Matrix.IsUpperTriangular, Matrix.BlockTriangular, Fin.forall_fin_two]
    · norm_num [Fin.forall_fin_two, Fin.rev]
  refine ⟨hord, ?_, ?_, fun h1 ↦ ?_⟩
  · simp only [rank2OrdLiftRat, cyclicOrdLift, zpowUnitHom_apply, toAdd_ofAdd, zpow_one,
      Units.val_mul]
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · simp only [rank2OrdLiftRat, cyclicOrdLift, zpowUnitHom_apply, toAdd_ofAdd, zpow_one,
      Units.val_mul]
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · have hv := congrArg Units.val h1
    simp [rank2OrdLiftRat, cyclicOrdLift] at hv
    norm_num at hv

/-- Inertial determinant `-1 / 32`, trace `-7 / 16`, and Borel flag uniqueness for
`rank2OrdLiftRat`. -/
theorem rank2OrdLiftRat_invariants (F₂ : Matrix.GeneralLinearGroup (Fin 2) ℚ) :
    (TypedOrdLocalLift.rep rank2OrdLiftRat (Multiplicative.ofAdd 1)).val.det = -1 / 32 ∧
      (TypedOrdLocalLift.rep rank2OrdLiftRat (Multiplicative.ofAdd 1)).val.trace = -7 / 16 ∧
      (IsTypedOrdLift { rank2OrdLiftRat with frame := F₂ } ↔
        ((TypedOrdLocalLift.frame rank2OrdLiftRat)⁻¹ * F₂).val.IsUpperTriangular) := by
  have hord : IsTypedOrdLift rank2OrdLiftRat := isTypedOrdLift_rank2Rat.1
  have hdet : (TypedOrdLocalLift.rep rank2OrdLiftRat (Multiplicative.ofAdd 1)).val.det =
      ∏ j : Fin 2, ((mixedInertialChar rank2OrdLiftRat.cycChar rank2OrdLiftRat.weight
        rank2OrdLiftRat.inertType j (Multiplicative.ofAdd 1) : ℚˣ) : ℚ) :=
    det_inertia_of_typedOrdLift hord (Multiplicative.ofAdd 1)
  have htr : (TypedOrdLocalLift.rep rank2OrdLiftRat (Multiplicative.ofAdd 1)).val.trace =
      ∑ j : Fin 2, ((mixedInertialChar rank2OrdLiftRat.cycChar rank2OrdLiftRat.weight
        rank2OrdLiftRat.inertType j (Multiplicative.ofAdd 1) : ℚˣ) : ℚ) :=
    trace_inertia_of_typedOrdLift hord (Multiplicative.ofAdd 1)
  have hflag := isTypedOrdLift_frame_iff hord F₂ (σ := Multiplicative.ofAdd 1)
    (fun k hk ↦ two_rat_unit_torsionFree k (by simpa [rank2OrdLiftRat, cyclicOrdLift] using hk))
  refine ⟨by rw [hdet]
             norm_num [rank2OrdLiftRat, cyclicOrdLift, Fin.prod_univ_two, Fin.rev],
    by rw [htr]
       norm_num [rank2OrdLiftRat, cyclicOrdLift, Fin.sum_univ_two, Fin.rev], hflag⟩

/-- Closed non-scalar rank-3 typed ordinary local lift over `ℚ` with mixed-sign regular weights
`(5, 2, -1)`, order-`2` inertial type `(-1, 1, -1)`, cyclotomic generator `2`, and lower frame. -/
def rank3OrdLiftRat : TypedOrdLocalLift 3 (Multiplicative ℤ) (Multiplicative ℤ) ℚ :=
  cyclicOrdLift
    { val := Matrix.of ![![(-2 : ℚ), 1, 2], ![0, 1 / 4, -1], ![0, 0, -1 / 32]]
      inv := Matrix.of ![![(-1 / 2 : ℚ), 2, -96], ![0, 4, -128], ![0, 0, -32]]
      val_inv := Matrix.ext
        (by norm_num [Fin.forall_fin_succ, Matrix.mul_apply, Fin.sum_univ_three])
      inv_val := Matrix.ext
        (by norm_num [Fin.forall_fin_succ, Matrix.mul_apply, Fin.sum_univ_three]) }
    { val := Matrix.of ![![(1 : ℚ), 0, 0], ![1, 1, 0], ![0, 1, 1]]
      inv := Matrix.of ![![(1 : ℚ), 0, 0], ![-1, 1, 0], ![1, -1, 1]]
      val_inv := Matrix.ext
        (by norm_num [Fin.forall_fin_succ, Matrix.mul_apply, Fin.sum_univ_three])
      inv_val := Matrix.ext
        (by norm_num [Fin.forall_fin_succ, Matrix.mul_apply, Fin.sum_univ_three]) }
    ![(5 : ℤ), 2, -1]
    ![Units.mk0 (-1 : ℚ) (by norm_num), 1, Units.mk0 (-1 : ℚ) (by norm_num)]
    (Units.mk0 (2 : ℚ) (by norm_num))
    2

/-- `rank3OrdLiftRat` satisfies `IsTypedOrdLift`, has `tau_0 = tau_2` yet pairwise distinct
inertial diagonal eigenvalues, and has nonzero subdiagonal entry `-9 / 4` at `(1, 0)`. -/
theorem isTypedOrdLift_rank3Rat :
    IsTypedOrdLift rank3OrdLiftRat ∧
      TypedOrdLocalLift.inertType rank3OrdLiftRat 0 =
        TypedOrdLocalLift.inertType rank3OrdLiftRat 2 ∧
      Function.Injective
        (fun j : Fin 3 ↦ framedConjMat rank3OrdLiftRat (Multiplicative.ofAdd 1) j j) ∧
      (TypedOrdLocalLift.rep rank3OrdLiftRat (Multiplicative.ofAdd 1)).val 1 0 = -9 / 4 := by
  have hord : IsTypedOrdLift rank3OrdLiftRat := by
    refine isTypedOrdLift_cyclic (by decide) ?_ (by decide) ?_ ?_ ?_
    · rw [IsStrictRegWeight, Fin.forall_fin_succ, Fin.forall_fin_two]
      norm_num [Fin.forall_fin_succ, Fin.forall_fin_two]
    · rw [Fin.forall_fin_succ, Fin.forall_fin_two]
      exact ⟨Units.ext (by norm_num), Units.ext (by norm_num), Units.ext (by norm_num)⟩
    · rw [Matrix.IsUpperTriangular, Matrix.BlockTriangular, Fin.forall_fin_succ, Fin.forall_fin_two]
      norm_num [Fin.forall_fin_succ, Fin.forall_fin_two]
    · rw [Fin.forall_fin_succ, Fin.forall_fin_two]
      norm_num [Fin.rev]
  have hinj : Function.Injective (fun j : Fin 3 ↦
      framedConjMat rank3OrdLiftRat (rank3OrdLiftRat.inertiaInc (Multiplicative.ofAdd 1)) j j) :=
    inertia_diag_distinct_of_ordLift hord (σ := Multiplicative.ofAdd 1)
      (fun k hk ↦ two_rat_unit_torsionFree k (by simpa [rank3OrdLiftRat, cyclicOrdLift] using hk))
  refine ⟨hord, rfl, hinj, ?_⟩
  simp only [rank3OrdLiftRat, cyclicOrdLift, zpowUnitHom_apply, toAdd_ofAdd, zpow_one,
    Units.val_mul]
  norm_num [Matrix.mul_apply, Fin.sum_univ_three]

/-- Closed non-scalar rank-3 residual ordinary lift over `ZMod 7` (`3 < 7`) with regular weights
`(3, 1, 0)`, primitive order-`3` inertial type `(2, 4, 1)`, and cyclotomic generator `3`. -/
def rank3OrdLiftMod7 : TypedOrdLocalLift 3 (Multiplicative ℤ) (Multiplicative ℤ) (ZMod 7) :=
  cyclicOrdLift
    { val := Matrix.of ![![(2 : ZMod 7), 1, 0], ![0, 6, 1], ![0, 0, 6]]
      inv := Matrix.of ![![(4 : ZMod 7), 4, 4], ![0, 6, 6], ![0, 0, 6]]
      val_inv := by decide
      inv_val := by decide }
    { val := Matrix.of ![![(1 : ZMod 7), 0, 0], ![1, 1, 0], ![0, 0, 1]]
      inv := Matrix.of ![![(1 : ZMod 7), 0, 0], ![6, 1, 0], ![0, 0, 1]]
      val_inv := by decide
      inv_val := by decide }
    ![(3 : ℤ), 1, 0]
    ![{ val := 2, inv := 4, val_inv := by decide, inv_val := by decide },
      { val := 4, inv := 2, val_inv := by decide, inv_val := by decide }, 1]
    { val := 3, inv := 5, val_inv := by decide, inv_val := by decide }
    3

/-- `rank3OrdLiftMod7` is a valid rank-3 typed ordinary lift over `ZMod 7` of exact type order `3`,
nonzero off-diagonal entry `1`, and inertial determinant `2`. -/
theorem isTypedOrdLift_rank3Mod7 :
    IsTypedOrdLift rank3OrdLiftMod7 ∧
      TypedOrdLocalLift.inertType rank3OrdLiftMod7 0 (Multiplicative.ofAdd 1) ≠ 1 ∧
      (TypedOrdLocalLift.rep rank3OrdLiftMod7 (Multiplicative.ofAdd 1)).val 0 1 = 1 ∧
      (TypedOrdLocalLift.rep rank3OrdLiftMod7 (Multiplicative.ofAdd 1)).val.det = 2 := by
  have hord : IsTypedOrdLift rank3OrdLiftMod7 := by
    refine isTypedOrdLift_cyclic (by decide) ?_ (by decide) (by decide) (by decide) (by decide)
    rw [IsStrictRegWeight, Fin.forall_fin_succ, Fin.forall_fin_two]
    decide
  have hdet : (TypedOrdLocalLift.rep rank3OrdLiftMod7 (Multiplicative.ofAdd 1)).val.det =
      ∏ j : Fin 3, ((mixedInertialChar rank3OrdLiftMod7.cycChar rank3OrdLiftMod7.weight
        rank3OrdLiftMod7.inertType j (Multiplicative.ofAdd 1) : (ZMod 7)ˣ) : ZMod 7) :=
    det_inertia_of_typedOrdLift hord (Multiplicative.ofAdd 1)
  refine ⟨hord, by decide, by decide, ?_⟩
  rw [hdet]
  decide

/-- Inertial trace `0`, subdiagonal entry `2`, and type exponent `3` for `rank3OrdLiftMod7`. -/
theorem rank3OrdLiftMod7_trace :
    (TypedOrdLocalLift.rep rank3OrdLiftMod7 (Multiplicative.ofAdd 1)).val.trace = 0 ∧
      (TypedOrdLocalLift.rep rank3OrdLiftMod7 (Multiplicative.ofAdd 1)).val 1 0 = 2 ∧
      TypedOrdLocalLift.typeOrder rank3OrdLiftMod7 = 3 := by
  have htr : (TypedOrdLocalLift.rep rank3OrdLiftMod7 (Multiplicative.ofAdd 1)).val.trace =
      ∑ j : Fin 3, ((mixedInertialChar rank3OrdLiftMod7.cycChar rank3OrdLiftMod7.weight
        rank3OrdLiftMod7.inertType j (Multiplicative.ofAdd 1) : (ZMod 7)ˣ) : ZMod 7) :=
    trace_inertia_of_typedOrdLift isTypedOrdLift_rank3Mod7.1 (Multiplicative.ofAdd 1)
  refine ⟨?_, by decide, rfl⟩
  rw [htr]
  decide

/-- All three concrete ground lifts satisfy `IsBorelInertialFrame` unconditionally. -/
theorem isBorelFrame_groundLifts :
    IsBorelInertialFrame rank2OrdLiftRat ∧
      IsBorelInertialFrame rank3OrdLiftRat ∧
      IsBorelInertialFrame rank3OrdLiftMod7 :=
  ⟨isTypedOrdLift_rank2Rat.1.2.2.2, isTypedOrdLift_rank3Rat.1.2.2.2,
    isTypedOrdLift_rank3Mod7.1.2.2.2⟩

end NumberTheory.GaloisDeformation.OrdinaryLiftRing
