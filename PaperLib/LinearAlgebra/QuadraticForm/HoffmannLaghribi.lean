module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.LinearAlgebra.QuadraticForm.Prod
import TauCeti.LinearAlgebra.QuadraticForm.Radical
import TauCeti.LinearAlgebra.QuadraticForm.Transvection.Basic

/-!
# Binary Planes and the Hoffmann--Laghribi Decomposition in Characteristic Two

Intrinsic linear algebra and Witt theory of quadratic forms in characteristic $2$ following
Hoffmann--Laghribi (2004) and Grove (2002), proved in Lean with standard axioms:

1. **Binary planes, finite plane sums & the Frobenius subfield**: two-dimensional planes
   $[a, b](x_0, x_1) = a x_0^2 + x_0 x_1 + b x_1^2$, finite orthogonal sums
   $[a_1, c_1] \perp \cdots \perp [a_n, c_n]$, symplectic polar nondegeneracy in characteristic
   $2$, and the Frobenius subfield $K^2 = \{y^2 : y \in K\}$.
2. **Characteristic-two plane isometries & $K^2$-span completion**: explicit plane shifts,
   swaps, scalings, two-plane and plane--diagonal scalar transfers, and completion of matching
   $K^2$-spans $\mathrm{span}_{K^2}\{a_1, \dots, a_n\} = \mathrm{span}_{K^2}\{b_1, \dots, b_n\}$ to
   isometric binary-plane sums.
3. **Unconditional hyperbolic-plane cancellation**: transitivity of $\mathrm{O}(Q)$ on hyperbolic
   pairs and cancellation $[0, 0] \perp Q_1 \cong [0, 0] \perp Q_2 \implies Q_1 \cong Q_2$ over
   *every* field of characteristic $2$ (including $\mathbb{F}_2$) and arbitrary (possibly
   infinite-dimensional, degenerate, or defective) quadratic modules.
4. **Quadratic signature & Hoffmann--Laghribi decomposition**: symplectic-plus-diagonal quadratic
   signatures, splitting $Q \cong (m \times [0, 0]) \perp \widetilde{Q_r} \perp \widetilde{Q_s}
   \perp (d \times \langle 0 \rangle)$ with $\widetilde{Q_r} \perp \widetilde{Q_s}$ anisotropic,
   uniqueness of the Witt index $m$, defect $d = \dim_K \mathrm{rad}(Q)$, and anisotropic kernel up
   to isometry, and concrete $\mathbb{F}_2$ benchmarks on $[1, 1]$ and $[1, 1] \perp [1, 1]$.

## Main declarations

- Binary planes & Frobenius subfield: `QuadraticForm.binaryPlane`,
  `QuadraticForm.nondegenerate_polarBilin_binaryPlane_charTwo`, `QuadraticForm.binaryPlaneSum`,
  `QuadraticForm.nondegenerate_polarBilin_binaryPlaneSum_charTwo`,
  `QuadraticForm.frobeniusSubfield`.
- Plane isometries & $K^2$-span completion: `QuadraticForm.binaryPlaneShiftEquiv`,
  `QuadraticForm.binaryPlaneSwapEquiv`, `QuadraticForm.binaryPlaneScaleEquiv`,
  `QuadraticForm.binaryPlaneProdAddEquiv`, `QuadraticForm.binaryPlaneProdSingleAddEquiv`,
  `QuadraticForm.exists_binaryPlaneSum_isometryEquiv_of_span_frobeniusSubfield_eq`.
- Hyperbolic-plane cancellation: `QuadraticForm.exists_orthogonalGroup_map_hyperbolic_pair_charTwo`,
  `QuadraticForm.nonempty_isometryEquiv_of_binaryPlane_zero_prod`,
  `QuadraticForm.nonempty_isometryEquiv_of_hyperbolicSum_prod`.
- Hoffmann--Laghribi decomposition & invariants:
  `QuadraticForm.exists_isometryEquiv_binaryPlaneSum_prod_weightedSumSquares`,
  `QuadraticForm.exists_hoffmannLaghribi_decomposition`,
  `QuadraticForm.hoffmannLaghribi_uniqueness`,
  `QuadraticForm.charTwoWittIndex`, `QuadraticForm.charTwoDefect`.
-/

@[expose] public section

open QuadraticMap TauCeti.QuadraticMap

namespace QuadraticForm

/-! ### 1. Binary planes, finite plane sums, and the Frobenius subfield -/

section BinaryPlaneSemiring

/-- The **binary plane** $[a, b](x_0, x_1) = a x_0^2 + x_0 x_1 + b x_1^2$ on `Fin 2 → R`. -/
def binaryPlane (R : Type*) [CommSemiring R] (a b : R) : QuadraticForm R (Fin 2 → R) :=
  a • QuadraticMap.proj 0 0 + QuadraticMap.proj 0 1 + b • QuadraticMap.proj 1 1

/-- The finite orthogonal sum $[a_0, c_0] \perp \cdots \perp [a_{n-1}, c_{n-1}]$ of $n$ binary
planes on `Fin n → Fin 2 → R`. -/
def binaryPlaneSum (R : Type*) [CommSemiring R] {n : ℕ} (a c : Fin n → R) :
    QuadraticForm R (Fin n → Fin 2 → R) :=
  QuadraticMap.pi fun i ↦ binaryPlane R (a i) (c i)

variable {R : Type*} [CommSemiring R]

/-- Definitional unfolding of `QuadraticForm.binaryPlane`. -/
theorem binaryPlane_def (a b : R) :
    binaryPlane R a b =
      a • QuadraticMap.proj 0 0 + QuadraticMap.proj 0 1 + b • QuadraticMap.proj 1 1 :=
  rfl

@[simp, grind =]
theorem binaryPlane_apply (a b : R) (x : Fin 2 → R) :
    binaryPlane R a b x = a * x 0 ^ 2 + x 0 * x 1 + b * x 1 ^ 2 := by
  simp [binaryPlane_def, pow_two]

/-- Definitional unfolding of `QuadraticForm.binaryPlaneSum`. -/
theorem binaryPlaneSum_def {n : ℕ} (a c : Fin n → R) :
    binaryPlaneSum R a c = QuadraticMap.pi fun i ↦ binaryPlane R (a i) (c i) :=
  rfl

@[simp, grind =]
theorem binaryPlaneSum_apply {n : ℕ} (a c : Fin n → R) (x : Fin n → Fin 2 → R) :
    binaryPlaneSum R a c x = ∑ i, (a i * x i 0 ^ 2 + x i 0 * x i 1 + c i * x i 1 ^ 2) := by
  simp [binaryPlaneSum_def]

end BinaryPlaneSemiring

section BinaryPlanePolar

variable {R : Type*} [CommRing R]

/-- Explicit polar bilinear pairing of `binaryPlane R a b` over any commutative ring. -/
theorem polarBilin_binaryPlane_apply (a b : R) (x y : Fin 2 → R) :
    (binaryPlane R a b).polarBilin x y =
      2 * a * (x 0 * y 0) + (x 0 * y 1 + x 1 * y 0) + 2 * b * (x 1 * y 1) := by
  simp only [polarBilin_apply_apply, polar, binaryPlane_apply, Pi.add_apply]
  ring

/-- In characteristic $2$, the polar pairing of `[a, b]` is `x 0 * y 1 + x 1 * y 0`. -/
@[simp]
theorem polar_binaryPlane_charTwo [CharP R 2] (a b : R) (x y : Fin 2 → R) :
    polar (binaryPlane R a b) x y = x 0 * y 1 + x 1 * y 0 := by
  simp only [polar, binaryPlane_apply, Pi.add_apply]
  linear_combination (a * x 0 * y 0 + b * x 1 * y 1) * CharTwo.two_eq_zero (R := R)

/-- In characteristic $2$, the polar bilinear form of $[a, b]$ is the standard symplectic pairing
$x_0 y_1 + x_1 y_0$, independent of $a$ and $b$. -/
theorem polarBilin_binaryPlane_charTwo [CharP R 2] (a b : R) (x y : Fin 2 → R) :
    (binaryPlane R a b).polarBilin x y = x 0 * y 1 + x 1 * y 0 := by
  rw [polarBilin_apply_apply, polar_binaryPlane_charTwo]

@[simp]
theorem polar_binaryPlaneSum_charTwo [CharP R 2] {n : ℕ} (a c : Fin n → R)
    (x y : Fin n → Fin 2 → R) :
    polar (binaryPlaneSum R a c) x y = ∑ i, (x i 0 * y i 1 + x i 1 * y i 0) := by
  have hsum : ∀ z : Fin n → Fin 2 → R,
      binaryPlaneSum R a c z = ∑ i, binaryPlane R (a i) (c i) (z i) :=
    fun z ↦ by simp [binaryPlaneSum_def]
  simp only [polar, hsum, Pi.add_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ polar_binaryPlane_charTwo (a i) (c i) (x i) (y i)

end BinaryPlanePolar

section BinaryPlaneField

variable {K : Type*} [Field K] [CharP K 2]

/-- Over a field of characteristic $2$, every binary plane $[a, b]$ has nondegenerate polar
bilinear form. -/
theorem nondegenerate_polarBilin_binaryPlane_charTwo (a b : K) :
    (binaryPlane K a b).polarBilin.Nondegenerate := by
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (binaryPlane K a b).isSymm_polarBilin.isRefl).2 fun x hx ↦ ?_
  have h0 : x 0 = 0 := by
    have h := hx ![0, 1]
    simp only [polarBilin_binaryPlane_charTwo, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
      mul_zero, add_zero] at h
    exact h
  have h1 : x 1 = 0 := by
    have h := hx ![1, 0]
    simp only [polarBilin_binaryPlane_charTwo, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
      mul_one, zero_add] at h
    exact h
  ext i; fin_cases i <;> simp [h0, h1]

/-- Over a field of characteristic $2$, every finite orthogonal sum of binary planes has
nondegenerate polar bilinear form. -/
theorem nondegenerate_polarBilin_binaryPlaneSum_charTwo {n : ℕ} (a c : Fin n → K) :
    (binaryPlaneSum K a c).polarBilin.Nondegenerate := by
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (binaryPlaneSum K a c).isSymm_polarBilin.isRefl).2 fun x hx ↦ ?_
  ext i j
  have h0 : x i 0 = 0 := by
    have h := hx (Pi.single i ![0, 1])
    simp only [polarBilin_apply_apply, polar_binaryPlaneSum_charTwo] at h
    rw [Finset.sum_eq_single i] at h
    · simpa using h
    · intro k _ hki; simp [Pi.single_eq_of_ne hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have h1 : x i 1 = 0 := by
    have h := hx (Pi.single i ![1, 0])
    simp only [polarBilin_apply_apply, polar_binaryPlaneSum_charTwo] at h
    rw [Finset.sum_eq_single i] at h
    · simpa using h
    · intro k _ hki; simp [Pi.single_eq_of_ne hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  fin_cases j <;> simp [h0, h1]

end BinaryPlaneField

section FrobeniusSubfieldDef

/-- The **Frobenius subfield** $K^2 = \{y^2 : y \in K\}$ of a characteristic-$2$ field $K$. -/
def frobeniusSubfield (K : Type*) [Field K] [CharP K 2] : Subfield K :=
  (frobenius K 2).fieldRange

variable {K : Type*} [Field K] [CharP K 2]

/-- Definitional unfolding of `QuadraticForm.frobeniusSubfield`. -/
theorem frobeniusSubfield_def : frobeniusSubfield K = (frobenius K 2).fieldRange :=
  rfl

@[simp, grind =]
theorem mem_frobeniusSubfield_iff {x : K} : x ∈ frobeniusSubfield K ↔ ∃ y : K, y ^ 2 = x :=
  Iff.rfl

end FrobeniusSubfieldDef

/-! ### 2. Characteristic-two binary-plane isometries and $K^2$-span completion -/

section PlaneIsometriesSemiring

variable {R : Type*} [CommSemiring R]

/-- Coordinate swap isometry $[a, a'] \xrightarrow{\sim} [a', a]$. -/
def binaryPlaneSwapEquiv (a a' : R) :
    (binaryPlane R a a').IsometryEquiv (binaryPlane R a' a) where
  toFun x := ![x 1, x 0]
  invFun x := ![x 1, x 0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' r x := by ext i; fin_cases i <;> simp
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_app' x := by simp; ring

@[simp]
theorem binaryPlaneSwapEquiv_apply (a a' : R) (x : Fin 2 → R) :
    binaryPlaneSwapEquiv a a' x = ![x 1, x 0] := rfl

@[simp]
theorem binaryPlaneSwapEquiv_symm_apply (a a' : R) (x : Fin 2 → R) :
    (binaryPlaneSwapEquiv a a').symm x = ![x 1, x 0] := rfl

/-- Diagonal unit-scaling isometry $[a, a'] \xrightarrow{\sim} [u^2 a, (u^{-1})^2 a']$. -/
def binaryPlaneScaleEquiv (a a' : R) (u : Rˣ) :
    (binaryPlane R a a').IsometryEquiv
      (binaryPlane R ((u : R) ^ 2 * a) ((↑u⁻¹ : R) ^ 2 * a')) where
  toFun x := ![(↑u⁻¹ : R) * x 0, (u : R) * x 1]
  invFun x := ![(u : R) * x 0, (↑u⁻¹ : R) * x 1]
  map_add' x y := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' r x := by ext i; fin_cases i <;> · simp; ring
  left_inv x := by ext i; fin_cases i <;> simp [← mul_assoc]
  right_inv x := by ext i; fin_cases i <;> simp [← mul_assoc]
  map_app' x := by
    have hu : (u : R) * (↑u⁻¹ : R) = 1 := u.mul_inv
    simp only [binaryPlane_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc
      (u : R) ^ 2 * a * ((↑u⁻¹ : R) * x 0) ^ 2 + ((↑u⁻¹ : R) * x 0) * ((u : R) * x 1) +
          (↑u⁻¹ : R) ^ 2 * a' * ((u : R) * x 1) ^ 2 =
        ((u : R) * (↑u⁻¹ : R)) ^ 2 * (a * x 0 ^ 2) + ((u : R) * (↑u⁻¹ : R)) * (x 0 * x 1) +
          ((u : R) * (↑u⁻¹ : R)) ^ 2 * (a' * x 1 ^ 2) := by ring
      _ = a * x 0 ^ 2 + x 0 * x 1 + a' * x 1 ^ 2 := by rw [hu]; ring

@[simp]
theorem binaryPlaneScaleEquiv_apply (a a' : R) (u : Rˣ) (x : Fin 2 → R) :
    binaryPlaneScaleEquiv a a' u x = ![(↑u⁻¹ : R) * x 0, (u : R) * x 1] := rfl

@[simp]
theorem binaryPlaneScaleEquiv_symm_apply (a a' : R) (u : Rˣ) (x : Fin 2 → R) :
    (binaryPlaneScaleEquiv a a' u).symm x = ![(u : R) * x 0, (↑u⁻¹ : R) * x 1] := rfl

end PlaneIsometriesSemiring

section PlaneIsometriesCharTwo

variable {R : Type*} [CommRing R] [CharP R 2]

/-- Characteristic-$2$ shear isometry $[a, a'] \xrightarrow{\sim} [a, a + a' + 1]$. -/
def binaryPlaneShiftEquiv (a a' : R) :
    (binaryPlane R a a').IsometryEquiv (binaryPlane R a (a + a' + 1)) where
  toFun x := ![x 0 + x 1, x 1]
  invFun x := ![x 0 + x 1, x 1]
  map_add' x y := by ext i; fin_cases i <;> simp [add_add_add_comm]
  map_smul' r x := by ext i; fin_cases i <;> simp [mul_add]
  left_inv x := by
    ext i; fin_cases i <;> simp [add_assoc, CharTwo.add_self_eq_zero]
  right_inv x := by
    ext i; fin_cases i <;> simp [add_assoc, CharTwo.add_self_eq_zero]
  map_app' x := by
    simp only [binaryPlane_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination
      (a * x 0 * x 1 + a * x 1 ^ 2 + x 1 ^ 2) * CharTwo.two_eq_zero (R := R)

@[simp]
theorem binaryPlaneShiftEquiv_apply (a a' : R) (x : Fin 2 → R) :
    binaryPlaneShiftEquiv a a' x = ![x 0 + x 1, x 1] := rfl

@[simp]
theorem binaryPlaneShiftEquiv_symm_apply (a a' : R) (x : Fin 2 → R) :
    (binaryPlaneShiftEquiv a a').symm x = ![x 0 + x 1, x 1] := rfl

/-- Characteristic-$2$ two-plane transfer isometry
$[a, a'] \perp [b, b'] \xrightarrow{\sim} [a + b, a'] \perp [b, a' + b']$. -/
def binaryPlaneProdAddEquiv (a a' b b' : R) :
    ((binaryPlane R a a').prod (binaryPlane R b b')).IsometryEquiv
      ((binaryPlane R (a + b) a').prod (binaryPlane R b (a' + b'))) where
  toFun p := (![p.1 0, p.1 1 + p.2 1], ![p.1 0 + p.2 0, p.2 1])
  invFun p := (![p.1 0, p.1 1 + p.2 1], ![p.1 0 + p.2 0, p.2 1])
  map_add' p q := by
    refine Prod.ext ?_ ?_ <;> (ext i; fin_cases i <;> simp [add_add_add_comm])
  map_smul' r p := by
    refine Prod.ext ?_ ?_ <;> (ext i; fin_cases i <;> simp [mul_add])
  left_inv p := by
    refine Prod.ext ?_ ?_
    · ext i; fin_cases i <;> simp [add_assoc, CharTwo.add_self_eq_zero]
    · ext i; fin_cases i <;> simp [← add_assoc, CharTwo.add_self_eq_zero]
  right_inv p := by
    refine Prod.ext ?_ ?_
    · ext i; fin_cases i <;> simp [add_assoc, CharTwo.add_self_eq_zero]
    · ext i; fin_cases i <;> simp [← add_assoc, CharTwo.add_self_eq_zero]
  map_app' p := by
    simp only [QuadraticMap.prod_apply, binaryPlane_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linear_combination
      (b * p.1 0 ^ 2 + b * p.1 0 * p.2 0 + a' * p.1 1 * p.2 1 + a' * p.2 1 ^ 2 + p.1 0 * p.2 1) *
        CharTwo.two_eq_zero (R := R)

@[simp]
theorem binaryPlaneProdAddEquiv_apply (a a' b b' : R) (p : (Fin 2 → R) × (Fin 2 → R)) :
    binaryPlaneProdAddEquiv a a' b b' p =
      (![p.1 0, p.1 1 + p.2 1], ![p.1 0 + p.2 0, p.2 1]) := rfl

@[simp]
theorem binaryPlaneProdAddEquiv_symm_apply (a a' b b' : R) (p : (Fin 2 → R) × (Fin 2 → R)) :
    (binaryPlaneProdAddEquiv a a' b b').symm p =
      (![p.1 0, p.1 1 + p.2 1], ![p.1 0 + p.2 0, p.2 1]) := rfl

/-- Characteristic-$2$ plane--diagonal transfer isometry
$[a, b] \perp \langle c \rangle \xrightarrow{\sim} [a + c, b] \perp \langle c \rangle$. -/
def binaryPlaneProdSingleAddEquiv (a b c : R) :
    ((binaryPlane R a b).prod (QuadraticMap.weightedSumSquares R ![c])).IsometryEquiv
      ((binaryPlane R (a + c) b).prod (QuadraticMap.weightedSumSquares R ![c])) where
  toFun p := (p.1, ![p.1 0 + p.2 0])
  invFun p := (p.1, ![p.1 0 + p.2 0])
  map_add' p q := by refine Prod.ext rfl ?_; ext i; fin_cases i; simp [add_add_add_comm]
  map_smul' r p := by refine Prod.ext rfl ?_; ext i; fin_cases i; simp [mul_add]
  left_inv p := by
    refine Prod.ext rfl ?_; ext i; fin_cases i; simp [← add_assoc, CharTwo.add_self_eq_zero]
  right_inv p := by
    refine Prod.ext rfl ?_; ext i; fin_cases i; simp [← add_assoc, CharTwo.add_self_eq_zero]
  map_app' p := by
    simp only [QuadraticMap.prod_apply, binaryPlane_apply, weightedSumSquares_apply,
      Fin.sum_univ_one, Matrix.cons_val_zero, smul_eq_mul]
    linear_combination (c * p.1 0 ^ 2 + c * p.1 0 * p.2 0) * CharTwo.two_eq_zero (R := R)

@[simp]
theorem binaryPlaneProdSingleAddEquiv_apply (a b c : R) (p : (Fin 2 → R) × (Fin 1 → R)) :
    binaryPlaneProdSingleAddEquiv a b c p = (p.1, ![p.1 0 + p.2 0]) := rfl

@[simp]
theorem binaryPlaneProdSingleAddEquiv_symm_apply (a b c : R) (p : (Fin 2 → R) × (Fin 1 → R)) :
    (binaryPlaneProdSingleAddEquiv a b c).symm p = (p.1, ![p.1 0 + p.2 0]) := rfl

end PlaneIsometriesCharTwo

section FrobeniusSpanCompletion

private lemma matVec_mul_cancel {R : Type*} [CommRing R] {n : ℕ}
    (M N : Matrix (Fin n) (Fin n) R) (hMN : M * N = 1) (v : Fin n → R) (i : Fin n) :
    (∑ j, M i j * ∑ l, N j l * v l) = v i := by
  calc
    (∑ j, M i j * ∑ l, N j l * v l) = ∑ l, (M * N) i l * v l := by
      simp_rw [Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      congr! 2 with l _ j _; ring
    _ = v i := by simp [hMN, Matrix.one_apply]

private lemma exists_linearEquiv_comp_eq_of_range_eq {L W U : Type*} [Field L]
    [AddCommGroup U] [Module L U] [FiniteDimensional L U] [AddCommGroup W] [Module L W]
    (f g : U →ₗ[L] W) (hrange : LinearMap.range f = LinearMap.range g) :
    ∃ T : U ≃ₗ[L] U, f.comp T.toLinearMap = g := by
  let fR : U →ₗ[L] LinearMap.range f := f.rangeRestrict
  let gR : U →ₗ[L] LinearMap.range f :=
    g.codRestrict (LinearMap.range f) fun u ↦ hrange.symm ▸ LinearMap.mem_range_self g u
  have hgR : Function.Surjective gR := by
    rintro ⟨y, hy⟩
    rw [hrange] at hy
    obtain ⟨u, rfl⟩ := hy
    exact ⟨u, rfl⟩
  obtain ⟨sf, hsf⟩ := LinearMap.exists_rightInverse_of_surjective fR f.range_rangeRestrict
  obtain ⟨sg, hsg⟩ := LinearMap.exists_rightInverse_of_surjective gR
    (LinearMap.range_eq_top.mpr hgR)
  have hsf_app : ∀ r, fR (sf r) = r := fun r ↦ LinearMap.congr_fun hsf r
  have hsg_app : ∀ r, gR (sg r) = r := fun r ↦ LinearMap.congr_fun hsg r
  have hker_f : LinearMap.ker fR = LinearMap.ker f := LinearMap.ker_rangeRestrict f
  have hker_g : LinearMap.ker gR = LinearMap.ker g := LinearMap.ker_codRestrict _ g _
  have hfin : Module.finrank L (LinearMap.ker g) = Module.finrank L (LinearMap.ker f) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker f
    have h2 := LinearMap.finrank_range_add_finrank_ker g
    rw [hrange] at h1
    omega
  let eKer : LinearMap.ker g ≃ₗ[L] LinearMap.ker f := LinearEquiv.ofFinrankEq _ _ hfin
  let projKerG : U →ₗ[L] LinearMap.ker g :=
    (LinearMap.id - sg.comp gR).codRestrict (LinearMap.ker g) fun u ↦ by
      rw [← hker_g, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.comp_apply, map_sub, hsg_app, sub_self]
  let projKerF : U →ₗ[L] LinearMap.ker f :=
    (LinearMap.id - sf.comp fR).codRestrict (LinearMap.ker f) fun u ↦ by
      rw [← hker_f, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.comp_apply, map_sub, hsf_app, sub_self]
  let T₁ : U →ₗ[L] U := sf.comp gR + (LinearMap.ker f).subtype.comp (eKer.toLinearMap.comp projKerG)
  let T₂ : U →ₗ[L] U :=
    sg.comp fR + (LinearMap.ker g).subtype.comp (eKer.symm.toLinearMap.comp projKerF)
  have hfT₁ : ∀ u, fR (T₁ u) = gR u := fun u ↦ by
    have hk : ((eKer (projKerG u) : LinearMap.ker f) : U) ∈ LinearMap.ker fR := by
      rw [hker_f]; exact (eKer (projKerG u)).2
    calc
      fR (T₁ u) = fR (sf (gR u)) + fR (eKer (projKerG u)) := map_add fR _ _
      _ = gR u + 0 := by rw [hsf_app, LinearMap.mem_ker.mp hk]
      _ = gR u := add_zero _
  have hgT₂ : ∀ u, gR (T₂ u) = fR u := fun u ↦ by
    have hk : ((eKer.symm (projKerF u) : LinearMap.ker g) : U) ∈ LinearMap.ker gR := by
      rw [hker_g]; exact (eKer.symm (projKerF u)).2
    calc
      gR (T₂ u) = gR (sg (fR u)) + gR (eKer.symm (projKerF u)) := map_add gR _ _
      _ = fR u + 0 := by rw [hsg_app, LinearMap.mem_ker.mp hk]
      _ = fR u := add_zero _
  refine ⟨LinearEquiv.ofLinearMap T₁ T₂ (LinearMap.ext fun u ↦ ?_) (LinearMap.ext fun u ↦ ?_),
    LinearMap.ext fun u ↦ congrArg Subtype.val (hfT₁ u)⟩
  · simp only [LinearMap.comp_apply, LinearMap.id_apply]
    have hproj : projKerG (T₂ u) = eKer.symm (projKerF u) := by
      apply Subtype.ext
      change T₂ u - sg (gR (T₂ u)) = (eKer.symm (projKerF u) : U)
      rw [hgT₂ u]
      change sg (fR u) + (eKer.symm (projKerF u) : U) - sg (fR u) = _
      abel
    change sf (gR (T₂ u)) + (eKer (projKerG (T₂ u)) : U) = u
    rw [hgT₂ u, hproj, eKer.apply_symm_apply]
    change sf (fR u) + (u - sf (fR u)) = u
    abel
  · simp only [LinearMap.comp_apply, LinearMap.id_apply]
    have hproj : projKerF (T₁ u) = eKer (projKerG u) := by
      apply Subtype.ext
      change T₁ u - sf (fR (T₁ u)) = (eKer (projKerG u) : U)
      rw [hfT₁ u]
      change sf (gR u) + (eKer (projKerG u) : U) - sf (gR u) = _
      abel
    change sg (fR (T₁ u)) + (eKer.symm (projKerF (T₁ u)) : U) = u
    rw [hfT₁ u, hproj, eKer.symm_apply_apply]
    change sg (gR u) + (u - sg (gR u)) = u
    abel

private noncomputable def frobeniusRingEquiv (K : Type*) [Field K] [CharP K 2] :
    K ≃+* frobeniusSubfield K := by
  classical
  refine
    { toFun := fun x ↦ ⟨x ^ 2, ⟨x, rfl⟩⟩
      invFun := fun z ↦ z.2.choose
      left_inv := fun x ↦ ?_
      right_inv := fun z ↦ Subtype.ext z.2.choose_spec
      map_mul' := fun x y ↦ Subtype.ext (mul_pow x y 2)
      map_add' := fun x y ↦ Subtype.ext <| by
        change (x + y) ^ 2 = x ^ 2 + y ^ 2
        linear_combination x * y * CharTwo.two_eq_zero (R := K) }
  let y := (⟨x ^ 2, ⟨x, rfl⟩⟩ : frobeniusSubfield K).2.choose
  have hy : y ^ 2 = x ^ 2 := (⟨x ^ 2, ⟨x, rfl⟩⟩ : frobeniusSubfield K).2.choose_spec
  have hdiff : (y - x) * (y - x) = 0 := by
    linear_combination hy + (x ^ 2 - y * x) * CharTwo.two_eq_zero (R := K)
  exact sub_eq_zero.mp (mul_self_eq_zero.mp hdiff)

variable {K : Type*} [Field K] [CharP K 2]

private lemma frobeniusRingEquiv_symm_sq (z : frobeniusSubfield K) :
    ((frobeniusRingEquiv K).symm z) ^ 2 = (z : K) :=
  congrArg Subtype.val ((frobeniusRingEquiv K).apply_symm_apply z)

private def evalFrobeniusVec {n : ℕ} (a : Fin n → K) :
    (Fin n → frobeniusSubfield K) →ₗ[frobeniusSubfield K] K where
  toFun v := ∑ i, v i • a i
  map_add' u v := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r v := by simp [mul_smul, Finset.smul_sum]

private lemma range_evalFrobeniusVec {n : ℕ} (a : Fin n → K) :
    LinearMap.range (evalFrobeniusVec a) = Submodule.span (frobeniusSubfield K) (Set.range a) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    let S := Submodule.span (frobeniusSubfield K) (Set.range a)
    exact S.sum_mem (t := Finset.univ) fun i _ ↦
      S.smul_mem (v i) (Submodule.subset_span (Set.mem_range_self i))
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine LinearMap.mem_range.mpr ⟨Pi.single i 1, ?_⟩
    simp only [evalFrobeniusVec, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi

/-- **$K^2$-span completion**: over a field $K$ of characteristic $2$, if $a, b \in K^n$ span the
same subspace over the Frobenius subfield $K^2$, then for every $c \in K^n$ there exists
$c' \in K^n$ such that $[a_1, c_1] \perp \cdots \perp [a_n, c_n] \cong [b_1, c'_1] \perp \cdots
\perp [b_n, c'_n]$. -/
theorem exists_binaryPlaneSum_isometryEquiv_of_span_frobeniusSubfield_eq {n : ℕ}
    (a b c : Fin n → K)
    (hspan : Submodule.span (frobeniusSubfield K) (Set.range a) =
      Submodule.span (frobeniusSubfield K) (Set.range b)) :
    ∃ c' : Fin n → K, Nonempty ((binaryPlaneSum K a c).IsometryEquiv (binaryPlaneSum K b c')) := by
  have hrange : LinearMap.range (evalFrobeniusVec a) = LinearMap.range (evalFrobeniusVec b) := by
    rw [range_evalFrobeniusVec, range_evalFrobeniusVec, hspan]
  obtain ⟨T, hT⟩ := exists_linearEquiv_comp_eq_of_range_eq
    (evalFrobeniusVec a) (evalFrobeniusVec b) hrange
  let ψ : frobeniusSubfield K →+* K := (frobeniusRingEquiv K).symm.toRingHom
  let A : Matrix (Fin n) (Fin n) (frobeniusSubfield K) :=
    Matrix.of fun i j ↦ T (Pi.single j 1) i
  let B : Matrix (Fin n) (Fin n) (frobeniusSubfield K) :=
    Matrix.of fun i j ↦ T.symm (Pi.single j 1) i
  have hlinMat : ∀ (S : (Fin n → frobeniusSubfield K) ≃ₗ[frobeniusSubfield K]
      (Fin n → frobeniusSubfield K)),
      (Matrix.of fun i j ↦ S (Pi.single j 1) i) *
        (Matrix.of fun i j ↦ S.symm (Pi.single j 1) i) = 1 := fun S ↦
    Matrix.ext fun i j ↦ by
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
      have hcol : (∑ k, S.symm (Pi.single j 1) k •
          Pi.single (M := fun _ : Fin n ↦ frobeniusSubfield K) k 1) = S.symm (Pi.single j 1) :=
        funext fun k ↦ by simp [Pi.single_apply]
      have hmap := congrArg (fun v ↦ v i) (map_sum S (fun k ↦
        S.symm (Pi.single j 1) k •
          Pi.single (M := fun _ : Fin n ↦ frobeniusSubfield K) k 1) Finset.univ)
      rw [hcol, S.apply_symm_apply] at hmap
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at hmap
      simpa [mul_comm, eq_comm] using hmap
  let P : Matrix (Fin n) (Fin n) K := A.map ψ
  let Qinv : Matrix (Fin n) (Fin n) K := B.map ψ
  have hPQ : P * Qinv = 1 := by
    simpa [P, Qinv, A, B, ← Matrix.map_mul] using congrArg (Matrix.map · ψ) (hlinMat T)
  have hQP : Qinv * P = 1 := by
    simpa [P, Qinv, A, B, ← Matrix.map_mul] using congrArg (Matrix.map · ψ) (hlinMat T.symm)
  have hPsq : ∀ j, ∑ i, P i j ^ 2 * a i = b j := fun j ↦ by
    have hj := LinearMap.congr_fun hT (Pi.single j 1)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, evalFrobeniusVec, LinearMap.coe_mk,
      AddHom.coe_mk] at hj
    have hrhs : (∑ i : Fin n,
        (Pi.single (M := fun _ : Fin n ↦ frobeniusSubfield K) j 1 i) • b i) = b j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
      · intro hj'; exact absurd (Finset.mem_univ j) hj'
    rw [hrhs] at hj
    rw [← hj]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsq : P i j ^ 2 = (T (Pi.single j 1) i : K) := frobeniusRingEquiv_symm_sq _
    rw [hsq]; rfl
  let c' : Fin n → K := fun k ↦ ∑ i, Qinv k i ^ 2 * c i
  have hPQt : P.transpose * Qinv.transpose = 1 := by
    rw [← Matrix.transpose_mul, hQP, Matrix.transpose_one]
  have hQPt : Qinv.transpose * P.transpose = 1 := by
    rw [← Matrix.transpose_mul, hPQ, Matrix.transpose_one]
  refine ⟨c', ⟨IsometryEquiv.symm {
    toFun := fun y i ↦ ![∑ j, P i j * y j 0, ∑ k, Qinv.transpose i k * y k 1]
    invFun := fun x i ↦ ![∑ j, Qinv i j * x j 0, ∑ k, P.transpose i k * x k 1]
    map_add' := fun y z ↦ by ext i r; fin_cases r <;> simp [mul_add, Finset.sum_add_distrib]
    map_smul' := fun s y ↦ by
      ext i r; fin_cases r
      · change ∑ j, P i j * (s * y j 0) = s * ∑ j, P i j * y j 0
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      · change ∑ k, Qinv.transpose i k * (s * y k 1) = s * ∑ k, Qinv.transpose i k * y k 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    left_inv := fun y ↦ by
      ext i r; fin_cases r
      · simpa using matVec_mul_cancel Qinv P hQP (fun l ↦ y l 0) i
      · simpa using matVec_mul_cancel P.transpose Qinv.transpose hPQt (fun l ↦ y l 1) i
    right_inv := fun x ↦ by
      ext i r; fin_cases r
      · simpa using matVec_mul_cancel P Qinv hPQ (fun l ↦ x l 0) i
      · simpa using matVec_mul_cancel Qinv.transpose P.transpose hQPt (fun l ↦ x l 1) i
    map_app' := fun y ↦ ?_
  }⟩⟩
  simp only [binaryPlaneSum_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.transpose_apply]
  simp_rw [Finset.sum_add_distrib]
  have hterm1 : (∑ i, a i * (∑ j, P i j * y j 0) ^ 2) = ∑ j, b j * y j 0 ^ 2 := by
    calc
      (∑ i, a i * (∑ j, P i j * y j 0) ^ 2) = ∑ i, a i * ∑ j, (P i j * y j 0) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [sum_pow_char (p := 2)]
      _ = ∑ j, (∑ i, P i j ^ 2 * a i) * y j 0 ^ 2 := by
        simp_rw [mul_pow, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
        congr! 2 with j _ i _; ring
      _ = ∑ j, b j * y j 0 ^ 2 := by simp_rw [hPsq]
  have hterm2 :
      (∑ i, (∑ j, P i j * y j 0) * (∑ k, Qinv k i * y k 1)) = ∑ j, y j 0 * y j 1 := by
    calc
      (∑ i, (∑ j, P i j * y j 0) * (∑ k, Qinv k i * y k 1)) =
          ∑ j, ∑ k, (Qinv * P) k j * (y j 0 * y k 1) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, Matrix.mul_apply]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp_rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ j, y j 0 * y j 1 := Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.sum_eq_single j]
        · simp [hQP]
        · intro k _ hkj; simp [hQP, hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
  have hterm3 : (∑ i, c i * (∑ k, Qinv k i * y k 1) ^ 2) = ∑ k, c' k * y k 1 ^ 2 := by
    calc
      (∑ i, c i * (∑ k, Qinv k i * y k 1) ^ 2) = ∑ i, c i * ∑ k, (Qinv k i * y k 1) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [sum_pow_char (p := 2)]
      _ = ∑ k, (∑ i, Qinv k i ^ 2 * c i) * y k 1 ^ 2 := by
        simp_rw [mul_pow, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
        congr! 2 with k _ i _; ring
      _ = ∑ k, c' k * y k 1 ^ 2 := rfl
  rw [hterm1, hterm2, hterm3]

end FrobeniusSpanCompletion

/-! ### 3. Unconditional hyperbolic-plane cancellation in characteristic two -/

section HyperbolicCancellation

private lemma polar_prod_apply {R M₁ M₂ P : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup P] [Module R P]
    (Q₁ : QuadraticMap R M₁ P) (Q₂ : QuadraticMap R M₂ P) (p q : M₁ × M₂) :
    polar (Q₁.prod Q₂) p q = polar Q₁ p.1 q.1 + polar Q₂ p.2 q.2 := by
  simp only [polar, QuadraticMap.prod_apply, Prod.fst_add, Prod.snd_add]
  abel

private lemma smul_charTwo_add_self (K : Type*) [Field K] [CharP K 2]
    {V : Type*} [AddCommGroup V] [Module K V] (v : V) :
    v + v = 0 := by
  rw [← two_smul K v, CharTwo.two_eq_zero, zero_smul]

private lemma smul_charTwo_sub (K : Type*) [Field K] [CharP K 2]
    {V : Type*} [AddCommGroup V] [Module K V] (u v : V) :
    u - v = u + v := by
  rw [sub_eq_add_neg, neg_eq_iff_add_eq_zero.mpr (smul_charTwo_add_self K v)]

variable {K : Type*} [Field K] [CharP K 2]

private lemma polar_self_charTwo {V : Type*} [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (x : V) : polar Q x x = 0 := by
  rw [polar_self, two_nsmul, CharTwo.add_self_eq_zero]

private lemma swap_hyperbolic_pair_charTwo {V : Type*} [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} {e f : V} (he : Q e = 0) (hf : Q f = 0) (hef : polar Q e f = 1) :
    ∃ g : orthogonalGroup Q, (g : V ≃ₗ[K] V) e = f ∧ (g : V ≃ₗ[K] V) f = e := by
  have hnorm : Q (e + f) = 1 := by
    rw [QuadraticMap.map_add Q, he, hf, hef, add_zero, zero_add]
  let _ : Invertible (Q (e + f)) := invertibleOne.copy _ hnorm
  refine ⟨reflectionOrthogonal Q (e + f), ?_, ?_⟩
  · rw [coe_reflectionOrthogonal, reflection_apply_eq_sub_div, hnorm, polar_add_left,
      polar_self_charTwo, polar_comm Q f e, hef, zero_add, div_one, one_smul, smul_charTwo_sub K,
      ← add_assoc, smul_charTwo_add_self K, zero_add]
  · rw [coe_reflectionOrthogonal, reflection_apply_eq_sub_div, hnorm, polar_add_left, hef,
      polar_self_charTwo, add_zero, div_one, one_smul, smul_charTwo_sub K, add_comm e f,
      ← add_assoc, smul_charTwo_add_self K, zero_add]

private lemma map_hyperbolic_pair_of_polar_ne_zero_charTwo {V : Type*} [AddCommGroup V]
    [Module K V] {Q : QuadraticForm K V} {e f e' f' : V}
    (he : Q e = 0) (hf : Q f = 0) (hef : polar Q e f = 1)
    (he' : Q e' = 0) (hf' : Q f' = 0) (he'f' : polar Q e' f' = 1)
    (hee' : polar Q e e' ≠ 0) :
    ∃ g : orthogonalGroup Q, (g : V ≃ₗ[K] V) e = e' ∧ (g : V ≃ₗ[K] V) f = f' := by
  have hQu : Q (e + e') = polar Q e e' := by
    rw [QuadraticMap.map_add Q, he, he', add_zero, zero_add]
  let _ : Invertible (Q (e + e')) := invertibleOfNonzero (hQu ▸ hee')
  let g₁ : orthogonalGroup Q := reflectionOrthogonal Q (e + e')
  have hg₁e' : (g₁ : V ≃ₗ[K] V) e = e' := by
    dsimp [g₁]
    rw [coe_reflectionOrthogonal, reflection_apply_eq_sub_div, hQu, polar_add_left,
      polar_self_charTwo, polar_comm Q e' e, zero_add, div_self hee', one_smul, smul_charTwo_sub K,
      ← add_assoc, smul_charTwo_add_self K, zero_add]
  let f₁ : V := (g₁ : V ≃ₗ[K] V) f
  have hf₁ : Q f₁ = 0 := by rw [map_app_of_mem_orthogonalGroup g₁.2, hf]
  have he'f₁ : polar Q e' f₁ = 1 := by
    rw [← hg₁e', polar_apply_of_mem_orthogonalGroup g₁.2, hef]
  by_cases hff' : polar Q f₁ f' ≠ 0
  · have hQv : Q (f₁ + f') = polar Q f₁ f' := by
      rw [QuadraticMap.map_add Q, hf₁, hf', add_zero, zero_add]
    let _ : Invertible (Q (f₁ + f')) := invertibleOfNonzero (hQv ▸ hff')
    let g₂ : orthogonalGroup Q := reflectionOrthogonal Q (f₁ + f')
    have hg₂e' : (g₂ : V ≃ₗ[K] V) e' = e' := by
      have horth : polar Q (f₁ + f') e' = 0 := by
        rw [polar_add_left, polar_comm Q f₁ e', polar_comm Q f' e', he'f₁, he'f',
          CharTwo.add_self_eq_zero]
      dsimp [g₂]
      rw [coe_reflectionOrthogonal, reflection_apply_eq_sub_div, horth, zero_div, zero_smul,
        sub_zero]
    have hg₂f₁ : (g₂ : V ≃ₗ[K] V) f₁ = f' := by
      dsimp [g₂]
      rw [coe_reflectionOrthogonal, reflection_apply_eq_sub_div, hQv, polar_add_left,
        polar_self_charTwo, polar_comm Q f' f₁, zero_add, div_self hff', one_smul,
        smul_charTwo_sub K, ← add_assoc, smul_charTwo_add_self K, zero_add]
    refine ⟨g₂ * g₁, ?_, ?_⟩
    · change (g₂ : V ≃ₗ[K] V) ((g₁ : V ≃ₗ[K] V) e) = e'; rw [hg₁e', hg₂e']
    · exact hg₂f₁
  · push Not at hff'
    let w : V := f₁ + f'
    have hw : Q w = 0 := by rw [QuadraticMap.map_add Q, hf₁, hf', hff', add_zero, add_zero]
    have he'w : polar Q e' w = 0 := by
      rw [polar_add_right, he'f₁, he'f', CharTwo.add_self_eq_zero]
    have hf₁w : polar Q f₁ w = 0 := by
      rw [polar_add_right, polar_self_charTwo, hff', add_zero]
    let g₂ : orthogonalGroup Q :=
      ⟨transvection Q he' he'w, transvection_mem_orthogonalGroup he' he'w⟩
    refine ⟨g₂ * g₁, ?_, ?_⟩
    · change transvection Q he' he'w ((g₁ : V ≃ₗ[K] V) e) = e'
      rw [hg₁e', transvection_apply_self]
    · change transvection Q he' he'w f₁ = f'
      rw [transvection_apply, polar_comm Q f₁ e', he'f₁, hf₁w, hw, zero_mul, one_smul, zero_smul,
        sub_zero, sub_zero]
      change f₁ + (f₁ + f') = f'
      rw [← add_assoc, smul_charTwo_add_self K, zero_add]

/-- Over any field $K$ of characteristic $2$ (including $\mathbb{F}_2$) and any $K$-quadratic
module $(V, Q)$ (arbitrary dimension, possibly degenerate or defective), $\mathrm{O}(Q)$ acts
transitively on hyperbolic pairs. -/
theorem exists_orthogonalGroup_map_hyperbolic_pair_charTwo {V : Type*} [AddCommGroup V]
    [Module K V] {Q : QuadraticForm K V} {e f e' f' : V}
    (he : Q e = 0) (hf : Q f = 0) (hef : polar Q e f = 1)
    (he' : Q e' = 0) (hf' : Q f' = 0) (he'f' : polar Q e' f' = 1) :
    ∃ g : orthogonalGroup Q, (g : V ≃ₗ[K] V) e = e' ∧ (g : V ≃ₗ[K] V) f = f' := by
  by_cases hee' : polar Q e e' ≠ 0
  · exact map_hyperbolic_pair_of_polar_ne_zero_charTwo he hf hef he' hf' he'f' hee'
  push Not at hee'
  by_cases hfe' : polar Q f e' ≠ 0
  · obtain ⟨s, hse, hsf⟩ := swap_hyperbolic_pair_charTwo he hf hef
    obtain ⟨g, hgf, hge⟩ := map_hyperbolic_pair_of_polar_ne_zero_charTwo
      hf he (polar_comm Q e f ▸ hef) he' hf' he'f' hfe'
    exact ⟨g * s, by change (g : V ≃ₗ[K] V) ((s : V ≃ₗ[K] V) e) = e'; rw [hse, hgf],
      by change (g : V ≃ₗ[K] V) ((s : V ≃ₗ[K] V) f) = f'; rw [hsf, hge]⟩
  push Not at hfe'
  by_cases hef'_ne : polar Q e f' ≠ 0
  · obtain ⟨g, hge, hgf⟩ := map_hyperbolic_pair_of_polar_ne_zero_charTwo
      he hf hef hf' he' (polar_comm Q e' f' ▸ he'f') hef'_ne
    obtain ⟨s, hsf', hse'⟩ := swap_hyperbolic_pair_charTwo hf' he' (polar_comm Q e' f' ▸ he'f')
    exact ⟨s * g, by change (s : V ≃ₗ[K] V) ((g : V ≃ₗ[K] V) e) = e'; rw [hge, hsf'],
      by change (s : V ≃ₗ[K] V) ((g : V ≃ₗ[K] V) f) = f'; rw [hgf, hse']⟩
  push Not at hef'_ne
  by_cases hff' : polar Q f f' ≠ 0
  · obtain ⟨s₁, hs₁e, hs₁f⟩ := swap_hyperbolic_pair_charTwo he hf hef
    obtain ⟨g, hgf, hge⟩ := map_hyperbolic_pair_of_polar_ne_zero_charTwo
      hf he (polar_comm Q e f ▸ hef) hf' he' (polar_comm Q e' f' ▸ he'f') hff'
    obtain ⟨s₂, hs₂f', hs₂e'⟩ := swap_hyperbolic_pair_charTwo hf' he' (polar_comm Q e' f' ▸ he'f')
    refine ⟨s₂ * (g * s₁), ?_, ?_⟩
    · change (s₂ : V ≃ₗ[K] V) ((g : V ≃ₗ[K] V) ((s₁ : V ≃ₗ[K] V) e)) = e'; rw [hs₁e, hgf, hs₂f']
    · change (s₂ : V ≃ₗ[K] V) ((g : V ≃ₗ[K] V) ((s₁ : V ≃ₗ[K] V) f)) = f'; rw [hs₁f, hge, hs₂e']
  push Not at hff'
  have he_mid : Q (e + f') = 0 := by
    rw [QuadraticMap.map_add Q, he, hf', hef'_ne, add_zero, add_zero]
  have hef_mid : polar Q (e + f') f = 1 := by
    rw [polar_add_left, hef, polar_comm Q f' f, hff', add_zero]
  have h1 : polar Q f (e + f') ≠ 0 := by rw [polar_comm Q f (e + f'), hef_mid]; exact one_ne_zero
  have h2 : polar Q (e + f') e' ≠ 0 := by
    rw [polar_add_left, hee', polar_comm Q f' e', he'f', zero_add]; exact one_ne_zero
  obtain ⟨s₁, hs₁e, hs₁f⟩ := swap_hyperbolic_pair_charTwo he hf hef
  obtain ⟨g₁, hg₁f, hg₁e⟩ := map_hyperbolic_pair_of_polar_ne_zero_charTwo
    hf he (polar_comm Q e f ▸ hef) he_mid hf hef_mid h1
  obtain ⟨g₂, hg₂e, hg₂f⟩ := map_hyperbolic_pair_of_polar_ne_zero_charTwo
    he_mid hf hef_mid he' hf' he'f' h2
  refine ⟨g₂ * (g₁ * s₁), ?_, ?_⟩
  · change (g₂ : V ≃ₗ[K] V) ((g₁ : V ≃ₗ[K] V) ((s₁ : V ≃ₗ[K] V) e)) = e'; rw [hs₁e, hg₁f, hg₂e]
  · change (g₂ : V ≃ₗ[K] V) ((g₁ : V ≃ₗ[K] V) ((s₁ : V ≃ₗ[K] V) f)) = f'; rw [hs₁f, hg₁e, hg₂f]

private lemma fst_eq_zero_of_fix_std_hyperbolic_pair {V₁ V₂ : Type*} [AddCommGroup V₁]
    [Module K V₁] [AddCommGroup V₂] [Module K V₂] {Q₁ : QuadraticForm K V₁}
    {Q₂ : QuadraticForm K V₂}
    (Ψ : ((binaryPlane K 0 0).prod Q₁).IsometryEquiv ((binaryPlane K 0 0).prod Q₂))
    (hΨe : Ψ (![1, 0], 0) = (![1, 0], 0)) (hΨf : Ψ (![0, 1], 0) = (![0, 1], 0))
    (v₁ : V₁) : (Ψ (0, v₁)).1 = 0 := by
  have h0 : (Ψ (0, v₁)).1 0 = 0 := by
    have hp := Ψ.polar_apply (0, v₁) (![0, 1], 0)
    rw [hΨf, polar_prod_apply, polar_prod_apply] at hp
    simpa [polar_binaryPlane_charTwo] using hp
  have h1 : (Ψ (0, v₁)).1 1 = 0 := by
    have hp := Ψ.polar_apply (0, v₁) (![1, 0], 0)
    rw [hΨe, polar_prod_apply, polar_prod_apply] at hp
    simpa [polar_binaryPlane_charTwo] using hp
  ext i; fin_cases i <;> simp [h0, h1]

/-- **Unconditional hyperbolic-plane cancellation in characteristic two**: over any field $K$ of
characteristic $2$ (including $\mathbb{F}_2$) and arbitrary $K$-modules $V_1, V_2$,
$[0, 0] \perp Q_1 \cong [0, 0] \perp Q_2 \implies Q_1 \cong Q_2$. -/
theorem nonempty_isometryEquiv_of_binaryPlane_zero_prod {V₁ V₂ : Type*} [AddCommGroup V₁]
    [Module K V₁] [AddCommGroup V₂] [Module K V₂] {Q₁ : QuadraticForm K V₁}
    {Q₂ : QuadraticForm K V₂}
    (h : Nonempty (((binaryPlane K 0 0).prod Q₁).IsometryEquiv ((binaryPlane K 0 0).prod Q₂))) :
    Nonempty (Q₁.IsometryEquiv Q₂) := by
  obtain ⟨Φ⟩ := h
  set Q := (binaryPlane K 0 0).prod Q₂
  let e₀ : (Fin 2 → K) × V₁ := (![1, 0], 0)
  let f₀ : (Fin 2 → K) × V₁ := (![0, 1], 0)
  let e' : (Fin 2 → K) × V₂ := (![1, 0], 0)
  let f' : (Fin 2 → K) × V₂ := (![0, 1], 0)
  have he₀ : ((binaryPlane K 0 0).prod Q₁) e₀ = 0 := by simp [e₀]
  have hf₀ : ((binaryPlane K 0 0).prod Q₁) f₀ = 0 := by simp [f₀]
  have hef₀ : polar ((binaryPlane K 0 0).prod Q₁) e₀ f₀ = 1 := by
    simp [polar_binaryPlane_charTwo, e₀, f₀]
  have he' : Q e' = 0 := by simp [Q, e']
  have hf' : Q f' = 0 := by simp [Q, f']
  have he'f' : polar Q e' f' = 1 := by simp [Q, polar_binaryPlane_charTwo, e', f']
  obtain ⟨g, hge, hgf⟩ := exists_orthogonalGroup_map_hyperbolic_pair_charTwo
    (Q := Q) (e := Φ e₀) (f := Φ f₀) (e' := e') (f' := f')
    ((Φ.map_app e₀).trans he₀) ((Φ.map_app f₀).trans hf₀) ((Φ.polar_apply e₀ f₀).trans hef₀)
    he' hf' he'f'
  let Ψ := Φ.trans (orthogonalGroupEquivIsometryEquiv Q g)
  have hΨe : Ψ e₀ = e' := by simpa [Ψ] using hge
  have hΨf : Ψ f₀ = f' := by simpa [Ψ] using hgf
  have hΨsymm_e : Ψ.symm e' = e₀ := by rw [← hΨe]; exact Ψ.symm_apply_apply e₀
  have hΨsymm_f : Ψ.symm f' = f₀ := by rw [← hΨf]; exact Ψ.symm_apply_apply f₀
  have hfst₁ : ∀ v₁, Ψ (0, v₁) = (0, (Ψ (0, v₁)).2) := fun v₁ ↦
    Prod.ext (fst_eq_zero_of_fix_std_hyperbolic_pair Ψ hΨe hΨf v₁) rfl
  have hfst₂ : ∀ v₂, Ψ.symm (0, v₂) = (0, (Ψ.symm (0, v₂)).2) := fun v₂ ↦
    Prod.ext (fst_eq_zero_of_fix_std_hyperbolic_pair Ψ.symm hΨsymm_e hΨsymm_f v₂) rfl
  exact ⟨{
    toFun := fun v₁ ↦ (Ψ (0, v₁)).2
    invFun := fun v₂ ↦ (Ψ.symm (0, v₂)).2
    map_add' := fun u v ↦ by
      have hadd : ((0 : Fin 2 → K), u + v) = (0, u) + (0, v) := by simp
      rw [hadd, map_add, Prod.snd_add]
    map_smul' := fun r v ↦ by
      have hsmul : ((0 : Fin 2 → K), r • v) = r • ((0 : Fin 2 → K), v) := by simp
      rw [hsmul, map_smul, Prod.smul_snd, RingHom.id_apply]
    left_inv := fun v₁ ↦ by
      have h1 := congrArg Prod.snd (Ψ.symm_apply_apply (0, v₁))
      rwa [hfst₁ v₁] at h1
    right_inv := fun v₂ ↦ by
      have h1 := congrArg Prod.snd (Ψ.apply_symm_apply (0, v₂))
      rwa [hfst₂ v₂] at h1
    map_app' := fun v₁ ↦ by
      have h1 := Ψ.map_app (0, v₁)
      rw [hfst₁ v₁] at h1
      simpa [Q] using h1
  }⟩

/-- **$m$-fold hyperbolic cancellation in characteristic two**:
$(m \times [0, 0]) \perp Q_1 \cong (m \times [0, 0]) \perp Q_2 \implies Q_1 \cong Q_2$. -/
theorem nonempty_isometryEquiv_of_hyperbolicSum_prod {V₁ V₂ : Type*} [AddCommGroup V₁]
    [Module K V₁] [AddCommGroup V₂] [Module K V₂] {Q₁ : QuadraticForm K V₁}
    {Q₂ : QuadraticForm K V₂} (m : ℕ)
    (h : Nonempty (((binaryPlaneSum K (0 : Fin m → K) 0).prod Q₁).IsometryEquiv
      ((binaryPlaneSum K (0 : Fin m → K) 0).prod Q₂))) :
    Nonempty (Q₁.IsometryEquiv Q₂) := by
  induction m with
  | zero =>
    obtain ⟨Φ⟩ := h
    let u₁ := IsometryEquiv.uniqueProd (binaryPlaneSum K (0 : Fin 0 → K) 0) Q₁
    let u₂ := IsometryEquiv.uniqueProd (binaryPlaneSum K (0 : Fin 0 → K) 0) Q₂
    exact ⟨u₁.symm.trans (Φ.trans u₂)⟩
  | succ k ih =>
    obtain ⟨Φ⟩ := h
    let cEquiv : ((binaryPlane K 0 0).prod (binaryPlaneSum K (0 : Fin k → K) 0)).IsometryEquiv
        (binaryPlaneSum K (0 : Fin (k + 1) → K) 0) :=
      IsometryEquiv.consPi fun _ : Fin (k + 1) ↦ binaryPlane K 0 0
    let step₁ := (IsometryEquiv.prodAssoc (binaryPlane K 0 0)
      (binaryPlaneSum K (0 : Fin k → K) 0) Q₁).symm.trans
      (cEquiv.prod (IsometryEquiv.refl Q₁))
    let step₂ := (cEquiv.symm.prod (IsometryEquiv.refl Q₂)).trans
      (IsometryEquiv.prodAssoc (binaryPlane K 0 0) (binaryPlaneSum K (0 : Fin k → K) 0) Q₂)
    exact ih (nonempty_isometryEquiv_of_binaryPlane_zero_prod ⟨step₁.trans (Φ.trans step₂)⟩)

end HyperbolicCancellation

/-! ### 4. Quadratic signature and Hoffmann--Laghribi decomposition -/

section HoffmannLaghribi

private lemma map_sum_orthogonal {R M P ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup P] [Module R P] (Q : QuadraticMap R M P) (s : Finset ι) (f : ι → M)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → polar Q (f i) (f j) = 0) :
    Q (∑ i ∈ s, f i) = ∑ i ∈ s, Q (f i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, QuadraticMap.map_add Q,
      ih fun i hi j hj hij ↦
        horth i (Finset.mem_cons_of_mem hi) j (Finset.mem_cons_of_mem hj) hij]
    have hp : polar Q (f a) (∑ i ∈ s, f i) = 0 := by
      rw [← polarBilin_apply_apply, map_sum]
      exact Finset.sum_eq_zero fun i hi ↦ horth a (Finset.mem_cons_self a s) i
        (Finset.mem_cons_of_mem hi) fun h ↦ ha (h ▸ hi)
    rw [hp, add_zero]

private lemma zero_hyperbolicSum_isotropic {K W : Type*} [CommSemiring K] [AddCommGroup W]
    [Module K W] {k : ℕ} (Q : QuadraticForm K W) :
    ((binaryPlaneSum K (0 : Fin (k + 1) → K) 0).prod Q) (Pi.single 0 ![1, 0], 0) = 0 := by
  rw [QuadraticMap.prod_apply, map_zero, add_zero, binaryPlaneSum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : i = 0
  · subst hi; simp
  · simp [Pi.single_eq_of_ne hi]

variable {K : Type*} [Field K] [CharP K 2]

private noncomputable def finSumFinTwoEquiv (r : ℕ) :
    (Fin r → Fin 2 → K) ≃ₗ[K] (Fin r ⊕ Fin r → K) where
  toFun x := Sum.elim (fun i ↦ x i 0) (fun i ↦ x i 1)
  invFun y i := ![y (Sum.inl i), y (Sum.inr i)]
  map_add' x y := by ext (i | i) <;> simp
  map_smul' c x := by ext (i | i) <;> simp
  left_inv x := by ext i j; fin_cases j <;> simp
  right_inv y := by ext (i | i) <;> simp

/-- **Quadratic signature in characteristic two**: every finite-dimensional quadratic space $(V, Q)$
over a field $K$ of characteristic $2$ is isometric to an orthogonal sum of binary planes and a
diagonal totally singular form $[a_1, b_1] \perp \cdots \perp [a_r, b_r] \perp
\langle c_1, \dots, c_s \rangle$. -/
theorem exists_isometryEquiv_binaryPlaneSum_prod_weightedSumSquares {V : Type*} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (Q : QuadraticForm K V) :
    ∃ (r s : ℕ) (a b : Fin r → K) (c : Fin s → K),
      Nonempty (Q.IsometryEquiv
        ((binaryPlaneSum K a b).prod (QuadraticMap.weightedSumSquares K c))) := by
  let Rpol := Q.polarBilin.ker
  obtain ⟨W, hW⟩ := Rpol.exists_isCompl
  have hsplit : Nonempty (((Q.restrict W).prod (Q.restrict Rpol)).IsometryEquiv Q) := by
    refine ⟨{
      toLinearEquiv := W.prodEquivOfIsCompl Rpol hW.symm
      map_app' := fun p ↦ ?_
    }⟩
    change Q ((p.1 : V) + p.2) = Q p.1 + Q p.2
    have hz : polar Q p.1 p.2 = 0 := by
      rw [polar_comm, ← polarBilin_apply_apply]
      exact LinearMap.congr_fun p.2.2 p.1
    rw [QuadraticMap.map_add Q, hz, add_zero]
  have hAltW : (Q.restrict W).polarBilin.IsAlt := fun w ↦ by
    rw [polarBilin_apply_apply, polar_self_charTwo]
  have hNondegW : (Q.restrict W).polarBilin.Nondegenerate := by
    rw [polarBilin_restrict]
    exact LinearMap.BilinForm.IsRefl.nondegenerate_restrict_of_isCompl_ker
      Q.isSymm_polarBilin.isRefl hW.symm
  obtain ⟨r, eb, heb⟩ := LinearMap.BilinForm.IsAlt.exists_basis_toMatrix_eq_J hAltW hNondegW
  have heb_apply : ∀ u v, polar (Q.restrict W) (eb u) (eb v) = Matrix.J (Fin r) K u v :=
    fun u v ↦ by
      calc polar (Q.restrict W) (eb u) (eb v)
        _ = (Q.restrict W).polarBilin (eb u) (eb v) := (polarBilin_apply_apply _ _ _).symm
        _ = LinearMap.BilinForm.toMatrix eb (Q.restrict W).polarBilin u v :=
          (LinearMap.BilinForm.toMatrix_apply _ _ _ _).symm
        _ = Matrix.J (Fin r) K u v := by rw [heb]
  have hJ_ll : ∀ i j, Matrix.J (Fin r) K (Sum.inl i) (Sum.inl j) = 0 := fun _ _ ↦ rfl
  have hJ_rr : ∀ i j, Matrix.J (Fin r) K (Sum.inr i) (Sum.inr j) = 0 := fun _ _ ↦ rfl
  have hJ_lr_ne : ∀ {i j}, i ≠ j → Matrix.J (Fin r) K (Sum.inl i) (Sum.inr j) = 0 :=
    fun hne ↦ by simp [Matrix.J, hne]
  have hJ_rl_ne : ∀ {i j}, i ≠ j → Matrix.J (Fin r) K (Sum.inr i) (Sum.inl j) = 0 :=
    fun hne ↦ by simp [Matrix.J, hne]
  have hJ_lr_eq : ∀ i, Matrix.J (Fin r) K (Sum.inl i) (Sum.inr i) = 1 :=
    fun i ↦ by simp [Matrix.J, CharTwo.neg_one_eq_one]
  let a : Fin r → K := fun i ↦ Q (eb (Sum.inl i))
  let b : Fin r → K := fun i ↦ Q (eb (Sum.inr i))
  have hW_iso : Nonempty ((binaryPlaneSum K a b).IsometryEquiv (Q.restrict W)) := by
    refine ⟨{
      toLinearEquiv := (finSumFinTwoEquiv (K := K) r).trans eb.equivFun.symm
      map_app' := fun x ↦ ?_
    }⟩
    let planeVec : Fin r → W := fun i ↦ x i 0 • eb (Sum.inl i) + x i 1 • eb (Sum.inr i)
    have hrepr : eb.equivFun.symm (finSumFinTwoEquiv r x) = ∑ i, planeVec i := by
      rw [Module.Basis.equivFun_symm_apply, Fintype.sum_sum_type]
      dsimp [finSumFinTwoEquiv, planeVec]
      rw [Finset.sum_add_distrib]
    change (Q.restrict W) (eb.equivFun.symm (finSumFinTwoEquiv r x)) = binaryPlaneSum K a b x
    rw [hrepr, map_sum_orthogonal (Q.restrict W) Finset.univ planeVec fun i _ j _ hne ↦ by
      simp only [planeVec, polar_add_left, polar_add_right, polar_smul_left, polar_smul_right,
        heb_apply, hJ_ll, hJ_rr, hJ_lr_ne hne, hJ_rl_ne hne, smul_zero, add_zero],
      binaryPlaneSum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [planeVec, QuadraticMap.map_add (Q.restrict W), QuadraticMap.map_smul,
      polar_smul_left, polar_smul_right, heb_apply, hJ_lr_eq, restrict_apply, a, b, smul_eq_mul,
      mul_one, pow_two]
    ring
  let s := Module.finrank K Rpol
  let cb : Module.Basis (Fin s) K Rpol := Module.finBasis K Rpol
  let c : Fin s → K := fun j ↦ Q (cb j)
  have hR_iso :
      Nonempty ((QuadraticMap.weightedSumSquares K c).IsometryEquiv (Q.restrict Rpol)) := by
    refine ⟨{
      toLinearEquiv := cb.equivFun.symm
      map_app' := fun y ↦ ?_
    }⟩
    change (Q.restrict Rpol) (cb.equivFun.symm y) = QuadraticMap.weightedSumSquares K c y
    rw [Module.Basis.equivFun_symm_apply,
      map_sum_orthogonal (Q.restrict Rpol) Finset.univ (fun j ↦ y j • cb j) fun i _ j _ _ ↦ by
        change polar Q (y i • (cb i : V)) (y j • (cb j : V)) = 0
        rw [← polarBilin_apply_apply]
        exact LinearMap.congr_fun (Submodule.smul_mem _ _ (cb i).2) _,
      weightedSumSquares_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [QuadraticMap.map_smul, c, smul_eq_mul, mul_comm]
  obtain ⟨eSplit⟩ := hsplit
  obtain ⟨eW⟩ := hW_iso
  obtain ⟨eR⟩ := hR_iso
  exact ⟨r, s, a, b, c, ⟨eSplit.symm.trans (eW.symm.prod eR.symm)⟩⟩

/-- When $Q_1$ has nondegenerate polar bilinear form and $Q_2$ has trivial quadratic radical, their
orthogonal product $Q_1 \perp Q_2$ has trivial quadratic radical in arbitrary characteristic. -/
theorem radical_prod_eq_bot_of_polarBilin_nondegenerate {R M₁ M₂ : Type*} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    {Q₁ : QuadraticForm R M₁} {Q₂ : QuadraticForm R M₂}
    (hQ₁ : Q₁.polarBilin.Nondegenerate) (hQ₂ : Q₂.radical = ⊥) :
    (Q₁.prod Q₂).radical = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro ⟨x, y⟩ hxy
  have hker := (Q₁.prod Q₂).radical_le_ker_polarBilin hxy
  have hx0 : x = 0 := hQ₁.1 x fun u ↦ by
    simpa [polarBilin_apply_apply, polar_prod_apply] using LinearMap.congr_fun hker (u, 0)
  subst hx0
  have hy_rad : y ∈ Q₂.radical := by
    rw [mem_radical_iff'] at hxy ⊢
    exact ⟨by simpa using hxy.1, fun v ↦ by simpa using hxy.2 (0, v)⟩
  rw [hQ₂, Submodule.mem_bot] at hy_rad
  simp [hy_rad]

private noncomputable def hyperbolicPairSplitEquiv {V : Type*} [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} {e f : V} (he : Q e = 0) (hf : Q f = 0) (hef : polar Q e f = 1) :
    ((binaryPlane K 0 0).prod (Q.restrict
      (LinearMap.BilinForm.orthogonal Q.polarBilin (Submodule.span K {e, f})))).IsometryEquiv
        Q := by
  let Z := LinearMap.BilinForm.orthogonal Q.polarBilin (Submodule.span K {e, f})
  have hmemZ : ∀ z ∈ Z, polar Q e z = 0 ∧ polar Q f z = 0 := fun z hz ↦
    ⟨hz e (Submodule.subset_span (by simp)), hz f (Submodule.subset_span (by simp))⟩
  have hprojZ : ∀ v : V, v - polar Q v f • e - polar Q v e • f ∈ Z := fun v u hu ↦ by
    rw [Submodule.mem_span_pair] at hu
    obtain ⟨c, d, rfl⟩ := hu
    simp only [polarBilin_apply_apply, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, polar_sub_right, polar_smul_right, polar_self_charTwo, hef,
      polar_comm Q f e, polar_comm Q e v, polar_comm Q f v, smul_eq_mul]
    ring
  exact {
    toFun := fun p ↦ p.1 0 • e + p.1 1 • f + p.2
    invFun := fun v ↦
      (![polar Q v f, polar Q v e], ⟨v - polar Q v f • e - polar Q v e • f, hprojZ v⟩)
    map_add' := fun p q ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Submodule.coe_add]; abel
    map_smul' := fun r p ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_smul,
        Submodule.coe_smul, RingHom.id_apply, smul_add]
    left_inv := fun p ↦ by
      obtain ⟨hez, hfz⟩ := hmemZ p.2 p.2.2
      have hpf : polar Q (p.1 0 • e + p.1 1 • f + (p.2 : V)) f = p.1 0 := by
        rw [polar_add_left, polar_add_left, polar_smul_left, polar_smul_left, hef,
          polar_self_charTwo, polar_comm Q _ f, hfz, smul_eq_mul, smul_eq_mul, mul_one, mul_zero,
          add_zero, add_zero]
      have hpe : polar Q (p.1 0 • e + p.1 1 • f + (p.2 : V)) e = p.1 1 := by
        rw [polar_add_left, polar_add_left, polar_smul_left, polar_smul_left, polar_comm Q f e,
          hef, polar_self_charTwo, polar_comm Q _ e, hez, smul_eq_mul, smul_eq_mul, mul_zero,
          mul_one, zero_add, add_zero]
      refine Prod.ext ?_ (Subtype.ext ?_)
      · ext i; fin_cases i <;> simp [hpf, hpe]
      · simp only [hpf, hpe]; abel
    right_inv := fun v ↦ by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; abel
    map_app' := fun p ↦ by
      obtain ⟨hez, hfz⟩ := hmemZ p.2 p.2.2
      have horth : polar Q (p.1 0 • e + p.1 1 • f) p.2 = 0 := by
        rw [polar_add_left, polar_smul_left, polar_smul_left, hez, hfz]
        simp only [smul_zero, add_zero]
      rw [QuadraticMap.map_add Q (p.1 0 • e + p.1 1 • f) p.2, horth, add_zero,
        QuadraticMap.map_add Q, QuadraticMap.map_smul, QuadraticMap.map_smul, polar_smul_left,
        polar_smul_right, he, hf, hef]
      simp [QuadraticMap.prod_apply, smul_eq_mul]
  }

private lemma exists_hyperbolicSum_prod_anisotropic_of_radical_eq_bot :
    ∀ n : ℕ, ∀ {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (Q : QuadraticForm K V), Module.finrank K V = n → Q.radical = ⊥ →
      ∃ (m r_an s_an : ℕ) (a_an b_an : Fin r_an → K) (c_an : Fin s_an → K),
        ((binaryPlaneSum K a_an b_an).prod (QuadraticMap.weightedSumSquares K c_an)).Anisotropic ∧
          Nonempty (Q.IsometryEquiv ((binaryPlaneSum K (0 : Fin m → K) 0).prod
            ((binaryPlaneSum K a_an b_an).prod (QuadraticMap.weightedSumSquares K c_an)))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ Q hn hrad
  by_cases han : Q.Anisotropic
  · obtain ⟨r_an, s_an, a_an, b_an, c_an, ⟨eSig⟩⟩ :=
      exists_isometryEquiv_binaryPlaneSum_prod_weightedSumSquares Q
    have hanSig :
        ((binaryPlaneSum K a_an b_an).prod (QuadraticMap.weightedSumSquares K c_an)).Anisotropic :=
      fun x hx ↦ eSig.symm.injective.eq_iff.mp
        (by simpa using han (eSig.symm x) ((eSig.symm.map_app x).trans hx))
    exact ⟨0, r_an, s_an, a_an, b_an, c_an, hanSig,
      ⟨eSig.trans (IsometryEquiv.uniqueProd (binaryPlaneSum K (0 : Fin 0 → K) 0) _).symm⟩⟩
  · have hex : ∃ e : V, e ≠ 0 ∧ Q e = 0 := by
      by_contra! hall
      exact han fun x hx ↦ by_contra fun hx0 ↦ hall x hx0 hx
    obtain ⟨e, he0, heQ⟩ := hex
    have he_pol : Q.polarBilin e ≠ 0 := fun hpol ↦ he0 <| by
      have hmem : e ∈ Q.radical := ⟨heQ, hpol⟩
      rwa [hrad, Submodule.mem_bot] at hmem
    obtain ⟨w₀, hw₀⟩ : ∃ w₀ : V, polar Q e w₀ ≠ 0 := by
      by_contra! hall
      exact he_pol (LinearMap.ext hall)
    let w : V := (polar Q e w₀)⁻¹ • w₀
    have hew : polar Q e w = 1 := by
      rw [polar_smul_right, smul_eq_mul, inv_mul_cancel₀ hw₀]
    let f : V := w + Q w • e
    have hef : polar Q e f = 1 := by
      rw [polar_add_right, hew, polar_smul_right, polar_self_charTwo, smul_zero, add_zero]
    have hfQ : Q f = 0 := by
      change Q (w + Q w • e) = 0
      rw [QuadraticMap.map_add Q, QuadraticMap.map_smul Q (Q w) e, heQ, smul_zero, add_zero,
        polar_smul_right, polar_comm Q w e, hew, smul_eq_mul, mul_one,
        CharTwo.add_self_eq_zero]
    let Z := LinearMap.BilinForm.orthogonal Q.polarBilin (Submodule.span K {e, f})
    let eSplit := hyperbolicPairSplitEquiv heQ hfQ hef
    have hZ_fin : Module.finrank K Z + 2 = n := by
      have hlin : Module.finrank K ((Fin 2 → K) × Z) = Module.finrank K V :=
        eSplit.toLinearEquiv.finrank_eq
      rw [Module.finrank_prod, Module.finrank_fin_fun, hn] at hlin
      omega
    have hZ_rad : (Q.restrict Z).radical = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro z hz
      have hzQ : Q z = 0 := hz.1
      have hz_pol : Q.polarBilin z = 0 := LinearMap.ext fun v ↦ by
        let p := eSplit.symm v
        have hv : v = p.1 0 • e + p.1 1 • f + (p.2 : V) := (eSplit.apply_symm_apply v).symm
        have hez : polar Q e z = 0 := z.2 e (Submodule.subset_span (by simp))
        have hfz : polar Q f z = 0 := z.2 f (Submodule.subset_span (by simp))
        have hzz' : polar Q z p.2 = 0 := by
          have h := LinearMap.congr_fun hz.2 p.2
          simpa [polarBilin_restrict, LinearMap.domRestrict₁₂_apply, polarBilin_apply_apply] using h
        rw [LinearMap.zero_apply, polarBilin_apply_apply, hv, polar_add_right, polar_add_right,
          polar_smul_right, polar_smul_right, polar_comm Q z e, polar_comm Q z f, hez, hfz, hzz']
        simp only [smul_zero, add_zero]
      have hmem : (z : V) ∈ Q.radical := ⟨hzQ, hz_pol⟩
      rw [hrad, Submodule.mem_bot] at hmem
      exact Subtype.ext hmem
    obtain ⟨m', r_an, s_an, a_an, b_an, c_an, hanSig, ⟨eIH⟩⟩ :=
      ih (Module.finrank K Z) (by omega) (Q.restrict Z) rfl hZ_rad
    let Q_an := (binaryPlaneSum K a_an b_an).prod (QuadraticMap.weightedSumSquares K c_an)
    let cEquiv : ((binaryPlane K 0 0).prod (binaryPlaneSum K (0 : Fin m' → K) 0)).IsometryEquiv
        (binaryPlaneSum K (0 : Fin (m' + 1) → K) 0) :=
      IsometryEquiv.consPi fun _ : Fin (m' + 1) ↦ binaryPlane K 0 0
    let step := eSplit.symm.trans (((IsometryEquiv.refl (binaryPlane K 0 0)).prod eIH).trans
      ((IsometryEquiv.prodAssoc (binaryPlane K 0 0)
        (binaryPlaneSum K (0 : Fin m' → K) 0) Q_an).symm.trans
        (cEquiv.prod (IsometryEquiv.refl Q_an))))
    exact ⟨m' + 1, r_an, s_an, a_an, b_an, c_an, hanSig, ⟨step⟩⟩

private lemma hyperbolicSum_prod_anisotropic_uniqueness :
    ∀ (m₁ m₂ : ℕ) {W₁ W₂ : Type*} [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₂] [Module K W₂]
      {Q₁ : QuadraticForm K W₁} {Q₂ : QuadraticForm K W₂},
      Q₁.Anisotropic → Q₂.Anisotropic →
      Nonempty (((binaryPlaneSum K (0 : Fin m₁ → K) 0).prod Q₁).IsometryEquiv
        ((binaryPlaneSum K (0 : Fin m₂ → K) 0).prod Q₂)) →
      m₁ = m₂ ∧ Nonempty (Q₁.IsometryEquiv Q₂) := by
  intro m₁
  induction m₁ with
  | zero =>
    intro m₂ W₁ W₂ _ _ _ _ Q₁ Q₂ hQ₁ _ ⟨Φ⟩
    let u₁ := IsometryEquiv.uniqueProd (binaryPlaneSum K (0 : Fin 0 → K) 0) Q₁
    let Ψ := u₁.symm.trans Φ
    cases m₂ with
    | zero =>
      exact ⟨rfl, ⟨Ψ.trans (IsometryEquiv.uniqueProd (binaryPlaneSum K (0 : Fin 0 → K) 0) Q₂)⟩⟩
    | succ k =>
      exfalso
      let v : (Fin (k + 1) → Fin 2 → K) × W₂ := (Pi.single 0 ![1, 0], 0)
      have hv0 : v ≠ 0 := fun hv ↦ by
        have h := congrArg (fun p : (Fin (k + 1) → Fin 2 → K) × W₂ ↦ p.1 0 0) hv
        simp [v] at h
      have hsymmQ : Q₁ (Ψ.symm v) = 0 := (Ψ.symm.map_app v).trans (zero_hyperbolicSum_isotropic Q₂)
      exact hv0 (Ψ.symm.injective.eq_iff.mp (by simpa using hQ₁ (Ψ.symm v) hsymmQ))
  | succ k₁ ih =>
    intro m₂ W₁ W₂ _ _ _ _ Q₁ Q₂ hQ₁ hQ₂ ⟨Φ⟩
    cases m₂ with
    | zero =>
      exfalso
      let u₂ := IsometryEquiv.uniqueProd (binaryPlaneSum K (0 : Fin 0 → K) 0) Q₂
      let Ψ := Φ.trans u₂
      let v : (Fin (k₁ + 1) → Fin 2 → K) × W₁ := (Pi.single 0 ![1, 0], 0)
      have hv0 : v ≠ 0 := fun hv ↦ by
        have h := congrArg (fun p : (Fin (k₁ + 1) → Fin 2 → K) × W₁ ↦ p.1 0 0) hv
        simp [v] at h
      have hΨQ : Q₂ (Ψ v) = 0 := (Ψ.map_app v).trans (zero_hyperbolicSum_isotropic Q₁)
      exact hv0 (Ψ.injective.eq_iff.mp (by simpa using hQ₂ (Ψ v) hΨQ))
    | succ k₂ =>
      let c₁ : ((binaryPlane K 0 0).prod (binaryPlaneSum K (0 : Fin k₁ → K) 0)).IsometryEquiv
          (binaryPlaneSum K (0 : Fin (k₁ + 1) → K) 0) :=
        IsometryEquiv.consPi fun _ : Fin (k₁ + 1) ↦ binaryPlane K 0 0
      let c₂ : ((binaryPlane K 0 0).prod (binaryPlaneSum K (0 : Fin k₂ → K) 0)).IsometryEquiv
          (binaryPlaneSum K (0 : Fin (k₂ + 1) → K) 0) :=
        IsometryEquiv.consPi fun _ : Fin (k₂ + 1) ↦ binaryPlane K 0 0
      let s₁ := (IsometryEquiv.prodAssoc (binaryPlane K 0 0)
        (binaryPlaneSum K (0 : Fin k₁ → K) 0) Q₁).symm.trans (c₁.prod (IsometryEquiv.refl Q₁))
      let s₂ := (c₂.symm.prod (IsometryEquiv.refl Q₂)).trans
        (IsometryEquiv.prodAssoc (binaryPlane K 0 0) (binaryPlaneSum K (0 : Fin k₂ → K) 0) Q₂)
      have hcancel := nonempty_isometryEquiv_of_binaryPlane_zero_prod ⟨s₁.trans (Φ.trans s₂)⟩
      obtain ⟨hk, hQeq⟩ := ih k₂ hQ₁ hQ₂ hcancel
      exact ⟨hk ▸ rfl, hQeq⟩

/-- **Uniqueness of the Hoffmann--Laghribi decomposition**: in any two decompositions
$Q \cong ((m_i \times [0, 0]) \perp Q_{\mathrm{an}, i}) \perp 0_{D_i}$ ($i = 1, 2$) with
$Q_{\mathrm{an}, 1}$ and $Q_{\mathrm{an}, 2}$ anisotropic, the Witt indices coincide ($m_1 = m_2$),
the anisotropic kernels are isometric ($Q_{\mathrm{an}, 1} \cong Q_{\mathrm{an}, 2}$), and each
zero summand $D_i$ is linearly isomorphic to $\mathrm{rad}(Q)$ (hence $\dim_K D_1 =
\dim_K \mathrm{rad}(Q) = \dim_K D_2$). -/
theorem hoffmannLaghribi_uniqueness {V W₁ W₂ D₁ D₂ : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup W₁] [Module K W₁]
    [AddCommGroup W₂] [Module K W₂] [AddCommGroup D₁] [Module K D₁]
    [AddCommGroup D₂] [Module K D₂] {Q : QuadraticForm K V}
    {m₁ m₂ : ℕ} {Q_an1 : QuadraticForm K W₁} {Q_an2 : QuadraticForm K W₂}
    (han1 : Q_an1.Anisotropic) (han2 : Q_an2.Anisotropic)
    (h₁ : Nonempty (Q.IsometryEquiv
      (((binaryPlaneSum K (0 : Fin m₁ → K) 0).prod Q_an1).prod (0 : QuadraticForm K D₁))))
    (h₂ : Nonempty (Q.IsometryEquiv
      (((binaryPlaneSum K (0 : Fin m₂ → K) 0).prod Q_an2).prod (0 : QuadraticForm K D₂)))) :
    m₁ = m₂ ∧ Nonempty (Q_an1.IsometryEquiv Q_an2) ∧
      Nonempty (D₁ ≃ₗ[K] Q.radical) ∧ Nonempty (D₂ ≃ₗ[K] Q.radical) ∧
      Module.finrank K D₁ = Module.finrank K Q.radical ∧
      Module.finrank K D₁ = Module.finrank K D₂ := by
  let A₁ := (binaryPlaneSum K (0 : Fin m₁ → K) 0).prod Q_an1
  let A₂ := (binaryPlaneSum K (0 : Fin m₂ → K) 0).prod Q_an2
  have hrad₁ : A₁.radical = ⊥ :=
    radical_prod_eq_bot_of_polarBilin_nondegenerate
      (nondegenerate_polarBilin_binaryPlaneSum_charTwo 0 0) han1.radical_eq_bot
  have hrad₂ : A₂.radical = ⊥ :=
    radical_prod_eq_bot_of_polarBilin_nondegenerate
      (nondegenerate_polarBilin_binaryPlaneSum_charTwo 0 0) han2.radical_eq_bot
  obtain ⟨e₁⟩ := h₁
  obtain ⟨e₂⟩ := h₂
  have eq₁ : Q.Equivalent ((0 : QuadraticForm K D₁).prod A₁) :=
    ⟨e₁.trans (IsometryEquiv.prodComm A₁ (0 : QuadraticForm K D₁))⟩
  have eq₂ : Q.Equivalent ((0 : QuadraticForm K D₂).prod A₂) :=
    ⟨e₂.trans (IsometryEquiv.prodComm A₂ (0 : QuadraticForm K D₂))⟩
  have hD₁ := Q.nonempty_linearEquiv_radical_of_equivalent_zero_prod eq₁ hrad₁
  have hD₂ := Q.nonempty_linearEquiv_radical_of_equivalent_zero_prod eq₂ hrad₂
  have hfin₁ := (Q.finrank_radical_eq_of_equivalent_zero_prod A₁ hrad₁ eq₁).symm
  have hfin₁₂ := Q.finrank_zeroPart_eq_of_equivalent_zero_prod A₁ A₂ hrad₁ hrad₂ eq₁ eq₂
  have hA₁₂ : Nonempty (A₁.IsometryEquiv A₂) :=
    (Q.equivalent_lift_radical_of_equivalent_zero_prod eq₁ hrad₁).symm.trans
      (Q.equivalent_lift_radical_of_equivalent_zero_prod eq₂ hrad₂)
  obtain ⟨hm, hQan⟩ := hyperbolicSum_prod_anisotropic_uniqueness m₁ m₂ han1 han2 hA₁₂
  exact ⟨hm, hQan, hD₁, hD₂, hfin₁, hfin₁₂⟩

/-- **Existence of the Hoffmann--Laghribi decomposition**: every finite-dimensional quadratic space
$(V, Q)$ over a field $K$ of characteristic $2$ decomposes as
$Q \cong ((m \times [0, 0]) \perp (\widetilde{Q_r} \perp \widetilde{Q_s}))
\perp (d \times \langle 0 \rangle)$ with
$\widetilde{Q_r} = [a_1, b_1] \perp \cdots \perp [a_{r_{\mathrm{an}}}, b_{r_{\mathrm{an}}}]$,
$\widetilde{Q_s} = \langle c_1, \dots, c_{s_{\mathrm{an}}} \rangle$,
$\widetilde{Q_r} \perp \widetilde{Q_s}$ anisotropic, and $d = \dim_K \mathrm{rad}(Q)$. -/
theorem exists_hoffmannLaghribi_decomposition {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (Q : QuadraticForm K V) :
    ∃ (m d r_an s_an : ℕ) (a_an b_an : Fin r_an → K) (c_an : Fin s_an → K),
      d = Module.finrank K Q.radical ∧
      ((binaryPlaneSum K a_an b_an).prod (QuadraticMap.weightedSumSquares K c_an)).Anisotropic ∧
      Nonempty (Q.IsometryEquiv
        (((binaryPlaneSum K (0 : Fin m → K) 0).prod
          ((binaryPlaneSum K a_an b_an).prod (QuadraticMap.weightedSumSquares K c_an))).prod
          (0 : QuadraticForm K (Fin d → K)))) := by
  let d := Module.finrank K Q.radical
  let bRad : Module.Basis (Fin d) K Q.radical := Module.finBasis K Q.radical
  let eZero : (0 : QuadraticForm K Q.radical).IsometryEquiv (0 : QuadraticForm K (Fin d → K)) :=
    { toLinearEquiv := bRad.equivFun
      map_app' := fun _ ↦ rfl }
  let Q₀ := Q.lift Q.radical le_rfl
  obtain ⟨m, r_an, s_an, a_an, b_an, c_an, hanSig, ⟨eReg⟩⟩ :=
    exists_hyperbolicSum_prod_anisotropic_of_radical_eq_bot (Module.finrank K (V ⧸ Q.radical))
      Q₀ rfl Q.radical_lift_radical
  let eTot := (IsometryEquiv.prodRadicalLift Q).symm.trans
    ((IsometryEquiv.prodComm (0 : QuadraticForm K Q.radical) Q₀).trans (eReg.prod eZero))
  exact ⟨m, d, r_an, s_an, a_an, b_an, c_an, rfl, hanSig, ⟨eTot⟩⟩

end HoffmannLaghribi

section Invariants

/-- The **defect** $\dim_K \mathrm{rad}(Q)$ of a quadratic form $Q$ over a field $K$. -/
noncomputable def charTwoDefect {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) : ℕ :=
  Module.finrank K Q.radical

/-- Definitional unfolding of `QuadraticForm.charTwoDefect`. -/
theorem charTwoDefect_def {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) : charTwoDefect Q = Module.finrank K Q.radical := rfl

/-- Isometric quadratic spaces have equal defect. -/
theorem IsometryEquiv.charTwoDefect_eq {K V₁ V₂ : Type*} [Field K] [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}
    (e : Q₁.IsometryEquiv Q₂) : charTwoDefect Q₁ = charTwoDefect Q₂ :=
  QuadraticMap.Equivalent.rank_radical_eq ⟨e⟩

/-- Every anisotropic quadratic space has defect $0$. -/
theorem Anisotropic.charTwoDefect_eq_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} (hQ : Q.Anisotropic) : charTwoDefect Q = 0 := by
  rw [charTwoDefect_def, hQ.radical_eq_bot, finrank_bot]

variable {K V : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The **Witt index** $m \in \mathbb{N}$ of a finite-dimensional quadratic space $(V, Q)$ over a
field $K$ of characteristic $2$: the unique number of hyperbolic planes $[0, 0]$ in its
Hoffmann--Laghribi decomposition. -/
noncomputable def charTwoWittIndex (Q : QuadraticForm K V) : ℕ :=
  (exists_hoffmannLaghribi_decomposition Q).choose

/-- Defining specification of `QuadraticForm.charTwoWittIndex` and `QuadraticForm.charTwoDefect`
in the Hoffmann--Laghribi decomposition of `Q`. -/
theorem charTwoWittIndex_spec (Q : QuadraticForm K V) :
    ∃ (r_an s_an : ℕ) (a_an b_an : Fin r_an → K) (c_an : Fin s_an → K),
      ((binaryPlaneSum K a_an b_an).prod (QuadraticMap.weightedSumSquares K c_an)).Anisotropic ∧
      Nonempty (Q.IsometryEquiv
        (((binaryPlaneSum K (0 : Fin (charTwoWittIndex Q) → K) 0).prod
          ((binaryPlaneSum K a_an b_an).prod (QuadraticMap.weightedSumSquares K c_an))).prod
          (0 : QuadraticForm K (Fin (charTwoDefect Q) → K)))) := by
  obtain ⟨d, r_an, s_an, a_an, b_an, c_an, hd, han, hIso⟩ :=
    (exists_hoffmannLaghribi_decomposition Q).choose_spec
  rw [← charTwoDefect_def] at hd
  subst hd
  exact ⟨r_an, s_an, a_an, b_an, c_an, han, hIso⟩

/-- Any Hoffmann--Laghribi-type decomposition $Q \cong ((m \times [0, 0]) \perp Q_{\mathrm{an}})
\perp 0_D$ with $Q_{\mathrm{an}}$ anisotropic uniquely pins down `charTwoWittIndex Q = m` and
`charTwoDefect Q = finrank K D`. -/
theorem charTwoWittIndex_eq_of_isometryEquiv {W D : Type*} [AddCommGroup W] [Module K W]
    [AddCommGroup D] [Module K D] {Q : QuadraticForm K V} {m : ℕ} {Q_an : QuadraticForm K W}
    (han : Q_an.Anisotropic)
    (hIso : Nonempty (Q.IsometryEquiv
      (((binaryPlaneSum K (0 : Fin m → K) 0).prod Q_an).prod (0 : QuadraticForm K D)))) :
    charTwoWittIndex Q = m ∧ charTwoDefect Q = Module.finrank K D := by
  obtain ⟨r_an, s_an, a_an, b_an, c_an, han₀, hIso₀⟩ := charTwoWittIndex_spec Q
  obtain ⟨hm, -, -, -, -, -⟩ := hoffmannLaghribi_uniqueness han₀ han hIso₀ hIso
  obtain ⟨-, -, -, -, hd, -⟩ := hoffmannLaghribi_uniqueness han han₀ hIso hIso₀
  exact ⟨hm, hd.symm⟩

/-- Isometric finite-dimensional characteristic-$2$ quadratic spaces have equal Witt index. -/
theorem IsometryEquiv.charTwoWittIndex_eq {V₂ : Type*} [AddCommGroup V₂] [Module K V₂]
    [FiniteDimensional K V₂] {Q₁ : QuadraticForm K V} {Q₂ : QuadraticForm K V₂}
    (e : Q₁.IsometryEquiv Q₂) : charTwoWittIndex Q₁ = charTwoWittIndex Q₂ := by
  obtain ⟨r_an, s_an, a_an, b_an, c_an, han, ⟨e₂⟩⟩ := charTwoWittIndex_spec Q₂
  exact (charTwoWittIndex_eq_of_isometryEquiv han ⟨e.trans e₂⟩).1

/-- Every anisotropic finite-dimensional characteristic-$2$ quadratic space has Witt index $0$. -/
theorem Anisotropic.charTwoWittIndex_eq_zero {Q : QuadraticForm K V} (hQ : Q.Anisotropic) :
    charTwoWittIndex Q = 0 := by
  have hIso : Nonempty (Q.IsometryEquiv
      (((binaryPlaneSum K (0 : Fin 0 → K) 0).prod Q).prod (0 : QuadraticForm K (Fin 0 → K)))) := by
    let u₁ := IsometryEquiv.uniqueProd (binaryPlaneSum K (0 : Fin 0 → K) 0) Q
    let u₂ := (IsometryEquiv.prodComm ((binaryPlaneSum K (0 : Fin 0 → K) 0).prod Q)
      (0 : QuadraticForm K (Fin 0 → K))).trans
      (IsometryEquiv.uniqueProd (0 : QuadraticForm K (Fin 0 → K))
        ((binaryPlaneSum K (0 : Fin 0 → K) 0).prod Q))
    exact ⟨u₁.symm.trans u₂.symm⟩
  exact (charTwoWittIndex_eq_of_isometryEquiv hQ hIso).1

end Invariants

/-! ### 5. Concrete $\mathbb{F}_2$ benchmarks -/

section ZModTwoBenchmarks

/-- Over $\mathbb{F}_2$, the norm plane $[1, 1](x_0, x_1) = x_0^2 + x_0 x_1 + x_1^2$ is
anisotropic. -/
theorem anisotropic_binaryPlane_zmodTwo_one_one :
    (binaryPlane (ZMod 2) 1 1).Anisotropic := by
  have hcheck : ∀ a b : ZMod 2, 1 * a ^ 2 + a * b + 1 * b ^ 2 = 0 → a = 0 ∧ b = 0 := by decide
  intro x hx
  obtain ⟨h0, h1⟩ := hcheck (x 0) (x 1) (by simpa using hx)
  ext i; fin_cases i <;> simp [h0, h1]

@[simp]
theorem charTwoWittIndex_binaryPlane_zmodTwo_one_one :
    charTwoWittIndex (binaryPlane (ZMod 2) 1 1) = 0 :=
  Anisotropic.charTwoWittIndex_eq_zero anisotropic_binaryPlane_zmodTwo_one_one

@[simp]
theorem charTwoDefect_binaryPlane_zmodTwo_one_one :
    charTwoDefect (binaryPlane (ZMod 2) 1 1) = 0 :=
  Anisotropic.charTwoDefect_eq_zero anisotropic_binaryPlane_zmodTwo_one_one

/-- Over $\mathbb{F}_2$, the four-dimensional orthogonal sum $[1, 1] \perp [1, 1]$ of two
anisotropic planes splits completely into two hyperbolic planes, hence has Witt index $2$ and
defect $0$. -/
theorem charTwoWittIndex_binaryPlane_zmodTwo_one_one_prod :
    charTwoWittIndex ((binaryPlane (ZMod 2) 1 1).prod (binaryPlane (ZMod 2) 1 1)) = 2 ∧
      charTwoDefect ((binaryPlane (ZMod 2) 1 1).prod (binaryPlane (ZMod 2) 1 1)) = 0 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have e₁ : ((binaryPlane (ZMod 2) 1 1).prod (binaryPlane (ZMod 2) 1 1)).IsometryEquiv
      ((binaryPlane (ZMod 2) 0 1).prod (binaryPlane (ZMod 2) 1 0)) := by
    simpa [h11] using binaryPlaneProdAddEquiv (1 : ZMod 2) 1 1 1
  have e₀₁ : (binaryPlane (ZMod 2) 0 1).IsometryEquiv (binaryPlane (ZMod 2) 0 0) := by
    simpa using (binaryPlaneShiftEquiv (0 : ZMod 2) 0).symm
  have e₁₀ : (binaryPlane (ZMod 2) 1 0).IsometryEquiv (binaryPlane (ZMod 2) 0 0) :=
    (binaryPlaneSwapEquiv (1 : ZMod 2) 0).trans e₀₁
  let c₁ : ((binaryPlane (ZMod 2) 0 0).prod
      (binaryPlaneSum (ZMod 2) (0 : Fin 1 → ZMod 2) 0)).IsometryEquiv
      (binaryPlaneSum (ZMod 2) (0 : Fin 2 → ZMod 2) 0) :=
    IsometryEquiv.consPi fun _ : Fin 2 ↦ binaryPlane (ZMod 2) 0 0
  let c₀ : ((binaryPlane (ZMod 2) 0 0).prod
      (binaryPlaneSum (ZMod 2) (0 : Fin 0 → ZMod 2) 0)).IsometryEquiv
      (binaryPlaneSum (ZMod 2) (0 : Fin 1 → ZMod 2) 0) :=
    IsometryEquiv.consPi fun _ : Fin 1 ↦ binaryPlane (ZMod 2) 0 0
  let eSingle : (binaryPlane (ZMod 2) 0 0).IsometryEquiv
      (binaryPlaneSum (ZMod 2) (0 : Fin 1 → ZMod 2) 0) :=
    ((IsometryEquiv.prodComm (binaryPlane (ZMod 2) 0 0)
      (binaryPlaneSum (ZMod 2) (0 : Fin 0 → ZMod 2) 0)).trans
      (IsometryEquiv.uniqueProd (binaryPlaneSum (ZMod 2) (0 : Fin 0 → ZMod 2) 0)
        (binaryPlane (ZMod 2) 0 0))).symm.trans c₀
  let eTwo : ((binaryPlane (ZMod 2) 0 0).prod (binaryPlane (ZMod 2) 0 0)).IsometryEquiv
      (binaryPlaneSum (ZMod 2) (0 : Fin 2 → ZMod 2) 0) :=
    ((IsometryEquiv.refl (binaryPlane (ZMod 2) 0 0)).prod eSingle).trans c₁
  let Q_an0 : QuadraticForm (ZMod 2) (Fin 0 → ZMod 2) := 0
  have han0 : Q_an0.Anisotropic := fun x _ ↦ Subsingleton.elim x 0
  let dropRight := fun {M : Type} [AddCommGroup M] [Module (ZMod 2) M]
      (Q : QuadraticForm (ZMod 2) M) ↦
    (IsometryEquiv.prodComm Q (0 : QuadraticForm (ZMod 2) (Fin 0 → ZMod 2))).trans
      (IsometryEquiv.uniqueProd (0 : QuadraticForm (ZMod 2) (Fin 0 → ZMod 2)) Q)
  let eFull := (e₁.trans ((e₀₁.prod e₁₀).trans eTwo)).trans
    ((dropRight (binaryPlaneSum (ZMod 2) (0 : Fin 2 → ZMod 2) 0)).symm.trans
      (dropRight ((binaryPlaneSum (ZMod 2) (0 : Fin 2 → ZMod 2) 0).prod Q_an0)).symm)
  simpa using charTwoWittIndex_eq_of_isometryEquiv han0 ⟨eFull⟩

end ZModTwoBenchmarks

end QuadraticForm
