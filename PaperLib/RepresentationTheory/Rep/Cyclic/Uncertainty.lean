module

public import PaperLib.RepresentationTheory.Rep.Cyclic.Fourier
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Polynomial.Quotient
public import Mathlib.RingTheory.RootsOfUnity.Complex

import PaperLib.RingTheory.RootsOfUnity.VanishingSum
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Cyclic Fourier Uncertainty Principles, Hyperinvertibility, and Chebotarev's Theorem

Finite-group cyclic Fourier matrix analysis, support uncertainty principles, hyperinvertibility,
and Chebotarev's theorem on prime-order Fourier minors over general rings and fields:

1. **Hyperinvertible matrices and cyclic DFT**: `PaperLib.Matrix.IsHyperinvertible`,
   `PaperLib.ZMod.cyclicDftMatrix`, `PaperLib.ZMod.cyclicDftInv`, character orthogonality,
   Fourier inversion, and translation covariance.
2. **Polynomial-quotient bridge**: `PaperLib.Polynomial.monoidAlgebraCyclicEquivQuotient`,
   `PaperLib.Polynomial.cyclicEvalEquiv` (`PaperLib.Polynomial.cyclicEvalAlgEquiv`), bridging
   `PaperLib.MonoidAlgebra.cyclicFourierEquivPiOfPrimitiveRoot` and recovering
   `PaperLib.ZMod.cyclicDftInv`.
3. **Hyperinvertibility ↔ additive uncertainty**:
   `PaperLib.ZMod.isHyperinvertible_cyclicDftMatrix_iff`.
4. **Multiplicative Donoho–Stark uncertainty**:
   `PaperLib.ZMod.card_support_mul_card_support_cyclicDftInv_ge`.
5. **Chebotarev hyperinvertibility and prime-order additive uncertainty**:
   `PaperLib.ZMod.det_submatrix_cyclicDftMatrix_ne_zero_of_isPrimitiveRoot` (`Finset` form),
   `PaperLib.ZMod.isHyperinvertible_cyclicDftMatrix_of_isPrimitiveRoot`,
   `PaperLib.ZMod.prime_add_one_le_card_support_add_card_support_cyclicDftInv`, and
   `PaperLib.Complex.det_submatrix_fourierMatrix_ne_zero`.
6. **Positive-characteristic witnesses**: `(q = 3, p = 7)` hyperinvertibility and Zhang's
   `(q = 11, p = 23)` sharpness witness (`8 + 3 = 11 < 12`, `8 * 3 = 24 ≥ 11`).

## Main declarations

* `PaperLib.Matrix.IsHyperinvertible`, `PaperLib.Matrix.isHyperinvertible_def`,
  `PaperLib.Matrix.isHyperinvertible_iff`, `PaperLib.Matrix.isHyperinvertible_iff_finset`,
  `PaperLib.Matrix.isHyperinvertible_iff_finset_card`.
* `PaperLib.ZMod.cyclicDftMatrix`, `PaperLib.ZMod.cyclicDftMatrix_def`,
  `PaperLib.ZMod.cyclicDftMatrix_apply`, `PaperLib.ZMod.cyclicDftInv`,
  `PaperLib.ZMod.cyclicDftInv_def`, `PaperLib.ZMod.cyclicDftInv_apply`,
  `PaperLib.ZMod.sum_pow_mul_inv_pow_eq_ite`,
  `PaperLib.ZMod.cyclicDftMatrix_mulVec_cyclicDftInv`,
  `PaperLib.ZMod.cyclicDftInv_mulVec_cyclicDftMatrix`,
  `PaperLib.ZMod.cyclicDftInvLinearEquiv`.
* `PaperLib.Polynomial.monoidAlgebraCyclicEquivQuotient`,
  `PaperLib.Polynomial.cyclicEvalAlgEquiv`, `PaperLib.Polynomial.cyclicEvalEquiv`,
  `PaperLib.Polynomial.cyclicEvalEquiv_mk`, `PaperLib.Polynomial.cyclicEvalEquiv_symm_apply`,
  `PaperLib.Polynomial.cyclicEvalEquiv_monoidAlgebraCyclicEquivQuotient`,
  `PaperLib.Polynomial.coeff_eq_cyclicDftInv_of_cyclicEvalEquiv_eq`.
* `PaperLib.ZMod.isHyperinvertible_cyclicDftMatrix_iff`,
  `PaperLib.ZMod.card_support_mul_card_support_cyclicDftInv_ge`.
* `PaperLib.ZMod.det_submatrix_cyclicDftMatrix_ne_zero_of_isPrimitiveRoot`,
  `PaperLib.ZMod.det_submatrix_finset_cyclicDftMatrix_ne_zero_of_isPrimitiveRoot`,
  `PaperLib.ZMod.isHyperinvertible_cyclicDftMatrix_of_isPrimitiveRoot`,
  `PaperLib.ZMod.prime_add_one_le_card_support_add_card_support_cyclicDftInv`,
  `PaperLib.Complex.det_submatrix_fourierMatrix_ne_zero`.
* `PaperLib.ZMod.isHyperinvertible_cyclicDftMatrix_three_zmod_seven`,
  `PaperLib.ZMod.four_le_card_support_add_card_support_cyclicDftInv_zmod_seven`,
  `PaperLib.ZMod.zhangSignal`,
  `PaperLib.ZMod.card_support_add_card_support_cyclicDftInv_zhangSignal`,
  `PaperLib.ZMod.not_isHyperinvertible_cyclicDftMatrix_eleven_zmod_twentyThree`.
-/

public section

open scoped Matrix

namespace PaperLib

namespace Matrix

section Hyperinvertible

variable {R : Type*} [CommRing R] {m n : Type*}

/-- A matrix `M : Matrix m n R` is hyperinvertible if every square submatrix indexed by
injective row and column tuples `r : Fin k → m` and `c : Fin k → n` has nonzero determinant.
Over a field this is equivalent to every square submatrix being invertible; over a general
commutative ring `R` it records the nonvanishing of all square minors. -/
def IsHyperinvertible (M : Matrix m n R) : Prop :=
  ∀ (k : ℕ) (r : Fin k → m) (c : Fin k → n),
    Function.Injective r → Function.Injective c → (M.submatrix r c).det ≠ 0

/-- Definitional equality for `PaperLib.Matrix.IsHyperinvertible`. -/
theorem isHyperinvertible_def (M : Matrix m n R) :
    IsHyperinvertible M = ∀ (k : ℕ) (r : Fin k → m) (c : Fin k → n),
      Function.Injective r → Function.Injective c → (M.submatrix r c).det ≠ 0 := (rfl)

/-- Unfolded characterization of `PaperLib.Matrix.IsHyperinvertible`. -/
theorem isHyperinvertible_iff (M : Matrix m n R) :
    IsHyperinvertible M ↔ ∀ (k : ℕ) (r : Fin k → m) (c : Fin k → n),
      Function.Injective r → Function.Injective c → (M.submatrix r c).det ≠ 0 := Iff.rfl

/-- Applying `PaperLib.Matrix.IsHyperinvertible` to injective row and column maps `r, c`. -/
theorem IsHyperinvertible.det_submatrix_ne_zero {M : Matrix m n R} (hM : IsHyperinvertible M)
    {k : ℕ} {r : Fin k → m} {c : Fin k → n}
    (hr : Function.Injective r) (hc : Function.Injective c) :
    (M.submatrix r c).det ≠ 0 := hM k r c hr hc

/-- Embedding characterization of `PaperLib.Matrix.IsHyperinvertible`. -/
theorem isHyperinvertible_iff_embedding (M : Matrix m n R) :
    IsHyperinvertible M ↔
      ∀ (k : ℕ) (r : Fin k ↪ m) (c : Fin k ↪ n), (M.submatrix r c).det ≠ 0 :=
  ⟨fun h k r c ↦ h k r c r.injective c.injective, fun h k r c hr hc ↦ h k ⟨r, hr⟩ ⟨c, hc⟩⟩

/-- Finite-subset characterization of `PaperLib.Matrix.IsHyperinvertible` via subset bijections
`s ≃ t`. -/
theorem isHyperinvertible_iff_finset [DecidableEq m] (M : Matrix m n R) :
    IsHyperinvertible M ↔
      ∀ (s : Finset m) (t : Finset n) (e : s ≃ t),
        (M.submatrix (fun i : s ↦ i.1) (fun j : s ↦ (e j).1)).det ≠ 0 := by
  classical
  refine ⟨fun h s t e ↦ ?_, fun h k r c hr hc ↦ ?_⟩
  · have hdet := h s.card (fun i ↦ (s.equivFin.symm i).1) (fun j ↦ (e (s.equivFin.symm j)).1)
      (Subtype.coe_injective.comp s.equivFin.symm.injective)
      (Subtype.coe_injective.comp (e.injective.comp s.equivFin.symm.injective))
    rwa [show M.submatrix (fun i ↦ (s.equivFin.symm i).1) (fun j ↦ (e (s.equivFin.symm j)).1) =
        (M.submatrix (fun i : s ↦ i.1) (fun j : s ↦ (e j).1)).reindex s.equivFin s.equivFin by
      ext i j; simp, Matrix.det_reindex_self] at hdet
  · let er : Fin k ≃ Finset.univ.image r := Equiv.ofBijective
      (fun i ↦ ⟨r i, Finset.mem_image_of_mem r (Finset.mem_univ i)⟩)
      ⟨fun _ _ h' ↦ hr (Subtype.mk.inj h'), fun ⟨_, hx⟩ ↦ by
        obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hx; exact ⟨i, Subtype.ext hi⟩⟩
    let ec : Fin k ≃ Finset.univ.image c := Equiv.ofBijective
      (fun j ↦ ⟨c j, Finset.mem_image_of_mem c (Finset.mem_univ j)⟩)
      ⟨fun _ _ h' ↦ hc (Subtype.mk.inj h'), fun ⟨_, hy⟩ ↦ by
        obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hy; exact ⟨j, Subtype.ext hj⟩⟩
    rw [show M.submatrix r c = (M.submatrix (fun i : Finset.univ.image r ↦ i.1)
        (fun j : Finset.univ.image r ↦ ((er.symm.trans ec) j).1)).reindex er.symm er.symm by
      ext i j; simp [er, ec]; rfl, Matrix.det_reindex_self]
    exact h _ _ (er.symm.trans ec)

/-- Finite-subset cardinality characterization of `PaperLib.Matrix.IsHyperinvertible`. -/
theorem isHyperinvertible_iff_finset_card [DecidableEq m] (M : Matrix m n R) :
    IsHyperinvertible M ↔
      ∀ (s : Finset m) (t : Finset n) (hst : Fintype.card s = Fintype.card t),
        (M.submatrix (fun i : s ↦ i.1) (fun j : s ↦ (Fintype.equivOfCardEq hst j).1)).det ≠ 0 := by
  classical
  rw [isHyperinvertible_iff_finset]
  refine ⟨fun h s t hst ↦ h s t (Fintype.equivOfCardEq hst), fun h s t e h0 ↦ ?_⟩
  have hst : Fintype.card s = Fintype.card t := Fintype.card_congr e
  let e0 : s ≃ t := Fintype.equivOfCardEq hst; let σ : Equiv.Perm s := e.trans e0.symm
  rw [show M.submatrix (fun i : s ↦ i.1) (fun j : s ↦ (e j).1) =
      (M.submatrix (fun i : s ↦ i.1) (fun j : s ↦ (e0 j).1)).submatrix id σ by
    ext i j; simp [σ, e0], Matrix.det_permute'] at h0
  let u : Rˣ := (Equiv.Perm.sign σ).map (Int.castRingHom R)
  have hu : ((u⁻¹ : Rˣ) : R) * (u : R) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hzero := congrArg (fun x : R ↦ ((u⁻¹ : Rˣ) : R) * x) h0
  change ((u⁻¹ : Rˣ) : R) * ((u : R) * _) = ((u⁻¹ : Rˣ) : R) * 0 at hzero
  rw [← mul_assoc, hu, one_mul, mul_zero] at hzero
  exact h s t hst hzero

/-- When `m` and `n` are finite, `PaperLib.Matrix.IsHyperinvertible` only inspects sizes
`k ≤ min (Fintype.card m) (Fintype.card n)`. -/
theorem isHyperinvertible_iff_le_min_card [Fintype m] [Fintype n] (M : Matrix m n R) :
    IsHyperinvertible M ↔
      ∀ k ≤ min (Fintype.card m) (Fintype.card n), ∀ (r : Fin k → m) (c : Fin k → n),
        Function.Injective r → Function.Injective c → (M.submatrix r c).det ≠ 0 :=
  ⟨fun h k _ ↦ h k, fun h k r c hr hc ↦ h k (le_min
    (by simpa using Fintype.card_le_of_injective r hr)
    (by simpa using Fintype.card_le_of_injective c hc)) r c hr hc⟩

/-- Transposing a matrix preserves `PaperLib.Matrix.IsHyperinvertible`. -/
@[simp]
theorem isHyperinvertible_transpose (M : Matrix m n R) :
    IsHyperinvertible Mᵀ ↔ IsHyperinvertible M :=
  ⟨fun h k r c hr hc ↦ by
      rw [← Matrix.det_transpose, Matrix.transpose_submatrix]; exact h k c r hc hr,
   fun h k r c hr hc ↦ by
      rw [← Matrix.det_transpose, Matrix.transpose_submatrix]; exact h k c r hc hr⟩

/-- Passing to injective row and column maps preserves `PaperLib.Matrix.IsHyperinvertible`. -/
theorem IsHyperinvertible.submatrix {m' n' : Type*} {M : Matrix m n R}
    (hM : IsHyperinvertible M)
    {f : m' → m} {g : n' → n} (hf : Function.Injective f) (hg : Function.Injective g) :
    IsHyperinvertible (M.submatrix f g) := fun k r c hr hc ↦ by
  simpa [Matrix.submatrix_submatrix] using hM k (f ∘ r) (g ∘ c) (hf.comp hr) (hg.comp hc)

end Hyperinvertible

end Matrix

namespace ZMod

section CyclicDftDef

/-- The unnormalized cyclic Discrete Fourier Transform matrix over a commutative ring `R`,
whose `(t, c)`-entry is `ζ ^ (t.val * c.val)` for `t, c : ZMod m`. Intended for positive order
`m` (`[NeZero m]`), where `t.val, c.val < m` are the canonical residues modulo `m`. -/
def cyclicDftMatrix (m : ℕ) {R : Type*} [CommRing R] (ζ : R) :
    Matrix (ZMod m) (ZMod m) R :=
  Matrix.of fun t c ↦ ζ ^ (t.val * c.val)

/-- Definitional expansion of `ZMod.cyclicDftMatrix`. -/
theorem cyclicDftMatrix_def (m : ℕ) {R : Type*} [CommRing R] (ζ : R) :
    cyclicDftMatrix m ζ = Matrix.of fun t c ↦ ζ ^ (t.val * c.val) := (rfl)

/-- Entrywise evaluation of `ZMod.cyclicDftMatrix`. -/
@[simp, grind =]
theorem cyclicDftMatrix_apply (m : ℕ) {R : Type*} [CommRing R] (ζ : R)
    (t c : ZMod m) : cyclicDftMatrix m ζ t c = ζ ^ (t.val * c.val) := (rfl)

/-- The cyclic DFT matrix is symmetric (`Mᵀ = M`). -/
@[simp]
theorem cyclicDftMatrix_transpose (m : ℕ) {R : Type*} [CommRing R] (ζ : R) :
    (cyclicDftMatrix m ζ)ᵀ = cyclicDftMatrix m ζ := by ext t c; simp [mul_comm]

/-- Applying a ring homomorphism entrywise to `ZMod.cyclicDftMatrix` maps the root `ζ`. -/
theorem map_cyclicDftMatrix {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (m : ℕ) (ζ : R) :
    (cyclicDftMatrix m ζ).map φ = cyclicDftMatrix m (φ ζ) := by ext t c; simp

/-- Compatibility between `ZMod.cyclicDftMatrix` and `ZMod.cyclicUnitChar`. -/
theorem cyclicDftMatrix_eq_cyclicUnitChar {R : Type*} [CommRing R] {m : ℕ} [NeZero m]
    {ζ : Rˣ} (hζ : ζ ^ m = 1) (t c : ZMod m) :
    cyclicDftMatrix m (ζ : R) t c = (cyclicUnitChar hζ c (Multiplicative.ofAdd t) : R) := by
  rw [cyclicDftMatrix_apply, cyclicUnitChar_ofAdd_apply, Units.val_pow_eq_pow_val, mul_comm]

/-- The inverse cyclic Discrete Fourier Transform over a field `K`:
`cyclicDftInv m ζ v c = (m : K)⁻¹ * ∑ t : ZMod m, v t * (ζ⁻¹) ^ (t.val * c.val)`. -/
def cyclicDftInv {K : Type*} [Field K] (m : ℕ) [NeZero m] (ζ : K)
    (v : ZMod m → K) (c : ZMod m) : K :=
  (m : K)⁻¹ * ∑ t : ZMod m, v t * (ζ⁻¹) ^ (t.val * c.val)

/-- Function-level definitional expansion of `ZMod.cyclicDftInv`. -/
theorem cyclicDftInv_def {K : Type*} [Field K] (m : ℕ) [NeZero m] (ζ : K) (v : ZMod m → K) :
    cyclicDftInv m ζ v = fun c ↦ (m : K)⁻¹ * ∑ t : ZMod m, v t * (ζ⁻¹) ^ (t.val * c.val) :=
  (rfl)

/-- Pointwise evaluation formula for `ZMod.cyclicDftInv`. -/
@[simp, grind =]
theorem cyclicDftInv_apply {K : Type*} [Field K] (m : ℕ) [NeZero m] (ζ : K)
    (v : ZMod m → K) (c : ZMod m) :
    cyclicDftInv m ζ v c = (m : K)⁻¹ * ∑ t : ZMod m, v t * (ζ⁻¹) ^ (t.val * c.val) := (rfl)

/-- `ZMod.cyclicDftInv` sends `0` to `0`. -/
@[simp]
theorem cyclicDftInv_zero {K : Type*} [Field K] (m : ℕ) [NeZero m] (ζ : K) :
    cyclicDftInv m ζ 0 = 0 := by ext c; simp [cyclicDftInv_apply]

/-- Additivity of `ZMod.cyclicDftInv`. -/
theorem cyclicDftInv_add {K : Type*} [Field K] (m : ℕ) [NeZero m] (ζ : K) (v w : ZMod m → K) :
    cyclicDftInv m ζ (v + w) = cyclicDftInv m ζ v + cyclicDftInv m ζ w := by
  ext c; simp [cyclicDftInv_apply, add_mul, Finset.sum_add_distrib, mul_add]

/-- `K`-linearity of `ZMod.cyclicDftInv` under scalar multiplication. -/
theorem cyclicDftInv_smul {K : Type*} [Field K] (m : ℕ) [NeZero m] (ζ : K)
    (r : K) (v : ZMod m → K) : cyclicDftInv m ζ (r • v) = r • cyclicDftInv m ζ v := by
  ext c; simp only [cyclicDftInv_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end CyclicDftDef

section CyclicDftOrthogonality

variable {K : Type*} [Field K] {m : ℕ} [NeZero m] {ζ : K}

private lemma pow_zmod_val_add_eq_pow {α : Type*} [Monoid α] {x : α} (hx : x ^ m = 1)
    (a b : ZMod m) : x ^ (a + b).val = x ^ a.val * x ^ b.val := by
  rw [← show ((a.val + b.val : ℕ) : ZMod m) = a + b by simp, ZMod.val_natCast,
    ← pow_eq_pow_mod _ hx, pow_add]

/-- Orthogonality of primitive-root character columns in `K`:
`∑ t : ZMod m, ζ ^ (t.val * c.val) * (ζ⁻¹) ^ (t.val * c'.val) = if c = c' then (m : K) else 0`. -/
theorem sum_pow_mul_inv_pow_eq_ite (hζ : IsPrimitiveRoot ζ m) (c c' : ZMod m) :
    ∑ t : ZMod m, ζ ^ (t.val * c.val) * (ζ⁻¹) ^ (t.val * c'.val) =
      if c = c' then (m : K) else 0 := by
  let u : Kˣ := Units.mk0 ζ (hζ.ne_zero (NeZero.ne m))
  have horth := sum_cyclicUnitChar_mul_inv_eq_ite (Units.ext hζ.pow_eq_one : u ^ m = 1)
    (sum_cyclicUnitChar_eq_zero_of_isPrimitiveRoot (ζ := u) hζ) c c'
  refine (Finset.sum_congr rfl fun t _ ↦ ?_).trans horth
  simp [cyclicUnitChar_ofAdd_apply, mul_comm t.val, u]

/-- Left-inversion of the cyclic DFT matrix: `(cyclicDftMatrix m ζ) *ᵥ (cyclicDftInv m ζ v) = v`. -/
theorem cyclicDftMatrix_mulVec_cyclicDftInv (hζ : IsPrimitiveRoot ζ m) (v : ZMod m → K) :
    cyclicDftMatrix m ζ *ᵥ cyclicDftInv m ζ v = v := by
  have hm_ne : (m : K) ≠ 0 := (IsPrimitiveRoot.isUnit_natCast_of_field hζ).ne_zero
  ext t; simp only [Matrix.mulVec, dotProduct, cyclicDftMatrix_apply, cyclicDftInv_apply]
  have hrew : ∑ c : ZMod m,
      ζ ^ (t.val * c.val) * ((m : K)⁻¹ * ∑ s : ZMod m, v s * (ζ⁻¹) ^ (s.val * c.val)) =
      (m : K)⁻¹ * ∑ s : ZMod m, v s *
        ∑ c : ZMod m, ζ ^ (c.val * t.val) * (ζ⁻¹) ^ (c.val * s.val) := by
    calc ∑ c : ZMod m, ζ ^ (t.val * c.val) *
          ((m : K)⁻¹ * ∑ s : ZMod m, v s * (ζ⁻¹) ^ (s.val * c.val))
        = ∑ c : ZMod m, (m : K)⁻¹ *
            ∑ s : ZMod m, v s * (ζ ^ (c.val * t.val) * (ζ⁻¹) ^ (c.val * s.val)) := by
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [mul_left_comm, Finset.mul_sum]; congr 1
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [mul_comm t.val c.val, mul_comm s.val c.val]; ring
      _ = (m : K)⁻¹ * ∑ s : ZMod m,
            ∑ c : ZMod m, v s * (ζ ^ (c.val * t.val) * (ζ⁻¹) ^ (c.val * s.val)) := by
            rw [← Finset.mul_sum, Finset.sum_comm]
      _ = _ := by congr 1; exact Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hrew]; simp only [sum_pow_mul_inv_pow_eq_ite hζ, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_left_comm, inv_mul_cancel₀ hm_ne,
    mul_one]

/-- Right-inversion of the cyclic DFT matrix:
`cyclicDftInv m ζ (cyclicDftMatrix m ζ *ᵥ w) = w`. -/
theorem cyclicDftInv_mulVec_cyclicDftMatrix (hζ : IsPrimitiveRoot ζ m) (w : ZMod m → K) :
    cyclicDftInv m ζ (cyclicDftMatrix m ζ *ᵥ w) = w := by
  have hm_ne : (m : K) ≠ 0 := (IsPrimitiveRoot.isUnit_natCast_of_field hζ).ne_zero
  ext c; simp only [cyclicDftInv_apply, Matrix.mulVec, dotProduct, cyclicDftMatrix_apply]
  have hrew : (m : K)⁻¹ * ∑ t : ZMod m,
        (∑ c' : ZMod m, ζ ^ (t.val * c'.val) * w c') * (ζ⁻¹) ^ (t.val * c.val) =
      (m : K)⁻¹ * ∑ c' : ZMod m, w c' *
        ∑ t : ZMod m, ζ ^ (t.val * c'.val) * (ζ⁻¹) ^ (t.val * c.val) := by
    congr 1; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c' _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrew]; simp only [sum_pow_mul_inv_pow_eq_ite hζ, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_left_comm, inv_mul_cancel₀ hm_ne,
    mul_one]

/-- Vanishing characterization for `cyclicDftMatrix m ζ *ᵥ w`. -/
@[simp]
theorem cyclicDftMatrix_mulVec_eq_zero_iff (hζ : IsPrimitiveRoot ζ m) (w : ZMod m → K) :
    cyclicDftMatrix m ζ *ᵥ w = 0 ↔ w = 0 :=
  ⟨fun h ↦ by have hi := congrArg (cyclicDftInv m ζ) h; rwa [cyclicDftInv_mulVec_cyclicDftMatrix hζ,
      cyclicDftInv_zero] at hi, fun h ↦ by subst h; exact Matrix.mulVec_zero _⟩

/-- Vanishing characterization for `cyclicDftInv m ζ v`. -/
@[simp]
theorem cyclicDftInv_eq_zero_iff (hζ : IsPrimitiveRoot ζ m) (v : ZMod m → K) :
    cyclicDftInv m ζ v = 0 ↔ v = 0 :=
  ⟨fun h ↦ by have hm := congrArg (cyclicDftMatrix m ζ *ᵥ ·) h
              rwa [cyclicDftMatrix_mulVec_cyclicDftInv hζ, Matrix.mulVec_zero] at hm,
   fun h ↦ by subst h; exact cyclicDftInv_zero _ _⟩

/-- The `K`-linear equivalence `(ZMod m → K) ≃ₗ[K] (ZMod m → K)` given by `ZMod.cyclicDftInv m ζ`,
with inverse `w ↦ cyclicDftMatrix m ζ *ᵥ w`. -/
def cyclicDftInvLinearEquiv (hζ : IsPrimitiveRoot ζ m) : (ZMod m → K) ≃ₗ[K] (ZMod m → K) where
  toFun := cyclicDftInv m ζ; invFun w := cyclicDftMatrix m ζ *ᵥ w
  left_inv := cyclicDftMatrix_mulVec_cyclicDftInv hζ
  right_inv := cyclicDftInv_mulVec_cyclicDftMatrix hζ
  map_add' := cyclicDftInv_add m ζ; map_smul' r v := by simpa using cyclicDftInv_smul m ζ r v

/-- Forward evaluation of `ZMod.cyclicDftInvLinearEquiv`. -/
@[simp, grind =]
theorem cyclicDftInvLinearEquiv_apply (hζ : IsPrimitiveRoot ζ m) (v : ZMod m → K) :
    cyclicDftInvLinearEquiv hζ v = cyclicDftInv m ζ v := (rfl)

/-- Inverse evaluation of `ZMod.cyclicDftInvLinearEquiv`. -/
@[simp, grind =]
theorem cyclicDftInvLinearEquiv_symm_apply (hζ : IsPrimitiveRoot ζ m) (w : ZMod m → K) :
    (cyclicDftInvLinearEquiv hζ).symm w = cyclicDftMatrix m ζ *ᵥ w := (rfl)

/-- Translation covariance of `ZMod.cyclicDftInv`: shifting by `a` multiplies the `c`-th
coefficient by `(ζ⁻¹) ^ (a.val * c.val)`. -/
theorem cyclicDftInv_translate (hζ : IsPrimitiveRoot ζ m) (a : ZMod m)
    (v : ZMod m → K) (c : ZMod m) :
    cyclicDftInv m ζ (fun t ↦ v (t - a)) c = (ζ⁻¹) ^ (a.val * c.val) * cyclicDftInv m ζ v c := by
  have hinv_m : (ζ⁻¹) ^ m = 1 := by rw [inv_pow, hζ.pow_eq_one, inv_one]
  rw [cyclicDftInv_apply, cyclicDftInv_apply, mul_left_comm]; congr 1; rw [Finset.mul_sum]
  refine Fintype.sum_equiv (_root_.Equiv.subRight a) _ _ fun t ↦ ?_
  change v (t - a) * (ζ⁻¹) ^ (t.val * c.val) =
    (ζ⁻¹) ^ (a.val * c.val) * (v (t - a) * (ζ⁻¹) ^ ((t - a).val * c.val))
  have hpow : (ζ⁻¹) ^ (t.val * c.val) =
      (ζ⁻¹) ^ (a.val * c.val) * (ζ⁻¹) ^ ((t - a).val * c.val) := by
    conv_lhs => rw [(sub_add_cancel t a).symm]
    rw [pow_mul, pow_zmod_val_add_eq_pow hinv_m, mul_pow, ← pow_mul, ← pow_mul, mul_comm]
  rw [hpow]; ring

end CyclicDftOrthogonality

end ZMod

namespace Polynomial

section QuotientBridge

open _root_.Polynomial
open scoped Polynomial

/-- Canonical `R`-algebra isomorphism identifying `MonoidAlgebra R (Multiplicative (ZMod m))` with
`R[X] ⧸ Ideal.span {(X ^ m - 1 : R[X])}`, sending `single (.ofAdd a) r` to `[C r * X ^ a.val]`. -/
noncomputable def monoidAlgebraCyclicEquivQuotient (R : Type*) [CommRing R] (m : ℕ) [NeZero m] :
    MonoidAlgebra R (Multiplicative (ZMod m)) ≃ₐ[R]
      (R[X] ⧸ Ideal.span {(X ^ m - 1 : R[X])}) :=
  let I : Ideal R[X] := Ideal.span {(X ^ m - 1 : R[X])}
  let x : R[X] ⧸ I := Ideal.Quotient.mkₐ R I X
  have hx_pow : x ^ m = 1 := by
    have h0 : Ideal.Quotient.mk I (X ^ m - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [map_sub, map_pow, map_one, sub_eq_zero] at h0; exact h0
  let genHom : Multiplicative (ZMod m) →* (R[X] ⧸ I) :=
    { toFun := fun g ↦ x ^ g.toAdd.val, map_one' := by simp,
      map_mul' := fun g₁ g₂ ↦ by rw [toAdd_mul, ZMod.val_add, ← pow_eq_pow_mod _ hx_pow, pow_add] }
  let f := MonoidAlgebra.lift R (R[X] ⧸ I) (Multiplicative (ZMod m)) genHom
  let y : MonoidAlgebra R (Multiplicative (ZMod m)) :=
    MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod m)) (1 : R)
  have hev : ∀ p ∈ I, aeval y p = 0 := fun p hp ↦ by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
    have hym : y ^ m = 1 := by
      rw [MonoidAlgebra.single_pow, one_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self,
        ofAdd_zero, MonoidAlgebra.one_def]
    simp [hym]
  let g := Ideal.Quotient.liftₐ I (aeval y) hev
  have hgp (p : R[X]) : g (Ideal.Quotient.mkₐ R I p) = aeval y p := by
    change (Ideal.Quotient.liftₐ I (aeval y) hev).comp (Ideal.Quotient.mkₐ R I) p = aeval y p
    rw [Ideal.Quotient.liftₐ_comp]
  { toFun := f, invFun := g
    left_inv := fun z ↦ by
      induction z using MonoidAlgebra.induction_on with
      | of a =>
        change g (f (MonoidAlgebra.single a 1)) = MonoidAlgebra.single a 1
        rw [show f (MonoidAlgebra.single a 1) = x ^ a.toAdd.val by simp [f, genHom],
          map_pow, (hgp X).trans (aeval_X y), MonoidAlgebra.single_pow, one_pow, ← ofAdd_nsmul,
          nsmul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
      | smul _ _ hz => simp only [map_smul, hz]
    right_inv := fun u ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective R I u
      change f (g (Ideal.Quotient.mkₐ R I p)) = Ideal.Quotient.mkₐ R I p
      rw [hgp p, Ideal.Quotient.mkₐ_eq_mk]
      induction p using Polynomial.induction_on' with
      | add _ _ hp hq => simp only [map_add, hp, hq]
      | monomial d r =>
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X, ← Algebra.smul_def,
          map_smul, show y ^ d = MonoidAlgebra.single (Multiplicative.ofAdd (d : ZMod m)) 1 by
            rw [MonoidAlgebra.single_pow, one_pow, ← ofAdd_nsmul, nsmul_one],
          show f (MonoidAlgebra.single (Multiplicative.ofAdd (d : ZMod m)) 1) =
            x ^ (d : ZMod m).val by simp [f, genHom]]
        rw [show x ^ (d : ZMod m).val = Ideal.Quotient.mkₐ R I (X ^ (d : ZMod m).val) from
          (map_pow (Ideal.Quotient.mkₐ R I) X _).symm, ← map_smul, Ideal.Quotient.mkₐ_eq_mk,
          smul_eq_C_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton, ← mul_sub, ZMod.val_natCast,
          ← dvd_neg, ← mul_neg, neg_sub]
        refine dvd_mul_of_dvd_right ?_ (C r)
        have hd : (X ^ d - X ^ (d % m) : R[X]) = ((X ^ m) ^ (d / m) - 1) * X ^ (d % m) := by
          conv_lhs => enter [1]; rw [← Nat.div_add_mod d m]
          rw [pow_add, pow_mul]; ring
        rw [hd]
        exact dvd_mul_of_dvd_left (sub_one_dvd_pow_sub_one (X ^ m) (d / m)) _
    map_mul' := f.map_mul, map_add' := f.map_add, commutes' := f.commutes }

/-- Forward evaluation of `PaperLib.Polynomial.monoidAlgebraCyclicEquivQuotient` on monomials
`MonoidAlgebra.single (Multiplicative.ofAdd a) r`. -/
@[simp, grind =]
theorem monoidAlgebraCyclicEquivQuotient_single (R : Type*) [CommRing R] (m : ℕ) [NeZero m]
    (a : ZMod m) (r : R) :
    monoidAlgebraCyclicEquivQuotient R m (MonoidAlgebra.single (Multiplicative.ofAdd a) r) =
      Ideal.Quotient.mk (Ideal.span {(X ^ m - 1 : R[X])}) (C r * X ^ a.val) := by
  have hs : MonoidAlgebra.single (Multiplicative.ofAdd a) r =
      r • MonoidAlgebra.single (Multiplicative.ofAdd a) (1 : R) := by
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [hs, map_smul]
  change r • (MonoidAlgebra.lift R _ _ _) (MonoidAlgebra.single (Multiplicative.ofAdd a) 1) = _
  rw [MonoidAlgebra.lift_single, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, one_smul,
    ← map_pow, ← map_smul, Ideal.Quotient.mkₐ_eq_mk, smul_eq_C_mul]

/-- Inverse evaluation of `PaperLib.Polynomial.monoidAlgebraCyclicEquivQuotient` on polynomial
classes. -/
@[simp, grind =]
theorem monoidAlgebraCyclicEquivQuotient_symm_mk (R : Type*) [CommRing R] (m : ℕ) [NeZero m]
    (f : R[X]) :
    (monoidAlgebraCyclicEquivQuotient R m).symm
        (Ideal.Quotient.mk (Ideal.span {(X ^ m - 1 : R[X])}) f) =
      aeval (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod m)) (1 : R)) f := (rfl)

/-- On monomials `[C r * X ^ a.val]`, `(monoidAlgebraCyclicEquivQuotient R m).symm` recovers
`MonoidAlgebra.single (Multiplicative.ofAdd a) r`. -/
theorem monoidAlgebraCyclicEquivQuotient_symm_mk_C_mul_X_pow (R : Type*) [CommRing R]
    (m : ℕ) [NeZero m] (a : ZMod m) (r : R) :
    (monoidAlgebraCyclicEquivQuotient R m).symm
        (Ideal.Quotient.mk (Ideal.span {(X ^ m - 1 : R[X])}) (C r * X ^ a.val)) =
      MonoidAlgebra.single (Multiplicative.ofAdd a) r := by
  rw [← monoidAlgebraCyclicEquivQuotient_single, AlgEquiv.symm_apply_apply]

section CyclicEvalEquiv

variable {K : Type*} [Field K] {m : ℕ} [NeZero m] {ζ : K}

/-- The `K`-algebra equivalence `(K[X] ⧸ Ideal.span {(X ^ m - 1 : K[X])}) ≃ₐ[K] (ZMod m → K)`
induced by evaluating polynomials at `ζ ^ t.val` for a primitive `m`-th root of unity `ζ : K`. -/
noncomputable def cyclicEvalAlgEquiv (hζ : IsPrimitiveRoot ζ m) :
    (K[X] ⧸ Ideal.span {(X ^ m - 1 : K[X])}) ≃ₐ[K] (ZMod m → K) :=
  let : Invertible (m : K) := (IsPrimitiveRoot.isUnit_natCast_of_field hζ).invertible
  let u : Kˣ := Units.mk0 ζ (hζ.ne_zero (NeZero.ne m))
  let hprim : IsPrimitiveRoot (u : K) m := hζ
  (monoidAlgebraCyclicEquivQuotient K m).symm.trans
    (MonoidAlgebra.cyclicFourierEquivPiOfPrimitiveRoot hprim)

/-- The `K`-linear equivalence `(K[X] ⧸ Ideal.span {(X ^ m - 1 : K[X])}) ≃ₗ[K] (ZMod m → K)`
induced by evaluating polynomials at `ζ ^ t.val` for a primitive `m`-th root of unity `ζ : K`. -/
noncomputable def cyclicEvalEquiv (hζ : IsPrimitiveRoot ζ m) :
    (K[X] ⧸ Ideal.span {(X ^ m - 1 : K[X])}) ≃ₗ[K] (ZMod m → K) :=
  (cyclicEvalAlgEquiv hζ).toLinearEquiv

/-- Definitional expansion of `PaperLib.Polynomial.cyclicEvalEquiv`. -/
theorem cyclicEvalEquiv_def (hζ : IsPrimitiveRoot ζ m) :
    cyclicEvalEquiv hζ = (cyclicEvalAlgEquiv hζ).toLinearEquiv := (rfl)

private lemma cyclicEvalAlgEquiv_mk_aux (hζ : IsPrimitiveRoot ζ m) (f : K[X]) :
    cyclicEvalAlgEquiv hζ (Ideal.Quotient.mk (Ideal.span {(X ^ m - 1 : K[X])}) f) =
      fun t ↦ f.eval (ζ ^ t.val) := by
  rw [cyclicEvalAlgEquiv, AlgEquiv.trans_apply, monoidAlgebraCyclicEquivQuotient_symm_mk]
  induction f using Polynomial.induction_on' with
  | add _ _ hp hq => simp only [map_add, hp, hq]; ext t; simp
  | monomial d r =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X, ← Algebra.smul_def,
      map_smul, show (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod m)) (1 : K)) ^ d =
          MonoidAlgebra.single (Multiplicative.ofAdd (d : ZMod m)) 1 by
        rw [MonoidAlgebra.single_pow, one_pow, ← ofAdd_nsmul, nsmul_one]]
    have happly := @MonoidAlgebra.cyclicFourierEquivPiOfPrimitiveRoot_apply K _ _ m _
      (IsPrimitiveRoot.isUnit_natCast_of_field hζ).invertible
      (Units.mk0 ζ (hζ.ne_zero (NeZero.ne m))) hζ
    erw [happly, MonoidAlgebra.cyclicFourierToPi_single]
    ext t; simp only [Pi.smul_apply, smul_eq_mul, one_mul, eval_mul, eval_C, eval_pow, eval_X]
    rw [ZMod.cyclicUnitChar_ofAdd_apply, Units.val_pow_eq_pow_val, Units.val_mk0,
      ZMod.val_natCast, pow_mul]
    have hpow : (ζ ^ t.val) ^ m = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    rw [pow_eq_pow_mod d hpow]

/-- Forward evaluation of `PaperLib.Polynomial.cyclicEvalAlgEquiv` on polynomial classes. -/
@[simp, grind =]
theorem cyclicEvalAlgEquiv_mk (hζ : IsPrimitiveRoot ζ m) (f : K[X]) :
    cyclicEvalAlgEquiv hζ (Ideal.Quotient.mk (Ideal.span {(X ^ m - 1 : K[X])}) f) =
      fun t ↦ f.eval (ζ ^ t.val) := cyclicEvalAlgEquiv_mk_aux hζ f

/-- Forward evaluation of `PaperLib.Polynomial.cyclicEvalEquiv` on polynomial classes. -/
@[simp, grind =]
theorem cyclicEvalEquiv_mk (hζ : IsPrimitiveRoot ζ m) (f : K[X]) :
    cyclicEvalEquiv hζ (Ideal.Quotient.mk (Ideal.span {(X ^ m - 1 : K[X])}) f) =
      fun t ↦ f.eval (ζ ^ t.val) := cyclicEvalAlgEquiv_mk_aux hζ f

/-- Bridge relating `PaperLib.Polynomial.cyclicEvalEquiv`,
`PaperLib.Polynomial.monoidAlgebraCyclicEquivQuotient`, and
`PaperLib.MonoidAlgebra.cyclicFourierEquivPiOfPrimitiveRoot`. -/
theorem cyclicEvalEquiv_monoidAlgebraCyclicEquivQuotient (hζ : IsPrimitiveRoot ζ m)
    [inst : Invertible (m : K)] (x : MonoidAlgebra K (Multiplicative (ZMod m))) :
    cyclicEvalEquiv hζ (monoidAlgebraCyclicEquivQuotient K m x) =
      MonoidAlgebra.cyclicFourierEquivPiOfPrimitiveRoot
        (ζ := Units.mk0 ζ (hζ.ne_zero (NeZero.ne m))) hζ x := by
  have h_eq : inst = (IsPrimitiveRoot.isUnit_natCast_of_field hζ).invertible :=
    Subsingleton.elim _ _
  subst h_eq
  rw [cyclicEvalEquiv_def, AlgEquiv.toLinearEquiv_apply, cyclicEvalAlgEquiv,
    AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]

/-- Explicit inverse formula for `(Polynomial.cyclicEvalEquiv hζ).symm v`: it is the quotient
class of `∑ c : ZMod m, C (ZMod.cyclicDftInv m ζ v c) * X ^ c.val`. -/
@[simp]
theorem cyclicEvalEquiv_symm_apply (hζ : IsPrimitiveRoot ζ m) (v : ZMod m → K) :
    (cyclicEvalEquiv hζ).symm v =
      Ideal.Quotient.mk (Ideal.span {(X ^ m - 1 : K[X])})
        (∑ c : ZMod m, C (ZMod.cyclicDftInv m ζ v c) * X ^ c.val) := by
  apply (cyclicEvalEquiv hζ).injective
  rw [LinearEquiv.apply_symm_apply, cyclicEvalEquiv_mk]
  ext t; simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, ← pow_mul]
  have hmul : ∑ c : ZMod m, ZMod.cyclicDftInv m ζ v c * ζ ^ (t.val * c.val) =
      (ZMod.cyclicDftMatrix m ζ *ᵥ ZMod.cyclicDftInv m ζ v) t := by
    simp only [Matrix.mulVec, dotProduct, ZMod.cyclicDftMatrix_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hmul, ZMod.cyclicDftMatrix_mulVec_cyclicDftInv hζ]

/-- If `f : K[X]` has degree `< m` and represents `(Polynomial.cyclicEvalEquiv hζ).symm v`, then
its `c.val`-th coefficient equals `ZMod.cyclicDftInv m ζ v c`. -/
theorem coeff_eq_cyclicDftInv_of_cyclicEvalEquiv_eq (hζ : IsPrimitiveRoot ζ m)
    {f : K[X]} (hf : f.degree < m) (v : ZMod m → K)
    (hfv : Ideal.Quotient.mk (Ideal.span {(X ^ m - 1 : K[X])}) f =
      (cyclicEvalEquiv hζ).symm v) (c : ZMod m) :
    f.coeff c.val = ZMod.cyclicDftInv m ζ v c := by
  let g : K[X] := ∑ c' : ZMod m, C (ZMod.cyclicDftInv m ζ v c') * X ^ c'.val
  have hg_deg : g.degree < m := (degree_sum_le Finset.univ _).trans_lt
    ((Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr fun c' _ ↦
      (degree_C_mul_X_pow_le c'.val _).trans_lt (WithBot.coe_lt_coe.mpr (ZMod.val_lt c')))
  rw [cyclicEvalEquiv_symm_apply] at hfv
  have hfg : f = g := by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at hfv; by_contra hne
    have hlt : (f - g).degree < (X ^ m - 1 : K[X]).degree := by
      rw [← map_one C, degree_X_pow_sub_C (NeZero.pos m) (1 : K)]
      exact (degree_sub_le f g).trans_lt (max_lt hf hg_deg)
    exact not_le_of_gt hlt (degree_le_of_dvd hfv (sub_ne_zero.mpr hne))
  rw [hfg]; simp only [g, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single c]
  · simp
  · intro c' _ hc'; have hval : c.val ≠ c'.val := fun h ↦ hc' (ZMod.val_injective m h.symm)
    simp [hval]
  · intro hc; exact absurd (Finset.mem_univ c) hc

/-- Polynomial evaluation coefficient recovery: if `f : K[X]` has degree `< m` and
`∀ t, f.eval (ζ ^ t.val) = v t`, then `f.coeff c.val = ZMod.cyclicDftInv m ζ v c`. -/
theorem coeff_eq_cyclicDftInv_of_eval_eq (hζ : IsPrimitiveRoot ζ m)
    {f : K[X]} (hf : f.degree < m) {v : ZMod m → K}
    (hv : ∀ t : ZMod m, f.eval (ζ ^ t.val) = v t) (c : ZMod m) :
    f.coeff c.val = ZMod.cyclicDftInv m ζ v c := by
  have hmk : Ideal.Quotient.mk (Ideal.span {(X ^ m - 1 : K[X])}) f =
      (cyclicEvalEquiv hζ).symm v := by
    apply (cyclicEvalEquiv hζ).injective
    ext t; rw [cyclicEvalEquiv_mk, LinearEquiv.apply_symm_apply]; exact hv t
  exact coeff_eq_cyclicDftInv_of_cyclicEvalEquiv_eq hζ hf v hmk c

end CyclicEvalEquiv

end QuotientBridge

end Polynomial

namespace ZMod

section HyperinvertibleUncertainty

variable {K : Type*} [Field K] [DecidableEq K] {m : ℕ} [NeZero m] {ζ : K}

/-- **Hyperinvertibility ↔ Additive Uncertainty**: for a primitive `m`-th root of unity `ζ` in a
field `K`, `ZMod.cyclicDftMatrix m ζ` is hyperinvertible if and only if every nonzero
`v : ZMod m → K` satisfies `m + 1 ≤ |Supp v| + |Supp (cyclicDftInv m ζ v)|`. -/
theorem isHyperinvertible_cyclicDftMatrix_iff (hζ : IsPrimitiveRoot ζ m) :
    Matrix.IsHyperinvertible (cyclicDftMatrix m ζ) ↔
      ∀ v : ZMod m → K, v ≠ 0 →
        m + 1 ≤ (Finset.univ.filter fun t ↦ v t ≠ 0).card +
          (Finset.univ.filter fun c ↦ cyclicDftInv m ζ v c ≠ 0).card := by
  classical
  refine ⟨fun hhyp v hv ↦ ?_, fun hunc k r c hr hc hdet ↦ ?_⟩
  · by_contra! hlt
    let A : Finset (ZMod m) := Finset.univ.filter fun t ↦ v t ≠ 0
    let B : Finset (ZMod m) := Finset.univ.filter fun c ↦ cyclicDftInv m ζ v c ≠ 0
    have hle : B.card ≤ Aᶜ.card := by
      rw [Finset.card_compl, ZMod.card]; dsimp only [A, B] at *; omega
    let c : Fin B.card → ZMod m := fun j ↦ (B.equivFin.symm j).1
    obtain ⟨R₁, hR₁_sub, hR₁_card⟩ := Finset.exists_subset_card_eq hle
    let r : Fin B.card → ZMod m := fun i ↦ (R₁.equivFin.symm (Fin.cast hR₁_card.symm i)).1
    let w : ZMod m → K := cyclicDftInv m ζ v
    have hw_ne : w ≠ 0 := by rwa [ne_eq, cyclicDftInv_eq_zero_iff hζ]
    have hx_ne : (fun j : Fin B.card ↦ w (c j)) ≠ 0 := fun hx0 ↦ hw_ne <| funext fun u ↦ by
      by_cases hu : u ∈ B
      · simpa [c] using congrFun hx0 (B.equivFin ⟨u, hu⟩)
      · by_contra hwu; exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hwu⟩)
    have hmul : ((cyclicDftMatrix m ζ).submatrix r c) *ᵥ (fun j ↦ w (c j)) = 0 := by
      ext i; simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, cyclicDftMatrix_apply,
        Pi.zero_apply]
      have hsumB : ∑ j : Fin B.card, ζ ^ ((r i).val * (c j).val) * w (c j) =
          ∑ u ∈ B, ζ ^ ((r i).val * u.val) * w u := by
        rw [← Finset.sum_coe_sort B]; exact Fintype.sum_equiv B.equivFin.symm _ _ fun _ ↦ rfl
      have hsum_all : ∑ u ∈ B, ζ ^ ((r i).val * u.val) * w u =
          ∑ u : ZMod m, ζ ^ ((r i).val * u.val) * w u :=
        Finset.sum_subset (Finset.subset_univ B) fun u _ hu ↦ by
          have hwu : w u = 0 := by
            by_contra hne; exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne⟩)
          rw [hwu, mul_zero]
      have hri_zero : v (r i) = 0 := by
        have hmem : r i ∈ Aᶜ := hR₁_sub (R₁.equivFin.symm (Fin.cast hR₁_card.symm i)).2
        simpa [A, Finset.mem_compl] using hmem
      have hinv := congrFun (cyclicDftMatrix_mulVec_cyclicDftInv hζ v) (r i)
      simp only [Matrix.mulVec, dotProduct, cyclicDftMatrix_apply] at hinv
      exact hsumB.trans (hsum_all.trans (hinv.trans hri_zero))
    exact hhyp B.card r c
      (Subtype.coe_injective.comp (R₁.equivFin.symm.injective.comp (Fin.cast_injective _)))
      (Subtype.coe_injective.comp B.equivFin.symm.injective)
      ((Matrix.exists_mulVec_eq_zero_iff).mp ⟨_, hx_ne, hmul⟩)
  · obtain ⟨x, hx_ne, hmul⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hdet
    let w : ZMod m → K := Function.extend c x 0
    have hw_ne : w ≠ 0 := fun hw0 ↦ hx_ne <| funext fun j ↦ by
      simpa [w, hc.extend_apply] using congrFun hw0 (c j)
    let v : ZMod m → K := cyclicDftMatrix m ζ *ᵥ w
    have hv_ne : v ≠ 0 := by rwa [ne_eq, cyclicDftMatrix_mulVec_eq_zero_iff hζ]
    have hsupp_w : (Finset.univ.filter fun u ↦ w u ≠ 0).card ≤ k := by
      refine (Finset.card_le_card (t := Finset.univ.image c) fun u hu ↦ ?_).trans
        (Finset.card_image_le.trans_eq (Finset.card_fin k))
      by_contra hnot
      exact (Finset.mem_filter.mp hu).2 <|
        Function.extend_apply' x (0 : ZMod m → K) u fun ⟨j, hj⟩ ↦
          hnot (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
    have hsupp_v : (Finset.univ.filter fun t ↦ v t ≠ 0).card ≤ m - k := by
      have hsub : (Finset.univ.filter fun t ↦ v t ≠ 0) ⊆ (Finset.univ.image r)ᶜ := by
        intro t ht; rw [Finset.mem_compl, Finset.mem_image]; rintro ⟨i, -, rfl⟩
        apply (Finset.mem_filter.mp ht).2
        have hi := congrFun hmul i
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, cyclicDftMatrix_apply,
          Pi.zero_apply] at hi
        change (cyclicDftMatrix m ζ *ᵥ w) (r i) = 0
        simp only [Matrix.mulVec, dotProduct, cyclicDftMatrix_apply]
        have hsum_all : ∑ u : ZMod m, ζ ^ ((r i).val * u.val) * w u =
            ∑ u ∈ Finset.univ.image c, ζ ^ ((r i).val * u.val) * w u := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_
          have hn : u ∉ Set.range c := fun ⟨j, hj⟩ ↦
            hu (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
          have hwu : w u = 0 := Function.extend_apply' (f := c) x (0 : ZMod m → K) u hn
          rw [hwu, mul_zero]
        rw [hsum_all, Finset.sum_image (fun _ _ _ _ h ↦ hc h)]
        simpa [w, hc.extend_apply] using hi
      exact (Finset.card_le_card hsub).trans_eq <| by
        rw [Finset.card_compl, ZMod.card, Finset.card_image_of_injective _ hr, Finset.card_univ,
          Fintype.card_fin]
    have hkm : k ≤ m := by simpa using Fintype.card_le_of_injective r hr
    have hbound := hunc v hv_ne; rw [cyclicDftInv_mulVec_cyclicDftMatrix hζ] at hbound; omega

end HyperinvertibleUncertainty

section DonohoStark

private lemma exists_greedy_shift_points {K : Type*} [Field K] [DecidableEq K] {m : ℕ} [NeZero m]
    {v : ZMod m → K} (hv : v ≠ 0) {n : ℕ}
    (hn : n * (Finset.univ.filter fun t ↦ v t ≠ 0).card < m) :
    ∀ k ≤ n + 1, ∃ a y : Fin k → ZMod m,
      (∀ j : Fin k, v (y j - a j) ≠ 0) ∧ (∀ i j : Fin k, i < j → v (y j - a i) = 0) := by
  classical
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ZMod m, v t₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hv (funext hall)
  let Supp : Finset (ZMod m) := Finset.univ.filter fun t ↦ v t ≠ 0
  intro k hk; induction k with
  | zero => exact ⟨Fin.elim0, Fin.elim0, fun j ↦ j.elim0, fun i ↦ i.elim0⟩
  | succ k ih =>
    have hk_le : k ≤ n := Nat.le_of_succ_le_succ hk
    obtain ⟨a, y, ha_ne, ha_zero⟩ := ih (hk_le.trans (Nat.le_succ n))
    let B : Finset (ZMod m) := Finset.univ.biUnion fun i : Fin k ↦ Supp.image (· + a i)
    have hB_card : B.card < (Finset.univ : Finset (ZMod m)).card := by
      have hle : B.card ≤ k * Supp.card := Finset.card_biUnion_le.trans
        ((Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le).trans (by simp))
      simpa [ZMod.card] using hle.trans_lt ((Nat.mul_le_mul_right Supp.card hk_le).trans_lt hn)
    obtain ⟨z₀, -, hz₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hB_card
    have hz₀_zero : ∀ i : Fin k, v (z₀ - a i) = 0 := fun i ↦ by
      by_contra hne
      exact hz₀_not (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr
        ⟨z₀ - a i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, sub_add_cancel z₀ (a i)⟩⟩)
    refine ⟨Fin.snoc a (z₀ - t₀), Fin.snoc y z₀, fun j ↦ ?_, fun i j hij ↦ ?_⟩
    · refine Fin.lastCases (by simpa using ht₀) (fun j' ↦ by simpa using ha_ne j') j
    · refine Fin.lastCases (fun hi ↦ ?_) (fun j' hj' ↦ ?_) j hij
      · let i' : Fin k := ⟨i.1, Fin.lt_def.mp hi⟩
        rw [show i = i'.castSucc from Fin.ext rfl]; simpa using hz₀_zero i'
      · let i' : Fin k := ⟨i.1, Nat.lt_trans (Fin.lt_def.mp hj') j'.isLt⟩
        rw [show i = i'.castSucc from Fin.ext rfl]; simpa using ha_zero i' j' hj'

variable {K : Type*} [Field K] [DecidableEq K] {m : ℕ} [NeZero m] {ζ : K}

/-- **Multiplicative Donoho–Stark uncertainty principle**: over any field `K` possessing a
primitive `m`-th root of unity `ζ`, every nonzero `v : ZMod m → K` satisfies
`m ≤ |Supp v| * |Supp (cyclicDftInv m ζ v)|`. -/
theorem card_support_mul_card_support_cyclicDftInv_ge (hζ : IsPrimitiveRoot ζ m)
    {v : ZMod m → K} (hv : v ≠ 0) :
    m ≤ (Finset.univ.filter fun t ↦ v t ≠ 0).card *
      (Finset.univ.filter fun c ↦ cyclicDftInv m ζ v c ≠ 0).card := by
  classical
  by_contra! hlt
  let S : Finset (ZMod m) := Finset.univ.filter fun c ↦ cyclicDftInv m ζ v c ≠ 0
  let V : Submodule K (ZMod m → K) :=
    { carrier := {w : ZMod m → K | ∀ c ∉ S, cyclicDftInv m ζ w c = 0}
      zero_mem' := fun c _ ↦ by rw [cyclicDftInv_zero]; rfl
      add_mem' := fun hw₁ hw₂ c hc ↦ by
        rw [cyclicDftInv_add, Pi.add_apply, hw₁ c hc, hw₂ c hc, add_zero]
      smul_mem' := fun r w hw c hc ↦ by rw [cyclicDftInv_smul, Pi.smul_apply, hw c hc, smul_zero] }
  let eV : V ≃ₗ[K] (S → K) :=
    { toFun := fun w c ↦ cyclicDftInv m ζ w.1 c.1
      invFun := fun g ↦
        ⟨cyclicDftMatrix m ζ *ᵥ (fun c ↦ if hc : c ∈ S then g ⟨c, hc⟩ else 0), fun c hc ↦ by
          rw [cyclicDftInv_mulVec_cyclicDftMatrix hζ, dite_eq_right_of_eq_false (eq_false hc)]⟩
      left_inv := fun ⟨w, hw⟩ ↦ Subtype.ext <| by
        have hfun : (fun c ↦ if c ∈ S then cyclicDftInv m ζ w c else 0) =
            cyclicDftInv m ζ w := by ext c; split_ifs with hc; exacts [rfl, (hw c hc).symm]
        change cyclicDftMatrix m ζ *ᵥ (fun c ↦ if c ∈ S then cyclicDftInv m ζ w c else 0) = w
        rw [hfun, cyclicDftMatrix_mulVec_cyclicDftInv hζ]
      right_inv := fun g ↦ by
        ext ⟨c, hc⟩; dsimp
        rw [cyclicDftInv_mulVec_cyclicDftMatrix hζ, dite_eq_left_of_eq_true (eq_true hc)]
      map_add' := fun _ _ ↦ by ext ⟨c, hc⟩; dsimp; rw [cyclicDftInv_add]; rfl
      map_smul' := fun _ _ ↦ by ext ⟨c, hc⟩; dsimp; rw [cyclicDftInv_smul]; rfl }
  have hfin : Module.Finite K V := Module.Finite.equiv eV.symm
  have hfinrank : Module.finrank K V = S.card := by
    rw [eV.finrank_eq, Module.finrank_pi, Fintype.card_coe]
  obtain ⟨a, y, ha_ne, ha_zero⟩ :=
    exists_greedy_shift_points hv (mul_comm _ S.card ▸ hlt) (S.card + 1) le_rfl
  let u : Fin (S.card + 1) → V := fun i ↦
    ⟨fun t ↦ v (t - a i), fun c hc ↦ by
      rw [cyclicDftInv_translate hζ]
      have hvc : cyclicDftInv m ζ v c = 0 := by
        by_contra hne; exact hc (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hne⟩)
      rw [hvc, mul_zero]⟩
  have hli : LinearIndependent K u := by
    rw [Fintype.linearIndependent_iff]; intro coeff hsum; by_contra hne; push Not at hne
    obtain ⟨i₀, hi₀⟩ := hne
    let NZ : Finset (Fin (S.card + 1)) := Finset.univ.filter fun i ↦ coeff i ≠ 0
    have hNZ_ne : NZ.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
    let j₀ := NZ.max' hNZ_ne
    have hj₀_ne : coeff j₀ ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem NZ hNZ_ne)).2
    have heval := congrArg (fun x : V ↦ x.1 (y j₀)) hsum
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Submodule.coe_zero, Pi.zero_apply] at heval
    have hterm_zero : ∀ i : Fin (S.card + 1), i ≠ j₀ → coeff i * v (y j₀ - a i) = 0 := by
      intro i hij; rcases lt_or_gt_of_ne hij with hlt_ij | hgt_ij
      · rw [ha_zero i j₀ hlt_ij, mul_zero]
      · have hci : coeff i = 0 := by
          by_contra hci_ne
          exact not_le_of_gt hgt_ij
            (Finset.le_max' NZ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci_ne⟩))
        rw [hci, zero_mul]
    rw [Finset.sum_eq_single j₀ (fun i _ hi ↦ hterm_zero i hi)
      (fun hm ↦ absurd (Finset.mem_univ j₀) hm)] at heval
    exact (mul_eq_zero.mp heval).elim hj₀_ne (ha_ne j₀)
  have hle := hli.fintype_card_le_finrank; rw [Fintype.card_fin, hfinrank] at hle; omega

end DonohoStark

section Chebotarev

private lemma mvPolynomial_X_sub_X_dvd_of_eval_eq_zero {k : ℕ} (a b : Fin k) (hab : a ≠ b)
    (Q : MvPolynomial (Fin k) ℤ)
    (hQ : MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i ↦ if i = b then MvPolynomial.X a else MvPolynomial.X i) Q = 0) :
    (MvPolynomial.X b - MvPolynomial.X a : MvPolynomial (Fin k) ℤ) ∣ Q := by
  let ι := {i : Fin k // i ≠ b}
  let e : Fin k ≃ Option ι :=
    { toFun := fun i ↦ if h : i = b then none else some ⟨i, h⟩
      invFun := fun o ↦ o.elim b Subtype.val
      left_inv := fun i ↦ by by_cases h : i = b <;> simp [h]
      right_inv := fun o ↦ by cases o with | none => simp | some i => simp [i.2] }
  let Φ : MvPolynomial (Fin k) ℤ ≃ₐ[ℤ] Polynomial (MvPolynomial ι ℤ) :=
    (MvPolynomial.renameEquiv ℤ e).trans (MvPolynomial.optionEquivLeft ℤ ι)
  let r : MvPolynomial ι ℤ := MvPolynomial.X ⟨a, hab⟩
  have hΦ_xb : Φ (MvPolynomial.X b) = Polynomial.X := by simp [Φ, e]
  have hΦ_xa : Φ (MvPolynomial.X a) = Polynomial.C r := by simp [Φ, e, hab, r]
  let ψ : MvPolynomial ι ℤ →ₐ[ℤ] MvPolynomial (Fin k) ℤ :=
    MvPolynomial.aeval fun i : ι ↦ MvPolynomial.X i.1
  have hψ_inj : Function.Injective ψ := by
    have hψ_eq : ψ.toRingHom =
        (MvPolynomial.rename (R := ℤ) (Subtype.val : ι → Fin k)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro n; simp [ψ]
      · intro i; simp [ψ]
    change Function.Injective ψ.toRingHom
    rw [hψ_eq]; exact MvPolynomial.rename_injective Subtype.val Subtype.val_injective
  have hhom_eq : (ψ.comp ((Polynomial.aeval r).restrictScalars ℤ)).comp Φ.toAlgHom =
      MvPolynomial.aeval (fun i ↦ if i = b then MvPolynomial.X a else MvPolynomial.X i) := by
    apply MvPolynomial.algHom_ext; intro i; by_cases hib : i = b
    · subst hib; simp [hΦ_xb, ψ, r]
    · simp [Φ, e, hib, ψ]
  have hr_root : (Φ Q).eval r = 0 := by
    apply hψ_inj; rw [map_zero]
    rw [show ψ ((Φ Q).eval r) =
        ((ψ.comp ((Polynomial.aeval r).restrictScalars ℤ)).comp Φ.toAlgHom) Q by simp, hhom_eq]
    simpa [MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq] using hQ
  have hdvd : Polynomial.X - Polynomial.C r ∣ Φ Q := Polynomial.dvd_iff_isRoot.mpr hr_root
  rw [← hΦ_xb, ← hΦ_xa, ← map_sub] at hdvd; simpa using map_dvd Φ.symm hdvd

private lemma dvd_det_pow_of_subset {k : ℕ} (c : Fin k → ℕ) :
    ∀ s : Finset (Fin k × Fin k), (∀ p ∈ s, p.1 < p.2) →
      (∏ p ∈ s, (MvPolynomial.X p.2 - MvPolynomial.X p.1 : MvPolynomial (Fin k) ℤ)) ∣
        (Matrix.of fun i j : Fin k ↦ (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ c j).det := by
  classical
  intro s hs; induction s using Finset.induction with
  | empty => simp
  | @insert ab s hab_mem ih =>
    rcases ab with ⟨a, b⟩
    have hab : a < b := hs (a, b) (Finset.mem_insert_self _ _)
    have hs' : ∀ p ∈ s, p.1 < p.2 := fun p hp ↦ hs p (Finset.mem_insert_of_mem hp)
    obtain ⟨Q, hQ⟩ := ih hs'
    let σ : MvPolynomial (Fin k) ℤ →+* MvPolynomial (Fin k) ℤ :=
      MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i ↦ if i = b then MvPolynomial.X a else MvPolynomial.X i)
    have hP_zero : σ ((Matrix.of fun i j : Fin k ↦
        (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ c j).det) = 0 := by
      rw [RingHom.map_det]; exact Matrix.det_zero_of_row_eq hab.ne (funext fun j ↦ by simp [σ])
    have hQ_mul := congrArg σ hQ; rw [hP_zero, map_mul] at hQ_mul
    have hprod_ne :
        σ (∏ p ∈ s, (MvPolynomial.X p.2 - MvPolynomial.X p.1 : MvPolynomial (Fin k) ℤ)) ≠ 0 := by
      rw [map_prod, Finset.prod_ne_zero_iff]; intro p hp hzero
      have hind_eq := (MvPolynomial.X_inj _ _).mp (by
        rw [apply_ite MvPolynomial.X, apply_ite MvPolynomial.X]
        simpa [σ, sub_eq_zero] using hzero :
          (MvPolynomial.X (if p.2 = b then a else p.2) : MvPolynomial (Fin k) ℤ) =
            MvPolynomial.X (if p.1 = b then a else p.1))
      by_cases h2 : p.2 = b <;> by_cases h1 : p.1 = b
      · exact absurd (hs' p hp) (by omega)
      · simp only [h2, ↓reduceIte, h1] at hind_eq
        exact hab_mem (by rw [show (a, b) = p from Prod.ext hind_eq h2.symm]; exact hp)
      · simp only [h2, ↓reduceIte, h1] at hind_eq; exact absurd (hs' p hp) (by omega)
      · simp only [h2, ↓reduceIte, h1] at hind_eq; exact (hs' p hp).ne hind_eq.symm
    obtain ⟨Q', hQ'⟩ := mvPolynomial_X_sub_X_dvd_of_eval_eq_zero a b hab.ne Q
      ((mul_eq_zero.mp hQ_mul.symm).resolve_left hprod_ne)
    rw [Finset.prod_insert hab_mem]; exact ⟨Q', by rw [hQ, hQ']; ring⟩

private lemma prod_Ioi_lt_eq_prod_filter {k : ℕ} {R : Type*} [CommMonoid R]
    (f : Fin k → Fin k → R) :
    (∏ a : Fin k, ∏ b ∈ Finset.Ioi a, f a b) =
      ∏ p ∈ (Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 < p.2), f p.1 p.2 := by
  rw [Finset.prod_sigma']
  refine Finset.prod_bij (fun p _ ↦ (p.1, p.2)) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
    (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
  · cases p₁; cases p₂; cases h; rfl
  · refine ⟨⟨p.1, p.2⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and]
    exact (Finset.mem_filter.mp hp).2

private lemma X_dvd_one_add_X_pow_sub (u v : ℕ) :
    ∃ f : Polynomial ℤ,
      (1 + Polynomial.X : Polynomial ℤ) ^ u - (1 + Polynomial.X) ^ v = Polynomial.X * f ∧
        f.eval 0 = (u : ℤ) - (v : ℤ) := by
  let p : Polynomial ℤ := (1 + Polynomial.X) ^ u - (1 + Polynomial.X) ^ v
  obtain ⟨f, hf⟩ := Polynomial.dvd_iff_isRoot.mpr (by simp [p] : p.eval 0 = 0)
  rw [map_zero, sub_zero] at hf; refine ⟨f, hf, ?_⟩
  have hf_d := congrArg Polynomial.derivative hf
  rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul] at hf_d
  have hderiv : Polynomial.derivative p = (u : Polynomial ℤ) * (1 + Polynomial.X) ^ (u - 1) -
      (v : Polynomial ℤ) * (1 + Polynomial.X) ^ (v - 1) := by simp [p, Polynomial.derivative_pow]
  rw [hderiv] at hf_d
  simpa using (congrArg (Polynomial.eval (0 : ℤ)) hf_d).symm

private lemma exists_poly_factor_det_pow {k : ℕ} (c : Fin k → ℕ) :
    ∃ Q : MvPolynomial (Fin k) ℤ,
      (Matrix.of fun i j : Fin k ↦ (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ c j).det =
        (∏ a : Fin k, ∏ b ∈ Finset.Ioi a, (MvPolynomial.X b - MvPolynomial.X a)) * Q ∧
      (∏ a : Fin k, ∏ b ∈ Finset.Ioi a, ((c b : ℤ) - (c a : ℤ))) =
        (∏ a : Fin k, ∏ b ∈ Finset.Ioi a, ((b : ℤ) - (a : ℤ))) *
          MvPolynomial.eval (fun _ ↦ (1 : ℤ)) Q := by
  classical
  obtain ⟨Q, hQ⟩ := dvd_det_pow_of_subset c
    (Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 < p.2)
    (fun _ hp ↦ (Finset.mem_filter.mp hp).2)
  rw [← prod_Ioi_lt_eq_prod_filter (fun a b ↦ (MvPolynomial.X b - MvPolynomial.X a))] at hQ
  refine ⟨Q, hQ, ?_⟩
  let φ : MvPolynomial (Fin k) ℤ →ₐ[ℤ] Polynomial ℤ :=
    MvPolynomial.aeval fun i ↦ (1 + Polynomial.X : Polynomial ℤ) ^ i.val
  have hφ := congrArg φ hQ
  have hlhs :
      φ (Matrix.of fun i j : Fin k ↦ (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ c j).det =
        (Matrix.vandermonde fun j : Fin k ↦ (1 + Polynomial.X : Polynomial ℤ) ^ c j).det := by
    change φ.toRingHom _ = _; rw [RingHom.map_det, ← Matrix.det_transpose]
    congr 1; ext j i; simp [φ, Matrix.vandermonde, ← pow_mul, mul_comm]
  rw [hlhs, Matrix.det_vandermonde, map_mul] at hφ
  simp_rw [map_prod, map_sub] at hφ
  choose f_num hf_num hf_num_eval using fun a b : Fin k ↦ X_dvd_one_add_X_pow_sub (c b) (c a)
  choose f_den hf_den hf_den_eval using fun a b : Fin k ↦ X_dvd_one_add_X_pow_sub b.val a.val
  let N : ℕ := ∑ a : Fin k, (Finset.Ioi a).card
  have hsplit (g : Fin k → Fin k → Polynomial ℤ) :
      (∏ a : Fin k, ∏ b ∈ Finset.Ioi a, (Polynomial.X * g a b)) =
        Polynomial.X ^ N * ∏ a : Fin k, ∏ b ∈ Finset.Ioi a, g a b := by
    simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]; rfl
  have hden : (∏ a : Fin k, ∏ b ∈ Finset.Ioi a, (φ (MvPolynomial.X b) - φ (MvPolynomial.X a))) =
      Polynomial.X ^ N * ∏ a : Fin k, ∏ b ∈ Finset.Ioi a, f_den a b := by
    simp_rw [φ, MvPolynomial.aeval_X]
    exact (Finset.prod_congr rfl fun a _ ↦
      Finset.prod_congr rfl fun b _ ↦ hf_den a b).trans (hsplit f_den)
  have hnum : (∏ a : Fin k, ∏ b ∈ Finset.Ioi a,
        ((1 + Polynomial.X : Polynomial ℤ) ^ c b - (1 + Polynomial.X) ^ c a)) =
      Polynomial.X ^ N * ∏ a : Fin k, ∏ b ∈ Finset.Ioi a, f_num a b :=
    (Finset.prod_congr rfl fun a _ ↦
      Finset.prod_congr rfl fun b _ ↦ hf_num a b).trans (hsplit f_num)
  rw [hden, hnum, mul_assoc] at hφ
  have hev0 := congrArg (Polynomial.eval (0 : ℤ))
    (mul_left_cancel₀ (pow_ne_zero N (Polynomial.X_ne_zero (R := ℤ))) hφ)
  simp only [Polynomial.eval_mul, Polynomial.eval_prod] at hev0
  have hQ0 : Polynomial.eval 0 (φ Q) = MvPolynomial.eval (fun _ ↦ (1 : ℤ)) Q := by
    have heq : (Polynomial.aeval (0 : ℤ)).comp φ = MvPolynomial.aeval (fun _ : Fin k ↦ (1 : ℤ)) :=
      MvPolynomial.algHom_ext fun i ↦ by simp [φ]
    simpa [MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq, Polynomial.aeval_def] using
      AlgHom.congr_fun heq Q
  simpa only [hf_num_eval, hf_den_eval, hQ0] using hev0

private lemma exists_isIntegral_mul_sub_eval_one {K : Type*} [Field K] {k : ℕ}
    {ζ : K} (hζ_int : IsIntegral ℤ ζ) (e : Fin k → ℕ) (R : MvPolynomial (Fin k) ℤ) :
    ∃ α : K, IsIntegral ℤ α ∧
      MvPolynomial.aeval (fun i ↦ ζ ^ e i) R -
          ((MvPolynomial.eval (fun _ ↦ (1 : ℤ)) R : ℤ) : K) = (ζ - 1) * α := by
  induction R using MvPolynomial.induction_on with
  | C a => exact ⟨0, isIntegral_zero, by simp⟩
  | add p q hp hq =>
    obtain ⟨α, hα, hp_eq⟩ := hp; obtain ⟨β, hβ, hq_eq⟩ := hq
    exact ⟨α + β, hα.add hβ, by simp only [map_add, Int.cast_add]; linear_combination hp_eq + hq_eq⟩
  | mul_X p i hp =>
    obtain ⟨α, hα, hp_eq⟩ := hp
    refine ⟨α * ζ ^ e i + (MvPolynomial.eval (fun _ ↦ (1 : ℤ)) p : ℤ) *
        ∑ j ∈ Finset.range (e i), ζ ^ j,
      (hα.mul (hζ_int.pow _)).add
        (IsIntegral.mul isIntegral_algebraMap (IsIntegral.sum _ fun j _ ↦ hζ_int.pow j)), ?_⟩
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, mul_one]
    linear_combination ζ ^ e i * hp_eq +
      (MvPolynomial.eval (fun _ ↦ (1 : ℤ)) p : K) * (geom_sum_mul ζ (e i)).symm

/-- **Chebotarev's theorem on prime-order cyclic DFT matrices**: for any prime `q`, any primitive
`q`-th root of unity `ω` in a characteristic-zero integral domain `A`, and any injective tuples
`r c : Fin k → ZMod q`, the `k × k` submatrix `(cyclicDftMatrix q ω).submatrix r c` has nonzero
determinant. -/
theorem det_submatrix_cyclicDftMatrix_ne_zero_of_isPrimitiveRoot
    {q k : ℕ} [hp : Fact q.Prime] {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    {ω : A} (hω : IsPrimitiveRoot ω q) {r c : Fin k → ZMod q}
    (hr : Function.Injective r) (hc : Function.Injective c) :
    ((cyclicDftMatrix q ω).submatrix r c).det ≠ 0 := by
  have hq_prime : q.Prime := hp.out
  intro hdet
  obtain ⟨Q, hQ_eq, hQ_eval⟩ := exists_poly_factor_det_pow (fun j : Fin k ↦ (c j).val)
  let F : Polynomial ℤ :=
    (Matrix.of fun i j : Fin k ↦ (Polynomial.X : Polynomial ℤ) ^ ((r i).val * (c j).val)).det
  have hF_ω : Polynomial.aeval ω F = 0 := by
    have hmap : ((Matrix.of fun i j : Fin k ↦
          (Polynomial.X : Polynomial ℤ) ^ ((r i).val * (c j).val)).map
        (Polynomial.aeval (R := ℤ) ω).toRingHom).det =
        ((cyclicDftMatrix q ω).submatrix r c).det := by congr 1; ext i j; simp
    rw [← hdet, ← hmap]; exact RingHom.map_det (Polynomial.aeval (R := ℤ) ω).toRingHom _
  have hcyc_dvd : Polynomial.cyclotomic q ℤ ∣ F :=
    (hω.aeval_eq_zero_iff_cyclotomic_int_dvd hq_prime.ne_zero F).mp hF_ω
  have : IsCyclotomicExtension {q} ℚ (CyclotomicField q ℚ) :=
    CyclotomicField.isCyclotomicExtension q ℚ
  let ζ : CyclotomicField q ℚ := IsCyclotomicExtension.zeta q ℚ (CyclotomicField q ℚ)
  have hζ : IsPrimitiveRoot ζ q := IsCyclotomicExtension.zeta_spec q ℚ (CyclotomicField q ℚ)
  have hF_ζ : Polynomial.aeval ζ F = 0 :=
    (hζ.aeval_eq_zero_iff_cyclotomic_int_dvd hq_prime.ne_zero F).mpr hcyc_dvd
  have hF_mv : Polynomial.aeval ζ F = MvPolynomial.aeval (fun i ↦ ζ ^ (r i).val)
      (Matrix.of fun i j : Fin k ↦
        (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ (c j).val).det := by
    change (Polynomial.aeval (R := ℤ) ζ).toRingHom F =
      (MvPolynomial.aeval (fun i ↦ ζ ^ (r i).val)).toRingHom _
    rw [RingHom.map_det, RingHom.map_det]; congr 1; ext i j; simp [← pow_mul]
  rw [hF_mv, hQ_eq, map_mul] at hF_ζ; simp_rw [map_prod] at hF_ζ
  have hprod_ne : (∏ a : Fin k, ∏ b ∈ Finset.Ioi a, MvPolynomial.aeval (fun i ↦ ζ ^ (r i).val)
      (MvPolynomial.X b - MvPolynomial.X a : MvPolynomial (Fin k) ℤ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro a _; rw [Finset.prod_ne_zero_iff]; intro b hb
    simp only [map_sub, MvPolynomial.aeval_X, sub_ne_zero]
    exact fun heq ↦ (Finset.mem_Ioi.mp hb).ne' (hr (ZMod.val_injective q (hζ.injOn_pow
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt (r b))))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt (r a)))) heq)))
  have hQ_ζ : MvPolynomial.aeval (fun i ↦ ζ ^ (r i).val) Q = 0 :=
    (mul_eq_zero.mp hF_ζ).resolve_left hprod_ne
  let M : ℤ := MvPolynomial.eval (fun _ ↦ (1 : ℤ)) Q
  have hM_ndvd : ¬ (q : ℤ) ∣ M := by
    intro hqM
    have hq_lhs : (q : ℤ) ∣ ∏ a : Fin k, ∏ b ∈ Finset.Ioi a,
        (((c b).val : ℤ) - ((c a).val : ℤ)) := by rw [hQ_eval]; exact dvd_mul_of_dvd_right hqM _
    have hp_int : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq_prime
    rw [Prime.dvd_finsetProd_iff hp_int] at hq_lhs; obtain ⟨a, _, ha⟩ := hq_lhs
    rw [Prime.dvd_finsetProd_iff hp_int] at ha; obtain ⟨b, hb, hdvd⟩ := ha
    have hne : (c b).val ≠ (c a).val := fun h ↦
      (Finset.mem_Ioi.mp hb).ne (hc (ZMod.val_injective q h)).symm
    have hpos : 0 < (((c b).val : ℤ) - ((c a).val : ℤ)).natAbs :=
      Int.natAbs_pos.mpr (sub_ne_zero.mpr (Nat.cast_injective.ne hne))
    have hlt : (((c b).val : ℤ) - ((c a).val : ℤ)).natAbs < q := by
      have ha_lt := ZMod.val_lt (c a); have hb_lt := ZMod.val_lt (c b); omega
    exact not_le_of_gt hlt (Nat.le_of_dvd hpos (Int.ofNat_dvd_left.mp hdvd))
  obtain ⟨α, hα_int, hα_eq⟩ :=
    exists_isIntegral_mul_sub_eval_one (hζ.isIntegral hq_prime.pos) (fun i ↦ (r i).val) Q
  have hM_eq : (M : CyclotomicField q ℚ) = (ζ - 1) * (-α) := by
    erw [hQ_ζ, zero_sub] at hα_eq
    have hneg : -(M : CyclotomicField q ℚ) = (ζ - 1) * α := hα_eq
    linear_combination -hneg
  have hM_dvd : (q : ℤ) ∣ M := by
    let _ : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
    obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hα_int.neg)
    have hnorm := congrArg (Algebra.norm ℚ) hM_eq
    have hirr : Irreducible (Polynomial.cyclotomic q ℚ) :=
      Polynomial.cyclotomic.irreducible_rat hq_prime.pos
    have hfin : Module.finrank ℚ (CyclotomicField q ℚ) = q - 1 := by
      rw [IsCyclotomicExtension.finrank (CyclotomicField q ℚ) hirr, Nat.totient_prime hq_prime]
    by_cases hq2 : q = 2
    · subst hq2; rw [hζ.eq_neg_one_of_two_right] at hnorm
      rw [show (M : CyclotomicField 2 ℚ) = algebraMap ℚ (CyclotomicField 2 ℚ) (M : ℚ) from rfl,
        Algebra.norm_algebraMap, map_mul,
        show (-1 - 1 : CyclotomicField 2 ℚ) = algebraMap ℚ (CyclotomicField 2 ℚ) (-2 : ℚ) by
          norm_num,
        Algebra.norm_algebraMap, hfin, show (2 - 1 : ℕ) = 1 from rfl, pow_one, pow_one] at hnorm
      have hM_int : M = -(2 * n) := Int.cast_injective (α := ℚ) (by simpa [← hn] using hnorm)
      exact ⟨-n, by push_cast; linarith⟩
    · rw [show (M : CyclotomicField q ℚ) = algebraMap ℚ (CyclotomicField q ℚ) (M : ℚ) from rfl,
        Algebra.norm_algebraMap, map_mul, hζ.norm_sub_one_of_prime_ne_two' hirr hq2, hfin] at hnorm
      exact (Nat.prime_iff_prime_int.mp hq_prime).dvd_of_dvd_pow
        ⟨n, Int.cast_injective (α := ℚ) (by simpa [← hn] using hnorm)⟩
  exact hM_ndvd hM_dvd

/-- `Finset`-indexed form of Chebotarev's theorem for prime-order cyclic DFT matrices over
characteristic-zero integral domains. -/
theorem det_submatrix_finset_cyclicDftMatrix_ne_zero_of_isPrimitiveRoot
    {q : ℕ} [Fact q.Prime] {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    {ω : A} (hω : IsPrimitiveRoot ω q) {s t : Finset (ZMod q)}
    (hst : Fintype.card s = Fintype.card t) :
    ((cyclicDftMatrix q ω).submatrix (fun i : s ↦ i.1)
      (fun j : s ↦ (Fintype.equivOfCardEq hst j).1)).det ≠ 0 :=
  (Matrix.isHyperinvertible_iff_finset_card _).mp
    (fun _ _ _ hr hc ↦ det_submatrix_cyclicDftMatrix_ne_zero_of_isPrimitiveRoot hω hr hc) s t hst

/-- Prime-order cyclic DFT matrices over characteristic-zero integral domains are
hyperinvertible. -/
theorem isHyperinvertible_cyclicDftMatrix_of_isPrimitiveRoot
    {q : ℕ} [Fact q.Prime] {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    {ω : A} (hω : IsPrimitiveRoot ω q) : Matrix.IsHyperinvertible (cyclicDftMatrix q ω) :=
  fun _ _ _ hr hc ↦ det_submatrix_cyclicDftMatrix_ne_zero_of_isPrimitiveRoot hω hr hc

/-- **Tao's prime-order additive uncertainty principle**: for any prime `q`, any primitive `q`-th
root of unity `ω` in a characteristic-zero field `K`, and any nonzero `v : ZMod q → K`,
`q + 1 ≤ |Supp v| + |Supp (cyclicDftInv q ω v)|`. -/
theorem prime_add_one_le_card_support_add_card_support_cyclicDftInv
    {q : ℕ} [Fact q.Prime] {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {ω : K} (hω : IsPrimitiveRoot ω q) {v : ZMod q → K} (hv : v ≠ 0) :
    q + 1 ≤ (Finset.univ.filter fun t ↦ v t ≠ 0).card +
      (Finset.univ.filter fun c ↦ cyclicDftInv q ω v c ≠ 0).card :=
  (isHyperinvertible_cyclicDftMatrix_iff hω).mp
    (isHyperinvertible_cyclicDftMatrix_of_isPrimitiveRoot hω) v hv

end Chebotarev

end ZMod

namespace Complex

/-- **Complex Chebotarev hyperinvertibility**: for any prime `q`, every square submatrix of the
complex prime-order Fourier matrix `(Complex.exp (2 * π * I / q)) ^ (t.val * c.val)` is
nonsingular. -/
theorem det_submatrix_fourierMatrix_ne_zero {q k : ℕ} [hp : Fact q.Prime]
    {r c : Fin k → ZMod q} (hr : Function.Injective r) (hc : Function.Injective c) :
    ((ZMod.cyclicDftMatrix q (Complex.exp (2 * Real.pi * Complex.I / q))).submatrix r c).det ≠
      0 :=
  ZMod.det_submatrix_cyclicDftMatrix_ne_zero_of_isPrimitiveRoot
    (Complex.isPrimitiveRoot_exp q hp.out.ne_zero) hr hc

/-- **Inverse-root complex Chebotarev hyperinvertibility**: every square submatrix of the complex
Fourier matrix with root `Complex.exp (-2 * π * I / q)` is nonsingular. -/
theorem det_submatrix_inv_fourierMatrix_ne_zero {q k : ℕ} [hp : Fact q.Prime]
    {r c : Fin k → ZMod q} (hr : Function.Injective r) (hc : Function.Injective c) :
    ((ZMod.cyclicDftMatrix q (Complex.exp (-2 * Real.pi * Complex.I / q))).submatrix r c).det ≠
      0 := by
  rw [show Complex.exp (-2 * Real.pi * Complex.I / q) =
      (Complex.exp (2 * Real.pi * Complex.I / q))⁻¹ by rw [← Complex.exp_neg]; congr 1; ring]
  exact ZMod.det_submatrix_cyclicDftMatrix_ne_zero_of_isPrimitiveRoot
    (Complex.isPrimitiveRoot_exp q hp.out.ne_zero).inv hr hc

end Complex

namespace ZMod

section Witnesses

local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

local instance instFactPrimeTwentyThree : Fact (Nat.Prime 23) := ⟨by decide⟩

/-- At `q = 3` and `p = 7`, `2 : ZMod 7` is a primitive `3`-rd root of unity. -/
theorem isPrimitiveRoot_two_zmod_seven : IsPrimitiveRoot (2 : ZMod 7) 3 := by
  rw [IsPrimitiveRoot.iff_def]; refine ⟨by decide, fun l hl ↦ ?_⟩
  have hmod : (2 : ZMod 7) ^ (l % 3) = 1 :=
    (pow_eq_pow_mod l (by decide : (2 : ZMod 7) ^ 3 = 1)).symm.trans hl
  have hlt : l % 3 < 3 := Nat.mod_lt l (by decide)
  interval_cases h : l % 3
  · exact Nat.dvd_of_mod_eq_zero h
  · exfalso; revert hmod; decide
  · exfalso; revert hmod; decide

/-- Positive witness in positive characteristic (`q = 3, p = 7`):
`PaperLib.ZMod.cyclicDftMatrix 3 2` is hyperinvertible over `ZMod 7`. -/
theorem isHyperinvertible_cyclicDftMatrix_three_zmod_seven :
    Matrix.IsHyperinvertible (cyclicDftMatrix 3 (2 : ZMod 7)) := by
  intro k r c hr hc
  have hk_le : k ≤ 3 := by simpa using Fintype.card_le_of_injective r hr
  interval_cases k
  · simp
  · rw [Matrix.det_unique]; exact pow_ne_zero _ (by decide)
  · rw [Matrix.det_fin_two]
    have hpair (a b x y : ZMod 3) (hab : a ≠ b) (hxy : x ≠ y) :
        (2 : ZMod 7) ^ (a.val * x.val) * (2 : ZMod 7) ^ (b.val * y.val) -
          (2 : ZMod 7) ^ (a.val * y.val) * (2 : ZMod 7) ^ (b.val * x.val) ≠ 0 := by
      revert a b x y hab hxy; decide
    exact hpair (r 0) (r 1) (c 0) (c 1) (hr.ne (by decide)) (hc.ne (by decide))
  · let er := Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card r).mpr ⟨hr, by simp⟩)
    let ec := Equiv.ofBijective c ((Fintype.bijective_iff_injective_and_card c).mpr ⟨hc, by simp⟩)
    let e0 : ZMod 3 ≃ Fin 3 := Equiv.refl (Fin 3)
    let M0 : Matrix (Fin 3) (Fin 3) (ZMod 7) := Matrix.of fun i j ↦ (2 : ZMod 7) ^ (i.val * j.val)
    let σr : Equiv.Perm (Fin 3) := er.trans e0
    let σc : Equiv.Perm (Fin 3) := ec.trans e0
    have hsub : (cyclicDftMatrix 3 (2 : ZMod 7)).submatrix r c =
        (M0.submatrix σr id).submatrix id σc := by
      ext i j; simp [M0, σr, σc, er, ec, e0]; rfl
    rw [hsub, Matrix.det_permute', Matrix.det_permute]
    refine mul_ne_zero (((Equiv.Perm.sign σc).isUnit.map (Int.castRingHom (ZMod 7))).ne_zero)
      (mul_ne_zero (((Equiv.Perm.sign σr).isUnit.map (Int.castRingHom (ZMod 7))).ne_zero) ?_)
    rw [Matrix.det_fin_three]; decide

/-- Positive uncertainty witness at `(q = 3, p = 7)`: every nonzero `v : ZMod 3 → ZMod 7`
satisfies `4 ≤ |Supp v| + |Supp (cyclicDftInv 3 2 v)|`. -/
theorem four_le_card_support_add_card_support_cyclicDftInv_zmod_seven
    {v : ZMod 3 → ZMod 7} (hv : v ≠ 0) :
    4 ≤ (Finset.univ.filter fun t ↦ v t ≠ 0).card +
      (Finset.univ.filter fun c ↦ cyclicDftInv 3 (2 : ZMod 7) v c ≠ 0).card :=
  (isHyperinvertible_cyclicDftMatrix_iff isPrimitiveRoot_two_zmod_seven).mp
    isHyperinvertible_cyclicDftMatrix_three_zmod_seven v hv

/-- At `q = 11` and `p = 23`, `2 : ZMod 23` is a primitive `11`-th root of unity. -/
theorem isPrimitiveRoot_two_zmod_twentyThree : IsPrimitiveRoot (2 : ZMod 23) 11 := by
  rw [IsPrimitiveRoot.iff_def]; refine ⟨by decide, fun l hl ↦ ?_⟩
  have hmod : (2 : ZMod 23) ^ (l % 11) = 1 :=
    (pow_eq_pow_mod l (by decide : (2 : ZMod 23) ^ 11 = 1)).symm.trans hl
  have hlt : l % 11 < 11 := Nat.mod_lt l (by decide)
  interval_cases h : l % 11
  · exact Nat.dvd_of_mod_eq_zero h
  all_goals (exfalso; revert hmod; decide)

/-- Zhang's sharpness witness signal on `ZMod 11 → ZMod 23`, given by evaluating
`1 + 7 * X + 15 * X ^ 3` at `(2 : ZMod 23) ^ t.val`. -/
def zhangSignal (t : ZMod 11) : ZMod 23 :=
  1 + 7 * (2 : ZMod 23) ^ t.val + 15 * (2 : ZMod 23) ^ (3 * t.val)

/-- Definitional equality for `PaperLib.ZMod.zhangSignal`. -/
theorem zhangSignal_def :
    zhangSignal = fun t : ZMod 11 ↦
      1 + 7 * (2 : ZMod 23) ^ t.val + 15 * (2 : ZMod 23) ^ (3 * t.val) := (rfl)

/-- Pointwise evaluation of `PaperLib.ZMod.zhangSignal`. -/
@[simp, grind =]
theorem zhangSignal_apply (t : ZMod 11) :
    zhangSignal t = 1 + 7 * (2 : ZMod 23) ^ t.val + 15 * (2 : ZMod 23) ^ (3 * t.val) := (rfl)

/-- `PaperLib.ZMod.zhangSignal` is nonzero (e.g. `zhangSignal 1 = 13 ≠ 0`). -/
theorem zhangSignal_ne_zero : zhangSignal ≠ 0 := fun h ↦ by
  have h1 := congrFun h 1; revert h1; decide

/-- Exact support and uncertainty counts for `PaperLib.ZMod.zhangSignal` (`8 + 3 = 11 < 12`, while
`11 ≤ 8 * 3`): `1 + 7 X + 15 X ^ 3` vanishes at `t ∈ {0, 2, 6}` modulo `11`, violating additive
prime-order uncertainty in characteristic `23`. -/
theorem card_support_add_card_support_cyclicDftInv_zhangSignal :
    (Finset.univ.filter fun t ↦ zhangSignal t ≠ 0).card = 8 ∧
      (Finset.univ.filter fun c ↦ cyclicDftInv 11 (2 : ZMod 23) zhangSignal c ≠ 0).card = 3 ∧
      (Finset.univ.filter fun t ↦ zhangSignal t ≠ 0).card +
        (Finset.univ.filter fun c ↦ cyclicDftInv 11 (2 : ZMod 23) zhangSignal c ≠ 0).card = 11 ∧
      11 ≤ (Finset.univ.filter fun t ↦ zhangSignal t ≠ 0).card *
        (Finset.univ.filter fun c ↦ cyclicDftInv 11 (2 : ZMod 23) zhangSignal c ≠ 0).card := by
  let f : Polynomial (ZMod 23) := 1 + 7 * Polynomial.X + 15 * Polynomial.X ^ 3
  have hf_deg : f.degree < (11 : ℕ) := (Polynomial.degree_add_le _ _).trans_lt <| max_lt
    ((Polynomial.degree_add_le _ _).trans_lt <| max_lt
      (Polynomial.degree_one_le.trans_lt (by decide))
      ((Polynomial.degree_C_mul_X_le 7).trans_lt (by decide)))
    ((Polynomial.degree_C_mul_X_pow_le 3 15).trans_lt (by decide))
  have hinv (c : ZMod 11) : cyclicDftInv 11 (2 : ZMod 23) zhangSignal c = f.coeff c.val :=
    (Polynomial.coeff_eq_cyclicDftInv_of_eval_eq isPrimitiveRoot_two_zmod_twentyThree hf_deg
      (fun t ↦ by simp [f, zhangSignal_apply, pow_mul, mul_comm 3 t.val]) c).symm
  have hsupp_time : (Finset.univ.filter fun t : ZMod 11 ↦ zhangSignal t ≠ 0).card = 8 := by decide
  have hsupp_freq :
      (Finset.univ.filter fun c : ZMod 11 ↦ cyclicDftInv 11 (2 : ZMod 23) zhangSignal c ≠ 0).card =
        3 := by
    simp_rw [hinv, show ∀ c : ZMod 11, f.coeff c.val =
      (if c.val = 0 then (1 : ZMod 23) else 0) + (if c.val = 1 then 7 else 0) +
        (if c.val = 3 then 15 else 0) from fun c ↦ by
      simp [f, Polynomial.coeff_X, Polynomial.coeff_one, Polynomial.coeff_ofNat_mul,
        Polynomial.coeff_X_pow, eq_comm]]
    decide
  refine ⟨hsupp_time, hsupp_freq, ?_, ?_⟩
  · rw [hsupp_time, hsupp_freq]
  · rw [hsupp_time, hsupp_freq]; decide

/-- Negative sharpness witness in positive characteristic (`q = 11, p = 23`):
`PaperLib.ZMod.cyclicDftMatrix 11 (2 : ZMod 23)` is not hyperinvertible. -/
theorem not_isHyperinvertible_cyclicDftMatrix_eleven_zmod_twentyThree :
    ¬ Matrix.IsHyperinvertible (cyclicDftMatrix 11 (2 : ZMod 23)) := by
  intro hhyp
  have hbound := (isHyperinvertible_cyclicDftMatrix_iff isPrimitiveRoot_two_zmod_twentyThree).mp
    hhyp zhangSignal zhangSignal_ne_zero
  have hadd := card_support_add_card_support_cyclicDftInv_zhangSignal.2.2.1
  omega

end Witnesses

end ZMod

end PaperLib
