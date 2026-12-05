module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Split-Place Unitary Similitude Descent and Polarized Conjugate Self-Duality

At a finite place `v` of a totally real field `F⁺` splitting as `v = w w̄` in a CM quadratic
extension `E / F⁺`, the local CM algebra `E ⊗_{F⁺} F⁺_v` decomposes as `E_w × E_{w̄} ≅ R × R`
with complex conjugation acting by the coordinate swap `(x, y) ↦ (y, x)`. Following Shin (2011,
*Annals of Mathematics* 173, Sections 2.1 and 3.1–3.4, Theorem 1.2(i)–(ii)) and Caraiani (2012,
*Duke Mathematical Journal* 161, Section 2.1), this module develops the unconditional algebraic
and spectral descent of the local similitude unitary group and polarized local parameters under
standard Lean axioms:

1. **Split `σ`-Hermitian pairings**: On `Rⁿ × Rⁿ`, `splitHermitianForm` is `σ`-Hermitian and
   sesquilinear, and `(g₁, g₂)` preserves the standard split pairing with multiplier `c` iff
   `g₁ᵀ * g₂ = c • 1`.
2. **Split similitude unitary group isomorphism**: `SplitUnitarySimilitude R n` has automatic
   unit determinants `det g₁ * det g₂ = c ^ n`, explicit group structure, exact isomorphism
   `SplitUnitarySimilitude R n ≃* GL (Fin n) R × Rˣ`, and CM swap `cmSwapEquiv`.
3. **Polarized `(w, w̄)` Satake and Frobenius duality**: Under `harrisTaylorTwist` (`q > 0`),
   `α_{w̄,i} = α_{w,i}⁻¹` holds iff `β_{w̄,i} = q^(n - 1) β_{w,i}⁻¹`, with Weil weight-`(n - 1)`
   complex-conjugate purity when `‖α_{w,i}‖ = 1`.
4. **Characteristic polynomial, Euler factor, trace, and determinant reciprocity**: On any
   `SplitPolarizedFrobenius R n`, we prove `charpolyRev` duality, field Euler factor reciprocity,
   trace duality `Tr(Φ_{w̄}^r) = q^(r(n - 1)) Tr(Φ_w^(-r))`, and
   `det Φ_w * det Φ_{w̄} = q^(n(n - 1))`.
5. **Concrete non-diagonal producers and sharpness**: Rank-`2` and rank-`3` witnesses for every
   structure and predicate, plus sharpness counterexamples for `(g, c • g⁻¹)` and `q ^ n`.

## Main declarations

All declarations reside in
`GaloisRepresentations.SplitPlaceCompatibility.SplitPrimeDescent`:
- `PreservesSplitPairing`, `preservesSplitPairing_iff_transpose_mul_eq`
- `SplitUnitarySimilitude`, `SplitUnitarySimilitude.equivGLProdUnits`,
  `SplitUnitarySimilitude.cmSwapEquiv`
- `harrisTaylorTwist`, `isConjugateDualSatake_iff_isPolarizedFrobenius`,
  `tempered_polarized_conj_duality`
- `SplitPolarizedFrobenius`, `SplitPolarizedFrobenius.charpolyRev_phiWBar`,
  `SplitPolarizedFrobenius.trace_zpow_phiWBar`, `det_one_sub_smul_polarized_reciprocity`
- `not_preservesSplitPairing_naive_inv_two`, `harrisTaylor_not_unshifted_exponent`
-/

@[expose] public section

namespace GaloisRepresentations.SplitPlaceCompatibility.SplitPrimeDescent
universe u

/-! ### 1. Split CM-Algebra Involution and Sesquilinear Hermitian Pairings -/

section SplitSwap
variable {R : Type u}

/-- Coordinate-swap involution `(x, y) ↦ (y, x)` on the split quadratic algebra `R × R`. -/
def cmRingSwap (x : R × R) : R × R := (x.2, x.1)

/-- Definitional expansion of `cmRingSwap`. -/
theorem cmRingSwap_def (x : R × R) : cmRingSwap x = (x.2, x.1) := rfl

/-- First coordinate of `cmRingSwap`. -/
theorem cmRingSwap_fst (x : R × R) : (cmRingSwap x).1 = x.2 := rfl

/-- Second coordinate of `cmRingSwap`. -/
theorem cmRingSwap_snd (x : R × R) : (cmRingSwap x).2 = x.1 := rfl

/-- `cmRingSwap` is an involution on `R × R`. -/
@[simp]
theorem cmRingSwap_cmRingSwap (x : R × R) : cmRingSwap (cmRingSwap x) = x := by
  cases x
  rfl
end SplitSwap

section SplitPairing
/-- Ring automorphism bundling the coordinate-swap CM involution on `R × R`. -/
def cmRingSwapEquiv (R : Type u) [CommRing R] : (R × R) ≃+* (R × R) where
  toFun := cmRingSwap
  invFun := cmRingSwap
  left_inv := cmRingSwap_cmRingSwap
  right_inv := cmRingSwap_cmRingSwap
  map_mul' x y := by
    cases x
    cases y
    rfl
  map_add' x y := by
    cases x
    cases y
    rfl

/-- Definitional underlying map of `cmRingSwapEquiv`. -/
theorem cmRingSwapEquiv_def {R : Type u} [CommRing R] (x : R × R) :
    cmRingSwapEquiv R x = cmRingSwap x := rfl

variable {R : Type u} [CommRing R] {n : ℕ}

/-- Split `σ`-Hermitian form on `(Fin n → R) × (Fin n → R)` attached to a form matrix `J`,
valued in the split quadratic algebra `R × R`. -/
def splitHermitianForm (J : Matrix (Fin n) (Fin n) R) (u v : (Fin n → R) × (Fin n → R)) : R × R :=
  (dotProduct u.1 (J.mulVec v.2), dotProduct u.2 (J.transpose.mulVec v.1))

/-- Definitional expansion of `splitHermitianForm`. -/
theorem splitHermitianForm_def (J : Matrix (Fin n) (Fin n) R) (u v : (Fin n → R) × (Fin n → R)) :
    splitHermitianForm J u v =
      (dotProduct u.1 (J.mulVec v.2), dotProduct u.2 (J.transpose.mulVec v.1)) := rfl

private lemma dotProduct_transpose_mulVec_eq (J : Matrix (Fin n) (Fin n) R) (x y : Fin n → R) :
    dotProduct x (J.transpose.mulVec y) = dotProduct y (J.mulVec x) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

/-- `σ`-Hermitian symmetry of `splitHermitianForm J` with respect to `cmRingSwap`. -/
@[simp]
theorem cmRingSwap_splitHermitianForm (J : Matrix (Fin n) (Fin n) R)
    (u v : (Fin n → R) × (Fin n → R)) :
    cmRingSwap (splitHermitianForm J v u) = splitHermitianForm J u v := by
  ext
  · simpa [splitHermitianForm, cmRingSwap_fst] using dotProduct_transpose_mulVec_eq J v.2 u.1
  · simpa [splitHermitianForm, cmRingSwap_snd] using
      (dotProduct_transpose_mulVec_eq J u.2 v.1).symm

/-- `(R × R)`-linearity of `splitHermitianForm J` in its first vector argument. -/
theorem splitHermitianForm_smul_left (J : Matrix (Fin n) (Fin n) R)
    (a : R × R) (u v : (Fin n → R) × (Fin n → R)) :
    splitHermitianForm J (a.1 • u.1, a.2 • u.2) v = a * splitHermitianForm J u v := by
  ext
  · simp [splitHermitianForm]
  · simp [splitHermitianForm]

/-- `cmRingSwap`-semilinearity of `splitHermitianForm J` in its second vector argument. -/
theorem splitHermitianForm_smul_right (J : Matrix (Fin n) (Fin n) R)
    (a : R × R) (u v : (Fin n → R) × (Fin n → R)) :
    splitHermitianForm J u (a.1 • v.1, a.2 • v.2) =
      cmRingSwap a * splitHermitianForm J u v := by
  ext
  · simp [splitHermitianForm, Matrix.mulVec_smul, cmRingSwap_fst]
  · simp [splitHermitianForm, Matrix.mulVec_smul, cmRingSwap_snd]

/-- Predicate asserting that `(g₁, g₂)` preserves the canonical split bilinear pairing
`(u₁, v₂) ↦ u₁ ⬝ᵥ v₂` on `Fin n → R` up to the similitude scalar `c`. -/
def PreservesSplitPairing (g₁ g₂ : Matrix (Fin n) (Fin n) R) (c : R) : Prop :=
  ∀ u₁ v₂ : Fin n → R, dotProduct (g₁.mulVec u₁) (g₂.mulVec v₂) = c * dotProduct u₁ v₂

/-- Definitional expansion of `PreservesSplitPairing`. -/
theorem preservesSplitPairing_def (g₁ g₂ : Matrix (Fin n) (Fin n) R) (c : R) :
    PreservesSplitPairing g₁ g₂ c =
      ∀ u₁ v₂ : Fin n → R,
        dotProduct (g₁.mulVec u₁) (g₂.mulVec v₂) = c * dotProduct u₁ v₂ := rfl

/-- Equivalence between `(c, c)`-similitude preservation of `splitHermitianForm 1` and
scalar pairing preservation `PreservesSplitPairing`. -/
theorem splitHermitianForm_one_preserved_iff (g₁ g₂ : Matrix (Fin n) (Fin n) R) (c : R) :
    (∀ u v : (Fin n → R) × (Fin n → R),
      splitHermitianForm (1 : Matrix (Fin n) (Fin n) R)
        (g₁.mulVec u.1, g₂.mulVec u.2) (g₁.mulVec v.1, g₂.mulVec v.2) =
        (c, c) * splitHermitianForm (1 : Matrix (Fin n) (Fin n) R) u v) ↔
      PreservesSplitPairing g₁ g₂ c := by
  constructor
  · intro h u₁ v₂
    simpa [splitHermitianForm] using congrArg Prod.fst (h (u₁, 0) (0, v₂))
  · intro h u v
    ext
    · simpa [splitHermitianForm] using h u.1 v.2
    · calc
        dotProduct (g₂.mulVec u.2)
            ((1 : Matrix (Fin n) (Fin n) R).transpose.mulVec (g₁.mulVec v.1))
          = dotProduct (g₁.mulVec v.1) (g₂.mulVec u.2) := by simp [dotProduct_comm]
        _ = c * dotProduct v.1 u.2 := h v.1 u.2
        _ = ((c, c) * splitHermitianForm (1 : Matrix (Fin n) (Fin n) R) u v).2 := by
              simp [splitHermitianForm, dotProduct_comm]

/-- Matrix characterization of `PreservesSplitPairing`: `(g₁, g₂)` scales the canonical split
pairing by `c` if and only if `g₁ᵀ * g₂ = c • 1`. -/
theorem preservesSplitPairing_iff_transpose_mul_eq (g₁ g₂ : Matrix (Fin n) (Fin n) R) (c : R) :
    PreservesSplitPairing g₁ g₂ c ↔
      g₁.transpose * g₂ = c • (1 : Matrix (Fin n) (Fin n) R) := by
  constructor
  · intro h
    ext i j
    have hij := h (Pi.single i 1) (Pi.single j 1)
    have hlhs : dotProduct (g₁.mulVec (Pi.single i 1)) (g₂.mulVec (Pi.single j 1)) =
          (g₁.transpose * g₂) i j := by
      simp [dotProduct, Matrix.mul_apply]
    have hrhs : c * dotProduct (Pi.single i (1 : R)) (Pi.single j (1 : R)) =
          (c • (1 : Matrix (Fin n) (Fin n) R)) i j := by
      by_cases hEq : i = j
      · subst hEq
        simp
      · simp [hEq]
    rw [← hlhs, ← hrhs]
    exact hij
  · intro h u₁ v₂
    calc
      dotProduct (g₁.mulVec u₁) (g₂.mulVec v₂)
        = dotProduct (Matrix.vecMul u₁ g₁.transpose) (g₂.mulVec v₂) := by
            rw [Matrix.vecMul_transpose]
      _ = dotProduct u₁ (g₁.transpose.mulVec (g₂.mulVec v₂)) :=
            (Matrix.dotProduct_mulVec u₁ g₁.transpose (g₂.mulVec v₂)).symm
      _ = dotProduct u₁ ((g₁.transpose * g₂).mulVec v₂) := by rw [Matrix.mulVec_mulVec]
      _ = dotProduct u₁ ((c • (1 : Matrix (Fin n) (Fin n) R)).mulVec v₂) := by rw [h]
      _ = c * dotProduct u₁ v₂ := by simp [Matrix.smul_mulVec]
end SplitPairing

/-! ### 2. Split Unitary Similitude Group and Projection Isomorphism -/

section SplitUnitarySimilitudeGroup
/-- Predicate stating that `(g₁, g₂)` lies in the split unitary locus `g₁ᵀ * g₂ = 1`. -/
def IsSplitUnitary {R : Type u} [CommRing R] {n : ℕ} (g₁ g₂ : Matrix (Fin n) (Fin n) R) : Prop :=
  g₁.transpose * g₂ = (1 : Matrix (Fin n) (Fin n) R)

/-- Definitional expansion of `IsSplitUnitary`. -/
theorem isSplitUnitary_def {R : Type u} [CommRing R] {n : ℕ} (g₁ g₂ : Matrix (Fin n) (Fin n) R) :
    IsSplitUnitary g₁ g₂ = (g₁.transpose * g₂ = (1 : Matrix (Fin n) (Fin n) R)) := rfl

/-- The split unitary similitude group `GU_n^split(R)` at a split prime `v = w w̄`,
consisting of matrix pairs `(g₁, g₂)` and unit multipliers `c : Rˣ` satisfying
`g₁ᵀ * g₂ = (c : R) • 1`. -/
@[ext]
structure SplitUnitarySimilitude (R : Type u) [CommRing R] (n : ℕ) where
  /-- Matrix factor at the chosen split place `w`. -/
  g₁ : Matrix (Fin n) (Fin n) R
  /-- Matrix factor at the conjugate split place `w̄`. -/
  g₂ : Matrix (Fin n) (Fin n) R
  /-- Similitude multiplier in the base unit group `Rˣ`. -/
  c : Rˣ
  /-- Defining split Hermitian similitude relation `g₁ᵀ * g₂ = c • 1`. -/
  is_similitude : g₁.transpose * g₂ = (c : R) • (1 : Matrix (Fin n) (Fin n) R)

variable {R : Type u} [CommRing R] {n : ℕ}

namespace SplitUnitarySimilitude
/-- Every element of `SplitUnitarySimilitude R n` preserves the canonical split pairing. -/
theorem preservesSplitPairing (u : SplitUnitarySimilitude R n) :
    PreservesSplitPairing u.g₁ u.g₂ (u.c : R) :=
  (preservesSplitPairing_iff_transpose_mul_eq u.g₁ u.g₂ (u.c : R)).mpr u.is_similitude

/-- Determinant product relation `det g₁ * det g₂ = c ^ n` for split unitary similitudes. -/
theorem det_mul_det (u : SplitUnitarySimilitude R n) : u.g₁.det * u.g₂.det = (u.c : R) ^ n := by
  calc
    u.g₁.det * u.g₂.det
      = u.g₁.transpose.det * u.g₂.det := by rw [Matrix.det_transpose]
    _ = (u.g₁.transpose * u.g₂).det := by rw [← Matrix.det_mul]
    _ = ((u.c : R) • (1 : Matrix (Fin n) (Fin n) R)).det := by rw [u.is_similitude]
    _ = (u.c : R) ^ n := by simp

/-- Automatic unit determinant of `g₁` deduced from `det g₁ * det g₂ = c ^ n`. -/
theorem isUnit_det_g₁ (u : SplitUnitarySimilitude R n) : IsUnit u.g₁.det := by
  have hprod : IsUnit (u.g₁.det * u.g₂.det) := by
    rw [u.det_mul_det]
    exact (u.c ^ n).isUnit
  exact ((Commute.all u.g₁.det u.g₂.det).isUnit_mul_iff.mp hprod).1

/-- Automatic unit determinant of `g₂` deduced from `det g₁ * det g₂ = c ^ n`. -/
theorem isUnit_det_g₂ (u : SplitUnitarySimilitude R n) : IsUnit u.g₂.det := by
  have hprod : IsUnit (u.g₁.det * u.g₂.det) := by
    rw [u.det_mul_det]
    exact (u.c ^ n).isUnit
  exact ((Commute.all u.g₁.det u.g₂.det).isUnit_mul_iff.mp hprod).2

/-- Transposed similitude identity `g₂ᵀ * g₁ = c • 1`. -/
theorem transpose_g₂_mul_g₁ (u : SplitUnitarySimilitude R n) :
    u.g₂.transpose * u.g₁ = (u.c : R) • (1 : Matrix (Fin n) (Fin n) R) := by
  simpa [Matrix.transpose_mul, Matrix.transpose_smul] using
    congrArg Matrix.transpose u.is_similitude

/-- Explicit left-inverse formula `(c⁻¹ • g₂ᵀ) * g₁ = 1`. -/
theorem inv_smul_transpose_g₂_mul_g₁ (u : SplitUnitarySimilitude R n) :
    (((u.c⁻¹ : Rˣ) : R) • u.g₂.transpose) * u.g₁ = 1 := by
  rw [Matrix.smul_mul, u.transpose_g₂_mul_g₁, smul_smul, Units.inv_mul, one_smul]

private lemma inv_smul_transpose_g₂_eq_inv (u : SplitUnitarySimilitude R n) :
    ((u.c⁻¹ : Rˣ) : R) • u.g₂.transpose = u.g₁⁻¹ := by
  calc
    (((u.c⁻¹ : Rˣ) : R) • u.g₂.transpose)
      = ((((u.c⁻¹ : Rˣ) : R) • u.g₂.transpose) * u.g₁) * u.g₁⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv u.g₁ u.isUnit_det_g₁, Matrix.mul_one]
    _ = u.g₁⁻¹ := by rw [u.inv_smul_transpose_g₂_mul_g₁, Matrix.one_mul]

/-- Explicit right-inverse formula `g₁ * (c⁻¹ • g₂ᵀ) = 1`. -/
theorem g₁_mul_inv_smul_transpose_g₂ (u : SplitUnitarySimilitude R n) :
    u.g₁ * (((u.c⁻¹ : Rˣ) : R) • u.g₂.transpose) = 1 := by
  rw [u.inv_smul_transpose_g₂_eq_inv]
  exact Matrix.mul_nonsing_inv u.g₁ u.isUnit_det_g₁

/-- Outer similitude identity `g₂ * g₁ᵀ = c • 1`. -/
theorem g₂_mul_transpose_g₁ (u : SplitUnitarySimilitude R n) :
    u.g₂ * u.g₁.transpose = (u.c : R) • (1 : Matrix (Fin n) (Fin n) R) := by
  have htr' : (((u.c⁻¹ : Rˣ) : R) • u.g₂) * u.g₁.transpose = 1 := by
    simpa [Matrix.transpose_mul, Matrix.transpose_smul] using
      congrArg Matrix.transpose u.g₁_mul_inv_smul_transpose_g₂
  calc
    u.g₂ * u.g₁.transpose
      = (u.c : R) • ((((u.c⁻¹ : Rˣ) : R) • u.g₂) * u.g₁.transpose) := by
          rw [Matrix.smul_mul, smul_smul, Units.mul_inv, one_smul]
    _ = (u.c : R) • (1 : Matrix (Fin n) (Fin n) R) := by rw [htr']

/-- Contragredient determination `g₂ = c • (g₁⁻¹)ᵀ` in `SplitUnitarySimilitude R n`. -/
theorem g₂_eq_smul_inv_transpose (u : SplitUnitarySimilitude R n) :
    u.g₂ = (u.c : R) • u.g₁⁻¹.transpose := by
  have htr' : ((u.c⁻¹ : Rˣ) : R) • u.g₂ = u.g₁⁻¹.transpose := by
    simpa [Matrix.transpose_smul] using congrArg Matrix.transpose u.inv_smul_transpose_g₂_eq_inv
  calc
    u.g₂ = (u.c : R) • (((u.c⁻¹ : Rˣ) : R) • u.g₂) := by rw [smul_smul, Units.mul_inv, one_smul]
    _ = (u.c : R) • u.g₁⁻¹.transpose := by rw [htr']

/-- First factor of `u : SplitUnitarySimilitude R n` promoted constructively to `GL (Fin n) R`. -/
def toGL₁ (u : SplitUnitarySimilitude R n) : Matrix.GeneralLinearGroup (Fin n) R where
  val := u.g₁
  inv := ((u.c⁻¹ : Rˣ) : R) • u.g₂.transpose
  val_inv := u.g₁_mul_inv_smul_transpose_g₂
  inv_val := u.inv_smul_transpose_g₂_mul_g₁

/-- Definitional expansion of `toGL₁`. -/
theorem toGL₁_def (u : SplitUnitarySimilitude R n) : u.toGL₁ =
      ⟨u.g₁, ((u.c⁻¹ : Rˣ) : R) • u.g₂.transpose,
        u.g₁_mul_inv_smul_transpose_g₂, u.inv_smul_transpose_g₂_mul_g₁⟩ := rfl

/-- Underlying matrix of `u.toGL₁`. -/
theorem val_toGL₁ (u : SplitUnitarySimilitude R n) :
    (u.toGL₁ : Matrix (Fin n) (Fin n) R) = u.g₁ := rfl

/-- Underlying matrix of `u.toGL₁⁻¹`. -/
theorem val_inv_toGL₁ (u : SplitUnitarySimilitude R n) :
    ((u.toGL₁⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) =
      ((u.c⁻¹ : Rˣ) : R) • u.g₂.transpose := rfl

/-- Identity element `(1, 1, 1)` of `SplitUnitarySimilitude R n`. -/
instance instOne : One (SplitUnitarySimilitude R n) where
  one := { g₁ := 1, g₂ := 1, c := 1, is_similitude := by simp }

/-- Componentwise multiplication on `SplitUnitarySimilitude R n`. -/
instance instMul : Mul (SplitUnitarySimilitude R n) where
  mul u v :=
    { g₁ := u.g₁ * v.g₁
      g₂ := u.g₂ * v.g₂
      c := u.c * v.c
      is_similitude := by
        calc
          (u.g₁ * v.g₁).transpose * (u.g₂ * v.g₂)
            = v.g₁.transpose * (u.g₁.transpose * u.g₂) * v.g₂ := by
                simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = v.g₁.transpose * ((u.c : R) • 1) * v.g₂ := by rw [u.is_similitude]
          _ = (u.c : R) • (v.g₁.transpose * v.g₂) := by
                rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
          _ = ((u.c * v.c : Rˣ) : R) • (1 : Matrix (Fin n) (Fin n) R) := by
                rw [v.is_similitude, smul_smul, Units.val_mul] }

/-- Explicit group inverse `(c⁻¹ • g₂ᵀ, c⁻¹ • g₁ᵀ, c⁻¹)` on `SplitUnitarySimilitude R n`. -/
instance instInv : Inv (SplitUnitarySimilitude R n) where
  inv u :=
    { g₁ := ((u.c⁻¹ : Rˣ) : R) • u.g₂.transpose
      g₂ := ((u.c⁻¹ : Rˣ) : R) • u.g₁.transpose
      c := u.c⁻¹
      is_similitude := by
        calc
          (((u.c⁻¹ : Rˣ) : R) • u.g₂.transpose).transpose *
              (((u.c⁻¹ : Rˣ) : R) • u.g₁.transpose)
            = ((u.c⁻¹ : Rˣ) : R) • (((u.c⁻¹ : Rˣ) : R) • (u.g₂ * u.g₁.transpose)) := by
                rw [Matrix.transpose_smul, Matrix.transpose_transpose]
                rw [Matrix.smul_mul, Matrix.mul_smul]
          _ = ((u.c⁻¹ : Rˣ) : R) • (((u.c⁻¹ : Rˣ) : R) • ((u.c : R) • 1)) := by
                rw [u.g₂_mul_transpose_g₁]
          _ = ((u.c⁻¹ : Rˣ) : R) • (1 : Matrix (Fin n) (Fin n) R) := by
                rw [smul_smul ((u.c⁻¹ : Rˣ) : R) (u.c : R), Units.inv_mul, one_smul] }

/-- First matrix of `1 : SplitUnitarySimilitude R n`. -/
@[simp] theorem one_g₁ : (1 : SplitUnitarySimilitude R n).g₁ = 1 := rfl

/-- Second matrix of `1 : SplitUnitarySimilitude R n`. -/
@[simp] theorem one_g₂ : (1 : SplitUnitarySimilitude R n).g₂ = 1 := rfl

/-- Multiplier of `1 : SplitUnitarySimilitude R n`. -/
@[simp] theorem one_c : (1 : SplitUnitarySimilitude R n).c = 1 := rfl

/-- First matrix of a product in `SplitUnitarySimilitude R n`. -/
@[simp] theorem mul_g₁ (u v : SplitUnitarySimilitude R n) : (u * v).g₁ = u.g₁ * v.g₁ := rfl

/-- Second matrix of a product in `SplitUnitarySimilitude R n`. -/
@[simp] theorem mul_g₂ (u v : SplitUnitarySimilitude R n) : (u * v).g₂ = u.g₂ * v.g₂ := rfl

/-- Multiplier of a product in `SplitUnitarySimilitude R n`. -/
@[simp] theorem mul_c (u v : SplitUnitarySimilitude R n) : (u * v).c = u.c * v.c := rfl

/-- First matrix of an inverse in `SplitUnitarySimilitude R n`. -/
@[simp] theorem inv_g₁ (u : SplitUnitarySimilitude R n) :
    u⁻¹.g₁ = ((u.c⁻¹ : Rˣ) : R) • u.g₂.transpose := rfl

/-- Second matrix of an inverse in `SplitUnitarySimilitude R n`. -/
@[simp] theorem inv_g₂ (u : SplitUnitarySimilitude R n) :
    u⁻¹.g₂ = ((u.c⁻¹ : Rˣ) : R) • u.g₁.transpose := rfl

/-- Multiplier of an inverse in `SplitUnitarySimilitude R n`. -/
@[simp] theorem inv_c (u : SplitUnitarySimilitude R n) : u⁻¹.c = u.c⁻¹ := rfl

/-- Multiplicative group structure on `SplitUnitarySimilitude R n`. -/
instance instGroup : Group (SplitUnitarySimilitude R n) where
  mul_assoc a b d :=
    SplitUnitarySimilitude.ext (Matrix.mul_assoc a.g₁ b.g₁ d.g₁)
      (Matrix.mul_assoc a.g₂ b.g₂ d.g₂) (mul_assoc a.c b.c d.c)
  one_mul a :=
    SplitUnitarySimilitude.ext (Matrix.one_mul a.g₁) (Matrix.one_mul a.g₂) (one_mul a.c)
  mul_one a :=
    SplitUnitarySimilitude.ext (Matrix.mul_one a.g₁) (Matrix.mul_one a.g₂) (mul_one a.c)
  inv_mul_cancel a := by
    refine SplitUnitarySimilitude.ext a.inv_smul_transpose_g₂_mul_g₁ ?_ (inv_mul_cancel a.c)
    change (((a.c⁻¹ : Rˣ) : R) • a.g₁.transpose) * a.g₂ = 1
    rw [Matrix.smul_mul, a.is_similitude, smul_smul, Units.inv_mul, one_smul]

/-- Constructor assembling `SplitUnitarySimilitude R n` from `(g, c) ∈ GL (Fin n) R × Rˣ`. -/
def ofGLAndUnit (g : Matrix.GeneralLinearGroup (Fin n) R) (c : Rˣ) :
    SplitUnitarySimilitude R n where
  g₁ := g.val
  g₂ := (c : R) • (g⁻¹).val.transpose
  c := c
  is_similitude := by
    rw [Matrix.mul_smul, ← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]

/-- Definitional expansion of `ofGLAndUnit`. -/
theorem ofGLAndUnit_def (g : Matrix.GeneralLinearGroup (Fin n) R) (c : Rˣ) : ofGLAndUnit g c =
      ⟨g.val, (c : R) • (g⁻¹).val.transpose, c, (ofGLAndUnit g c).is_similitude⟩ := rfl

/-- Exact split-place multiplicative group isomorphism
`SplitUnitarySimilitude R n ≃* GL (Fin n) R × Rˣ` sending `(g₁, g₂, c) ↦ (g₁, c)` with inverse
`(g, c) ↦ (g, c • (g⁻¹)ᵀ, c)` (Shin 2011, Section 3.1; Caraiani 2012, Section 2.1). -/
def equivGLProdUnits :
    SplitUnitarySimilitude R n ≃* (Matrix.GeneralLinearGroup (Fin n) R × Rˣ) where
  toFun u := (u.toGL₁, u.c)
  invFun p := ofGLAndUnit p.1 p.2
  left_inv u := by
    refine SplitUnitarySimilitude.ext rfl ?_ rfl
    change (u.c : R) • (((u.c⁻¹ : Rˣ) : R) • u.g₂.transpose).transpose = u.g₂
    rw [Matrix.transpose_smul, Matrix.transpose_transpose, smul_smul, Units.mul_inv, one_smul]
  right_inv p := by
    cases p
    ext
    · rfl
    · rfl
  map_mul' _ _ := by
    ext
    · rfl
    · rfl

/-- Definitional forward action of `equivGLProdUnits`. -/
theorem equivGLProdUnits_def (u : SplitUnitarySimilitude R n) :
    equivGLProdUnits u = (u.toGL₁, u.c) := rfl

/-- First projection of `equivGLProdUnits`. -/
theorem equivGLProdUnits_apply_fst (u : SplitUnitarySimilitude R n) :
    (equivGLProdUnits u).1 = u.toGL₁ := rfl

/-- Second projection of `equivGLProdUnits`. -/
theorem equivGLProdUnits_apply_snd (u : SplitUnitarySimilitude R n) :
    (equivGLProdUnits u).2 = u.c := rfl

/-- First matrix of `equivGLProdUnits.symm (g, c)`. -/
@[simp] theorem equivGLProdUnits_symm_g₁ (g : Matrix.GeneralLinearGroup (Fin n) R) (c : Rˣ) :
    (equivGLProdUnits.symm (g, c)).g₁ = g.val := rfl

/-- Second matrix of `equivGLProdUnits.symm (g, c)`. -/
@[simp] theorem equivGLProdUnits_symm_g₂ (g : Matrix.GeneralLinearGroup (Fin n) R) (c : Rˣ) :
    (equivGLProdUnits.symm (g, c)).g₂ = (c : R) • (g⁻¹).val.transpose := rfl

/-- Multiplier of `equivGLProdUnits.symm (g, c)`. -/
@[simp] theorem equivGLProdUnits_symm_c (g : Matrix.GeneralLinearGroup (Fin n) R) (c : Rˣ) :
    (equivGLProdUnits.symm (g, c)).c = c := rfl

/-- Similitude character homomorphism `SplitUnitarySimilitude R n →* Rˣ`. -/
def similitudeHom : SplitUnitarySimilitude R n →* Rˣ where
  toFun u := u.c
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Definitional expansion of `similitudeHom`. -/
theorem similitudeHom_def (u : SplitUnitarySimilitude R n) : similitudeHom u = u.c := rfl

/-- Evaluation of `similitudeHom`. -/
theorem similitudeHom_apply (u : SplitUnitarySimilitude R n) : similitudeHom u = u.c := rfl

/-- Involutive CM factor-swap group automorphism `(g₁, g₂, c) ↦ (g₂, g₁, c)` on
`SplitUnitarySimilitude R n`. -/
def cmSwapEquiv : SplitUnitarySimilitude R n ≃* SplitUnitarySimilitude R n where
  toFun u := { g₁ := u.g₂, g₂ := u.g₁, c := u.c, is_similitude := u.transpose_g₂_mul_g₁ }
  invFun u := { g₁ := u.g₂, g₂ := u.g₁, c := u.c, is_similitude := u.transpose_g₂_mul_g₁ }
  left_inv _ := SplitUnitarySimilitude.ext rfl rfl rfl
  right_inv _ := SplitUnitarySimilitude.ext rfl rfl rfl
  map_mul' _ _ := SplitUnitarySimilitude.ext rfl rfl rfl

/-- Definitional expansion of `cmSwapEquiv`. -/
theorem cmSwapEquiv_def (u : SplitUnitarySimilitude R n) :
    (cmSwapEquiv u).g₁ = u.g₂ ∧ (cmSwapEquiv u).g₂ = u.g₁ ∧ (cmSwapEquiv u).c = u.c :=
  ⟨rfl, rfl, rfl⟩

/-- `cmSwapEquiv` is an involution on `SplitUnitarySimilitude R n`. -/
theorem cmSwapEquiv_apply_cmSwapEquiv (u : SplitUnitarySimilitude R n) :
    cmSwapEquiv (cmSwapEquiv u) = u := cmSwapEquiv.left_inv u

/-- Transport of `cmSwapEquiv` across `equivGLProdUnits` to `(g, c) ↦ (c • (g⁻¹)ᵀ, c)`. -/
theorem equivGLProdUnits_cmSwapEquiv_symm (g : Matrix.GeneralLinearGroup (Fin n) R) (c : Rˣ) :
    ((equivGLProdUnits (cmSwapEquiv (equivGLProdUnits.symm (g, c)))).1 :
        Matrix (Fin n) (Fin n) R) = (c : R) • (g⁻¹).val.transpose ∧
      (equivGLProdUnits (cmSwapEquiv (equivGLProdUnits.symm (g, c)))).2 = c := ⟨rfl, rfl⟩
end SplitUnitarySimilitude

/-- Characterization of the split unitary locus `c = 1`: `g₁ᵀ * g₂ = 1` holds if and only if
`det g₁` is a unit and `g₂ = (g₁⁻¹)ᵀ`. -/
theorem isSplitUnitary_iff_eq_inv_transpose (g₁ g₂ : Matrix (Fin n) (Fin n) R) :
    IsSplitUnitary g₁ g₂ ↔ IsUnit g₁.det ∧ g₂ = g₁⁻¹.transpose := by
  constructor
  · intro h
    let u : SplitUnitarySimilitude R n :=
      { g₁ := g₁, g₂ := g₂, c := 1, is_similitude := by simpa [IsSplitUnitary] using h }
    exact ⟨u.isUnit_det_g₁, by simpa [u] using u.g₂_eq_smul_inv_transpose⟩
  · rintro ⟨hdet, rfl⟩
    rw [IsSplitUnitary, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul g₁ hdet]
    exact Matrix.transpose_one
end SplitUnitarySimilitudeGroup

/-! ### 3. Polarized `(w, w̄)` Conjugate Self-Duality on Satake and Frobenius Eigenvalues -/

section PolarizedParameters
/-- Real Harris–Taylor normalization factor `q ^ ((n - 1) / 2)`. -/
noncomputable def harrisTaylorScale (q : ℝ) (n : ℕ) : ℝ := q ^ (((n : ℝ) - 1) / 2)

/-- Definitional expansion of `harrisTaylorScale`. -/
theorem harrisTaylorScale_def (q : ℝ) (n : ℕ) :
    harrisTaylorScale q n = q ^ (((n : ℝ) - 1) / 2) := rfl

/-- Strict positivity of `harrisTaylorScale q n` when `0 < q`. -/
theorem harrisTaylorScale_pos {q : ℝ} (hq : 0 < q) (n : ℕ) : 0 < harrisTaylorScale q n :=
  Real.rpow_pos_of_pos hq (((n : ℝ) - 1) / 2)

/-- Squaring identity `(harrisTaylorScale q n) ^ 2 = q ^ ((n : ℤ) - 1)` for `0 < q`. -/
theorem harrisTaylorScale_mul_self {q : ℝ} (hq : 0 < q) (n : ℕ) :
    harrisTaylorScale q n * harrisTaylorScale q n = q ^ ((n : ℤ) - 1) := by
  rw [harrisTaylorScale, ← Real.rpow_add hq]
  have hexp : ((n : ℝ) - 1) / 2 + ((n : ℝ) - 1) / 2 = (((n : ℤ) - 1 : ℤ) : ℝ) := by
    push_cast
    ring
  rw [hexp, Real.rpow_intCast]

/-- Harris–Taylor geometric twist `β_i = q ^ ((n - 1) / 2) * α_i`. -/
noncomputable def harrisTaylorTwist (q : ℝ) (n : ℕ) (α : Fin n → ℂ) : Fin n → ℂ :=
  fun i ↦ (harrisTaylorScale q n : ℂ) * α i

/-- Definitional expansion of `harrisTaylorTwist`. -/
theorem harrisTaylorTwist_def (q : ℝ) (n : ℕ) (α : Fin n → ℂ) :
    harrisTaylorTwist q n α = fun i ↦ (harrisTaylorScale q n : ℂ) * α i := rfl

/-- Coordinatewise evaluation of `harrisTaylorTwist`. -/
@[simp] theorem harrisTaylorTwist_apply (q : ℝ) (n : ℕ) (α : Fin n → ℂ) (i : Fin n) :
    harrisTaylorTwist q n α i = (harrisTaylorScale q n : ℂ) * α i := rfl

/-- Algebraic conjugate-contragredient Satake duality `α_{w̄,i} = α_{w,i}⁻¹` (`α_{w,i} ≠ 0`). -/
def IsConjugateDualSatake {n : ℕ} (αW αWBar : Fin n → ℂ) : Prop :=
  ∀ i : Fin n, αW i ≠ 0 ∧ αWBar i = (αW i)⁻¹

/-- Definitional expansion of `IsConjugateDualSatake`. -/
theorem isConjugateDualSatake_def {n : ℕ} (αW αWBar : Fin n → ℂ) :
    IsConjugateDualSatake αW αWBar = ∀ i : Fin n, αW i ≠ 0 ∧ αWBar i = (αW i)⁻¹ := rfl

/-- Polarized Frobenius eigenvalue duality `β_{w̄,i} = q^(n - 1) * β_{w,i}⁻¹` (`β_{w,i} ≠ 0`). -/
def IsPolarizedFrobenius {n : ℕ} (q : ℝ) (βW βWBar : Fin n → ℂ) : Prop :=
  ∀ i : Fin n, βW i ≠ 0 ∧ βWBar i = (q : ℂ) ^ ((n : ℤ) - 1) * (βW i)⁻¹

/-- Definitional expansion of `IsPolarizedFrobenius`. -/
theorem isPolarizedFrobenius_def {n : ℕ} (q : ℝ) (βW βWBar : Fin n → ℂ) :
    IsPolarizedFrobenius q βW βWBar =
      ∀ i : Fin n, βW i ≠ 0 ∧ βWBar i = (q : ℂ) ^ ((n : ℤ) - 1) * (βW i)⁻¹ := rfl

/-- Temperedness predicate asserting unit complex modulus `‖α i‖ = 1` for every parameter. -/
def IsTemperedSatake {n : ℕ} (α : Fin n → ℂ) : Prop := ∀ i : Fin n, ‖α i‖ = 1

/-- Definitional expansion of `IsTemperedSatake`. -/
theorem isTemperedSatake_def {n : ℕ} (α : Fin n → ℂ) :
    IsTemperedSatake α = ∀ i : Fin n, ‖α i‖ = 1 := rfl

private lemma zpow_sub_one_eq_natPow_of_fin {n : ℕ} (i : Fin n) (x : ℂ) :
    x ^ ((n : ℤ) - 1) = x ^ (n - 1) := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt i.pos
  have hexp : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by omega
  rw [hexp, zpow_natCast]

/-- Natural-power characterization `β_{w̄,i} = q^(n - 1) * β_{w,i}⁻¹` of `IsPolarizedFrobenius`. -/
theorem isPolarizedFrobenius_iff_natPow {n : ℕ} (q : ℝ) (βW βWBar : Fin n → ℂ) :
    IsPolarizedFrobenius q βW βWBar ↔
      ∀ i : Fin n, βW i ≠ 0 ∧ βWBar i = (q : ℂ) ^ (n - 1) * (βW i)⁻¹ := by
  constructor
  · intro h i
    rcases h i with ⟨hne, heq⟩
    rw [zpow_sub_one_eq_natPow_of_fin i] at heq
    exact ⟨hne, heq⟩
  · intro h i
    rcases h i with ⟨hne, heq⟩
    rw [← zpow_sub_one_eq_natPow_of_fin i] at heq
    exact ⟨hne, heq⟩

/-- Product relation `β_{w,i} * β_{w̄,i} = q ^ (n - 1)` for polarized Frobenius eigenvalues. -/
theorem IsPolarizedFrobenius.mul_eq_pow {n : ℕ} {q : ℝ} {βW βWBar : Fin n → ℂ}
    (h : IsPolarizedFrobenius q βW βWBar) (i : Fin n) :
    βW i * βWBar i = (q : ℂ) ^ (n - 1) := by
  rcases (isPolarizedFrobenius_iff_natPow q βW βWBar).mp h i with ⟨hne, heq⟩
  rw [heq, mul_comm, mul_assoc, inv_mul_cancel₀ hne, mul_one]

/-- Exact equivalence between algebraic conjugate-contragredient Satake duality
`α_{w̄,i} = α_{w,i}⁻¹` and polarized Frobenius duality `β_{w̄,i} = q^(n - 1) β_{w,i}⁻¹` under the
Harris–Taylor normalization for `0 < q` (Shin 2011, Theorem 1.2(i); Caraiani 2012, Section 2.1). -/
theorem isConjugateDualSatake_iff_isPolarizedFrobenius {n : ℕ} {q : ℝ} (hq : 0 < q)
    (αW αWBar : Fin n → ℂ) :
    IsConjugateDualSatake αW αWBar ↔
      IsPolarizedFrobenius q (harrisTaylorTwist q n αW) (harrisTaylorTwist q n αWBar) := by
  have hs_pos : 0 < harrisTaylorScale q n := harrisTaylorScale_pos hq n
  have hs_ne : (harrisTaylorScale q n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hs_sq :
      (harrisTaylorScale q n : ℂ) * (harrisTaylorScale q n : ℂ) = (q : ℂ) ^ ((n : ℤ) - 1) := by
    rw [← Complex.ofReal_mul, harrisTaylorScale_mul_self hq n, Complex.ofReal_zpow]
  constructor
  · intro h i
    rcases h i with ⟨hα_ne, hα_eq⟩
    refine ⟨mul_ne_zero hs_ne hα_ne, ?_⟩
    simp only [harrisTaylorTwist_apply]
    rw [hα_eq, mul_inv, ← hs_sq]
    rw [mul_assoc, ← mul_assoc (harrisTaylorScale q n : ℂ) (harrisTaylorScale q n : ℂ)⁻¹]
    rw [mul_inv_cancel₀ hs_ne, one_mul]
  · intro h i
    rcases h i with ⟨hβ_ne, hβ_eq⟩
    simp only [harrisTaylorTwist_apply] at hβ_ne hβ_eq
    refine ⟨right_ne_zero_of_mul hβ_ne, ?_⟩
    apply mul_left_cancel₀ hs_ne
    calc
      (harrisTaylorScale q n : ℂ) * αWBar i
        = (q : ℂ) ^ ((n : ℤ) - 1) * ((harrisTaylorScale q n : ℂ) * αW i)⁻¹ := hβ_eq
      _ = ((harrisTaylorScale q n : ℂ) * (harrisTaylorScale q n : ℂ)) *
            ((harrisTaylorScale q n : ℂ)⁻¹ * (αW i)⁻¹) := by rw [← hs_sq, mul_inv]
      _ = (harrisTaylorScale q n : ℂ) * (αW i)⁻¹ := by
            rw [mul_assoc, ← mul_assoc (harrisTaylorScale q n : ℂ) (harrisTaylorScale q n : ℂ)⁻¹]
            rw [mul_inv_cancel₀ hs_ne, one_mul]

private lemma inv_eq_star_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z⁻¹ = star z := by
  have hmul : z * star z = 1 := by
    calc
      z * star z = (Complex.normSq z : ℂ) := Complex.mul_conj z
      _ = ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.normSq_eq_norm_sq]
      _ = 1 := by
            rw [hz]
            norm_num
  exact inv_eq_of_mul_eq_one_right hmul

/-- Under `0 < q`, algebraic conjugate-contragredient Satake duality, and temperedness
`‖α_{w,i}‖ = 1`, `α_{w̄}` is tempered with `α_{w̄,i} = conj(α_{w,i})`, while the Harris–Taylor
Frobenius twists satisfy `β_{w̄,i} = conj(β_{w,i})`, `β_{w,i} * conj(β_{w,i}) = q ^ (n - 1)`,
and Weil weight-`(n - 1)` Archimedean purity `‖β_{w,i}‖ = q ^ ((n - 1) / 2)`. -/
theorem tempered_polarized_conj_duality {n : ℕ} {q : ℝ} (hq : 0 < q)
    {αW αWBar : Fin n → ℂ} (hDual : IsConjugateDualSatake αW αWBar)
    (hTemp : IsTemperedSatake αW) :
    IsTemperedSatake αWBar ∧
      (∀ i : Fin n, αWBar i = star (αW i)) ∧
      (∀ i : Fin n, harrisTaylorTwist q n αWBar i = star (harrisTaylorTwist q n αW i)) ∧
      (∀ i : Fin n,
        harrisTaylorTwist q n αW i * star (harrisTaylorTwist q n αW i) = (q : ℂ) ^ (n - 1)) ∧
      (∀ i : Fin n, ‖harrisTaylorTwist q n αW i‖ = harrisTaylorScale q n) := by
  have hα_conj : ∀ i : Fin n, αWBar i = star (αW i) := fun i ↦ by
    rw [(hDual i).2, inv_eq_star_of_norm_eq_one (hTemp i)]
  have hTempBar : IsTemperedSatake αWBar := fun i ↦ by
    rw [hα_conj i, norm_star, hTemp i]
  have hβ_conj :
      ∀ i : Fin n, harrisTaylorTwist q n αWBar i = star (harrisTaylorTwist q n αW i) := fun i ↦ by
    simp [harrisTaylorTwist, hα_conj i]
  have hPol := (isConjugateDualSatake_iff_isPolarizedFrobenius hq αW αWBar).mp hDual
  have hβ_prod : ∀ i : Fin n,
        harrisTaylorTwist q n αW i * star (harrisTaylorTwist q n αW i) = (q : ℂ) ^ (n - 1) :=
    fun i ↦ by
      rw [← hβ_conj i]
      exact hPol.mul_eq_pow i
  have hβ_norm : ∀ i : Fin n, ‖harrisTaylorTwist q n αW i‖ = harrisTaylorScale q n := fun i ↦ by
    have hs_pos : 0 < harrisTaylorScale q n := harrisTaylorScale_pos hq n
    rw [harrisTaylorTwist_apply, norm_mul, Complex.norm_of_nonneg hs_pos.le, hTemp i, mul_one]
  exact ⟨hTempBar, hα_conj, hβ_conj, hβ_prod, hβ_norm⟩
end PolarizedParameters

/-! ### 4. Polarized Split Frobenius Operators, Characteristic Polynomials, and Trace Duality -/

section PolarizedOperators
/-- Contragredient group automorphism `g ↦ (g⁻¹)ᵀ` on `GL (Fin n) R`. -/
def glContragredient {R : Type u} [CommRing R] (n : ℕ) :
    Matrix.GeneralLinearGroup (Fin n) R ≃* Matrix.GeneralLinearGroup (Fin n) R where
  toFun g :=
    { val := (g⁻¹).val.transpose
      inv := g.val.transpose
      val_inv := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one] }
  invFun g :=
    { val := (g⁻¹).val.transpose
      inv := g.val.transpose
      val_inv := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one] }
  left_inv _ := by
    ext
    rfl
  right_inv _ := by
    ext
    rfl
  map_mul' g h := by
    ext i j
    change ((g * h)⁻¹).val.transpose i j = ((g⁻¹).val.transpose * (h⁻¹).val.transpose) i j
    rw [mul_inv_rev, Units.val_mul, Matrix.transpose_mul]

/-- Definitional matrix entries of `glContragredient`. -/
theorem glContragredient_def {R : Type u} [CommRing R] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) R) :
    (glContragredient n g).val = (g⁻¹).val.transpose := rfl

/-- Underlying matrix of `glContragredient`. -/
theorem val_glContragredient {R : Type u} [CommRing R] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) R) :
    ((glContragredient n g : Matrix.GeneralLinearGroup (Fin n) R) :
      Matrix (Fin n) (Fin n) R) = (g⁻¹).val.transpose := rfl

/-- Polarized split Frobenius operator datum at `(w, w̄)` over a commutative ring `R`,
obeying the weight-`(n - 1)` intertwining identity `Φ_wᵀ * J * Φ_{w̄} = q^(n - 1) • J`. -/
@[ext]
structure SplitPolarizedFrobenius (R : Type u) [CommRing R] (n : ℕ) where
  /-- Local Frobenius operator at the split place `w`. -/
  phiW : Matrix.GeneralLinearGroup (Fin n) R
  /-- Local Frobenius operator at the conjugate split place `w̄`. -/
  phiWBar : Matrix.GeneralLinearGroup (Fin n) R
  /-- Nondegenerate polarization pairing matrix `J ∈ GL_n(R)`. -/
  polForm : Matrix.GeneralLinearGroup (Fin n) R
  /-- Residue field cardinality unit `q ∈ Rˣ`. -/
  qUnit : Rˣ
  /-- Weight-`(n - 1)` polarized intertwining identity `Φ_wᵀ * J * Φ_{w̄} = q^(n - 1) • J`. -/
  intertwining :
    phiW.val.transpose * polForm.val * phiWBar.val =
      ((qUnit ^ ((n : ℤ) - 1) : Rˣ) : R) • polForm.val

namespace SplitPolarizedFrobenius
variable {R : Type u} [CommRing R] {n : ℕ}

/-- Canonical constructor building `SplitPolarizedFrobenius R n` from `Φ_w`, `J`, and `q`. -/
def ofGLAndForm (phiW polForm : Matrix.GeneralLinearGroup (Fin n) R) (qUnit : Rˣ) :
    SplitPolarizedFrobenius R n where
  phiW := phiW
  phiWBar :=
    polForm⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin n) (qUnit ^ ((n : ℤ) - 1)) *
      glContragredient n phiW * polForm
  polForm := polForm
  qUnit := qUnit
  intertwining := by
    have hval : (polForm⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin n) (qUnit ^ ((n : ℤ) - 1)) *
            glContragredient n phiW * polForm).val =
          (polForm⁻¹).val *
            (Matrix.scalar (Fin n) ((qUnit ^ ((n : ℤ) - 1) : Rˣ) : R) *
              (phiW⁻¹).val.transpose * polForm.val) := by
      simp only [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, val_glContragredient]
      simp only [Matrix.mul_assoc]
    have hmul : polForm.val *
            (polForm⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin n) (qUnit ^ ((n : ℤ) - 1)) *
              glContragredient n phiW * polForm).val =
          (((qUnit ^ ((n : ℤ) - 1) : Rˣ) : R) • (phiW⁻¹).val.transpose) * polForm.val := by
      rw [hval, ← Matrix.mul_assoc polForm.val (polForm⁻¹).val, Units.mul_inv, Matrix.one_mul]
      rw [Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul, Matrix.smul_mul]
    rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc]
    rw [Matrix.mul_smul, ← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
    rw [Matrix.smul_mul, Matrix.one_mul]

/-- Definitional projections of `ofGLAndForm`. -/
theorem ofGLAndForm_def (phiW polForm : Matrix.GeneralLinearGroup (Fin n) R) (qUnit : Rˣ) :
    (ofGLAndForm phiW polForm qUnit).phiW = phiW ∧
      (ofGLAndForm phiW polForm qUnit).polForm = polForm ∧
      (ofGLAndForm phiW polForm qUnit).qUnit = qUnit := ⟨rfl, rfl, rfl⟩

/-- Structural descent to `SplitUnitarySimilitude R n` via `(Φ_w, J * Φ_{w̄} * J⁻¹, q^(n - 1))`. -/
def toSplitUnitarySimilitude (P : SplitPolarizedFrobenius R n) : SplitUnitarySimilitude R n where
  g₁ := P.phiW.val
  g₂ := P.polForm.val * P.phiWBar.val * (P.polForm⁻¹).val
  c := P.qUnit ^ ((n : ℤ) - 1)
  is_similitude := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, P.intertwining, Matrix.smul_mul, Units.mul_inv]

/-- Definitional expansion of `toSplitUnitarySimilitude`. -/
theorem toSplitUnitarySimilitude_def (P : SplitPolarizedFrobenius R n) :
    P.toSplitUnitarySimilitude.g₁ = P.phiW.val ∧
      P.toSplitUnitarySimilitude.g₂ = P.polForm.val * P.phiWBar.val * (P.polForm⁻¹).val ∧
      P.toSplitUnitarySimilitude.c = P.qUnit ^ ((n : ℤ) - 1) := ⟨rfl, rfl, rfl⟩

/-- Conjugation formula `J * Φ_{w̄} * J⁻¹ = q^(n - 1) • (Φ_w⁻¹)ᵀ` in `GL_n(R)`. -/
theorem conj_phiWBar_eq (P : SplitPolarizedFrobenius R n) : P.polForm * P.phiWBar * P.polForm⁻¹ =
      Matrix.GeneralLinearGroup.scalar (Fin n) (P.qUnit ^ ((n : ℤ) - 1)) *
        glContragredient n P.phiW := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  have hmat : P.polForm.val * P.phiWBar.val * (P.polForm⁻¹).val =
        ((P.qUnit ^ ((n : ℤ) - 1) : Rˣ) : R) • (P.phiW⁻¹).val.transpose := by
    rw [Matrix.GeneralLinearGroup.coe_inv P.phiW]
    exact P.toSplitUnitarySimilitude.g₂_eq_smul_inv_transpose
  have hrhs : (Matrix.GeneralLinearGroup.scalar (Fin n) (P.qUnit ^ ((n : ℤ) - 1)) *
        glContragredient n P.phiW).val =
        ((P.qUnit ^ ((n : ℤ) - 1) : Rˣ) : R) • (P.phiW⁻¹).val.transpose := by
    change Matrix.scalar (Fin n) ((P.qUnit ^ ((n : ℤ) - 1) : Rˣ) : R) *
      (P.phiW⁻¹).val.transpose = _
    rw [Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul]
  exact congrFun (congrFun (hmat.trans hrhs.symm) i) j

private lemma charpolyRev_transpose_eq (M : Matrix (Fin n) (Fin n) R) :
    M.transpose.charpolyRev = M.charpolyRev := by
  rw [Matrix.charpolyRev, Matrix.charpolyRev, ← Matrix.det_transpose]
  congr 1
  rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul]
  rw [Matrix.transpose_map, Matrix.transpose_transpose]

private lemma charpolyRev_conj_gl (J : Matrix.GeneralLinearGroup (Fin n) R)
    (M : Matrix (Fin n) (Fin n) R) :
    (J.val * M * (J⁻¹).val).charpolyRev = M.charpolyRev := by
  let JP : Matrix (Fin n) (Fin n) (Polynomial R) := J.val.map Polynomial.C
  let JInvP : Matrix (Fin n) (Fin n) (Polynomial R) := (J⁻¹).val.map Polynomial.C
  have hmul : JP * JInvP = 1 := by
    rw [← Matrix.map_mul (f := (Polynomial.C : R →+* Polynomial R))]
    simp
  have hconj : 1 - (Polynomial.X : Polynomial R) • (J.val * M * (J⁻¹).val).map Polynomial.C =
        JP * (1 - (Polynomial.X : Polynomial R) • M.map Polynomial.C) * JInvP := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hmul, Matrix.mul_smul, Matrix.smul_mul]
    congr 2
    rw [← Matrix.map_mul (f := (Polynomial.C : R →+* Polynomial R))]
    rw [← Matrix.map_mul (f := (Polynomial.C : R →+* Polynomial R))]
  rw [Matrix.charpolyRev, Matrix.charpolyRev, hconj]
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hmul, Matrix.det_one]
  exact one_mul _

/-- Reverse characteristic polynomial duality:
`det(I_n - X Φ_{w̄}) = det(I_n - q^(n - 1) X Φ_w⁻¹)` in `Polynomial R`. -/
theorem charpolyRev_phiWBar (P : SplitPolarizedFrobenius R n) : P.phiWBar.val.charpolyRev =
      (((P.qUnit ^ ((n : ℤ) - 1) : Rˣ) : R) • (P.phiW⁻¹).val).charpolyRev := by
  have hconj_val : P.polForm.val * P.phiWBar.val * (P.polForm⁻¹).val =
        ((P.qUnit ^ ((n : ℤ) - 1) : Rˣ) : R) • (P.phiW⁻¹).val.transpose := by
    have h := congrArg Units.val P.conj_phiWBar_eq
    change P.polForm.val * P.phiWBar.val * (P.polForm⁻¹).val =
      Matrix.scalar (Fin n) ((P.qUnit ^ ((n : ℤ) - 1) : Rˣ) : R) *
        (P.phiW⁻¹).val.transpose at h
    rwa [Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul] at h
  rw [← charpolyRev_conj_gl P.polForm P.phiWBar.val, hconj_val, ← Matrix.transpose_smul]
  exact charpolyRev_transpose_eq _

/-- Polynomial functional identity in `Polynomial R`:
`C(det Φ_w) * Φ_{w̄}.charpolyRev = (-1)^n * Φ_w.charpoly.comp(C(q^(n - 1)) * X)`. -/
theorem det_mul_charpolyRev_phiWBar_eq_charpoly_comp (P : SplitPolarizedFrobenius R n) :
    Polynomial.C P.phiW.val.det * P.phiWBar.val.charpolyRev =
      (-1 : Polynomial R) ^ n *
        P.phiW.val.charpoly.comp
          (Polynomial.C ((P.qUnit ^ ((n : ℤ) - 1) : Rˣ) : R) * Polynomial.X) := by
  let c : R := ((P.qUnit ^ ((n : ℤ) - 1) : Rˣ) : R)
  let AP : Matrix (Fin n) (Fin n) (Polynomial R) := P.phiW.val.map Polynomial.C
  let AInvP : Matrix (Fin n) (Fin n) (Polynomial R) := (P.phiW⁻¹).val.map Polynomial.C
  have hAA : AP * AInvP = 1 := by
    rw [← Matrix.map_mul (f := (Polynomial.C : R →+* Polynomial R))]
    simp
  have hdetA : AP.det = Polynomial.C P.phiW.val.det := by
    simpa [AP] using (RingHom.map_det Polynomial.C P.phiW.val).symm
  have hmat : AP * (1 - (Polynomial.X : Polynomial R) • (c • (P.phiW⁻¹).val).map Polynomial.C) =
        -(Matrix.scalar (Fin n) (Polynomial.C c * Polynomial.X) - AP) := by
    have hsmul : (Polynomial.X : Polynomial R) • (c • (P.phiW⁻¹).val).map Polynomial.C =
          (Polynomial.C c * Polynomial.X) • AInvP := by
      apply Matrix.ext
      intro i j
      simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Polynomial.C_mul, AInvP]
      ring
    rw [hsmul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hAA]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.scalar_apply]
    · simp [Matrix.scalar_apply, hij]
  have hcomp : (Matrix.scalar (Fin n) (Polynomial.C c * Polynomial.X) - AP).det =
        P.phiW.val.charpoly.comp (Polynomial.C c * Polynomial.X) := by
    let φ : Polynomial R →+* Polynomial R :=
      Polynomial.eval₂RingHom Polynomial.C (Polynomial.C c * Polynomial.X)
    have hφ : (Matrix.charmatrix P.phiW.val).map φ =
          Matrix.scalar (Fin n) (Polynomial.C c * Polynomial.X) - AP := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [φ, AP, Matrix.charmatrix, Matrix.scalar_apply]
      · simp [φ, AP, Matrix.charmatrix, Matrix.scalar_apply, hij]
    rw [← hφ]
    exact (RingHom.map_det φ (Matrix.charmatrix P.phiW.val)).symm
  rw [P.charpolyRev_phiWBar, Matrix.charpolyRev, ← hdetA, ← Matrix.det_mul, hmat]
  rw [Matrix.det_neg, Fintype.card_fin, hcomp]

/-- Integer-power trace duality `Tr(Φ_{w̄}^r) = q^(r * (n - 1)) * Tr(Φ_w^(-r))` for all `r : ℤ`. -/
theorem trace_zpow_phiWBar (P : SplitPolarizedFrobenius R n) (r : ℤ) : (P.phiWBar ^ r).val.trace =
      ((P.qUnit ^ (r * ((n : ℤ) - 1)) : Rˣ) : R) * (P.phiW ^ (-r)).val.trace := by
  have hconj_pow : P.polForm * (P.phiWBar ^ r) * P.polForm⁻¹ =
        (Matrix.GeneralLinearGroup.scalar (Fin n) (P.qUnit ^ ((n : ℤ) - 1)) *
          glContragredient n P.phiW) ^ r := by
    rw [← P.conj_phiWBar_eq]
    exact map_zpow (MulAut.conj P.polForm) P.phiWBar r
  have hcomm : Commute (Matrix.GeneralLinearGroup.scalar (Fin n) (P.qUnit ^ ((n : ℤ) - 1)))
        (glContragredient n P.phiW) := Matrix.GeneralLinearGroup.scalar_commute _ _
  rw [hcomm.mul_zpow] at hconj_pow
  have hscal_zpow : (Matrix.GeneralLinearGroup.scalar (Fin n) (P.qUnit ^ ((n : ℤ) - 1))) ^ r =
        Matrix.GeneralLinearGroup.scalar (Fin n) (P.qUnit ^ (r * ((n : ℤ) - 1))) := by
    rw [← map_zpow, ← zpow_mul, mul_comm]
  have htr_zpow : ((glContragredient n P.phiW) ^ r).val = (P.phiW ^ (-r)).val.transpose := by
    rw [← map_zpow (glContragredient n) P.phiW r, val_glContragredient, zpow_neg]
  have htrace_conj : (P.polForm.val * (P.phiWBar ^ r).val * (P.polForm⁻¹).val).trace =
        (P.phiWBar ^ r).val.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  rw [← htrace_conj]
  change (P.polForm * (P.phiWBar ^ r) * P.polForm⁻¹).val.trace = _
  rw [hconj_pow, hscal_zpow, Units.val_mul, htr_zpow]
  rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  rw [← Matrix.smul_eq_diagonal_mul, Matrix.trace_smul, Matrix.trace_transpose, smul_eq_mul]

/-- Natural-power trace duality `Tr(Φ_{w̄}^r) = q^(r * (n - 1)) * Tr((Φ_w^r)⁻¹)` for `1 ≤ n`. -/
theorem trace_pow_phiWBar (P : SplitPolarizedFrobenius R n) (hn : 1 ≤ n) (r : ℕ) :
    (P.phiWBar ^ r).val.trace =
      (P.qUnit : R) ^ (r * (n - 1)) * ((P.phiW ^ r)⁻¹).val.trace := by
  have hz := P.trace_zpow_phiWBar (r : ℤ)
  have hsub : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by omega
  have hexp : (r : ℤ) * ((n : ℤ) - 1) = ((r * (n - 1) : ℕ) : ℤ) := by
    rw [hsub]
    push_cast
    rfl
  rw [zpow_natCast] at hz
  rw [zpow_neg, zpow_natCast, hexp, zpow_natCast, Units.val_pow_eq_pow_val] at hz
  exact hz

/-- Determinant duality `det Φ_w * det Φ_{w̄} = q ^ (n * (n - 1))`. -/
theorem det_phiW_mul_det_phiWBar (P : SplitPolarizedFrobenius R n) :
    P.phiW.val.det * P.phiWBar.val.det = (P.qUnit : R) ^ (n * (n - 1)) := by
  have hsim := P.toSplitUnitarySimilitude.det_mul_det
  have hconj_det :
      (P.polForm.val * P.phiWBar.val * (P.polForm⁻¹).val).det = P.phiWBar.val.det := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm _ (P.polForm⁻¹).val.det, ← mul_assoc]
    rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one, one_mul]
  change P.phiW.val.det * (P.polForm.val * P.phiWBar.val * (P.polForm⁻¹).val).det =
    (((P.qUnit ^ ((n : ℤ) - 1) : Rˣ) : R) ^ n) at hsim
  rw [hconj_det] at hsim
  rw [hsim, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
  have hexp : (((n : ℤ) - 1) * (n : ℤ)) = ((n * (n - 1) : ℕ) : ℤ) := by
    cases n with
    | zero => rfl
    | succ m =>
      simp
      ring
  rw [hexp, zpow_natCast, Units.val_pow_eq_pow_val]
end SplitPolarizedFrobenius

/-- Field-level Euler factor reciprocity at split places `(w, w̄)` for `1 ≤ n` and `X ≠ 0`:
`det(I_n - X Φ_{w̄}) = det(I_n - q^(n - 1) X Φ_w⁻¹)`
`= (-q^(n - 1) X)^n * det(Φ_w⁻¹ - q^(1 - n) X⁻¹ I_n)`
`= ((-q^(n - 1) X)^n / det Φ_w) * det(I_n - q^(1 - n) X⁻¹ Φ_w)`. -/
theorem det_one_sub_smul_polarized_reciprocity {F : Type u} [Field F] {n : ℕ}
    (P : SplitPolarizedFrobenius F n) (hn : 1 ≤ n) {X : F} (hX : X ≠ 0) :
    let q : F := (P.qUnit : F)
    ((1 : Matrix (Fin n) (Fin n) F) - X • P.phiWBar.val).det =
        ((1 : Matrix (Fin n) (Fin n) F) - (q ^ (n - 1) * X) • (P.phiW⁻¹).val).det ∧
      ((1 : Matrix (Fin n) (Fin n) F) - (q ^ (n - 1) * X) • (P.phiW⁻¹).val).det =
        (-(q ^ (n - 1) * X)) ^ n *
          ((P.phiW⁻¹).val - ((q ^ (n - 1))⁻¹ * X⁻¹) • (1 : Matrix (Fin n) (Fin n) F)).det ∧
      ((1 : Matrix (Fin n) (Fin n) F) - (q ^ (n - 1) * X) • (P.phiW⁻¹).val).det =
        ((-(q ^ (n - 1) * X)) ^ n / P.phiW.val.det) *
          ((1 : Matrix (Fin n) (Fin n) F) - ((q ^ (n - 1))⁻¹ * X⁻¹) • P.phiW.val).det := by
  intro q
  have hs_ne : q ^ (n - 1) * X ≠ 0 := mul_ne_zero (pow_ne_zero (n - 1) P.qUnit.ne_zero) hX
  have heval_rev : ∀ M : Matrix (Fin n) (Fin n) F,
        Polynomial.eval X M.charpolyRev = ((1 : Matrix (Fin n) (Fin n) F) - X • M).det := by
    intro M
    rw [Matrix.charpolyRev, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
      ring
    · simp [hij]
      ring
  have hsub : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by omega
  have hpow_unit : ((P.qUnit ^ ((n : ℤ) - 1) : Fˣ) : F) = q ^ (n - 1) := by
    rw [hsub, zpow_natCast, Units.val_pow_eq_pow_val]
  have h1 : ((1 : Matrix (Fin n) (Fin n) F) - X • P.phiWBar.val).det =
        ((1 : Matrix (Fin n) (Fin n) F) - (q ^ (n - 1) * X) • (P.phiW⁻¹).val).det := by
    rw [← heval_rev P.phiWBar.val, P.charpolyRev_phiWBar, heval_rev, hpow_unit, smul_smul]
    rw [mul_comm]
  have hfac1 : (1 : Matrix (Fin n) (Fin n) F) - (q ^ (n - 1) * X) • (P.phiW⁻¹).val =
        (-(q ^ (n - 1) * X)) •
          ((P.phiW⁻¹).val - ((q ^ (n - 1))⁻¹ * X⁻¹) • (1 : Matrix (Fin n) (Fin n) F)) := by
    rw [smul_sub, smul_smul]
    have hinv : -(q ^ (n - 1) * X) * ((q ^ (n - 1))⁻¹ * X⁻¹) = -1 := by
      rw [← mul_inv, neg_mul, mul_inv_cancel₀ hs_ne]
    rw [hinv]
    ext i j
    simp
    ring
  have h2 : ((1 : Matrix (Fin n) (Fin n) F) - (q ^ (n - 1) * X) • (P.phiW⁻¹).val).det =
        (-(q ^ (n - 1) * X)) ^ n *
          ((P.phiW⁻¹).val - ((q ^ (n - 1))⁻¹ * X⁻¹) • (1 : Matrix (Fin n) (Fin n) F)).det := by
    rw [hfac1, Matrix.det_smul, Fintype.card_fin]
  have hfac2 : (P.phiW⁻¹).val - ((q ^ (n - 1))⁻¹ * X⁻¹) • (1 : Matrix (Fin n) (Fin n) F) =
        (P.phiW⁻¹).val *
          ((1 : Matrix (Fin n) (Fin n) F) - ((q ^ (n - 1))⁻¹ * X⁻¹) • P.phiW.val) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Units.inv_mul]
  have hdet_inv : (P.phiW⁻¹).val.det = (P.phiW.val.det)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one])
  have h3 : ((1 : Matrix (Fin n) (Fin n) F) - (q ^ (n - 1) * X) • (P.phiW⁻¹).val).det =
        ((-(q ^ (n - 1) * X)) ^ n / P.phiW.val.det) *
          ((1 : Matrix (Fin n) (Fin n) F) - ((q ^ (n - 1))⁻¹ * X⁻¹) • P.phiW.val).det := by
    rw [h2, hfac2, Matrix.det_mul, hdet_inv, div_eq_mul_inv, mul_assoc]
  exact ⟨h1, h2, h3⟩
end PolarizedOperators

/-! ### 5. Concrete Non-Diagonal Producers and Hypothesis-Sharpness Counterexamples -/

section ConcreteProducersAndSharpness
/-- Entrywise `2 × 2` matrix multiplication criterion over a commutative ring. -/
theorem matrix_fin2_mul_eq {R : Type u} [CommRing R] {A B C : Matrix (Fin 2) (Fin 2) R}
    (h : (A 0 0 * B 0 0 + A 0 1 * B 1 0 = C 0 0 ∧ A 0 0 * B 0 1 + A 0 1 * B 1 1 = C 0 1) ∧
      A 1 0 * B 0 0 + A 1 1 * B 1 0 = C 1 0 ∧ A 1 0 * B 0 1 + A 1 1 * B 1 1 = C 1 1) :
    A * B = C := by
  rcases h with ⟨⟨h00, h01⟩, h10, h11⟩
  ext i j
  fin_cases i
  · fin_cases j
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using h00
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using h01
  · fin_cases j
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using h10
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using h11

/-- Entrywise `3 × 3` matrix multiplication criterion over a commutative ring. -/
theorem matrix_fin3_mul_eq {R : Type u} [CommRing R] {A B C : Matrix (Fin 3) (Fin 3) R}
    (h : (A 0 0 * B 0 0 + A 0 1 * B 1 0 + A 0 2 * B 2 0 = C 0 0 ∧
        A 0 0 * B 0 1 + A 0 1 * B 1 1 + A 0 2 * B 2 1 = C 0 1 ∧
        A 0 0 * B 0 2 + A 0 1 * B 1 2 + A 0 2 * B 2 2 = C 0 2) ∧
      (A 1 0 * B 0 0 + A 1 1 * B 1 0 + A 1 2 * B 2 0 = C 1 0 ∧
        A 1 0 * B 0 1 + A 1 1 * B 1 1 + A 1 2 * B 2 1 = C 1 1 ∧
        A 1 0 * B 0 2 + A 1 1 * B 1 2 + A 1 2 * B 2 2 = C 1 2) ∧
      A 2 0 * B 0 0 + A 2 1 * B 1 0 + A 2 2 * B 2 0 = C 2 0 ∧
        A 2 0 * B 0 1 + A 2 1 * B 1 1 + A 2 2 * B 2 1 = C 2 1 ∧
        A 2 0 * B 0 2 + A 2 1 * B 1 2 + A 2 2 * B 2 2 = C 2 2) :
    A * B = C := by
  rcases h with ⟨⟨h00, h01, h02⟩, ⟨h10, h11, h12⟩, h20, h21, h22⟩
  ext i j
  fin_cases i
  · fin_cases j
    · simpa [Matrix.mul_apply, Fin.sum_univ_three] using h00
    · simpa [Matrix.mul_apply, Fin.sum_univ_three] using h01
    · simpa [Matrix.mul_apply, Fin.sum_univ_three] using h02
  · fin_cases j
    · simpa [Matrix.mul_apply, Fin.sum_univ_three] using h10
    · simpa [Matrix.mul_apply, Fin.sum_univ_three] using h11
    · simpa [Matrix.mul_apply, Fin.sum_univ_three] using h12
  · fin_cases j
    · simpa [Matrix.mul_apply, Fin.sum_univ_three] using h20
    · simpa [Matrix.mul_apply, Fin.sum_univ_three] using h21
    · simpa [Matrix.mul_apply, Fin.sum_univ_three] using h22

/-- Concrete rank-`2` non-diagonal producer in `SplitUnitarySimilitude ℚ 2` (`c = 2`). -/
def upperTriSimilitudeTwo : SplitUnitarySimilitude ℚ 2 where
  g₁ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 2 else if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 1 then 3 else 0
  g₂ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 0 then -(1 / 3)
    else if i = 1 ∧ j = 1 then 2 / 3 else 0
  c := ⟨2, 1 / 2, by norm_num, by norm_num⟩
  is_similitude := matrix_fin2_mul_eq (by norm_num)

/-- Definitional multiplier of `upperTriSimilitudeTwo`. -/
theorem upperTriSimilitudeTwo_def :
    upperTriSimilitudeTwo.g₁ 0 0 = 2 ∧ upperTriSimilitudeTwo.g₁ 0 1 = 1 ∧
      (upperTriSimilitudeTwo.c : ℚ) = 2 := ⟨rfl, rfl, rfl⟩

/-- First concrete producer for `PreservesSplitPairing` (`n = 2`, `c = 2`, non-diagonal). -/
theorem preservesSplitPairing_upperTriTwo :
    PreservesSplitPairing upperTriSimilitudeTwo.g₁ upperTriSimilitudeTwo.g₂ 2 :=
  upperTriSimilitudeTwo.preservesSplitPairing

/-- Second concrete non-diagonal producer in `SplitUnitarySimilitude ℚ 3` (`c = 3`). -/
def upperTriSimilitudeThree : SplitUnitarySimilitude ℚ 3 where
  g₁ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 2 else if i = 0 ∧ j = 1 then 1
    else if i = 1 ∧ j = 1 then 1 else if i = 1 ∧ j = 2 then 1
    else if i = 2 ∧ j = 2 then 3 else 0
  g₂ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 3 / 2 else if i = 1 ∧ j = 0 then -(3 / 2)
    else if i = 1 ∧ j = 1 then 3 else if i = 2 ∧ j = 0 then 1 / 2
    else if i = 2 ∧ j = 1 then -1 else if i = 2 ∧ j = 2 then 1 else 0
  c := ⟨3, 1 / 3, by norm_num, by norm_num⟩
  is_similitude := matrix_fin3_mul_eq (by norm_num)

/-- Definitional entries and multiplier of `upperTriSimilitudeThree`. -/
theorem upperTriSimilitudeThree_def :
    upperTriSimilitudeThree.g₁ 0 0 = 2 ∧ upperTriSimilitudeThree.g₁ 0 1 = 1 ∧
      (upperTriSimilitudeThree.c : ℚ) = 3 := ⟨rfl, rfl, rfl⟩

/-- Second concrete producer for `PreservesSplitPairing` (`n = 3`, `c = 3`, non-diagonal). -/
theorem preservesSplitPairing_upperTriThree :
    PreservesSplitPairing upperTriSimilitudeThree.g₁ upperTriSimilitudeThree.g₂ 3 :=
  upperTriSimilitudeThree.preservesSplitPairing

/-- Explicit verification `det g₁ * det g₂ = 27 = 3 ^ 3` on `upperTriSimilitudeThree`. -/
theorem det_mul_det_upperTriSimilitudeThree :
    upperTriSimilitudeThree.g₁.det * upperTriSimilitudeThree.g₂.det = 27 := by
  rw [upperTriSimilitudeThree.det_mul_det]
  norm_num [upperTriSimilitudeThree]

/-- Elementary `2 × 2` upper-triangular unipotent matrix `[[1, 1], [0, 1]]` over `R`. -/
def unipotentMatTwo (R : Type u) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0

/-- Definitional expansion of `unipotentMatTwo`. -/
theorem unipotentMatTwo_def {R : Type u} [CommRing R] (i j : Fin 2) :
    unipotentMatTwo R i j = if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0 := rfl

private def unipotentInvTwo (R : Type u) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then -1 else 0

/-- First concrete integral producer for `IsSplitUnitary` (`n = 2` over `ℤ`). -/
theorem isSplitUnitary_unipotentIntTwo : IsSplitUnitary (unipotentMatTwo ℤ)
      (Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else if i = 1 ∧ j = 0 then -1 else 0) :=
  matrix_fin2_mul_eq (by norm_num [unipotentMatTwo])

/-- Second concrete integral producer for `IsSplitUnitary` (`n = 3` Heisenberg over `ℤ`). -/
theorem isSplitUnitary_heisenbergIntThree : IsSplitUnitary (Matrix.of fun i j : Fin 3 ↦
        if i = j then 1 else if i = 0 ∧ j = 1 then 1
        else if i = 0 ∧ j = 2 then 2 else if i = 1 ∧ j = 2 then 1 else 0)
      (Matrix.of fun i j : Fin 3 ↦
        if i = j then 1 else if i = 1 ∧ j = 0 then -1
        else if i = 2 ∧ j = 0 then -1 else if i = 2 ∧ j = 1 then -1 else 0) :=
  matrix_fin3_mul_eq (by norm_num)

/-- Standard `2 × 2` symplectic form `J = [[0, 1], [-1, 0]]` in `GL (Fin 2) ℚ`. -/
def symplecticFormGLTwo : Matrix.GeneralLinearGroup (Fin 2) ℚ where
  val := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
  inv := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
  val_inv := matrix_fin2_mul_eq (by norm_num)
  inv_val := matrix_fin2_mul_eq (by norm_num)

/-- Definitional underlying matrix of `symplecticFormGLTwo`. -/
theorem symplecticFormGLTwo_def (i j : Fin 2) : symplecticFormGLTwo.val i j =
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0 := rfl

/-- First concrete non-diagonal producer in `SplitPolarizedFrobenius ℚ 2` (`q = 3`). -/
def polarizedOperatorSymplecticTwo : SplitPolarizedFrobenius ℚ 2 :=
  SplitPolarizedFrobenius.ofGLAndForm upperTriSimilitudeTwo.toGL₁ symplecticFormGLTwo
    ⟨3, 1 / 3, by norm_num, by norm_num⟩

/-- Definitional projections of `polarizedOperatorSymplecticTwo`. -/
theorem polarizedOperatorSymplecticTwo_def :
    polarizedOperatorSymplecticTwo.phiW = upperTriSimilitudeTwo.toGL₁ ∧
      polarizedOperatorSymplecticTwo.polForm = symplecticFormGLTwo ∧
      (polarizedOperatorSymplecticTwo.qUnit : ℚ) = 3 := ⟨rfl, rfl, rfl⟩

/-- Second concrete non-diagonal producer in `SplitPolarizedFrobenius ℚ 3` (`q = 2`). -/
def polarizedOperatorUpperThree : SplitPolarizedFrobenius ℚ 3 :=
  SplitPolarizedFrobenius.ofGLAndForm upperTriSimilitudeThree.toGL₁ 1
    ⟨2, 1 / 2, by norm_num, by norm_num⟩

/-- Definitional projections of `polarizedOperatorUpperThree`. -/
theorem polarizedOperatorUpperThree_def :
    polarizedOperatorUpperThree.phiW = upperTriSimilitudeThree.toGL₁ ∧
      polarizedOperatorUpperThree.polForm = 1 ∧
      (polarizedOperatorUpperThree.qUnit : ℚ) = 2 := ⟨rfl, rfl, rfl⟩

/-- Explicit determinant product `det Φ_w * det Φ_{w̄} = 64 = 2 ^ 6` on
`polarizedOperatorUpperThree`. -/
theorem det_product_polarizedOperatorUpperThree : polarizedOperatorUpperThree.phiW.val.det *
        polarizedOperatorUpperThree.phiWBar.val.det = 64 := by
  rw [polarizedOperatorUpperThree.det_phiW_mul_det_phiWBar]
  norm_num [polarizedOperatorUpperThree, SplitPolarizedFrobenius.ofGLAndForm]

/-- Pythagorean unit Satake tuple `(3/5 + 4/5 i, i)` in `ℂ²`. -/
noncomputable def pythSatakeWTwo : Fin 2 → ℂ :=
  fun i ↦ if i = 0 then (3 / 5 : ℂ) + (4 / 5 : ℂ) * Complex.I else Complex.I

/-- Definitional expansion of `pythSatakeWTwo`. -/
theorem pythSatakeWTwo_def (i : Fin 2) :
    pythSatakeWTwo i = if i = 0 then (3 / 5 : ℂ) + (4 / 5 : ℂ) * Complex.I else Complex.I := rfl

/-- Conjugate-dual Pythagorean Satake tuple `(3/5 - 4/5 i, -i)` in `ℂ²`. -/
noncomputable def pythSatakeWBarTwo : Fin 2 → ℂ :=
  fun i ↦ if i = 0 then (3 / 5 : ℂ) - (4 / 5 : ℂ) * Complex.I else -Complex.I

/-- Definitional expansion of `pythSatakeWBarTwo`. -/
theorem pythSatakeWBarTwo_def (i : Fin 2) : pythSatakeWBarTwo i =
      if i = 0 then (3 / 5 : ℂ) - (4 / 5 : ℂ) * Complex.I else -Complex.I := rfl

private lemma norm_eq_one_of_re_im {z : ℂ} {a b : ℝ}
    (hre : z.re = a) (him : z.im = b) (hab : a * a + b * b = 1) : ‖z‖ = 1 := by
  have h1 : ‖z‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him, hab]
  have h0 : 0 ≤ ‖z‖ := norm_nonneg z
  nlinarith

/-- First concrete producer for `IsTemperedSatake` (`n = 2`, Pythagorean `(3/5, 4/5)`). -/
theorem isTemperedSatake_pythTwo : IsTemperedSatake pythSatakeWTwo := by
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, pythSatakeWTwo, ↓reduceIte]
    exact norm_eq_one_of_re_im (a := 3 / 5) (b := 4 / 5) (by norm_num) (by norm_num) (by norm_num)
  · simp [pythSatakeWTwo]

/-- First concrete producer for `IsConjugateDualSatake` (`n = 2`, Pythagorean unit tuple). -/
theorem isConjugateDualSatake_pythTwo :
    IsConjugateDualSatake pythSatakeWTwo pythSatakeWBarTwo := by
  intro i
  have hnorm : ‖pythSatakeWTwo i‖ = 1 := isTemperedSatake_pythTwo i
  have hne : pythSatakeWTwo i ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  refine ⟨hne, ?_⟩
  rw [inv_eq_star_of_norm_eq_one hnorm]
  fin_cases i
  · simp [pythSatakeWTwo, pythSatakeWBarTwo]
    ring
  · simp [pythSatakeWTwo, pythSatakeWBarTwo]

/-- First concrete producer for `IsPolarizedFrobenius` (`n = 2`, `q = 5`). -/
theorem isPolarizedFrobenius_pythTwo : IsPolarizedFrobenius 5
      (harrisTaylorTwist 5 2 pythSatakeWTwo) (harrisTaylorTwist 5 2 pythSatakeWBarTwo) :=
  (isConjugateDualSatake_iff_isPolarizedFrobenius (by norm_num)
    pythSatakeWTwo pythSatakeWBarTwo).mp isConjugateDualSatake_pythTwo

/-- Rank-`3` Pythagorean unit Satake tuple `(5/13 + 12/13 i, 3/5 - 4/5 i, -1)` in `ℂ³`. -/
noncomputable def pythSatakeWThree : Fin 3 → ℂ := fun i ↦
    if i = 0 then (5 / 13 : ℂ) + (12 / 13 : ℂ) * Complex.I
    else if i = 1 then (3 / 5 : ℂ) - (4 / 5 : ℂ) * Complex.I else -1

/-- Definitional expansion of `pythSatakeWThree`. -/
theorem pythSatakeWThree_def (i : Fin 3) : pythSatakeWThree i =
      if i = 0 then (5 / 13 : ℂ) + (12 / 13 : ℂ) * Complex.I
      else if i = 1 then (3 / 5 : ℂ) - (4 / 5 : ℂ) * Complex.I else -1 := rfl

/-- Conjugate-dual rank-`3` Pythagorean Satake tuple `(5/13 - 12/13 i, 3/5 + 4/5 i, -1)`. -/
noncomputable def pythSatakeWBarThree : Fin 3 → ℂ := fun i ↦
    if i = 0 then (5 / 13 : ℂ) - (12 / 13 : ℂ) * Complex.I
    else if i = 1 then (3 / 5 : ℂ) + (4 / 5 : ℂ) * Complex.I else -1

/-- Definitional expansion of `pythSatakeWBarThree`. -/
theorem pythSatakeWBarThree_def (i : Fin 3) : pythSatakeWBarThree i =
      if i = 0 then (5 / 13 : ℂ) - (12 / 13 : ℂ) * Complex.I
      else if i = 1 then (3 / 5 : ℂ) + (4 / 5 : ℂ) * Complex.I else -1 := rfl

/-- Second concrete producer for `IsTemperedSatake` (`n = 3`, Pythagorean `(5/13, 12/13)`). -/
theorem isTemperedSatake_pythThree : IsTemperedSatake pythSatakeWThree := by
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, pythSatakeWThree, ↓reduceIte]
    exact norm_eq_one_of_re_im (a := 5 / 13) (b := 12 / 13)
      (by norm_num) (by norm_num) (by norm_num)
  · have h10 : (1 : Fin 3) ≠ 0 := by decide
    simp only [Fin.mk_one, pythSatakeWThree, h10, ↓reduceIte]
    exact norm_eq_one_of_re_im (a := 3 / 5) (b := -(4 / 5))
      (by norm_num) (by norm_num) (by norm_num)
  · have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    simp [pythSatakeWThree, h20, h21]

/-- Second concrete producer for `IsConjugateDualSatake` (`n = 3`, Pythagorean unit tuple). -/
theorem isConjugateDualSatake_pythThree :
    IsConjugateDualSatake pythSatakeWThree pythSatakeWBarThree := by
  intro i
  have hnorm : ‖pythSatakeWThree i‖ = 1 := isTemperedSatake_pythThree i
  have hne : pythSatakeWThree i ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  refine ⟨hne, ?_⟩
  rw [inv_eq_star_of_norm_eq_one hnorm]
  fin_cases i
  · simp [pythSatakeWThree, pythSatakeWBarThree]
    ring
  · have h10 : (1 : Fin 3) ≠ 0 := by decide
    simp [pythSatakeWThree, pythSatakeWBarThree, h10]
  · have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    simp [pythSatakeWThree, pythSatakeWBarThree, h20, h21]

/-- Second concrete producer for `IsPolarizedFrobenius` (`n = 3`, `q = 7`). -/
theorem isPolarizedFrobenius_pythThree : IsPolarizedFrobenius 7
      (harrisTaylorTwist 7 3 pythSatakeWThree) (harrisTaylorTwist 7 3 pythSatakeWBarThree) :=
  (isConjugateDualSatake_iff_isPolarizedFrobenius (by norm_num)
    pythSatakeWThree pythSatakeWBarThree).mp isConjugateDualSatake_pythThree

/-- Non-tempered algebraic Satake pair `(2, 3i)` and `(1/2, -i/3)` showing that
`IsConjugateDualSatake` and `IsPolarizedFrobenius` hold without `IsTemperedSatake`. -/
theorem nonTempered_algebraic_conjugate_dual_two :
    let αW : Fin 2 → ℂ := fun i ↦ if i = 0 then 2 else 3 * Complex.I
    let αWBar : Fin 2 → ℂ := fun i ↦ if i = 0 then (2⁻¹ : ℂ) else -(3⁻¹ : ℂ) * Complex.I
    IsConjugateDualSatake αW αWBar ∧
      IsPolarizedFrobenius 3 (harrisTaylorTwist 3 2 αW) (harrisTaylorTwist 3 2 αWBar) ∧
      ¬ IsTemperedSatake αW := by
  intro αW αWBar
  have hDual : IsConjugateDualSatake αW αWBar := by
    intro i
    fin_cases i
    · refine ⟨by norm_num [αW], ?_⟩
      simp [αW, αWBar]
    · have h10 : (1 : Fin 2) ≠ 0 := by decide
      refine ⟨by simp [αW, h10], ?_⟩
      simp only [Fin.mk_one, αW, αWBar, h10, ↓reduceIte]
      apply eq_inv_of_mul_eq_one_left
      calc
        (-(3⁻¹ : ℂ) * Complex.I) * (3 * Complex.I)
          = -(3⁻¹ * 3) * (Complex.I * Complex.I) := by ring
        _ = 1 := by simp
  have hPol :=
    (isConjugateDualSatake_iff_isPolarizedFrobenius (q := 3) (by norm_num) αW αWBar).mp hDual
  have hNotTemp : ¬ IsTemperedSatake αW := fun hT ↦ by
    have h0 := hT 0
    simp [αW] at h0
  exact ⟨hDual, hPol, hNotTemp⟩

private lemma unipotentMatTwo_inv_eq (R : Type u) [CommRing R] :
    (unipotentMatTwo R)⁻¹ = unipotentInvTwo R := by
  have hmul : unipotentMatTwo R * unipotentInvTwo R = 1 :=
    matrix_fin2_mul_eq (by simp [unipotentMatTwo, unipotentInvTwo])
  have hdet : IsUnit (unipotentMatTwo R).det := by
    have h1 : (unipotentMatTwo R).det = 1 := by simp [Matrix.det_fin_two, unipotentMatTwo]
    rw [h1]
    exact isUnit_one
  calc
    (unipotentMatTwo R)⁻¹
      = (unipotentMatTwo R)⁻¹ * (unipotentMatTwo R * unipotentInvTwo R) := by
          rw [hmul, Matrix.mul_one]
    _ = ((unipotentMatTwo R)⁻¹ * unipotentMatTwo R) * unipotentInvTwo R := by
          rw [Matrix.mul_assoc]
    _ = unipotentInvTwo R := by
          rw [Matrix.nonsing_inv_mul (unipotentMatTwo R) hdet, Matrix.one_mul]

/-- **Sharpness counterexample 1 (necessity of transpose `ᵀ`)**: Over any nontrivial commutative
ring `R` and for any unit `c : Rˣ`, the untransposed inverse pair `(U, c • U⁻¹)` on
`U = [[1, 1], [0, 1]]` fails `Uᵀ * (c • U⁻¹) = c • 1` and fails `PreservesSplitPairing`. -/
theorem not_preservesSplitPairing_naive_inv_two {R : Type u} [CommRing R] [Nontrivial R] (c : Rˣ) :
    (unipotentMatTwo R).transpose * ((c : R) • (unipotentMatTwo R)⁻¹) ≠
        (c : R) • (1 : Matrix (Fin 2) (Fin 2) R) ∧
      ¬ PreservesSplitPairing (unipotentMatTwo R) ((c : R) • (unipotentMatTwo R)⁻¹) (c : R) := by
  have hne : (unipotentMatTwo R).transpose * ((c : R) • (unipotentMatTwo R)⁻¹) ≠
        (c : R) • (1 : Matrix (Fin 2) (Fin 2) R) := by
    intro hEq
    rw [unipotentMatTwo_inv_eq R] at hEq
    have hentry := congrFun (congrFun hEq 1) 0
    have hlhs : ((unipotentMatTwo R).transpose * ((c : R) • unipotentInvTwo R)) 1 0 = (c : R) := by
      simp [unipotentMatTwo, unipotentInvTwo, Matrix.mul_apply]
    have hrhs : ((c : R) • (1 : Matrix (Fin 2) (Fin 2) R)) 1 0 = 0 := by simp
    rw [hlhs, hrhs] at hentry
    exact c.ne_zero hentry
  exact ⟨hne, fun hPres ↦ hne ((preservesSplitPairing_iff_transpose_mul_eq _ _ _).mp hPres)⟩

/-- Specialization of the transpose sharpness counterexample to `c = 1` (`¬ IsSplitUnitary`). -/
theorem not_isSplitUnitary_naive_inv_two (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsSplitUnitary (unipotentMatTwo R) (unipotentMatTwo R)⁻¹ := by
  intro hU
  apply (not_preservesSplitPairing_naive_inv_two (1 : Rˣ)).1
  simpa [IsSplitUnitary] using hU

/-- **Sharpness counterexample 2 (necessity of cyclotomic exponent `n - 1` vs `n`)**: For every
`q : ℝ` with `1 < q`, every `n ≥ 1`, and every conjugate-dual Satake pair `(α_w, α_{w̄})`, the
Harris–Taylor Frobenius twists `β_w, β_{w̄}` never satisfy `∀ i, β_{w̄,i} = q ^ n * β_{w,i}⁻¹`. -/
theorem harrisTaylor_not_unshifted_exponent {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : 1 < q)
    {αW αWBar : Fin n → ℂ} (hDual : IsConjugateDualSatake αW αWBar) :
    ¬ (∀ i : Fin n,
        harrisTaylorTwist q n αWBar i =
          (q : ℂ) ^ n * (harrisTaylorTwist q n αW i)⁻¹) := by
  intro hBad
  have hq_pos : 0 < q := by linarith
  let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (by omega)⟩
  have hPol := (isConjugateDualSatake_iff_isPolarizedFrobenius hq_pos αW αWBar).mp hDual
  rcases (isPolarizedFrobenius_iff_natPow q _ _).mp hPol i₀ with ⟨hβ_ne, hβ_good⟩
  have hpow_eq_c : (q : ℂ) ^ n = (q : ℂ) ^ (n - 1) := by
    apply mul_right_cancel₀ (inv_ne_zero hβ_ne)
    rw [← hBad i₀, hβ_good]
  have hpow_eq_r : q ^ n = q ^ (n - 1) := by exact_mod_cast hpow_eq_c
  have hsplit : q ^ n = q ^ (n - 1) * q := by
    conv_lhs => rw [← Nat.sub_add_cancel hn]
    exact pow_succ q (n - 1)
  have hqm1_pos : 0 < q ^ (n - 1) := pow_pos hq_pos (n - 1)
  have hq_eq_one : q = 1 := by
    apply mul_left_cancel₀ hqm1_pos.ne'
    linarith [hpow_eq_r, hsplit]
  linarith
end ConcreteProducersAndSharpness
end GaloisRepresentations.SplitPlaceCompatibility.SplitPrimeDescent
