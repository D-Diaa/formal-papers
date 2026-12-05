module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hermitian Rank Stratification and Local Whittaker Factorization on Unitary Siegel Groups

For `m ≥ 1`, let `U(m, m)` be the quasi-split unitary group of the standard `2m × 2m` split
skew-Hermitian form `J_m = [[0, I_m], [-I_m, 0]]`, with Siegel parabolic subgroup `P_m = M_m N_m`,
unipotent radical `N_m` parameterized by `m × m` Hermitian matrices `X = Xᴴ`, and Levi congruence
action `g · X = g X gᴴ`. Following Kudla–Rallis (1988, 1994), Tan (1999), and Ichino (2004), this
module establishes:

1. **Siegel parabolic geometry and self-dual trace pairing**: `splitSkewForm`, `IsSplitUnitary`,
   `IsSiegelParabolic`, `siegelRadical`, `leviCongruence`, `siegelLevi`, nondegeneracy and
   Hermitian self-duality of `tracePairing`, and unitarity of `fourierChar`.
2. **Bruhat double-coset stratification and top-cell isolation**: `bruhatWeyl` for `0 ≤ r ≤ m`,
   stabilizer characterization `IsBruhatStabilizer`, kernel law `β * upperProj m r = 0`, and
   character oscillation `fourierChar β X = -1` isolating `r = m` when `IsUnit β.det`.
3. **Convergence half-plane and unramified local Euler factors**: nonvanishing of
   `localEulerFactor` and `siegelInvEuler` across `IsSiegelConvergent` (`m / 2 < s.re`).

## Main declarations

* `NumberTheory.Automorphic.HermitianFourierOrbit.splitSkewForm`,
  `NumberTheory.Automorphic.HermitianFourierOrbit.IsSplitUnitary`,
  `NumberTheory.Automorphic.HermitianFourierOrbit.IsSiegelParabolic`,
  `NumberTheory.Automorphic.HermitianFourierOrbit.siegelRadical`,
  `NumberTheory.Automorphic.HermitianFourierOrbit.leviCongruence`,
  `NumberTheory.Automorphic.HermitianFourierOrbit.siegelLevi`
* `NumberTheory.Automorphic.HermitianFourierOrbit.tracePairing`,
  `NumberTheory.Automorphic.HermitianFourierOrbit.tracePairingLinear`,
  `NumberTheory.Automorphic.HermitianFourierOrbit.fourierChar`,
  `NumberTheory.Automorphic.HermitianFourierOrbit.bruhatWeyl`,
  `NumberTheory.Automorphic.HermitianFourierOrbit.IsBruhatStabilizer`,
  `NumberTheory.Automorphic.HermitianFourierOrbit.bruhat_sum_eq_top_cell`
* `NumberTheory.Automorphic.HermitianFourierOrbit.IsSiegelConvergent`,
  `NumberTheory.Automorphic.HermitianFourierOrbit.localEulerFactor`,
  `NumberTheory.Automorphic.HermitianFourierOrbit.siegelInvEuler`,
  `NumberTheory.Automorphic.HermitianFourierOrbit.siegelInvEuler_ne_zero`

## References

* S. S. Kudla and S. Rallis, *Israel J. Math.* 61 (1988), 179–207, Sec. 1, and *Ann. of Math.*
  (2) 140 (1994), 1–80, Sec. 1–2 and Thm. 1.1.
* V. Tan, *Canad. J. Math.* 51 (1999), 164–175, Sec. 2, and *Trans. Amer. Math. Soc.* 351 (1999),
  2429–2448, Prop. 2.1, with A. Ichino, *Math. Z.* 247 (2004), 241–277, Sec. 2.
-/

@[expose] public section

open scoped Matrix

namespace NumberTheory.Automorphic.HermitianFourierOrbit

/-! ### 1. Split Skew-Hermitian Form and Siegel Parabolic Levi-Unipotent Geometry -/

/-- Standard `2m × 2m` split skew-Hermitian block matrix `[[0, I_m], [-I_m, 0]]`. -/
def splitSkewForm (m : ℕ) (K : Type*) [Zero K] [One K] [Neg K] :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K :=
  Matrix.fromBlocks 0 1 (-1) 0

/-- Skew-Hermitian symmetry `J_mᴴ = -J_m` of `splitSkewForm`. -/
@[scoped simp] theorem conjTranspose_splitSkewForm (m : ℕ) (K : Type*) [CommRing K] [StarRing K] :
    (splitSkewForm m K)ᴴ = -splitSkewForm m K := by
  unfold splitSkewForm
  rw [Matrix.fromBlocks_conjTranspose, Matrix.ext_iff_blocks]
  simp [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]

/-- Involution identity `J_m * J_m = -I_{2m}`. -/
@[scoped simp] theorem splitSkewForm_mul_self (m : ℕ) (K : Type*) [CommRing K] :
    splitSkewForm m K * splitSkewForm m K = -1 := by
  unfold splitSkewForm
  rw [Matrix.fromBlocks_multiply]
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j => simp [Matrix.one_apply]
    | inr j => simp
  | inr i =>
    cases j with
    | inl j => simp
    | inr j => simp [Matrix.one_apply]

/-- Determinant `det(J_m) = 1` of the split skew-Hermitian form in every genus `m`. -/
theorem det_splitSkewForm (m : ℕ) (K : Type*) [CommRing K] :
    (splitSkewForm m K).det = 1 := by
  let U : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K := Matrix.fromBlocks 1 1 0 1
  have hU : U.det = 1 := by
    dsimp [U]
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  have hprod : U * splitSkewForm m K * U = Matrix.fromBlocks (-1) 0 (-1) (-1) := by
    dsimp [U, splitSkewForm]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp
  have hdet := congrArg Matrix.det hprod
  rw [Matrix.det_mul, Matrix.det_mul, hU, one_mul, mul_one] at hdet
  rw [hdet, Matrix.det_fromBlocks_zero₁₂, ← Matrix.det_mul]
  have hneg : (-1 : Matrix (Fin m) (Fin m) K) * (-1) = 1 := by simp
  rw [hneg, Matrix.det_one]

/-- The determinant of `splitSkewForm m K` is a unit in `K`. -/
theorem isUnit_det_splitSkewForm (m : ℕ) (K : Type*) [CommRing K] :
    IsUnit (splitSkewForm m K).det :=
  (det_splitSkewForm m K).symm ▸ isUnit_one

/-- Membership predicate `gᴴ * J_m * g = J_m` for the quasi-split unitary group `U(m, m)(K)`. -/
def IsSplitUnitary (m : ℕ) {K : Type*} [CommRing K] [StarRing K]
    (g : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) : Prop :=
  gᴴ * splitSkewForm m K * g = splitSkewForm m K

/-- The `2m × 2m` identity matrix lies in `U(m, m)(K)`. -/
theorem isSplitUnitary_one (m : ℕ) (K : Type*) [CommRing K] [StarRing K] :
    IsSplitUnitary m (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) := by
  unfold IsSplitUnitary
  rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- The split form `J_m` itself lies in the quasi-split unitary group `U(m, m)(K)`. -/
theorem isSplitUnitary_splitSkewForm (m : ℕ) (K : Type*) [CommRing K] [StarRing K] :
    IsSplitUnitary m (splitSkewForm m K) := by
  unfold IsSplitUnitary
  rw [conjTranspose_splitSkewForm, neg_mul, splitSkewForm_mul_self, neg_neg, Matrix.one_mul]

/-- Multiplicative closure of `IsSplitUnitary`. -/
theorem isSplitUnitary_mul {m : ℕ} {K : Type*} [CommRing K] [StarRing K]
    {g₁ g₂ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K}
    (h₁ : IsSplitUnitary m g₁) (h₂ : IsSplitUnitary m g₂) : IsSplitUnitary m (g₁ * g₂) := by
  unfold IsSplitUnitary at h₁ h₂ ⊢
  rw [Matrix.conjTranspose_mul]
  calc
    g₂ᴴ * g₁ᴴ * splitSkewForm m K * (g₁ * g₂)
      = g₂ᴴ * (g₁ᴴ * splitSkewForm m K * g₁) * g₂ := by simp only [Matrix.mul_assoc]
    _ = g₂ᴴ * splitSkewForm m K * g₂ := by rw [h₁]
    _ = splitSkewForm m K := h₂

/-- Siegel parabolic subgroup predicate `P_m(K) ⊆ U(m, m)(K)` (`toBlocks₂₁ = 0`). -/
def IsSiegelParabolic (m : ℕ) {K : Type*} [CommRing K] [StarRing K]
    (p : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) : Prop :=
  IsSplitUnitary m p ∧ p.toBlocks₂₁ = 0

/-- The identity `2m × 2m` matrix belongs to `P_m(K)`. -/
theorem isSiegelParabolic_one (m : ℕ) (K : Type*) [CommRing K] [StarRing K] :
    IsSiegelParabolic m (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) :=
  ⟨isSplitUnitary_one m K, by rw [← Matrix.fromBlocks_one, Matrix.toBlocks_fromBlocks₂₁]⟩

/-- Multiplicative closure of `IsSiegelParabolic`. -/
theorem isSiegelParabolic_mul {m : ℕ} {K : Type*} [CommRing K] [StarRing K]
    {p₁ p₂ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K}
    (h₁ : IsSiegelParabolic m p₁) (h₂ : IsSiegelParabolic m p₂) :
    IsSiegelParabolic m (p₁ * p₂) := by
  refine ⟨isSplitUnitary_mul h₁.1 h₂.1, ?_⟩
  rw [← Matrix.fromBlocks_toBlocks p₁, ← Matrix.fromBlocks_toBlocks p₂,
    Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₂₁, h₁.2, h₂.2]
  simp

/-- Upper-triangular unipotent Siegel block matrix `n(X) = [[1, X], [0, 1]]`. -/
def siegelRadical {m : ℕ} {K : Type*} [Zero K] [One K] (X : Matrix (Fin m) (Fin m) K) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K :=
  Matrix.fromBlocks 1 X 0 1

/-- Identity normalization `siegelRadical 0 = 1`. -/
@[scoped simp] theorem siegelRadical_zero (m : ℕ) (K : Type*) [Zero K] [One K] :
    siegelRadical (0 : Matrix (Fin m) (Fin m) K) = 1 :=
  Matrix.fromBlocks_one

/-- Homomorphism law `n(X) * n(Y) = n(X + Y)` on `siegelRadical`. -/
@[scoped simp] theorem siegelRadical_mul {m : ℕ} {K : Type*} [CommRing K]
    (X Y : Matrix (Fin m) (Fin m) K) :
    siegelRadical X * siegelRadical Y = siegelRadical (X + Y) := by
  unfold siegelRadical
  rw [Matrix.fromBlocks_multiply]
  simp [add_comm]

/-- Normalized determinant `det(n(X)) = 1` of every unipotent Siegel matrix. -/
@[scoped simp] theorem det_siegelRadical {m : ℕ} {K : Type*} [CommRing K]
    (X : Matrix (Fin m) (Fin m) K) : (siegelRadical X).det = 1 := by
  unfold siegelRadical
  rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

/-- Inverse relation `n(X) * n(-X) = 1`. -/
theorem siegelRadical_mul_neg {m : ℕ} {K : Type*} [CommRing K] (X : Matrix (Fin m) (Fin m) K) :
    siegelRadical X * siegelRadical (-X) = 1 := by
  rw [siegelRadical_mul, add_neg_cancel, siegelRadical_zero]

/-- `siegelRadical X` lies in `U(m, m)(K)` if and only if `X` is Hermitian (`Xᴴ = X`). -/
theorem isSplitUnitary_siegelRadical_iff {m : ℕ} {K : Type*} [CommRing K] [StarRing K]
    {X : Matrix (Fin m) (Fin m) K} : IsSplitUnitary m (siegelRadical X) ↔ X.IsHermitian := by
  unfold IsSplitUnitary siegelRadical splitSkewForm
  rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.conjTranspose_one, Matrix.conjTranspose_zero, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, neg_mul, Matrix.fromBlocks_inj, true_and]
  rw [add_comm (-X) Xᴴ, ← sub_eq_add_neg, sub_eq_zero]
  exact Iff.rfl

/-- For Hermitian `X`, `siegelRadical X` belongs to `P_m(K)`. -/
theorem isSiegelParabolic_siegelRadical {m : ℕ} {K : Type*} [CommRing K] [StarRing K]
    {X : Matrix (Fin m) (Fin m) K} (hX : X.IsHermitian) :
    IsSiegelParabolic m (siegelRadical X) :=
  ⟨isSplitUnitary_siegelRadical_iff.mpr hX, rfl⟩

/-- Siegel Levi congruence action `(g, X) ↦ g * X * gᴴ` on `m × m` matrices. -/
def leviCongruence {m : ℕ} {K : Type*} [CommRing K] [StarRing K]
    (g X : Matrix (Fin m) (Fin m) K) : Matrix (Fin m) (Fin m) K :=
  g * X * gᴴ

/-- Identity law `leviCongruence 1 X = X`. -/
@[scoped simp] theorem leviCongruence_one {m : ℕ} {K : Type*} [CommRing K] [StarRing K]
    (X : Matrix (Fin m) (Fin m) K) : leviCongruence 1 X = X := by
  unfold leviCongruence
  rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- Associativity `leviCongruence (g₁ * g₂) X = leviCongruence g₁ (leviCongruence g₂ X)`. -/
theorem leviCongruence_mul {m : ℕ} {K : Type*} [CommRing K] [StarRing K]
    (g₁ g₂ X : Matrix (Fin m) (Fin m) K) :
    leviCongruence (g₁ * g₂) X = leviCongruence g₁ (leviCongruence g₂ X) := by
  unfold leviCongruence
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Preservation of `Matrix.IsHermitian` under `leviCongruence`. -/
theorem isHermitian_leviCongruence {m : ℕ} {K : Type*} [CommRing K] [StarRing K]
    (g : Matrix (Fin m) (Fin m) K) {X : Matrix (Fin m) (Fin m) K} (hX : X.IsHermitian) :
    (leviCongruence g X).IsHermitian :=
  Matrix.isHermitian_mul_mul_conjTranspose g hX

/-- Determinant scaling `det(g * X * gᴴ) = det g * det X * star (det g)`. -/
theorem det_leviCongruence {m : ℕ} {K : Type*} [CommRing K] [StarRing K]
    (g X : Matrix (Fin m) (Fin m) K) :
    (leviCongruence g X).det = g.det * X.det * star g.det := by
  unfold leviCongruence
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]

/-- Preservation of nonsingularity `IsUnit β.det` under invertible `leviCongruence g`. -/
theorem isUnit_det_leviCongruence {m : ℕ} {K : Type*} [CommRing K] [StarRing K]
    {g β : Matrix (Fin m) (Fin m) K} (hg : IsUnit g.det) (hβ : IsUnit β.det) :
    IsUnit (leviCongruence g β).det := by
  rw [det_leviCongruence]
  exact (hg.mul hβ).mul hg.star

/-- Equivalence `IsUnit (leviCongruence g β).det ↔ IsUnit β.det` when `IsUnit g.det`. -/
theorem isUnit_det_leviCongruence_iff {m : ℕ} {K : Type*} [CommRing K] [StarRing K]
    {g β : Matrix (Fin m) (Fin m) K} (hg : IsUnit g.det) :
    IsUnit (leviCongruence g β).det ↔ IsUnit β.det := by
  refine ⟨fun h => ?_, isUnit_det_leviCongruence hg⟩
  have hinv : IsUnit (g⁻¹).det := (Matrix.det_nonsing_inv g).symm ▸ hg.ringInverse
  have hback := isUnit_det_leviCongruence hinv h
  rwa [← leviCongruence_mul, Matrix.nonsing_inv_mul _ hg, leviCongruence_one] at hback

/-- Block-diagonal Siegel Levi matrix `m(g) = [[g, 0], [0, (gᴴ)⁻¹]]`. -/
noncomputable def siegelLevi {m : ℕ} {K : Type*} [CommRing K] [StarRing K]
    (g : Matrix (Fin m) (Fin m) K) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K :=
  Matrix.fromBlocks g 0 0 (gᴴ)⁻¹

/-- Whenever `IsUnit g.det`, `siegelLevi g` belongs to `P_m(K) ⊆ U(m, m)(K)`. -/
theorem isSiegelParabolic_siegelLevi {m : ℕ} {K : Type*} [CommRing K] [StarRing K]
    {g : Matrix (Fin m) (Fin m) K} (hg : IsUnit g.det) :
    IsSiegelParabolic m (siegelLevi g) := by
  have hgstar : IsUnit gᴴ.det := (Matrix.det_conjTranspose g).symm ▸ hg.star
  refine ⟨?_, rfl⟩
  unfold IsSplitUnitary siegelLevi splitSkewForm
  rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  have hleft : gᴴ * (gᴴ)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hgstar
  have hright : ((gᴴ)⁻¹)ᴴ * g = 1 := by
    rw [Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_conjTranspose]
    exact Matrix.nonsing_inv_mul _ hg
  simp [hleft, hright]

/-- Conjugation law `m(g) * n(X) * m(g⁻¹) = n(g X gᴴ)` for `IsUnit g.det`. -/
theorem siegelLevi_conj_siegelRadical {m : ℕ} {K : Type*} [CommRing K] [StarRing K]
    {g : Matrix (Fin m) (Fin m) K} (hg : IsUnit g.det) (X : Matrix (Fin m) (Fin m) K) :
    siegelLevi g * siegelRadical X * siegelLevi g⁻¹ = siegelRadical (leviCongruence g X) := by
  have hgh : IsUnit gᴴ.det := (Matrix.det_conjTranspose g).symm ▸ hg.star
  have hinv_conj : ((g⁻¹)ᴴ)⁻¹ = gᴴ := by
    rw [Matrix.conjTranspose_nonsing_inv]
    exact Matrix.inv_eq_left_inv (Matrix.mul_nonsing_inv _ hgh)
  unfold siegelLevi siegelRadical leviCongruence
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [hinv_conj, Matrix.mul_nonsing_inv _ hg, Matrix.nonsing_inv_mul _ hgh]

/-- Weyl–Levi intertwining `J_m * n(g Y gᴴ) * m(g) = m((gᴴ)⁻¹) * J_m * n(Y)`. -/
theorem splitSkew_radical_levi {m : ℕ} {K : Type*} [CommRing K] [StarRing K]
    {g : Matrix (Fin m) (Fin m) K} (hg : IsUnit g.det) (Y : Matrix (Fin m) (Fin m) K) :
    splitSkewForm m K * siegelRadical (leviCongruence g Y) * siegelLevi g =
      siegelLevi (gᴴ)⁻¹ * splitSkewForm m K * siegelRadical Y := by
  have hgh : IsUnit gᴴ.det := (Matrix.det_conjTranspose g).symm ▸ hg.star
  have hdouble : (((gᴴ)⁻¹)ᴴ)⁻¹ = g := by
    rw [Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_conjTranspose]
    exact Matrix.inv_eq_left_inv (Matrix.mul_nonsing_inv _ hg)
  unfold splitSkewForm siegelRadical siegelLevi leviCongruence
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, hdouble]
  simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    neg_mul, mul_neg, neg_zero, Matrix.fromBlocks_inj, true_and]
  rw [Matrix.mul_assoc (g * Y) gᴴ (gᴴ)⁻¹, Matrix.mul_nonsing_inv _ hgh, Matrix.mul_one]

/-! ### 2. Self-Dual Matrix Trace Pairing and Unitary Additive Fourier Character -/

/-- Canonical bilinear matrix trace pairing `⟨B, X⟩ = tr(B * X)` on `m × m` matrices. -/
def tracePairing {m : ℕ} {K : Type*} [CommRing K] (B X : Matrix (Fin m) (Fin m) K) : K :=
  (B * X).trace

/-- Left zero absorption `tracePairing 0 X = 0`. -/
@[scoped simp] theorem tracePairing_zero_left {m : ℕ} {K : Type*} [CommRing K]
    (X : Matrix (Fin m) (Fin m) K) : tracePairing 0 X = 0 := by
  unfold tracePairing
  rw [Matrix.zero_mul, Matrix.trace_zero]

/-- Right zero absorption `tracePairing B 0 = 0`. -/
@[scoped simp] theorem tracePairing_zero_right {m : ℕ} {K : Type*} [CommRing K]
    (B : Matrix (Fin m) (Fin m) K) : tracePairing B 0 = 0 := by
  unfold tracePairing
  rw [Matrix.mul_zero, Matrix.trace_zero]

/-- Symmetry `tracePairing B X = tracePairing X B`. -/
theorem tracePairing_comm {m : ℕ} {K : Type*} [CommRing K] (B X : Matrix (Fin m) (Fin m) K) :
    tracePairing B X = tracePairing X B :=
  Matrix.trace_mul_comm B X

/-- Left additivity of `tracePairing`. -/
theorem tracePairing_add_left {m : ℕ} {K : Type*} [CommRing K]
    (B₁ B₂ X : Matrix (Fin m) (Fin m) K) :
    tracePairing (B₁ + B₂) X = tracePairing B₁ X + tracePairing B₂ X := by
  unfold tracePairing
  rw [Matrix.add_mul, Matrix.trace_add]

/-- Right additivity of `tracePairing`. -/
theorem tracePairing_add_right {m : ℕ} {K : Type*} [CommRing K]
    (B X₁ X₂ : Matrix (Fin m) (Fin m) K) :
    tracePairing B (X₁ + X₂) = tracePairing B X₁ + tracePairing B X₂ := by
  unfold tracePairing
  rw [Matrix.mul_add, Matrix.trace_add]

/-- Adjointness `⟨B, g X gᴴ⟩ = ⟨gᴴ B g, X⟩` of `leviCongruence` under `tracePairing`. -/
theorem tracePairing_leviCongruence {m : ℕ} {K : Type*} [CommRing K] [StarRing K]
    (g B X : Matrix (Fin m) (Fin m) K) :
    tracePairing B (leviCongruence g X) = tracePairing (leviCongruence gᴴ B) X := by
  unfold tracePairing leviCongruence
  rw [Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc B (g * X) gᴴ,
    Matrix.trace_mul_comm _ gᴴ]
  simp only [Matrix.mul_assoc]

/-- Bundled `K`-linear functional `X ↦ tr(B * X)` induced by `B`. -/
def tracePairingLinear {m : ℕ} {K : Type*} [CommRing K]
    (B : Matrix (Fin m) (Fin m) K) : Matrix (Fin m) (Fin m) K →ₗ[K] K where
  toFun X := tracePairing B X
  map_add' X Y := tracePairing_add_right B X Y
  map_smul' c X := by
    unfold tracePairing
    rw [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply]

/-- Evaluation rule for `tracePairingLinear`. -/
@[scoped simp] theorem tracePairingLinear_apply {m : ℕ} {K : Type*} [CommRing K]
    (B X : Matrix (Fin m) (Fin m) K) : tracePairingLinear B X = tracePairing B X :=
  rfl

/-- Nondegeneracy: if `tracePairing B X = 0` for all `B`, then `X = 0`. -/
theorem eq_zero_of_forall_tracePairing {m : ℕ} {K : Type*} [CommRing K]
    {X : Matrix (Fin m) (Fin m) K}
    (h : ∀ B : Matrix (Fin m) (Fin m) K, tracePairing B X = 0) : X = 0 := by
  rw [Matrix.ext_iff_trace_mul_left]
  intro B
  rw [Matrix.mul_zero, Matrix.trace_zero]
  exact h B

/-- Exact separation equivalence `(∀ B, tracePairing B X = 0) ↔ X = 0`. -/
theorem tracePairing_eq_zero_forall_iff {m : ℕ} {K : Type*} [CommRing K]
    {X : Matrix (Fin m) (Fin m) K} :
    (∀ B : Matrix (Fin m) (Fin m) K, tracePairing B X = 0) ↔ X = 0 :=
  ⟨eq_zero_of_forall_tracePairing, fun hX B => by rw [hX, tracePairing_zero_right]⟩

/-- Star-invariance `star ⟨B, X⟩ = ⟨B, X⟩` on Hermitian matrices `B, X`. -/
theorem star_tracePairing_of_isHermitian {m : ℕ} {K : Type*} [CommRing K] [StarRing K]
    {B X : Matrix (Fin m) (Fin m) K} (hB : B.IsHermitian) (hX : X.IsHermitian) :
    star (tracePairing B X) = tracePairing B X := by
  unfold tracePairing
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hX.eq, hB.eq]
  exact Matrix.trace_mul_comm X B

/-- Real-valuedness `(tracePairing B X).im = 0` for complex Hermitian matrices `B, X`. -/
theorem im_tracePairing_eq_zero {m : ℕ} {B X : Matrix (Fin m) (Fin m) ℂ}
    (hB : B.IsHermitian) (hX : X.IsHermitian) : (tracePairing B X).im = 0 := by
  have hstar := star_tracePairing_of_isHermitian hB hX
  rwa [Complex.star_def, Complex.conj_eq_iff_im] at hstar

/-- Nonnegativity and realness of `tracePairing Aᴴ A = ∑ i, ∑ j, ‖A j i‖²` over `ℂ`. -/
theorem tracePairing_conjTranspose_self_nonneg {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    0 ≤ (tracePairing Aᴴ A).re ∧ (tracePairing Aᴴ A).im = 0 := by
  have hexpand : tracePairing Aᴴ A = ∑ i : Fin m, ∑ j : Fin m, (Complex.normSq (A j i) : ℂ) := by
    unfold tracePairing Matrix.trace Matrix.diag
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj]
  rw [hexpand]
  refine ⟨?_, by simp only [Complex.im_sum, Complex.ofReal_im, Finset.sum_const_zero]⟩
  simp only [Complex.re_sum, Complex.ofReal_re]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

/-- Positive-definiteness `tracePairing Aᴴ A = 0 ↔ A = 0` over `ℂ`. -/
theorem tracePairing_conjTranspose_self_eq_zero {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} :
    tracePairing Aᴴ A = 0 ↔ A = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, tracePairing_zero_right]⟩
  have hre : (∑ i : Fin m, ∑ j : Fin m, Complex.normSq (A j i)) = 0 := by
    have hexpand : (tracePairing Aᴴ A).re = ∑ i : Fin m, ∑ j : Fin m, Complex.normSq (A j i) := by
      unfold tracePairing Matrix.trace Matrix.diag
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Complex.re_sum]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
    rw [← hexpand, h, Complex.zero_re]
  ext j i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _).mp hre i (Finset.mem_univ i)
  exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    fun _ _ => Complex.normSq_nonneg _).mp hi j (Finset.mem_univ j))

/-- Self-duality of complex Hermitian `m × m` matrices under `tracePairing`. -/
theorem eq_zero_of_hermitian_tracePairing {m : ℕ} {X : Matrix (Fin m) (Fin m) ℂ}
    (hX : X.IsHermitian)
    (h : ∀ B : Matrix (Fin m) (Fin m) ℂ, B.IsHermitian → tracePairing B X = 0) : X = 0 :=
  tracePairing_conjTranspose_self_eq_zero.mp (hX.eq.symm ▸ h X hX)

/-- Unitary additive Fourier character `ψ_B(X) = exp(2πi · tr(B * X))` on `m × m` matrices. -/
noncomputable def fourierChar {m : ℕ} (B X : Matrix (Fin m) (Fin m) ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * tracePairing B X)

/-- Identity evaluation `fourierChar B 0 = 1`. -/
@[scoped simp] theorem fourierChar_zero_right {m : ℕ} (B : Matrix (Fin m) (Fin m) ℂ) :
    fourierChar B 0 = 1 := by
  unfold fourierChar
  rw [tracePairing_zero_right, mul_zero, Complex.exp_zero]

/-- Character additivity `fourierChar B (X + Y) = fourierChar B X * fourierChar B Y`. -/
theorem fourierChar_add_right {m : ℕ} (B X Y : Matrix (Fin m) (Fin m) ℂ) :
    fourierChar B (X + Y) = fourierChar B X * fourierChar B Y := by
  unfold fourierChar
  rw [tracePairing_add_right, mul_add, Complex.exp_add]

/-- Contragredient Levi covariance `ψ_B(g X gᴴ) = ψ_{gᴴ B g}(X)`. -/
theorem fourierChar_leviCongruence {m : ℕ} (g B X : Matrix (Fin m) (Fin m) ℂ) :
    fourierChar B (leviCongruence g X) = fourierChar (leviCongruence gᴴ B) X := by
  unfold fourierChar
  rw [tracePairing_leviCongruence]

/-- Modulus-one law `‖fourierChar B X‖ = 1` for complex Hermitian matrices `B, X`. -/
theorem norm_fourierChar_of_isHermitian {m : ℕ} {B X : Matrix (Fin m) (Fin m) ℂ}
    (hB : B.IsHermitian) (hX : X.IsHermitian) : ‖fourierChar B X‖ = 1 := by
  unfold fourierChar
  have him := im_tracePairing_eq_zero hB hX
  have hreal : tracePairing B X = ((tracePairing B X).re : ℂ) :=
    Complex.ext (by simp) (by simpa using him)
  have hexp : (2 : ℂ) * Real.pi * Complex.I * ((tracePairing B X).re : ℂ) =
      ((2 * Real.pi * (tracePairing B X).re : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hreal, hexp]
  exact Complex.norm_exp_ofReal_mul_I _

/-! ### 3. Bruhat Double-Coset Stratification and Nonsingular Top-Cell Isolation -/

/-- Upper `(m - r)`-block coordinate projection on `Fin m` (`1` on `i + r < m`). -/
def upperProj (m r : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.diagonal fun i : Fin m => if (i : ℕ) + r < m then 1 else 0

/-- Complementary lower `r`-block coordinate projection `1 - upperProj m r` on `Fin m`. -/
def lowerProj (m r : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  1 - upperProj m r

/-- Diagonal characterization of `upperProj m r` via `m - r` whenever `r ≤ m`. -/
theorem upperProj_apply_of_le {m r : ℕ} (hr : r ≤ m) (i : Fin m) :
    upperProj m r i i = if (i : ℕ) < m - r then 1 else 0 := by
  unfold upperProj
  rw [Matrix.diagonal_apply_eq]
  have hiff : (i : ℕ) + r < m ↔ (i : ℕ) < m - r := by omega
  by_cases hlt : (i : ℕ) < m - r
  · simp [hlt, hiff.mpr hlt]
  · simp [hlt, mt hiff.mp hlt]

/-- Partition of unity `upperProj m r + lowerProj m r = 1`. -/
theorem upperProj_add_lowerProj (m r : ℕ) : upperProj m r + lowerProj m r = 1 := by
  unfold lowerProj
  abel

/-- Idempotence `P₀ * P₀ = P₀` of `upperProj m r`. -/
theorem upperProj_mul_self (m r : ℕ) : upperProj m r * upperProj m r = upperProj m r := by
  unfold upperProj
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases h : (i : ℕ) + r < m
  · simp [h]
  · simp [h]

/-- Idempotence `P₁ * P₁ = P₁` of `lowerProj m r`. -/
theorem lowerProj_mul_self (m r : ℕ) : lowerProj m r * lowerProj m r = lowerProj m r := by
  unfold lowerProj
  simp only [mul_sub, sub_mul, Matrix.mul_one, Matrix.one_mul, upperProj_mul_self]
  abel

/-- Mutual orthogonality `P₀ * P₁ = 0` and `P₁ * P₀ = 0` of `upperProj` and `lowerProj`. -/
theorem upperProj_mul_lowerProj (m r : ℕ) :
    upperProj m r * lowerProj m r = 0 ∧ lowerProj m r * upperProj m r = 0 := by
  unfold lowerProj
  exact ⟨by rw [mul_sub, Matrix.mul_one, upperProj_mul_self, sub_self],
    by rw [sub_mul, Matrix.one_mul, upperProj_mul_self, sub_self]⟩

/-- Hermitian symmetry of both `upperProj m r` and `lowerProj m r`. -/
theorem isHermitian_upperProj_lowerProj (m r : ℕ) :
    (upperProj m r).IsHermitian ∧ (lowerProj m r).IsHermitian := by
  have hup : (upperProj m r).IsHermitian := by
    unfold upperProj
    rw [Matrix.isHermitian_diagonal_iff]
    intro i
    rw [isSelfAdjoint_iff]
    by_cases h : (i : ℕ) + r < m
    · simp [h]
    · simp [h]
  exact ⟨hup, Matrix.isHermitian_one.sub hup⟩

/-- Endpoint projections `upperProj m 0 = 1` and `upperProj m m = 0`. -/
theorem upperProj_zero_and_self (m : ℕ) : upperProj m 0 = 1 ∧ upperProj m m = 0 := by
  refine ⟨?_, ?_⟩
  · unfold upperProj
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  · unfold upperProj
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Matrix.diagonal_apply_ne _ hij]

/-- Nonvanishing `upperProj m r ≠ 0` whenever `r < m`. -/
theorem upperProj_ne_zero_of_lt {m r : ℕ} (hr : r < m) : upperProj m r ≠ 0 := by
  intro hzero
  let i₀ : Fin m := ⟨0, by omega⟩
  have hentry : upperProj m r i₀ i₀ = 0 := by rw [hzero, Matrix.zero_apply]
  unfold upperProj at hentry
  rw [Matrix.diagonal_apply_eq] at hentry
  have hlt : (i₀ : ℕ) + r < m := by
    change 0 + r < m
    omega
  simp only [hlt, ↓reduceIte] at hentry
  exact one_ne_zero hentry

/-- Explicit `2m × 2m` Bruhat Weyl representative `w_r = [[P₀, P₁], [-P₁, P₀]]`. -/
def bruhatWeyl (m : ℕ) (r : Fin (m + 1)) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
  Matrix.fromBlocks (upperProj m r) (lowerProj m r) (-lowerProj m r) (upperProj m r)

/-- Every Weyl partial inversion `bruhatWeyl m r` lies in `U(m, m)(ℂ)`. -/
theorem isSplitUnitary_bruhatWeyl (m : ℕ) (r : Fin (m + 1)) :
    IsSplitUnitary m (bruhatWeyl m r) := by
  obtain ⟨hP₀, hP₁⟩ := isHermitian_upperProj_lowerProj m r
  obtain ⟨h01, h10⟩ := upperProj_mul_lowerProj m r
  unfold IsSplitUnitary bruhatWeyl splitSkewForm
  rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_neg, hP₀.eq, hP₁.eq,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.mul_one, neg_mul, mul_neg, neg_neg, neg_zero,
    add_zero, zero_add]
  rw [upperProj_mul_self, lowerProj_mul_self, h01, h10, neg_zero, add_zero,
    add_comm (lowerProj m r) (upperProj m r), upperProj_add_lowerProj]
  have hneg : -upperProj m r + -lowerProj m r = -(upperProj m r + lowerProj m r) := by abel
  rw [hneg, upperProj_add_lowerProj]

/-- Unitarity `(bruhatWeyl m r)ᴴ * bruhatWeyl m r = 1`. -/
theorem bruhatWeyl_conjTranspose_mul_self (m : ℕ) (r : Fin (m + 1)) :
    (bruhatWeyl m r)ᴴ * bruhatWeyl m r = 1 := by
  obtain ⟨hP₀, hP₁⟩ := isHermitian_upperProj_lowerProj m r
  obtain ⟨h01, h10⟩ := upperProj_mul_lowerProj m r
  unfold bruhatWeyl
  rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_neg, hP₀.eq, hP₁.eq,
    Matrix.fromBlocks_multiply]
  simp only [neg_mul, mul_neg, neg_neg]
  rw [upperProj_mul_self, lowerProj_mul_self, h01, h10,
    add_comm (lowerProj m r) (upperProj m r), upperProj_add_lowerProj]
  simp

/-- Normalized determinant `det(bruhatWeyl m r) = 1` for every `r ∈ Fin (m + 1)`. -/
theorem det_bruhatWeyl (m : ℕ) (r : Fin (m + 1)) : (bruhatWeyl m r).det = 1 := by
  let P₀ := upperProj m r
  let P₁ := lowerProj m r
  obtain ⟨h01, h10⟩ := upperProj_mul_lowerProj m r
  let U : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ := Matrix.fromBlocks 1 P₁ 0 1
  have hU : U.det = 1 := by
    dsimp [U]
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  have hprod : U * bruhatWeyl m r * U = Matrix.fromBlocks (P₀ - P₁) 0 (-P₁) (P₀ - P₁) := by
    dsimp [U, bruhatWeyl, P₀, P₁]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, neg_mul,
      mul_neg, add_zero, zero_add]
    rw [lowerProj_mul_self, h10, add_zero, add_mul, neg_mul, h01, lowerProj_mul_self,
      zero_add, neg_add_cancel]
    simp [sub_eq_add_neg, add_comm]
  have hdet := congrArg Matrix.det hprod
  rw [Matrix.det_mul, Matrix.det_mul, hU, one_mul, mul_one] at hdet
  rw [hdet, Matrix.det_fromBlocks_zero₁₂, ← Matrix.det_mul]
  have hsq : (P₀ - P₁) * (P₀ - P₁) = 1 := by
    dsimp [P₀, P₁]
    rw [sub_mul, mul_sub, mul_sub, upperProj_mul_self, lowerProj_mul_self, h01, h10]
    simp [upperProj_add_lowerProj]
  rw [hsq, Matrix.det_one]

/-- Endpoint Bruhat representatives `w_0 = I_{2m}` and `w_m = J_m`. -/
theorem bruhatWeyl_zero_and_last (m : ℕ) :
    bruhatWeyl m 0 = 1 ∧ bruhatWeyl m (Fin.last m) = splitSkewForm m ℂ := by
  obtain ⟨hu0, hum⟩ := upperProj_zero_and_self m
  refine ⟨?_, ?_⟩
  · unfold bruhatWeyl lowerProj
    change Matrix.fromBlocks (upperProj m 0) (1 - upperProj m 0)
      (-(1 - upperProj m 0)) (upperProj m 0) = 1
    rw [hu0, sub_self, neg_zero, Matrix.fromBlocks_one]
  · unfold bruhatWeyl lowerProj splitSkewForm
    change Matrix.fromBlocks (upperProj m m) (1 - upperProj m m)
      (-(1 - upperProj m m)) (upperProj m m) = Matrix.fromBlocks 0 1 (-1) 0
    rw [hum, sub_zero]

/-- Stabilizer radical predicate `X.IsHermitian ∧ P₁ X P₁ = 0` for the `r`-th Bruhat cell. -/
def IsBruhatStabilizer (m : ℕ) (r : Fin (m + 1)) (X : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  X.IsHermitian ∧ lowerProj m r * X * lowerProj m r = 0

/-- Zero matrix membership in `IsBruhatStabilizer m r`. -/
theorem isBruhatStabilizer_zero (m : ℕ) (r : Fin (m + 1)) : IsBruhatStabilizer m r 0 :=
  ⟨Matrix.isHermitian_zero, by rw [Matrix.mul_zero, Matrix.zero_mul]⟩

/-- Symmetrized upper-block matrices `P₀ Z + Zᴴ P₀` belong to `IsBruhatStabilizer m r`. -/
theorem isBruhatStabilizer_symmBlock (m : ℕ) (r : Fin (m + 1)) (Z : Matrix (Fin m) (Fin m) ℂ) :
    IsBruhatStabilizer m r (upperProj m r * Z + Zᴴ * upperProj m r) := by
  obtain ⟨hP₀, _⟩ := isHermitian_upperProj_lowerProj m r
  obtain ⟨h01, h10⟩ := upperProj_mul_lowerProj m r
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hP₀.eq, add_comm]
  · calc
      lowerProj m r * (upperProj m r * Z + Zᴴ * upperProj m r) * lowerProj m r
        = (lowerProj m r * upperProj m r) * (Z * lowerProj m r) +
            lowerProj m r * (Zᴴ * (upperProj m r * lowerProj m r)) := by
          rw [mul_add, add_mul]
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h10, h01, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero, add_zero]

/-- Hermitian `X` satisfies `w_r n(X) w_rᴴ ∈ P_m(ℂ)` iff `IsBruhatStabilizer m r X`. -/
theorem bruhatWeyl_conj_radical_iff {m : ℕ} (r : Fin (m + 1))
    {X : Matrix (Fin m) (Fin m) ℂ} (hX : X.IsHermitian) :
    IsSiegelParabolic m (bruhatWeyl m r * siegelRadical X * (bruhatWeyl m r)ᴴ) ↔
      IsBruhatStabilizer m r X := by
  obtain ⟨hP₀, hP₁⟩ := isHermitian_upperProj_lowerProj m r
  obtain ⟨h01, h10⟩ := upperProj_mul_lowerProj m r
  have hw_inv : IsSplitUnitary m (bruhatWeyl m r)ᴴ := by
    unfold IsSplitUnitary bruhatWeyl splitSkewForm
    rw [Matrix.conjTranspose_conjTranspose, Matrix.fromBlocks_conjTranspose,
      Matrix.conjTranspose_neg, hP₀.eq, hP₁.eq, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.mul_one, neg_mul, mul_neg, neg_neg, neg_zero,
      add_zero, zero_add]
    rw [upperProj_mul_self, lowerProj_mul_self, h01, h10, neg_zero, add_zero,
      add_comm (lowerProj m r) (upperProj m r), upperProj_add_lowerProj]
    have hneg : -upperProj m r + -lowerProj m r = -(upperProj m r + lowerProj m r) := by abel
    rw [hneg, upperProj_add_lowerProj]
  have hunit := isSplitUnitary_mul
    (isSplitUnitary_mul (isSplitUnitary_bruhatWeyl m r) (isSplitUnitary_siegelRadical_iff.mpr hX))
    hw_inv
  have hbl : (bruhatWeyl m r * siegelRadical X * (bruhatWeyl m r)ᴴ).toBlocks₂₁ =
      -(lowerProj m r * X * lowerProj m r) := by
    unfold bruhatWeyl siegelRadical
    rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_neg, hP₀.eq, hP₁.eq,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₂₁]
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, neg_mul]
    rw [add_mul, neg_mul, h10, h01, neg_zero, zero_add, add_zero]
  unfold IsSiegelParabolic IsBruhatStabilizer
  rw [hbl, neg_eq_zero]
  exact ⟨fun h => ⟨hX, h.2⟩, fun h => ⟨hunit, h.2⟩⟩

/-- `tracePairing β X` vanishes on `IsBruhatStabilizer m r` iff `β * upperProj m r = 0`. -/
theorem bruhat_stabilizer_trace_zero_iff {m : ℕ} (r : Fin (m + 1))
    {β : Matrix (Fin m) (Fin m) ℂ} (hβ : β.IsHermitian) :
    (∀ X : Matrix (Fin m) (Fin m) ℂ, IsBruhatStabilizer m r X → tracePairing β X = 0) ↔
      β * upperProj m r = 0 := by
  obtain ⟨hP₀, _⟩ := isHermitian_upperProj_lowerProj m r
  refine ⟨fun hall => ?_, fun hβ0 X hX => ?_⟩
  · let Y := upperProj m r * (upperProj m r * β) + (upperProj m r * β)ᴴ * upperProj m r
    have htr0 : tracePairing β Y = 0 := hall Y (isBruhatStabilizer_symmBlock m r _)
    have hnorm : tracePairing β Y =
        (2 : ℂ) * tracePairing (β * upperProj m r)ᴴ (β * upperProj m r) := by
      dsimp [Y]
      rw [Matrix.conjTranspose_mul, hP₀.eq, hβ.eq,
        ← Matrix.mul_assoc (upperProj m r) (upperProj m r) β,
        Matrix.mul_assoc β (upperProj m r) (upperProj m r), upperProj_mul_self,
        tracePairing_add_right]
      unfold tracePairing
      have h1 : (β * (upperProj m r * β)).trace =
          ((β * upperProj m r)ᴴ * (β * upperProj m r)).trace := by
        rw [Matrix.conjTranspose_mul, hP₀.eq, hβ.eq]
        calc
          (β * (upperProj m r * β)).trace = (upperProj m r * β * β).trace := by
            rw [Matrix.trace_mul_comm β (upperProj m r * β), Matrix.mul_assoc]
          _ = (upperProj m r * upperProj m r * β * β).trace := by rw [upperProj_mul_self]
          _ = (upperProj m r * β * (β * upperProj m r)).trace := by
            rw [Matrix.mul_assoc (upperProj m r) (upperProj m r) β,
              Matrix.mul_assoc (upperProj m r) (upperProj m r * β) β,
              Matrix.trace_mul_comm (upperProj m r) (upperProj m r * β * β)]
            simp only [Matrix.mul_assoc]
      have h2 : (β * (β * upperProj m r)).trace =
          ((β * upperProj m r)ᴴ * (β * upperProj m r)).trace := by
        rw [Matrix.trace_mul_comm β (β * upperProj m r), Matrix.mul_assoc, h1]
      rw [h1, h2, two_mul]
    rw [hnorm, mul_eq_zero] at htr0
    exact tracePairing_conjTranspose_self_eq_zero.mp (htr0.resolve_left (by norm_num))
  · have hP₀β : upperProj m r * β = 0 := by
      have hc := congrArg Matrix.conjTranspose hβ0
      rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero, hP₀.eq, hβ.eq] at hc
    have hid := upperProj_add_lowerProj m r
    have hdecomp : X = upperProj m r * X + lowerProj m r * X * upperProj m r := by
      calc
        X = (upperProj m r + lowerProj m r) * X := by rw [hid, Matrix.one_mul]
        _ = upperProj m r * X + lowerProj m r * X * (upperProj m r + lowerProj m r) := by
          rw [add_mul, hid, Matrix.mul_one]
        _ = upperProj m r * X + lowerProj m r * X * upperProj m r := by
          rw [mul_add, hX.2, add_zero]
    rw [hdecomp, tracePairing_add_right]
    unfold tracePairing
    have hleft : β * (upperProj m r * X) = 0 := by rw [← Matrix.mul_assoc, hβ0, Matrix.zero_mul]
    have hright : (β * (lowerProj m r * X * upperProj m r)).trace = 0 := by
      rw [← Matrix.mul_assoc β, Matrix.trace_mul_comm _ (upperProj m r),
        ← Matrix.mul_assoc (upperProj m r) β, hP₀β, Matrix.zero_mul, Matrix.trace_zero]
    rw [hleft, Matrix.trace_zero, hright, add_zero]

/-- For `IsUnit β.det` and `1 ≤ m`, `β * upperProj m r = 0` holds iff `r = Fin.last m`. -/
theorem nonsingular_mul_upperProj_iff {m : ℕ} (hm : 1 ≤ m) (r : Fin (m + 1))
    {β : Matrix (Fin m) (Fin m) ℂ} (hdet : IsUnit β.det) :
    β * upperProj m r = 0 ↔ r = Fin.last m := by
  refine ⟨fun hmul => ?_, fun hr => ?_⟩
  · have hP₀ : upperProj m r = 0 := by
      calc
        upperProj m r = (β⁻¹ * β) * upperProj m r := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
        _ = 0 := by rw [Matrix.mul_assoc, hmul, Matrix.mul_zero]
    by_contra hne
    have hle : (r : ℕ) ≤ m := Nat.lt_succ_iff.mp r.isLt
    have hval_ne : (r : ℕ) ≠ m := fun hv => hne (Fin.ext hv)
    have hpos : 0 < m := hm
    exact upperProj_ne_zero_of_lt (by omega) hP₀
  · subst hr
    change β * upperProj m m = 0
    rw [(upperProj_zero_and_self m).2, Matrix.mul_zero]

/-- On any lower cell `0 ≤ r < m`, nonsingular Hermitian `β` has `fourierChar β X = -1` on some
stabilizer element `X`. -/
theorem exists_bruhat_oscillation {m : ℕ} (r : Fin (m + 1)) (hr : (r : ℕ) < m)
    {β : Matrix (Fin m) (Fin m) ℂ} (hβ : β.IsHermitian) (hdet : IsUnit β.det) :
    ∃ X : Matrix (Fin m) (Fin m) ℂ, IsBruhatStabilizer m r X ∧ fourierChar β X = -1 := by
  have hm : 1 ≤ m := by omega
  have hnot0 : β * upperProj m r ≠ 0 := fun h0 => by
    have hval : (r : ℕ) = m := congrArg Fin.val ((nonsingular_mul_upperProj_iff hm r hdet).mp h0)
    omega
  obtain ⟨X₀, hX₀_stab, hX₀_ne⟩ : ∃ X₀ : Matrix (Fin m) (Fin m) ℂ,
      IsBruhatStabilizer m r X₀ ∧ tracePairing β X₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hnot0 ((bruhat_stabilizer_trace_zero_iff r hβ).mp hall)
  have him := im_tracePairing_eq_zero hβ hX₀_stab.1
  let c : ℝ := (tracePairing β X₀).re
  have hc_ne : c ≠ 0 := fun hc0 => hX₀_ne (Complex.ext hc0 (by simpa using him))
  let z : ℂ := ((2 * c)⁻¹ : ℝ)
  let X : Matrix (Fin m) (Fin m) ℂ := z • X₀
  refine ⟨X, ⟨?_, ?_⟩, ?_⟩
  · apply hX₀_stab.1.smul
    rw [isSelfAdjoint_iff, Complex.star_def, Complex.conj_ofReal]
  · dsimp [X]
    rw [Matrix.mul_smul, Matrix.smul_mul, hX₀_stab.2, smul_zero]
  · unfold fourierChar
    have htr : tracePairing β X = 2⁻¹ := by
      dsimp [X]
      unfold tracePairing
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      have hce : (β * X₀).trace = (c : ℂ) := Complex.ext rfl (by simpa [tracePairing] using him)
      dsimp [z]
      rw [hce, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
      have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_ne
      field_simp [hcc]
    have hexp : (2 : ℂ) * Real.pi * Complex.I * (2 : ℂ)⁻¹ = Real.pi * Complex.I := by ring
    rw [htr, hexp, Complex.exp_pi_mul_I]

/-- Any lower Bruhat cell contribution `c` (`0 ≤ r < m`) satisfying stabilizer character
equivariance vanishes identically when `IsUnit β.det`. -/
theorem bruhat_lower_cell_eq_zero {m : ℕ} (r : Fin (m + 1)) (hr : (r : ℕ) < m)
    {β : Matrix (Fin m) (Fin m) ℂ} (hβ : β.IsHermitian) (hdet : IsUnit β.det) {c : ℂ}
    (hc : ∀ X : Matrix (Fin m) (Fin m) ℂ, IsBruhatStabilizer m r X → fourierChar β X * c = c) :
    c = 0 := by
  obtain ⟨X, hX, hchar⟩ := exists_bruhat_oscillation r hr hβ hdet
  have heq : (-1 : ℂ) * c = c := hchar ▸ hc X hX
  have htwo : (2 : ℂ) * c = 0 := by linear_combination -heq
  exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)

/-- Summing over all `m + 1` Bruhat double cosets isolates the open top cell `Fin.last m` for
every nonsingular Hermitian `β`. -/
theorem bruhat_sum_eq_top_cell {m : ℕ}
    {β : Matrix (Fin m) (Fin m) ℂ} (hβ : β.IsHermitian) (hdet : IsUnit β.det)
    (cell : Fin (m + 1) → ℂ)
    (hosc : ∀ r : Fin (m + 1), (r : ℕ) < m → ∀ X : Matrix (Fin m) (Fin m) ℂ,
      IsBruhatStabilizer m r X → fourierChar β X * cell r = cell r) :
    (∑ r : Fin (m + 1), cell r) = cell (Fin.last m) := by
  refine Finset.sum_eq_single (Fin.last m) (fun r _ hr_ne => ?_)
    fun hnot => absurd (Finset.mem_univ (Fin.last m)) hnot
  have hle : (r : ℕ) ≤ m := Nat.lt_succ_iff.mp r.isLt
  have hv : (r : ℕ) ≠ m := fun h => hr_ne (Fin.ext h)
  exact bruhat_lower_cell_eq_zero r (by omega) hβ hdet (hosc r (by omega))

/-! ### 4. Right Half-Plane Convergence and Unramified Siegel Local Whittaker Formula -/

/-- Unramified quadratic Frobenius sign `(-1)^e ∈ {1, -1} ⊂ ℂ` for `e ∈ ZMod 2`. -/
def quadSign (e : ZMod 2) : ℂ := (-1 : ℂ) ^ e.val

/-- Evaluations `quadSign 0 = 1` (split) and `quadSign 1 = -1` (inert). -/
theorem quadSign_zero_and_one : quadSign 0 = 1 ∧ quadSign 1 = -1 := by
  unfold quadSign
  rw [ZMod.val_zero, ZMod.val_one, pow_zero, pow_one]
  exact ⟨rfl, rfl⟩

/-- Involution law `quadSign e ^ 2 = 1` and unit modulus `‖quadSign e‖ = 1`. -/
theorem quadSign_sq_and_norm (e : ZMod 2) : quadSign e ^ 2 = 1 ∧ ‖quadSign e‖ = 1 := by
  unfold quadSign
  refine ⟨?_, by rw [norm_pow, norm_neg, norm_one, one_pow]⟩
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

/-- Local Satake uniformizer parameter `X_v = q_v^{-2s}`. -/
noncomputable def localUniformizer (q : ℕ) (s : ℂ) : ℂ := (q : ℂ) ^ (-2 * s)

/-- Shifted inverse local Euler factor `1 - ω_v(ϖ_v)^j q_v^{-(2s + j)}`. -/
noncomputable def localInvEuler (q : ℕ) (e : ZMod 2) (j : ℕ) (s : ℂ) : ℂ :=
  1 - quadSign e ^ j * (q : ℂ) ^ (-(2 * s + (j : ℂ)))

/-- Shifted local `L`-factor `L_v(2s + j, ω_{E_v / F_v}^j) = (localInvEuler q e j s)⁻¹`. -/
noncomputable def localEulerFactor (q : ℕ) (e : ZMod 2) (j : ℕ) (s : ℂ) : ℂ :=
  (localInvEuler q e j s)⁻¹

/-- Product `∏_{j=0}^{m-1} (1 - ω_v(ϖ_v)^j q_v^{-(2s + j)})` of inverse local Euler factors in
genus `m`. -/
noncomputable def siegelInvEuler (m q : ℕ) (e : ZMod 2) (s : ℂ) : ℂ :=
  ∏ j ∈ Finset.range m, localInvEuler q e j s

/-- Critical convergence abscissa `ρ_m = m / 2` for unitary Siegel Eisenstein series. -/
noncomputable def siegelAbscissa (m : ℕ) : ℝ := (m : ℝ) / 2

/-- Genus additivity `siegelAbscissa (m₁ + m₂) = siegelAbscissa m₁ + siegelAbscissa m₂`. -/
theorem siegelAbscissa_add (m₁ m₂ : ℕ) :
    siegelAbscissa (m₁ + m₂) = siegelAbscissa m₁ + siegelAbscissa m₂ := by
  unfold siegelAbscissa
  push_cast
  ring

/-- Right half-plane absolute convergence condition `m / 2 < Re(s)`. -/
def IsSiegelConvergent (m : ℕ) (s : ℂ) : Prop := siegelAbscissa m < s.re

/-- Every integer point `m + 1` lies inside `IsSiegelConvergent m`. -/
theorem isSiegelConvergent_nat_succ (m : ℕ) : IsSiegelConvergent m ((m : ℂ) + 1) := by
  unfold IsSiegelConvergent siegelAbscissa
  simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
  linarith

/-- Shifting `m / 2` by any `t > 0` yields a point in `IsSiegelConvergent m`. -/
theorem isSiegelConvergent_add_pos {m : ℕ} {t : ℝ} (ht : 0 < t) :
    IsSiegelConvergent m (((m : ℝ) / 2 + t : ℝ) : ℂ) := by
  unfold IsSiegelConvergent siegelAbscissa
  rw [Complex.ofReal_re]
  linarith

/-- Strict contraction `‖ω_v^j q_v^{-(2s + j)}‖ < 1` on `IsSiegelConvergent m s` for `2 ≤ q`. -/
theorem norm_euler_term_lt_one {m q : ℕ} (hq : 2 ≤ q) (e : ZMod 2) (j : ℕ)
    {s : ℂ} (hs : IsSiegelConvergent m s) :
    ‖quadSign e ^ j * (q : ℂ) ^ (-(2 * s + (j : ℂ)))‖ < 1 := by
  rw [norm_mul, norm_pow, (quadSign_sq_and_norm e).2, one_pow, one_mul]
  have hq_pos : 0 < q := by omega
  rw [Complex.norm_natCast_cpow_of_pos hq_pos]
  have hre : (-(2 * s + (j : ℂ))).re < 0 := by
    unfold IsSiegelConvergent siegelAbscissa at hs
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    simp only [Complex.neg_re, Complex.add_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, sub_zero, Complex.natCast_re]
    linarith
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hq) hre

/-- Nonvanishing of `localInvEuler` and `localEulerFactor` across `IsSiegelConvergent m s`. -/
theorem localEulerFactor_ne_zero {m q : ℕ} (hq : 2 ≤ q) (e : ZMod 2) (j : ℕ)
    {s : ℂ} (hs : IsSiegelConvergent m s) :
    localInvEuler q e j s ≠ 0 ∧ localEulerFactor q e j s ≠ 0 := by
  have hlt := norm_euler_term_lt_one hq e j hs
  have hinv_ne : localInvEuler q e j s ≠ 0 := fun h0 => by
    unfold localInvEuler at h0
    have heq : quadSign e ^ j * (q : ℂ) ^ (-(2 * s + (j : ℂ))) = 1 := (sub_eq_zero.mp h0).symm
    rw [heq, norm_one] at hlt
    exact lt_irrefl (1 : ℝ) hlt
  exact ⟨hinv_ne, inv_ne_zero hinv_ne⟩

/-- Equivalence of `siegelInvEuler` with `(∏ L_v)⁻¹` when every `localEulerFactor` is nonzero. -/
theorem siegelInvEuler_eq_inv_prod {m q : ℕ} (e : ZMod 2) {s : ℂ}
    (hL : ∀ j < m, localEulerFactor q e j s ≠ 0) :
    siegelInvEuler m q e s = (∏ j ∈ Finset.range m, localEulerFactor q e j s)⁻¹ := by
  unfold siegelInvEuler
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hne : localEulerFactor q e j s ≠ 0 := hL j (Finset.mem_range.mp hj)
  unfold localEulerFactor at hne ⊢
  exact (inv_inv (localInvEuler q e j s)).symm

/-- Nonvanishing of `siegelInvEuler m q e s` on `IsSiegelConvergent m s` for `2 ≤ q`. -/
theorem siegelInvEuler_ne_zero {m q : ℕ} (hq : 2 ≤ q) (e : ZMod 2)
    {s : ℂ} (hs : IsSiegelConvergent m s) : siegelInvEuler m q e s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => (localEulerFactor_ne_zero hq e j hs).1

/-- Decomposition `localInvEuler q e j s = 1 - ω_v^j q^{-j} X_v` for `2 ≤ q`. -/
theorem localInvEuler_eq_uniformizer {q : ℕ} (hq : 2 ≤ q) (e : ZMod 2) (j : ℕ) (s : ℂ) :
    localInvEuler q e j s = 1 - quadSign e ^ j * (q : ℂ) ^ (-(j : ℂ)) * localUniformizer q s := by
  unfold localInvEuler localUniformizer
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : -(2 * s + (j : ℂ)) = -(j : ℂ) + (-2 * s) := by ring
  rw [hexp, Complex.cpow_add _ _ hq0, mul_assoc]

end NumberTheory.Automorphic.HermitianFourierOrbit
