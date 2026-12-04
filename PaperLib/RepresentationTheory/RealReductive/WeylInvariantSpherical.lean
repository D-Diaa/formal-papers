module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

@[expose] public section

namespace RepresentationTheory.RealReductive.WeylInvariantSpherical

/-!
# Weyl-Invariant Spherical Function and Sharp Chamber Bounds on Indefinite Unitary Groups
This module formalizes Harish-Chandra's Weyl-invariant spherical function, the logarithmic
Cartan norm, and Wallach's sharp two-sided positive-chamber bounds for `U(p, q)`.
-/
/-! ## Section 1: Split Rank, Restricted Root Multiplicities, and Characteristic-Zero Reflections -/
/-- The real split rank `min p q` of the indefinite unitary group `U(p, q)`. -/
def wisSplitRank (p q : ℕ) : ℕ := min p q
/-- The positive indivisible restricted root count `r ^ 2`, equal to the chamber degree. -/
def wisIndivisibleDeg (r : ℕ) : ℕ := r ^ 2
/-- The anisotropic signature difference `|p - q|` of `U(p, q)` computed via integer `natAbs`. -/
def wisAnisoDiff (p q : ℕ) : ℕ := Int.natAbs ((p : ℤ) - (q : ℤ))
/-- Symmetry of the split rank under exchanging `p` and `q`. -/
@[scoped simp] theorem wisSplitRank_comm (p q : ℕ) : wisSplitRank p q = wisSplitRank q p :=
    Nat.min_comm p q
/-- Twice the split rank never exceeds the ambient Hermitian dimension `p + q`. -/
theorem wisTwo_mul_splitRank_le (p q : ℕ) : 2 * wisSplitRank p q ≤ p + q := Nat.two_mul (min p q) ▸
    Nat.add_le_add (Nat.min_le_left p q) (Nat.min_le_right p q)
/-- Counting identity for positive indivisible restricted roots: `r + 2 * r.choose 2 = r ^ 2`. -/
theorem wisIndivisible_count_eq (r : ℕ) : r + 2 * Nat.choose r 2 = wisIndivisibleDeg r := by
  unfold wisIndivisibleDeg
  rcases r with _ | k
  · simp
  · rw [Nat.choose_two_right, Nat.add_sub_cancel]
    exact (Nat.even_or_odd k).elim
      (fun ⟨m, hm⟩ => by
        subst hm
        rw [(by ring : (m + m + 1) * (m + m) = 2 * ((m + m + 1) * m)),
          Nat.mul_div_cancel_left _ (by positivity)]
        ring)
      (fun ⟨m, hm⟩ => by
        subst hm
        rw [(by ring : (2 * m + 1 + 1) * (2 * m + 1) = 2 * ((m + 1) * (2 * m + 1))),
          Nat.mul_div_cancel_left _ (by positivity)]
        ring)
/-- Guarded natural-number subtraction formula `wisAnisoDiff p q = p - q` when `q ≤ p`. -/
theorem wisAnisoDiff_eq_sub (p q : ℕ) (hpq : q ≤ p) : wisAnisoDiff p q = p - q := by
  unfold wisAnisoDiff
  omega
/-- Integer-cast identity relating `wisAnisoDiff p q` to `p + q - 2 * wisSplitRank p q`. -/
theorem wisAnisoDiff_cast_int (p q : ℕ) : (wisAnisoDiff p q : ℤ) = (p : ℤ) + (q : ℤ) - 2 *
    (wisSplitRank p q : ℤ) := by
  unfold wisAnisoDiff wisSplitRank
  omega
/-- Real-dimension identity for the nilpotent Iwasawa radical of `U(p, q)`. -/
theorem wisRealIwasawaDim_eq (p q : ℕ) :
    let r : ℤ := (wisSplitRank p q : ℤ)
    2 * r * ((p : ℤ) + (q : ℤ) - 2 * r) + 2 * r * (r - 1) + r =
      r * (2 * max (p : ℤ) (q : ℤ) - 1) := by
  dsimp only
  have hsum : (p : ℤ) + (q : ℤ) - (wisSplitRank p q : ℤ) = max (p : ℤ) (q : ℤ) := by
    unfold wisSplitRank
    omega
  rw [(by ring : 2 * (wisSplitRank p q : ℤ) * ((p : ℤ) + (q : ℤ) - 2 * (wisSplitRank p q : ℤ)) +
      2 * (wisSplitRank p q : ℤ) * ((wisSplitRank p q : ℤ) - 1) + (wisSplitRank p q : ℤ) =
    (wisSplitRank p q : ℤ) * (2 * ((p : ℤ) + (q : ℤ) - (wisSplitRank p q : ℤ)) - 1)), hsum]
/-- Characteristic-zero coordinate reflection symmetrizer `(2 : K)⁻¹ * (f v + f (s_i v))`. -/
def wisCharZeroReflAvg (K : Type*) [Field K] [CharZero K] {r : ℕ} (f : (Fin r → K) → K)
    (i : Fin r) (v : Fin r → K) : K :=
  (((Units.mk0 (2 : K) two_ne_zero)⁻¹ : Kˣ) : K) * (f v + f (Function.update v i (-v i)))
/-- Invariance of `wisCharZeroReflAvg` under the `i`-th coordinate sign reflection. -/
theorem wisCharZeroReflAvg_inv (K : Type*) [Field K] [CharZero K] {r : ℕ} (f : (Fin r → K) → K) (i
    : Fin r) (v : Fin r → K) : wisCharZeroReflAvg K f i (Function.update v i (-v i)) =
    wisCharZeroReflAvg K f i v := by
  unfold wisCharZeroReflAvg
  have hinv : Function.update (Function.update v i (-v i)) i
      (-(Function.update v i (-v i) i)) = v := by
    ext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj]
  rw [hinv, add_comm]
/-- Characteristic-zero quadratic polarization identity over `[Field K] [CharZero K]`. -/
theorem wisCharZeroPolar_eq (K : Type*) [Field K] [CharZero K] {r : ℕ} (u v : Fin r → K) : (2 :
    K)⁻¹ * (∑ i : Fin r, (u i + v i) ^ 2 - ∑ i : Fin r, (u i - v i) ^ 2) = 2 * ∑ i : Fin r, u i * v
    i := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [show ∀ i : Fin r, (u i + v i) ^ 2 - (u i - v i) ^ 2 = 4 * (u i * v i) from fun _ => by
    ring, ← Finset.mul_sum, ← mul_assoc]
  rw [(by ring : (4 : K) = 2 * 2), ← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul]
/-! ## Section 2: Indefinite Unitary Group `U(p, q)` and Split Cartan Hyperbolic Boosts -/
/-- The indefinite Hermitian signature matrix `diag(I_p, -I_q)` on `ℂ^(p + q)`. -/
def wisSignatureMat (p q : ℕ) : Matrix (Fin (p + q)) (Fin (p + q)) ℂ := Matrix.diagonal (fun a :
    Fin (p + q) => if a.1 < p then (1 : ℂ) else (-1 : ℂ))
/-- Membership predicate for the indefinite unitary group `U(p, q)`. -/
def IsWisUnitary (p q : ℕ) (g : Matrix (Fin (p + q)) (Fin (p + q)) ℂ) : Prop := g.conjTranspose *
    wisSignatureMat p q * g = wisSignatureMat p q
/-- Membership predicate for the maximal compact subgroup `K = U(p) × U(q)`. -/
def IsWisCompactK (p q : ℕ) (k : Matrix (Fin (p + q)) (Fin (p + q)) ℂ) : Prop := k.conjTranspose *
    k = 1 ∧ IsWisUnitary p q k
/-- The signature matrix `wisSignatureMat p q` is an involution. -/
@[scoped simp] theorem wisSignatureMat_sq (p q : ℕ) :
    wisSignatureMat p q * wisSignatureMat p q = 1 := by
  rw [wisSignatureMat, Matrix.diagonal_mul_diagonal]
  exact Matrix.ext fun a b => if hab : a = b then hab ▸ if ha : a.1 < p then by simp [ha]
    else by simp [ha] else by simp [hab]
/-- The signature matrix `wisSignatureMat p q` is Hermitian. -/
@[scoped simp] theorem wisSignatureMat_conj (p q : ℕ) :
    (wisSignatureMat p q).conjTranspose = wisSignatureMat p q :=
  Matrix.ext fun a b => if hab : a = b then hab ▸ if ha : a.1 < p then
    by simp [wisSignatureMat, ha] else by simp [wisSignatureMat, ha]
  else by simp [wisSignatureMat, hab, Ne.symm hab]
/-- The identity matrix belongs to `U(p, q)`. -/
theorem IsWisUnitary_one (p q : ℕ) : IsWisUnitary p q 1 := by simp [IsWisUnitary]
/-- Closure of `IsWisUnitary p q` under matrix multiplication. -/
theorem IsWisUnitary_mul {p q : ℕ} {g₁ g₂ : Matrix (Fin (p + q)) (Fin (p + q)) ℂ} (h₁ :
    IsWisUnitary p q g₁) (h₂ : IsWisUnitary p q g₂) : IsWisUnitary p q (g₁ * g₂) := by
  unfold IsWisUnitary at *
  rw [Matrix.conjTranspose_mul, show g₂.conjTranspose * g₁.conjTranspose * wisSignatureMat p q *
      (g₁ * g₂) = g₂.conjTranspose * (g₁.conjTranspose * wisSignatureMat p q * g₁) * g₂ by
    simp only [Matrix.mul_assoc], h₁, h₂]
/-- The identity matrix belongs to `K = U(p) × U(q)`. -/
theorem IsWisCompactK_one (p q : ℕ) : IsWisCompactK p q 1 := ⟨by simp, IsWisUnitary_one p q⟩
/-- Closure of `IsWisCompactK p q` under matrix multiplication. -/
theorem IsWisCompactK_mul {p q : ℕ} {k₁ k₂ : Matrix (Fin (p + q)) (Fin (p + q)) ℂ} (h₁ :
    IsWisCompactK p q k₁) (h₂ : IsWisCompactK p q k₂) : IsWisCompactK p q (k₁ * k₂) := by
  refine ⟨?_, IsWisUnitary_mul h₁.2 h₂.2⟩
  rw [Matrix.conjTranspose_mul, show k₂.conjTranspose * k₁.conjTranspose * (k₁ * k₂) =
    k₂.conjTranspose * (k₁.conjTranspose * k₁) * k₂ by simp only [Matrix.mul_assoc], h₁.1,
    Matrix.mul_one, h₂.1]
private theorem wis_mul_conjTranspose_of_left {n : ℕ} {k : Matrix (Fin n) (Fin n) ℂ} (hk :
    k.conjTranspose * k = 1) : k * k.conjTranspose = 1 := mul_eq_one_comm.mp hk
/-- Closure of `IsWisCompactK p q` under conjugate transposition. -/
theorem IsWisCompactK_conjTranspose {p q : ℕ} {k : Matrix (Fin (p + q)) (Fin (p + q)) ℂ} (hk :
    IsWisCompactK p q k) : IsWisCompactK p q k.conjTranspose := by
  have hkR : k * k.conjTranspose = 1 := wis_mul_conjTranspose_of_left hk.1
  refine ⟨by simpa using hkR, ?_⟩
  unfold IsWisUnitary
  rw [Matrix.conjTranspose_conjTranspose]
  have hcomm : wisSignatureMat p q * k = k * wisSignatureMat p q := by
    calc
      wisSignatureMat p q * k = (k * k.conjTranspose) * wisSignatureMat p q * k := by
        rw [hkR, Matrix.one_mul]
      _ = k * (k.conjTranspose * wisSignatureMat p q * k) := by simp only [Matrix.mul_assoc]
      _ = k * wisSignatureMat p q := by rw [hk.2]
  rw [← hcomm, Matrix.mul_assoc, hkR, Matrix.mul_one]
/-- Positive-signature coordinate index `i.1 < p` of the `i`-th hyperbolic pair. -/
def wisPosIdx (p q : ℕ) (i : Fin (min p q)) : Fin (p + q) := ⟨i.1, by omega⟩
/-- Negative-signature coordinate index `p + i.1` of the `i`-th hyperbolic pair. -/
def wisNegIdx (p q : ℕ) (i : Fin (min p q)) : Fin (p + q) := ⟨p + i.1, by omega⟩
/-- Every positive hyperbolic index lies in the first `p` coordinates. -/
theorem wisPosIdx_lt (p q : ℕ) (i : Fin (min p q)) : (wisPosIdx p q i).1 < p :=
    Nat.lt_of_lt_of_le i.2 (Nat.min_le_left p q)
/-- Every negative hyperbolic index satisfies `p ≤ (wisNegIdx p q i).1`. -/
theorem wisNegIdx_ge (p q : ℕ) (i : Fin (min p q)) : p ≤ (wisNegIdx p q i).1 :=
    Nat.le_add_right p i.1
private theorem wisNegIdx_not_lt (p q : ℕ) (i : Fin (min p q)) : ¬ (wisNegIdx p q i).1 < p :=
    Nat.not_lt.mpr (wisNegIdx_ge p q i)
private theorem wisPosIdx_inj {p q : ℕ} {i j : Fin (min p q)} : wisPosIdx p q i = wisPosIdx p q j ↔
    i = j := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have hv : (wisPosIdx p q i).1 = (wisPosIdx p q j).1 := congrArg Fin.val h
  exact Fin.ext hv
private theorem wisNegIdx_inj {p q : ℕ} {i j : Fin (min p q)} : wisNegIdx p q i = wisNegIdx p q j ↔
    i = j := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have hv : p + i.1 = p + j.1 := congrArg Fin.val h
  exact Fin.ext (by omega)
private theorem wisPosIdx_ne_negIdx (p q : ℕ) (i j : Fin (min p q)) : wisPosIdx p q i ≠ wisNegIdx p
    q j := by
  intro h
  have hi : i.1 < min p q := i.2
  have hv : i.1 = p + j.1 := congrArg Fin.val h
  omega
/-- Elementary matrix unit `E_{u, v}` on `ℂ^n`. -/
def wisMatrixUnit (n : ℕ) (u v : Fin n) : Matrix (Fin n) (Fin n) ℂ := fun a b => if a = u ∧ b = v
    then 1 else 0
/-- Conjugate transposition swaps row and column indices of `wisMatrixUnit`. -/
theorem wisMatrixUnit_conjTranspose (n : ℕ) (u v : Fin n) :
    (wisMatrixUnit n u v).conjTranspose = wisMatrixUnit n v u :=
  Matrix.ext fun a b => if h : a = v ∧ b = u then
    by simp [Matrix.conjTranspose_apply, wisMatrixUnit, h.1, h.2]
  else by simp [Matrix.conjTranspose_apply, wisMatrixUnit, h, and_comm]
private theorem wisMatrixUnit_mul (n : ℕ) (u₁ v₁ u₂ v₂ : Fin n) : wisMatrixUnit n u₁ v₁ *
    wisMatrixUnit n u₂ v₂ = if v₁ = u₂ then wisMatrixUnit n u₁ v₂ else 0 := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single v₁ (fun c _ hc => by simp [wisMatrixUnit, hc]) (by
    simp)]
  exact if hv : v₁ = u₂ then if ha : a = u₁ then if hb : b = v₂ then by simp [wisMatrixUnit, hv,
    ha, hb] else by simp [wisMatrixUnit, hv, ha, hb] else by simp [wisMatrixUnit, hv, ha] else by
    simp [wisMatrixUnit, hv]
private theorem wisSignatureMat_mul_unit (p q : ℕ) (u v : Fin (p + q)) : wisSignatureMat p q *
    wisMatrixUnit (p + q) u v = (if u.1 < p then (1 : ℂ) else (-1 : ℂ)) • wisMatrixUnit (p + q) u v
    := by
  ext a b
  rw [wisSignatureMat, Matrix.diagonal_mul]
  exact if h : a = u ∧ b = v then by simp [wisMatrixUnit, h.1, h.2] else by simp [wisMatrixUnit, h]
private theorem wisUnit_mul_signatureMat (p q : ℕ) (u v : Fin (p + q)) : wisMatrixUnit (p + q) u v
    * wisSignatureMat p q = (if v.1 < p then (1 : ℂ) else (-1 : ℂ)) • wisMatrixUnit (p + q) u v :=
    by
  ext a b
  rw [wisSignatureMat, Matrix.mul_diagonal]
  exact if h : a = u ∧ b = v then by simp [wisMatrixUnit, h.1, h.2] else by simp [wisMatrixUnit, h]
/-- Orthogonal rank-two projector onto the `i`-th hyperbolic coordinate plane in `ℂ^(p + q)`. -/
def wisPairProj (p q : ℕ) (i : Fin (min p q)) : Matrix (Fin (p + q)) (Fin (p + q)) ℂ :=
    wisMatrixUnit (p + q) (wisPosIdx p q i) (wisPosIdx p q i) + wisMatrixUnit (p + q) (wisNegIdx p
    q i) (wisNegIdx p q i)
/-- Standard `i`-th split Cartan Lie algebra generator `X_i` swapping the `i`-th hyperbolic pair. -/
def wisCartanGen (p q : ℕ) (i : Fin (min p q)) : Matrix (Fin (p + q)) (Fin (p + q)) ℂ :=
    wisMatrixUnit (p + q) (wisPosIdx p q i) (wisNegIdx p q i) + wisMatrixUnit (p + q) (wisNegIdx p
    q i) (wisPosIdx p q i)
/-- Every hyperbolic coordinate-plane projector `wisPairProj` is Hermitian. -/
theorem wisPairProj_conjTranspose (p q : ℕ) (i : Fin (min p q)) : (wisPairProj p q
    i).conjTranspose = wisPairProj p q i := by
  rw [wisPairProj, Matrix.conjTranspose_add, wisMatrixUnit_conjTranspose,
    wisMatrixUnit_conjTranspose]
/-- Every split Cartan generator `wisCartanGen` is Hermitian. -/
theorem wisCartanGen_conjTranspose (p q : ℕ) (i : Fin (min p q)) : (wisCartanGen p q
    i).conjTranspose = wisCartanGen p q i := by
  rw [wisCartanGen, Matrix.conjTranspose_add, wisMatrixUnit_conjTranspose,
    wisMatrixUnit_conjTranspose]
  exact add_comm _ _
private theorem wisPairProj_mul (p q : ℕ) (i j : Fin (min p q)) : wisPairProj p q i * wisPairProj p
    q j = if i = j then wisPairProj p q i else 0 := by
  unfold wisPairProj
  simp only [add_mul, mul_add, wisMatrixUnit_mul, wisPosIdx_inj, wisNegIdx_inj,
    wisPosIdx_ne_negIdx, (wisPosIdx_ne_negIdx p q j i).symm, ite_false]
  exact if hij : i = j then by simp [hij] else by simp [hij]
private theorem wisCartanGen_mul (p q : ℕ) (i j : Fin (min p q)) : wisCartanGen p q i *
    wisCartanGen p q j = if i = j then wisPairProj p q i else 0 := by
  unfold wisCartanGen wisPairProj
  simp only [add_mul, mul_add, wisMatrixUnit_mul, wisPosIdx_inj, wisNegIdx_inj,
    wisPosIdx_ne_negIdx, (wisPosIdx_ne_negIdx p q j i).symm, ite_false]
  exact if hij : i = j then by simp [hij, add_comm] else by simp [hij]
private theorem wisPairProj_mul_gen (p q : ℕ) (i j : Fin (min p q)) : wisPairProj p q i *
    wisCartanGen p q j = if i = j then wisCartanGen p q i else 0 := by
  unfold wisPairProj wisCartanGen
  simp only [add_mul, mul_add, wisMatrixUnit_mul, wisPosIdx_inj, wisNegIdx_inj,
    wisPosIdx_ne_negIdx, (wisPosIdx_ne_negIdx p q j i).symm, ite_false]
  exact if hij : i = j then by simp [hij] else by simp [hij]
private theorem wisGen_mul_pairProj (p q : ℕ) (i j : Fin (min p q)) : wisCartanGen p q i *
    wisPairProj p q j = if i = j then wisCartanGen p q i else 0 := by
  unfold wisPairProj wisCartanGen
  simp only [add_mul, mul_add, wisMatrixUnit_mul, wisPosIdx_inj, wisNegIdx_inj,
    wisPosIdx_ne_negIdx, (wisPosIdx_ne_negIdx p q j i).symm, ite_false]
  exact if hij : i = j then by simp [hij, add_comm] else by simp [hij]
/-- Concrete split Cartan hyperbolic boost embedding `exp(H) ∈ U(p, q)`. -/
noncomputable def wisCartanExp (p q : ℕ) (H : Fin (min p q) → ℝ) : Matrix (Fin (p + q)) (Fin (p +
    q)) ℂ := (1 : Matrix (Fin (p + q)) (Fin (p + q)) ℂ) + ∑ i : Fin (min p q), (((Real.cosh (H i) -
    1 : ℝ) : ℂ) • wisPairProj p q i + ((Real.sinh (H i) : ℝ) : ℂ) • wisCartanGen p q i)
/-- At `H = 0`, the split Cartan hyperbolic boost equals the identity matrix. -/
@[scoped simp] theorem wisCartanExp_zero (p q : ℕ) : wisCartanExp p q 0 = 1 := by
  simp [wisCartanExp]
/-- Every split Cartan hyperbolic boost matrix is Hermitian (`conjTranspose`-fixed). -/
@[scoped simp] theorem wisCartanExp_conjTranspose (p q : ℕ) (H : Fin (min p q) → ℝ) : (wisCartanExp
    p q H).conjTranspose = wisCartanExp p q H := by
  unfold wisCartanExp
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    wisPairProj_conjTranspose, wisCartanGen_conjTranspose]
  simp only [Complex.star_def, Complex.conj_ofReal]
/-- Abelian Cartan group homomorphism law: `exp(H₁ + H₂) = exp(H₁) * exp(H₂)`. -/
theorem wisCartanExp_add (p q : ℕ) (H₁ H₂ : Fin (min p q) → ℝ) : wisCartanExp p q (H₁ + H₂) =
    wisCartanExp p q H₁ * wisCartanExp p q H₂ := by
  unfold wisCartanExp
  let term := fun (H : Fin (min p q) → ℝ) (i : Fin (min p q)) => (((Real.cosh (H i) - 1 : ℝ) : ℂ) •
    wisPairProj p q i + ((Real.sinh (H i) : ℝ) : ℂ) • wisCartanGen p q i)
  change 1 + ∑ i, term (H₁ + H₂) i = (1 + ∑ i, term H₁ i) * (1 + ∑ j, term H₂ j)
  rw [show (1 + ∑ i, term H₁ i) * (1 + ∑ j, term H₂ j) =
      1 + (∑ i, term H₁ i + (∑ j, term H₂ j + (∑ i, term H₁ i) * (∑ j, term H₂ j))) by
    rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one]
    abel]
  congr 1
  have hprod : (∑ i : Fin (min p q), term H₁ i) * (∑ j : Fin (min p q), term H₂ j) = ∑ i : Fin (min
    p q), ((((Real.cosh (H₁ i) - 1) * (Real.cosh (H₂ i) - 1) + Real.sinh (H₁ i) * Real.sinh (H₂ i)
    : ℝ) : ℂ) • wisPairProj p q i + (((Real.cosh (H₁ i) - 1) * Real.sinh (H₂ i) +
          Real.sinh (H₁ i) * (Real.cosh (H₂ i) - 1) : ℝ) : ℂ) • wisCartanGen p q i) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i (fun j _ hji => by
        dsimp only [term]
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, wisPairProj_mul,
          wisCartanGen_mul, wisPairProj_mul_gen, wisGen_mul_pairProj, hji.symm, ite_false,
          smul_zero, add_zero]) (by simp)]
    dsimp only [term]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, wisPairProj_mul, wisCartanGen_mul,
      wisPairProj_mul_gen, wisGen_mul_pairProj, ite_true, smul_add, smul_smul, Complex.ofReal_add,
      Complex.ofReal_mul, add_smul]
    rw [mul_comm (Real.sinh (H₂ i) : ℂ), mul_comm ((Real.cosh (H₂ i) - 1 : ℝ) : ℂ), mul_comm
      ((Real.cosh (H₂ i) - 1 : ℝ) : ℂ), mul_comm (Real.sinh (H₂ i) : ℂ) (Real.sinh (H₁ i) : ℂ)]
    abel
  rw [hprod, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [term, Pi.add_apply]
  rw [show Real.cosh (H₁ i + H₂ i) - 1 = (Real.cosh (H₁ i) - 1) + ((Real.cosh (H₂ i) - 1) +
      ((Real.cosh (H₁ i) - 1) * (Real.cosh (H₂ i) - 1) + Real.sinh (H₁ i) * Real.sinh (H₂ i))) by
      linear_combination Real.cosh_add (H₁ i) (H₂ i),
    show Real.sinh (H₁ i + H₂ i) = Real.sinh (H₁ i) + (Real.sinh (H₂ i) +
      ((Real.cosh (H₁ i) - 1) * Real.sinh (H₂ i) + Real.sinh (H₁ i) * (Real.cosh (H₂ i) - 1))) by
      linear_combination Real.sinh_add (H₁ i) (H₂ i)]
  simp only [Complex.ofReal_add, add_smul]
  abel
/-- Right-inverse identity `exp(H) * exp(-H) = 1` for split Cartan boosts. -/
theorem wisCartanExp_mul_neg (p q : ℕ) (H : Fin (min p q) → ℝ) : wisCartanExp p q H * wisCartanExp
    p q (-H) = 1 := by
  rw [← wisCartanExp_add, add_neg_cancel, wisCartanExp_zero]
/-- Left-inverse identity `exp(-H) * exp(H) = 1` for split Cartan boosts. -/
theorem wisCartanExp_neg_mul (p q : ℕ) (H : Fin (min p q) → ℝ) : wisCartanExp p q (-H) *
    wisCartanExp p q H = 1 := by
  rw [← wisCartanExp_add, neg_add_cancel, wisCartanExp_zero]
/-- Every split Cartan boost matrix has invertible determinant (`IsUnit det`). -/
theorem wisCartanExp_isUnit_det (p q : ℕ) (H : Fin (min p q) → ℝ) : IsUnit (wisCartanExp p q H).det
    := by
  refine isUnit_iff_exists_inv.mpr ⟨(wisCartanExp p q (-H)).det, ?_⟩
  rw [← Matrix.det_mul, wisCartanExp_mul_neg, Matrix.det_one]
/-- Every split Cartan hyperbolic boost belongs to `U(p, q)`. -/
theorem wisCartanExp_isUnitary (p q : ℕ) (H : Fin (min p q) → ℝ) : IsWisUnitary p q (wisCartanExp p
    q H) := by
  unfold IsWisUnitary
  rw [wisCartanExp_conjTranspose]
  have hJ_proj : ∀ i : Fin (min p q), wisPairProj p q i * wisSignatureMat p q = wisSignatureMat p q
    * wisPairProj p q i :=
    fun i => by
      rw [wisPairProj, mul_add, add_mul, wisSignatureMat_mul_unit, wisSignatureMat_mul_unit,
        wisUnit_mul_signatureMat, wisUnit_mul_signatureMat]
  have hJ_swap : ∀ i : Fin (min p q), wisCartanGen p q i * wisSignatureMat p q = -(wisSignatureMat
    p q * wisCartanGen p q i) :=
    fun i => by
      rw [wisCartanGen, mul_add, add_mul, wisSignatureMat_mul_unit, wisSignatureMat_mul_unit,
        wisUnit_mul_signatureMat, wisUnit_mul_signatureMat]
      simp only [wisPosIdx_lt, wisNegIdx_not_lt, ite_true, ite_false, one_smul, neg_one_smul]
      abel
  have hflip : wisCartanExp p q H * wisSignatureMat p q =
      wisSignatureMat p q * wisCartanExp p q (-H) := by
    unfold wisCartanExp
    rw [add_mul, mul_add, one_mul, mul_one, Finset.sum_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.neg_apply, Real.cosh_neg, Real.sinh_neg, Complex.ofReal_neg, neg_smul]
    rw [add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_neg, mul_smul_comm,
      hJ_proj i, hJ_swap i, smul_neg]
  rw [hflip, Matrix.mul_assoc, wisCartanExp_neg_mul, Matrix.mul_one]
/-! ## Section 3: Hyperoctahedral Restricted Weyl Group and Compact Normalizer Matrices -/
/-- Pure-data hyperoctahedral restricted Weyl group element `w ∈ S_r ⋉ (ℤˣ)^r`. -/
structure WisSignedWeyl (r : ℕ) where
  /-- Underlying coordinate permutation in `Equiv.Perm (Fin r)`. -/
  perm : Equiv.Perm (Fin r)
  /-- Underlying coordinate sign vector in `Fin r → ℤˣ`. -/
  signs : Fin r → ℤˣ
/-- Extensionality for `WisSignedWeyl r`. -/
theorem wisSignedWeyl_ext {r : ℕ} {w₁ w₂ : WisSignedWeyl r} (hp : w₁.perm = w₂.perm) (hs : w₁.signs
    = w₂.signs) : w₁ = w₂ := by
  rcases w₁ with ⟨_, _⟩
  rcases w₂ with ⟨_, _⟩
  subst hp hs
  rfl
/-- Semidirect-product group structure `S_r ⋉ (ℤˣ)^r` on `WisSignedWeyl r`. -/
scoped instance instGroupWisSignedWeyl (r : ℕ) : Group (WisSignedWeyl r) where
  mul w₁ w₂ := { perm := w₁.perm * w₂.perm, signs := fun i => w₁.signs i * w₂.signs (w₁.perm.symm
    i) }
  one := { perm := 1, signs := fun _ => 1 }
  inv w := { perm := w.perm.symm, signs := fun i => (w.signs (w.perm i))⁻¹ }
  mul_assoc w₁ w₂ w₃ := wisSignedWeyl_ext (mul_assoc _ _ _) (funext fun i => mul_assoc (w₁.signs i)
    _ _)
  one_mul w := wisSignedWeyl_ext (one_mul _) (funext fun i => one_mul (w.signs i))
  mul_one w := wisSignedWeyl_ext (mul_one _) (funext fun i => mul_one (w.signs i))
  inv_mul_cancel w := wisSignedWeyl_ext (Equiv.Perm.inv_def w.perm ▸ inv_mul_cancel w.perm) (funext
    fun i => inv_mul_cancel (w.signs (w.perm i)))
/-- Finite-type instance on `WisSignedWeyl r`. -/
scoped instance instFintypeWisSignedWeyl (r : ℕ) : Fintype (WisSignedWeyl r) :=
  Fintype.ofEquiv (Equiv.Perm (Fin r) × (Fin r → ℤˣ))
    { toFun := fun p => ⟨p.1, p.2⟩, invFun := fun w => (w.perm, w.signs),
      left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun ⟨_, _⟩ => rfl }
/-- Discrete topology on the finite Weyl group `WisSignedWeyl r`. -/
scoped instance instTopoWisSignedWeyl (r : ℕ) : TopologicalSpace (WisSignedWeyl r) := ⊥
/-- Discrete-topology typeclass instance on `WisSignedWeyl r`. -/
scoped instance instDiscreteWisSignedWeyl (r : ℕ) : DiscreteTopology (WisSignedWeyl r) := ⟨rfl⟩
/-- Discrete measurable space on `WisSignedWeyl r`. -/
scoped instance instMeasWisSignedWeyl (r : ℕ) : MeasurableSpace (WisSignedWeyl r) := ⊤
/-- Open-set measurability instance on `WisSignedWeyl r`. -/
scoped instance instOpensMeasWisWeyl (r : ℕ) : OpensMeasurableSpace (WisSignedWeyl r) :=
  ⟨fun _ _ => trivial⟩
/-- Hyperoctahedral cardinality `|W_0| = r! * 2 ^ r`. -/
theorem wisSignedWeyl_card (r : ℕ) : Fintype.card (WisSignedWeyl r) = Nat.factorial r * 2 ^ r := by
  have heq : Fintype.card (WisSignedWeyl r) = Fintype.card (Equiv.Perm (Fin r) × (Fin r → ℤˣ)) :=
    Fintype.card_congr
      { toFun := fun w => (w.perm, w.signs), invFun := fun p => ⟨p.1, p.2⟩,
        left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun ⟨_, _⟩ => rfl }
  rw [heq, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_fin, show Fintype.card ℤˣ = 2 by decide]
/-- Signed coordinate-permutation scalar action of `WisSignedWeyl r` on `Fin r → ℝ`. -/
scoped instance instSMulWisSignedWeyl (r : ℕ) : SMul (WisSignedWeyl r) (Fin r → ℝ) where
  smul w H i := ((w.signs i : ℤ) : ℝ) * H (w.perm.symm i)
/-- Coordinate formula for the signed-permutation action of `WisSignedWeyl r` on `Fin r → ℝ`. -/
@[scoped simp] theorem wisSignedWeyl_smul_apply {r : ℕ} (w : WisSignedWeyl r) (H : Fin r → ℝ) (i :
    Fin r) : (w • H) i = ((w.signs i : ℤ) : ℝ) * H (w.perm.symm i) := rfl
/-- Orthogonal signed-permutation `DistribMulAction` of `WisSignedWeyl r` on `Fin r → ℝ`. -/
scoped instance instDistribActionWisWeyl (r : ℕ) : DistribMulAction (WisSignedWeyl r) (Fin r → ℝ)
    where
  one_smul H := funext fun i => by
    change (((1 : ℤˣ) : ℤ) : ℝ) * H i = H i
    simp
  mul_smul w₁ w₂ H := funext fun i => by
    change (((w₁.signs i * w₂.signs (w₁.perm.symm i) : ℤˣ) : ℤ) : ℝ) * H (w₂.perm.symm
      (w₁.perm.symm i)) = _
    rw [wisSignedWeyl_smul_apply, wisSignedWeyl_smul_apply, Units.val_mul, Int.cast_mul, mul_assoc]
  smul_zero w := funext fun i => by simp [wisSignedWeyl_smul_apply]
  smul_add w H₁ H₂ := funext fun i => by
    simp only [wisSignedWeyl_smul_apply, Pi.add_apply]
    ring
private theorem wisIntUnit_sq_real (u : ℤˣ) : (((u : ℤ) : ℝ)) ^ 2 = 1 := (Int.units_eq_one_or
    u).elim (fun h => by norm_num [h]) (fun h => by norm_num [h])
private theorem wisIntUnit_abs_real (u : ℤˣ) : |((u : ℤ) : ℝ)| = 1 := (Int.units_eq_one_or u).elim
    (fun h => by norm_num [h]) (fun h => by norm_num [h])
private theorem wisIntUnit_inv_eq_self (u : ℤˣ) : u⁻¹ = u := (Int.units_eq_one_or u).elim (fun h =>
    h ▸ by decide) (fun h => h ▸ by decide)
/-- The hyperoctahedral Weyl group action preserves the squared Euclidean norm on `Fin r → ℝ`. -/
theorem wisSignedWeyl_norm_sq_eq {r : ℕ} (w : WisSignedWeyl r) (H : Fin r → ℝ) : ∑ i : Fin r, ((w •
    H) i) ^ 2 = ∑ i : Fin r, (H i) ^ 2 := by
  simp_rw [show ∀ i : Fin r, ((w • H) i) ^ 2 = (H (w.perm.symm i)) ^ 2 from fun i => by
    rw [wisSignedWeyl_smul_apply, mul_pow, wisIntUnit_sq_real, one_mul]]
  exact Equiv.sum_comp w.perm.symm (fun j => (H j) ^ 2)
/-- Concrete normalizer matrix `wisWeylMatrix p q w ∈ K = U(p) × U(q)`. -/
def wisWeylMatrix (p q : ℕ) (w : WisSignedWeyl (min p q)) : Matrix (Fin (p + q)) (Fin (p + q)) ℂ :=
    (1 - ∑ j : Fin (min p q), wisPairProj p q j) + ∑ j : Fin (min p q), (wisMatrixUnit (p + q)
    (wisPosIdx p q (w.perm j)) (wisPosIdx p q j) + ((w.signs (w.perm j) : ℤ) : ℂ) • wisMatrixUnit
    (p + q) (wisNegIdx p q (w.perm j)) (wisNegIdx p q j))
/-- The identity Weyl group element maps to the identity matrix. -/
@[scoped simp] theorem wisWeylMatrix_one (p q : ℕ) : wisWeylMatrix p q 1 = 1 := by
  unfold wisWeylMatrix wisPairProj
  have hp : (1 : WisSignedWeyl (min p q)).perm = 1 := rfl
  have hs : ∀ j, (1 : WisSignedWeyl (min p q)).signs j = 1 := fun _ => rfl
  simp only [hp, Equiv.Perm.coe_one, id_eq, hs, Units.val_one, Int.cast_one, one_smul,
    sub_add_cancel]
private theorem wisWeylMatrix_mul_pos (p q : ℕ) (w : WisSignedWeyl (min p q)) (j : Fin (min p q))
    (c : Fin (p + q)) : wisWeylMatrix p q w * wisMatrixUnit (p + q) (wisPosIdx p q j) c =
    wisMatrixUnit (p + q) (wisPosIdx p q (w.perm j)) c := by
  unfold wisWeylMatrix
  rw [add_mul, sub_mul, one_mul, Finset.sum_mul, Finset.sum_mul,
    Finset.sum_eq_single j (fun i _ hi => by
      simp [wisPairProj, add_mul, wisMatrixUnit_mul, wisPosIdx_inj, (wisPosIdx_ne_negIdx p q j
        i).symm, hi]) (by simp),
    Finset.sum_eq_single j (fun i _ hi => by
      simp [add_mul, wisMatrixUnit_mul, wisPosIdx_inj, (wisPosIdx_ne_negIdx p q j _).symm, hi])
      (by simp)]
  simp [wisPairProj, add_mul, wisMatrixUnit_mul, (wisPosIdx_ne_negIdx p q j _).symm]
private theorem wisWeylMatrix_mul_neg (p q : ℕ) (w : WisSignedWeyl (min p q)) (j : Fin (min p q))
    (c : Fin (p + q)) : wisWeylMatrix p q w * wisMatrixUnit (p + q) (wisNegIdx p q j) c = ((w.signs
    (w.perm j) : ℤ) : ℂ) • wisMatrixUnit (p + q) (wisNegIdx p q (w.perm j)) c := by
  unfold wisWeylMatrix
  rw [add_mul, sub_mul, one_mul, Finset.sum_mul, Finset.sum_mul,
    Finset.sum_eq_single j (fun i _ hi => by
      simp [wisPairProj, add_mul, wisMatrixUnit_mul, wisNegIdx_inj, wisPosIdx_ne_negIdx, hi])
      (by simp),
    Finset.sum_eq_single j (fun i _ hi => by
      simp [add_mul, wisMatrixUnit_mul, wisNegIdx_inj, wisPosIdx_ne_negIdx, hi]) (by simp)]
  simp [wisPairProj, add_mul, wisMatrixUnit_mul, wisPosIdx_ne_negIdx]
/-- Conjugate transposition of `wisWeylMatrix p q w` corresponds to inversion in `WisSignedWeyl`. -/
theorem wisWeylMatrix_conjTranspose (p q : ℕ) (w : WisSignedWeyl (min p q)) : (wisWeylMatrix p q
    w).conjTranspose = wisWeylMatrix p q w⁻¹ := by
  unfold wisWeylMatrix
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_sum, Matrix.conjTranspose_sum, show ∑ i : Fin (min p q), (wisPairProj p q
    i).conjTranspose = ∑ i : Fin (min p q), wisPairProj p q i from Finset.sum_congr rfl fun i _ =>
    wisPairProj_conjTranspose p q i]
  congr 1
  conv_rhs => rw [← Equiv.sum_comp w.perm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, wisMatrixUnit_conjTranspose,
    wisMatrixUnit_conjTranspose]
  have hpj : (w⁻¹).perm (w.perm j) = j := w.perm.symm_apply_apply j
  have hsj : (w⁻¹).signs j = w.signs (w.perm j) := wisIntUnit_inv_eq_self (w.signs (w.perm j))
  rw [hpj, hsj]
  simp
/-- Group homomorphism law `W(w₁ * w₂) = W(w₁) * W(w₂)` for `wisWeylMatrix`. -/
theorem wisWeylMatrix_mul (p q : ℕ) (w₁ w₂ : WisSignedWeyl (min p q)) : wisWeylMatrix p q (w₁ * w₂)
    = wisWeylMatrix p q w₁ * wisWeylMatrix p q w₂ := by
  have hW_aniso : ∀ w : WisSignedWeyl (min p q), wisWeylMatrix p q w * (1 - ∑ j : Fin (min p q),
    wisPairProj p q j) =
        1 - ∑ j : Fin (min p q), wisPairProj p q j := fun w => by
    rw [mul_sub, mul_one, Finset.mul_sum, show ∑ j : Fin (min p q), wisWeylMatrix p q w *
      wisPairProj p q j = ∑ j : Fin (min p q), (wisMatrixUnit (p + q) (wisPosIdx p q (w.perm j))
      (wisPosIdx p q j) + ((w.signs (w.perm j) : ℤ) : ℂ) • wisMatrixUnit (p + q) (wisNegIdx p q
      (w.perm j)) (wisNegIdx p q j)) from
      Finset.sum_congr rfl fun j _ => by
        rw [wisPairProj, mul_add, wisWeylMatrix_mul_pos, wisWeylMatrix_mul_neg]]
    unfold wisWeylMatrix
    abel
  conv_rhs =>
    enter [2]
    rw [wisWeylMatrix]
  rw [mul_add, hW_aniso w₁, Finset.mul_sum]
  conv_lhs => rw [wisWeylMatrix]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_add, mul_smul_comm, wisWeylMatrix_mul_pos, wisWeylMatrix_mul_neg, smul_smul]
  have hperm : (w₁ * w₂).perm j = w₁.perm (w₂.perm j) := rfl
  have hsign : (w₁ * w₂).signs (w₁.perm (w₂.perm j)) =
      w₁.signs (w₁.perm (w₂.perm j)) * w₂.signs (w₂.perm j) := by
    change w₁.signs (w₁.perm (w₂.perm j)) * w₂.signs (w₁.perm.symm (w₁.perm (w₂.perm j))) = _
    rw [w₁.perm.symm_apply_apply]
  rw [hperm, hsign, Units.val_mul, Int.cast_mul, mul_comm]
/-- Every Weyl normalizer matrix `wisWeylMatrix p q w` belongs to `K = U(p) × U(q)`. -/
theorem wisWeylMatrix_isCompactK (p q : ℕ) (w : WisSignedWeyl (min p q)) : IsWisCompactK p q
    (wisWeylMatrix p q w) := by
  have hunit : (wisWeylMatrix p q w).conjTranspose * wisWeylMatrix p q w = 1 := by
    rw [wisWeylMatrix_conjTranspose, ← wisWeylMatrix_mul, inv_mul_cancel, wisWeylMatrix_one]
  refine ⟨hunit, ?_⟩
  unfold IsWisUnitary
  have hcomm : wisSignatureMat p q * wisWeylMatrix p q w =
      wisWeylMatrix p q w * wisSignatureMat p q := by
    unfold wisWeylMatrix wisPairProj
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, Finset.mul_sum,
      Finset.sum_mul, mul_smul_comm, smul_mul_assoc, wisSignatureMat_mul_unit,
      wisUnit_mul_signatureMat, wisPosIdx_lt, wisNegIdx_not_lt, ite_true, ite_false]
  rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hunit, Matrix.one_mul]
/-- Exact Weyl normalizer conjugation: `W(w) * exp(H) * W(w)ᴴ = exp(w • H)`. -/
theorem wisWeylMatrix_conj_cartan (p q : ℕ) (w : WisSignedWeyl (min p q)) (H : Fin (min p q) → ℝ) :
    wisWeylMatrix p q w * wisCartanExp p q H * (wisWeylMatrix p q w).conjTranspose = wisCartanExp p
    q (w • H) := by
  have hW_right : wisWeylMatrix p q w * (wisWeylMatrix p q w).conjTranspose = 1 := by
    rw [wisWeylMatrix_conjTranspose, ← wisWeylMatrix_mul, mul_inv_cancel, wisWeylMatrix_one]
  have hR_pos : ∀ (r0 : Fin (p + q)) (j : Fin (min p q)), wisMatrixUnit (p + q) r0 (wisPosIdx p q
    j) * (wisWeylMatrix p q w).conjTranspose =
        wisMatrixUnit (p + q) r0 (wisPosIdx p q (w.perm j)) := fun r0 j => by
    rw [← Matrix.conjTranspose_conjTranspose (wisMatrixUnit _ _ _), ← Matrix.conjTranspose_mul,
      wisMatrixUnit_conjTranspose, wisWeylMatrix_mul_pos p q w j r0, wisMatrixUnit_conjTranspose]
  have hR_neg : ∀ (r0 : Fin (p + q)) (j : Fin (min p q)), wisMatrixUnit (p + q) r0 (wisNegIdx p q
    j) * (wisWeylMatrix p q w).conjTranspose = ((w.signs (w.perm j) : ℤ) : ℂ) •
          wisMatrixUnit (p + q) r0 (wisNegIdx p q (w.perm j)) := fun r0 j => by
    rw [← Matrix.conjTranspose_conjTranspose (wisMatrixUnit _ _ _), ← Matrix.conjTranspose_mul,
      wisMatrixUnit_conjTranspose, wisWeylMatrix_mul_neg p q w j r0, Matrix.conjTranspose_smul,
      wisMatrixUnit_conjTranspose]
    simp
  have hconj_proj : ∀ j : Fin (min p q), wisWeylMatrix p q w * wisPairProj p q j * (wisWeylMatrix p
    q w).conjTranspose =
        wisPairProj p q (w.perm j) := fun j => by
    rw [wisPairProj, mul_add, add_mul, wisWeylMatrix_mul_pos, wisWeylMatrix_mul_neg, hR_pos,
      smul_mul_assoc, hR_neg, smul_smul]
    exact (Int.units_eq_one_or (w.signs (w.perm j))).elim (fun h => by simp [h, wisPairProj]) (fun
      h => by simp [h, wisPairProj])
  have hconj_swap : ∀ j : Fin (min p q), wisWeylMatrix p q w * wisCartanGen p q j * (wisWeylMatrix
    p q w).conjTranspose =
        ((w.signs (w.perm j) : ℤ) : ℂ) • wisCartanGen p q (w.perm j) := fun j => by
    rw [wisCartanGen, mul_add, add_mul, wisWeylMatrix_mul_pos, wisWeylMatrix_mul_neg, hR_neg,
      smul_mul_assoc, hR_pos, ← smul_add, wisCartanGen]
  unfold wisCartanExp
  rw [mul_add, add_mul, mul_one, hW_right, Finset.mul_sum, Finset.sum_mul]
  congr 1
  conv_rhs => rw [← Equiv.sum_comp w.perm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, hconj_proj j,
    hconj_swap j, smul_smul, wisSignedWeyl_smul_apply, w.perm.symm_apply_apply]
  exact (Int.units_eq_one_or (w.signs (w.perm j))).elim (fun h => by simp [h])
    (fun h => by simp [h, Real.cosh_neg, Real.sinh_neg])
/-! ## Section 4: Restricted Half-Sum Functional, Positive Chamber, and Logarithmic Norm -/
/-- Restricted half-sum of positive roots `ρ_0 : (Fin r → ℝ) →ₗ[ℝ] ℝ` on `U(p, q)`. -/
noncomputable def wisHalfSumRho (p q r : ℕ) : (Fin r → ℝ) →ₗ[ℝ] ℝ where
  toFun H := ∑ i : Fin r, (((p : ℝ) + (q : ℝ) - 1 - 2 * (i.1 : ℝ)) * H i)
  map_add' H₁ H₂ := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c H := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
/-- Evaluation formula for `wisHalfSumRho`. -/
@[scoped simp] theorem wisHalfSumRho_apply (p q r : ℕ) (H : Fin r → ℝ) : wisHalfSumRho p q r H = ∑
    i : Fin r, (((p : ℝ) + (q : ℝ) - 1 - 2 * (i.1 : ℝ)) * H i) := rfl
/-- Closed positive Weyl chamber predicate `H_0 ≥ H_1 ≥ ... ≥ H_{r-1} ≥ 0`. -/
def IsWisPosChamber {r : ℕ} (H : Fin r → ℝ) : Prop := (∀ i : Fin r, 0 ≤ H i) ∧ Antitone H
/-- Open positive regular Weyl chamber predicate `H_0 > H_1 > ... > H_{r-1} > 0`. -/
def IsWisStrictChamber {r : ℕ} (H : Fin r → ℝ) : Prop := (∀ i : Fin r, 0 < H i) ∧ StrictAnti H
/-- Every strictly regular chamber vector lies in the closed positive Weyl chamber. -/
theorem IsWisStrictChamber_imp_pos {r : ℕ} {H : Fin r → ℝ} (hH : IsWisStrictChamber H) :
    IsWisPosChamber H := ⟨fun i => (hH.1 i).le, hH.2.antitone⟩
/-- L1 Cartan norm `∑ i, |H_i|` on `Fin r → ℝ`. -/
def wisCartanNorm {r : ℕ} (H : Fin r → ℝ) : ℝ := ∑ i : Fin r, |H i|
/-- Nonnegativity of `wisCartanNorm`. -/
theorem wisCartanNorm_nonneg {r : ℕ} (H : Fin r → ℝ) : 0 ≤ wisCartanNorm H := Finset.sum_nonneg fun
    i _ => abs_nonneg (H i)
/-- Hyperoctahedral Weyl invariance of `wisCartanNorm`. -/
@[scoped simp] theorem wisCartanNorm_smul_weyl {r : ℕ} (w : WisSignedWeyl r) (H : Fin r → ℝ) :
    wisCartanNorm (w • H) = wisCartanNorm H := by
  unfold wisCartanNorm
  simp_rw [show ∀ i : Fin r, |(w • H) i| = |H (w.perm.symm i)| from fun i => by
    rw [wisSignedWeyl_smul_apply, abs_mul, wisIntUnit_abs_real, one_mul]]
  exact Equiv.sum_comp w.perm.symm (fun j => |H j|)
private theorem wisRhoWeight_ge_one {p q r : ℕ} (hr : 2 * r ≤ p + q) (i : Fin r) : 1 ≤ (p : ℝ) + (q
    : ℝ) - 1 - 2 * (i.1 : ℝ) := by
  have hi : i.1 + 1 ≤ r := i.2
  have hreal : (2 * (i.1 : ℝ) + 2 : ℝ) ≤ (p : ℝ) + (q : ℝ) := by
    exact_mod_cast (by omega : 2 * i.1 + 2 ≤ p + q)
  linarith
/-- On the closed positive chamber (`2 * r ≤ p + q`), `wisHalfSumRho` dominates `wisCartanNorm`. -/
theorem wisCartanNorm_le_rho {p q r : ℕ} (hr : 2 * r ≤ p + q) {H : Fin r → ℝ} (hH : IsWisPosChamber
    H) : wisCartanNorm H ≤ wisHalfSumRho p q r H := by
  rw [wisCartanNorm, wisHalfSumRho_apply]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_of_nonneg (hH.1 i)]
  nlinarith [wisRhoWeight_ge_one hr i, hH.1 i]
/-- Nonnegativity of `wisHalfSumRho` on the closed positive Weyl chamber when `2 * r ≤ p + q`. -/
theorem wisHalfSumRho_nonneg {p q r : ℕ} (hr : 2 * r ≤ p + q) {H : Fin r → ℝ} (hH : IsWisPosChamber
    H) : 0 ≤ wisHalfSumRho p q r H := le_trans (wisCartanNorm_nonneg H) (wisCartanNorm_le_rho hr
    hH)
/-- Strict positivity of `wisHalfSumRho` on nonzero vectors in the closed positive Weyl chamber. -/
theorem wisHalfSumRho_pos {p q r : ℕ} (hr : 2 * r ≤ p + q) {H : Fin r → ℝ} (hH : IsWisPosChamber H)
    (hne : H ≠ 0) : 0 < wisHalfSumRho p q r H := by
  have hex : ∃ i : Fin r, H i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  rcases hex with ⟨i₀, hi₀⟩
  exact lt_of_lt_of_le (lt_of_lt_of_le (abs_pos.mpr hi₀) (Finset.single_le_sum (fun i _ =>
    abs_nonneg (H i)) (Finset.mem_univ i₀))) (wisCartanNorm_le_rho hr hH)
/-- Chamber dominance of `wisHalfSumRho`: `ρ_0(w • H) ≤ ρ_0(H)` for `H` in the positive chamber. -/
theorem wisHalfSumRho_weyl_le {p q r : ℕ} (hr : 2 * r ≤ p + q) {H : Fin r → ℝ} (hH :
    IsWisPosChamber H) (w : WisSignedWeyl r) : wisHalfSumRho p q r (w • H) ≤ wisHalfSumRho p q r H
    := by
  let c : Fin r → ℝ := fun i => (p : ℝ) + (q : ℝ) - 1 - 2 * (i.1 : ℝ)
  have hc_anti : Antitone c := fun i j hij => by
    have hij_real : (i.1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hij
    dsimp only [c]
    linarith
  have hmono : Monovary c H := fun i j hij => hc_anti (le_of_not_gt fun hlt => not_le_of_gt hij
    (hH.2 hlt.le))
  refine le_trans ?_ (hmono.sum_mul_comp_perm_le_sum_mul (σ := w.perm.symm))
  rw [wisHalfSumRho_apply]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [wisSignedWeyl_smul_apply]
  have hsign_le : ((w.signs i : ℤ) : ℝ) ≤ 1 := by
    rcases Int.units_eq_one_or (w.signs i) with h | h
    · norm_num [h]
    · norm_num [h]
  have h1 := mul_le_mul_of_nonneg_right hsign_le (hH.1 (w.perm.symm i))
  rw [one_mul] at h1
  exact mul_le_mul_of_nonneg_left h1 (le_trans zero_le_one (wisRhoWeight_ge_one hr i))
/-- Logarithmic Frobenius matrix norm `σ(g) = 2⁻¹ * log(max 1 ‖g‖_F^2)`. -/
noncomputable def wisMatrixSigma {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ) : ℝ := (2 : ℝ)⁻¹ * Real.log
    (max 1 (∑ a : Fin n, ∑ b : Fin n, Complex.normSq (g a b)))
/-- Explicit dimensional logarithmic offset `2⁻¹ * log(max 1 (p + q))`. -/
noncomputable def wisDimLogSlack (p q : ℕ) : ℝ := (2 : ℝ)⁻¹ * Real.log (max 1 ((p : ℝ) + (q : ℝ)))
/-- Nonnegativity of `wisMatrixSigma`. -/
theorem wisMatrixSigma_nonneg {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ wisMatrixSigma g :=
    mul_nonneg (by positivity) (Real.log_nonneg (le_max_left 1 _))
/-- Invariance of `wisMatrixSigma` under conjugate transposition. -/
@[scoped simp] theorem wisMatrixSigma_conj {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ) : wisMatrixSigma
    g.conjTranspose = wisMatrixSigma g := by
  unfold wisMatrixSigma
  refine congrArg ((2 : ℝ)⁻¹ * ·) (congrArg Real.log (congrArg (max 1) ?_))
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by
    simp [Matrix.conjTranspose_apply]
private theorem wisFrobSq_eq_trace {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ) : (∑ a : Fin n, ∑ b : Fin
    n, Complex.normSq (g a b)) = (Matrix.trace (g.conjTranspose * g)).re := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj]
  simp
/-- Unitary bi-invariance of `wisMatrixSigma`: `σ(k₁ * g * k₂) = σ(g)` for unitary `k₁, k₂`. -/
theorem wisMatrixSigma_unitary_biinv {n : ℕ} (g k₁ k₂ : Matrix (Fin n) (Fin n) ℂ) (hk₁ :
    k₁.conjTranspose * k₁ = 1) (hk₂ : k₂.conjTranspose * k₂ = 1) : wisMatrixSigma (k₁ * g * k₂) =
    wisMatrixSigma g := by
  unfold wisMatrixSigma
  refine congrArg ((2 : ℝ)⁻¹ * ·) (congrArg Real.log (congrArg (max 1) ?_))
  rw [wisFrobSq_eq_trace, wisFrobSq_eq_trace]
  have hk₂R : k₂ * k₂.conjTranspose = 1 := wis_mul_conjTranspose_of_left hk₂
  have hassoc : k₂.conjTranspose * (g.conjTranspose * k₁.conjTranspose) * (k₁ * g * k₂) =
      k₂.conjTranspose * ((g.conjTranspose * (k₁.conjTranspose * k₁) * g) * k₂) := by
    simp only [Matrix.mul_assoc]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hassoc, hk₁, Matrix.mul_one,
    Matrix.trace_mul_comm k₂.conjTranspose, Matrix.mul_assoc, hk₂R, Matrix.mul_one]
/-- Subadditivity of `wisMatrixSigma`: `σ(g₁ * g₂) ≤ σ(g₁) + σ(g₂)`. -/
theorem wisMatrixSigma_mul_le {n : ℕ} (g₁ g₂ : Matrix (Fin n) (Fin n) ℂ) : wisMatrixSigma (g₁ * g₂)
    ≤ wisMatrixSigma g₁ + wisMatrixSigma g₂ := by
  have hentry : ∀ a b : Fin n, Complex.normSq ((g₁ * g₂) a b) ≤ (∑ c : Fin n, Complex.normSq (g₁ a
    c)) * (∑ d : Fin n, Complex.normSq (g₂ d b)) :=
    fun a b => by
    rw [Matrix.mul_apply, Complex.normSq_eq_norm_sq]
    have htri : ‖∑ c : Fin n, g₁ a c * g₂ c b‖ ≤ ∑ c : Fin n, ‖g₁ a c‖ * ‖g₂ c b‖ := le_trans
      (norm_sum_le _ _) (Finset.sum_le_sum fun c _ => le_of_eq (norm_mul _ _))
    have hsq2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun c => ‖g₁ a c‖) (fun c => ‖g₂ c b‖)
    simp_rw [← Complex.normSq_eq_norm_sq] at hsq2
    exact le_trans (pow_le_pow_left₀ (norm_nonneg _) htri 2) hsq2
  have hfrob : (∑ a : Fin n, ∑ b : Fin n, Complex.normSq ((g₁ * g₂) a b)) ≤ (∑ a : Fin n, ∑ c : Fin
    n, Complex.normSq (g₁ a c)) *
        (∑ d : Fin n, ∑ b : Fin n, Complex.normSq (g₂ d b)) := by
    refine le_trans (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hentry a b) ?_
    rw [Finset.sum_mul, Finset.sum_comm (f := fun d b => Complex.normSq (g₂ d b))]
    exact le_of_eq (Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm)
  let M₁ := max 1 (∑ a : Fin n, ∑ c : Fin n, Complex.normSq (g₁ a c))
  let M₂ := max 1 (∑ d : Fin n, ∑ b : Fin n, Complex.normSq (g₂ d b))
  have hM₁ : 1 ≤ M₁ := le_max_left 1 _
  have hM₂ : 1 ≤ M₂ := le_max_left 1 _
  have hmax : max 1 (∑ a : Fin n, ∑ b : Fin n, Complex.normSq ((g₁ * g₂) a b)) ≤ M₁ * M₂ :=
    max_le (by nlinarith) (le_trans hfrob (mul_le_mul (le_max_right 1 _) (le_max_right 1 _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
      (le_trans zero_le_one hM₁)))
  unfold wisMatrixSigma
  rw [← mul_add, ← Real.log_mul (lt_of_lt_of_le zero_lt_one hM₁).ne'
    (lt_of_lt_of_le zero_lt_one hM₂).ne']
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))
    hmax) (by positivity)
private theorem wisTrace_matrixUnit (n : ℕ) (u v : Fin n) : Matrix.trace (wisMatrixUnit n u v) = if
    u = v then 1 else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, wisMatrixUnit]
  exact if huv : u = v then by
    subst huv
    rw [Finset.sum_eq_single u (fun a _ ha => by simp [ha]) (by simp)]
    simp
  else by
    simp only [huv, ite_false]
    exact Finset.sum_eq_zero fun a _ => by
      simp [show ¬ (a = u ∧ a = v) from fun ⟨hau, hav⟩ => huv (hau.symm.trans hav)]
private theorem wisFrobSq_cartanExp (p q : ℕ) (H : Fin (min p q) → ℝ) : (∑ a : Fin (p + q), ∑ b :
    Fin (p + q), Complex.normSq (wisCartanExp p q H a b)) = ((p : ℝ) + (q : ℝ)) + ∑ i : Fin (min p
    q), 2 * (Real.cosh (2 * H i) - 1) := by
  rw [wisFrobSq_eq_trace, wisCartanExp_conjTranspose, ← wisCartanExp_add]
  unfold wisCartanExp wisPairProj wisCartanGen
  rw [Matrix.trace_add, Matrix.trace_one, Fintype.card_fin, Matrix.trace_sum, Complex.add_re,
    Nat.cast_add, Complex.add_re, Complex.natCast_re, Complex.natCast_re, Complex.re_sum]
  refine congrArg (((p : ℝ) + (q : ℝ)) + ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_add,
    wisTrace_matrixUnit, wisTrace_matrixUnit, wisTrace_matrixUnit, wisTrace_matrixUnit]
  simp only [ite_true, wisPosIdx_ne_negIdx, (wisPosIdx_ne_negIdx p q i i).symm, ite_false,
    add_zero, Pi.add_apply, smul_eq_mul, mul_zero]
  rw [(by ring : H i + H i = 2 * H i), show ((1 : ℂ) + 1) = ((2 : ℝ) : ℂ) by norm_num, ←
    Complex.ofReal_mul, Complex.ofReal_re]
  ring
/-- Coordinate lower bound `|H_i| ≤ wisMatrixSigma (wisCartanExp p q H)` for every `i`. -/
theorem wisCoord_le_matrixSigma (p q : ℕ) (H : Fin (min p q) → ℝ) (i : Fin (min p q)) : |H i| ≤
    wisMatrixSigma (wisCartanExp p q H) := by
  have hexp_le : Real.exp (2 * |H i|) ≤ (2 : ℝ) * Real.cosh (2 * H i) := (le_total 0 (H i)).elim
      (fun hx => by
        rw [Real.cosh_eq, abs_of_nonneg hx]
        linarith [Real.exp_pos (-(2 * H i))])
      (fun hx => by
        rw [Real.cosh_eq, abs_of_nonpos hx, (by ring : 2 * (-H i) = -(2 * H i))]
        linarith [Real.exp_pos (2 * H i)])
  have hsum_lower : Real.exp (2 * |H i|) ≤
      ∑ a : Fin (p + q), ∑ b : Fin (p + q), Complex.normSq (wisCartanExp p q H a b) := by
    rw [wisFrobSq_cartanExp]
    have h2r : 2 * ((min p q : ℕ) : ℝ) ≤ (p : ℝ) + (q : ℝ) := by
      exact_mod_cast wisTwo_mul_splitRank_le p q
    have hsplit : ∑ j : Fin (min p q), (2 : ℝ) * (Real.cosh (2 * H j) - 1) =
        (∑ j : Fin (min p q), (2 : ℝ) * Real.cosh (2 * H j)) - 2 * ((min p q : ℕ) : ℝ) := by
      simp_rw [show ∀ j : Fin (min p q), (2 : ℝ) * (Real.cosh (2 * H j) - 1) = (2 : ℝ) * Real.cosh
        (2 * H j) - 2 from fun _ => by ring, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    linarith [Finset.single_le_sum (f := fun j => (2 : ℝ) * Real.cosh (2 * H j)) (fun j _ => by
      positivity) (Finset.mem_univ i)]
  have hlog := Real.log_le_log (Real.exp_pos _) (le_trans hsum_lower (le_max_right 1 _))
  rw [Real.log_exp] at hlog
  unfold wisMatrixSigma
  linarith
/-- Lower bound comparing `wisCartanNorm H` against `wisMatrixSigma (wisCartanExp p q H)`. -/
theorem wisCartanNorm_le_sigma (p q : ℕ) (H : Fin (min p q) → ℝ) : wisCartanNorm H ≤ (wisSplitRank
    p q : ℝ) * wisMatrixSigma (wisCartanExp p q H) := by
  unfold wisCartanNorm wisSplitRank
  refine le_trans (Finset.sum_le_sum fun i _ => wisCoord_le_matrixSigma p q H i) ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
/-- Upper bound comparing `wisMatrixSigma (wisCartanExp p q H)` against `wisCartanNorm H`. -/
theorem wisMatrixSigma_cartan_le (p q : ℕ) (H : Fin (min p q) → ℝ) : wisMatrixSigma (wisCartanExp p
    q H) ≤ wisCartanNorm H + wisDimLogSlack p q := by
  have hcosh_le : ∀ i : Fin (min p q),
      (2 : ℝ) * Real.cosh (2 * H i) ≤ 2 * Real.exp (2 * wisCartanNorm H) := fun i => by
    have hi_le : |H i| ≤ wisCartanNorm H := Finset.single_le_sum (fun j _ => abs_nonneg (H j))
      (Finset.mem_univ i)
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (by linarith [le_abs_self (H i)] : 2 * H i ≤ 2 * wisCartanNorm
      H), Real.exp_le_exp.mpr (by linarith [neg_le_abs (H i)] : -(2 * H i) ≤ 2 * wisCartanNorm H)]
  have hfrob_le : (∑ a : Fin (p + q), ∑ b : Fin (p + q), Complex.normSq (wisCartanExp p q H a b)) ≤
      max 1 ((p : ℝ) + (q : ℝ)) * Real.exp (2 * wisCartanNorm H) := by
    rw [wisFrobSq_cartanExp]
    have hsum_le : ∑ i : Fin (min p q), (2 : ℝ) * (Real.cosh (2 * H i) - 1) ≤
        2 * ((min p q : ℕ) : ℝ) * (Real.exp (2 * wisCartanNorm H) - 1) := by
      refine le_trans (Finset.sum_le_sum fun i _ =>
        show (2 : ℝ) * (Real.cosh (2 * H i) - 1) ≤ 2 * (Real.exp (2 * wisCartanNorm H) - 1) by
          linarith [hcosh_le i]) (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have h2r : 2 * ((min p q : ℕ) : ℝ) ≤ (p : ℝ) + (q : ℝ) := by
      exact_mod_cast wisTwo_mul_splitRank_le p q
    have hexp_ge : 1 ≤ Real.exp (2 * wisCartanNorm H) :=
      Real.one_le_exp (by linarith [wisCartanNorm_nonneg H])
    nlinarith [mul_le_mul_of_nonneg_right (le_max_right 1 ((p : ℝ) + (q : ℝ)))
      (Real.exp_pos (2 * wisCartanNorm H)).le]
  have hmax_le : max 1 (∑ a : Fin (p + q), ∑ b : Fin (p + q),
      Complex.normSq (wisCartanExp p q H a b)) ≤
      max 1 ((p : ℝ) + (q : ℝ)) * Real.exp (2 * wisCartanNorm H) :=
    max_le (by nlinarith [le_max_left 1 ((p : ℝ) + (q : ℝ)),
      Real.one_le_exp (by linarith [wisCartanNorm_nonneg H] : 0 ≤ 2 * wisCartanNorm H)]) hfrob_le
  unfold wisMatrixSigma wisDimLogSlack
  have hlog := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)) hmax_le
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hlog
  linarith
/-! ## Section 5: General Compact-Integral Harish-Chandra Spherical Function -/
private theorem wisLinear_fin_continuous {r : ℕ} (ρ : (Fin r → ℝ) →ₗ[ℝ] ℝ) : Continuous ρ := by
  rw [show (ρ : (Fin r → ℝ) → ℝ) = fun v => ∑ i : Fin r, v i * ρ (Pi.single i 1) from
    funext fun v => by
      conv_lhs => rw [show v = ∑ i : Fin r, v i • Pi.single i (1 : ℝ) from funext fun j => by
        simp [Pi.single_apply]]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]]
  fun_prop
private theorem wisContinuous_integrable_of_compact {X : Type*} [TopologicalSpace X] [CompactSpace
    X] [MeasurableSpace X] [OpensMeasurableSpace X] (μ : MeasureTheory.Measure X)
    [MeasureTheory.IsFiniteMeasure μ] {f : X → ℝ} (hf : Continuous f) : MeasureTheory.Integrable f
    μ := by
  by_cases hne : Nonempty X
  · obtain ⟨x_max, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (continuous_norm.comp hf).continuousOn
    exact MeasureTheory.Integrable.of_bound hf.aestronglyMeasurable ‖f x_max‖
      (Filter.Eventually.of_forall fun x => hmax (Set.mem_univ x))
  · have : IsEmpty X := not_nonempty_iff.mp hne
    exact ⟨hf.aestronglyMeasurable, by simp [MeasureTheory.HasFiniteIntegral]⟩
/-- Compact-integral spherical function `Ξ_G(g) = ∫_K exp(-ρ(H₀(g, k))) dμ(k)` over `(K, μ)`. -/
noncomputable def wisCompactXi {G K : Type*} [MeasurableSpace K] (μ : MeasureTheory.Measure K) {r :
    ℕ} (ρ : (Fin r → ℝ) →ₗ[ℝ] ℝ) (H₀ : G → K → (Fin r → ℝ)) (g : G) : ℝ := ∫ k, Real.exp (-ρ (H₀ g
    k)) ∂μ
/-- Identity normalization `Ξ_G(1) = 1` when `H₀ 1 k = 0` on a probability measure space. -/
theorem wisCompactXi_one {G K : Type*} [One G] [MeasurableSpace K] (μ : MeasureTheory.Measure K)
    [MeasureTheory.IsProbabilityMeasure μ] {r : ℕ} (ρ : (Fin r → ℝ) →ₗ[ℝ] ℝ) (H₀ : G → K → (Fin r →
    ℝ)) (h1 : ∀ k : K, H₀ 1 k = 0) : wisCompactXi μ ρ H₀ 1 = 1 := by
  simp [wisCompactXi, h1]
/-- Strict positivity `0 < Ξ_G(g)` for continuous Iwasawa log data on a compact space `(K, μ)`. -/
theorem wisCompactXi_pos {G K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
    [OpensMeasurableSpace K] (μ : MeasureTheory.Measure K) [MeasureTheory.IsProbabilityMeasure μ]
    {r : ℕ} (ρ : (Fin r → ℝ) →ₗ[ℝ] ℝ) (H₀ : G → K → (Fin r → ℝ)) (g : G) (hcont : Continuous (H₀
    g)) : 0 < wisCompactXi μ ρ H₀ g := by
  have hne : Nonempty K := by
    by_contra hemp
    have hprob : μ (Set.univ : Set K) = 1 := MeasureTheory.IsProbabilityMeasure.measure_univ
    rw [Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hemp), MeasureTheory.measure_empty] at hprob
    exact zero_ne_one hprob
  let f : K → ℝ := fun k => Real.exp (-ρ (H₀ g k))
  have hf_cont : Continuous f := Real.continuous_exp.comp ((wisLinear_fin_continuous ρ).comp
    hcont).neg
  obtain ⟨k₀, _, hk₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf_cont.continuousOn
  have hmono := MeasureTheory.integral_mono (MeasureTheory.integrable_const (f k₀))
    (wisContinuous_integrable_of_compact μ hf_cont) (fun k => hk₀ (Set.mem_univ k))
  rw [show (∫ _k : K, f k₀ ∂μ) = f k₀ by simp] at hmono
  exact lt_of_lt_of_le (Real.exp_pos _) hmono
/-- Exact `K`-bi-invariance `Ξ_G(ι(k₁) * g * ι(k₂)) = Ξ_G(g)` on `(K, μ)`. -/
theorem wisCompactXi_biinv {G K : Type*} [Group G] [Group K] [TopologicalSpace K] [MeasurableSpace
    K] [OpensMeasurableSpace K] (μ : MeasureTheory.Measure K) {r : ℕ} (ρ : (Fin r → ℝ) →ₗ[ℝ] ℝ) (H₀
    : G → K → (Fin r → ℝ)) (ι : K →* G) (g : G) (k₁ k₂ : K) (hcont : Continuous (H₀ g)) (hbi : ∀ k
    : K, H₀ (ι k₁ * g * ι k₂) k = H₀ g (k₂ * k)) (hmp : MeasureTheory.MeasurePreserving (fun k : K
    => k₂ * k) μ μ) : wisCompactXi μ ρ H₀ (ι k₁ * g * ι k₂) = wisCompactXi μ ρ H₀ g := by
  unfold wisCompactXi
  simp_rw [hbi]
  let F : K → ℝ := fun k => Real.exp (-ρ (H₀ g k))
  have hF : Continuous F := Real.continuous_exp.comp ((wisLinear_fin_continuous ρ).comp hcont).neg
  change (∫ k, F (k₂ * k) ∂μ) = ∫ k, F k ∂μ
  rw [← MeasureTheory.integral_map hmp.measurable.aemeasurable hF.aestronglyMeasurable, hmp.map_eq]
/-- Exact Weyl normalizer conjugation symmetry `Ξ_G(ι(kw) * a * ι(kw)⁻¹) = Ξ_G(a)`. -/
theorem wisCompactXi_weyl_conj {G K : Type*} [Group G] [Group K] [TopologicalSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] (μ : MeasureTheory.Measure K) {r : ℕ} (ρ : (Fin r
    → ℝ) →ₗ[ℝ] ℝ) (H₀ : G → K → (Fin r → ℝ)) (ι : K →* G) (a : G) (kw : K) (hcont : Continuous (H₀
    a)) (hbi : ∀ k : K, H₀ (ι kw * a * ι kw⁻¹) k = H₀ a (kw⁻¹ * k)) (hmp :
    MeasureTheory.MeasurePreserving (fun k : K => kw⁻¹ * k) μ μ) : wisCompactXi μ ρ H₀ (ι kw * a *
    (ι kw)⁻¹) = wisCompactXi μ ρ H₀ a := by
  rw [← map_inv ι kw]
  exact wisCompactXi_biinv μ ρ H₀ ι a kw kw⁻¹ hcont hbi hmp
/-- Harish-Chandra's spherical doubling equation `∫_K Ξ_G(g₁ * act k g₂) dμ = Ξ_G(g₁) * Ξ_G(g₂)`. -/
theorem wisCompactXi_doubling {G K : Type*} [Mul G] [Mul K] [TopologicalSpace K] [CompactSpace K]
    [SecondCountableTopology K] [MeasurableSpace K] [OpensMeasurableSpace K] (μ :
    MeasureTheory.Measure K) [MeasureTheory.IsProbabilityMeasure μ] {r : ℕ} (ρ : (Fin r → ℝ) →ₗ[ℝ]
    ℝ) (H₀ : G → K → (Fin r → ℝ)) (act : K → G → G) (κ : G → K → K) (g₁ g₂ : G) (hc₂ : Continuous
    (H₀ g₂)) (hprod_cont : Continuous (fun p : K × K => H₀ (g₁ * act p.1 g₂) p.2)) (hcocycle : ∀ k₁
    k₂ : K, H₀ (g₁ * act k₁ g₂) k₂ = H₀ g₁ k₂ + H₀ g₂ (κ g₁ k₂ * k₁)) (hmp : ∀ k₀ : K,
    MeasureTheory.MeasurePreserving (fun k₁ : K => k₀ * k₁) μ μ) : (∫ k₁, wisCompactXi μ ρ H₀ (g₁ *
    act k₁ g₂) ∂μ) = wisCompactXi μ ρ H₀ g₁ * wisCompactXi μ ρ H₀ g₂ := by
  unfold wisCompactXi
  let Φ : K × K → ℝ := fun p => Real.exp (-ρ (H₀ (g₁ * act p.1 g₂) p.2))
  have hΦ_int : MeasureTheory.Integrable Φ (μ.prod μ) := wisContinuous_integrable_of_compact
    (μ.prod μ) (Real.continuous_exp.comp ((wisLinear_fin_continuous ρ).comp hprod_cont).neg)
  change (∫ k₁, (∫ k₂, Φ (k₁, k₂) ∂μ) ∂μ) = _
  rw [MeasureTheory.integral_integral_swap hΦ_int]
  let F₂ : K → ℝ := fun k => Real.exp (-ρ (H₀ g₂ k))
  have hF₂ : Continuous F₂ := Real.continuous_exp.comp ((wisLinear_fin_continuous ρ).comp hc₂).neg
  have hinner : ∀ k₂ : K, (∫ k₁, Φ (k₁, k₂) ∂μ) = Real.exp (-ρ (H₀ g₁ k₂)) * (∫ k, F₂ k ∂μ) :=
    fun k₂ => by
      simp_rw [show ∀ k₁ : K, Φ (k₁, k₂) = Real.exp (-ρ (H₀ g₁ k₂)) * F₂ (κ g₁ k₂ * k₁) from
        fun k₁ => by
          dsimp only [Φ, F₂]
          rw [hcocycle k₁ k₂, map_add, neg_add, Real.exp_add]]
      rw [MeasureTheory.integral_const_mul]
      congr 1
      rw [← MeasureTheory.integral_map (hmp (κ g₁ k₂)).measurable.aemeasurable
        hF₂.aestronglyMeasurable, (hmp (κ g₁ k₂)).map_eq]
  simp_rw [hinner]
  rw [MeasureTheory.integral_mul_const]
/-- Submultiplicative exponential norm bounds on `wisCompactXi`. -/
theorem wisCompactXi_norm_bounds {G K : Type*} [Mul G] [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] (μ : MeasureTheory.Measure K)
    [MeasureTheory.IsProbabilityMeasure μ] {r : ℕ} (ρ : (Fin r → ℝ) →ₗ[ℝ] ℝ) (H₀ : G → K → (Fin r →
    ℝ)) (σ : G → ℝ) (g₁ g₂ : G) (hc₁ : Continuous (H₀ g₁)) (hc₁₂ : Continuous (H₀ (g₁ * g₂)))
    (hbound₁ : ∀ k : K, |ρ (H₀ g₁ k)| ≤ σ g₁) (hbound₁₂ : ∀ k : K, |ρ (H₀ (g₁ * g₂) k)| ≤ σ (g₁ *
    g₂)) (hsub : σ (g₁ * g₂) ≤ σ g₁ + σ g₂) : Real.exp (-σ g₁) ≤ wisCompactXi μ ρ H₀ g₁ ∧
    wisCompactXi μ ρ H₀ g₁ ≤ Real.exp (σ g₁) ∧ wisCompactXi μ ρ H₀ (g₁ * g₂) ≤ Real.exp (σ g₁ + σ
    g₂) := by
  let f₁ : K → ℝ := fun k => Real.exp (-ρ (H₀ g₁ k))
  let f₁₂ : K → ℝ := fun k => Real.exp (-ρ (H₀ (g₁ * g₂) k))
  have hint₁ : MeasureTheory.Integrable f₁ μ := wisContinuous_integrable_of_compact μ
    (Real.continuous_exp.comp ((wisLinear_fin_continuous ρ).comp hc₁).neg)
  have hint₁₂ : MeasureTheory.Integrable f₁₂ μ := wisContinuous_integrable_of_compact μ
    (Real.continuous_exp.comp ((wisLinear_fin_continuous ρ).comp hc₁₂).neg)
  refine ⟨?_, ?_, ?_⟩
  · simpa [wisCompactXi, f₁] using MeasureTheory.integral_mono
      (MeasureTheory.integrable_const (Real.exp (-σ g₁))) hint₁
      (fun k => Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hbound₁ k)).2]))
  · simpa [wisCompactXi, f₁] using MeasureTheory.integral_mono hint₁
      (MeasureTheory.integrable_const (Real.exp (σ g₁)))
      (fun k => Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hbound₁ k)).1]))
  · simpa [wisCompactXi, f₁₂] using MeasureTheory.integral_mono hint₁₂
      (MeasureTheory.integrable_const (Real.exp (σ g₁ + σ g₂)))
      (fun k => Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hbound₁₂ k)).1, hsub]))
/-! ## Section 6: Concrete Unitary Radial Spherical Function and Sharp Wallach Bounds -/
/-- Rank-one spherical root factor `2⁻¹ * ∫_{t ∈ [-1, 1]} (cosh x + t * sinh x)⁻¹ dt`. -/
noncomputable def wisRootFactor (x : ℝ) : ℝ := (2 : ℝ)⁻¹ * ∫ t in (-1 : ℝ)..1, (Real.cosh x + t *
    Real.sinh x)⁻¹
/-- Convex-combination lower bound `exp(-|x|) ≤ cosh x + t * sinh x` for `t ∈ [-1, 1]`. -/
theorem wisRootDenom_lower (x t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) : Real.exp (-|x|) ≤ Real.cosh x
    + t * Real.sinh x := by
  rw [Real.cosh_eq, Real.sinh_eq]
  nlinarith [ht.1, ht.2, Real.exp_le_exp.mpr (neg_abs_le x),
    Real.exp_le_exp.mpr (by linarith [le_abs_self x] : -|x| ≤ -x)]
/-- Strict positivity of `cosh x + t * sinh x` across `t ∈ [-1, 1]`. -/
theorem wisRootDenom_pos (x t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) : 0 < Real.cosh x + t * Real.sinh
    x := lt_of_lt_of_le (Real.exp_pos _) (wisRootDenom_lower x t ht)
private theorem wisRootDenom_upper (x t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) : Real.cosh x + t *
    Real.sinh x ≤ Real.exp |x| := by
  rw [Real.cosh_eq, Real.sinh_eq]
  nlinarith [ht.1, ht.2, Real.exp_le_exp.mpr (le_abs_self x), Real.exp_le_exp.mpr (neg_le_abs x)]
private theorem wisRootIntegrand_int (x : ℝ) : IntervalIntegrable (fun t : ℝ => (Real.cosh x + t *
    Real.sinh x)⁻¹) MeasureTheory.volume (-1) 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact (continuousOn_const.add (continuousOn_id.mul continuousOn_const)).inv₀ (fun t ht =>
    (wisRootDenom_pos x t ht).ne')
/-- Normalization `wisRootFactor 0 = 1`. -/
@[scoped simp] theorem wisRootFactor_zero : wisRootFactor 0 = 1 := by
  unfold wisRootFactor
  norm_num
/-- Even reflection symmetry `wisRootFactor (-x) = wisRootFactor x`. -/
@[scoped simp] theorem wisRootFactor_neg (x : ℝ) : wisRootFactor (-x) = wisRootFactor x := by
  unfold wisRootFactor
  congr 1
  simp only [Real.cosh_neg, Real.sinh_neg]
  rw [show (fun t : ℝ => (Real.cosh x + t * (-Real.sinh x))⁻¹) = fun t : ℝ => (Real.cosh x + (-t) *
    Real.sinh x)⁻¹ from funext fun _ => by ring_nf, intervalIntegral.integral_comp_neg (fun u : ℝ
    => (Real.cosh x + u * Real.sinh x)⁻¹)]
  norm_num
private theorem wisRootFactor_ge_exp_neg_abs (x : ℝ) : Real.exp (-|x|) ≤ wisRootFactor x := by
  unfold wisRootFactor
  have hmono : (∫ _t in (-1 : ℝ)..1, Real.exp (-|x|)) ≤
      ∫ t in (-1 : ℝ)..1, (Real.cosh x + t * Real.sinh x)⁻¹ := by
    refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (wisRootIntegrand_int x) fun t ht => ?_
    rw [Real.exp_neg]
    exact inv_anti₀ (wisRootDenom_pos x t ht) (wisRootDenom_upper x t ht)
  rw [show (∫ _t in (-1 : ℝ)..1, Real.exp (-|x|)) = 2 * Real.exp (-|x|) by
    simp
    ring] at hmono
  linarith
/-- Strict positivity `0 < wisRootFactor x` for all `x : ℝ`. -/
theorem wisRootFactor_pos (x : ℝ) : 0 < wisRootFactor x := lt_of_lt_of_le (Real.exp_pos _)
    (wisRootFactor_ge_exp_neg_abs x)
private theorem wisSinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  linarith [Real.exp_lt_exp.mpr (by linarith : -x < x)]
private theorem wisSinh_ne_zero {x : ℝ} (hx : x ≠ 0) : Real.sinh x ≠ 0 := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hp : 0 < Real.sinh (-x) := wisSinh_pos_of_pos (neg_pos.mpr hlt)
    rw [Real.sinh_neg] at hp
    linarith
  · exact (wisSinh_pos_of_pos hgt).ne'
/-- Exact closed form `wisRootFactor x = x / sinh x` for `x ≠ 0` via FTC. -/
theorem wisRootFactor_eq_div_sinh (x : ℝ) (hx : x ≠ 0) : wisRootFactor x = x / Real.sinh x := by
  have hsh : Real.sinh x ≠ 0 := wisSinh_ne_zero hx
  let F : ℝ → ℝ := fun t => Real.log (Real.cosh x + t * Real.sinh x) / Real.sinh x
  have hderiv : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt F ((Real.cosh x + t * Real.sinh x)⁻¹) t := fun t htu => by
    have ht : t ∈ Set.Icc (-1 : ℝ) 1 := by
      rwa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at htu
    have hd1 : HasDerivAt (fun u : ℝ => Real.cosh x + u * Real.sinh x) (Real.sinh x) t := by
      simpa using ((hasDerivAt_id t).mul_const (Real.sinh x)).const_add (Real.cosh x)
    have hd2 := (hd1.log (wisRootDenom_pos x t ht).ne').div_const (Real.sinh x)
    have hd_ne : Real.cosh x + t * Real.sinh x ≠ 0 := (wisRootDenom_pos x t ht).ne'
    rwa [show (Real.sinh x / (Real.cosh x + t * Real.sinh x)) / Real.sinh x = (Real.cosh x + t *
      Real.sinh x)⁻¹ by field_simp [hsh, hd_ne]] at hd2
  unfold wisRootFactor
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (wisRootIntegrand_int x)]
  dsimp only [F]
  rw [show Real.cosh x + 1 * Real.sinh x = Real.exp x by rw [one_mul, Real.cosh_add_sinh],
    show Real.cosh x + (-1) * Real.sinh x = Real.exp (-x) by
      rw [neg_one_mul, ← sub_eq_add_neg, Real.cosh_sub_sinh], Real.log_exp, Real.log_exp]
  field_simp [hsh]
  ring
/-- Rank-one lower bound `exp(-x) ≤ wisRootFactor x` for `0 ≤ x`. -/
theorem wisRootFactor_lower (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ wisRootFactor x := by
  have h := wisRootFactor_ge_exp_neg_abs x
  rwa [abs_of_nonneg hx] at h
/-- Rank-one asymptotic ray lower bound `x * exp(-x) ≤ wisRootFactor x` for `0 ≤ x`. -/
theorem wisRootFactor_ray_lower (x : ℝ) (hx : 0 ≤ x) : x * Real.exp (-x) ≤ wisRootFactor x := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp [wisRootFactor_zero]
  · have hsh_pos : 0 < Real.sinh x := wisSinh_pos_of_pos (lt_of_le_of_ne hx (Ne.symm h0))
    rw [wisRootFactor_eq_div_sinh x h0, le_div_iff₀ hsh_pos]
    have hsh_le : Real.sinh x ≤ Real.exp x := by
      rw [Real.sinh_eq]
      linarith [Real.exp_pos x, Real.exp_pos (-x)]
    have hm := mul_le_mul_of_nonneg_left hsh_le (mul_nonneg hx (Real.exp_pos (-x)).le)
    rwa [mul_assoc x (Real.exp (-x)) (Real.exp x), ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, mul_one] at hm
/-- Sharp rank-one upper bound `wisRootFactor x ≤ 3 * (1 + x) * exp(-x)` for `0 ≤ x`. -/
theorem wisRootFactor_upper (x : ℝ) (hx : 0 ≤ x) : wisRootFactor x ≤ 3 * (1 + x) * Real.exp (-x) :=
    by
  rcases eq_or_ne x 0 with rfl | h0
  · simp [wisRootFactor_zero]
  · have hsh_pos : 0 < Real.sinh x := wisSinh_pos_of_pos (lt_of_le_of_ne hx (Ne.symm h0))
    rw [wisRootFactor_eq_div_sinh x h0, div_le_iff₀ hsh_pos]
    have hexp2 : (2 * x + 1) * Real.exp (-(2 * x)) ≤ 1 := by
      have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * x)) (Real.exp_pos (-(2 *
        x))).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
    have hid : 2 * ((2 * x + 1) * Real.exp (-x) * Real.sinh x) =
        2 * x + 1 - (2 * x + 1) * Real.exp (-(2 * x)) := by
      rw [Real.sinh_eq, show 2 * ((2 * x + 1) * Real.exp (-x) * ((Real.exp x - Real.exp (-x)) / 2))
        = (2 * x + 1) * (Real.exp (-x) * Real.exp x - Real.exp (-x) * Real.exp (-x)) by ring, ←
        Real.exp_add, neg_add_cancel, Real.exp_zero, ← Real.exp_add, (by ring : -x + -x = -(2 *
        x))]
      ring
    exact le_trans (by linarith : x ≤ (2 * x + 1) * Real.exp (-x) * Real.sinh x)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
      hsh_pos.le)
/-- Concrete unitary radial spherical function `Ξ_{p, q}(H)` on `Fin (min p q) → ℝ`. -/
noncomputable def wisUnitaryXi (p q : ℕ) (H : Fin (min p q) → ℝ) : ℝ := (∏ i : Fin (min p q),
    ((Real.cosh (H i)) ^ wisAnisoDiff p q)⁻¹) * ((∏ i : Fin (min p q), wisRootFactor (H i)) * ∏ i :
    Fin (min p q), ∏ j ∈ Finset.univ.filter (fun j => i < j), (wisRootFactor (H i - H j) *
    wisRootFactor (H i + H j)))
/-- Explicit positive constant `2 ^ (r_0 * |p - q|) * 3 ^ (r_0 ^ 2)` in Wallach's upper bound. -/
def wisChamberConst (p q : ℕ) : ℝ := (2 : ℝ) ^ (wisSplitRank p q * wisAnisoDiff p q) * (3 : ℝ) ^
    wisIndivisibleDeg (wisSplitRank p q)
/-- Harish-Chandra's positive-chamber Vandermonde-product ray constant `π_0(H₀)`. -/
def wisRayLowerConst {r : ℕ} (H₀ : Fin r → ℝ) : ℝ := (∏ i : Fin r, H₀ i) * ∏ i : Fin r, ∏ j ∈
    Finset.univ.filter (fun j => i < j), ((H₀ i - H₀ j) * (H₀ i + H₀ j))
/-- Strict positivity of `wisChamberConst p q`. -/
theorem wisChamberConst_pos (p q : ℕ) : 0 < wisChamberConst p q := by
  unfold wisChamberConst
  positivity
/-- Strict positivity of `wisRayLowerConst H₀` on the open positive Weyl chamber. -/
theorem wisRayLowerConst_pos {r : ℕ} {H₀ : Fin r → ℝ} (hH : IsWisStrictChamber H₀) : 0 <
    wisRayLowerConst H₀ := by
  refine mul_pos (Finset.prod_pos fun i _ => hH.1 i) (Finset.prod_pos fun i _ => Finset.prod_pos
    fun j hj => ?_)
  exact mul_pos (sub_pos.mpr (hH.2 (Finset.mem_filter.mp hj).2)) (add_pos (hH.1 i) (hH.1 j))
/-- Identity normalization `wisUnitaryXi p q 0 = 1`. -/
@[scoped simp] theorem wisUnitaryXi_zero (p q : ℕ) : wisUnitaryXi p q 0 = 1 := by
  simp [wisUnitaryXi, wisRootFactor_zero]
/-- Strict positivity `0 < wisUnitaryXi p q H` for all Cartan vectors `H`. -/
theorem wisUnitaryXi_pos (p q : ℕ) (H : Fin (min p q) → ℝ) : 0 < wisUnitaryXi p q H := mul_pos
    (Finset.prod_pos fun _ _ => inv_pos.mpr (pow_pos (Real.cosh_pos _) _)) (mul_pos
    (Finset.prod_pos fun _ _ => wisRootFactor_pos _) (Finset.prod_pos fun _ _ => Finset.prod_pos
    fun _ _ => mul_pos (wisRootFactor_pos _) (wisRootFactor_pos _)))
private theorem wisUpperTri_prod_perm {r : ℕ} (S : Fin r → Fin r → ℝ) (hpos : ∀ i j, 0 < S i j)
    (hsym : ∀ i j, S j i = S i j) (σ : Equiv.Perm (Fin r)) : (∏ i : Fin r, ∏ j ∈ Finset.univ.filter
    (fun j => i < j), S (σ i) (σ j)) = ∏ i : Fin r, ∏ j ∈ Finset.univ.filter (fun j => i < j), S i
    j := by
  let U (T : Fin r → Fin r → ℝ) := ∏ i : Fin r, ∏ j ∈ Finset.univ.filter (fun j => i < j), T i j
  let D (T : Fin r → Fin r → ℝ) := ∏ i : Fin r, ∏ j ∈ Finset.univ.filter (fun j => j ≠ i), T i j
  have hsq : ∀ T : Fin r → Fin r → ℝ, (∀ i j, T j i = T i j) → (U T) ^ 2 = D T := fun T hTsym => by
    have hlt_gt : (∏ i : Fin r, ∏ j ∈ Finset.univ.filter (fun j => j < i), T i j) = U T := by
      simp_rw [U, Finset.prod_filter]
      rw [Finset.prod_comm]
      exact Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => by rw [hTsym]
    rw [show (U T) ^ 2 = U T * ∏ i : Fin r, ∏ j ∈ Finset.univ.filter (fun j => j < i), T i j by
      rw [sq, hlt_gt], ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2)]
    exact Finset.prod_congr (Finset.ext fun j => ⟨fun h => by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
      exact h.elim ne_of_gt ne_of_lt, fun h => by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
      exact h.lt_or_gt.symm⟩) fun _ _ => rfl
  have hoff : D (fun i j => S (σ i) (σ j)) = D S := by
    simp_rw [D, Finset.prod_filter, show ∀ i j : Fin r, (if j ≠ i then S (σ i) (σ j) else 1) = if σ
      j ≠ σ i then S (σ i) (σ j) else 1 from fun _ _ => by simp [σ.injective.ne_iff], show ∀ i :
      Fin r, (∏ j : Fin r, if σ j ≠ σ i then S (σ i) (σ j) else 1) = ∏ v : Fin r, if v ≠ σ i then S
      (σ i) v else 1 from fun i => Equiv.prod_comp σ (fun v => if v ≠ σ i then S (σ i) v else 1)]
    exact Equiv.prod_comp σ (fun u => ∏ v : Fin r, if v ≠ u then S u v else 1)
  exact (sq_eq_sq₀ (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (hpos _ _).le)
    (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (hpos _ _).le)).mp (by rw [hsq _
    (fun i j => hsym (σ i) (σ j)), hoff, hsq S hsym])
private theorem wisRootFactor_pair_units (u v : ℤˣ) (a b : ℝ) : wisRootFactor (((u : ℤ) : ℝ) * a -
    ((v : ℤ) : ℝ) * b) * wisRootFactor (((u : ℤ) : ℝ) * a + ((v : ℤ) : ℝ) * b) = wisRootFactor (a -
    b) * wisRootFactor (a + b) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact (Int.units_eq_one_or v).elim (fun h => by simp [h]) (fun h => by simp [h, sub_eq_add_neg,
    mul_comm])
  · rcases Int.units_eq_one_or v with rfl | rfl
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, one_mul]
      rw [(by ring : -a - b = -(a + b)), (by ring : -a + b = -(a - b)), wisRootFactor_neg,
        wisRootFactor_neg, mul_comm]
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
      rw [(by ring : -a - -b = -(a - b)), (by ring : -a + -b = -(a + b)), wisRootFactor_neg,
        wisRootFactor_neg]
/-- Exact hyperoctahedral Weyl invariance `Ξ_{p, q}(w • H) = Ξ_{p, q}(H)` for all `w` and `H`. -/
theorem wisUnitaryXi_weyl_inv (p q : ℕ) (w : WisSignedWeyl (min p q)) (H : Fin (min p q) → ℝ) :
    wisUnitaryXi p q (w • H) = wisUnitaryXi p q H := by
  unfold wisUnitaryXi
  have h1 : (∏ i : Fin (min p q), ((Real.cosh ((w • H) i)) ^ wisAnisoDiff p q)⁻¹) =
      ∏ i : Fin (min p q), ((Real.cosh (H i)) ^ wisAnisoDiff p q)⁻¹ := by
    simp_rw [show ∀ i : Fin (min p q), Real.cosh ((w • H) i) = Real.cosh (H (w.perm.symm i)) from
      fun i => (Int.units_eq_one_or (w.signs i)).elim (fun h => by simp [wisSignedWeyl_smul_apply,
      h]) (fun h => by simp [wisSignedWeyl_smul_apply, h, Real.cosh_neg])]
    exact Equiv.prod_comp w.perm.symm (fun j => ((Real.cosh (H j)) ^ wisAnisoDiff p q)⁻¹)
  have h2 : (∏ i : Fin (min p q), wisRootFactor ((w • H) i)) =
      ∏ i : Fin (min p q), wisRootFactor (H i) := by
    simp_rw [show ∀ i : Fin (min p q),
        wisRootFactor ((w • H) i) = wisRootFactor (H (w.perm.symm i)) from fun i =>
      (Int.units_eq_one_or (w.signs i)).elim (fun h => by simp [wisSignedWeyl_smul_apply, h])
        (fun h => by simp [wisSignedWeyl_smul_apply, h, wisRootFactor_neg])]
    exact Equiv.prod_comp w.perm.symm (fun j => wisRootFactor (H j))
  have h3 : (∏ i : Fin (min p q), ∏ j ∈ Finset.univ.filter (fun j => i < j), (wisRootFactor ((w •
    H) i - (w • H) j) * wisRootFactor ((w • H) i + (w • H) j))) = ∏ i : Fin (min p q), ∏ j ∈
    Finset.univ.filter (fun j => i < j),
        (wisRootFactor (H i - H j) * wisRootFactor (H i + H j)) := by
    simp_rw [wisSignedWeyl_smul_apply, wisRootFactor_pair_units]
    refine wisUpperTri_prod_perm (fun u v => wisRootFactor (H u - H v) * wisRootFactor (H u + H v))
      (fun _ _ => mul_pos (wisRootFactor_pos _) (wisRootFactor_pos _)) (fun u v => ?_) w.perm.symm
    rw [(by ring : H v - H u = -(H u - H v)), wisRootFactor_neg, add_comm (H v) (H u)]
  rw [h1, h2, h3]
private theorem wisCard_gt_real {r : ℕ} (i : Fin r) : ((Finset.univ.filter (fun j : Fin r => i <
    j)).card : ℝ) = (r : ℝ) - 1 - (i.1 : ℝ) := by
  have hpart : (Finset.univ.filter (fun j : Fin r => j ≤ i)).card +
      (Finset.univ.filter (fun j : Fin r => i < j)).card = r := by
    rw [show Finset.univ.filter (fun j : Fin r => i < j) = Finset.univ.filter (fun j : Fin r => ¬ j
      ≤ i) from Finset.ext fun _ => by simp [not_le], Finset.card_filter_add_card_filter_not,
      Finset.card_univ, Fintype.card_fin]
  rw [show Finset.univ.filter (fun j : Fin r => j ≤ i) = Finset.Iic i from Finset.ext fun _ => by
    simp, Fin.card_Iic] at hpart
  have hcast : ((i.1 : ℝ) + 1) + ((Finset.univ.filter (fun j : Fin r => i < j)).card : ℝ) =
      (r : ℝ) := by exact_mod_cast hpart
  linarith
private theorem wisUpperTri_deg_eq (r : ℕ) : r + 2 * (∑ i : Fin r, (Finset.univ.filter (fun j : Fin
    r => i < j)).card) = wisIndivisibleDeg r := by
  have hreal : (r : ℝ) + 2 * ∑ i : Fin r, ((Finset.univ.filter (fun j : Fin r => i < j)).card : ℝ)
    =
      (wisIndivisibleDeg r : ℝ) := by
    unfold wisIndivisibleDeg
    simp_rw [wisCard_gt_real, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hrev : ∑ i : Fin r, (i.1 : ℝ) = ∑ i : Fin r, ((r : ℝ) - 1 - (i.1 : ℝ)) := by
      conv_lhs => rw [← Equiv.sum_comp Fin.revPerm (fun j : Fin r => (j.1 : ℝ))]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hv : (Fin.revPerm i).1 + i.1 + 1 = r := by
        change (Fin.rev i).1 + i.1 + 1 = r
        rw [Fin.val_rev]
        omega
      have hvr : ((Fin.revPerm i).1 : ℝ) + (i.1 : ℝ) + 1 = (r : ℝ) := by exact_mod_cast hv
      linarith
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hrev
    push_cast
    linarith [hrev, sq (r : ℝ)]
  exact_mod_cast hreal
private theorem wisChamber_rho_decomp (p q : ℕ) (H : Fin (min p q) → ℝ) : (∑ i : Fin (min p q),
    (wisAnisoDiff p q : ℝ) * H i) + ((∑ i : Fin (min p q), H i) + ∑ i : Fin (min p q), ∑ _j ∈
    Finset.univ.filter (fun j => i < j), (2 * H i)) = wisHalfSumRho p q (min p q) H := by
  have haniso : (wisAnisoDiff p q : ℝ) = (p : ℝ) + (q : ℝ) - 2 * ((min p q : ℕ) : ℝ) := by
    have hz := wisAnisoDiff_cast_int p q
    unfold wisSplitRank at hz
    exact_mod_cast hz
  rw [wisHalfSumRho_apply]
  simp_rw [Finset.sum_const, nsmul_eq_mul, wisCard_gt_real, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [haniso]
  ring
private theorem wisChamber_exp_rho (p q : ℕ) (H : Fin (min p q) → ℝ) : Real.exp (∑ i : Fin (min p
    q), -((wisAnisoDiff p q : ℝ) * H i)) * (Real.exp (∑ i : Fin (min p q), -H i) * Real.exp (∑ i :
    Fin (min p q), ∑ _j ∈ Finset.univ.filter (fun j => i < j), -(2 * H i))) = Real.exp
    (-wisHalfSumRho p q (min p q) H) := by
  rw [← Real.exp_add, ← Real.exp_add]
  simp_rw [Finset.sum_neg_distrib, ← neg_add, wisChamber_rho_decomp]
private theorem wisMul3_le {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ} (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) (hb₁ : 0 ≤ b₁)
    (hb₂ : 0 ≤ b₂) (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂) (h3 : a₃ ≤ b₃) : a₁ * (a₂ * a₃) ≤ b₁ * (b₂ * b₃)
    := mul_le_mul h1 (mul_le_mul h2 h3 ha₃ hb₂) (mul_nonneg ha₂ ha₃) hb₁
private theorem wisUnitaryXi_weighted_lower (p q : ℕ) {H : Fin (min p q) → ℝ} (hH0 : ∀ i, 0 ≤ H i)
    (c₁ : Fin (min p q) → ℝ) (hc₁ : ∀ i, 0 ≤ c₁ i) (c₂ : Fin (min p q) → Fin (min p q) → ℝ) (hc₂ :
    ∀ i j, i < j → 0 ≤ c₂ i j) (hb₁ : ∀ i, c₁ i * Real.exp (-H i) ≤ wisRootFactor (H i)) (hb₂ : ∀
    i j, i < j → c₂ i j * Real.exp (-(2 * H i)) ≤ wisRootFactor (H i - H j) * wisRootFactor (H i +
    H j)) : ((∏ i : Fin (min p q), c₁ i) * ∏ i : Fin (min p q), ∏ j ∈ Finset.univ.filter (fun j =>
    i < j), c₂ i j) * Real.exp (-wisHalfSumRho p q (min p q) H) ≤ wisUnitaryXi p q H := by
  unfold wisUnitaryXi
  have h1 : (∏ i : Fin (min p q), Real.exp (-((wisAnisoDiff p q : ℝ) * H i))) ≤
      ∏ i : Fin (min p q), ((Real.cosh (H i)) ^ wisAnisoDiff p q)⁻¹ := by
    refine Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i _ => ?_
    have hc_le : Real.cosh (H i) ≤ Real.exp (H i) := by
      rw [Real.cosh_eq]
      linarith [Real.exp_le_exp.mpr (by linarith [hH0 i] : - H i ≤ H i)]
    rw [Real.exp_neg, Real.exp_nat_mul]
    exact inv_anti₀ (pow_pos (Real.cosh_pos _) _) (pow_le_pow_left₀ (Real.cosh_pos _).le hc_le _)
  have h2 := Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => mul_nonneg (hc₁ i) (Real.exp_pos
    _).le) (fun i _ => hb₁ i)
  rw [Finset.prod_mul_distrib, ← Real.exp_sum] at h2
  have h3_raw : (∏ i : Fin (min p q), ∏ j ∈ Finset.univ.filter (fun j => i < j), (c₂ i j * Real.exp
    (-(2 * H i)))) ≤ ∏ i : Fin (min p q), ∏ j ∈ Finset.univ.filter (fun j => i < j), (wisRootFactor
    (H i - H j) * wisRootFactor (H i + H j)) := Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg
    fun j hj => mul_nonneg (hc₂ i j (Finset.mem_filter.mp hj).2) (Real.exp_pos _).le) fun i _ =>
    Finset.prod_le_prod₀ (fun j hj => mul_nonneg (hc₂ i j (Finset.mem_filter.mp hj).2)
    (Real.exp_pos _).le) (fun j hj => hb₂ i j (Finset.mem_filter.mp hj).2)
  have h3 : ((∏ i : Fin (min p q), ∏ j ∈ Finset.univ.filter (fun j => i < j), c₂ i j) * Real.exp (∑
    i : Fin (min p q), ∑ _j ∈ Finset.univ.filter (fun j => i < j), -(2 * H i))) ≤ ∏ i : Fin (min p
    q), ∏ j ∈ Finset.univ.filter (fun j => i < j),
        (wisRootFactor (H i - H j) * wisRootFactor (H i + H j)) := by
    refine le_trans (le_of_eq ?_) h3_raw
    simp_rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  have hall := wisMul3_le (mul_nonneg (Finset.prod_nonneg fun i _ => hc₁ i) (Real.exp_pos _).le)
    (mul_nonneg (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j hj => hc₂ i j
    (Finset.mem_filter.mp hj).2) (Real.exp_pos _).le) (Finset.prod_nonneg fun _ _ => by positivity)
    (Finset.prod_nonneg fun _ _ => (wisRootFactor_pos _).le) h1 h2 h3
  refine le_trans (le_of_eq ?_) hall
  rw [← Real.exp_sum, ← wisChamber_exp_rho]
  ring
/-- Positive-chamber lower bound `exp(-ρ_0(H)) ≤ wisUnitaryXi p q H` (Wallach Thm. 4.5.3). -/
theorem wisUnitaryXi_lower_bound (p q : ℕ) {H : Fin (min p q) → ℝ} (hH : IsWisPosChamber H) :
    Real.exp (-wisHalfSumRho p q (min p q) H) ≤ wisUnitaryXi p q H := by
  have hw := wisUnitaryXi_weighted_lower p q hH.1 (fun _ => 1) (fun _ => zero_le_one) (fun _ _ =>
    1) (fun _ _ _ => zero_le_one)
    (fun i => by simpa using wisRootFactor_lower _ (hH.1 i)) (fun i j hij => by
      have hm := mul_le_mul (wisRootFactor_lower _ (sub_nonneg.mpr (hH.2 hij.le)))
        (wisRootFactor_lower _ (add_nonneg (hH.1 i) (hH.1 j))) (Real.exp_pos _).le
        (wisRootFactor_pos _).le
      rwa [← Real.exp_add, (by ring : -(H i - H j) + -(H i + H j) = -(2 * H i)), ← one_mul
        (Real.exp _)] at hm)
  simpa using hw
/-- Sharp positive-chamber upper bound of polynomial degree `wisIndivisibleDeg (min p q)`. -/
theorem wisUnitaryXi_upper_bound (p q : ℕ) {H : Fin (min p q) → ℝ} (hH : IsWisPosChamber H) :
    wisUnitaryXi p q H ≤ wisChamberConst p q * (1 + wisCartanNorm H) ^ wisIndivisibleDeg (min p q)
    * Real.exp (-wisHalfSumRho p q (min p q) H) := by
  let N := 1 + wisCartanNorm H
  have hN_def : N = 1 + wisCartanNorm H := rfl
  have hN_pos : 0 ≤ N := by linarith [wisCartanNorm_nonneg H]
  have hi_le : ∀ i : Fin (min p q), H i ≤ wisCartanNorm H := fun i => by
    rw [← abs_of_nonneg (hH.1 i)]
    exact Finset.single_le_sum (fun j _ => abs_nonneg (H j)) (Finset.mem_univ i)
  have h1_step : ∀ i ∈ (Finset.univ : Finset (Fin (min p q))), ((Real.cosh (H i)) ^ wisAnisoDiff p
    q)⁻¹ ≤
        (2 : ℝ) ^ wisAnisoDiff p q * Real.exp (-((wisAnisoDiff p q : ℝ) * H i)) := fun i _ => by
    have hc : Real.exp (H i) / 2 ≤ Real.cosh (H i) := by
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-H i)]
    have hinv := inv_anti₀ (pow_pos (by positivity) (wisAnisoDiff p q)) (pow_le_pow_left₀ (by
      positivity) hc (wisAnisoDiff p q))
    rwa [div_pow, inv_div, div_eq_mul_inv, ← Real.exp_nat_mul, ← Real.exp_neg] at hinv
  have h1 := Finset.prod_le_prod₀ (fun _ _ => by positivity) h1_step
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
    mul_comm (wisAnisoDiff p q)] at h1
  have h2_step : ∀ i ∈ (Finset.univ : Finset (Fin (min p q))), wisRootFactor (H i) ≤ (3 * N) *
    Real.exp (-H i) := fun i _ => le_trans (wisRootFactor_upper (H i) (hH.1 i))
    (mul_le_mul_of_nonneg_right (by linarith [hN_def, hi_le i]) (Real.exp_pos _).le)
  have h2 := Finset.prod_le_prod₀ (fun i _ => (wisRootFactor_pos (H i)).le) h2_step
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    mul_pow] at h2
  have h3_step : ∀ i : Fin (min p q), ∀ j ∈ Finset.univ.filter (fun j => i < j), wisRootFactor (H i
    - H j) * wisRootFactor (H i + H j) ≤
        ((3 : ℝ) ^ 2 * N ^ 2) * Real.exp (-(2 * H i)) := fun i j hj => by
    have hij : i < j := (Finset.mem_filter.mp hj).2
    have hadd_le : H i + H j ≤ wisCartanNorm H := by
      have hp : (∑ k ∈ ({i, j} : Finset (Fin (min p q))), |H k|) ≤ wisCartanNorm H :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _)
      rwa [Finset.sum_pair (ne_of_lt hij), abs_of_nonneg (hH.1 i), abs_of_nonneg (hH.1 j)] at hp
    have hu1 := le_trans (wisRootFactor_upper _ (sub_nonneg.mpr (hH.2 hij.le)))
      (mul_le_mul_of_nonneg_right (by linarith [hN_def, hi_le i, hH.1 j] : 3 * (1 + (H i - H j)) ≤
      3 * N) (Real.exp_pos _).le)
    have hu2 := le_trans (wisRootFactor_upper _ (add_nonneg (hH.1 i) (hH.1 j)))
      (mul_le_mul_of_nonneg_right (by linarith [hN_def] : 3 * (1 + (H i + H j)) ≤ 3 * N)
      (Real.exp_pos _).le)
    refine le_trans (mul_le_mul hu1 hu2 (wisRootFactor_pos _).le (by positivity)) (le_of_eq ?_)
    rw [show (3 * N * Real.exp (-(H i - H j))) * (3 * N * Real.exp (-(H i + H j))) = ((3 : ℝ) ^ 2 *
      N ^ 2) * (Real.exp (-(H i - H j)) * Real.exp (-(H i + H j))) by ring, ← Real.exp_add, (by
      ring : -(H i - H j) + -(H i + H j) = -(2 * H i))]
  have h3_raw : (∏ i : Fin (min p q), ∏ j ∈ Finset.univ.filter (fun j => i < j), (wisRootFactor (H
    i - H j) * wisRootFactor (H i + H j))) ≤ ∏ i : Fin (min p q), ∏ _j ∈ Finset.univ.filter (fun j
    => i < j), (((3 : ℝ) ^ 2 * N ^ 2) * Real.exp (-(2 * H i))) := Finset.prod_le_prod₀ (fun _ _ =>
    Finset.prod_nonneg fun _ _ => (mul_pos (wisRootFactor_pos _) (wisRootFactor_pos _)).le) fun i _
    => Finset.prod_le_prod₀ (fun _ _ => (mul_pos (wisRootFactor_pos _) (wisRootFactor_pos _)).le)
    (h3_step i)
  have h3 : (∏ i : Fin (min p q), ∏ j ∈ Finset.univ.filter (fun j => i < j), (wisRootFactor (H i -
    H j) * wisRootFactor (H i + H j))) ≤ ((3 : ℝ) ^ (2 * ∑ i : Fin (min p q), (Finset.univ.filter
    (fun j => i < j)).card) * N ^ (2 * ∑ i : Fin (min p q), (Finset.univ.filter (fun j => i <
    j)).card)) * ∏ i : Fin (min p q), ∏ _j ∈ Finset.univ.filter (fun j => i < j),
            Real.exp (-(2 * H i)) := by
    refine le_trans h3_raw (le_of_eq ?_)
    simp_rw [Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul, Finset.prod_pow_eq_pow_sum, ←
      Finset.mul_sum]
  unfold wisUnitaryXi
  have hall := wisMul3_le (Finset.prod_nonneg fun _ _ => (wisRootFactor_pos _).le)
    (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (mul_pos (wisRootFactor_pos _)
    (wisRootFactor_pos _)).le) (by positivity) (by positivity) h1 h2 h3
  refine le_trans hall (le_of_eq ?_)
  simp_rw [← Real.exp_sum]
  unfold wisChamberConst wisSplitRank
  rw [← wisUpperTri_deg_eq (min p q), pow_add, pow_add, ← wisChamber_exp_rho]
  ring
/-- Wallach's combined sharp two-sided positive-chamber bound (Wallach Thm. 4.5.3). -/
theorem wisUnitaryXi_chamber_bounds (p q : ℕ) {H : Fin (min p q) → ℝ} (hH : IsWisPosChamber H) :
    Real.exp (-wisHalfSumRho p q (min p q) H) ≤ wisUnitaryXi p q H ∧ wisUnitaryXi p q H ≤
    wisChamberConst p q * (1 + wisCartanNorm H) ^ wisIndivisibleDeg (min p q) * Real.exp
    (-wisHalfSumRho p q (min p q) H) := ⟨wisUnitaryXi_lower_bound p q hH, wisUnitaryXi_upper_bound p
    q hH⟩
/-- Ray degree sharpness along `t • H₀` (`1 ≤ t`), proving degree `(min p q) ^ 2` is optimal. -/
theorem wisUnitaryXi_ray_sharp (p q : ℕ) {H₀ : Fin (min p q) → ℝ} (hH₀ : IsWisStrictChamber H₀) {t
    : ℝ} (ht : 1 ≤ t) : wisRayLowerConst H₀ * t ^ wisIndivisibleDeg (min p q) * Real.exp
    (-wisHalfSumRho p q (min p q) (t • H₀)) ≤ wisUnitaryXi p q (t • H₀) := by
  have ht0 : 0 ≤ t := le_trans zero_le_one ht
  have hw := wisUnitaryXi_weighted_lower p q (H := t • H₀) (fun i => mul_nonneg ht0 (hH₀.1 i).le)
    (fun i => (t • H₀) i) (fun i => mul_nonneg ht0 (hH₀.1 i).le) (fun i j => t ^ 2 * ((H₀ i - H₀ j)
    * (H₀ i + H₀ j))) (fun i j hij => mul_nonneg (sq_nonneg t) (mul_pos (sub_pos.mpr (hH₀.2 hij))
    (add_pos (hH₀.1 i) (hH₀.1 j))).le) (fun i => wisRootFactor_ray_lower ((t • H₀) i) (mul_nonneg
    ht0 (hH₀.1 i).le))
    (fun i j hij => by
      have hm := mul_le_mul (wisRootFactor_ray_lower _ (mul_nonneg ht0 (sub_pos.mpr (hH₀.2
        hij)).le)) (wisRootFactor_ray_lower _ (mul_nonneg ht0 (add_pos (hH₀.1 i) (hH₀.1 j)).le))
        (mul_nonneg (mul_nonneg ht0 (add_pos (hH₀.1 i) (hH₀.1 j)).le) (Real.exp_pos _).le)
        (wisRootFactor_pos _).le
      simp only [Pi.smul_apply, smul_eq_mul] at hm ⊢
      rw [← mul_sub, ← mul_add]
      refine le_trans (le_of_eq ?_) hm
      rw [show (t * (H₀ i - H₀ j) * Real.exp (-(t * (H₀ i - H₀ j)))) * (t * (H₀ i + H₀ j) *
        Real.exp (-(t * (H₀ i + H₀ j)))) = (t ^ 2 * ((H₀ i - H₀ j) * (H₀ i + H₀ j))) * (Real.exp
        (-(t * (H₀ i - H₀ j))) * Real.exp (-(t * (H₀ i + H₀ j)))) by ring, ← Real.exp_add, (by ring
        : -(t * (H₀ i - H₀ j)) + -(t * (H₀ i + H₀ j)) = -(2 * (t * H₀ i)))])
  refine le_trans (le_of_eq ?_) hw
  unfold wisRayLowerConst
  simp only [Pi.smul_apply, smul_eq_mul]
  simp_rw [Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul, Finset.prod_pow_eq_pow_sum, ←
    Finset.mul_sum, Finset.card_univ, Fintype.card_fin]
  rw [← wisUpperTri_deg_eq (min p q), pow_add]
  ring
/-! ## Section 7: Closed Ground Producers and Companion Ground Theorems -/
/-- Closed ground regular chamber vector `(2, 1)` for `U(2, 2)` and `U(3, 2)`. -/
def wisGroundChamber2 : Fin 2 → ℝ := ![2, 1]
/-- Closed ground regular chamber vector `(3, 2, 1)` for `U(3, 3)`. -/
def wisGroundChamber3 : Fin 3 → ℝ := ![3, 2, 1]
/-- Closed ground split Cartan boost in `U(2, 2)`. -/
noncomputable def wisGroundBoost22 : Matrix (Fin 4) (Fin 4) ℂ := wisCartanExp 2 2 wisGroundChamber2
/-- Closed ground split Cartan boost in `U(3, 2)`. -/
noncomputable def wisGroundBoost32 : Matrix (Fin 5) (Fin 5) ℂ := wisCartanExp 3 2 wisGroundChamber2
/-- Closed ground split Cartan boost in `U(3, 3)`. -/
noncomputable def wisGroundBoost33 : Matrix (Fin 6) (Fin 6) ℂ := wisCartanExp 3 3 wisGroundChamber3
/-- Closed ground Coxeter element in the rank-two hyperoctahedral Weyl group `WisSignedWeyl 2`. -/
def wisGroundWeyl2 : WisSignedWeyl 2 := { perm := Equiv.swap 0 1, signs := ![1, -1] }
/-- Closed ground signed-permutation generator in `WisSignedWeyl 3`. -/
def wisGroundWeyl3 : WisSignedWeyl 3 := { perm := Equiv.swap 0 2, signs := ![-1, 1, -1] }
/-- Closed ground compact normalizer matrix in `K ⊂ U(2, 2)`. -/
def wisGroundWeylMat22 : Matrix (Fin 4) (Fin 4) ℂ := wisWeylMatrix 2 2 wisGroundWeyl2
/-- Uniform Haar probability measure on the finite hyperoctahedral Weyl group `WisSignedWeyl 2`. -/
noncomputable def wisGroundWeylMeas2 : MeasureTheory.Measure (WisSignedWeyl 2) := (8 : ENNReal)⁻¹ •
    MeasureTheory.Measure.count
/-- Concrete Iwasawa Weyl-orbit log datum on `Multiplicative (Fin 2 → ℝ)` over `WisSignedWeyl 2`. -/
def wisGroundOrbitLog2 (g : Multiplicative (Fin 2 → ℝ)) (w : WisSignedWeyl 2) : Fin 2 → ℝ := w •
    Multiplicative.toAdd g
/-- The descending staircase vector `i ↦ r - i` belongs to the open positive Weyl chamber. -/
theorem wisStrictChamber_of_linear {r : ℕ} {H : Fin r → ℝ} (hval : ∀ i : Fin r, H i = (r :
    ℝ) - (i.1 : ℝ)) : IsWisStrictChamber H := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · have hi : (i.1 : ℝ) < (r : ℝ) := by exact_mod_cast i.2
    linarith [hval i]
  · have hij' : (i.1 : ℝ) < (j.1 : ℝ) := by exact_mod_cast hij
    linarith [hval i, hval j]
/-- Companion closed ground theorem for `U(2, 2)` (`r_0 = 2, d_0 = 4`). -/
theorem wisGround_u22_chamber : wisIndivisibleDeg (wisSplitRank 2 2) = 4 ∧ IsWisUnitary 2 2
    wisGroundBoost22 ∧ IsWisCompactK 2 2 wisGroundWeylMat22 ∧ Real.exp (-wisHalfSumRho 2 2 2
    wisGroundChamber2) ≤ wisUnitaryXi 2 2 wisGroundChamber2 := by
  have hstrict : IsWisStrictChamber wisGroundChamber2 := wisStrictChamber_of_linear fun
    | 0 => by norm_num [wisGroundChamber2]
    | 1 => by norm_num [wisGroundChamber2]
  exact ⟨by decide, wisCartanExp_isUnitary 2 2 wisGroundChamber2, wisWeylMatrix_isCompactK 2 2
    wisGroundWeyl2, wisUnitaryXi_lower_bound 2 2 (IsWisStrictChamber_imp_pos hstrict)⟩
/-- Companion closed ground theorem for `U(3, 2)` (`r_0 = 2, d_0 = 4, |p - q| = 1`). -/
theorem wisGround_u32_bounds : wisAnisoDiff 3 2 = 1 ∧ IsWisCompactK 3 2 (wisWeylMatrix 3 2
    wisGroundWeyl2) ∧ wisCharZeroReflAvg ℚ (fun v : Fin 2 → ℚ => v 0 + v 1) 0 ![3, 5] = 5 ∧
    wisMatrixSigma wisGroundBoost32 ≤ wisCartanNorm wisGroundChamber2 + wisDimLogSlack 3 2 := by
  refine ⟨by decide, wisWeylMatrix_isCompactK 3 2 wisGroundWeyl2, ?_, wisMatrixSigma_cartan_le 3 2
    wisGroundChamber2⟩
  unfold wisCharZeroReflAvg
  simp only [Units.val_inv_eq_inv_val, Units.val_mk0]
  norm_num [Function.update]
/-- Companion closed ground theorem for `U(3, 3)` (`r_0 = 3, d_0 = 9`) and ray degree sharpness. -/
theorem wisGround_u33_ray_sharp : wisIndivisibleDeg (wisSplitRank 3 3) = 9 ∧ wisGroundWeyl3.perm 0
    = 2 ∧ wisGroundWeyl3.signs 0 = -1 ∧ wisRayLowerConst wisGroundChamber3 * (2 : ℝ) ^ 9 * Real.exp
    (-wisHalfSumRho 3 3 3 ((2 : ℝ) • wisGroundChamber3)) ≤ wisUnitaryXi 3 3 ((2 : ℝ) •
    wisGroundChamber3) := by
  have hstrict : IsWisStrictChamber wisGroundChamber3 := wisStrictChamber_of_linear fun
    | 0 => by norm_num [wisGroundChamber3]
    | 1 => by norm_num [wisGroundChamber3]
    | 2 => by norm_num [wisGroundChamber3]
  refine ⟨by decide, by decide, by decide, ?_⟩
  have hray := wisUnitaryXi_ray_sharp 3 3 hstrict (by norm_num : (1 : ℝ) ≤ 2)
  rwa [show wisIndivisibleDeg (min 3 3) = 9 by decide] at hray
/-- Companion closed ground theorem for `wisCompactXi` on `WisSignedWeyl 2` and `U(3, 3)`. -/
theorem wisGround_compactXi_pos : IsWisUnitary 3 3 wisGroundBoost33 ∧ IsWisCompactK 3 3
    (wisWeylMatrix 3 3 wisGroundWeyl3) ∧ wisCompactXi wisGroundWeylMeas2 (wisHalfSumRho 2 2 2)
    wisGroundOrbitLog2 1 = 1 ∧ 0 < wisCompactXi wisGroundWeylMeas2 (wisHalfSumRho 2 2 2)
    wisGroundOrbitLog2 (Multiplicative.ofAdd wisGroundChamber2) := by
  have hprob : MeasureTheory.IsProbabilityMeasure wisGroundWeylMeas2 := by
    constructor
    unfold wisGroundWeylMeas2
    rw [smul_apply, smul_eq_mul, MeasureTheory.Measure.count_univ, ENat.card_eq_coe_fintype_card,
      wisSignedWeyl_card 2]
    norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by simp)
  exact ⟨wisCartanExp_isUnitary 3 3 wisGroundChamber3, wisWeylMatrix_isCompactK 3 3 wisGroundWeyl3,
    wisCompactXi_one wisGroundWeylMeas2 (wisHalfSumRho 2 2 2) wisGroundOrbitLog2
      (fun w => by simp [wisGroundOrbitLog2]),
    wisCompactXi_pos wisGroundWeylMeas2 (wisHalfSumRho 2 2 2) wisGroundOrbitLog2
      (Multiplicative.ofAdd wisGroundChamber2) continuous_of_discreteTopology⟩

end RepresentationTheory.RealReductive.WeylInvariantSpherical
