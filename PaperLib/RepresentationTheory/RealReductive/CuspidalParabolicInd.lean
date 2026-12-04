module

public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Rat.Defs
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Knapp-Zuckerman Tempered Classification for Real Unitary Groups via Cuspidal Parabolic Induction

This module develops Anthony Knapp and Gregg Zuckerman's exhaustive classification of irreducible
tempered Harish-Chandra modules of real pseudo-unitary groups `U(p, q)` via unitary cuspidal
parabolic induction from discrete series and nondegenerate limits of discrete series on standard
cuspidal Levi subgroups `M_k A_k ≃ (GL_1(ℂ))^k × U(p - k, q - k)`.

## Main definitions and theorems

* `UnitarySig`, `splitRank`, `residualSig`, `gramMatrix`, `splitBoost`: Hermitian signature
  hierarchy with guarded cuspidal Levi steps `k ≤ p`, `k ≤ q`, involution `J_{p,q}^2 = I_{p+q}`,
  determinant `det J_{p,q} = (-1)^q`, and Gram-preserving hyperbolic split-torus boosts.
* `DiscreteCore`, `CompactRegular`, `compactWeylDenom_pos`, `permuteCore_unique_of_regular`,
  `core_eq_of_block_polys`, `strictAnti_iff_antitone_weylHighestWt`: Harish-Chandra discrete
  series and nondegenerate limit cores on `U(p - k, q - k)`, Hecht-Schmid compact-denominator
  positivity, chamber-sorting uniqueness, and `q = 0` Weyl module highest-weight equivalence.
* `SignedPerm`, `WeylOrbitPair`, `CuspidalTriple`, `knapp_zuckerman_uniqueness`: hyperoctahedral
  Weyl group `(ℤˣ)^k ⋊ Perm (Fin k)` and uniqueness of normalized cuspidal inducing data up to
  Weyl conjugacy over fields of characteristic zero.
* `LanglandsTriple`, `TemperedGrowth`, `knapp_zuckerman_exhaustion`: Langlands dominance,
  Harish-Chandra's weak inequality growth bound forcing `Re(ν) = 0`, exhaustive reduction to
  cuspidal Levi steps `k ≤ min(p, q)`, multi-rank realizations over `ℚ`, and sharpness examples.

## References

* A. W. Knapp and G. J. Zuckerman, *Classification of irreducible tempered representations of
  semisimple groups*, Ann. of Math. (2) 116 (1982), no. 2, 389-501, Theorems 8.7 and 14.2.
* A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*,
  Princeton Mathematical Series, vol. 36, Princeton University Press, 1986, Ch. XIV,
  Theorems 14.92 and 14.93.
-/

@[expose] public section

namespace RepresentationTheory.RealReductive.CuspidalParabolicInd

/-! ### Hermitian signatures, split rank, Gram involutions, and hyperbolic Levi blocks -/

/-- Hermitian signature `(p, q)` of a real pseudo-unitary group `U(p, q)`. -/
@[scoped ext]
structure UnitarySig where
  /-- Positive-definite Hermitian subspace dimension `p`. -/
  posDim : ℕ
  /-- Negative-definite Hermitian subspace dimension `q`. -/
  negDim : ℕ
/-- Total complex rank `p + q` of a pseudo-unitary signature `(p, q)`. -/
def totalDim (sig : UnitarySig) : ℕ := sig.posDim + sig.negDim
/-- Real split rank `r_0 = min(p, q)` of `U(p, q)`. -/
def splitRank (sig : UnitarySig) : ℕ := min sig.posDim sig.negDim
/-- Non-empty signature predicate `1 ≤ p + q`. -/
def NonemptySig (sig : UnitarySig) : Prop := 1 ≤ totalDim sig
/-- Compact-form predicate `min(p, q) = 0`, characterizing compact `U(p, 0)` or `U(0, q)`. -/
def CompactSig (sig : UnitarySig) : Prop := splitRank sig = 0
/-- Equal-split-signature predicate `p = q`, characterizing quasi-split `U(p, p)`. -/
def EqualRankSig (sig : UnitarySig) : Prop := sig.posDim = sig.negDim
/-- Residual core signature `(p - k, q - k)` of the `k`-th standard cuspidal Levi subgroup,
explicitly guarded by `k ≤ p` and `k ≤ q`. -/
def residualSig (sig : UnitarySig) (k : ℕ)
    (hkp : k ≤ sig.posDim) (hkq : k ≤ sig.negDim) : UnitarySig :=
  ⟨(Fin.subNat k (⟨sig.posDim, by omega⟩ : Fin (sig.posDim + 1 + k)) hkp).1,
    (Fin.subNat k (⟨sig.negDim, by omega⟩ : Fin (sig.negDim + 1 + k)) hkq).1⟩
/-- Simplification rule for `splitRank` on explicit signature pairs. -/
@[scoped simp]
theorem splitRank_mk (p q : ℕ) : splitRank ⟨p, q⟩ = min p q := rfl
/-- The split rank `min(p, q)` is bounded above by both `p` and `q`. -/
theorem splitRank_le_dims (sig : UnitarySig) :
    splitRank sig ≤ sig.posDim ∧ splitRank sig ≤ sig.negDim :=
  ⟨Nat.min_le_left sig.posDim sig.negDim, Nat.min_le_right sig.posDim sig.negDim⟩
/-- A cuspidal step `k` lies at or below `splitRank sig` iff `k ≤ p` and `k ≤ q`. -/
theorem le_splitRank_iff (sig : UnitarySig) (k : ℕ) :
    k ≤ splitRank sig ↔ k ≤ sig.posDim ∧ k ≤ sig.negDim := Nat.le_min
/-- Twice the split rank never exceeds `totalDim sig = p + q`. -/
theorem two_mul_splitRank_le_totalDim (sig : UnitarySig) : 2 * splitRank sig ≤ totalDim sig := by
  have h := splitRank_le_dims sig
  unfold totalDim
  omega
/-- Positive `posDim` implies `NonemptySig`. -/
theorem nonemptySig_of_posDim_pos {sig : UnitarySig} (hp : 0 < sig.posDim) : NonemptySig sig := by
  unfold NonemptySig totalDim
  omega
/-- A signature is compact iff `p = 0` or `q = 0`. -/
theorem compactSig_iff_zero (sig : UnitarySig) :
    CompactSig sig ↔ sig.posDim = 0 ∨ sig.negDim = 0 := by
  unfold CompactSig splitRank
  omega
/-- When `q = 0`, `U(p, 0)` has split rank zero and is compact. -/
theorem compactSig_of_negDim_zero (sig : UnitarySig) (hq : sig.negDim = 0) : CompactSig sig :=
  (compactSig_iff_zero sig).mpr (Or.inr hq)
/-- On a compact signature, every admissible cuspidal Levi step `k ≤ splitRank sig` vanishes. -/
theorem step_eq_zero_of_compactSig {sig : UnitarySig} {k : ℕ}
    (hc : CompactSig sig) (hk : k ≤ splitRank sig) : k = 0 := by
  unfold CompactSig at hc
  omega
/-- Passing to the `k`-th cuspidal Levi core reduces split rank to `min(p, q) - k`. -/
theorem splitRank_residualSig (sig : UnitarySig) (k : ℕ)
    (hkp : k ≤ sig.posDim) (hkq : k ≤ sig.negDim) (hk : k ≤ splitRank sig) :
    splitRank (residualSig sig k hkp hkq) = splitRank sig - k := by
  unfold splitRank residualSig at *
  dsimp only [Fin.subNat]
  omega
/-- Passing to the `k`-th cuspidal Levi core reduces total complex rank by `2 * k`. -/
theorem totalDim_residualSig (sig : UnitarySig) (k : ℕ)
    (hkp : k ≤ sig.posDim) (hkq : k ≤ sig.negDim) (hk2 : 2 * k ≤ totalDim sig) :
    totalDim (residualSig sig k hkp hkq) = totalDim sig - 2 * k := by
  unfold totalDim residualSig at *
  dsimp only [Fin.subNat]
  omega
/-- At maximal cuspidal step `k = splitRank sig`, the residual core is compact. -/
theorem compactSig_residualSig_max (sig : UnitarySig) :
    CompactSig (residualSig sig (splitRank sig)
      (splitRank_le_dims sig).1 (splitRank_le_dims sig).2) := by
  unfold CompactSig
  rw [splitRank_residualSig sig (splitRank sig)
    (splitRank_le_dims sig).1 (splitRank_le_dims sig).2 (le_refl _)]
  exact Nat.sub_self (splitRank sig)
/-- Transitivity of iterated cuspidal Levi steps `k₁` followed by `k₂`. -/
theorem residualSig_trans (sig : UnitarySig) (k₁ k₂ : ℕ)
    (hp₁ : k₁ ≤ sig.posDim) (hq₁ : k₁ ≤ sig.negDim)
    (hp₂ : k₂ ≤ (residualSig sig k₁ hp₁ hq₁).posDim)
    (hq₂ : k₂ ≤ (residualSig sig k₁ hp₁ hq₁).negDim)
    (hp₁₂ : k₁ + k₂ ≤ sig.posDim) (hq₁₂ : k₁ + k₂ ≤ sig.negDim) :
    residualSig (residualSig sig k₁ hp₁ hq₁) k₂ hp₂ hq₂ =
      residualSig sig (k₁ + k₂) hp₁₂ hq₁₂ := by
  ext
  · dsimp [residualSig, Fin.subNat]
    omega
  · dsimp [residualSig, Fin.subNat]
    omega
/-- Diagonal signature entry `+1` on the first `p` indices and `-1` on the last `q` indices. -/
def gramSign (K : Type*) [Ring K] (p q : ℕ) (i : Fin (p + q)) : K := if i.1 < p then 1 else -1
/-- Pseudo-unitary Gram matrix `J_{p,q} = diag(I_p, -I_q)` in `M_{p+q}(K)`. -/
def gramMatrix (K : Type*) [CommRing K] (p q : ℕ) : Matrix (Fin (p + q)) (Fin (p + q)) K :=
  Matrix.diagonal (gramSign K p q)
/-- Predicate asserting that `g ∈ M_{p+q}(K)` preserves `J_{p,q}` via `gᵀ J_{p,q} g = J_{p,q}`. -/
def PreservesGram {K : Type*} [CommRing K] (p q : ℕ)
    (g : Matrix (Fin (p + q)) (Fin (p + q)) K) : Prop :=
  g.transpose * gramMatrix K p q * g = gramMatrix K p q
/-- Every diagonal signature entry squares to `1`. -/
@[scoped simp]
theorem gramSign_mul_self (K : Type*) [Ring K] (p q : ℕ) (i : Fin (p + q)) :
    gramSign K p q i * gramSign K p q i = 1 := by
  unfold gramSign
  split_ifs
  · exact mul_one 1
  · norm_num
/-- The Gram matrix `J_{p,q}` is symmetric (`J_{p,q}ᵀ = J_{p,q}`). -/
@[scoped simp]
theorem transpose_gramMatrix (K : Type*) [CommRing K] (p q : ℕ) :
    (gramMatrix K p q).transpose = gramMatrix K p q := Matrix.diagonal_transpose (gramSign K p q)
/-- Involution identity `J_{p,q}^2 = I_{p+q}` in `M_{p+q}(K)`. -/
@[scoped simp]
theorem gramMatrix_mul_self (K : Type*) [CommRing K] (p q : ℕ) :
    gramMatrix K p q * gramMatrix K p q = 1 := by
  unfold gramMatrix
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, gramSign_mul_self]
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
/-- Exact determinant formula `det(J_{p,q}) = (-1)^q`. -/
theorem det_gramMatrix (K : Type*) [CommRing K] (p q : ℕ) :
    (gramMatrix K p q).det = (-1 : K) ^ q := by
  unfold gramMatrix
  rw [Matrix.det_diagonal, Fin.prod_univ_add]
  have hp : (∏ i : Fin p, gramSign K p q (Fin.castAdd q i)) = 1 :=
    Finset.prod_eq_one fun i _ => by simp [gramSign, i.2]
  have hq : (∏ j : Fin q, gramSign K p q (Fin.natAdd p j)) = (-1 : K) ^ q := by
    calc
      (∏ j : Fin q, gramSign K p q (Fin.natAdd p j)) = ∏ _j : Fin q, (-1 : K) :=
        Finset.prod_congr rfl fun j _ => ite_eq_right (by simp)
      _ = (-1 : K) ^ q := by simp
  rw [hp, hq, one_mul]
/-- The Gram matrix `J_{p,q}` has invertible determinant in every commutative ring `K`. -/
theorem isUnit_det_gramMatrix (K : Type*) [CommRing K] (p q : ℕ) :
    IsUnit (gramMatrix K p q).det :=
  det_gramMatrix K p q ▸ IsUnit.pow q isUnit_neg_one
/-- Identity and multiplicative closure of `PreservesGram`. -/
theorem preservesGram_one_and_mul {K : Type*} [CommRing K] {p q : ℕ}
    {g₁ g₂ : Matrix (Fin (p + q)) (Fin (p + q)) K} :
    PreservesGram p q (1 : Matrix (Fin (p + q)) (Fin (p + q)) K) ∧
      (PreservesGram p q g₁ → PreservesGram p q g₂ → PreservesGram p q (g₁ * g₂)) := by
  refine ⟨by simp [PreservesGram], fun h₁ h₂ => ?_⟩
  unfold PreservesGram at *
  rw [Matrix.transpose_mul]
  calc
    g₂.transpose * g₁.transpose * gramMatrix K p q * (g₁ * g₂)
      = g₂.transpose * (g₁.transpose * gramMatrix K p q * g₁) * g₂ := by simp [Matrix.mul_assoc]
    _ = g₂.transpose * gramMatrix K p q * g₂ := by rw [h₁]
    _ = gramMatrix K p q := h₂
/-- Every matrix preserving `J_{p,q}` satisfies `(det g)^2 = 1` and has unit determinant. -/
theorem det_sq_and_isUnit_of_preservesGram {K : Type*} [CommRing K] {p q : ℕ}
    {g : Matrix (Fin (p + q)) (Fin (p + q)) K} (hg : PreservesGram p q g) :
    g.det * g.det = 1 ∧ IsUnit g.det := by
  have hdet := congrArg Matrix.det hg
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_gramMatrix] at hdet
  have hunit : (-1 : K) ^ q * (-1 : K) ^ q = 1 := by
    rw [← mul_pow]
    norm_num
  have hsq : g.det * g.det = 1 := by
    calc
      g.det * g.det = g.det * g.det * ((-1 : K) ^ q * (-1 : K) ^ q) := by rw [hunit, mul_one]
      _ = (g.det * (-1 : K) ^ q * g.det) * (-1 : K) ^ q := by ring
      _ = (-1 : K) ^ q * (-1 : K) ^ q := by rw [hdet]
      _ = 1 := hunit
  exact ⟨hsq, IsUnit.of_mul_eq_one g.det hsq⟩
/-- Positive basis index `r < k ≤ p` embedded into `Fin (p + q)`. -/
def boostPosIdx (p q k : ℕ) (hkp : k ≤ p) (r : Fin k) : Fin (p + q) :=
  ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.le_trans hkp (Nat.le_add_right p q))⟩
/-- Negative basis index `p + r` (`r < k ≤ q`) embedded into `Fin (p + q)`. -/
def boostNegIdx (p q k : ℕ) (hkq : k ≤ q) (r : Fin k) : Fin (p + q) :=
  ⟨p + r.1, Nat.add_lt_add_left (Nat.lt_of_lt_of_le r.2 hkq) p⟩
/-- Elementary `2 × 2` hyperbolic plane block supported on `(boostPosIdx r, boostNegIdx r)`. -/
def planeBlock {K : Type*} [CommRing K] (p q k : ℕ) (hkp : k ≤ p) (hkq : k ≤ q)
    (r : Fin k) (a b : K) : Matrix (Fin (p + q)) (Fin (p + q)) K :=
  Matrix.single (boostPosIdx p q k hkp r) (boostPosIdx p q k hkp r) a +
    Matrix.single (boostNegIdx p q k hkq r) (boostNegIdx p q k hkq r) a +
    Matrix.single (boostPosIdx p q k hkp r) (boostNegIdx p q k hkq r) b +
    Matrix.single (boostNegIdx p q k hkq r) (boostPosIdx p q k hkp r) b
/-- Hyperbolic `k`-plane split-torus matrix `a_k(ch, sh) ∈ M_{p+q}(K)`. -/
def splitBoost {K : Type*} [CommRing K] (p q k : ℕ) (hkp : k ≤ p) (hkq : k ≤ q)
    (ch sh : Fin k → K) : Matrix (Fin (p + q)) (Fin (p + q)) K :=
  1 + ∑ r : Fin k, planeBlock p q k hkp hkq r (ch r - 1) (sh r)
private theorem boostPosIdx_ne_negIdx {p q k : ℕ} (hkp : k ≤ p) (hkq : k ≤ q)
    (r s : Fin k) : boostPosIdx p q k hkp r ≠ boostNegIdx p q k hkq s := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [boostPosIdx, boostNegIdx] at hv
  have hr : r.1 < p := Nat.lt_of_lt_of_le r.2 hkp
  omega
private theorem boostPosIdx_inj {p q k : ℕ} (hkp : k ≤ p) {r s : Fin k}
    (h : boostPosIdx p q k hkp r = boostPosIdx p q k hkp s) : r = s := by
  have hv := congrArg Fin.val h
  dsimp [boostPosIdx] at hv
  exact Fin.ext hv
private theorem boostNegIdx_inj {p q k : ℕ} (hkq : k ≤ q) {r s : Fin k}
    (h : boostNegIdx p q k hkq r = boostNegIdx p q k hkq s) : r = s := by
  have hv := congrArg Fin.val h
  dsimp [boostNegIdx] at hv
  exact Fin.ext (by omega)
/-- Additivity of `planeBlock` in its diagonal and off-diagonal parameters `(a, b)`. -/
theorem planeBlock_add {K : Type*} [CommRing K] (p q k : ℕ) (hkp : k ≤ p) (hkq : k ≤ q)
    (r : Fin k) (a₁ b₁ a₂ b₂ : K) :
    planeBlock p q k hkp hkq r a₁ b₁ + planeBlock p q k hkp hkq r a₂ b₂ =
      planeBlock p q k hkp hkq r (a₁ + a₂) (b₁ + b₂) := by
  ext i j
  simp only [planeBlock, Matrix.add_apply, Matrix.single, Matrix.of_apply]
  split_ifs
  all_goals ring
private theorem planeBlock_mul_of_ne {K : Type*} [CommRing K] {p q k : ℕ}
    (hkp : k ≤ p) (hkq : k ≤ q) {r s : Fin k} (hrs : r ≠ s) (a₁ b₁ a₂ b₂ : K) :
    planeBlock p q k hkp hkq r a₁ b₁ * planeBlock p q k hkp hkq s a₂ b₂ = 0 := by
  have hpp : boostPosIdx p q k hkp r ≠ boostPosIdx p q k hkp s :=
    fun h => hrs (boostPosIdx_inj hkp h)
  have hnn : boostNegIdx p q k hkq r ≠ boostNegIdx p q k hkq s :=
    fun h => hrs (boostNegIdx_inj hkq h)
  have hpn := boostPosIdx_ne_negIdx hkp hkq r s
  have hnp := (boostPosIdx_ne_negIdx hkp hkq s r).symm
  unfold planeBlock
  simp [add_mul, mul_add, hpp, hnn, hpn, hnp]
private theorem planeBlock_mul_same {K : Type*} [CommRing K] {p q k : ℕ}
    (hkp : k ≤ p) (hkq : k ≤ q) (r : Fin k) (a₁ b₁ a₂ b₂ : K) :
    planeBlock p q k hkp hkq r a₁ b₁ * planeBlock p q k hkp hkq r a₂ b₂ =
      planeBlock p q k hkp hkq r (a₁ * a₂ + b₁ * b₂) (a₁ * b₂ + b₁ * a₂) := by
  have hpn := boostPosIdx_ne_negIdx hkp hkq r r
  have hnp := hpn.symm
  unfold planeBlock
  simp only [add_mul, mul_add, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne _ _ _ _ hpn,
    Matrix.single_mul_single_of_ne _ _ _ _ hnp, add_zero, zero_add]
  ext i j
  simp only [Matrix.add_apply, Matrix.single, Matrix.of_apply]
  split_ifs
  all_goals ring
/-- At trivial rapidity `(ch, sh) = (1, 0)`, `splitBoost` reduces to the identity matrix. -/
@[scoped simp]
theorem splitBoost_one_zero {K : Type*} [CommRing K] (p q k : ℕ) (hkp : k ≤ p) (hkq : k ≤ q) :
    splitBoost p q k hkp hkq (fun _ => (1 : K)) (fun _ => (0 : K)) = 1 := by
  unfold splitBoost planeBlock
  simp
/-- Every hyperbolic split-torus matrix `splitBoost` is symmetric (`Aᵀ = A`). -/
theorem transpose_splitBoost {K : Type*} [CommRing K] (p q k : ℕ)
    (hkp : k ≤ p) (hkq : k ≤ q) (ch sh : Fin k → K) :
    (splitBoost p q k hkp hkq ch sh).transpose = splitBoost p q k hkp hkq ch sh := by
  unfold splitBoost planeBlock
  rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Matrix.transpose_add, Matrix.transpose_single]
  abel
/-- Hyperbolic addition law for split-torus boost matrices `splitBoost`. -/
theorem splitBoost_mul {K : Type*} [CommRing K] (p q k : ℕ)
    (hkp : k ≤ p) (hkq : k ≤ q) (ch₁ sh₁ ch₂ sh₂ : Fin k → K) :
    splitBoost p q k hkp hkq ch₁ sh₁ * splitBoost p q k hkp hkq ch₂ sh₂ =
      splitBoost p q k hkp hkq
        (fun r => ch₁ r * ch₂ r + sh₁ r * sh₂ r)
        (fun r => ch₁ r * sh₂ r + sh₁ r * ch₂ r) := by
  unfold splitBoost
  rw [add_mul, one_mul, mul_add, mul_one]
  have hprod :
      (∑ r : Fin k, planeBlock p q k hkp hkq r (ch₁ r - 1) (sh₁ r)) *
      (∑ s : Fin k, planeBlock p q k hkp hkq s (ch₂ s - 1) (sh₂ s)) =
      ∑ r : Fin k, planeBlock p q k hkp hkq r
        ((ch₁ r - 1) * (ch₂ r - 1) + sh₁ r * sh₂ r)
        ((ch₁ r - 1) * sh₂ r + sh₁ r * (ch₂ r - 1)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single r]
    · exact planeBlock_mul_same hkp hkq r (ch₁ r - 1) (sh₁ r) (ch₂ r - 1) (sh₂ r)
    · intro s _ hsr
      exact planeBlock_mul_of_ne hkp hkq hsr.symm (ch₁ r - 1) (sh₁ r) (ch₂ s - 1) (sh₂ s)
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ r))
  rw [hprod]
  have hcomb : ∀ x y z : Matrix (Fin (p + q)) (Fin (p + q)) K,
      1 + x + (y + z) = 1 + (y + x + z) := fun x y z => by abel
  rw [hcomb, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [planeBlock_add, planeBlock_add]
  congr 1
  · ring
  · ring
/-- Whenever `ch_r^2 - sh_r^2 = 1` for all `r : Fin k`, negating `sh` inverts `splitBoost`. -/
theorem splitBoost_mul_inv {K : Type*} [CommRing K] (p q k : ℕ)
    (hkp : k ≤ p) (hkq : k ≤ q) (ch sh : Fin k → K)
    (hunit : ∀ r : Fin k, ch r ^ 2 - sh r ^ 2 = 1) :
    splitBoost p q k hkp hkq ch sh * splitBoost p q k hkp hkq ch (fun r => -sh r) = 1 := by
  rw [splitBoost_mul]
  have hch : (fun r => ch r * ch r + sh r * (-sh r)) = fun _ => (1 : K) :=
    funext fun r => by linear_combination hunit r
  have hsh : (fun r => ch r * (-sh r) + sh r * ch r) = fun _ => (0 : K) :=
    funext fun _ => by ring
  rw [hch, hsh, splitBoost_one_zero]
/-- Whenever `ch_r^2 - sh_r^2 = 1` on every hyperbolic plane, `splitBoost` preserves `J_{p,q}`
and embeds `A_k` into the real pseudo-unitary group `U(p, q)`. -/
theorem preservesGram_splitBoost {K : Type*} [CommRing K] (p q k : ℕ)
    (hkp : k ≤ p) (hkq : k ≤ q) (ch sh : Fin k → K)
    (hunit : ∀ r : Fin k, ch r ^ 2 - sh r ^ 2 = 1) :
    PreservesGram p q (splitBoost p q k hkp hkq ch sh) := by
  unfold PreservesGram
  rw [transpose_splitBoost]
  have hcomm : splitBoost p q k hkp hkq ch sh * gramMatrix K p q =
      gramMatrix K p q * splitBoost p q k hkp hkq ch (fun r => -sh r) := by
    unfold splitBoost gramMatrix
    rw [add_mul, one_mul, mul_add, mul_one, Finset.sum_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    have hpn := boostPosIdx_ne_negIdx hkp hkq r r
    have hnp := hpn.symm
    have hpos : gramSign K p q (boostPosIdx p q k hkp r) = 1 :=
      ite_eq_left (Nat.lt_of_lt_of_le r.2 hkp)
    have hneg : gramSign K p q (boostNegIdx p q k hkq r) = -1 :=
      ite_eq_right (show ¬ p + r.1 < p by omega)
    ext i j
    simp only [planeBlock, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.single, Matrix.of_apply]
    by_cases h1 : boostPosIdx p q k hkp r = i
    · subst h1
      by_cases h2 : boostPosIdx p q k hkp r = j
      · subst h2
        simp [hpos, hnp]
      · by_cases h3 : boostNegIdx p q k hkq r = j
        · subst h3
          simp [hpos, hneg, hpn, hnp]
        · simp [h2, h3]
    · by_cases h4 : boostNegIdx p q k hkq r = i
      · subst h4
        by_cases h2 : boostPosIdx p q k hkp r = j
        · subst h2
          simp [hpos, hneg, hpn, hnp]
        · by_cases h3 : boostNegIdx p q k hkq r = j
          · subst h3
            simp [hneg, hpn]
          · simp [h1, h2, h3]
      · simp [h1, h4]
  rw [hcomm, Matrix.mul_assoc]
  have hinv : splitBoost p q k hkp hkq ch (fun r => -sh r) *
      splitBoost p q k hkp hkq ch sh = 1 := by
    simpa using splitBoost_mul_inv p q k hkp hkq ch (fun r => -sh r)
      (fun r => by simpa using hunit r)
  rw [hinv, Matrix.mul_one]

/-! ### Harish-Chandra discrete series and nondegenerate limits on `U(p - k, q - k)` -/

/-- Compact Cartan Harish-Chandra parameter `(λ, μ) ∈ ℤ^{p_0} × ℤ^{q_0}` on `U(p_0, q_0)`. -/
structure DiscreteCore where
  /-- Positive compact block dimension `p_0`. -/
  posDim : ℕ
  /-- Negative compact block dimension `q_0`. -/
  negDim : ℕ
  /-- Positive compact torus weight tuple `λ ∈ ℤ^{p_0}`. -/
  posWt : Fin posDim → ℤ
  /-- Negative compact torus weight tuple `μ ∈ ℤ^{q_0}`. -/
  negWt : Fin negDim → ℤ
/-- Underlying pseudo-unitary signature `(p_0, q_0)` of a `DiscreteCore`. -/
def coreSig (c : DiscreteCore) : UnitarySig := ⟨c.posDim, c.negDim⟩
/-- Compact Weyl-chamber regularity: strict decrease within `U(p_0) × U(q_0)`. -/
def CompactRegular (c : DiscreteCore) : Prop := StrictAnti c.posWt ∧ StrictAnti c.negWt
/-- Non-orthogonality to all noncompact roots `e_i - f_j` on `U(p_0, q_0)`. -/
def NoncompactRegular (c : DiscreteCore) : Prop :=
  ∀ (i : Fin c.posDim) (j : Fin c.negDim), c.posWt i ≠ c.negWt j
/-- Genuine Harish-Chandra discrete series parameter on `U(p_0, q_0)`. -/
def DiscreteSeriesCore (c : DiscreteCore) : Prop := CompactRegular c ∧ NoncompactRegular c
/-- Nondegenerate limit-of-discrete-series core parameter on `U(p_0, q_0)`. -/
def SingularLimitCore (c : DiscreteCore) : Prop :=
  CompactRegular c ∧ ∃ (i : Fin c.posDim) (j : Fin c.negDim), c.posWt i = c.negWt j
/-- Positive compact Weyl denominator `∏_{i < j} (λ_i - λ_j)`. -/
def posWeylDenom (c : DiscreteCore) : ℤ :=
  ∏ i : Fin c.posDim, ∏ j ∈ Finset.univ.filter (fun j => i < j), (c.posWt i - c.posWt j)
/-- Negative compact Weyl denominator `∏_{i < j} (μ_i - μ_j)`. -/
def negWeylDenom (c : DiscreteCore) : ℤ :=
  ∏ i : Fin c.negDim, ∏ j ∈ Finset.univ.filter (fun j => i < j), (c.negWt i - c.negWt j)
/-- Total compact Weyl denominator `Δ_K(λ, μ) = Δ_{U(p_0)}(λ) · Δ_{U(q_0)}(μ)`. -/
def compactWeylDenom (c : DiscreteCore) : ℤ := posWeylDenom c * negWeylDenom c
/-- Product `∏_{i, j} (λ_i - μ_j)` of pairings against noncompact roots `e_i - f_j`. -/
def noncompactProd (c : DiscreteCore) : ℤ :=
  ∏ i : Fin c.posDim, ∏ j : Fin c.negDim, (c.posWt i - c.negWt j)
private theorem finset_prod_pos_int {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ x ∈ s, 0 < f x) : 0 < ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_pos (hf a (Finset.mem_insert_self a s))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))
/-- Every compact-regular core has strictly positive `posWeylDenom`, `negWeylDenom`, and
`compactWeylDenom`, preventing Hecht-Schmid zero-character collapse. -/
theorem compactWeylDenom_pos {c : DiscreteCore} (hc : CompactRegular c) :
    0 < posWeylDenom c ∧ 0 < negWeylDenom c ∧ 0 < compactWeylDenom c := by
  have hp : 0 < posWeylDenom c := finset_prod_pos_int Finset.univ _ fun i _ =>
    finset_prod_pos_int _ _ fun j hj => sub_pos.mpr (hc.1 (Finset.mem_filter.mp hj).2)
  have hq : 0 < negWeylDenom c := finset_prod_pos_int Finset.univ _ fun i _ =>
    finset_prod_pos_int _ _ fun j hj => sub_pos.mpr (hc.2 (Finset.mem_filter.mp hj).2)
  exact ⟨hp, hq, mul_pos hp hq⟩
/-- Singular coincidence `λ_i = λ_j` (`i < j`) collapses `compactWeylDenom` to zero. -/
theorem compactWeylDenom_eq_zero_pos {c : DiscreteCore} {i j : Fin c.posDim}
    (hij : i < j) (heq : c.posWt i = c.posWt j) : compactWeylDenom c = 0 := by
  unfold compactWeylDenom posWeylDenom
  have hin : (∏ k ∈ Finset.univ.filter (fun k => i < k), (c.posWt i - c.posWt k)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩) (by rw [heq, sub_self])
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hin, zero_mul]
/-- Every discrete-series core satisfies `NoncompactRegular`. -/
theorem noncompactRegular_of_discrete {c : DiscreteCore} (hd : DiscreteSeriesCore c) :
    NoncompactRegular c := hd.2
/-- Nonvanishing of `noncompactProd` characterizes `NoncompactRegular`. -/
theorem noncompactProd_ne_zero_iff (c : DiscreteCore) :
    noncompactProd c ≠ 0 ↔ NoncompactRegular c := by
  unfold noncompactProd NoncompactRegular
  simp [Finset.prod_ne_zero_iff, sub_ne_zero]
/-- On a compact-regular core, singular noncompact roots are pairwise strongly orthogonal. -/
theorem singular_roots_orthog {c : DiscreteCore} (hc : CompactRegular c)
    {i₁ i₂ : Fin c.posDim} {j₁ j₂ : Fin c.negDim}
    (h₁ : c.posWt i₁ = c.negWt j₁) (h₂ : c.posWt i₂ = c.negWt j₂) : i₁ = i₂ ↔ j₁ = j₂ :=
  ⟨fun hi => hc.2.injective (h₁.symm.trans (hi ▸ h₂)),
   fun hj => hc.1.injective ((hj ▸ h₁).trans h₂.symm)⟩
/-- Action of the compact Weyl group `Perm (Fin p_0) × Perm (Fin q_0)` on `DiscreteCore`. -/
def permuteCore (c : DiscreteCore)
    (τp : Equiv.Perm (Fin c.posDim)) (τq : Equiv.Perm (Fin c.negDim)) : DiscreteCore :=
  ⟨c.posDim, c.negDim, c.posWt ∘ τp, c.negWt ∘ τq⟩
/-- Canonical descending Weyl-chamber representative obtained via `Tuple.sortDesc`. -/
def sortCore (c : DiscreteCore) : DiscreteCore :=
  permuteCore c (Tuple.sortDesc c.posWt) (Tuple.sortDesc c.negWt)
/-- Uniqueness of strictly decreasing chamber-sorting permutations in `Perm (Fin n)`. -/
theorem strictAnti_perm_unique {α : Type*} [LinearOrder α] {n : ℕ}
    {f : Fin n → α} {σ₁ σ₂ : Equiv.Perm (Fin n)}
    (h₁ : StrictAnti (f ∘ σ₁)) (h₂ : StrictAnti (f ∘ σ₂)) : σ₁ = σ₂ := by
  have hmono : Monotone (σ₁⁻¹ * σ₂) := fun i j hij => by
    rcases lt_or_eq_of_le hij with hlt | rfl
    · have hval : f (σ₁ ((σ₁⁻¹ * σ₂) j)) < f (σ₁ ((σ₁⁻¹ * σ₂) i)) := by
        simpa [Equiv.Perm.mul_apply] using h₂ hlt
      by_contra hnot
      exact not_lt_of_ge (h₁.antitone (le_of_not_ge hnot)) hval
    · exact le_refl _
  have hone : σ₁⁻¹ * σ₂ = 1 := (Equiv.Perm.monotone_iff (σ₁⁻¹ * σ₂)).mp hmono
  simpa [← mul_assoc] using (congrArg (σ₁ * ·) hone).symm
/-- Whenever `posWt` and `negWt` are injective, `sortCore c` satisfies `CompactRegular`. -/
theorem compactRegular_sortCore {c : DiscreteCore}
    (hp : Function.Injective c.posWt) (hq : Function.Injective c.negWt) :
    CompactRegular (sortCore c) :=
  ⟨(Tuple.antitone_sortDesc c.posWt).strictAnti_of_injective
      (hp.comp (Tuple.sortDesc c.posWt).injective),
    (Tuple.antitone_sortDesc c.negWt).strictAnti_of_injective
      (hq.comp (Tuple.sortDesc c.negWt).injective)⟩
/-- Unique compact-Weyl-chamber sorting on `DiscreteCore`. -/
theorem permuteCore_unique_of_regular {c : DiscreteCore}
    {τp₁ τp₂ : Equiv.Perm (Fin c.posDim)} {τq₁ τq₂ : Equiv.Perm (Fin c.negDim)}
    (h₁ : CompactRegular (permuteCore c τp₁ τq₁))
    (h₂ : CompactRegular (permuteCore c τp₂ τq₂)) : τp₁ = τp₂ ∧ τq₁ = τq₂ :=
  ⟨strictAnti_perm_unique h₁.1 h₂.1, strictAnti_perm_unique h₁.2 h₂.2⟩
/-- Positive compact block infinitesimal character polynomial `∏_i (X - λ_i) ∈ K[X]`. -/
noncomputable def posCorePoly (K : Type*) [CommRing K] (c : DiscreteCore) : Polynomial K :=
  ∏ i : Fin c.posDim, (Polynomial.X - Polynomial.C (c.posWt i : K))
/-- Negative compact block infinitesimal character polynomial `∏_j (X - μ_j) ∈ K[X]`. -/
noncomputable def negCorePoly (K : Type*) [CommRing K] (c : DiscreteCore) : Polynomial K :=
  ∏ j : Fin c.negDim, (Polynomial.X - Polynomial.C (c.negWt j : K))
/-- Total core infinitesimal character polynomial `P_σ(X) = P_σ^+(X) · P_σ^-(X) ∈ K[X]`. -/
noncomputable def coreCharPoly (K : Type*) [CommRing K] (c : DiscreteCore) : Polynomial K :=
  posCorePoly K c * negCorePoly K c
/-- Monicity of `posCorePoly`, `negCorePoly`, and `coreCharPoly`. -/
theorem monic_corePolys (K : Type*) [CommRing K] (c : DiscreteCore) :
    (posCorePoly K c).Monic ∧ (negCorePoly K c).Monic ∧ (coreCharPoly K c).Monic := by
  have hp : (posCorePoly K c).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (c.posWt i : K)
  have hq : (negCorePoly K c).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (c.negWt j : K)
  exact ⟨hp, hq, hp.mul hq⟩
/-- Invariance of `posCorePoly` under `Perm (Fin p_0)`. -/
@[scoped simp]
theorem posCorePoly_permuteCore (K : Type*) [CommRing K] (c : DiscreteCore)
    (τp : Equiv.Perm (Fin c.posDim)) (τq : Equiv.Perm (Fin c.negDim)) :
    posCorePoly K (permuteCore c τp τq) = posCorePoly K c :=
  Equiv.prod_comp τp (fun i => Polynomial.X - Polynomial.C (c.posWt i : K))
/-- Invariance of `negCorePoly` under `Perm (Fin q_0)`. -/
@[scoped simp]
theorem negCorePoly_permuteCore (K : Type*) [CommRing K] (c : DiscreteCore)
    (τp : Equiv.Perm (Fin c.posDim)) (τq : Equiv.Perm (Fin c.negDim)) :
    negCorePoly K (permuteCore c τp τq) = negCorePoly K c :=
  Equiv.prod_comp τq (fun j => Polynomial.X - Polynomial.C (c.negWt j : K))
/-- Invariance of `coreCharPoly` under `Perm (Fin p_0) × Perm (Fin q_0)`. -/
@[scoped simp]
theorem coreCharPoly_permuteCore (K : Type*) [CommRing K] (c : DiscreteCore)
    (τp : Equiv.Perm (Fin c.posDim)) (τq : Equiv.Perm (Fin c.negDim)) :
    coreCharPoly K (permuteCore c τp τq) = coreCharPoly K c := by
  simp [coreCharPoly]
private theorem roots_prod_fin_X_sub_C {K : Type*} [Field K] {n : ℕ} (f : Fin n → K) :
    (∏ i : Fin n, (Polynomial.X - Polynomial.C (f i))).roots = Finset.univ.val.map f := by
  have h1 : (∏ i : Fin n, (Polynomial.X - Polynomial.C (f i))) =
      ((Finset.univ.val.map f).map (fun a => Polynomial.X - Polynomial.C a)).prod := by
    rw [Multiset.map_map]
    rfl
  rw [h1, Polynomial.roots_multiset_prod_X_sub_C]
private theorem exists_perm_of_multiset_map_fin {α : Type*} :
    ∀ {n : ℕ} (f g : Fin n → α), Finset.univ.val.map f = Finset.univ.val.map g →
      ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, g i = f (σ i)
  | 0, _, _, _ => ⟨1, fun i => False.elim (Nat.not_lt_zero i.1 i.2)⟩
  | n + 1, f, g, hfg => by
    have hmem : g 0 ∈ (Finset.univ : Finset (Fin (n + 1))).val.map f :=
      hfg ▸ Multiset.mem_map_of_mem g (Finset.mem_univ (0 : Fin (n + 1)))
    rcases Multiset.mem_map.mp hmem with ⟨k, _, hfk⟩
    let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 k
    let f' : Fin (n + 1) → α := fun i => f (τ i)
    have hf'0 : f' 0 = g 0 := by simpa [f', τ] using hfk
    have hmap_tau : Finset.univ.val.map f' = Finset.univ.val.map f := by
      have hperm : Finset.univ.val.map τ = Finset.univ.val := by simp
      calc
        Finset.univ.val.map f' = (Finset.univ.val.map τ).map f := by
          rw [Multiset.map_map]
          rfl
        _ = Finset.univ.val.map f := by rw [hperm]
    have huniv_succ : (Finset.univ : Finset (Fin (n + 1))).val =
        0 ::ₘ (Finset.univ : Finset (Fin n)).val.map Fin.succ := by simp [Fin.univ_succ]
    have htail : (Finset.univ : Finset (Fin n)).val.map (fun j => f' j.succ) =
        (Finset.univ : Finset (Fin n)).val.map (fun j => g j.succ) := by
      have hboth : Finset.univ.val.map f' = Finset.univ.val.map g := by rw [hmap_tau, hfg]
      rw [huniv_succ, Multiset.map_cons, Multiset.map_cons, hf'0,
        Multiset.cons_inj_right, Multiset.map_map, Multiset.map_map] at hboth
      exact hboth
    rcases exists_perm_of_multiset_map_fin (fun j => f' j.succ) (fun j => g j.succ) htail with
      ⟨σ₀, hσ₀⟩
    refine ⟨Equiv.Perm.decomposeFin.symm (k, σ₀), fun i => Fin.cases ?_ (fun j => ?_) i⟩
    · simpa using hfk.symm
    · simpa using hσ₀ j
private theorem strictAnti_eq_of_prod_X_sub_C {K : Type*} [Field K] [CharZero K]
    {n : ℕ} {f g : Fin n → ℤ} (hf : StrictAnti f) (hg : StrictAnti g)
    (hpoly : (∏ i : Fin n, (Polynomial.X - Polynomial.C (f i : K))) =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (g i : K))) : f = g := by
  have hroots := congrArg Polynomial.roots hpoly
  rw [roots_prod_fin_X_sub_C, roots_prod_fin_X_sub_C] at hroots
  rcases exists_perm_of_multiset_map_fin (fun i => (f i : K)) (fun i => (g i : K)) hroots with
    ⟨σ, hσ⟩
  have hfg : g = f ∘ σ := funext fun i => Int.cast_injective (hσ i)
  have h1 : (1 : Equiv.Perm (Fin n)) = σ := strictAnti_perm_unique (σ₁ := 1) hf (hfg ▸ hg)
  rw [hfg, ← h1]
  rfl
/-- Two compact-regular cores over a field of characteristic zero with matching positive and
negative compact block polynomials are identical (`c₁ = c₂`). -/
theorem core_eq_of_block_polys (K : Type*) [Field K] [CharZero K]
    {c₁ c₂ : DiscreteCore} (h₁ : CompactRegular c₁) (h₂ : CompactRegular c₂)
    (hp : posCorePoly K c₁ = posCorePoly K c₂)
    (hq : negCorePoly K c₁ = negCorePoly K c₂) : c₁ = c₂ := by
  have hp_card : c₁.posDim = c₂.posDim := by
    have hr := congrArg (fun P => Multiset.card P.roots) hp
    unfold posCorePoly at hr
    rw [roots_prod_fin_X_sub_C, roots_prod_fin_X_sub_C, Multiset.card_map, Multiset.card_map,
      Finset.card_val, Finset.card_val, Finset.card_fin, Finset.card_fin] at hr
    exact hr
  have hq_card : c₁.negDim = c₂.negDim := by
    have hr := congrArg (fun P => Multiset.card P.roots) hq
    unfold negCorePoly at hr
    rw [roots_prod_fin_X_sub_C, roots_prod_fin_X_sub_C, Multiset.card_map, Multiset.card_map,
      Finset.card_val, Finset.card_val, Finset.card_fin, Finset.card_fin] at hr
    exact hr
  rcases c₁ with ⟨p₁, q₁, w₁, v₁⟩
  rcases c₂ with ⟨p₂, q₂, w₂, v₂⟩
  dsimp at hp_card hq_card
  subst hp_card
  subst hq_card
  have hw : w₁ = w₂ := strictAnti_eq_of_prod_X_sub_C h₁.1 h₂.1 hp
  have hv : v₁ = v₂ := strictAnti_eq_of_prod_X_sub_C h₁.2 h₂.2 hq
  subst hw
  subst hv
  rfl
/-- Shifted dominant highest weight `Λ_i = λ_i + i` for Weyl modules of `U(p_0)`. -/
def weylHighestWt (c : DiscreteCore) (i : Fin c.posDim) : ℤ := c.posWt i + (i.1 : ℤ)
/-- In the compact case `q_0 = 0`, `DiscreteSeriesCore` collapses to `StrictAnti c.posWt`. -/
theorem compact_discreteSeries_iff {c : DiscreteCore} (hq : c.negDim = 0) :
    DiscreteSeriesCore c ↔ StrictAnti c.posWt := by
  unfold DiscreteSeriesCore CompactRegular NoncompactRegular
  refine ⟨fun h => h.1.1, fun hp => ⟨⟨hp, fun i _ _ => ?_⟩, fun _ j => ?_⟩⟩
  · have hi := i.2
    omega
  · have hj := j.2
    omega
/-- Exact `ρ`-shift equivalence between `StrictAnti c.posWt` and `Antitone (weylHighestWt c)`. -/
theorem strictAnti_iff_antitone_weylHighestWt (c : DiscreteCore) :
    StrictAnti c.posWt ↔ Antitone (weylHighestWt c) := by
  unfold weylHighestWt
  constructor
  · intro hsa i j hij
    have hstep : ∀ d : ℕ, ∀ a b : Fin c.posDim, a.1 + d = b.1 →
        c.posWt b + (b.1 : ℤ) ≤ c.posWt a + (a.1 : ℤ) := by
      intro d
      induction d with
      | zero =>
        intro a b hab
        obtain rfl : a = b := Fin.ext (by omega)
        exact le_refl _
      | succ d ih =>
        intro a b hab
        let mid : Fin c.posDim := ⟨a.1 + d, by omega⟩
        have hmid : mid.1 = a.1 + d := rfl
        have hlt : c.posWt b < c.posWt mid := hsa (show a.1 + d < b.1 by omega)
        exact le_trans (by omega) (ih a mid hmid.symm)
    have hle : i.1 ≤ j.1 := hij
    exact hstep (j.1 - i.1) i j (by omega)
  · intro hant i j hij
    have hle : c.posWt j + (j.1 : ℤ) ≤ c.posWt i + (i.1 : ℤ) := hant (le_of_lt hij)
    have hlt : i.1 < j.1 := hij
    omega

/-! ### Hyperoctahedral Weyl group `(ℤˣ)^k ⋊ Perm (Fin k)` and split polynomials -/

/-- Element `(π, ε)` of the signed hyperoctahedral Weyl group `(ℤˣ)^k ⋊ Perm (Fin k)`. -/
@[scoped ext]
structure SignedPerm (k : ℕ) where
  /-- Coordinate permutation `π ∈ Perm (Fin k)`. -/
  perm : Equiv.Perm (Fin k)
  /-- Coordinate sign vector `ε : Fin k → ℤˣ` with entries in `{±1}`. -/
  signs : Fin k → ℤˣ
/-- Identity element of `SignedPerm k`. -/
def signedPermId (k : ℕ) : SignedPerm k := ⟨1, fun _ => 1⟩
/-- Semidirect-product composition in `SignedPerm k` tailored to left action on `(m, ν)`. -/
def signedPermComp {k : ℕ} (w₂ w₁ : SignedPerm k) : SignedPerm k :=
  ⟨w₁.perm * w₂.perm, fun j => w₂.signs j * w₁.signs (w₂.perm j)⟩
/-- Inverse element in `SignedPerm k`. -/
def signedPermInv {k : ℕ} (w : SignedPerm k) : SignedPerm k :=
  ⟨w.perm⁻¹, fun j => (w.signs (w.perm⁻¹ j))⁻¹⟩
/-- Simultaneous hyperoctahedral Weyl action on discrete torus characters `m : Fin k → ℤ`. -/
def actTorus {k : ℕ} (w : SignedPerm k) (m : Fin k → ℤ) (j : Fin k) : ℤ :=
  (w.signs j : ℤ) * m (w.perm j)
/-- Simultaneous hyperoctahedral Weyl action on imaginary-axis parameters `ν : Fin k → K`. -/
def actImag {K : Type*} [Ring K] {k : ℕ} (w : SignedPerm k) (ν : Fin k → K) (j : Fin k) : K :=
  ((w.signs j : ℤ) : K) * ν (w.perm j)
/-- Hyperoctahedral Weyl-orbit equivalence of `(m₁, ν₁)` and `(m₂, ν₂)`. -/
def WeylOrbitPair {K : Type*} [Ring K] {k : ℕ}
    (m₁ : Fin k → ℤ) (ν₁ : Fin k → K) (m₂ : Fin k → ℤ) (ν₂ : Fin k → K) : Prop :=
  ∃ w : SignedPerm k, actTorus w m₁ = m₂ ∧ actImag w ν₁ = ν₂
/-- Left identity law for `signedPermId`. -/
@[scoped simp]
theorem signedPermComp_id_left {k : ℕ} (w : SignedPerm k) :
    signedPermComp (signedPermId k) w = w :=
  SignedPerm.ext (by simp [signedPermComp, signedPermId])
    (funext fun j => by simp [signedPermComp, signedPermId])
/-- Associativity of `signedPermComp`. -/
theorem signedPermComp_assoc {k : ℕ} (w₃ w₂ w₁ : SignedPerm k) :
    signedPermComp (signedPermComp w₃ w₂) w₁ = signedPermComp w₃ (signedPermComp w₂ w₁) :=
  SignedPerm.ext (by simp [signedPermComp, mul_assoc])
    (funext fun j => by simp [signedPermComp, mul_assoc])
/-- Left inverse law in `SignedPerm k`. -/
@[scoped simp]
theorem signedPermComp_inv_left {k : ℕ} (w : SignedPerm k) :
    signedPermComp (signedPermInv w) w = signedPermId k :=
  SignedPerm.ext (by simp [signedPermComp, signedPermInv, signedPermId])
    (funext fun j => by simp [signedPermComp, signedPermInv, signedPermId])
/-- Identity action of `signedPermId` on `m : Fin k → ℤ`. -/
@[scoped simp]
theorem actTorus_id {k : ℕ} (m : Fin k → ℤ) : actTorus (signedPermId k) m = m :=
  funext fun j => by simp [actTorus, signedPermId]
/-- Composition law for `actTorus`. -/
theorem actTorus_comp {k : ℕ} (w₂ w₁ : SignedPerm k) (m : Fin k → ℤ) :
    actTorus (signedPermComp w₂ w₁) m = actTorus w₂ (actTorus w₁ m) := by
  funext j
  simp only [actTorus, signedPermComp, Units.val_mul, Equiv.Perm.mul_apply]
  ring
/-- Identity action of `signedPermId` on `ν : Fin k → K`. -/
@[scoped simp]
theorem actImag_id {K : Type*} [Ring K] {k : ℕ} (ν : Fin k → K) :
    actImag (signedPermId k) ν = ν := funext fun j => by simp [actImag, signedPermId]
/-- Composition law for `actImag`. -/
theorem actImag_comp {K : Type*} [CommRing K] {k : ℕ} (w₂ w₁ : SignedPerm k) (ν : Fin k → K) :
    actImag (signedPermComp w₂ w₁) ν = actImag w₂ (actImag w₁ ν) := by
  funext j
  simp only [actImag, signedPermComp, Units.val_mul, Int.cast_mul, Equiv.Perm.mul_apply]
  ring
/-- Equivalence-relation laws (reflexivity, symmetry, transitivity) for `WeylOrbitPair`. -/
theorem weylOrbitPair_equiv {K : Type*} [CommRing K] {k : ℕ}
    (m₁ m₂ m₃ : Fin k → ℤ) (ν₁ ν₂ ν₃ : Fin k → K) :
    WeylOrbitPair m₁ ν₁ m₁ ν₁ ∧
      (WeylOrbitPair m₁ ν₁ m₂ ν₂ → WeylOrbitPair m₂ ν₂ m₁ ν₁) ∧
      (WeylOrbitPair m₁ ν₁ m₂ ν₂ → WeylOrbitPair m₂ ν₂ m₃ ν₃ → WeylOrbitPair m₁ ν₁ m₃ ν₃) := by
  refine ⟨⟨signedPermId k, actTorus_id m₁, actImag_id ν₁⟩, ?_, ?_⟩
  · rintro ⟨w, hm, hν⟩
    refine ⟨signedPermInv w, ?_, ?_⟩
    · rw [← hm, ← actTorus_comp, signedPermComp_inv_left, actTorus_id]
    · rw [← hν, ← actImag_comp, signedPermComp_inv_left, actImag_id]
  · rintro ⟨w₁, hm₁, hν₁⟩ ⟨w₂, hm₂, hν₂⟩
    refine ⟨signedPermComp w₂ w₁, ?_, ?_⟩
    · rw [actTorus_comp, hm₁, hm₂]
    · rw [actImag_comp, hν₁, hν₂]
/-- Quadratic split-plane factor `(X - u)(X + u) = X^2 - u^2 ∈ K[X]`. -/
noncomputable def splitFactor {K : Type*} [CommRing K] (u : K) : Polynomial K :=
  (Polynomial.X - Polynomial.C u) * (Polynomial.X + Polynomial.C u)
/-- Scale-coupled split infinitesimal character polynomial `∏_{j < k} splitFactor (m_j + s ν_j)`. -/
noncomputable def splitScalePoly {K : Type*} [CommRing K] {k : ℕ}
    (s : K) (m : Fin k → ℤ) (ν : Fin k → K) : Polynomial K :=
  ∏ j : Fin k, splitFactor ((m j : K) + s * ν j)
/-- Canonical split infinitesimal character polynomial `P_{split}(m, ν, X)` at `s = 1`. -/
noncomputable def splitCharPoly {K : Type*} [CommRing K] {k : ℕ}
    (m : Fin k → ℤ) (ν : Fin k → K) : Polynomial K := splitScalePoly 1 m ν
/-- Sign invariance `splitFactor (-u) = splitFactor u` in `K[X]`. -/
@[scoped simp]
theorem splitFactor_neg {K : Type*} [CommRing K] (u : K) : splitFactor (-u) = splitFactor u := by
  unfold splitFactor
  rw [Polynomial.C_neg, sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]
/-- Identification of `splitFactor u` with `expand K 2 (X - C (u^2))`. -/
theorem splitFactor_eq_expand {K : Type*} [CommRing K] (u : K) :
    splitFactor u = Polynomial.expand K 2 (Polynomial.X - Polynomial.C (u ^ 2)) := by
  unfold splitFactor
  rw [map_sub, Polynomial.expand_X, Polynomial.expand_C, Polynomial.C_pow]
  ring
/-- Monicity of `splitScalePoly`. -/
theorem monic_splitScalePoly {K : Type*} [CommRing K] {k : ℕ}
    (s : K) (m : Fin k → ℤ) (ν : Fin k → K) : (splitScalePoly s m ν).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ =>
    (Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_add_C _)
/-- Invariance of `splitScalePoly` under the simultaneous hyperoctahedral Weyl action. -/
@[scoped simp]
theorem splitScalePoly_act {K : Type*} [CommRing K] {k : ℕ}
    (s : K) (w : SignedPerm k) (m : Fin k → ℤ) (ν : Fin k → K) :
    splitScalePoly s (actTorus w m) (actImag w ν) = splitScalePoly s m ν := by
  unfold splitScalePoly
  have hcongr : (∏ j : Fin k, splitFactor (((actTorus w m j : ℤ) : K) + s * actImag w ν j)) =
      ∏ j : Fin k, splitFactor ((m (w.perm j) : K) + s * ν (w.perm j)) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    unfold actTorus actImag
    rcases Int.units_eq_one_or (w.signs j) with hpos | hneg
    · simp [hpos]
    · have heq : ((((-1 : ℤˣ) : ℤ) * m (w.perm j) : ℤ) : K) +
          s * ((((-1 : ℤˣ) : ℤ) : K) * ν (w.perm j)) =
          -((m (w.perm j) : K) + s * ν (w.perm j)) := by
        push_cast
        ring
      rw [hneg, heq, splitFactor_neg]
  rw [hcongr]
  exact Equiv.prod_comp w.perm (fun j => splitFactor ((m j : K) + s * ν j))
/-- Invariance of `splitCharPoly` under the hyperoctahedral Weyl action. -/
@[scoped simp]
theorem splitCharPoly_act {K : Type*} [CommRing K] {k : ℕ}
    (w : SignedPerm k) (m : Fin k → ℤ) (ν : Fin k → K) :
    splitCharPoly (actTorus w m) (actImag w ν) = splitCharPoly m ν := splitScalePoly_act 1 w m ν
/-- Exact polynomial characterization of hyperoctahedral Weyl-orbit equivalence over any field
of characteristic zero via `expand` injectivity, root-multiset extraction, and pigeonhole. -/
theorem weylOrbitPair_iff_splitScalePoly_eq {K : Type*} [Field K] [CharZero K] {k : ℕ}
    (m₁ : Fin k → ℤ) (ν₁ : Fin k → K) (m₂ : Fin k → ℤ) (ν₂ : Fin k → K) :
    WeylOrbitPair m₁ ν₁ m₂ ν₂ ↔ ∀ s : K, splitScalePoly s m₁ ν₁ = splitScalePoly s m₂ ν₂ := by
  constructor
  · rintro ⟨w, rfl, rfl⟩ s
    exact (splitScalePoly_act s w m₁ ν₁).symm
  · intro hpoly
    have hpoint : ∀ s : K, ∃ w : SignedPerm k,
        ∀ j : Fin k, (m₂ j : K) + s * ν₂ j =
          ((w.signs j : ℤ) : K) * ((m₁ (w.perm j) : K) + s * ν₁ (w.perm j)) := by
      intro s
      have hs := hpoly s
      unfold splitScalePoly at hs
      simp only [splitFactor_eq_expand, ← map_prod] at hs
      have hroots := congrArg Polynomial.roots (Polynomial.expand_injective (by positivity) hs)
      rw [roots_prod_fin_X_sub_C, roots_prod_fin_X_sub_C] at hroots
      rcases exists_perm_of_multiset_map_fin
          (fun j => ((m₁ j : K) + s * ν₁ j) ^ 2)
          (fun j => ((m₂ j : K) + s * ν₂ j) ^ 2) hroots with ⟨π, hπ⟩
      classical
      let ε : Fin k → ℤˣ := fun j =>
        if (m₂ j : K) + s * ν₂ j = (m₁ (π j) : K) + s * ν₁ (π j) then 1 else -1
      refine ⟨⟨π, ε⟩, fun j => ?_⟩
      by_cases heq : (m₂ j : K) + s * ν₂ j = (m₁ (π j) : K) + s * ν₁ (π j)
      · dsimp [ε]
        rw [ite_eq_left heq]
        simp [heq]
      · have hneg := (sq_eq_sq_iff_eq_or_eq_neg.mp (hπ j)).resolve_left heq
        dsimp [ε]
        rw [ite_eq_right heq]
        push_cast
        linear_combination hneg
    choose wf hwf using hpoint
    rcases Finite.exists_ne_map_eq_of_infinite
        (fun n : ℕ => ((wf (n : K)).perm, (wf (n : K)).signs)) with ⟨n₁, n₂, hne, hpair⟩
    have hw_eq : wf (n₁ : K) = wf (n₂ : K) :=
      SignedPerm.ext (congrArg Prod.fst hpair) (congrArg Prod.snd hpair)
    let w : SignedPerm k := wf (n₁ : K)
    have hs1 := hwf (n₁ : K)
    have hs2 : ∀ j : Fin k, (m₂ j : K) + (n₂ : K) * ν₂ j =
        ((w.signs j : ℤ) : K) * ((m₁ (w.perm j) : K) + (n₂ : K) * ν₁ (w.perm j)) :=
      fun j => by simpa [w, hw_eq] using hwf (n₂ : K) j
    have hsub_ne : (n₁ : K) - (n₂ : K) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hne)
    have hν : actImag w ν₁ = ν₂ := funext fun j => by
      unfold actImag
      have hdiff : ((n₁ : K) - (n₂ : K)) * (((w.signs j : ℤ) : K) * ν₁ (w.perm j) - ν₂ j) = 0 := by
        linear_combination (hs2 j) - (hs1 j)
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hsub_ne)
    have hm : actTorus w m₁ = m₂ := funext fun j => Int.cast_injective (α := K) <| by
      unfold actTorus
      push_cast
      have hνj : ((w.signs j : ℤ) : K) * ν₁ (w.perm j) = ν₂ j := congrFun hν j
      linear_combination -(hs1 j) - (n₁ : K) * hνj
    exact ⟨w, hm, hν⟩

/-! ### Unitary cuspidal parabolic induction and Knapp-Zuckerman uniqueness -/

/-- Inducing cuspidal parameter `(k, σ, m, ν)` for unitary parabolic induction. -/
structure CuspidalTriple (K : Type*) where
  /-- Cuspidal parabolic split step `k`. -/
  step : ℕ
  /-- Discrete or limit-of-discrete-series core `σ` on `U(p_0, q_0)`. -/
  core : DiscreteCore
  /-- Discrete circle character tuple `m ∈ ℤ^k` on `(U(1))^k ⊂ (GL_1(ℂ))^k`. -/
  torusChar : Fin step → ℤ
  /-- Imaginary-axis continuous exponent tuple `ν ∈ K^k` on `(ℝ_{>0})^k`. -/
  imagExp : Fin step → K
/-- Ambient pseudo-unitary signature `(p_0 + k, q_0 + k)` of a `CuspidalTriple`. -/
def ambientSig {K : Type*} (t : CuspidalTriple K) : UnitarySig :=
  ⟨t.core.posDim + t.step, t.core.negDim + t.step⟩
/-- Predicate asserting that `t` induces to the ambient group `U(p, q)` of signature `sig`. -/
def MatchesAmbient {K : Type*} (sig : UnitarySig) (t : CuspidalTriple K) : Prop :=
  ambientSig t = sig
/-- Normalized cuspidal inducing condition requiring a compact-regular core `σ`. -/
def NormalizedTriple {K : Type*} (t : CuspidalTriple K) : Prop := CompactRegular t.core
/-- Strict discrete-series cuspidal core condition (`DiscreteSeriesCore t.core`). -/
def DiscreteTriple {K : Type*} (t : CuspidalTriple K) : Prop := DiscreteSeriesCore t.core
/-- Scale-coupled combined infinitesimal character polynomial `P_{split} · P_σ ∈ K[X]`. -/
noncomputable def indScalePoly {K : Type*} [CommRing K]
    (s : K) (t : CuspidalTriple K) : Polynomial K :=
  splitScalePoly s t.torusChar t.imagExp * coreCharPoly K t.core
/-- Canonical combined infinitesimal character polynomial `P_{Ind}(t, X)` at `s = 1`. -/
noncomputable def indCharPoly {K : Type*} [CommRing K] (t : CuspidalTriple K) : Polynomial K :=
  indScalePoly 1 t
/-- Multiplicative factorization `P_{Ind}(X) = P_{split}(m, ν, X) · P_σ(X)` in `K[X]`. -/
@[scoped simp]
theorem indCharPoly_eq_mul {K : Type*} [CommRing K] (t : CuspidalTriple K) :
    indCharPoly t = splitCharPoly t.torusChar t.imagExp * coreCharPoly K t.core := rfl
/-- Action of `w ∈ SignedPerm t.step` on a `CuspidalTriple` preserving `step` and `core`. -/
def actCuspidal {K : Type*} [Ring K]
    (t : CuspidalTriple K) (w : SignedPerm t.step) : CuspidalTriple K :=
  ⟨t.step, t.core, actTorus w t.torusChar, actImag w t.imagExp⟩
/-- Weyl conjugation preserves `ambientSig` and `NormalizedTriple`. -/
theorem actCuspidal_ambient_and_norm {K : Type*} [Ring K]
    {t : CuspidalTriple K} (ht : NormalizedTriple t) (w : SignedPerm t.step) :
    ambientSig (actCuspidal t w) = ambientSig t ∧ NormalizedTriple (actCuspidal t w) := ⟨rfl, ht⟩
/-- Every `DiscreteTriple` is automatically a `NormalizedTriple`. -/
theorem normalizedTriple_of_discrete {K : Type*} {t : CuspidalTriple K}
    (hd : DiscreteTriple t) : NormalizedTriple t := hd.1
/-- Invariance of `indScalePoly` under the hyperoctahedral Weyl action `actCuspidal`. -/
@[scoped simp]
theorem indScalePoly_actCuspidal {K : Type*} [CommRing K]
    (s : K) (t : CuspidalTriple K) (w : SignedPerm t.step) :
    indScalePoly s (actCuspidal t w) = indScalePoly s t := by
  simp [indScalePoly, actCuspidal]
/-- Invariance of `indCharPoly` under the hyperoctahedral Weyl action `actCuspidal`. -/
@[scoped simp]
theorem indCharPoly_actCuspidal {K : Type*} [CommRing K]
    (t : CuspidalTriple K) (w : SignedPerm t.step) :
    indCharPoly (actCuspidal t w) = indCharPoly t := indScalePoly_actCuspidal 1 t w
/-- Every cuspidal triple matching ambient signature `sig` satisfies `step ≤ splitRank sig`. -/
theorem step_le_splitRank_of_matches {K : Type*} {sig : UnitarySig} {t : CuspidalTriple K}
    (hm : MatchesAmbient sig t) : t.step ≤ splitRank sig := by
  have hp : t.core.posDim + t.step = sig.posDim := congrArg UnitarySig.posDim hm
  have hq : t.core.negDim + t.step = sig.negDim := congrArg UnitarySig.negDim hm
  rw [le_splitRank_iff]
  omega
/-- When `MatchesAmbient sig t` holds, `coreSig t.core` coincides with `residualSig sig t.step`. -/
theorem coreSig_eq_residualSig {K : Type*} {sig : UnitarySig} {t : CuspidalTriple K}
    (hm : MatchesAmbient sig t) (hkp : t.step ≤ sig.posDim) (hkq : t.step ≤ sig.negDim) :
    coreSig t.core = residualSig sig t.step hkp hkq := by
  have hp : t.core.posDim + t.step = sig.posDim := congrArg UnitarySig.posDim hm
  have hq : t.core.negDim + t.step = sig.negDim := congrArg UnitarySig.negDim hm
  ext
  · dsimp [coreSig, residualSig, Fin.subNat]
    omega
  · dsimp [coreSig, residualSig, Fin.subNat]
    omega
/-- Reindexing of discrete torus characters across an equality `hk : k₁ = k₂`. -/
def castTorus {k₁ k₂ : ℕ} (hk : k₁ = k₂) (m : Fin k₁ → ℤ) (j : Fin k₂) : ℤ := m (j.cast hk.symm)
/-- Reindexing of imaginary-axis exponents across an equality `hk : k₁ = k₂`. -/
def castImag {K : Type*} {k₁ k₂ : ℕ} (hk : k₁ = k₂) (ν : Fin k₁ → K) (j : Fin k₂) : K :=
  ν (j.cast hk.symm)
/-- Identity reindexing properties for `castTorus` and `castImag`. -/
@[scoped simp]
theorem castTorus_rfl_and_castImag_rfl {K : Type*} {k : ℕ} (m : Fin k → ℤ) (ν : Fin k → K) :
    castTorus rfl m = m ∧ castImag rfl ν = ν := ⟨rfl, rfl⟩
/-- Cuspidal Weyl equivalence of two inducing triples `t₁, t₂`. -/
def CuspidalWeylEquiv {K : Type*} [Ring K] (t₁ t₂ : CuspidalTriple K) : Prop :=
  ∃ hk : t₁.step = t₂.step, t₁.core = t₂.core ∧
    WeylOrbitPair (castTorus hk t₁.torusChar) (castImag hk t₁.imagExp) t₂.torusChar t₂.imagExp
/-- Spectral intertwining / constituent-overlap relation between two cuspidal inducing triples. -/
def TemperedIntertwines {K : Type*} [CommRing K] (t₁ t₂ : CuspidalTriple K) : Prop :=
  ambientSig t₁ = ambientSig t₂ ∧ posCorePoly K t₁.core = posCorePoly K t₂.core ∧
    negCorePoly K t₁.core = negCorePoly K t₂.core ∧ ∀ s : K, indScalePoly s t₁ = indScalePoly s t₂
/-- Every Weyl conjugate `actCuspidal t w` is `CuspidalWeylEquiv` to `t`. -/
theorem cuspidalWeylEquiv_act {K : Type*} [Ring K]
    (t : CuspidalTriple K) (w : SignedPerm t.step) :
    CuspidalWeylEquiv t (actCuspidal t w) := ⟨rfl, rfl, w, rfl, rfl⟩
/-- **Knapp-Zuckerman Disjointness and Uniqueness Theorem (Ann. of Math. 116 (1982), Thm. 14.2,
Knapp 1986, Thm. 14.93)**: over any field `K` of characteristic zero, two normalized cuspidal
inducing triples `t₁, t₂` intertwine iff `k₁ = k₂`, `σ₁ = σ₂`, and `(m₁, ν₁)` is Weyl-conjugate to
`(m₂, ν₂)`. -/
theorem knapp_zuckerman_uniqueness {K : Type*} [Field K] [CharZero K]
    {t₁ t₂ : CuspidalTriple K} (hn₁ : NormalizedTriple t₁) (hn₂ : NormalizedTriple t₂) :
    TemperedIntertwines t₁ t₂ ↔ CuspidalWeylEquiv t₁ t₂ := by
  constructor
  · rintro ⟨hamb, hpos, hneg, hind⟩
    have hcore : t₁.core = t₂.core := core_eq_of_block_polys K hn₁ hn₂ hpos hneg
    have hstep : t₁.step = t₂.step := by
      have hp : t₁.core.posDim + t₁.step = t₂.core.posDim + t₂.step :=
        congrArg UnitarySig.posDim hamb
      rw [hcore] at hp
      omega
    rcases t₁ with ⟨k₁, c₁, m₁, ν₁⟩
    rcases t₂ with ⟨k₂, c₂, m₂, ν₂⟩
    dsimp at hcore hstep
    subst hstep
    subst hcore
    refine ⟨rfl, rfl, (weylOrbitPair_iff_splitScalePoly_eq m₁ ν₁ m₂ ν₂).mpr fun s => ?_⟩
    exact mul_right_cancel₀ (monic_corePolys K c₁).2.2.ne_zero (hind s)
  · rintro ⟨hk, hcore, horb⟩
    rcases t₁ with ⟨k₁, c₁, m₁, ν₁⟩
    rcases t₂ with ⟨k₂, c₂, m₂, ν₂⟩
    dsimp at hk hcore horb
    subst hk
    subst hcore
    have hsplit := (weylOrbitPair_iff_splitScalePoly_eq m₁ ν₁ m₂ ν₂).mp horb
    refine ⟨rfl, rfl, rfl, fun s => ?_⟩
    unfold indScalePoly
    dsimp only
    rw [hsplit s]
/-- Cuspidal inducing triples with distinct split Levi steps `k₁ ≠ k₂` are strictly disjoint. -/
theorem disjoint_of_step_ne {K : Type*} [Field K] [CharZero K]
    {t₁ t₂ : CuspidalTriple K} (hn₁ : NormalizedTriple t₁) (hn₂ : NormalizedTriple t₂)
    (hne : t₁.step ≠ t₂.step) : ¬ TemperedIntertwines t₁ t₂ :=
  fun hint => hne ((knapp_zuckerman_uniqueness hn₁ hn₂).mp hint).1

/-! ### Langlands dominance, tempered growth bound, and exhaustive reduction -/

/-- Admissible Langlands parameter `(k, σ, m, ξ, ν)`. -/
structure LanglandsTriple (K : Type*) where
  /-- Standard parabolic split step `k`. -/
  step : ℕ
  /-- Tempered core parameter `σ` on `U(p_0, q_0)`. -/
  core : DiscreteCore
  /-- Discrete circle character tuple `m ∈ ℤ^k`. -/
  torusChar : Fin step → ℤ
  /-- Real continuous split-torus exponent vector `ξ ∈ K^k`. -/
  realExp : Fin step → K
  /-- Imaginary-axis continuous split-torus parameter `ν ∈ K^k`. -/
  imagExp : Fin step → K
/-- Ambient signature `(p_0 + k, q_0 + k)` of a `LanglandsTriple`. -/
def langlandsSig {K : Type*} (L : LanglandsTriple K) : UnitarySig :=
  ⟨L.core.posDim + L.step, L.core.negDim + L.step⟩
/-- Langlands Weyl-chamber dominance: compact-regular core and `ξ_0 ≥ ... ≥ ξ_{k-1} ≥ 0`. -/
def LanglandsDominant {K : Type*} [Preorder K] [Zero K] (L : LanglandsTriple K) : Prop :=
  CompactRegular L.core ∧ Antitone L.realExp ∧ ∀ j : Fin L.step, 0 ≤ L.realExp j
/-- Asymptotic matrix-coefficient logarithmic growth shift `⟨ξ, ray⟩ = ∑_j ξ_j · ray_j`. -/
def growthShift {K : Type*} [Semiring K] (L : LanglandsTriple K) (ray : Fin L.step → K) : K :=
  ∑ j : Fin L.step, L.realExp j * ray j
/-- Harish-Chandra's tempered matrix-coefficient `L^{2+ε}`-growth bound `growthShift L ray ≤ 0`. -/
def TemperedGrowth {K : Type*} [Semiring K] [Preorder K] (L : LanglandsTriple K) : Prop :=
  ∀ ray : Fin L.step → K, (∀ j : Fin L.step, 0 ≤ ray j) → growthShift L ray ≤ 0
/-- Projection from a Langlands parameter `L` onto its unitary cuspidal triple `(k, σ, m, ν)`. -/
def reduceTempered {K : Type*} (L : LanglandsTriple K) : CuspidalTriple K :=
  ⟨L.step, L.core, L.torusChar, L.imagExp⟩
/-- Scale-coupled infinitesimal character polynomial of a `LanglandsTriple`. -/
noncomputable def langScalePoly {K : Type*} [CommRing K]
    (s : K) (L : LanglandsTriple K) : Polynomial K :=
  (∏ j : Fin L.step, splitFactor ((L.torusChar j : K) + L.realExp j + s * L.imagExp j)) *
    coreCharPoly K L.core
/-- Canonical Langlands infinitesimal character polynomial at `s = 1`. -/
noncomputable def langCharPoly {K : Type*} [CommRing K] (L : LanglandsTriple K) : Polynomial K :=
  langScalePoly 1 L
/-- Under `0 ≤ ξ_j`, `TemperedGrowth` holds iff every real split exponent vanishes (`ξ = 0`). -/
theorem temperedGrowth_iff_realExp_zero {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {L : LanglandsTriple K} (hnonneg : ∀ j : Fin L.step, 0 ≤ L.realExp j) :
    TemperedGrowth L ↔ ∀ j : Fin L.step, L.realExp j = 0 := by
  constructor
  · intro htemp j₀
    let ray : Fin L.step → K := fun j => if j = j₀ then 1 else 0
    have hray : ∀ j : Fin L.step, 0 ≤ ray j := fun j => by
      dsimp [ray]
      split_ifs
      · exact zero_le_one
      · exact le_refl 0
    have hle : growthShift L ray ≤ 0 := htemp ray hray
    have heval : growthShift L ray = L.realExp j₀ := by
      unfold growthShift
      rw [Finset.sum_eq_single j₀]
      · simp [ray]
      · intro j _ hj
        dsimp [ray]
        rw [ite_eq_right hj, mul_zero]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ j₀))
    exact le_antisymm (heval ▸ hle) (hnonneg j₀)
  · intro hzero ray _
    unfold growthShift
    rw [Finset.sum_eq_zero fun j _ => by rw [hzero j, zero_mul]]
/-- **Langlands-Knapp-Zuckerman Exhaustive Tempered Reduction (Ann. of Math. 116 (1982), Thm. 8.7,
Knapp 1986, Thm. 14.92)**: every dominant Langlands parameter on `U(p, q)` satisfying
`TemperedGrowth` reduces to `k ≤ min(p, q)` cuspidal Levi steps with a normalized compact-regular
core on `U(p - k, q - k)` and identical infinitesimal character family. -/
theorem knapp_zuckerman_exhaustion {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (sig : UnitarySig) (L : LanglandsTriple K)
    (hsig : langlandsSig L = sig) (hdom : LanglandsDominant L) (htemp : TemperedGrowth L) :
    L.step ≤ splitRank sig ∧ MatchesAmbient sig (reduceTempered L) ∧
      NormalizedTriple (reduceTempered L) ∧
      ∀ s : K, langScalePoly s L = indScalePoly s (reduceTempered L) := by
  have hmatch : MatchesAmbient sig (reduceTempered L) := hsig
  have hzero := (temperedGrowth_iff_realExp_zero hdom.2.2).mp htemp
  refine ⟨step_le_splitRank_of_matches hmatch, hmatch, hdom.1, fun s => ?_⟩
  unfold langScalePoly indScalePoly splitScalePoly reduceTempered
  dsimp only
  congr 1
  exact Finset.prod_congr rfl fun j _ => by rw [hzero j, add_zero]
/-- On a dominant tempered Langlands parameter, `langCharPoly` agrees with `indCharPoly` of its
reduced cuspidal triple and its core compact Weyl denominator is strictly positive. -/
theorem langCharPoly_eq_indCharPoly {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {L : LanglandsTriple K} (hdom : LanglandsDominant L) (htemp : TemperedGrowth L) :
    langCharPoly L = indCharPoly (reduceTempered L) ∧
      0 < compactWeylDenom (reduceTempered L).core := by
  have hex := knapp_zuckerman_exhaustion (langlandsSig L) L rfl hdom htemp
  exact ⟨hex.2.2.2 1, (compactWeylDenom_pos hex.2.2.1).2.2⟩

/-! ### Multi-rank rational realizations and sharpness counterexamples -/

/-- Signature `(2, 0)` of the compact unitary group `U(2, 0) = U(2)`. -/
def sigU20 : UnitarySig := ⟨2, 0⟩
/-- Signature `(1, 1)` of the quasi-split group `U(1, 1)` (`r_0 = 1`). -/
def sigU11 : UnitarySig := ⟨1, 1⟩
/-- Signature `(2, 1)` of `U(2, 1)` (`r_0 = 1`). -/
def sigU21 : UnitarySig := ⟨2, 1⟩
/-- Signature `(2, 2)` of the rank-2 quasi-split group `U(2, 2)` (`r_0 = 2`). -/
def sigU22 : UnitarySig := ⟨2, 2⟩
/-- Empty anisotropic `(0, 0)` core occurring at maximal split rank `k = p = q`. -/
def coreEmpty : DiscreteCore := ⟨0, 0, fun i => i.1, fun j => j.1⟩
/-- Compact discrete-series / Weyl core `λ = (3, 1)` on `U(2, 0)`. -/
def coreU20 : DiscreteCore := ⟨2, 0, fun i => if i.1 = 0 then 3 else 1, fun j => j.1⟩
/-- Compact rank-1 residual core `λ = (4)` on `U(1, 0)` for maximal parabolic induction. -/
def coreU10 : DiscreteCore := ⟨1, 0, fun _ => 4, fun j => j.1⟩
/-- Harish-Chandra regular discrete-series core `(2 | -1)` on `U(1, 1)`. -/
def coreU11Disc : DiscreteCore := ⟨1, 1, fun _ => 2, fun _ => -1⟩
/-- Nondegenerate limit-of-discrete-series core `(0 | 0)` on `U(1, 1)`. -/
def coreU11Lim : DiscreteCore := ⟨1, 1, fun _ => 0, fun _ => 0⟩
/-- Holomorphic discrete-series core `(3, 2 | 1)` on `U(2, 1)` (`λ_0 > λ_1 > μ_0`). -/
def coreU21Holo : DiscreteCore := ⟨2, 1, fun i => if i.1 = 0 then 3 else 2, fun _ => 1⟩
/-- Antiholomorphic discrete-series core `(2, 1 | 3)` on `U(2, 1)` (`μ_0 > λ_0 > λ_1`). -/
def coreU21Anti : DiscreteCore := ⟨2, 1, fun i => if i.1 = 0 then 2 else 1, fun _ => 3⟩
/-- Non-holomorphic middle-chamber discrete-series core `(3, 1 | 2)` on `U(2, 1)`. -/
def coreU21Mid : DiscreteCore := ⟨2, 1, fun i => if i.1 = 0 then 3 else 1, fun _ => 2⟩
/-- Harish-Chandra regular discrete-series core `(4, 1 | 3, -2)` on `U(2, 2)`. -/
def coreU22Disc : DiscreteCore :=
  ⟨2, 2, fun i => if i.1 = 0 then 4 else 1, fun j => if j.1 = 0 then 3 else -2⟩
/-- Degenerate singular compact-wall parameter `(2, 2 | 0)` on `U(2, 1)`. -/
def coreU21Wall : DiscreteCore := ⟨2, 1, fun _ => 2, fun _ => 0⟩
/-- Ground identity element of `SignedPerm 2`. -/
def weylId2 : SignedPerm 2 := signedPermId 2
/-- Nontrivial hyperoctahedral Weyl element in `SignedPerm 2` swapping `0 ↔ 1` and negating `0`. -/
def weylSwapNeg : SignedPerm 2 :=
  ⟨Equiv.swap ⟨0, by decide⟩ ⟨1, by decide⟩, fun j => if j.1 = 0 then -1 else 1⟩
/-- Rational hyperbolic split boost `[[5/3, 4/3], [4/3, 5/3]]` on `U(1, 1)`. -/
def boostU11 : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℚ :=
  splitBoost 1 1 1 (by decide) (by decide) (fun _ => 5 / 3) (fun _ => 4 / 3)
/-- Step-1 rational hyperbolic Levi boost on `U(2, 2)` fixing the residual `U(1, 1)` block. -/
def boostU22One : Matrix (Fin (2 + 2)) (Fin (2 + 2)) ℚ :=
  splitBoost 2 2 1 (by decide) (by decide) (fun _ => 5 / 3) (fun _ => 4 / 3)
/-- Step-2 rational hyperbolic Levi boost on `U(2, 2)` with two distinct plane rapidities. -/
def boostU22Two : Matrix (Fin (2 + 2)) (Fin (2 + 2)) ℚ :=
  splitBoost 2 2 2 (by decide) (by decide)
    (fun r => if r.1 = 0 then 5 / 3 else 13 / 5)
    (fun r => if r.1 = 0 then 4 / 3 else 12 / 5)
/-- Compact `k = 0` cuspidal triple on `U(2, 0)`. -/
def tripleU20 : CuspidalTriple ℚ := ⟨0, coreU20, fun _ => 0, fun _ => 0⟩
/-- Discrete-series `k = 0` cuspidal triple on `U(1, 1)`. -/
def tripleU11Disc : CuspidalTriple ℚ := ⟨0, coreU11Disc, fun _ => 0, fun _ => 0⟩
/-- Unitary principal-series `k = 1` cuspidal triple on `U(1, 1)` with `(m, ν) = (1, 2)`. -/
def tripleU11Prin : CuspidalTriple ℚ := ⟨1, coreEmpty, fun _ => 1, fun _ => 2⟩
/-- Spherical unitary principal-series `k = 1` triple on `U(1, 1)` at `(m, ν) = (0, 0)`. -/
def tripleU11Zero : CuspidalTriple ℚ := ⟨1, coreEmpty, fun _ => 0, fun _ => 0⟩
/-- Holomorphic discrete-series `k = 0` triple on `U(2, 1)`. -/
def tripleU21Holo : CuspidalTriple ℚ := ⟨0, coreU21Holo, fun _ => 0, fun _ => 0⟩
/-- Antiholomorphic discrete-series `k = 0` triple on `U(2, 1)`. -/
def tripleU21Anti : CuspidalTriple ℚ := ⟨0, coreU21Anti, fun _ => 0, fun _ => 0⟩
/-- Non-holomorphic discrete-series `k = 0` triple on `U(2, 1)`. -/
def tripleU21Mid : CuspidalTriple ℚ := ⟨0, coreU21Mid, fun _ => 0, fun _ => 0⟩
/-- Maximal parabolic `k = 1` cuspidal triple on `U(2, 1)` induced from `coreU10`. -/
def tripleU21Max : CuspidalTriple ℚ := ⟨1, coreU10, fun _ => 1, fun _ => 3 / 2⟩
/-- Step `k = 0` discrete-series cuspidal triple on `U(2, 2)`. -/
def tripleU22Zero : CuspidalTriple ℚ := ⟨0, coreU22Disc, fun _ => 0, fun _ => 0⟩
/-- Step `k = 1` intermediate cuspidal Levi triple on `U(2, 2)` with `coreU11Disc`. -/
def tripleU22One : CuspidalTriple ℚ := ⟨1, coreU11Disc, fun _ => 2, fun _ => 1 / 2⟩
/-- Step `k = 2` minimal cuspidal parabolic triple on `U(2, 2)` with `m = (2, 1)`, `ν = (3, 1)`. -/
def tripleU22Two : CuspidalTriple ℚ :=
  ⟨2, coreEmpty, fun j => if j.1 = 0 then 2 else 1, fun j => if j.1 = 0 then 3 else 1⟩
/-- Hyperoctahedral Weyl conjugate of `tripleU22Two` by `weylSwapNeg`. -/
def tripleU22Conj : CuspidalTriple ℚ := actCuspidal tripleU22Two weylSwapNeg
/-- Unpaired sign-flipped `k = 2` triple on `U(2, 2)` with `m = (2, 1)` and `ν = (-3, 1)`. -/
def tripleU22Flip : CuspidalTriple ℚ :=
  ⟨2, coreEmpty, fun j => if j.1 = 0 then 2 else 1, fun j => if j.1 = 0 then -3 else 1⟩
/-- Tempered ground Langlands parameter on compact `U(2, 0)`. -/
def langU20 : LanglandsTriple ℚ := ⟨0, coreU20, fun _ => 0, fun _ => 0, fun _ => 0⟩
/-- Complementary-series Langlands parameter on `U(1, 1)` with `Re(ν) = 1/2 > 0`. -/
def langCompU11 : LanglandsTriple ℚ := ⟨1, coreEmpty, fun _ => 0, fun _ => 1 / 2, fun _ => 0⟩
private theorem strictAnti_le_one {n : ℕ} (hn : n ≤ 1) (f : Fin n → ℤ) : StrictAnti f :=
  fun i j hij => by
    have hi := i.2
    have hj := j.2
    have hlt : i.1 < j.1 := hij
    omega
private theorem strictAnti_two_int {a b : ℤ} (hab : b < a) :
    StrictAnti (fun i : Fin 2 => if i.1 = 0 then a else b) := fun i j hij => by
  have hi := i.2
  have hj := j.2
  have hlt : i.1 < j.1 := hij
  have hi0 : i.1 = 0 := by omega
  have hj1 : j.1 = 1 := by omega
  dsimp only
  rw [hi0, hj1]
  simpa using hab
private theorem fin2_forall {p : Fin 2 → Prop} (h0 : p ⟨0, by decide⟩)
    (h1 : p ⟨1, by decide⟩) : ∀ i : Fin 2, p i := fun ⟨v, hv⟩ => by
  rcases Nat.eq_zero_or_pos v with rfl | hpos
  · exact h0
  · obtain rfl : v = 1 := by omega
    exact h1
private theorem nonscalar_of_offdiag {M : Matrix (Fin (2 + 2)) (Fin (2 + 2)) ℚ}
    (h : M ⟨0, by decide⟩ ⟨2, by decide⟩ = 4 / 3) (c : ℚ) :
    M ≠ Matrix.scalar (Fin (2 + 2)) c := fun hsc => by
  have hentry := congrFun (congrFun hsc ⟨0, by decide⟩) ⟨2, by decide⟩
  have hrhs : Matrix.scalar (Fin (2 + 2)) c ⟨0, by decide⟩ ⟨2, by decide⟩ = 0 := by
    simp [Matrix.scalar_apply]
  rw [h, hrhs] at hentry
  norm_num at hentry
/-- Ground signature predicates on `sigU20`, `sigU11`, and `sigU22`. -/
theorem ground_signature_predicates :
    NonemptySig sigU20 ∧ CompactSig sigU20 ∧ EqualRankSig sigU11 ∧ EqualRankSig sigU22 :=
  ⟨nonemptySig_of_posDim_pos (by decide), compactSig_of_negDim_zero sigU20 rfl, rfl, rfl⟩
/-- Ground split-rank and dimension evaluations on `sigU21` and `sigU22`. -/
theorem ground_signature_dimensions :
    UnitarySig.posDim sigU21 = 2 ∧ UnitarySig.negDim sigU21 = 1 ∧
      splitRank sigU21 = 1 ∧ splitRank sigU22 = 2 := ⟨rfl, rfl, rfl, rfl⟩
/-- Compact-regularity of `coreEmpty`, `coreU20`, and `coreU10`. -/
theorem ground_compact_cores_regular :
    CompactRegular coreEmpty ∧ DiscreteSeriesCore coreU20 ∧ DiscreteSeriesCore coreU10 :=
  ⟨⟨strictAnti_le_one (by decide) _, strictAnti_le_one (by decide) _⟩,
   ⟨⟨strictAnti_two_int (by decide), strictAnti_le_one (by decide) _⟩,
     fun _ j => False.elim (Nat.not_lt_zero j.1 j.2)⟩,
   ⟨⟨strictAnti_le_one (by decide) _, strictAnti_le_one (by decide) _⟩,
     fun _ j => False.elim (Nat.not_lt_zero j.1 j.2)⟩⟩
/-- Weyl highest-weight dominance and sorting fixpoint on `coreU20`. -/
theorem ground_coreU20_weyl_and_sort :
    sortCore coreU20 = coreU20 ∧ coreSig coreU20 = sigU20 ∧
      compactWeylDenom coreU20 = 2 ∧ weylHighestWt coreU20 ⟨1, by decide⟩ = 2 := by
  have hdisc := ground_compact_cores_regular.2.1
  have huniq := permuteCore_unique_of_regular
    (compactRegular_sortCore hdisc.1.1.injective hdisc.1.2.injective)
    (c := coreU20) (τp₂ := 1) (τq₂ := 1) hdisc.1
  refine ⟨?_, rfl, by decide, rfl⟩
  unfold sortCore
  rw [huniq.1, huniq.2]
  rfl
/-- Discrete series vs. nondegenerate limit of discrete series on `U(1, 1)`. -/
theorem ground_u11_cores_and_boost :
    DiscreteSeriesCore coreU11Disc ∧ SingularLimitCore coreU11Lim ∧ PreservesGram 1 1 boostU11 := by
  refine ⟨⟨⟨strictAnti_le_one (by decide) _, strictAnti_le_one (by decide) _⟩, fun _ _ => ?_⟩,
    ⟨⟨strictAnti_le_one (by decide) _, strictAnti_le_one (by decide) _⟩,
      ⟨⟨0, by decide⟩, ⟨0, by decide⟩, rfl⟩⟩,
    preservesGram_splitBoost 1 1 1 (by decide) (by decide) _ _ fun _ => by norm_num⟩
  dsimp [coreU11Disc]
  decide
/-- Positive ambient matching and normalization on `U(1, 1)` inducing triples. -/
theorem ground_u11_triples_positive :
    MatchesAmbient sigU11 tripleU11Disc ∧ MatchesAmbient sigU11 tripleU11Prin ∧
      NormalizedTriple tripleU11Disc ∧ NormalizedTriple tripleU11Prin :=
  ⟨rfl, rfl, ground_u11_cores_and_boost.1.1, ground_compact_cores_regular.1⟩
/-- Spherical principal series `tripleU11Zero` vs. disjointness of `k = 0` and `k = 1` on
`U(1, 1)`. -/
theorem ground_u11_triples_disjoint :
    indCharPoly tripleU11Zero = coreCharPoly ℚ coreU11Lim ∧
      noncompactProd coreU11Disc = 3 ∧
      ¬ TemperedIntertwines tripleU11Disc tripleU11Prin := by
  refine ⟨?_, by decide, disjoint_of_step_ne ground_u11_triples_positive.2.2.1
    ground_u11_triples_positive.2.2.2 (by decide)⟩
  unfold indCharPoly indScalePoly splitScalePoly splitFactor coreCharPoly posCorePoly negCorePoly
    tripleU11Zero coreEmpty coreU11Lim
  simp
/-- Discrete-series regularity of all three `U(2, 1)` cores (`Holo`, `Anti`, `Mid`). -/
theorem ground_u21_cores_discrete :
    DiscreteSeriesCore coreU21Holo ∧ DiscreteSeriesCore coreU21Anti ∧
      DiscreteSeriesCore coreU21Mid := by
  refine ⟨⟨⟨strictAnti_two_int (by decide), strictAnti_le_one (by decide) _⟩,
      fin2_forall (fun _ => ?_) (fun _ => ?_)⟩,
    ⟨⟨strictAnti_two_int (by decide), strictAnti_le_one (by decide) _⟩,
      fin2_forall (fun _ => ?_) (fun _ => ?_)⟩,
    ⟨⟨strictAnti_two_int (by decide), strictAnti_le_one (by decide) _⟩,
      fin2_forall (fun _ => ?_) (fun _ => ?_)⟩⟩
  all_goals
    dsimp [coreU21Holo, coreU21Anti, coreU21Mid]
    decide
/-- All three `U(2, 1)` inducing triples are `DiscreteTriple`s and `tripleU21Max` matches
`sigU21`. -/
theorem ground_u21_triples_positive :
    DiscreteTriple tripleU21Holo ∧ DiscreteTriple tripleU21Anti ∧
      DiscreteTriple tripleU21Mid ∧ MatchesAmbient sigU21 tripleU21Max :=
  ⟨ground_u21_cores_discrete.1, ground_u21_cores_discrete.2.1,
    ground_u21_cores_discrete.2.2, rfl⟩
/-- Pairwise disjointness across distinct chambers on `U(2, 1)`. -/
theorem ground_u21_chambers_disjoint :
    ¬ TemperedIntertwines tripleU21Holo tripleU21Mid ∧
      ¬ TemperedIntertwines tripleU21Holo tripleU21Anti := by
  refine ⟨fun hint => ?_, fun hint => ?_⟩
  · have hev := congrArg (Polynomial.eval (1 : ℚ)) hint.2.2.1
    unfold negCorePoly tripleU21Holo tripleU21Mid coreU21Holo coreU21Mid at hev
    simp at hev
    norm_num at hev
  · have hev := congrArg (Polynomial.eval (1 : ℚ)) hint.2.2.1
    unfold negCorePoly tripleU21Holo tripleU21Anti coreU21Holo coreU21Anti at hev
    simp at hev
    norm_num at hev
/-- Positive verification of `U(2, 2)` discrete core and hyperbolic split boosts. -/
theorem ground_u22_levi_positive :
    DiscreteSeriesCore coreU22Disc ∧ PreservesGram 2 2 boostU22One ∧
      PreservesGram 2 2 boostU22Two ∧ MatchesAmbient sigU22 tripleU22Zero := by
  have hdisc : DiscreteSeriesCore coreU22Disc := by
    refine ⟨⟨strictAnti_two_int (by decide), strictAnti_two_int (by decide)⟩,
      fin2_forall (fin2_forall ?_ ?_) (fin2_forall ?_ ?_)⟩
    all_goals
      dsimp [coreU22Disc]
      decide
  exact ⟨hdisc, preservesGram_splitBoost 2 2 1 (by decide) (by decide) _ _ fun _ => by norm_num,
    preservesGram_splitBoost 2 2 2 (by decide) (by decide) _ _
      (fin2_forall (by norm_num) (by norm_num)), rfl⟩
/-- Ambient matching on `tripleU22One`, `tripleU22Flip` and non-scalarity of `boostU22One`,
`boostU22Two`. -/
theorem ground_u22_nonscalar_and_steps :
    MatchesAmbient sigU22 tripleU22One ∧ MatchesAmbient sigU22 tripleU22Flip ∧
      (∀ c : ℚ, boostU22One ≠ Matrix.scalar (Fin (2 + 2)) c) ∧
      (∀ c : ℚ, boostU22Two ≠ Matrix.scalar (Fin (2 + 2)) c) :=
  ⟨rfl, rfl, nonscalar_of_offdiag (by simp [boostU22One, splitBoost, planeBlock, boostPosIdx,
      boostNegIdx, Matrix.single]),
    nonscalar_of_offdiag (by simp [boostU22Two, splitBoost, planeBlock, boostPosIdx,
      boostNegIdx, Fin.sum_univ_two, Matrix.single])⟩
/-- Disjointness of `k = 0` and `k = 1` cuspidal steps on `U(2, 2)`. -/
theorem ground_u22_steps_disjoint : ¬ TemperedIntertwines tripleU22Zero tripleU22One :=
  disjoint_of_step_ne ground_u22_levi_positive.1.1 ground_u11_cores_and_boost.1.1 (by decide)
/-- Positive Langlands dominance and temperedness of `langU20` and dominance of `langCompU11`. -/
theorem ground_langlands_predicates :
    LanglandsDominant langU20 ∧ TemperedGrowth langU20 ∧ LanglandsDominant langCompU11 := by
  have hdom20 : LanglandsDominant langU20 :=
    ⟨ground_compact_cores_regular.2.1.1,
      fun i _ _ => False.elim (Nat.not_lt_zero i.1 i.2),
      fun i => False.elim (Nat.not_lt_zero i.1 i.2)⟩
  have htemp20 : TemperedGrowth langU20 :=
    (temperedGrowth_iff_realExp_zero hdom20.2.2).mpr fun i => False.elim (Nat.not_lt_zero i.1 i.2)
  have hdom11 : LanglandsDominant langCompU11 := by
    refine ⟨ground_compact_cores_regular.1, fun _ _ _ => le_refl _, fun _ => ?_⟩
    dsimp [langCompU11]
    norm_num
  exact ⟨hdom20, htemp20, hdom11⟩
/-- Reduction and positive growth-shift evaluation on `langU20` and `langCompU11`. -/
theorem ground_langlands_evaluations :
    reduceTempered langU20 = tripleU20 ∧ langlandsSig langU20 = sigU20 ∧
      growthShift langCompU11 (fun _ => 1) = 1 / 2 ∧
      langCharPoly langCompU11 ≠ indCharPoly (reduceTempered langCompU11) := by
  refine ⟨rfl, rfl, ?_, fun hpoly => ?_⟩
  · unfold growthShift langCompU11
    simp
  · have hev := congrArg (Polynomial.eval 0) hpoly
    unfold langCharPoly langScalePoly indCharPoly indScalePoly splitScalePoly splitFactor
      coreCharPoly posCorePoly negCorePoly reduceTempered langCompU11 coreEmpty at hev
    simp at hev
/-- **Sharpness Counterexample 1 (Non-zero real exponent `Re(ν) = 1/2 ≠ 0`)**: `langCompU11` is
`LanglandsDominant` on `U(1, 1)` yet violates `TemperedGrowth`. -/
theorem sharpness_nontempered_langlands : ¬ TemperedGrowth langCompU11 := fun htemp => by
  have hle := htemp (fun _ => 1) (fun _ => zero_le_one)
  rw [ground_langlands_evaluations.2.2.1] at hle
  norm_num at hle
/-- Vanishing compact Weyl denominators on `coreU21Wall`. -/
theorem ground_wall_denominators :
    posWeylDenom coreU21Wall = 0 ∧ compactWeylDenom coreU21Wall = 0 :=
  ⟨by decide, compactWeylDenom_eq_zero_pos (by decide : (⟨0, by decide⟩ : Fin 2) < ⟨1, by decide⟩)
    rfl⟩
/-- **Sharpness Counterexample 2 (Singular compact-wall collapse)**: `coreU21Wall` satisfies
`NoncompactRegular` yet fails `CompactRegular` along `λ_0 = λ_1 = 2`. -/
theorem sharpness_singular_compact_wall :
    NoncompactRegular coreU21Wall ∧ ¬ CompactRegular coreU21Wall := by
  refine ⟨fun _ _ => ?_, fun hc => ?_⟩
  · dsimp [coreU21Wall]
    decide
  · have hlt := hc.1 (by decide : (⟨0, by decide⟩ : Fin 2) < ⟨1, by decide⟩)
    dsimp [coreU21Wall] at hlt
    omega
/-- **Sharpness Counterexample 3 (Hyperoctahedral Weyl orbit vs. unpaired sign flip on
`(GL_1(ℂ))^2`)**: `weylSwapNeg` conjugates `tripleU22Two` to `tripleU22Conj` with identical
`indCharPoly` and `TemperedIntertwines`, whereas flipping `ν_0 ↦ -ν_0` without `m_0 ↦ -m_0` in
`tripleU22Flip` strictly alters `indCharPoly` and exits the `(±1)^2 ⋊ S_2`-orbit. -/
theorem sharpness_hyperoctahedral_orbit :
    weylSwapNeg ≠ weylId2 ∧ TemperedIntertwines tripleU22Two tripleU22Conj ∧
      indCharPoly tripleU22Two ≠ indCharPoly tripleU22Flip ∧
      ¬ CuspidalWeylEquiv tripleU22Two tripleU22Flip := by
  have hne_weyl : weylSwapNeg ≠ weylId2 := fun h =>
    absurd (congrArg (fun w : SignedPerm 2 => w.signs ⟨0, by decide⟩) h) (by decide)
  have hn2 : NormalizedTriple tripleU22Two := ground_compact_cores_regular.1
  have hnc : NormalizedTriple tripleU22Conj := hn2
  have hnf : NormalizedTriple tripleU22Flip := ground_compact_cores_regular.1
  have hint_conj : TemperedIntertwines tripleU22Two tripleU22Conj :=
    (knapp_zuckerman_uniqueness hn2 hnc).mpr (cuspidalWeylEquiv_act tripleU22Two weylSwapNeg)
  have hpoly_ne : indCharPoly tripleU22Two ≠ indCharPoly tripleU22Flip := fun hp => by
    have hev := congrArg (Polynomial.eval (5 : ℚ)) hp
    unfold indCharPoly indScalePoly splitScalePoly splitFactor coreCharPoly posCorePoly
      negCorePoly tripleU22Two tripleU22Flip coreEmpty at hev
    simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, ↓reduceIte] at hev
    norm_num at hev
  exact ⟨hne_weyl, hint_conj, hpoly_ne,
    fun heq => hpoly_ne (((knapp_zuckerman_uniqueness hn2 hnf).mpr heq).2.2.2 1)⟩
/-- Explicit field-accessor evaluations on `DiscreteCore` and `SignedPerm` ground instances. -/
theorem ground_core_and_weyl_fields :
    DiscreteCore.posDim coreU20 = 2 ∧ DiscreteCore.negDim coreU11Disc = 1 ∧
      SignedPerm.perm weylId2 = 1 ∧ SignedPerm.signs weylId2 = (fun _ => 1) :=
  ⟨rfl, rfl, rfl, rfl⟩
/-- Explicit weight-accessor evaluations on `DiscreteCore`, `negWeylDenom`, and `planeBlock`. -/
theorem ground_core_weight_fields :
    DiscreteCore.posWt coreU11Disc ⟨0, by decide⟩ = 2 ∧
      DiscreteCore.negWt coreU11Disc ⟨0, by decide⟩ = -1 ∧
      negWeylDenom coreU22Disc = 5 ∧
      planeBlock 1 1 1 (by decide) (by decide) ⟨0, by decide⟩ (0 : ℚ) 0 = 0 := by
  refine ⟨rfl, rfl, by decide, ?_⟩
  ext i j
  simp [planeBlock, Matrix.single]
/-- Explicit field evaluations on `CuspidalTriple` ground instances. -/
theorem ground_cuspidal_fields :
    CuspidalTriple.step tripleU22Two = 2 ∧ CuspidalTriple.core tripleU20 = coreU20 ∧
      CuspidalTriple.torusChar tripleU11Prin ⟨0, by decide⟩ = 1 ∧
      CuspidalTriple.imagExp tripleU11Prin ⟨0, by decide⟩ = 2 := ⟨rfl, rfl, rfl, rfl⟩
/-- Explicit field evaluations on `LanglandsTriple` and hyperbolic index embeddings. -/
theorem ground_langlands_and_idx_fields :
    LanglandsTriple.step langCompU11 = 1 ∧ LanglandsTriple.core langU20 = coreU20 ∧
      boostPosIdx 2 2 2 (by decide) ⟨1, by decide⟩ = ⟨1, by decide⟩ ∧
      boostNegIdx 2 2 2 (by decide) ⟨1, by decide⟩ = ⟨3, by decide⟩ := ⟨rfl, rfl, rfl, rfl⟩
/-- Explicit continuous-character field evaluations on `langCompU11`. -/
theorem ground_langlands_exp_fields :
    LanglandsTriple.torusChar langCompU11 ⟨0, by decide⟩ = 0 ∧
      LanglandsTriple.realExp langCompU11 ⟨0, by decide⟩ = 1 / 2 ∧
      LanglandsTriple.imagExp langCompU11 ⟨0, by decide⟩ = 0 := ⟨rfl, rfl, rfl⟩

end RepresentationTheory.RealReductive.CuspidalParabolicInd
