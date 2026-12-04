module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Bernstein-Zelevinsky Multisegments and Local Langlands Parameters

This module develops the algebraic and combinatorial theory of Bernstein-Zelevinsky segments,
multisegment local Langlands parameters for general linear groups, Satake characteristic
polynomials, nilpotent monodromy rank profiles, contragredient duality, and arithmetic Tate
normalizations over an arbitrary coefficient field `K`.

## Main declarations

* `GaloisRepresentations.LocalLanglandsParam.ZelevinskySegment`: an indecomposable
  Bernstein-Zelevinsky segment `Δ = [α, α q, ..., α q^{m - 1}]` of supercuspidal rank `cuspDim`
  and segment length `segLen`, carrying `totalDim`, `frobEigenMultiset`, `segmentCharPoly`,
  `segmentDet`, and nilpotent rank profile `monodromyPowerRank`.
* `GaloisRepresentations.LocalLanglandsParam.ZelevinskySegment.segmentFrobMatrix` and
  `GaloisRepresentations.LocalLanglandsParam.ZelevinskySegment.segmentMonodromyMatrix`: explicit
  Weil-Deligne matrix realization satisfying `Φ N = q • (N Φ)`, exact nilpotency index `segLen`,
  and `Matrix.rank (N ^ k) = Δ.segLen - k`.
* `GaloisRepresentations.LocalLanglandsParam.LanglandsMultisegment`: finite multisegment local
  Langlands parameter over a shared norm unit `qNorm`, equipped with `ParamEquiv`, `rankN`,
  `satakeCharPoly`, `centralDet`, `monodromyRank`, and `swanMonodromyDrop`.
* `GaloisRepresentations.LocalLanglandsParam.LanglandsMultisegment.IsUnramifiedParam` and the
  recovery theorem `LanglandsMultisegment.partition_recovered_from_monodromyRanks` characterizing
  unramified parameters and recovering Young block multiplicities from `rank(N ^ k)`.
* `GaloisRepresentations.LocalLanglandsParam.LanglandsMultisegment.contragredient`,
  `GaloisRepresentations.LocalLanglandsParam.LanglandsMultisegment.tateTwist`, and
  `GaloisRepresentations.LocalLanglandsParam.LanglandsMultisegment.arithTateNormalize`:
  contragredient involution, character/Tate twists, arithmetic `(1 - n) / 2` shift, and
  conjugate self-duality compatibility.

## Source correspondence

* A. V. Zelevinsky (1980), Induced representations of reductive p-adic groups, II, Ann. Sci.
  Ecole Norm. Sup. 13, 165--210.
* M. Harris and R. Taylor (2001), The geometry and cohomology of some simple Shimura varieties,
  Annals of Math. Studies 151.
* A. Caraiani (2012), Local-global compatibility and the action of monodromy on nearby cycles,
  Duke Math. J. 161, 2311--2413, Section 2.1.
-/

@[expose] public section

namespace GaloisRepresentations.LocalLanglandsParam

/-- An indecomposable Bernstein-Zelevinsky segment `Δ = [α, α q, ..., α q^{m - 1}]` attached to
an irreducible supercuspidal datum of dimension `cuspDim > 0`, segment length `segLen > 0`, base
Frobenius scalar `baseEigen : Kˣ`, and local norm base `qNorm : Kˣ`. -/
structure ZelevinskySegment (K : Type*) [Field K] where
  /-- Underlying supercuspidal representation dimension `d ≥ 1`. -/
  cuspDim : ℕ
  /-- Positivity of the supercuspidal rank. -/
  cuspDim_pos : 0 < cuspDim
  /-- Number of cuspidal steps `m ≥ 1` in the segment. -/
  segLen : ℕ
  /-- Positivity of the segment length. -/
  segLen_pos : 0 < segLen
  /-- Initial Frobenius scalar `α ∈ Kˣ` at step `0`. -/
  baseEigen : Kˣ
  /-- Local norm ratio `q ∈ Kˣ` scaling successive steps of the segment. -/
  qNorm : Kˣ

namespace ZelevinskySegment

variable {K : Type*} [Field K]

/-- Extensionality for `ZelevinskySegment`. -/
theorem ext {Δ₁ Δ₂ : ZelevinskySegment K}
    (hc : Δ₁.cuspDim = Δ₂.cuspDim) (hl : Δ₁.segLen = Δ₂.segLen)
    (hb : Δ₁.baseEigen = Δ₂.baseEigen) (hq : Δ₁.qNorm = Δ₂.qNorm) : Δ₁ = Δ₂ := by
  rcases Δ₁ with ⟨c₁, _, l₁, _, b₁, q₁⟩
  rcases Δ₂ with ⟨c₂, _, l₂, _, b₂, q₂⟩
  subst hc hl hb hq
  rfl

/-- Total Weil-Deligne dimension `d * m` of a Bernstein-Zelevinsky segment. -/
def totalDim (Δ : ZelevinskySegment K) : ℕ := Δ.cuspDim * Δ.segLen

/-- Total dimension of a segment is strictly positive. -/
theorem totalDim_pos (Δ : ZelevinskySegment K) : 0 < Δ.totalDim :=
  Nat.mul_pos Δ.cuspDim_pos Δ.segLen_pos

/-- The segment length never exceeds the total dimension of the segment. -/
theorem segLen_le_totalDim (Δ : ZelevinskySegment K) : Δ.segLen ≤ Δ.totalDim :=
  Nat.le_mul_of_pos_left Δ.segLen Δ.cuspDim_pos

/-- Multiset of Frobenius eigenvalues of `Δ`, containing `cuspDim` copies of
`baseEigen * qNorm ^ j` for each `j ∈ Finset.range Δ.segLen`. -/
def frobEigenMultiset (Δ : ZelevinskySegment K) : Multiset Kˣ :=
  (Finset.range Δ.segLen).val.bind fun j ↦
    Multiset.replicate Δ.cuspDim (Δ.baseEigen * Δ.qNorm ^ j)

@[scoped simp]
theorem card_frobEigenMultiset (Δ : ZelevinskySegment K) :
    Multiset.card Δ.frobEigenMultiset = Δ.totalDim := by
  simp [frobEigenMultiset, totalDim, Nat.mul_comm]

/-- Membership in `frobEigenMultiset` holds iff the unit equals `baseEigen * qNorm ^ j` for some
index `j < segLen`. -/
theorem mem_frobEigenMultiset_iff (Δ : ZelevinskySegment K) (u : Kˣ) :
    u ∈ Δ.frobEigenMultiset ↔ ∃ j < Δ.segLen, u = Δ.baseEigen * Δ.qNorm ^ j := by
  simp [frobEigenMultiset, Multiset.mem_replicate, Nat.ne_of_gt Δ.cuspDim_pos]

/-- Characteristic polynomial `∏ (X - u)` associated with the Frobenius eigenvalues of `Δ`. -/
noncomputable def segmentCharPoly (Δ : ZelevinskySegment K) : Polynomial K :=
  (Δ.frobEigenMultiset.map fun u : Kˣ ↦ Polynomial.X - Polynomial.C (u : K)).prod

/-- Product expression of `segmentCharPoly` over `j ∈ Finset.range Δ.segLen`. -/
theorem segmentCharPoly_eq_prod_range (Δ : ZelevinskySegment K) :
    Δ.segmentCharPoly =
      ∏ j ∈ Finset.range Δ.segLen,
        (Polynomial.X - Polynomial.C ((Δ.baseEigen * Δ.qNorm ^ j : Kˣ) : K)) ^ Δ.cuspDim := by
  unfold segmentCharPoly frobEigenMultiset
  rw [Finset.prod_eq_multiset_prod, Multiset.map_bind, Multiset.prod_bind]
  congr 1
  exact Multiset.map_congr rfl fun _ _ ↦ by simp

/-- The characteristic polynomial of any segment is monic. -/
theorem segmentCharPoly_monic (Δ : ZelevinskySegment K) : Δ.segmentCharPoly.Monic :=
  Polynomial.monic_multiset_prod_of_monic _ _ fun u _ ↦ Polynomial.monic_X_sub_C (u : K)

/-- Degree of `segmentCharPoly` equals the total dimension `totalDim` of the segment. -/
theorem natDegree_segmentCharPoly (Δ : ZelevinskySegment K) :
    Δ.segmentCharPoly.natDegree = Δ.totalDim := by
  unfold segmentCharPoly
  have hmap : (Δ.frobEigenMultiset.map fun u : Kˣ ↦ Polynomial.X - Polynomial.C (u : K)) =
      (Δ.frobEigenMultiset.map fun u : Kˣ ↦ (u : K)).map (Polynomial.X - Polynomial.C ·) := by
    rw [Multiset.map_map]
    rfl
  rw [hmap, Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map,
    card_frobEigenMultiset]

/-- Determinant `∏ u` of the Frobenius action on the segment `Δ` as a unit in `Kˣ`. -/
def segmentDet (Δ : ZelevinskySegment K) : Kˣ := Δ.frobEigenMultiset.prod

/-- Range-product expression for `segmentDet`. -/
theorem segmentDet_eq_prod_range (Δ : ZelevinskySegment K) :
    Δ.segmentDet = ∏ j ∈ Finset.range Δ.segLen, (Δ.baseEigen * Δ.qNorm ^ j) ^ Δ.cuspDim := by
  unfold segmentDet frobEigenMultiset
  rw [Finset.prod_eq_multiset_prod, Multiset.prod_bind]
  congr 1
  exact Multiset.map_congr rfl fun _ _ ↦ by simp

/-- Closed-form determinant identity `det(Δ) = α^{d m} * q^{d m (m - 1) / 2}`. -/
theorem segmentDet_eq_pow_mul_qNorm_pow (Δ : ZelevinskySegment K) :
    Δ.segmentDet =
      Δ.baseEigen ^ Δ.totalDim * Δ.qNorm ^ (Δ.cuspDim * (Δ.segLen * (Δ.segLen - 1) / 2)) := by
  rw [segmentDet_eq_prod_range]
  have h1 : (∏ j ∈ Finset.range Δ.segLen, (Δ.baseEigen * Δ.qNorm ^ j) ^ Δ.cuspDim) =
      (∏ j ∈ Finset.range Δ.segLen, Δ.baseEigen ^ Δ.cuspDim) *
        (∏ j ∈ Finset.range Δ.segLen, (Δ.qNorm ^ j) ^ Δ.cuspDim) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ mul_pow Δ.baseEigen (Δ.qNorm ^ j) Δ.cuspDim
  rw [h1, Finset.prod_const, Finset.card_range, ← pow_mul, Nat.mul_comm Δ.cuspDim Δ.segLen]
  unfold totalDim
  rw [Nat.mul_comm Δ.cuspDim Δ.segLen]
  congr 1
  have h2 : (∏ j ∈ Finset.range Δ.segLen, (Δ.qNorm ^ j) ^ Δ.cuspDim) =
      ∏ j ∈ Finset.range Δ.segLen, (Δ.qNorm ^ Δ.cuspDim) ^ j :=
    Finset.prod_congr rfl fun j _ ↦ by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [h2, Finset.prod_pow_eq_pow_sum, Finset.sum_range_id, pow_mul]

private lemma multiset_eval_zero_prod_X_sub_C (s : Multiset Kˣ) :
    (s.map fun u : Kˣ ↦ Polynomial.X - Polynomial.C (u : K)).prod.eval 0 =
      (-1 : K) ^ Multiset.card s * ((s.prod : Kˣ) : K) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul, ih]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub,
      Multiset.card_cons, pow_succ, Multiset.prod_cons, Units.val_mul]
    ring

/-- Evaluating `segmentCharPoly` at `0` recovers `(-1)^{totalDim} * segmentDet`. -/
theorem eval_zero_segmentCharPoly (Δ : ZelevinskySegment K) :
    Δ.segmentCharPoly.eval 0 = (-1 : K) ^ Δ.totalDim * (Δ.segmentDet : K) := by
  unfold segmentCharPoly segmentDet
  rw [multiset_eval_zero_prod_X_sub_C, card_frobEigenMultiset]

/-! ### Nilpotent Monodromy Ranks on a Single Segment -/

/-- Rank of the `k`-th power `N ^ k` of the nilpotent monodromy operator on `Δ`, given by
`cuspDim * (segLen - k)` under truncated natural-number subtraction. -/
def monodromyPowerRank (Δ : ZelevinskySegment K) (k : ℕ) : ℕ :=
  Δ.cuspDim * (Δ.segLen - k)

@[scoped simp]
theorem monodromyPowerRank_zero (Δ : ZelevinskySegment K) :
    Δ.monodromyPowerRank 0 = Δ.totalDim := by
  simp [monodromyPowerRank, totalDim]

/-- Rank-nullity decomposition `rank(N) + cuspDim = totalDim` on an indecomposable segment. -/
theorem monodromyPowerRank_one_add_cuspDim (Δ : ZelevinskySegment K) :
    Δ.monodromyPowerRank 1 + Δ.cuspDim = Δ.totalDim := by
  unfold monodromyPowerRank totalDim
  have hlen : Δ.segLen - 1 + 1 = Δ.segLen := Nat.sub_add_cancel Δ.segLen_pos
  calc
    Δ.cuspDim * (Δ.segLen - 1) + Δ.cuspDim = Δ.cuspDim * (Δ.segLen - 1 + 1) := by ring
    _ = Δ.cuspDim * Δ.segLen := by rw [hlen]

/-- Every power rank `rank(N ^ k)` is bounded by `totalDim`. -/
theorem monodromyPowerRank_le_totalDim (Δ : ZelevinskySegment K) (k : ℕ) :
    Δ.monodromyPowerRank k ≤ Δ.totalDim :=
  Nat.mul_le_mul_left Δ.cuspDim (Nat.sub_le Δ.segLen k)

/-- The sequence `k ↦ monodromyPowerRank Δ k` is antitone. -/
theorem monodromyPowerRank_antitone (Δ : ZelevinskySegment K) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    Δ.monodromyPowerRank k₂ ≤ Δ.monodromyPowerRank k₁ :=
  Nat.mul_le_mul_left Δ.cuspDim (Nat.sub_le_sub_left h Δ.segLen)

/-- `monodromyPowerRank Δ k` vanishes if and only if `segLen ≤ k`. -/
theorem monodromyPowerRank_eq_zero_iff (Δ : ZelevinskySegment K) (k : ℕ) :
    Δ.monodromyPowerRank k = 0 ↔ Δ.segLen ≤ k := by
  unfold monodromyPowerRank
  rw [mul_eq_zero]
  simp [Nat.ne_of_gt Δ.cuspDim_pos, Nat.sub_eq_zero_iff_le]

@[scoped simp]
theorem monodromyPowerRank_segLen (Δ : ZelevinskySegment K) :
    Δ.monodromyPowerRank Δ.segLen = 0 :=
  (Δ.monodromyPowerRank_eq_zero_iff Δ.segLen).mpr le_rfl

/-- At `k = 1`, `monodromyPowerRank Δ 1 = 0` holds if and only if `Δ.segLen = 1`. -/
theorem monodromyPowerRank_one_eq_zero_iff (Δ : ZelevinskySegment K) :
    Δ.monodromyPowerRank 1 = 0 ↔ Δ.segLen = 1 := by
  rw [monodromyPowerRank_eq_zero_iff]
  have hpos := Δ.segLen_pos
  omega

/-- First finite difference of `monodromyPowerRank` on a single segment for `1 ≤ k`. -/
theorem first_diff_monodromyPowerRank (Δ : ZelevinskySegment K) {k : ℕ} (hk : 1 ≤ k) :
    Δ.monodromyPowerRank (k - 1) - Δ.monodromyPowerRank k =
      if k ≤ Δ.segLen then Δ.cuspDim else 0 := by
  unfold monodromyPowerRank
  rw [← Nat.mul_sub_left_distrib]
  split_ifs with hle
  · have hsub : (Δ.segLen - (k - 1)) - (Δ.segLen - k) = 1 := by omega
    rw [hsub, Nat.mul_one]
  · have hsub : (Δ.segLen - (k - 1)) - (Δ.segLen - k) = 0 := by omega
    rw [hsub, Nat.mul_zero]

/-- Second finite difference of `monodromyPowerRank` isolates segments of exact length `k`. -/
theorem second_diff_monodromyPowerRank (Δ : ZelevinskySegment K) {k : ℕ} (hk : 1 ≤ k) :
    (Δ.monodromyPowerRank (k - 1) - Δ.monodromyPowerRank k) -
        (Δ.monodromyPowerRank k - Δ.monodromyPowerRank (k + 1)) =
      if Δ.segLen = k then Δ.cuspDim else 0 := by
  have hstep1 := first_diff_monodromyPowerRank Δ hk
  have hstep2 := first_diff_monodromyPowerRank Δ (by omega : 1 ≤ k + 1)
  change (Δ.monodromyPowerRank k - Δ.monodromyPowerRank (k + 1)) =
    if k + 1 ≤ Δ.segLen then Δ.cuspDim else 0 at hstep2
  rw [hstep1, hstep2]
  by_cases hlt : Δ.segLen < k
  · simp [show ¬ k ≤ Δ.segLen by omega, show ¬ k + 1 ≤ Δ.segLen by omega,
      show Δ.segLen ≠ k by omega]
  · by_cases heq : Δ.segLen = k
    · simp [heq]
    · simp [show k ≤ Δ.segLen by omega, show k + 1 ≤ Δ.segLen by omega, heq]

/-! ### Explicit Weil-Deligne Matrix Realization of Rank-1 Cuspidal Blocks -/

/-- Diagonal Frobenius matrix `diag(α, α q, ..., α q^{m - 1})` realizing the unramified skeleton of
a rank-1 cuspidal segment `Δ` on `K ^ Δ.segLen`. -/
def segmentFrobMatrix (Δ : ZelevinskySegment K) : Matrix (Fin Δ.segLen) (Fin Δ.segLen) K :=
  Matrix.diagonal fun i : Fin Δ.segLen ↦ ((Δ.baseEigen * Δ.qNorm ^ (i : ℕ) : Kˣ) : K)

/-- Subdiagonal nilpotent shift matrix realizing the monodromy operator `N` of a rank-1 cuspidal
segment `Δ` on `K ^ Δ.segLen`. -/
def segmentMonodromyMatrix (Δ : ZelevinskySegment K) : Matrix (Fin Δ.segLen) (Fin Δ.segLen) K :=
  Matrix.of fun i j : Fin Δ.segLen ↦ if (i : ℕ) = (j : ℕ) + 1 then (1 : K) else 0

/-- Weil-Deligne commutation relation `Φ * N = q • (N * Φ)` on matrices of size `Δ.segLen`. -/
theorem segmentFrobMatrix_mul_segmentMonodromyMatrix (Δ : ZelevinskySegment K) :
    Δ.segmentFrobMatrix * Δ.segmentMonodromyMatrix =
      (Δ.qNorm : K) • (Δ.segmentMonodromyMatrix * Δ.segmentFrobMatrix) := by
  ext i j
  simp only [segmentFrobMatrix, segmentMonodromyMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs with hij
  · rw [hij]
    push_cast
    ring
  · ring

/-- Iterated Weil-Deligne commutation relation `Φ * N ^ k = (q ^ k) • (N ^ k * Φ)`. -/
theorem segmentFrobMatrix_mul_segmentMonodromyMatrix_pow (Δ : ZelevinskySegment K) (k : ℕ) :
    Δ.segmentFrobMatrix * (Δ.segmentMonodromyMatrix ^ k) =
      ((Δ.qNorm : K) ^ k) • ((Δ.segmentMonodromyMatrix ^ k) * Δ.segmentFrobMatrix) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.smul_mul, Matrix.mul_assoc,
      segmentFrobMatrix_mul_segmentMonodromyMatrix, Matrix.mul_smul, smul_smul,
      pow_succ, Matrix.mul_assoc]

/-- Explicit matrix entries of the `k`-th power of `segmentMonodromyMatrix`. -/
theorem segmentMonodromyMatrix_pow_apply (Δ : ZelevinskySegment K) (k : ℕ)
    (i j : Fin Δ.segLen) :
    (Δ.segmentMonodromyMatrix ^ k) i j = if (i : ℕ) = (j : ℕ) + k then (1 : K) else 0 := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply, Nat.add_zero]
    by_cases hij : i = j
    · simp [hij]
    · have hval : (i : ℕ) ≠ (j : ℕ) := fun hv ↦ hij (Fin.ext hv)
      simp [hij, hval]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    have hsum : (∑ l : Fin Δ.segLen,
          (Δ.segmentMonodromyMatrix ^ k) i l * Δ.segmentMonodromyMatrix l j) =
        ∑ l : Fin Δ.segLen,
          if (i : ℕ) = (l : ℕ) + k ∧ (l : ℕ) = (j : ℕ) + 1 then (1 : K) else 0 := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [ih i l, segmentMonodromyMatrix, Matrix.of_apply]
      by_cases h1 : (i : ℕ) = (l : ℕ) + k
      · by_cases h2 : (l : ℕ) = (j : ℕ) + 1
        · simp [h1, h2]
        · simp [h1, h2]
      · simp [h1]
    rw [hsum]
    by_cases hmatch : (i : ℕ) = (j : ℕ) + (k + 1)
    · let l₀ : Fin Δ.segLen := ⟨(j : ℕ) + 1, by omega⟩
      rw [Finset.sum_eq_single l₀]
      · have hl₀ : (l₀ : ℕ) = (j : ℕ) + 1 := rfl
        simp [hmatch, hl₀, show (j : ℕ) + (k + 1) = (j : ℕ) + 1 + k by omega]
      · intro l _ hne
        simp [show ¬ ((i : ℕ) = (l : ℕ) + k ∧ (l : ℕ) = (j : ℕ) + 1) from
          fun ⟨_, hl⟩ ↦ hne (Fin.ext hl)]
      · exact fun habs ↦ False.elim (habs (Finset.mem_univ l₀))
    · rw [Finset.sum_eq_zero fun l _ ↦ ?_]
      · simp [hmatch]
      · simp [show ¬ ((i : ℕ) = (l : ℕ) + k ∧ (l : ℕ) = (j : ℕ) + 1) from
          fun ⟨h1, h2⟩ ↦ hmatch (by omega)]

/-- `segmentMonodromyMatrix ^ k = 0` holds if and only if `segLen ≤ k`. -/
theorem segmentMonodromyMatrix_pow_eq_zero_iff (Δ : ZelevinskySegment K) (k : ℕ) :
    Δ.segmentMonodromyMatrix ^ k = 0 ↔ Δ.segLen ≤ k := by
  constructor
  · intro hzero
    by_contra hlt
    push Not at hlt
    have hentry := congr_fun (congr_fun hzero ⟨k, hlt⟩) ⟨0, Δ.segLen_pos⟩
    rw [segmentMonodromyMatrix_pow_apply, Matrix.zero_apply] at hentry
    simp only [Nat.zero_add, ↓reduceIte] at hentry
    exact one_ne_zero hentry
  · intro hle
    ext i j
    rw [segmentMonodromyMatrix_pow_apply, Matrix.zero_apply]
    have hi := i.isLt
    simp [show (i : ℕ) ≠ (j : ℕ) + k by omega]

@[scoped simp]
theorem segmentMonodromyMatrix_pow_segLen (Δ : ZelevinskySegment K) :
    Δ.segmentMonodromyMatrix ^ Δ.segLen = 0 :=
  (Δ.segmentMonodromyMatrix_pow_eq_zero_iff Δ.segLen).mpr le_rfl

/-- Sharpness of nilpotency index: `segmentMonodromyMatrix ^ (segLen - 1)` is nonzero. -/
theorem segmentMonodromyMatrix_pow_pred_ne_zero (Δ : ZelevinskySegment K) :
    Δ.segmentMonodromyMatrix ^ (Δ.segLen - 1) ≠ 0 := by
  rw [ne_eq, segmentMonodromyMatrix_pow_eq_zero_iff]
  have hpos := Δ.segLen_pos
  omega

/-- Number of nonzero rows of an `m × n` matrix over `K`. -/
noncomputable def nonzeroRowCount {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin m ↦ A.row i ≠ 0).card

/-- Row `i` of `segmentMonodromyMatrix ^ k` is nonzero if and only if `k ≤ i`. -/
theorem row_segmentMonodromyMatrix_pow_ne_zero_iff (Δ : ZelevinskySegment K) (k : ℕ)
    (i : Fin Δ.segLen) : (Δ.segmentMonodromyMatrix ^ k).row i ≠ 0 ↔ k ≤ (i : ℕ) := by
  constructor
  · intro hne
    by_contra hlt
    push Not at hlt
    apply hne
    ext j
    simp only [Matrix.row_apply, Pi.zero_apply, segmentMonodromyMatrix_pow_apply]
    have hne_idx : (i : ℕ) ≠ (j : ℕ) + k := by omega
    simp [hne_idx]
  · intro hle hzero
    have hj := congr_fun hzero ⟨(i : ℕ) - k, by omega⟩
    simp only [Matrix.row_apply, Pi.zero_apply, segmentMonodromyMatrix_pow_apply] at hj
    have hidx : ((i : ℕ) - k) + k = (i : ℕ) := by omega
    simp only [hidx, ↓reduceIte] at hj
    exact one_ne_zero hj

/-- The number of nonzero rows of `segmentMonodromyMatrix ^ k` equals `segLen - k`. -/
theorem nonzeroRowCount_segmentMonodromyMatrix_pow (Δ : ZelevinskySegment K) (k : ℕ) :
    nonzeroRowCount (Δ.segmentMonodromyMatrix ^ k) = Δ.segLen - k := by
  classical
  unfold nonzeroRowCount
  have hfilter :
      (Finset.univ.filter fun i : Fin Δ.segLen ↦ (Δ.segmentMonodromyMatrix ^ k).row i ≠ 0) =
        Finset.univ.filter fun i : Fin Δ.segLen ↦ k ≤ (i : ℕ) := by
    ext i
    simp [row_segmentMonodromyMatrix_pow_ne_zero_iff]
  rw [hfilter]
  have hbij : (Finset.univ.filter fun i : Fin Δ.segLen ↦ k ≤ (i : ℕ)).card =
      (Finset.Ico k Δ.segLen).card := by
    refine Finset.card_bij (fun i _ ↦ (i : ℕ)) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
    · exact fun i hi ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩
    · exact fun a ha ↦ ⟨⟨a, (Finset.mem_Ico.mp ha).2⟩, by simp [(Finset.mem_Ico.mp ha).1], rfl⟩
  rw [hbij, Nat.card_Ico]

/-- Linear-algebraic `Matrix.rank` of `segmentMonodromyMatrix ^ k` equals `segLen - k`. -/
theorem rank_segmentMonodromyMatrix_pow (Δ : ZelevinskySegment K) (k : ℕ) :
    (Δ.segmentMonodromyMatrix ^ k).rank = Δ.segLen - k := by
  classical
  rw [Matrix.rank_eq_finrank_span_row]
  let r : ℕ := Δ.segLen - k
  let b : Fin r → (Fin Δ.segLen → K) := fun t ↦ Pi.single ⟨(t : ℕ), by omega⟩ (1 : K)
  have hb_row : ∀ t : Fin r,
      (Δ.segmentMonodromyMatrix ^ k).row ⟨(t : ℕ) + k, by omega⟩ = b t := by
    intro t
    ext j
    simp only [Matrix.row_apply, segmentMonodromyMatrix_pow_apply, b, Pi.single_apply]
    by_cases htj : (j : ℕ) = (t : ℕ)
    · have hij : (t : ℕ) + k = (j : ℕ) + k := by omega
      have hfin : j = ⟨(t : ℕ), by omega⟩ := Fin.ext htj
      simp [hij, hfin]
    · have hfin : j ≠ ⟨(t : ℕ), by omega⟩ := fun heq ↦ htj (congr_arg Fin.val heq)
      simp [Ne.symm htj, hfin]
  have hspan : Submodule.span K (Set.range (Δ.segmentMonodromyMatrix ^ k).row) =
      Submodule.span K (Set.range b) := by
    apply le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro v ⟨i, rfl⟩
      by_cases hki : k ≤ (i : ℕ)
      · let t : Fin r := ⟨(i : ℕ) - k, by omega⟩
        have hi_eq : (⟨(t : ℕ) + k, by omega⟩ : Fin Δ.segLen) = i :=
          Fin.ext (show ((i : ℕ) - k) + k = (i : ℕ) by omega)
        rw [← hi_eq, hb_row t]
        exact Submodule.subset_span ⟨t, rfl⟩
      · have hz : (Δ.segmentMonodromyMatrix ^ k).row i = 0 := by
          by_contra hne
          exact hki ((row_segmentMonodromyMatrix_pow_ne_zero_iff Δ k i).mp hne)
        exact hz.symm ▸ Submodule.zero_mem _
    · rintro v ⟨t, rfl⟩
      exact hb_row t ▸ Submodule.subset_span ⟨⟨(t : ℕ) + k, by omega⟩, rfl⟩
  have hlin : LinearIndependent K b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg t
    have heval := congr_fun hg ⟨(t : ℕ), by omega⟩
    simp only [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, b, Pi.single_apply,
      smul_eq_mul] at heval
    rw [Finset.sum_eq_single t] at heval
    · simpa using heval
    · intro s _ hst
      have hne : (⟨(t : ℕ), by omega⟩ : Fin Δ.segLen) ≠ ⟨(s : ℕ), by omega⟩ :=
        fun heq ↦ hst (Fin.ext (congr_arg Fin.val heq).symm)
      simp [hne]
    · exact fun habs ↦ False.elim (habs (Finset.mem_univ t))
  rw [hspan, finrank_span_eq_card hlin, Fintype.card_fin]

/-- For a rank-1 cuspidal segment (`cuspDim = 1`), the matrix rank of `segmentMonodromyMatrix ^ k`
agrees with `monodromyPowerRank Δ k`. -/
theorem rank_segmentMonodromyMatrix_pow_eq_monodromyPowerRank (Δ : ZelevinskySegment K)
    (h : Δ.cuspDim = 1) (k : ℕ) :
    (Δ.segmentMonodromyMatrix ^ k).rank = Δ.monodromyPowerRank k := by
  rw [rank_segmentMonodromyMatrix_pow, monodromyPowerRank, h, Nat.one_mul]

/-- Determinant of `segmentFrobMatrix` is always a unit in `K`. -/
theorem isUnit_det_segmentFrobMatrix (Δ : ZelevinskySegment K) :
    IsUnit Δ.segmentFrobMatrix.det := by
  rw [segmentFrobMatrix, Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Units.ne_zero _

/-- When `cuspDim = 1`, `det(segmentFrobMatrix)` equals `segmentDet`. -/
theorem det_segmentFrobMatrix (Δ : ZelevinskySegment K) (h : Δ.cuspDim = 1) :
    Δ.segmentFrobMatrix.det = (Δ.segmentDet : K) := by
  rw [segmentFrobMatrix, Matrix.det_diagonal, segmentDet_eq_prod_range, h]
  rw [Fin.prod_univ_eq_prod_range (fun j : ℕ ↦ ((Δ.baseEigen * Δ.qNorm ^ j : Kˣ) : K)) Δ.segLen]
  push_cast
  simp

/-- When `cuspDim = 1`, the matrix characteristic polynomial of `segmentFrobMatrix` equals
`segmentCharPoly`. -/
theorem charpoly_segmentFrobMatrix (Δ : ZelevinskySegment K) (h : Δ.cuspDim = 1) :
    Δ.segmentFrobMatrix.charpoly = Δ.segmentCharPoly := by
  rw [segmentFrobMatrix, Matrix.charpoly_diagonal, segmentCharPoly_eq_prod_range, h]
  rw [Fin.prod_univ_eq_prod_range
    (fun j : ℕ ↦ Polynomial.X - Polynomial.C ((Δ.baseEigen * Δ.qNorm ^ j : Kˣ) : K)) Δ.segLen]
  exact Finset.prod_congr rfl fun _ _ ↦ (pow_one _).symm

/-! ### Segment Contragredient, Twists, and Field Automorphisms -/

/-- Contragredient segment `Δ^\vee`, reversing `[α, ..., α q^{m - 1}]` to
`[(α q^{m - 1})⁻¹, ..., α⁻¹]`. -/
def contragredient (Δ : ZelevinskySegment K) : ZelevinskySegment K where
  cuspDim := Δ.cuspDim
  cuspDim_pos := Δ.cuspDim_pos
  segLen := Δ.segLen
  segLen_pos := Δ.segLen_pos
  baseEigen := (Δ.baseEigen * Δ.qNorm ^ (Δ.segLen - 1))⁻¹
  qNorm := Δ.qNorm

@[scoped simp]
theorem contragredient_involutive (Δ : ZelevinskySegment K) :
    Δ.contragredient.contragredient = Δ := by
  refine ZelevinskySegment.ext rfl rfl ?_ rfl
  simp only [contragredient]
  rw [mul_inv_rev, inv_inv, mul_comm Δ.baseEigen, inv_mul_cancel_left]

@[scoped simp]
theorem totalDim_contragredient (Δ : ZelevinskySegment K) :
    Δ.contragredient.totalDim = Δ.totalDim := rfl

@[scoped simp]
theorem monodromyPowerRank_contragredient (Δ : ZelevinskySegment K) (k : ℕ) :
    Δ.contragredient.monodromyPowerRank k = Δ.monodromyPowerRank k := rfl

/-- Frobenius eigenvalue multiset of `Δ.contragredient` is the elementwise inverse of
`Δ.frobEigenMultiset`. -/
theorem frobEigenMultiset_contragredient (Δ : ZelevinskySegment K) :
    Δ.contragredient.frobEigenMultiset = Δ.frobEigenMultiset.map Inv.inv := by
  unfold frobEigenMultiset
  rw [Multiset.map_bind]
  simp only [contragredient]
  have hrefl : (Finset.range Δ.segLen).val =
      (Finset.range Δ.segLen).val.map (fun j ↦ Δ.segLen - 1 - j) := by
    refine (Multiset.Nodup.ext (Finset.range Δ.segLen).nodup ?_).mpr fun a ↦ ?_
    · refine Multiset.Nodup.map_on (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_) (Finset.range Δ.segLen).nodup
      have h₁ := Finset.mem_range.mp hj₁
      have h₂ := Finset.mem_range.mp hj₂
      omega
    · rw [Multiset.mem_map]
      refine ⟨fun ha ↦ ?_, ?_⟩
      · have halt := Finset.mem_range.mp ha
        exact ⟨Δ.segLen - 1 - a, Finset.mem_range.mpr (by omega), by omega⟩
      · rintro ⟨j, hj, rfl⟩
        have hjlt := Finset.mem_range.mp hj
        have hpos := Δ.segLen_pos
        exact Finset.mem_range.mpr (by omega)
  conv_lhs => rw [hrefl]
  rw [Multiset.bind_map]
  refine Multiset.bind_congr fun j hj ↦ ?_
  have hjlt : j < Δ.segLen := Finset.mem_range.mp hj
  rw [Multiset.map_replicate]
  congr 1
  apply eq_inv_of_mul_eq_one_left
  calc
    (Δ.baseEigen * Δ.qNorm ^ (Δ.segLen - 1))⁻¹ * Δ.qNorm ^ (Δ.segLen - 1 - j) *
        (Δ.baseEigen * Δ.qNorm ^ j) =
        (Δ.baseEigen * Δ.qNorm ^ (Δ.segLen - 1))⁻¹ *
          (Δ.baseEigen * (Δ.qNorm ^ (Δ.segLen - 1 - j) * Δ.qNorm ^ j)) := by
          simp [mul_assoc, mul_comm, mul_left_comm]
    _ = (Δ.baseEigen * Δ.qNorm ^ (Δ.segLen - 1))⁻¹ *
          (Δ.baseEigen * Δ.qNorm ^ (Δ.segLen - 1)) := by
          rw [← pow_add, show Δ.segLen - 1 - j + j = Δ.segLen - 1 by omega]
    _ = 1 := inv_mul_cancel _

/-- Determinant of `Δ.contragredient` is the inverse `(Δ.segmentDet)⁻¹`. -/
theorem segmentDet_contragredient (Δ : ZelevinskySegment K) :
    Δ.contragredient.segmentDet = (Δ.segmentDet)⁻¹ := by
  unfold segmentDet
  rw [frobEigenMultiset_contragredient]
  induction Δ.frobEigenMultiset using Multiset.induction_on with
  | empty => simp
  | cons u s ih => rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, ih, mul_inv]

/-- Unramified character scalar twist `Δ ⊗ μ`, multiplying `baseEigen` by `μ ∈ Kˣ`. -/
def charTwist (Δ : ZelevinskySegment K) (μ : Kˣ) : ZelevinskySegment K :=
  ⟨Δ.cuspDim, Δ.cuspDim_pos, Δ.segLen, Δ.segLen_pos, Δ.baseEigen * μ, Δ.qNorm⟩

/-- Integer Tate power twist `Δ(c)`, scaling Frobenius eigenvalues by `qNorm ^ c`. -/
def tateTwist (Δ : ZelevinskySegment K) (c : ℤ) : ZelevinskySegment K :=
  Δ.charTwist (Δ.qNorm ^ c)

/-- Determinant of `Δ.charTwist μ` scales by `μ ^ totalDim`. -/
theorem segmentDet_charTwist (Δ : ZelevinskySegment K) (μ : Kˣ) :
    (Δ.charTwist μ).segmentDet = μ ^ Δ.totalDim * Δ.segmentDet := by
  rw [segmentDet_eq_pow_mul_qNorm_pow, segmentDet_eq_pow_mul_qNorm_pow]
  simp only [charTwist, totalDim]
  rw [mul_pow, mul_comm (Δ.baseEigen ^ (Δ.cuspDim * Δ.segLen)), mul_assoc]

/-- Contragredient commutes with `charTwist` by inverting the scalar `μ`. -/
theorem contragredient_charTwist (Δ : ZelevinskySegment K) (μ : Kˣ) :
    (Δ.charTwist μ).contragredient = Δ.contragredient.charTwist μ⁻¹ := by
  refine ZelevinskySegment.ext rfl rfl ?_ rfl
  simp only [contragredient, charTwist]
  calc
    (Δ.baseEigen * μ * Δ.qNorm ^ (Δ.segLen - 1))⁻¹ =
        ((Δ.baseEigen * Δ.qNorm ^ (Δ.segLen - 1)) * μ)⁻¹ := by simp [mul_assoc, mul_comm]
    _ = (Δ.baseEigen * Δ.qNorm ^ (Δ.segLen - 1))⁻¹ * μ⁻¹ := mul_inv _ _

/-- Action of a field automorphism `σ : K ≃+* K` on a segment `Δ`. -/
def mapAut (Δ : ZelevinskySegment K) (σ : K ≃+* K) : ZelevinskySegment K :=
  ⟨Δ.cuspDim, Δ.cuspDim_pos, Δ.segLen, Δ.segLen_pos,
    Units.map σ.toMonoidHom Δ.baseEigen, Units.map σ.toMonoidHom Δ.qNorm⟩

end ZelevinskySegment

/-! ### Bernstein-Zelevinsky Multisegment Parameters -/

/-- A Bernstein-Zelevinsky multisegment parameter for a general linear group over `K`, consisting
of a finite list of segments sharing a common local norm scalar `qNorm : Kˣ`. -/
structure LanglandsMultisegment (K : Type*) [Field K] where
  /-- Common local norm scalar `q ∈ Kˣ` across all constituent segments. -/
  qNorm : Kˣ
  /-- Constituent Bernstein-Zelevinsky segments. -/
  segments : List (ZelevinskySegment K)
  /-- Coherence condition aligning every constituent segment's `qNorm` with `M.qNorm`. -/
  same_qNorm : ∀ Δ ∈ segments, Δ.qNorm = qNorm

namespace LanglandsMultisegment

variable {K : Type*} [Field K]

/-- Extensionality for `LanglandsMultisegment`. -/
theorem ext {M₁ M₂ : LanglandsMultisegment K}
    (hq : M₁.qNorm = M₂.qNorm) (hs : M₁.segments = M₂.segments) : M₁ = M₂ := by
  rcases M₁ with ⟨q₁, s₁, _⟩
  rcases M₂ with ⟨q₂, s₂, _⟩
  subst hq hs
  rfl

/-- Permutation equivalence of multisegment parameters, identifying parameters with the same
`qNorm` whose segment lists are permutations of one another. -/
def ParamEquiv (M₁ M₂ : LanglandsMultisegment K) : Prop :=
  M₁.qNorm = M₂.qNorm ∧ M₁.segments.Perm M₂.segments

/-- Reflexivity of `ParamEquiv`. -/
theorem ParamEquiv.refl (M : LanglandsMultisegment K) : ParamEquiv M M :=
  ⟨rfl, List.Perm.refl M.segments⟩

/-- Symmetry of `ParamEquiv`. -/
theorem ParamEquiv.symm {M₁ M₂ : LanglandsMultisegment K} (h : ParamEquiv M₁ M₂) :
    ParamEquiv M₂ M₁ :=
  ⟨h.1.symm, h.2.symm⟩

/-- Transitivity of `ParamEquiv`. -/
theorem ParamEquiv.trans {M₁ M₂ M₃ : LanglandsMultisegment K}
    (h₁ : ParamEquiv M₁ M₂) (h₂ : ParamEquiv M₂ M₃) :
    ParamEquiv M₁ M₃ :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

/-- Parabolic direct sum of two multisegment parameters sharing the same `qNorm`. -/
def directSum (M₁ M₂ : LanglandsMultisegment K) (hq : M₁.qNorm = M₂.qNorm) :
    LanglandsMultisegment K where
  qNorm := M₁.qNorm
  segments := M₁.segments ++ M₂.segments
  same_qNorm := by
    intro Δ hΔ
    rcases List.mem_append.mp hΔ with h₁ | h₂
    · exact M₁.same_qNorm Δ h₁
    · exact (M₂.same_qNorm Δ h₂).trans hq.symm

/-- Ambient general linear group rank `n = ∑ Δ, totalDim Δ` of a multisegment parameter. -/
def rankN (M : LanglandsMultisegment K) : ℕ :=
  (M.segments.map ZelevinskySegment.totalDim).sum

/-- Invariance of `rankN` under `ParamEquiv`. -/
theorem ParamEquiv.rankN_eq {M₁ M₂ : LanglandsMultisegment K} (h : ParamEquiv M₁ M₂) :
    M₁.rankN = M₂.rankN :=
  (h.2.map ZelevinskySegment.totalDim).sum_eq

/-- Satake / Frobenius characteristic polynomial `∏ Δ, segmentCharPoly Δ` of `M`. -/
noncomputable def satakeCharPoly (M : LanglandsMultisegment K) : Polynomial K :=
  (M.segments.map ZelevinskySegment.segmentCharPoly).prod

/-- Invariance of `satakeCharPoly` under `ParamEquiv`. -/
theorem ParamEquiv.satakeCharPoly_eq {M₁ M₂ : LanglandsMultisegment K} (h : ParamEquiv M₁ M₂) :
    M₁.satakeCharPoly = M₂.satakeCharPoly :=
  (h.2.map ZelevinskySegment.segmentCharPoly).prod_eq

/-- `satakeCharPoly` is always monic. -/
theorem satakeCharPoly_monic (M : LanglandsMultisegment K) : M.satakeCharPoly.Monic := by
  unfold satakeCharPoly
  induction M.segments with
  | nil => exact Polynomial.monic_one
  | cons Δ tail ih =>
    rw [List.map_cons, List.prod_cons]
    exact Δ.segmentCharPoly_monic.mul ih

/-- Degree of `satakeCharPoly` equals `rankN`. -/
theorem natDegree_satakeCharPoly (M : LanglandsMultisegment K) :
    M.satakeCharPoly.natDegree = M.rankN := by
  unfold satakeCharPoly rankN
  have haux : ∀ l : List (ZelevinskySegment K),
      (l.map ZelevinskySegment.segmentCharPoly).prod.natDegree =
        (l.map ZelevinskySegment.totalDim).sum := by
    intro l
    induction l with
    | nil => simp
    | cons Δ tail ih =>
      have hmon_tail : (tail.map ZelevinskySegment.segmentCharPoly).prod.Monic := by
        clear ih
        induction tail with
        | nil => exact Polynomial.monic_one
        | cons Δ' _ iht =>
          rw [List.map_cons, List.prod_cons]
          exact Δ'.segmentCharPoly_monic.mul iht
      rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons,
        Δ.segmentCharPoly_monic.natDegree_mul hmon_tail, Δ.natDegree_segmentCharPoly, ih]
  exact haux M.segments

/-- Central character Frobenius determinant `∏ Δ, segmentDet Δ` of `M` in `Kˣ`. -/
def centralDet (M : LanglandsMultisegment K) : Kˣ :=
  (M.segments.map ZelevinskySegment.segmentDet).prod

/-- Invariance of `centralDet` under `ParamEquiv`. -/
theorem ParamEquiv.centralDet_eq {M₁ M₂ : LanglandsMultisegment K} (h : ParamEquiv M₁ M₂) :
    M₁.centralDet = M₂.centralDet :=
  (h.2.map ZelevinskySegment.segmentDet).prod_eq

/-- Constant term of `satakeCharPoly` equals `(-1)^{rankN} * centralDet`. -/
theorem eval_zero_satakeCharPoly (M : LanglandsMultisegment K) :
    M.satakeCharPoly.eval 0 = (-1 : K) ^ M.rankN * (M.centralDet : K) := by
  unfold satakeCharPoly rankN centralDet
  induction M.segments with
  | nil => simp
  | cons Δ tail ih =>
    rw [List.map_cons, List.prod_cons, Polynomial.eval_mul, Δ.eval_zero_segmentCharPoly, ih,
      List.map_cons, List.sum_cons, pow_add, List.map_cons, List.prod_cons, Units.val_mul]
    ring

/-- Nilpotent monodromy rank `rank(N ^ k) = ∑ Δ, monodromyPowerRank Δ k` of a multisegment `M`. -/
def monodromyRank (M : LanglandsMultisegment K) (k : ℕ) : ℕ :=
  (M.segments.map fun Δ ↦ Δ.monodromyPowerRank k).sum

@[scoped simp]
theorem monodromyRank_zero (M : LanglandsMultisegment K) :
    M.monodromyRank 0 = M.rankN := by
  simp [monodromyRank, rankN, ZelevinskySegment.monodromyPowerRank_zero]

/-- Invariance of `monodromyRank` under `ParamEquiv`. -/
theorem ParamEquiv.monodromyRank_eq {M₁ M₂ : LanglandsMultisegment K}
    (h : ParamEquiv M₁ M₂) (k : ℕ) :
    M₁.monodromyRank k = M₂.monodromyRank k :=
  (h.2.map fun Δ : ZelevinskySegment K ↦ Δ.monodromyPowerRank k).sum_eq

/-- Additivity and multiplicativity of spectral and monodromy invariants under `directSum`. -/
theorem invariants_directSum (M₁ M₂ : LanglandsMultisegment K)
    (hq : M₁.qNorm = M₂.qNorm) (k : ℕ) :
    (M₁.directSum M₂ hq).rankN = M₁.rankN + M₂.rankN ∧
      (M₁.directSum M₂ hq).satakeCharPoly = M₁.satakeCharPoly * M₂.satakeCharPoly ∧
      (M₁.directSum M₂ hq).centralDet = M₁.centralDet * M₂.centralDet ∧
      (M₁.directSum M₂ hq).monodromyRank k = M₁.monodromyRank k + M₂.monodromyRank k := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [rankN, directSum, List.map_append, List.sum_append]
  · simp [satakeCharPoly, directSum, List.map_append, List.prod_append]
  · simp [centralDet, directSum, List.map_append, List.prod_append]
  · simp [monodromyRank, directSum, List.map_append, List.sum_append]

private lemma list_sum_map_le {α : Type*} (l : List α) (f g : α → ℕ)
    (hfg : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a tail ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (hfg a List.mem_cons_self)
      (ih fun x hx ↦ hfg x (List.mem_cons_of_mem a hx))

/-- `monodromyRank M k` never exceeds `rankN M`. -/
theorem monodromyRank_le_rankN (M : LanglandsMultisegment K) (k : ℕ) :
    M.monodromyRank k ≤ M.rankN :=
  list_sum_map_le M.segments _ _ fun Δ _ ↦ Δ.monodromyPowerRank_le_totalDim k

/-- `k ↦ monodromyRank M k` is antitone. -/
theorem monodromyRank_antitone (M : LanglandsMultisegment K) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    M.monodromyRank k₂ ≤ M.monodromyRank k₁ :=
  list_sum_map_le M.segments _ _ fun Δ _ ↦ Δ.monodromyPowerRank_antitone h

/-- Global nilpotency bound: `monodromyRank M k = 0` whenever `rankN M ≤ k`. -/
theorem monodromyRank_eq_zero_of_rankN_le (M : LanglandsMultisegment K) {k : ℕ}
    (hk : M.rankN ≤ k) :
    M.monodromyRank k = 0 := by
  unfold monodromyRank
  rw [List.sum_eq_zero_iff]
  intro x hx
  rcases List.mem_map.mp hx with ⟨Δ, hΔ, rfl⟩
  rw [ZelevinskySegment.monodromyPowerRank_eq_zero_iff]
  have hle_sum : Δ.totalDim ≤ M.rankN :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨Δ, hΔ, rfl⟩)
  exact le_trans Δ.segLen_le_totalDim (le_trans hle_sum hk)

/-- Dimension `∑ Δ, cuspDim Δ` of the monodromy kernel `ker(N)` on `M`. -/
def monodromyKernelDim (M : LanglandsMultisegment K) : ℕ :=
  (M.segments.map ZelevinskySegment.cuspDim).sum

/-- `monodromyKernelDim` never exceeds `rankN`. -/
theorem monodromyKernelDim_le_rankN (M : LanglandsMultisegment K) :
    M.monodromyKernelDim ≤ M.rankN :=
  list_sum_map_le M.segments _ _ fun Δ _ ↦ Nat.le_mul_of_pos_right Δ.cuspDim Δ.segLen_pos

/-- Tame monodromy conductor defect `rankN - monodromyKernelDim`, measuring the drop in
monodromy-invariant dimension caused by nontrivial Jordan blocks. -/
def swanMonodromyDrop (M : LanglandsMultisegment K) : ℕ :=
  M.rankN - M.monodromyKernelDim

/-- Rank-nullity identity `monodromyRank M 1 + monodromyKernelDim M = rankN M`. -/
theorem monodromyRank_one_add_monodromyKernelDim (M : LanglandsMultisegment K) :
    M.monodromyRank 1 + M.monodromyKernelDim = M.rankN := by
  unfold monodromyRank monodromyKernelDim rankN
  induction M.segments with
  | nil => simp
  | cons Δ tail ih =>
    simp only [List.map_cons, List.sum_cons]
    calc
      (Δ.monodromyPowerRank 1 + (List.map (fun x ↦ x.monodromyPowerRank 1) tail).sum) +
          (Δ.cuspDim + (List.map ZelevinskySegment.cuspDim tail).sum) =
          (Δ.monodromyPowerRank 1 + Δ.cuspDim) +
            ((List.map (fun x ↦ x.monodromyPowerRank 1) tail).sum +
              (List.map ZelevinskySegment.cuspDim tail).sum) := by omega
      _ = Δ.totalDim + (List.map ZelevinskySegment.totalDim tail).sum := by
        rw [Δ.monodromyPowerRank_one_add_cuspDim, ih]

/-- First monodromy rank equals `rankN M - ∑ Δ, cuspDim Δ` (`swanMonodromyDrop`). -/
theorem swanMonodromyDrop_eq_monodromyRank_one (M : LanglandsMultisegment K) :
    M.swanMonodromyDrop = M.monodromyRank 1 := by
  unfold swanMonodromyDrop
  have h := M.monodromyRank_one_add_monodromyKernelDim
  omega

/-- Invariance of `swanMonodromyDrop` under `ParamEquiv`. -/
theorem ParamEquiv.swanMonodromyDrop_eq {M₁ M₂ : LanglandsMultisegment K}
    (h : ParamEquiv M₁ M₂) :
    M₁.swanMonodromyDrop = M₂.swanMonodromyDrop := by
  rw [swanMonodromyDrop_eq_monodromyRank_one, swanMonodromyDrop_eq_monodromyRank_one,
    h.monodromyRank_eq 1]

/-! ### Unramified Criterion and Second-Difference Young Diagram Recovery -/

/-- A multisegment parameter is unramified (purely semisimple on Weil-Deligne monodromy) when
every constituent Bernstein-Zelevinsky segment has length `1`. -/
def IsUnramifiedParam (M : LanglandsMultisegment K) : Prop :=
  ∀ Δ ∈ M.segments, Δ.segLen = 1

/-- Invariance of `IsUnramifiedParam` under `ParamEquiv`. -/
theorem ParamEquiv.isUnramifiedParam_iff {M₁ M₂ : LanglandsMultisegment K}
    (h : ParamEquiv M₁ M₂) :
    M₁.IsUnramifiedParam ↔ M₂.IsUnramifiedParam :=
  ⟨fun h₁ Δ hΔ ↦ h₁ Δ (h.2.symm.subset hΔ), fun h₂ Δ hΔ ↦ h₂ Δ (h.2.subset hΔ)⟩

/-- Fundamental unramified criterion: every segment of `M` has length `1` if and only if the
first monodromy rank `M.monodromyRank 1` vanishes. -/
theorem isUnramified_iff_monodromyRank_one_eq_zero (M : LanglandsMultisegment K) :
    M.IsUnramifiedParam ↔ M.monodromyRank 1 = 0 := by
  unfold IsUnramifiedParam monodromyRank
  rw [List.sum_eq_zero_iff]
  constructor
  · intro hunr x hx
    rcases List.mem_map.mp hx with ⟨Δ, hΔ, rfl⟩
    exact Δ.monodromyPowerRank_one_eq_zero_iff.mpr (hunr Δ hΔ)
  · intro hzero Δ hΔ
    have hx : Δ.monodromyPowerRank 1 ∈ M.segments.map (fun s ↦ s.monodromyPowerRank 1) :=
      List.mem_map.mpr ⟨Δ, hΔ, rfl⟩
    exact Δ.monodromyPowerRank_one_eq_zero_iff.mp (hzero _ hx)

/-- Equivalent higher-power unramified characterization: `M` is unramified if and only if
`M.monodromyRank k = 0` for all `k ≥ 1`. -/
theorem isUnramified_iff_forall_monodromyRank_eq_zero (M : LanglandsMultisegment K) :
    M.IsUnramifiedParam ↔ ∀ k : ℕ, 1 ≤ k → M.monodromyRank k = 0 := by
  rw [isUnramified_iff_monodromyRank_one_eq_zero]
  refine ⟨fun h1 k hk ↦ ?_, fun hall ↦ hall 1 le_rfl⟩
  have hle : M.monodromyRank k ≤ M.monodromyRank 1 := M.monodromyRank_antitone hk
  omega

/-- `M` is unramified if and only if its tame monodromy conductor drop vanishes. -/
theorem isUnramified_iff_swanMonodromyDrop_eq_zero (M : LanglandsMultisegment K) :
    M.IsUnramifiedParam ↔ M.swanMonodromyDrop = 0 := by
  rw [swanMonodromyDrop_eq_monodromyRank_one, isUnramified_iff_monodromyRank_one_eq_zero]

private lemma list_sum_map_sub {α : Type*} (l : List α) (f g : α → ℕ)
    (h : ∀ x ∈ l, g x ≤ f x) :
    (l.map f).sum - (l.map g).sum = (l.map fun x ↦ f x - g x).sum := by
  induction l with
  | nil => simp
  | cons a tail ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha : g a ≤ f a := h a List.mem_cons_self
    have htail : (tail.map g).sum ≤ (tail.map f).sum :=
      list_sum_map_le tail g f fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    have hi := ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    omega

/-- Weighted second finite difference of `monodromyRank`: for arbitrary supercuspidal ranks, the
second finite difference at `k ≥ 1` recovers the total supercuspidal dimension of segments of
exact length `k`. -/
theorem weighted_partition_recovered_from_monodromyRanks (M : LanglandsMultisegment K)
    {k : ℕ} (hk : 1 ≤ k) :
    (M.monodromyRank (k - 1) - M.monodromyRank k) -
        (M.monodromyRank k - M.monodromyRank (k + 1)) =
      ((M.segments.filter fun Δ ↦ Δ.segLen == k).map ZelevinskySegment.cuspDim).sum := by
  unfold monodromyRank
  rw [list_sum_map_sub M.segments _ _ (fun Δ _ ↦ Δ.monodromyPowerRank_antitone (Nat.sub_le k 1)),
    list_sum_map_sub M.segments _ _ (fun Δ _ ↦ Δ.monodromyPowerRank_antitone (Nat.le_succ k))]
  have hmono : ∀ Δ ∈ M.segments, Δ.monodromyPowerRank k - Δ.monodromyPowerRank (k + 1) ≤
      Δ.monodromyPowerRank (k - 1) - Δ.monodromyPowerRank k := by
    intro Δ _
    have hs1 := Δ.first_diff_monodromyPowerRank hk
    have hs2 := Δ.first_diff_monodromyPowerRank (by omega : 1 ≤ k + 1)
    change Δ.monodromyPowerRank k - Δ.monodromyPowerRank (k + 1) =
      if k + 1 ≤ Δ.segLen then Δ.cuspDim else 0 at hs2
    rw [hs1, hs2]
    by_cases ha : k ≤ Δ.segLen
    · by_cases hb : k + 1 ≤ Δ.segLen
      · simp [ha, hb]
      · simp [ha, hb]
    · simp [ha, show ¬ k + 1 ≤ Δ.segLen by omega]
  rw [list_sum_map_sub M.segments _ _ hmono,
    List.map_congr_left fun Δ _ ↦ Δ.second_diff_monodromyPowerRank hk]
  induction M.segments with
  | nil => simp
  | cons Δ tail ih =>
    by_cases heq : Δ.segLen = k
    · simp [heq, ih]
    · simp [heq, ih]

/-- Second-difference Young diagram recovery: for any multisegment `M` whose segments all have
rank-1 cuspidal support (`cuspDim = 1`), the second finite difference of `monodromyRank` at
`k ≥ 1` equals the exact multiplicity of segments of length `k` in `M`. -/
theorem partition_recovered_from_monodromyRanks (M : LanglandsMultisegment K)
    (hcusp : ∀ Δ ∈ M.segments, Δ.cuspDim = 1) {k : ℕ} (hk : 1 ≤ k) :
    (M.monodromyRank (k - 1) - M.monodromyRank k) -
        (M.monodromyRank k - M.monodromyRank (k + 1)) =
      M.segments.countP (fun Δ ↦ Δ.segLen == k) := by
  rw [weighted_partition_recovered_from_monodromyRanks M hk]
  have haux : ∀ l : List (ZelevinskySegment K), (∀ Δ ∈ l, Δ.cuspDim = 1) →
      ((l.filter fun Δ ↦ Δ.segLen == k).map ZelevinskySegment.cuspDim).sum =
        l.countP (fun Δ ↦ Δ.segLen == k) := by
    intro l hl
    induction l with
    | nil => simp
    | cons Δ tail ih =>
      have htail := fun Δ' hΔ' ↦ hl Δ' (List.mem_cons_of_mem Δ hΔ')
      by_cases hpred : (Δ.segLen == k) = true
      · simp [hpred, hl Δ List.mem_cons_self, ih htail, Nat.add_comm]
      · simp [hpred, ih htail]
  exact haux M.segments hcusp

/-- Two rank-1 cuspidal multisegments with identical monodromy rank sequences have identical
multiplicities of segments of every length `k`. -/
theorem countP_segLen_eq_of_monodromyRank_eq {M₁ M₂ : LanglandsMultisegment K}
    (hc₁ : ∀ Δ ∈ M₁.segments, Δ.cuspDim = 1)
    (hc₂ : ∀ Δ ∈ M₂.segments, Δ.cuspDim = 1)
    (hrank : ∀ j : ℕ, M₁.monodromyRank j = M₂.monodromyRank j) (k : ℕ) :
    M₁.segments.countP (fun Δ ↦ Δ.segLen == k) =
      M₂.segments.countP (fun Δ ↦ Δ.segLen == k) := by
  cases k with
  | zero =>
    have hz₁ : M₁.segments.countP (fun Δ ↦ Δ.segLen == 0) = 0 := by
      rw [List.countP_eq_zero]
      intro Δ _
      simp [Nat.ne_of_gt Δ.segLen_pos]
    have hz₂ : M₂.segments.countP (fun Δ ↦ Δ.segLen == 0) = 0 := by
      rw [List.countP_eq_zero]
      intro Δ _
      simp [Nat.ne_of_gt Δ.segLen_pos]
    rw [hz₁, hz₂]
  | succ m =>
    have hm : 1 ≤ m + 1 := Nat.succ_pos m
    rw [← partition_recovered_from_monodromyRanks M₁ hc₁ hm,
      ← partition_recovered_from_monodromyRanks M₂ hc₂ hm]
    simp only [Nat.add_sub_cancel, hrank]

/-! ### Multisegment Contragredient, Tate Normalization, and Conjugate Self-Duality -/

/-- Contragredient multisegment `M^\vee`, applying `ZelevinskySegment.contragredient` to every
constituent segment. -/
def contragredient (M : LanglandsMultisegment K) : LanglandsMultisegment K :=
  ⟨M.qNorm, M.segments.map ZelevinskySegment.contragredient, by
    intro Δ hΔ
    rcases List.mem_map.mp hΔ with ⟨Δ₀, hΔ₀, rfl⟩
    exact M.same_qNorm Δ₀ hΔ₀⟩

@[scoped simp]
theorem contragredient_involutive (M : LanglandsMultisegment K) :
    M.contragredient.contragredient = M := by
  refine LanglandsMultisegment.ext rfl ?_
  simp [contragredient, List.map_map, Function.comp_def,
    ZelevinskySegment.contragredient_involutive]

@[scoped simp]
theorem rankN_contragredient (M : LanglandsMultisegment K) :
    M.contragredient.rankN = M.rankN := by
  simp [rankN, contragredient, List.map_map, Function.comp_def,
    ZelevinskySegment.totalDim_contragredient]

/-- Monodromy power ranks are invariant under `contragredient`. -/
theorem monodromyRank_contragredient (M : LanglandsMultisegment K) (k : ℕ) :
    M.contragredient.monodromyRank k = M.monodromyRank k := by
  simp [monodromyRank, contragredient, List.map_map, Function.comp_def,
    ZelevinskySegment.monodromyPowerRank_contragredient]

/-- Central determinant of `M.contragredient` equals `(M.centralDet)⁻¹`. -/
theorem centralDet_contragredient (M : LanglandsMultisegment K) :
    M.contragredient.centralDet = (M.centralDet)⁻¹ := by
  unfold centralDet contragredient
  simp only [List.map_map, Function.comp_def, ZelevinskySegment.segmentDet_contragredient]
  induction M.segments with
  | nil => simp
  | cons _ tail ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ih, mul_inv]

/-- `contragredient` preserves `IsUnramifiedParam`. -/
theorem isUnramifiedParam_contragredient_iff (M : LanglandsMultisegment K) :
    M.contragredient.IsUnramifiedParam ↔ M.IsUnramifiedParam := by
  rw [isUnramified_iff_monodromyRank_one_eq_zero, isUnramified_iff_monodromyRank_one_eq_zero,
    monodromyRank_contragredient]

/-- `ParamEquiv` is preserved under `contragredient`. -/
theorem ParamEquiv.contragredient {M₁ M₂ : LanglandsMultisegment K} (h : ParamEquiv M₁ M₂) :
    ParamEquiv M₁.contragredient M₂.contragredient :=
  ⟨h.1, h.2.map ZelevinskySegment.contragredient⟩

/-- Unramified character twist `M ⊗ μ`, scaling every segment's `baseEigen` by `μ ∈ Kˣ`. -/
def charTwist (M : LanglandsMultisegment K) (μ : Kˣ) : LanglandsMultisegment K :=
  ⟨M.qNorm, M.segments.map fun Δ ↦ Δ.charTwist μ, by
    intro Δ hΔ
    rcases List.mem_map.mp hΔ with ⟨Δ₀, hΔ₀, rfl⟩
    exact M.same_qNorm Δ₀ hΔ₀⟩

/-- Integer Tate twist `M(c)`, scaling every segment's Frobenius eigenvalues by `M.qNorm ^ c`. -/
def tateTwist (M : LanglandsMultisegment K) (c : ℤ) : LanglandsMultisegment K :=
  M.charTwist (M.qNorm ^ c)

/-- Composition law `(M ⊗ μ₁) ⊗ μ₂ = M ⊗ (μ₁ * μ₂)`. -/
theorem charTwist_charTwist (M : LanglandsMultisegment K) (μ₁ μ₂ : Kˣ) :
    (M.charTwist μ₁).charTwist μ₂ = M.charTwist (μ₁ * μ₂) := by
  refine LanglandsMultisegment.ext rfl ?_
  simp only [charTwist, List.map_map]
  exact List.map_congr_left fun _ _ ↦ ZelevinskySegment.ext rfl rfl (mul_assoc _ _ _) rfl

/-- Additive composition law for integer Tate twists. -/
theorem tateTwist_tateTwist (M : LanglandsMultisegment K) (c₁ c₂ : ℤ) :
    (M.tateTwist c₁).tateTwist c₂ = M.tateTwist (c₁ + c₂) := by
  unfold tateTwist
  have hq : (M.charTwist (M.qNorm ^ c₁)).qNorm = M.qNorm := rfl
  rw [hq, charTwist_charTwist, ← zpow_add]

/-- `charTwist` preserves `rankN` and `monodromyRank` at every power `k`. -/
theorem rankN_and_monodromyRank_charTwist (M : LanglandsMultisegment K) (μ : Kˣ) (k : ℕ) :
    (M.charTwist μ).rankN = M.rankN ∧
      (M.charTwist μ).monodromyRank k = M.monodromyRank k := by
  refine ⟨?_, ?_⟩
  · simp only [rankN, charTwist, List.map_map]
    rfl
  · simp only [monodromyRank, charTwist, List.map_map]
    rfl

/-- Central determinant under `charTwist μ` scales by `μ ^ rankN`. -/
theorem centralDet_charTwist (M : LanglandsMultisegment K) (μ : Kˣ) :
    (M.charTwist μ).centralDet = μ ^ M.rankN * M.centralDet := by
  unfold centralDet rankN charTwist
  simp only [List.map_map, Function.comp_def, ZelevinskySegment.segmentDet_charTwist]
  induction M.segments with
  | nil => simp
  | cons _ tail ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons, pow_add,
      List.map_cons, List.prod_cons]
    simp [mul_assoc, mul_comm, mul_left_comm]

/-- `ParamEquiv` is preserved under `charTwist`. -/
theorem ParamEquiv.charTwist {M₁ M₂ : LanglandsMultisegment K} (h : ParamEquiv M₁ M₂) (μ : Kˣ) :
    ParamEquiv (M₁.charTwist μ) (M₂.charTwist μ) :=
  ⟨h.1, h.2.map fun Δ : ZelevinskySegment K ↦ Δ.charTwist μ⟩

/-- Contragredient of `M.charTwist μ` equals `M.contragredient.charTwist μ⁻¹`. -/
theorem contragredient_charTwist (M : LanglandsMultisegment K) (μ : Kˣ) :
    (M.charTwist μ).contragredient = M.contragredient.charTwist μ⁻¹ := by
  refine LanglandsMultisegment.ext rfl ?_
  simp [contragredient, charTwist, List.map_map, Function.comp_def,
    ZelevinskySegment.contragredient_charTwist]

/-- Contragredient of an integer Tate twist equals `M.contragredient.tateTwist (-c)`. -/
theorem contragredient_tateTwist (M : LanglandsMultisegment K) (c : ℤ) :
    (M.tateTwist c).contragredient = M.contragredient.tateTwist (-c) := by
  unfold tateTwist
  rw [contragredient_charTwist, zpow_neg]
  rfl

/-- Arithmetic `rec_{E_v}` Tate normalization of `M` with respect to a chosen half-norm scalar
`qHalf : Kˣ` (`qHalf ^ 2 = M.qNorm`), shifting Frobenius eigenvalues by `qHalf ^ (1 - rankN)`. -/
def arithTateNormalize (M : LanglandsMultisegment K) (qHalf : Kˣ) : LanglandsMultisegment K :=
  M.charTwist (qHalf ^ (1 - (M.rankN : ℤ)))

/-- Polarization duality under arithmetic `rec_{E_v}` normalization: when `qHalf ^ 2 = M.qNorm`,
the normalized contragredient equals the contragredient of the normalized parameter twisted by
`1 - rankN`. -/
theorem arithTateNormalize_contragredient (M : LanglandsMultisegment K) (qHalf : Kˣ)
    (hq : qHalf ^ 2 = M.qNorm) :
    M.contragredient.arithTateNormalize qHalf =
      (M.arithTateNormalize qHalf).contragredient.tateTwist (1 - (M.rankN : ℤ)) := by
  unfold arithTateNormalize tateTwist
  rw [rankN_contragredient, contragredient_charTwist]
  have hqn : (M.contragredient.charTwist ((qHalf ^ (1 - (M.rankN : ℤ)))⁻¹)).qNorm = M.qNorm := rfl
  rw [hqn, charTwist_charTwist, ← hq]
  congr 1
  have hsq : (qHalf ^ (2 : ℕ)) ^ (1 - (M.rankN : ℤ)) = qHalf ^ (2 * (1 - (M.rankN : ℤ))) := by
    rw [← zpow_natCast qHalf 2, ← zpow_mul]
    rfl
  rw [hsq, ← zpow_neg, ← zpow_add]
  congr 1
  omega

/-- Coefficient field automorphism action on `M` when `σ` fixes `M.qNorm`. -/
def mapAut (M : LanglandsMultisegment K) (σ : K ≃+* K)
    (hσ : Units.map σ.toMonoidHom M.qNorm = M.qNorm) : LanglandsMultisegment K :=
  ⟨M.qNorm, M.segments.map fun Δ ↦ Δ.mapAut σ, by
    intro Δ hΔ
    rcases List.mem_map.mp hΔ with ⟨Δ₀, hΔ₀, rfl⟩
    simp only [ZelevinskySegment.mapAut]
    rw [M.same_qNorm Δ₀ hΔ₀, hσ]⟩

/-- Conjugate self-duality up to an unramified character scalar `μ ∈ Kˣ` relative to a field
automorphism `σ : K ≃+* K` fixing `M.qNorm`. -/
def IsConjugateSelfDualUpTo (M : LanglandsMultisegment K) (σ : K ≃+* K)
    (hσ : Units.map σ.toMonoidHom M.qNorm = M.qNorm) (μ : Kˣ) : Prop :=
  ParamEquiv (M.mapAut σ hσ) (M.contragredient.charTwist μ)

/-- Self-duality up to an unramified character scalar `μ ∈ Kˣ`. -/
def IsSelfDualUpTo (M : LanglandsMultisegment K) (μ : Kˣ) : Prop :=
  ParamEquiv M (M.contragredient.charTwist μ)

/-- If `M` is conjugate self-dual up to `μ` and `σ` fixes `qHalf`, then `M.arithTateNormalize qHalf`
is conjugate self-dual up to `μ * M.qNorm ^ (1 - rankN)`. -/
theorem isConjugateSelfDualUpTo_arithTateNormalize (M : LanglandsMultisegment K)
    (σ : K ≃+* K) (hσ : Units.map σ.toMonoidHom M.qNorm = M.qNorm)
    (qHalf : Kˣ) (hq : qHalf ^ 2 = M.qNorm)
    (hσHalf : Units.map σ.toMonoidHom qHalf = qHalf) {μ : Kˣ}
    (hdual : M.IsConjugateSelfDualUpTo σ hσ μ) :
    (M.arithTateNormalize qHalf).IsConjugateSelfDualUpTo σ hσ
      (μ * M.qNorm ^ (1 - (M.rankN : ℤ))) := by
  unfold IsConjugateSelfDualUpTo arithTateNormalize
  have hmap : (M.charTwist (qHalf ^ (1 - (M.rankN : ℤ)))).mapAut σ hσ =
      (M.mapAut σ hσ).charTwist (qHalf ^ (1 - (M.rankN : ℤ))) := by
    refine LanglandsMultisegment.ext rfl ?_
    simp only [mapAut, charTwist, List.map_map]
    refine List.map_congr_left fun Δ _ ↦ ZelevinskySegment.ext rfl rfl ?_ rfl
    simp only [Function.comp_apply, ZelevinskySegment.mapAut, ZelevinskySegment.charTwist,
      map_mul, map_zpow]
    rw [hσHalf]
  rw [hmap, contragredient_charTwist, charTwist_charTwist]
  have htwist := hdual.charTwist (qHalf ^ (1 - (M.rankN : ℤ)))
  rw [charTwist_charTwist] at htwist
  convert htwist using 2
  rw [← hq]
  have hsq : (qHalf ^ (2 : ℕ)) ^ (1 - (M.rankN : ℤ)) = qHalf ^ (2 * (1 - (M.rankN : ℤ))) := by
    rw [← zpow_natCast qHalf 2, ← zpow_mul]
    rfl
  rw [hsq, mul_comm _ (μ * _), mul_assoc, ← zpow_neg, ← zpow_add]
  rw [show 2 * (1 - (M.rankN : ℤ)) + -(1 - (M.rankN : ℤ)) = 1 - (M.rankN : ℤ) by omega]

end LanglandsMultisegment

/-! ### Ground Producers and Sharpness Counterexamples -/

section ProducersAndSharpness

variable {K : Type*} [Field K]

/-- Rank-1 unramified character segment `[α]` (`cuspDim = 1`, `segLen = 1`). -/
def unramifiedCharSegment (qNorm α : Kˣ) : ZelevinskySegment K :=
  ⟨1, Nat.one_pos, 1, Nat.one_pos, α, qNorm⟩

/-- Generalized Steinberg segment `Sp_n(α) = [α, α q, ..., α q^{n - 1}]` (`cuspDim = 1`). -/
def steinbergSegment (qNorm α : Kˣ) (n : ℕ) (hn : 0 < n) : ZelevinskySegment K :=
  ⟨1, Nat.one_pos, n, hn, α, qNorm⟩

/-- Higher-rank supercuspidal segment `Sp_m(ρ)` of cuspidal rank `d` and length `m`. -/
def supercuspidalSpSegment (qNorm α : Kˣ) (d m : ℕ) (hd : 0 < d) (hm : 0 < m) :
    ZelevinskySegment K :=
  ⟨d, hd, m, hm, α, qNorm⟩

/-- Unramified principal series multisegment attached to a list of Satake parameters `α`. -/
def principalSeries (qNorm : Kˣ) (α : List Kˣ) : LanglandsMultisegment K where
  qNorm := qNorm
  segments := α.map (unramifiedCharSegment qNorm)
  same_qNorm := by
    intro Δ hΔ
    rcases List.mem_map.mp hΔ with ⟨_, _, rfl⟩
    rfl

/-- Rank, unramifiedness, Satake polynomial, and central determinant of `principalSeries`. -/
theorem invariants_principalSeries (qNorm : Kˣ) (α : List Kˣ) :
    (principalSeries qNorm α).rankN = α.length ∧
      (principalSeries qNorm α).IsUnramifiedParam ∧
      (principalSeries qNorm α).monodromyRank 1 = 0 ∧
      (principalSeries qNorm α).satakeCharPoly =
        (α.map fun a : Kˣ ↦ Polynomial.X - Polynomial.C (a : K)).prod ∧
      (principalSeries qNorm α).centralDet = α.prod := by
  have hunr : (principalSeries qNorm α).IsUnramifiedParam := by
    intro Δ hΔ
    rcases List.mem_map.mp hΔ with ⟨_, _, rfl⟩
    rfl
  refine ⟨?_, hunr,
    (LanglandsMultisegment.isUnramified_iff_monodromyRank_one_eq_zero _).mp hunr, ?_, ?_⟩
  · unfold LanglandsMultisegment.rankN principalSeries
    rw [List.map_map]
    have h1 : (ZelevinskySegment.totalDim ∘ unramifiedCharSegment qNorm) = fun _ : Kˣ ↦ 1 := rfl
    simp [h1]
  · unfold LanglandsMultisegment.satakeCharPoly principalSeries
    rw [List.map_map]
    congr 1
    ext a
    simp [unramifiedCharSegment, ZelevinskySegment.segmentCharPoly,
      ZelevinskySegment.frobEigenMultiset]
  · unfold LanglandsMultisegment.centralDet principalSeries
    rw [List.map_map]
    congr 1
    ext a
    simp [unramifiedCharSegment, ZelevinskySegment.segmentDet,
      ZelevinskySegment.frobEigenMultiset]

/-- Generalized Steinberg multisegment consisting of a single `steinbergSegment` of length `n`. -/
def generalizedSteinberg (qNorm α : Kˣ) (n : ℕ) (hn : 0 < n) : LanglandsMultisegment K where
  qNorm := qNorm
  segments := [steinbergSegment qNorm α n hn]
  same_qNorm := by
    intro Δ hΔ
    rcases List.mem_singleton.mp hΔ with rfl
    rfl

/-- Rank and monodromy profile of `generalizedSteinberg qNorm α n hn`. -/
theorem monodromyRank_generalizedSteinberg (qNorm α : Kˣ) (n : ℕ) (hn : 0 < n) (k : ℕ) :
    (generalizedSteinberg qNorm α n hn).rankN = n ∧
      (generalizedSteinberg qNorm α n hn).monodromyRank k = n - k :=
  ⟨by simp [LanglandsMultisegment.rankN, generalizedSteinberg, steinbergSegment,
      ZelevinskySegment.totalDim],
   by simp [LanglandsMultisegment.monodromyRank, generalizedSteinberg, steinbergSegment,
      ZelevinskySegment.monodromyPowerRank]⟩

/-- Self-duality up to `μ` for `generalizedSteinberg` holds iff `α ^ 2 * q ^ (n - 1) = μ`. -/
theorem isSelfDualUpTo_generalizedSteinberg_iff (qNorm α μ : Kˣ) (n : ℕ) (hn : 0 < n) :
    (generalizedSteinberg qNorm α n hn).IsSelfDualUpTo μ ↔ α ^ 2 * qNorm ^ (n - 1) = μ := by
  unfold LanglandsMultisegment.IsSelfDualUpTo LanglandsMultisegment.ParamEquiv
  simp only [generalizedSteinberg, LanglandsMultisegment.contragredient,
    LanglandsMultisegment.charTwist, List.map, List.perm_singleton, List.cons.injEq, and_true,
    true_and]
  constructor
  · intro heq
    have hb : α = (α * qNorm ^ (n - 1))⁻¹ * μ := congr_arg ZelevinskySegment.baseEigen heq
    calc
      α ^ 2 * qNorm ^ (n - 1) = α * (α * qNorm ^ (n - 1)) := by rw [sq, mul_assoc]
      _ = ((α * qNorm ^ (n - 1))⁻¹ * μ) * (α * qNorm ^ (n - 1)) := by rw [← hb]
      _ = μ := by rw [mul_right_comm, inv_mul_cancel, one_mul]
  · intro hμ
    refine ZelevinskySegment.ext rfl rfl ?_ rfl
    simp only [steinbergSegment, ZelevinskySegment.charTwist, ZelevinskySegment.contragredient]
    rw [← hμ]
    calc
      α = (α * qNorm ^ (n - 1))⁻¹ * ((α * qNorm ^ (n - 1)) * α) := by rw [inv_mul_cancel_left]
      _ = (α * qNorm ^ (n - 1))⁻¹ * (α ^ 2 * qNorm ^ (n - 1)) := by
        congr 1
        rw [sq]
        simp [mul_assoc, mul_comm]

/-- Parabolic mixed `GL_3` parameter `[α, α q] ⊞ [β]` combining `Sp_2(α)` with `[β]`. -/
def spehOrParabolicMixed (qNorm α β : Kˣ) : LanglandsMultisegment K :=
  ⟨qNorm, [steinbergSegment qNorm α 2 (by decide), unramifiedCharSegment qNorm β], by
    intro Δ hΔ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hΔ
    rcases hΔ with rfl | rfl
    · rfl
    · rfl⟩

/-- Exact invariants of `spehOrParabolicMixed`: `rankN = 3`, `monodromyRank 1 = 1`, and
`monodromyRank 2 = 0`. -/
theorem invariants_spehOrParabolicMixed (qNorm α β : Kˣ) :
    (spehOrParabolicMixed qNorm α β).rankN = 3 ∧
      (spehOrParabolicMixed qNorm α β).monodromyRank 1 = 1 ∧
      (spehOrParabolicMixed qNorm α β).monodromyRank 2 = 0 ∧
      ¬ (spehOrParabolicMixed qNorm α β).IsUnramifiedParam := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  rw [LanglandsMultisegment.isUnramified_iff_monodromyRank_one_eq_zero]
  exact Nat.one_ne_zero

/-- Sharpness counterexample 1 (`GL_2` Satake collision): the unramified principal series
`[α] ⊞ [α q]` and the ramified Steinberg parameter `[α, α q]` have identical `satakeCharPoly` and
identical `centralDet`, yet differ at `monodromyRank 1` (`0` vs `1`) and are not equivalent. -/
theorem same_satake_poly_distinct_multisegments (qNorm α : Kˣ) :
    (principalSeries qNorm [α, α * qNorm]).satakeCharPoly =
        (generalizedSteinberg qNorm α 2 (by decide)).satakeCharPoly ∧
      (principalSeries qNorm [α, α * qNorm]).centralDet =
        (generalizedSteinberg qNorm α 2 (by decide)).centralDet ∧
      (principalSeries qNorm [α, α * qNorm]).monodromyRank 1 = 0 ∧
      (generalizedSteinberg qNorm α 2 (by decide)).monodromyRank 1 = 1 ∧
      ¬ LanglandsMultisegment.ParamEquiv
          (principalSeries qNorm [α, α * qNorm])
          (generalizedSteinberg qNorm α 2 (by decide)) := by
  refine ⟨?_, ?_, rfl, rfl, fun heq ↦ Nat.zero_ne_one (heq.monodromyRank_eq 1)⟩
  · rw [(invariants_principalSeries qNorm [α, α * qNorm]).2.2.2.1]
    unfold generalizedSteinberg LanglandsMultisegment.satakeCharPoly
    simp only [List.map, List.prod_cons, List.prod_nil, mul_one]
    rw [ZelevinskySegment.segmentCharPoly_eq_prod_range]
    simp [steinbergSegment, Finset.prod_range_succ]
  · rw [(invariants_principalSeries qNorm [α, α * qNorm]).2.2.2.2]
    unfold generalizedSteinberg LanglandsMultisegment.centralDet
    simp only [List.map, List.prod_cons, List.prod_nil, mul_one]
    rw [ZelevinskySegment.segmentDet_eq_prod_range]
    simp [steinbergSegment, Finset.prod_range_succ]

/-- Partition `[2, 2]` multisegment `Sp_2(α) ⊞ Sp_2(β)` in `GL_4`. -/
def gl4TwoTwo (qNorm α β : Kˣ) : LanglandsMultisegment K :=
  ⟨qNorm, [steinbergSegment qNorm α 2 (by decide), steinbergSegment qNorm β 2 (by decide)], by
    intro Δ hΔ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hΔ
    rcases hΔ with rfl | rfl
    · rfl
    · rfl⟩

/-- Partition `[3, 1]` multisegment `Sp_3(α) ⊞ [γ]` in `GL_4`. -/
def gl4ThreeOne (qNorm α γ : Kˣ) : LanglandsMultisegment K :=
  ⟨qNorm, [steinbergSegment qNorm α 3 (by decide), unramifiedCharSegment qNorm γ], by
    intro Δ hΔ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hΔ
    rcases hΔ with rfl | rfl
    · rfl
    · rfl⟩

/-- Sharpness counterexample 2 (`GL_4` first-rank insufficiency): `gl4TwoTwo` (`[2, 2]`) and
`gl4ThreeOne` (`[3, 1]`) both have `rankN = 4` and `monodromyRank 1 = 2`, yet differ at
`monodromyRank 2` (`0` vs `1`) and are not `ParamEquiv`. -/
theorem first_rank_alone_insufficient_in_gl4 (qNorm α β γ : Kˣ) :
    (gl4TwoTwo qNorm α β).rankN = 4 ∧
      (gl4ThreeOne qNorm α γ).rankN = 4 ∧
      (gl4TwoTwo qNorm α β).monodromyRank 1 = 2 ∧
      (gl4ThreeOne qNorm α γ).monodromyRank 1 = 2 ∧
      (gl4TwoTwo qNorm α β).monodromyRank 2 = 0 ∧
      (gl4ThreeOne qNorm α γ).monodromyRank 2 = 1 ∧
      ¬ LanglandsMultisegment.ParamEquiv (gl4TwoTwo qNorm α β) (gl4ThreeOne qNorm α γ) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun heq ↦ Nat.zero_ne_one (heq.monodromyRank_eq 2)⟩

/-- Isospectral `GL_4` collision: choosing `β = α q^2` and `γ = α q^3` makes `gl4TwoTwo` and
`gl4ThreeOne` share `satakeCharPoly`, `centralDet`, `rankN = 4`, and `monodromyRank 1 = 2`
simultaneously, while still differing at `monodromyRank 2`. -/
theorem gl4_isospectral_first_rank_collision (qNorm α : Kˣ) :
    (gl4TwoTwo qNorm α (α * qNorm ^ 2)).satakeCharPoly =
        (gl4ThreeOne qNorm α (α * qNorm ^ 3)).satakeCharPoly ∧
      (gl4TwoTwo qNorm α (α * qNorm ^ 2)).centralDet =
        (gl4ThreeOne qNorm α (α * qNorm ^ 3)).centralDet ∧
      (gl4TwoTwo qNorm α (α * qNorm ^ 2)).monodromyRank 1 =
        (gl4ThreeOne qNorm α (α * qNorm ^ 3)).monodromyRank 1 ∧
      ¬ LanglandsMultisegment.ParamEquiv
          (gl4TwoTwo qNorm α (α * qNorm ^ 2))
          (gl4ThreeOne qNorm α (α * qNorm ^ 3)) := by
  refine ⟨?_, ?_, rfl, (first_rank_alone_insufficient_in_gl4 qNorm α _ _).2.2.2.2.2.2⟩
  · unfold gl4TwoTwo gl4ThreeOne LanglandsMultisegment.satakeCharPoly
    simp only [List.map, List.prod_cons, List.prod_nil, mul_one]
    repeat rw [ZelevinskySegment.segmentCharPoly_eq_prod_range]
    simp only [steinbergSegment, unramifiedCharSegment, Finset.prod_range_succ,
      Finset.prod_range_zero, one_mul, pow_one, pow_zero, mul_one,
      Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow]
    ring
  · unfold gl4TwoTwo gl4ThreeOne LanglandsMultisegment.centralDet
    simp only [List.map, List.prod_cons, List.prod_nil, mul_one]
    repeat rw [ZelevinskySegment.segmentDet_eq_prod_range]
    simp only [steinbergSegment, unramifiedCharSegment, Finset.prod_range_succ,
      Finset.prod_range_zero, one_mul, pow_one, pow_zero, mul_one]
    ext
    push_cast
    ring

/-- Sharpness counterexample 3 (supercuspidal rank `cuspDim > 1`): on a single `GL_4` segment with
`cuspDim = 2` and `segLen = 2`, the second finite difference at `k = 2` equals `2` rather than
the unweighted segment count `1`, showing `hcusp` is essential in
`partition_recovered_from_monodromyRanks`. -/
theorem cuspDim_gt_one_second_diff_ne_countP (qNorm α : Kˣ) :
    let M : LanglandsMultisegment K :=
      ⟨qNorm, [supercuspidalSpSegment qNorm α 2 2 (by decide) (by decide)], by
        intro Δ hΔ
        rcases List.mem_singleton.mp hΔ with rfl
        rfl⟩
    ((M.monodromyRank 1 - M.monodromyRank 2) - (M.monodromyRank 2 - M.monodromyRank 3)) = 2 ∧
      M.segments.countP (fun Δ ↦ Δ.segLen == 2) = 1 :=
  ⟨rfl, rfl⟩

/-- Concrete rational `GL_2` and `GL_4` intended-domain witness at `q = 5` and `α = 3`. -/
theorem rat_local_langlands_benchmark :
    let q5 : ℚˣ := Units.mk0 5 (by norm_num)
    let a3 : ℚˣ := Units.mk0 3 (by norm_num)
    (principalSeries q5 [a3, a3 * q5]).satakeCharPoly =
        (generalizedSteinberg q5 a3 2 (by decide)).satakeCharPoly ∧
      ¬ LanglandsMultisegment.ParamEquiv
          (principalSeries q5 [a3, a3 * q5])
          (generalizedSteinberg q5 a3 2 (by decide)) ∧
      ¬ LanglandsMultisegment.ParamEquiv
          (gl4TwoTwo q5 a3 (a3 * q5 ^ 2))
          (gl4ThreeOne q5 a3 (a3 * q5 ^ 3)) := by
  intro q5 a3
  exact ⟨(same_satake_poly_distinct_multisegments q5 a3).1,
    (same_satake_poly_distinct_multisegments q5 a3).2.2.2.2,
    (gl4_isospectral_first_rank_collision q5 a3).2.2.2⟩

end ProducersAndSharpness

/-- Concrete rational `Sp_3(3)` Steinberg segment of dimension `3` at local norm `q = 5`. -/
def ratSteinbergThreeSegment : ZelevinskySegment ℚ :=
  steinbergSegment (Units.mk0 5 (by norm_num)) (Units.mk0 3 (by norm_num)) 3 (by decide)
/-- Concrete rational supercuspidal segment of cuspidal rank `2` and length `2` (`totalDim = 4`). -/
def ratSupercuspidalTwoTwoSegment : ZelevinskySegment ℚ :=
  supercuspidalSpSegment (Units.mk0 5 (by norm_num)) (Units.mk0 3 (by norm_num)) 2 2
    (by decide) (by decide)
/-- Concrete rational `GL_4` `[2, 2]` multisegment parameter at `q = 5` and `α = 3`. -/
def ratGl4TwoTwoParam : LanglandsMultisegment ℚ :=
  gl4TwoTwo (Units.mk0 5 (by norm_num)) (Units.mk0 3 (by norm_num)) (Units.mk0 75 (by norm_num))
/-- Concrete rational `GL_4` `[3, 1]` multisegment parameter at `q = 5` and `α = 3`. -/
def ratGl4ThreeOneParam : LanglandsMultisegment ℚ :=
  gl4ThreeOne (Units.mk0 5 (by norm_num)) (Units.mk0 3 (by norm_num)) (Units.mk0 375 (by norm_num))

end GaloisRepresentations.LocalLanglandsParam
