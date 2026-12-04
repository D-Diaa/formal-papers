module

public import PaperLib.Geometry.Incidence.PointConfiguration.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap

import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Self-Polar `(25_4)`, `(26_4)`, and `(31_4)` Point Configurations over `ℝ`

Realizations of self-polar geometric `(25_4)`, `(26_4)`, and `(31_4)` point-line configurations in
`ℙ ℝ (Fin 3 → ℝ)` using algebraic coordinates over `ℚ(t)` (`t³ = t + 2`), `ℚ(u)`
(`u³ + u² + u = 1`), and `ℚ(w)` (`w⁵ = 26 w⁴ + 5 w³ + 38 w² + 36 w + 8`), proved under standard
Lean axioms.

## Main definitions

* `PaperLib.PointConfiguration.evalVec`, `PaperLib.PointConfiguration.toPolyInt`: integer-basis
  evaluation and associated integer polynomial.
* `PaperLib.PointConfiguration.algMulX`, `PaperLib.PointConfiguration.algHornerMul`,
  `PaperLib.PointConfiguration.algMul`, `PaperLib.PointConfiguration.algDotDiag`: modular ring
  multiplication and diagonal polar form over `Fin d → ℤ`.

## Main results

* `PaperLib.PointConfiguration.evalVec_ne_zero_of_irreducible`: nonvanishing lifting via
  polynomial irreducibility over `ℚ`.
* `PaperLib.PointConfiguration.evalVec_algMul`, `PaperLib.PointConfiguration.evalVec_algDotDiag`,
  `PaperLib.PointConfiguration.isGeomConfig_of_diagPolarMask`: evaluation compatibility and
  diagonal polar bitmask criterion for self-polar `(n_k)` configurations.
* `PaperLib.PointConfiguration.exists_isGeomConfig_and_isSelfPolarConfig_twentyFive_four_real`,
  `PaperLib.PointConfiguration.exists_isGeomConfig_twentyFive_four_real`: self-polar geometric
  `(25_4)` configuration over `ℝ`.
* `PaperLib.PointConfiguration.exists_isGeomConfig_and_isSelfPolarConfig_twentySix_four_real`,
  `PaperLib.PointConfiguration.exists_isGeomConfig_twentySix_four_real`: self-polar geometric
  `(26_4)` configuration over `ℝ`.
* `PaperLib.PointConfiguration.exists_isGeomConfig_and_isSelfPolarConfig_thirtyOne_four_real`,
  `PaperLib.PointConfiguration.exists_isGeomConfig_thirtyOne_four_real`: self-polar geometric
  `(31_4)` configuration over `ℝ`.

## References

* J. Bokowski and L. Schewe, *On the finite set of missing geometric configurations (n_4)* (2013),
  Comput. Geom 46, 532-540.
* M. Cuntz, *(22_4) and (26_4) configurations of lines* (2018), Ars Math. Contemp 14, 157-163.
* B. Grünbaum, *Configurations of Points and Lines* (2009), Graduate Studies in Mathematics 103.
-/

public section

open Finset Projectivization
open scoped LinearAlgebra.Projectivization Matrix Polynomial

namespace PaperLib.PointConfiguration

/-! ### 1. Integer-Basis Evaluation, Polynomial Lifting, and Nonvanishing -/

section AlgebraicLifting

/-- Evaluation of an integer coefficient vector `v : Fin d → ℤ` in powers of `r : K`. -/
def evalVec {K : Type*} [CommRing K] {d : ℕ} (r : K) (v : Fin d → ℤ) : K :=
  ∑ i : Fin d, (v i : K) * r ^ (i : ℕ)

/-- Evaluation formula for `PaperLib.PointConfiguration.evalVec`. -/
theorem evalVec_apply {K : Type*} [CommRing K] {d : ℕ} (r : K) (v : Fin d → ℤ) :
    evalVec r v = ∑ i : Fin d, (v i : K) * r ^ (i : ℕ) := by rfl

/-- Evaluation of the zero coefficient vector vanishes. -/
@[simp]
theorem evalVec_zero {K : Type*} [CommRing K] {d : ℕ} (r : K) :
    evalVec r (0 : Fin d → ℤ) = 0 := by
  simp [evalVec]

/-- Evaluation is additive in the coefficient vector. -/
theorem evalVec_add {K : Type*} [CommRing K] {d : ℕ} (r : K) (u v : Fin d → ℤ) :
    evalVec r (u + v) = evalVec r u + evalVec r v := by
  simp only [evalVec_apply, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]

/-- Integer polynomial corresponding to a coordinate vector `v : Fin d → ℤ`. -/
noncomputable def toPolyInt {d : ℕ} (v : Fin d → ℤ) : ℤ[X] :=
  ∑ i : Fin d, Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)

/-- Expansion formula for `PaperLib.PointConfiguration.toPolyInt`. -/
theorem toPolyInt_apply {d : ℕ} (v : Fin d → ℤ) :
    toPolyInt v = ∑ i : Fin d, Polynomial.C (v i) * Polynomial.X ^ (i : ℕ) := by rfl

/-- The integer polynomial associated to `0` is `0`. -/
@[simp]
theorem toPolyInt_zero {d : ℕ} : toPolyInt (0 : Fin d → ℤ) = 0 := by
  simp [toPolyInt]

private lemma coeff_toPolyInt {d : ℕ} (v : Fin d → ℤ) (k : ℕ) :
    (toPolyInt v).coeff k = if h : k < d then v ⟨k, h⟩ else 0 := by
  rw [toPolyInt_apply]
  change (Polynomial.lcoeff ℤ k) (∑ i : Fin d, Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)) =
    if h : k < d then v ⟨k, h⟩ else 0
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro j _ hjk
      have hne : k ≠ (j : ℕ) := fun h ↦ hjk (Fin.ext h.symm)
      simp [hne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : k ≠ (j : ℕ) := fun h ↦ hk (h ▸ j.2)
    simp [hne]

/-- **Nonvanishing lifting**: if `P : ℤ[X]` is monic of degree `d`, irreducible over `ℚ`, and
vanishes at `r : K` in a field `K` of characteristic zero, then every nonzero `v : Fin d → ℤ`
evaluates to `evalVec r v ≠ 0`. -/
theorem evalVec_ne_zero_of_irreducible {K : Type*} [Field K] [CharZero K] {d : ℕ}
    {P : ℤ[X]} (hmon : P.Monic) (hdeg : P.natDegree = d)
    (hIrr : Irreducible (P.map (Int.castRingHom ℚ))) {r : K} (hr : Polynomial.aeval r P = 0)
    {v : Fin d → ℤ} (hv : v ≠ 0) : evalVec r v ≠ 0 := by
  intro heval_r
  let PQ : ℚ[X] := P.map (Int.castRingHom ℚ)
  have hPQ_mon : PQ.Monic := hmon.map (Int.castRingHom ℚ)
  have hPQ_deg : PQ.natDegree = d := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hdeg]
  have hcast : (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K := by
    ext; simp
  have hPQ_r : PQ.eval₂ (algebraMap ℚ K) r = 0 := by
    rw [Polynomial.eval₂_map, hcast]; exact hr
  let q : ℚ[X] := (toPolyInt v).map (Int.castRingHom ℚ)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  have hq0 : q ≠ 0 := fun hq ↦ by
    have hc : q.coeff i₀.1 = 0 := by rw [hq, Polynomial.coeff_zero]
    rw [Polynomial.coeff_map, coeff_toPolyInt] at hc
    split_ifs at hc with hi
    · exact hi₀ (Int.cast_injective hc)
    · exact absurd i₀.2 hi
  have hq_deg : q.natDegree < PQ.natDegree := by
    rw [hPQ_deg]
    by_contra hle
    have hge : d ≤ q.natDegree := Nat.le_of_not_lt hle
    have hc0 : q.coeff q.natDegree = 0 := by
      have hnot : ¬ q.natDegree < d := Nat.not_lt.mpr hge
      rw [Polynomial.coeff_map, coeff_toPolyInt]
      simp [hnot]
    exact (Polynomial.leadingCoeff_ne_zero.mpr hq0) hc0
  have hndvd : ¬ PQ ∣ q := fun hdvd ↦
    not_lt_of_ge (hPQ_mon.natDegree_le_of_dvd hq0 hdvd) hq_deg
  obtain ⟨a, b, hab⟩ := hIrr.coprime_iff_not_dvd.mpr hndvd
  have hq_r : q.eval₂ (algebraMap ℚ K) r = 0 := by
    dsimp only [q]
    rw [Polynomial.eval₂_map, hcast, toPolyInt_apply]
    change (Polynomial.eval₂RingHom (Int.castRingHom K) r)
      (∑ i : Fin d, Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)) = 0
    rw [map_sum, ← heval_r, evalVec_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow]
    rfl
  have h1 := congrArg (Polynomial.eval₂ (algebraMap ℚ K) r) hab
  dsimp only [PQ] at hPQ_r
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_one, hPQ_r, hq_r,
    mul_zero, add_zero] at h1
  exact zero_ne_one h1

end AlgebraicLifting

/-! ### 2. Reduced Multiplication and Diagonal Polar Bitmask Criterion -/

section ReducedArithmetic

/-- Multiplication by the generator `X` modulo `X ^ d - toPolyInt rule` on `Fin d → ℤ`. -/
def algMulX {d : ℕ} (rule v : Fin d → ℤ) : Fin d → ℤ :=
  match d with
  | 0 => v
  | d' + 1 => fun i ↦
    (if _ : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else 0) + v ⟨d', Nat.lt_succ_self d'⟩ * rule i

/-- Shifting `0` by `X` yields `0`. -/
@[simp]
theorem algMulX_zero {d : ℕ} (rule : Fin d → ℤ) : algMulX rule 0 = 0 := by
  cases d with
  | zero => rfl
  | succ d' => ext i; simp [algMulX]

private lemma evalVec_algMulX {K : Type*} [CommRing K] {d : ℕ} (hd : 0 < d) (rule v : Fin d → ℤ)
    (r : K) (hr : r ^ d = evalVec r rule) :
    evalVec r (algMulX rule v) = r * evalVec r v := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [evalVec_apply, Fin.sum_univ_succ]
  have h0 : ((algMulX rule v 0 : ℤ) : K) * r ^ (0 : Fin (d' + 1)).1 =
      (v ⟨d', Nat.lt_succ_self d'⟩ : K) * (rule 0 : K) * r ^ (0 : Fin (d' + 1)).1 := by
    simp [algMulX]
  have htail : (∑ i : Fin d', ((algMulX rule v i.succ : ℤ) : K) * r ^ (i.succ : ℕ)) =
      (∑ i : Fin d', (v i.castSucc : K) * r ^ (i.1 + 1)) +
        ∑ i : Fin d', (v ⟨d', Nat.lt_succ_self d'⟩ : K) * (rule i.succ : K) * r ^ (i.succ : ℕ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [algMulX]
    split_ifs with hi
    · have hidx : (⟨i.succ.1 - 1, by omega⟩ : Fin (d' + 1)) = i.castSucc :=
        Fin.ext (by simp)
      rw [hidx]
      simp only [Int.cast_add, Int.cast_mul, Fin.val_succ]
      ring
    · exact absurd (Nat.succ_pos i.1) hi
  rw [h0, htail]
  have hrule : (v ⟨d', Nat.lt_succ_self d'⟩ : K) * (rule 0 : K) * r ^ (0 : Fin (d' + 1)).1 +
      ∑ i : Fin d', (v ⟨d', Nat.lt_succ_self d'⟩ : K) * (rule i.succ : K) * r ^ (i.succ : ℕ) =
      (v ⟨d', Nat.lt_succ_self d'⟩ : K) * r ^ (d' + 1) := by
    rw [hr, evalVec_apply, Fin.sum_univ_succ, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  have hmain : (∑ i : Fin d', (v i.castSucc : K) * r ^ (i.1 + 1)) +
      (v ⟨d', Nat.lt_succ_self d'⟩ : K) * r ^ (d' + 1) =
      r * evalVec r v := by
    rw [evalVec_apply, Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
    have hlast : (⟨d', Nat.lt_succ_self d'⟩ : Fin (d' + 1)) = Fin.last d' := rfl
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Fin.val_castSucc, pow_succ]; ring
    · simp only [Fin.val_last, hlast]; ring
  rw [add_left_comm, hrule, hmain]

/-- Horner multiplication of `u : Fin m → ℤ` by `v : Fin d → ℤ` modulo `X ^ d - toPolyInt rule`. -/
def algHornerMul {d : ℕ} (rule : Fin d → ℤ) :
    ∀ {m : ℕ}, (Fin m → ℤ) → (Fin d → ℤ) → (Fin d → ℤ)
  | 0, _, _ => 0
  | _ + 1, u, v =>
    fun i ↦ u 0 * v i + algMulX rule (algHornerMul rule (fun j ↦ u j.succ) v) i

/-- Horner product with `0` on the left yields `0`. -/
@[simp]
theorem algHornerMul_zero_left {d : ℕ} (rule : Fin d → ℤ) :
    ∀ {m : ℕ} (v : Fin d → ℤ), algHornerMul rule (0 : Fin m → ℤ) v = 0
  | 0, _ => rfl
  | n + 1, v => funext fun i ↦ by
    change 0 * v i + algMulX rule (algHornerMul rule (0 : Fin n → ℤ) v) i = 0
    simp [algHornerMul_zero_left]

/-- Horner product with `0` on the right yields `0`. -/
@[simp]
theorem algHornerMul_zero_right {d : ℕ} (rule : Fin d → ℤ) :
    ∀ {m : ℕ} (u : Fin m → ℤ), algHornerMul rule u 0 = 0
  | 0, _ => rfl
  | _ + 1, u => by ext i; simp [algHornerMul, algHornerMul_zero_right]

private lemma evalVec_algHornerMul {K : Type*} [CommRing K] {d : ℕ} (hd : 0 < d) (rule : Fin d → ℤ)
    (r : K) (hr : r ^ d = evalVec r rule) :
    ∀ {m : ℕ} (u : Fin m → ℤ) (v : Fin d → ℤ),
      evalVec r (algHornerMul rule u v) = (∑ i : Fin m, (u i : K) * r ^ (i : ℕ)) * evalVec r v
  | 0, _, _ => by simp [algHornerMul]
  | m + 1, u, v => by
    have ih := evalVec_algHornerMul hd rule r hr (fun j : Fin m ↦ u j.succ) v
    have hsplit : evalVec r (algHornerMul rule u v) =
        (u 0 : K) * evalVec r v + r * evalVec r (algHornerMul rule (fun j ↦ u j.succ) v) := by
      rw [← evalVec_algMulX hd rule _ r hr, evalVec_apply, evalVec_apply, evalVec_apply,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [algHornerMul, Int.cast_add, Int.cast_mul]; ring
    rw [hsplit, ih, Fin.sum_univ_succ, add_mul, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [pow_succ]; ring

/-- Multiplication in `ℤ[X] / (X ^ d - toPolyInt rule)` represented on `Fin d → ℤ`. -/
def algMul {d : ℕ} (rule u v : Fin d → ℤ) : Fin d → ℤ :=
  algHornerMul rule u v

/-- Reduced multiplication with `0` on the left yields `0`. -/
@[simp]
theorem algMul_zero_left {d : ℕ} (rule v : Fin d → ℤ) : algMul rule 0 v = 0 := by simp [algMul]

/-- Reduced multiplication with `0` on the right yields `0`. -/
@[simp]
theorem algMul_zero_right {d : ℕ} (rule u : Fin d → ℤ) : algMul rule u 0 = 0 := by simp [algMul]

/-- Evaluation compatibility `evalVec r (algMul rule u v) = evalVec r u * evalVec r v`. -/
theorem evalVec_algMul {K : Type*} [CommRing K] {d : ℕ} (hd : 0 < d) (rule u v : Fin d → ℤ)
    (r : K) (hr : r ^ d = evalVec r rule) :
    evalVec r (algMul rule u v) = evalVec r u * evalVec r v :=
  evalVec_algHornerMul hd rule r hr u v

/-- Diagonal bilinear form `A * p₀ * q₀ + B * p₁ * q₁ + C * p₂ * q₂` reduced modulo `rule`. -/
def algDotDiag {d : ℕ} (rule A B C : Fin d → ℤ) (p q : Fin 3 → Fin d → ℤ) : Fin d → ℤ :=
  algMul rule A (algMul rule (p 0) (q 0)) +
    algMul rule B (algMul rule (p 1) (q 1)) +
    algMul rule C (algMul rule (p 2) (q 2))

/-- Reduced diagonal form with `0` on the left yields `0`. -/
@[simp]
theorem algDotDiag_zero_left {d : ℕ} (rule A B C : Fin d → ℤ) (q : Fin 3 → Fin d → ℤ) :
    algDotDiag rule A B C 0 q = 0 := by simp [algDotDiag]

/-- Reduced diagonal form with `0` on the right yields `0`. -/
@[simp]
theorem algDotDiag_zero_right {d : ℕ} (rule A B C : Fin d → ℤ) (p : Fin 3 → Fin d → ℤ) :
    algDotDiag rule A B C p 0 = 0 := by simp [algDotDiag]

/-- Evaluation compatibility for `PaperLib.PointConfiguration.algDotDiag`. -/
theorem evalVec_algDotDiag {K : Type*} [CommRing K] {d : ℕ} (hd : 0 < d)
    (rule A B C : Fin d → ℤ) (p q : Fin 3 → Fin d → ℤ) (r : K) (hr : r ^ d = evalVec r rule) :
    evalVec r (algDotDiag rule A B C p q) =
      evalVec r A * evalVec r (p 0) * evalVec r (q 0) +
      evalVec r B * evalVec r (p 1) * evalVec r (q 1) +
      evalVec r C * evalVec r (p 2) * evalVec r (q 2) := by
  rw [algDotDiag, evalVec_add, evalVec_add]
  simp only [evalVec_algMul hd rule _ _ r hr, mul_assoc]

/-- **Diagonal polar bitmask criterion**: if `pts : Fin n → Fin 3 → Fin d → ℤ` has nonzero entries
and its `diag(A, B, C)` orthogonality pattern modulo `r ^ d = evalVec r rule` matches a
`k`-regular bitmask `adjMask` with pairwise distinct rows below `2 ^ n`, then `(P, polarMap B '' P)`
is a self-polar geometric `(n_k)` configuration in `ℙ K (Fin 3 → K)`. -/
theorem isGeomConfig_of_diagPolarMask {K : Type*} [Field K] {n k d : ℕ} (hd : 0 < d)
    (rule : Fin d → ℤ) (r : K) (hr : r ^ d = evalVec r rule)
    (hnz : ∀ v : Fin d → ℤ, v ≠ 0 → evalVec r v ≠ 0)
    (A B C : Fin d → ℤ) (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (pts : Fin n → Fin 3 → Fin d → ℤ) (hpts : ∀ i : Fin n, pts i ≠ 0)
    (adjMask : Fin n → ℕ)
    (hadj : ∀ i j : Fin n,
      decide (algDotDiag rule A B C (pts i) (pts j) = 0) = (adjMask i).testBit j.1)
    (hrow_lt : ∀ i : Fin n, adjMask i < 2 ^ n)
    (hrow_inj : ∀ i₁ i₂ : Fin n, i₁ < i₂ → adjMask i₁ ≠ adjMask i₂)
    (hrow : ∀ i : Fin n, #{j : Fin n | (adjMask i).testBit j.1 = true} = k) :
    ∃ P L : Finset (ℙ K (Fin 3 → K)), IsGeomConfig n k P L ∧ IsSelfPolarConfig P L := by
  classical
  have hvec_nz : ∀ i : Fin n, (fun t : Fin 3 ↦ evalVec r (pts i t)) ≠ 0 := fun i h0 ↦
    hpts i (funext fun t ↦ by
      by_contra hne
      exact hnz (pts i t) hne (congrFun h0 t))
  let pt : Fin n → ℙ K (Fin 3 → K) := fun i ↦ mk K (fun t ↦ evalVec r (pts i t)) (hvec_nz i)
  let diagM : Matrix (Fin 3) (Fin 3) K := Matrix.diagonal ![evalVec r A, evalVec r B, evalVec r C]
  have hdet : diagM.det ≠ 0 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    exact mul_ne_zero (mul_ne_zero (hnz A hA) (hnz B hB)) (hnz C hC)
  let pol : GL (Fin 3) K := Matrix.GeneralLinearGroup.mkOfDetNeZero diagM hdet
  have hpol_symm : (pol : Matrix (Fin 3) (Fin 3) K).IsSymm :=
    (Matrix.isDiag_diagonal ![evalVec r A, evalVec r B, evalVec r C]).isSymm
  have hdot_iff : ∀ i j : Fin n,
      (pt i).orthogonal (polarMap pol (pt j)) ↔ (adjMask i).testBit j.1 = true := fun i j ↦ by
    rw [polarMap_apply, PGL.mk_smul_mk, orthogonal_mk]
    have hdot : (fun t : Fin 3 ↦ evalVec r (pts i t)) ⬝ᵥ
          (pol • (fun t ↦ evalVec r (pts j t))) =
        evalVec r (algDotDiag rule A B C (pts i) (pts j)) := by
      change (fun t : Fin 3 ↦ evalVec r (pts i t)) ⬝ᵥ
          (diagM *ᵥ (fun t ↦ evalVec r (pts j t))) = _
      rw [evalVec_algDotDiag hd rule A B C _ _ r hr]
      simp only [dotProduct, diagM, Matrix.mulVec_diagonal, Fin.sum_univ_three]
      have h0 : ![evalVec r A, evalVec r B, evalVec r C] 0 = evalVec r A := rfl
      have h1 : ![evalVec r A, evalVec r B, evalVec r C] 1 = evalVec r B := rfl
      have h2 : ![evalVec r A, evalVec r B, evalVec r C] 2 = evalVec r C := rfl
      rw [h0, h1, h2]
      ring
    rw [hdot]
    have heq0 : evalVec r (algDotDiag rule A B C (pts i) (pts j)) = 0 ↔
        algDotDiag rule A B C (pts i) (pts j) = 0 :=
      ⟨fun h ↦ by by_contra hne; exact hnz _ hne h, fun h ↦ by simp [h]⟩
    rw [heq0, ← decide_eq_true_eq (p := algDotDiag rule A B C (pts i) (pts j) = 0), hadj i j]
  have hpt_inj : Function.Injective pt := by
    intro i₁ i₂ heq
    by_contra hne
    have hmask_ne : adjMask i₁ ≠ adjMask i₂ := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hrow_inj i₁ i₂ hlt
      · exact (hrow_inj i₂ i₁ hgt).symm
    apply hmask_ne
    apply Nat.eq_of_testBit_eq
    intro m
    by_cases hm : m < n
    · let j : Fin n := ⟨m, hm⟩
      have h12 : (pt i₁).orthogonal (polarMap pol (pt j)) ↔
          (pt i₂).orthogonal (polarMap pol (pt j)) := by
        rw [heq]
      exact Bool.eq_iff_iff.mpr ((hdot_iff i₁ j).symm.trans (h12.trans (hdot_iff i₂ j)))
    · have hge : n ≤ m := Nat.le_of_not_lt hm
      rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (hrow_lt i₁)
          (Nat.pow_le_pow_right (by decide) hge)),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (hrow_lt i₂)
          (Nat.pow_le_pow_right (by decide) hge))]
  let P : Finset (ℙ K (Fin 3 → K)) := Finset.univ.map ⟨pt, hpt_inj⟩
  have hcard : P.card = n := by simp [P]
  have hreg : ∀ p ∈ P, #{q ∈ P | p.orthogonal (polarMap pol q)} = k := by
    intro p hp
    rcases Finset.mem_map.mp hp with ⟨i, _, rfl⟩
    rw [Finset.filter_map, Finset.card_map]
    exact (congrArg Finset.card (Finset.filter_congr fun j _ ↦ hdot_iff i j)).trans (hrow i)
  exact ⟨P, P.image (polarMap pol), isGeomConfig_of_polar_regular hpol_symm hcard hreg⟩

end ReducedArithmetic

/-! ### 3. Polynomial Irreducibility and Real Root Lemmas -/

section CubicAndQuinticRoots

private lemma monic_poly3_full {R : Type*} [CommRing R] (a b c : R) :
    (Polynomial.X ^ 3 + (Polynomial.C a * Polynomial.X ^ 2 +
      Polynomial.C b * Polynomial.X + Polynomial.C c)).Monic := by
  have hdeg : (Polynomial.C a * Polynomial.X ^ 2 +
      Polynomial.C b * Polynomial.X + Polynomial.C c).degree < ((3 : ℕ) : WithBot ℕ) := by
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le 2 a) (by decide)
      · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le b) (by decide)
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  exact Polynomial.monic_X_pow_add hdeg

private lemma natDegree_poly3_full {R : Type*} [CommRing R] [Nontrivial R] (a b c : R) :
    (Polynomial.X ^ 3 + (Polynomial.C a * Polynomial.X ^ 2 +
      Polynomial.C b * Polynomial.X + Polynomial.C c)).natDegree = 3 := by
  have hdeg : (Polynomial.C a * Polynomial.X ^ 2 +
      Polynomial.C b * Polynomial.X + Polynomial.C c).degree <
      (Polynomial.X ^ 3 : R[X]).degree := by
    rw [Polynomial.degree_X_pow]
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le 2 a) (by decide)
      · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le b) (by decide)
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt hdeg, Polynomial.natDegree_X_pow]

private noncomputable def p25 : ℤ[X] :=
  Polynomial.X ^ 3 + (Polynomial.C (-1) * Polynomial.X + Polynomial.C (-2))

private lemma p25_monic : p25.Monic := by
  simpa [p25] using monic_poly3_full (0 : ℤ) (-1) (-2)

private lemma p25_natDegree : p25.natDegree = 3 := by
  simpa [p25] using natDegree_poly3_full (0 : ℤ) (-1) (-2)

private lemma irreducible_of_monic_deg3_no_roots {F : Type*} [Field F] {f : F[X]}
    (hf : f.Monic) (hdeg : f.natDegree = 3) (hroot : ∀ x : F, f.eval x ≠ 0) :
    Irreducible f := by
  have hf_ne1 : f ≠ 1 := fun h ↦ by
    have hd := congrArg Polynomial.natDegree h
    rw [hdeg, Polynomial.natDegree_one] at hd
    omega
  rw [hf.irreducible_iff_lt_natDegree_lt hf_ne1]
  intro q hq hqdeg ⟨_, hfq⟩
  rw [hdeg] at hqdeg
  simp only [Finset.mem_Ioc, show (3 : ℕ) / 2 = 1 by decide] at hqdeg
  have hq1 : q.natDegree = 1 := by omega
  have hqlin : q = Polynomial.X + Polynomial.C (q.coeff 0) := hq.eq_X_add_C hq1
  exact hroot (-q.coeff 0) (by rw [hfq, Polynomial.eval_mul, hqlin]; simp)

private lemma irreducible_rat_of_mod3 {f : ℤ[X]} (hmon : f.Monic) (hdeg : f.natDegree = 3)
    (hroot : ∀ m : ZMod 3, (f.map (Int.castRingHom (ZMod 3))).eval m ≠ 0) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hZ3 := irreducible_of_monic_deg3_no_roots (hmon.map _)
    (by rw [hmon.natDegree_map, hdeg]) hroot
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    hmon.isPrimitive).mp (Polynomial.Monic.irreducible_of_irreducible_map _ f hmon hZ3)

private lemma p25_irreducible_rat : Irreducible (p25.map (Int.castRingHom ℚ)) := by
  refine irreducible_rat_of_mod3 p25_monic p25_natDegree fun m ↦ ?_
  have h1 : Polynomial.C ((Int.castRingHom (ZMod 3)) (-1)) = (2 : (ZMod 3)[X]) := by
    rw [eq_intCast, show ((-1 : ℤ) : ZMod 3) = 2 by decide, map_ofNat]
  have h2 : Polynomial.C ((Int.castRingHom (ZMod 3)) (-2)) = (1 : (ZMod 3)[X]) := by
    rw [eq_intCast, show ((-2 : ℤ) : ZMod 3) = 1 by decide, map_one]
  rw [p25]
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, h1, h2, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_one]
  revert m; decide

private lemma exists_root_p25 : ∃ t : ℝ, Polynomial.aeval t p25 = 0 := by
  let f : ℝ → ℝ := fun x ↦ x ^ 3 - x - 2
  have hf_eq : ∀ x : ℝ, Polynomial.aeval x p25 = f x := fun x ↦ by
    simp [f, p25, map_neg, map_ofNat]; ring
  have hcont : ContinuousOn f (Set.Icc 1 2) := (by fun_prop : Continuous f).continuousOn
  have h0 : (0 : ℝ) ∈ Set.Icc (f 1) (f 2) := by
    dsimp only [f]; constructor <;> norm_num
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hcont h0
  exact ⟨t, (hf_eq t).trans ht⟩

private noncomputable def p26 : ℤ[X] :=
  Polynomial.X ^ 3 + (Polynomial.C 1 * Polynomial.X ^ 2 +
    Polynomial.C 1 * Polynomial.X + Polynomial.C (-1))

private lemma p26_monic : p26.Monic := monic_poly3_full 1 1 (-1)

private lemma p26_natDegree : p26.natDegree = 3 := natDegree_poly3_full 1 1 (-1)

private lemma p26_irreducible_rat : Irreducible (p26.map (Int.castRingHom ℚ)) := by
  refine irreducible_rat_of_mod3 p26_monic p26_natDegree fun m ↦ ?_
  have hm1 : Polynomial.C ((Int.castRingHom (ZMod 3)) (-1)) = (2 : (ZMod 3)[X]) := by
    rw [eq_intCast, show ((-1 : ℤ) : ZMod 3) = 2 by decide, map_ofNat]
  rw [p26]
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_C,
    Polynomial.map_X, map_one, one_mul, hm1, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_ofNat]
  revert m; decide

private lemma exists_root_p26 : ∃ u : ℝ, Polynomial.aeval u p26 = 0 := by
  let f : ℝ → ℝ := fun x ↦ x ^ 3 + x ^ 2 + x - 1
  have hf_eq : ∀ x : ℝ, Polynomial.aeval x p26 = f x := fun x ↦ by
    simp [f, p26, map_neg]; ring
  have hcont : ContinuousOn f (Set.Icc 0 1) := (by fun_prop : Continuous f).continuousOn
  have h0 : (0 : ℝ) ∈ Set.Icc (f 0) (f 1) := by
    dsimp only [f]; constructor <;> norm_num
  obtain ⟨u, _, hu⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont h0
  exact ⟨u, (hf_eq u).trans hu⟩

private noncomputable def p31 : ℤ[X] :=
  Polynomial.X ^ 5 + (Polynomial.C (-26) * Polynomial.X ^ 4 +
    Polynomial.C (-5) * Polynomial.X ^ 3 + Polynomial.C (-38) * Polynomial.X ^ 2 +
    Polynomial.C (-36) * Polynomial.X + Polynomial.C (-8))

private lemma p31_tail_deg_lt :
    (Polynomial.C (-26 : ℤ) * Polynomial.X ^ 4 +
      Polynomial.C (-5 : ℤ) * Polynomial.X ^ 3 + Polynomial.C (-38 : ℤ) * Polynomial.X ^ 2 +
      Polynomial.C (-36 : ℤ) * Polynomial.X + Polynomial.C (-8 : ℤ)).degree <
      ((5 : ℕ) : WithBot ℕ) := by
  refine lt_of_le_of_lt (Polynomial.degree_add_le _ _)
    (max_lt ?_ (lt_of_le_of_lt Polynomial.degree_C_le (by decide)))
  refine lt_of_le_of_lt (Polynomial.degree_add_le _ _)
    (max_lt ?_ (lt_of_le_of_lt (Polynomial.degree_C_mul_X_le (-36 : ℤ)) (by decide)))
  refine lt_of_le_of_lt (Polynomial.degree_add_le _ _)
    (max_lt ?_ (lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le 2 (-38 : ℤ)) (by decide)))
  refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt
    (lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le 4 (-26 : ℤ)) (by decide))
    (lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le 3 (-5 : ℤ)) (by decide)))

private lemma p31_monic : p31.Monic :=
  Polynomial.monic_X_pow_add p31_tail_deg_lt

private lemma p31_natDegree : p31.natDegree = 5 := by
  have hdeg : (Polynomial.C (-26 : ℤ) * Polynomial.X ^ 4 +
      Polynomial.C (-5 : ℤ) * Polynomial.X ^ 3 + Polynomial.C (-38 : ℤ) * Polynomial.X ^ 2 +
      Polynomial.C (-36 : ℤ) * Polynomial.X + Polynomial.C (-8 : ℤ)).degree <
      (Polynomial.X ^ 5 : ℤ[X]).degree := by
    rw [Polynomial.degree_X_pow]; exact p31_tail_deg_lt
  rw [p31, Polynomial.natDegree_add_eq_left_of_degree_lt hdeg, Polynomial.natDegree_X_pow]

private lemma eq_poly2_of_monic_natDegree_two {R : Type*} [CommRing R]
    {q : R[X]} (hq : q.Monic) (hdeg : q.natDegree = 2) :
    q = Polynomial.X ^ 2 + Polynomial.C (q.coeff 1) * Polynomial.X + Polynomial.C (q.coeff 0) := by
  ext n
  rcases lt_trichotomy n 2 with hn | rfl | hn
  · interval_cases n <;> simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  · have hlc : q.coeff 2 = 1 := by rw [← hdeg]; exact hq.leadingCoeff
    simp [hlc, Polynomial.coeff_X_pow]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg ▸ hn)]
    have h3 : (Polynomial.X ^ 2 + Polynomial.C (q.coeff 1) * Polynomial.X +
        Polynomial.C (q.coeff 0)).coeff n = 0 := by
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C,
        show n ≠ 2 by omega, show (1 : ℕ) ≠ n by omega, show n ≠ 0 by omega]
    exact h3.symm

private lemma eq_poly3_of_monic_natDegree_three {R : Type*} [CommRing R]
    {h : R[X]} (hh : h.Monic) (hdeg : h.natDegree = 3) :
    h = Polynomial.X ^ 3 + Polynomial.C (h.coeff 2) * Polynomial.X ^ 2 +
      Polynomial.C (h.coeff 1) * Polynomial.X + Polynomial.C (h.coeff 0) := by
  ext n
  rcases lt_trichotomy n 3 with hn | rfl | hn
  · interval_cases n <;> simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  · have hlc : h.coeff 3 = 1 := by rw [← hdeg]; exact hh.leadingCoeff
    simp [hlc, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg ▸ hn)]
    have h4 : (Polynomial.X ^ 3 + Polynomial.C (h.coeff 2) * Polynomial.X ^ 2 +
        Polynomial.C (h.coeff 1) * Polynomial.X + Polynomial.C (h.coeff 0)).coeff n = 0 := by
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C,
        show n ≠ 3 by omega, show n ≠ 2 by omega, show (1 : ℕ) ≠ n by omega, show n ≠ 0 by omega]
    exact h4.symm

private lemma poly_mul_2_3_coeffs {R : Type*} [CommRing R] (a b c d e : R) :
    (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b) *
      (Polynomial.X ^ 3 + Polynomial.C c * Polynomial.X ^ 2 +
        Polynomial.C d * Polynomial.X + Polynomial.C e) =
    Polynomial.X ^ 5 + Polynomial.C (c + a) * Polynomial.X ^ 4 +
      Polynomial.C (d + a * c + b) * Polynomial.X ^ 3 +
      Polynomial.C (e + a * d + b * c) * Polynomial.X ^ 2 +
      Polynomial.C (b * d + a * e) * Polynomial.X + Polynomial.C (b * e) := by
  simp only [Polynomial.C_add, Polynomial.C_mul]; ring

private lemma zmod5_intCast_p31 :
    (Int.castRingHom (ZMod 5) (-26) : ZMod 5) = 4 ∧
    (Int.castRingHom (ZMod 5) (-5) : ZMod 5) = 0 ∧
    (Int.castRingHom (ZMod 5) (-38) : ZMod 5) = 2 ∧
    (Int.castRingHom (ZMod 5) (-36) : ZMod 5) = 4 ∧
    (Int.castRingHom (ZMod 5) (-8) : ZMod 5) = 2 := by
  decide

private lemma p31_mod5_no_roots :
    ∀ r : ZMod 5, r ^ 5 + 4 * r ^ 4 + 2 * r ^ 2 + 4 * r + 2 ≠ 0 := by
  decide

private lemma p31_mod5_no_quad_pair : ∀ x y : ZMod 5,
    y * (-y - x * (4 - x)) + x * (2 - y * (4 - x) - x * (-y - x * (4 - x))) = 4 →
    y * (2 - y * (4 - x) - x * (-y - x * (4 - x))) = 2 → False := by
  decide

private lemma p31_irreducible_rat : Irreducible (p31.map (Int.castRingHom ℚ)) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let p5 : (ZMod 5)[X] := p31.map (Int.castRingHom (ZMod 5))
  have hp5_mon : p5.Monic := p31_monic.map _
  have hp5_deg : p5.natDegree = 5 := by rw [p31_monic.natDegree_map, p31_natDegree]
  have hp5_ne1 : p5 ≠ 1 := fun h ↦ by
    have h0 := congrArg Polynomial.natDegree h; rw [hp5_deg, Polynomial.natDegree_one] at h0; omega
  have hp5_eq : p5 = Polynomial.X ^ 5 + Polynomial.C 4 * Polynomial.X ^ 4 +
      Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 4 * Polynomial.X + Polynomial.C 2 := by
    dsimp only [p5, p31]
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
      Polynomial.map_C]
    rw [zmod5_intCast_p31.1, zmod5_intCast_p31.2.1, zmod5_intCast_p31.2.2.1,
      zmod5_intCast_p31.2.2.2.1, zmod5_intCast_p31.2.2.2.2, Polynomial.C_0, zero_mul, add_zero]
    ring
  have hZ5 : Irreducible p5 := by
    rw [hp5_mon.irreducible_iff_lt_natDegree_lt hp5_ne1]
    intro q hq hqdeg ⟨h, hpq⟩
    rw [hp5_deg] at hqdeg
    simp only [Finset.mem_Ioc, show (5 : ℕ) / 2 = 2 by decide] at hqdeg
    rcases (by omega : q.natDegree = 1 ∨ q.natDegree = 2) with h1 | h2
    · have hroot : p5.eval (-q.coeff 0) = 0 := by
        rw [hpq, Polynomial.eval_mul, hq.eq_X_add_C h1]; simp
      rw [hp5_eq] at hroot
      simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C] at hroot
      exact p31_mod5_no_roots (-q.coeff 0) hroot
    · have hh_ne : h ≠ 0 := fun hh0 ↦ hp5_mon.ne_zero (by rw [hpq, hh0, mul_zero])
      have hdeg_sum : p5.natDegree = q.natDegree + h.natDegree := by
        rw [hpq, Polynomial.natDegree_mul hq.ne_zero hh_ne]
      have hh_deg : h.natDegree = 3 := by omega
      have hh_mon : h.Monic := by
        have hlc := hp5_mon.leadingCoeff
        rw [hpq, Polynomial.leadingCoeff_mul, hq.leadingCoeff, one_mul] at hlc; exact hlc
      let a := q.coeff 1; let b := q.coeff 0
      let c := h.coeff 2; let d := h.coeff 1; let e := h.coeff 0
      have hmul : q * h =
          Polynomial.X ^ 5 + Polynomial.C (c + a) * Polynomial.X ^ 4 +
            Polynomial.C (d + a * c + b) * Polynomial.X ^ 3 +
            Polynomial.C (e + a * d + b * c) * Polynomial.X ^ 2 +
            Polynomial.C (b * d + a * e) * Polynomial.X + Polynomial.C (b * e) := by
        rw [eq_poly2_of_monic_natDegree_two hq h2,
          eq_poly3_of_monic_natDegree_three hh_mon hh_deg, poly_mul_2_3_coeffs]
      have hc_eq : ∀ k : ℕ, (q * h).coeff k = p5.coeff k := fun k ↦ by rw [← hpq]
      have hc4 := hc_eq 4; have hc3 := hc_eq 3; have hc2 := hc_eq 2
      have hc1 := hc_eq 1; have hc0 := hc_eq 0
      rw [hmul, hp5_eq] at hc4 hc3 hc2 hc1 hc0
      simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_C] at hc4 hc3 hc2 hc1 hc0
      have hc4' : c + a = 4 := by simpa using hc4
      have hc3' : d + a * c + b = 0 := by simpa using hc3
      have hc2' : e + a * d + b * c = 2 := by simpa using hc2
      have hc1' : b * d + a * e = 4 := by simpa using hc1
      have hc0' : b * e = 2 := by simpa using hc0
      have hc_val : c = 4 - a := eq_sub_of_add_eq hc4'
      have hd_val : d = -b - a * c := by linear_combination hc3'
      have he_val : e = 2 - b * c - a * d := by linear_combination hc2'
      rw [hc_val] at hd_val he_val; rw [hd_val] at he_val
      rw [hd_val, he_val] at hc1'; rw [he_val] at hc0'
      exact p31_mod5_no_quad_pair a b hc1' hc0'
  have hZ : Irreducible p31 :=
    Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 5)) p31 p31_monic hZ5
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    p31_monic.isPrimitive).mp hZ

private lemma exists_root_p31 : ∃ w : ℝ, Polynomial.aeval w p31 = 0 := by
  let f : ℝ → ℝ := fun x ↦ x ^ 5 - 26 * x ^ 4 - 5 * x ^ 3 - 38 * x ^ 2 - 36 * x - 8
  have hf_eq : ∀ x : ℝ, Polynomial.aeval x p31 = f x := fun x ↦ by
    simp [f, p31, map_neg, map_ofNat]; ring
  have hcont : ContinuousOn f (Set.Icc 26 27) := (by fun_prop : Continuous f).continuousOn
  have h0 : (0 : ℝ) ∈ Set.Icc (f 26) (f 27) := by
    dsimp only [f]; constructor <;> norm_num
  obtain ⟨w, _, hw⟩ := intermediate_value_Icc (by norm_num : (26 : ℝ) ≤ 27) hcont h0
  exact ⟨w, (hf_eq w).trans hw⟩

end CubicAndQuinticRoots

/-! ### 4. Helper Bit-Count and Real `(25_4)`, `(26_4)`, and `(31_4)` Configurations -/

section BitCountHelper

private def maskBitCount (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => maskBitCount m k + if m.testBit k then 1 else 0

private lemma card_filter_testBit_eq_maskBitCount (m n : ℕ) :
    #{j : Fin n | m.testBit j.1 = true} = maskBitCount m n := by
  rw [Finset.card_filter]
  induction n with
  | zero => simp [maskBitCount]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, maskBitCount, ← ih]
    simp

private def m4 (a b c d k : ℕ) : ℕ :=
  if k < 2 then if k = 0 then a else b else if k = 2 then c else d

private lemma vec3_0 {α : Type*} (a b c : α) : ![a, b, c] 0 = a := by rfl
private lemma vec3_1 {α : Type*} (a b c : α) : ![a, b, c] 1 = b := by rfl
private lemma vec3_2 {α : Type*} (a b c : α) : ![a, b, c] 2 = c := by rfl

private structure Vec3Z where
  x0 : ℤ
  x1 : ℤ
  x2 : ℤ
private def Vec3Z.toFun (u : Vec3Z) : Fin 3 → ℤ := ![u.x0, u.x1, u.x2]
private def Vec3Z.neg (u : Vec3Z) : Vec3Z := ⟨-u.x0, -u.x1, -u.x2⟩

private structure Pt3 where
  p0 : Vec3Z
  p1 : Vec3Z
  p2 : Vec3Z
private def Pt3.toFun (p : Pt3) : Fin 3 → Fin 3 → ℤ := ![p.p0.toFun, p.p1.toFun, p.p2.toFun]

private def ptQuad3 (a b c : Vec3Z) (k : ℕ) : Pt3 :=
  ⟨a, if k < 2 then b else b.neg, if k % 2 == 0 then c else c.neg⟩

private def checkTriCols (f : ℕ → ℕ → Bool) (m i : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 => (f i j == m.testBit j) && checkTriCols f m i j

private lemma checkTriCols_spec (f : ℕ → ℕ → Bool) (m i : ℕ) : ∀ n : ℕ,
    checkTriCols f m i n = true → ∀ j : ℕ, j < n → f i j = m.testBit j
  | 0, _, _, hj => by omega
  | n + 1, h, j, hj => by
    simp only [checkTriCols, Bool.and_eq_true, beq_iff_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact checkTriCols_spec f m i n h.2 j hlt
    · exact h.1

private def checkTriRows (f : ℕ → ℕ → Bool) (mask : ℕ → ℕ) : ℕ → Bool
  | 0 => true
  | i + 1 => checkTriCols f (mask i) i (i + 1) && checkTriRows f mask i

private lemma checkTriRows_spec (f : ℕ → ℕ → Bool) (mask : ℕ → ℕ) : ∀ n : ℕ,
    checkTriRows f mask n = true →
    ∀ i : ℕ, i < n → ∀ j : ℕ, j ≤ i → f i j = (mask i).testBit j
  | 0, _, _, hi, _, _ => by omega
  | n + 1, h, i, hi, j, hj => by
    simp only [checkTriRows, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact checkTriRows_spec f mask n h.2 i hlt j hj
    · exact checkTriCols_spec f (mask i) i (i + 1) h.1 j (Nat.lt_succ_of_le hj)

private def checkMaskPair (mask : ℕ → ℕ) (mi i : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 =>
    let mj := mask j
    (mi != mj) && (mi.testBit j == mj.testBit i) && checkMaskPair mask mi i j

private lemma checkMaskPair_spec (mask : ℕ → ℕ) (mi i : ℕ) : ∀ m : ℕ,
    checkMaskPair mask mi i m = true →
    ∀ j : ℕ, j < m → mi ≠ mask j ∧ mi.testBit j = (mask j).testBit i
  | 0, _, _, hj => by omega
  | m + 1, h, j, hj => by
    simp only [checkMaskPair, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact checkMaskPair_spec mask mi i m h.2 j hlt
    · exact h.1

private def checkMasks (mask : ℕ → ℕ) (n k bound : ℕ) : ℕ → Bool
  | 0 => true
  | i + 1 =>
    let mi := mask i
    decide (mi < bound) && (maskBitCount mi n == k) &&
      checkMaskPair mask mi i i && checkMasks mask n k bound i

private lemma checkMasks_spec (mask : ℕ → ℕ) (n k bound : ℕ) : ∀ m : ℕ,
    checkMasks mask n k bound m = true →
    (∀ i : ℕ, i < m → mask i < bound) ∧
    (∀ i : ℕ, i < m → maskBitCount (mask i) n = k) ∧
    (∀ i : ℕ, i < m → ∀ j : ℕ, j < i →
      mask i ≠ mask j ∧ (mask i).testBit j = (mask j).testBit i)
  | 0, _ => ⟨fun _ h ↦ by omega, fun _ h ↦ by omega, fun _ h ↦ by omega⟩
  | m + 1, h => by
    simp only [checkMasks, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨hlt, hcnt⟩, hpair⟩, hprev⟩
    rcases checkMasks_spec mask n k bound m hprev with ⟨ih_lt, ih_cnt, ih_pair⟩
    refine ⟨fun i hi ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (ih_lt i) (· ▸ hlt),
      fun i hi ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (ih_cnt i) (· ▸ hcnt),
      fun i hi j hj ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (fun h' ↦ ih_pair i h' j hj)
        (fun h' ↦ by subst h'; exact checkMaskPair_spec mask (mask i) i i hpair j hj)⟩

private lemma isGeomConfig_of_diagPolarCheck {K : Type*} [Field K] {n k d : ℕ} (hd : 0 < d)
    (rule : Fin d → ℤ) (r : K) (hr : r ^ d = evalVec r rule)
    (hnz : ∀ v : Fin d → ℤ, v ≠ 0 → evalVec r v ≠ 0)
    (A B C : Fin d → ℤ) (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (pts : Fin n → Fin 3 → Fin d → ℤ) (hpts : ∀ i : Fin n, pts i ≠ 0)
    (mask : ℕ → ℕ) (f : ℕ → ℕ → Bool)
    (hf_eq : ∀ i j : Fin n, f i.1 j.1 = decide (algDotDiag rule A B C (pts i) (pts j) = 0))
    (hf_symm : ∀ i j : ℕ, i < n → j < n → f i j = f j i)
    (hmask : checkMasks mask n k (2 ^ n) n = true)
    (hadj_ok : checkTriRows f mask n = true) :
    ∃ P L : Finset (ℙ K (Fin 3 → K)), IsGeomConfig n k P L ∧ IsSelfPolarConfig P L := by
  have hm := checkMasks_spec mask n k (2 ^ n) n hmask
  refine isGeomConfig_of_diagPolarMask hd rule r hr hnz A B C hA hB hC pts hpts
    (fun i ↦ mask i.1) (fun i j ↦ ?_) (fun i ↦ hm.1 i.1 i.2)
    (fun i₁ i₂ hlt ↦ (hm.2.2 i₂.1 i₂.2 i₁.1 hlt).1.symm)
    (fun i ↦ (card_filter_testBit_eq_maskBitCount (mask i.1) n).trans (hm.2.1 i.1 i.2))
  rw [← hf_eq i j]
  by_cases hij : j.1 ≤ i.1
  · exact checkTriRows_spec f mask n hadj_ok i.1 i.2 j.1 hij
  · have hlt : i.1 < j.1 := Nat.lt_of_not_ge hij
    rw [hf_symm i.1 j.1 i.2 j.2, ← (hm.2.2 j.1 j.2 i.1 hlt).2]
    exact checkTriRows_spec f mask n hadj_ok j.1 j.2 i.1 (Nat.le_of_lt hlt)

end BitCountHelper

section Config25

private def rule25 : Fin 3 → ℤ := ![2, 1, 0]
private def wtA25 : Fin 3 → ℤ := ![1, 0, 0]
private def wtB25 : Fin 3 → ℤ := ![0, 1, 0]
private def wtC25 : Fin 3 → ℤ := ![0, 1, 0]

private def getPt25 (i : ℕ) : Pt3 :=
  if i < 13 then
    if i < 5 then
      if i < 1 then ⟨⟨1, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩
      else if i < 3 then ⟨⟨0, 0, 0⟩, ⟨1, 0, 0⟩, if i = 1 then ⟨0, 1, 0⟩ else ⟨0, -1, 0⟩⟩
      else ⟨⟨0, 0, 0⟩, ⟨0, 1, 0⟩, if i = 3 then ⟨1, 0, 0⟩ else ⟨-1, 0, 0⟩⟩
    else if i < 9 then ptQuad3 ⟨1, 1, 0⟩ ⟨0, 1, 0⟩ ⟨1, 0, 0⟩ (i - 5)
    else ptQuad3 ⟨1, 1, 0⟩ ⟨1, 0, 0⟩ ⟨0, 1, 0⟩ (i - 9)
  else if i < 21 then
    if i < 17 then ptQuad3 ⟨0, 1, 1⟩ ⟨1, 1, 1⟩ ⟨1, 0, 0⟩ (i - 13)
    else ptQuad3 ⟨0, 1, 0⟩ ⟨1, 0, 0⟩ ⟨1, 0, 0⟩ (i - 17)
  else ptQuad3 ⟨0, 1, 1⟩ ⟨1, 0, 0⟩ ⟨1, 1, 1⟩ (i - 21)

private def pts25 (i : Fin 25) : Fin 3 → Fin 3 → ℤ := (getPt25 i.1).toFun

private def getMask25 (i : ℕ) : ℕ :=
  if i < 12 then
    if i < 4 then m4 30 209 297 3077 i
    else if i < 8 then m4 4611 17858564 8978434 4464642 (i - 4)
    else m4 2244612 5308432 2654216 17055752 (i - 8)
  else if i < 20 then
    if i < 16 then m4 8527888 17305728 9439488 4326432 (i - 12)
    else m4 2359872 4231424 2164864 16786496 (i - 16)
  else if i < 24 then m4 8405536 328960 164480 1069120 (i - 20)
  else 534560

private def mul25c0 (u v : Fin 3 → ℤ) : ℤ :=
  u 0 * v 0 + 2 * (u 1 * v 2 + u 2 * v 1)

private def mul25c1 (u v : Fin 3 → ℤ) : ℤ :=
  u 0 * v 1 + u 1 * v 0 + (u 1 * v 2 + u 2 * v 1) + 2 * (u 2 * v 2)

private def mul25c2 (u v : Fin 3 → ℤ) : ℤ :=
  u 0 * v 2 + u 1 * v 1 + u 2 * v 0 + u 2 * v 2

private def mul25 (u v : Fin 3 → ℤ) : Fin 3 → ℤ :=
  ![mul25c0 u v, mul25c1 u v, mul25c2 u v]

private lemma algMul_rule25 (u v : Fin 3 → ℤ) : algMul rule25 u v = mul25 u v := by
  ext i
  fin_cases i <;>
    simp [algMul, algHornerMul, algMulX, rule25, mul25, mul25c0, mul25c1, mul25c2] <;> ring

private def mul25Z0 (u v : Vec3Z) : ℤ := u.x0 * v.x0 + 2 * (u.x1 * v.x2 + u.x2 * v.x1)
private def mul25Z1 (u v : Vec3Z) : ℤ :=
  u.x0 * v.x1 + u.x1 * v.x0 + (u.x1 * v.x2 + u.x2 * v.x1) + 2 * (u.x2 * v.x2)
private def mul25Z2 (u v : Vec3Z) : ℤ := u.x0 * v.x2 + u.x1 * v.x1 + u.x2 * v.x0 + u.x2 * v.x2

private def dotDiag25PtBool (p q : Pt3) : Bool :=
  (mul25Z0 p.p0 q.p0 + 2 * (mul25Z2 p.p1 q.p1 + mul25Z2 p.p2 q.p2) == 0) &&
  (mul25Z1 p.p0 q.p0 + (mul25Z0 p.p1 q.p1 + mul25Z2 p.p1 q.p1) +
    (mul25Z0 p.p2 q.p2 + mul25Z2 p.p2 q.p2) == 0) &&
  (mul25Z2 p.p0 q.p0 + mul25Z1 p.p1 q.p1 + mul25Z1 p.p2 q.p2 == 0)

private lemma dotDiag25PtBool_comm (p q : Pt3) :
    dotDiag25PtBool p q = dotDiag25PtBool q p := by
  have h0 : ∀ u v : Vec3Z, mul25Z0 u v = mul25Z0 v u := fun _ _ ↦ by simp only [mul25Z0]; ring
  have h1 : ∀ u v : Vec3Z, mul25Z1 u v = mul25Z1 v u := fun _ _ ↦ by simp only [mul25Z1]; ring
  have h2 : ∀ u v : Vec3Z, mul25Z2 u v = mul25Z2 v u := fun _ _ ↦ by simp only [mul25Z2]; ring
  dsimp only [dotDiag25PtBool]
  rw [h0 p.p0 q.p0, h2 p.p1 q.p1, h2 p.p2 q.p2, h1 p.p0 q.p0, h0 p.p1 q.p1, h0 p.p2 q.p2,
    h2 p.p0 q.p0, h1 p.p1 q.p1, h1 p.p2 q.p2]

private lemma dotDiag25PtBool_eq_decide (p q : Pt3) :
    dotDiag25PtBool p q = decide (algDotDiag rule25 wtA25 wtB25 wtC25 p.toFun q.toFun = 0) := by
  rw [algDotDiag]; simp only [algMul_rule25]
  have hc0 : mul25 wtA25 (mul25 (p.toFun 0) (q.toFun 0)) 0 +
      mul25 wtB25 (mul25 (p.toFun 1) (q.toFun 1)) 0 +
      mul25 wtC25 (mul25 (p.toFun 2) (q.toFun 2)) 0 =
      mul25Z0 p.p0 q.p0 + 2 * (mul25Z2 p.p1 q.p1 + mul25Z2 p.p2 q.p2) := by
    simp only [mul25, wtA25, wtB25, wtC25, mul25c0, mul25c2, mul25Z0, mul25Z2,
      Pt3.toFun, Vec3Z.toFun, vec3_0, vec3_1, vec3_2]; ring
  have hc1 : mul25 wtA25 (mul25 (p.toFun 0) (q.toFun 0)) 1 +
      mul25 wtB25 (mul25 (p.toFun 1) (q.toFun 1)) 1 +
      mul25 wtC25 (mul25 (p.toFun 2) (q.toFun 2)) 1 =
      mul25Z1 p.p0 q.p0 + (mul25Z0 p.p1 q.p1 + mul25Z2 p.p1 q.p1) +
        (mul25Z0 p.p2 q.p2 + mul25Z2 p.p2 q.p2) := by
    simp only [mul25, wtA25, wtB25, wtC25, mul25c0, mul25c1, mul25c2, mul25Z0, mul25Z1, mul25Z2,
      Pt3.toFun, Vec3Z.toFun, vec3_0, vec3_1, vec3_2]; ring
  have hc2 : mul25 wtA25 (mul25 (p.toFun 0) (q.toFun 0)) 2 +
      mul25 wtB25 (mul25 (p.toFun 1) (q.toFun 1)) 2 +
      mul25 wtC25 (mul25 (p.toFun 2) (q.toFun 2)) 2 =
      mul25Z2 p.p0 q.p0 + mul25Z1 p.p1 q.p1 + mul25Z1 p.p2 q.p2 := by
    simp only [mul25, wtA25, wtB25, wtC25, mul25c1, mul25c2, mul25Z1, mul25Z2,
      Pt3.toFun, Vec3Z.toFun, vec3_0, vec3_1, vec3_2]; ring
  apply Bool.eq_iff_iff.mpr
  simp only [dotDiag25PtBool, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, funext_iff,
    Pi.zero_apply, Pi.add_apply, Fin.forall_fin_succ, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, IsEmpty.forall_iff, and_true, and_assoc]
  rw [hc0, hc1, hc2]

private lemma pts25_ne_zero : ∀ i : Fin 25, pts25 i ≠ 0 := fun i h ↦ by
  have hb := (by decide : ∀ j : Fin 25, ((getPt25 j.1).p0.x0 != 0) ||
    ((getPt25 j.1).p0.x1 != 0) || ((getPt25 j.1).p1.x0 != 0) ||
    ((getPt25 j.1).p1.x1 != 0) = true) i
  change ((pts25 i 0 0 != 0) || (pts25 i 0 1 != 0) || (pts25 i 1 0 != 0) ||
    (pts25 i 1 1 != 0)) = true at hb
  rw [h] at hb; simp at hb

end Config25

section Config26

private def rule26 : Fin 3 → ℤ := ![1, -1, -1]
private def wtA26 : Fin 3 → ℤ := ![0, 1, 1]
private def wtB26 : Fin 3 → ℤ := ![1, -1, 0]
private def wtC26 : Fin 3 → ℤ := ![0, 1, 0]

private def getPt26 (i : ℕ) : Pt3 :=
  if i < 10 then
    if i < 4 then
      if i < 2 then ⟨⟨0, 0, 0⟩, ⟨1, 0, 0⟩, if i = 0 then ⟨1, 0, 0⟩ else ⟨-1, 0, 0⟩⟩
      else ⟨⟨0, 0, 0⟩, ⟨1, 0, 0⟩, if i = 2 then ⟨0, 1, 0⟩ else ⟨0, -1, 0⟩⟩
    else if i < 8 then
      if i < 6 then ⟨⟨1, 0, 0⟩, ⟨0, 0, 0⟩, if i = 4 then ⟨1, 0, 0⟩ else ⟨-1, 0, 0⟩⟩
      else ⟨⟨1, 0, 0⟩, ⟨0, 0, 0⟩, if i = 6 then ⟨0, 1, 0⟩ else ⟨0, -1, 0⟩⟩
    else ⟨⟨1, 0, 0⟩, if i = 8 then ⟨1, 0, 0⟩ else ⟨-1, 0, 0⟩, ⟨0, 0, 0⟩⟩
  else if i < 18 then
    if i < 14 then ptQuad3 ⟨1, 0, 1⟩ ⟨1, 2, 1⟩ ⟨2, 0, 0⟩ (i - 10)
    else ptQuad3 ⟨1, 0, -1⟩ ⟨1, 2, 1⟩ ⟨2, 0, 0⟩ (i - 14)
  else if i < 22 then ptQuad3 ⟨1, 0, 1⟩ ⟨1, 0, 1⟩ ⟨2, 0, 0⟩ (i - 18)
  else ptQuad3 ⟨1, 0, -1⟩ ⟨1, 0, 1⟩ ⟨2, 0, 0⟩ (i - 22)

private def pts26 (i : Fin 26) : Fin 3 → Fin 3 → ℤ := (getPt26 i.1).toFun

private def getMask26 (i : ℕ) : ℕ :=
  if i < 12 then
    if i < 4 then m4 104448 156672 26738688 40108032 i
    else if i < 8 then m4 2631680 1315840 42106880 21053440 (i - 4)
    else m4 50343936 12585984 8389154 4194833 (i - 8)
  else if i < 20 then
    if i < 16 then m4 33554721 16777490 589954 393281 (i - 12)
    else m4 2113665 1081410 557096 278548 (i - 16)
  else if i < 24 then m4 2228260 1114136 2696 1604 (i - 20)
  else if i = 24 then 8580 else 4424

private def mul26c0 (u v : Fin 3 → ℤ) : ℤ :=
  u 0 * v 0 + (u 1 * v 2 + u 2 * v 1) - u 2 * v 2

private def mul26c1 (u v : Fin 3 → ℤ) : ℤ :=
  u 0 * v 1 + u 1 * v 0 - (u 1 * v 2 + u 2 * v 1) + 2 * (u 2 * v 2)

private def mul26c2 (u v : Fin 3 → ℤ) : ℤ :=
  u 0 * v 2 + u 1 * v 1 + u 2 * v 0 - (u 1 * v 2 + u 2 * v 1)

private def mul26 (u v : Fin 3 → ℤ) : Fin 3 → ℤ :=
  ![mul26c0 u v, mul26c1 u v, mul26c2 u v]

private lemma algMul_rule26 (u v : Fin 3 → ℤ) : algMul rule26 u v = mul26 u v := by
  ext i
  fin_cases i <;>
    simp [algMul, algHornerMul, algMulX, rule26, mul26, mul26c0, mul26c1, mul26c2] <;> ring

private def mul26Z0 (u v : Vec3Z) : ℤ :=
  u.x0 * v.x0 + (u.x1 * v.x2 + u.x2 * v.x1) - u.x2 * v.x2
private def mul26Z1 (u v : Vec3Z) : ℤ :=
  u.x0 * v.x1 + u.x1 * v.x0 - (u.x1 * v.x2 + u.x2 * v.x1) + 2 * (u.x2 * v.x2)
private def mul26Z2 (u v : Vec3Z) : ℤ :=
  u.x0 * v.x2 + u.x1 * v.x1 + u.x2 * v.x0 - (u.x1 * v.x2 + u.x2 * v.x1)

private def dotDiag26PtBool (p q : Pt3) : Bool :=
  (mul26Z1 p.p0 q.p0 + (mul26Z0 p.p1 q.p1 - mul26Z2 p.p1 q.p1) +
    mul26Z2 p.p2 q.p2 == 0) &&
  ((mul26Z0 p.p0 q.p0 - mul26Z1 p.p0 q.p0 + mul26Z2 p.p0 q.p0) +
    (-mul26Z0 p.p1 q.p1 + mul26Z1 p.p1 q.p1 + mul26Z2 p.p1 q.p1) +
    (mul26Z0 p.p2 q.p2 - mul26Z2 p.p2 q.p2) == 0) &&
  ((mul26Z0 p.p0 q.p0 - mul26Z2 p.p0 q.p0) +
    (-mul26Z1 p.p1 q.p1 + 2 * mul26Z2 p.p1 q.p1) +
    (mul26Z1 p.p2 q.p2 - mul26Z2 p.p2 q.p2) == 0)

private lemma dotDiag26PtBool_comm (p q : Pt3) :
    dotDiag26PtBool p q = dotDiag26PtBool q p := by
  have h0 : ∀ u v : Vec3Z, mul26Z0 u v = mul26Z0 v u := fun _ _ ↦ by simp only [mul26Z0]; ring
  have h1 : ∀ u v : Vec3Z, mul26Z1 u v = mul26Z1 v u := fun _ _ ↦ by simp only [mul26Z1]; ring
  have h2 : ∀ u v : Vec3Z, mul26Z2 u v = mul26Z2 v u := fun _ _ ↦ by simp only [mul26Z2]; ring
  dsimp only [dotDiag26PtBool]
  rw [h1 p.p0 q.p0, h0 p.p1 q.p1, h2 p.p1 q.p1, h2 p.p2 q.p2, h0 p.p0 q.p0, h2 p.p0 q.p0,
    h1 p.p1 q.p1, h0 p.p2 q.p2, h1 p.p2 q.p2]

private lemma dotDiag26PtBool_eq_decide (p q : Pt3) :
    dotDiag26PtBool p q = decide (algDotDiag rule26 wtA26 wtB26 wtC26 p.toFun q.toFun = 0) := by
  rw [algDotDiag]; simp only [algMul_rule26]
  have hc0 : mul26 wtA26 (mul26 (p.toFun 0) (q.toFun 0)) 0 +
      mul26 wtB26 (mul26 (p.toFun 1) (q.toFun 1)) 0 +
      mul26 wtC26 (mul26 (p.toFun 2) (q.toFun 2)) 0 =
      mul26Z1 p.p0 q.p0 + (mul26Z0 p.p1 q.p1 - mul26Z2 p.p1 q.p1) + mul26Z2 p.p2 q.p2 := by
    simp only [mul26, wtA26, wtB26, wtC26, mul26c0, mul26c1, mul26c2, mul26Z0, mul26Z1, mul26Z2,
      Pt3.toFun, Vec3Z.toFun, vec3_0, vec3_1, vec3_2]; ring
  have hc1 : mul26 wtA26 (mul26 (p.toFun 0) (q.toFun 0)) 1 +
      mul26 wtB26 (mul26 (p.toFun 1) (q.toFun 1)) 1 +
      mul26 wtC26 (mul26 (p.toFun 2) (q.toFun 2)) 1 =
      (mul26Z0 p.p0 q.p0 - mul26Z1 p.p0 q.p0 + mul26Z2 p.p0 q.p0) +
        (-mul26Z0 p.p1 q.p1 + mul26Z1 p.p1 q.p1 + mul26Z2 p.p1 q.p1) +
        (mul26Z0 p.p2 q.p2 - mul26Z2 p.p2 q.p2) := by
    simp only [mul26, wtA26, wtB26, wtC26, mul26c0, mul26c1, mul26c2, mul26Z0, mul26Z1, mul26Z2,
      Pt3.toFun, Vec3Z.toFun, vec3_0, vec3_1, vec3_2]; ring
  have hc2 : mul26 wtA26 (mul26 (p.toFun 0) (q.toFun 0)) 2 +
      mul26 wtB26 (mul26 (p.toFun 1) (q.toFun 1)) 2 +
      mul26 wtC26 (mul26 (p.toFun 2) (q.toFun 2)) 2 =
      (mul26Z0 p.p0 q.p0 - mul26Z2 p.p0 q.p0) +
        (-mul26Z1 p.p1 q.p1 + 2 * mul26Z2 p.p1 q.p1) +
        (mul26Z1 p.p2 q.p2 - mul26Z2 p.p2 q.p2) := by
    simp only [mul26, wtA26, wtB26, wtC26, mul26c0, mul26c1, mul26c2, mul26Z0, mul26Z1, mul26Z2,
      Pt3.toFun, Vec3Z.toFun, vec3_0, vec3_1, vec3_2]; ring
  apply Bool.eq_iff_iff.mpr
  simp only [dotDiag26PtBool, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, funext_iff,
    Pi.zero_apply, Pi.add_apply, Fin.forall_fin_succ, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, IsEmpty.forall_iff, and_true, and_assoc]
  rw [hc0, hc1, hc2]

private lemma pts26_ne_zero : ∀ i : Fin 26, pts26 i ≠ 0 := fun i h ↦ by
  have hb := (by decide : ∀ j : Fin 26,
    ((getPt26 j.1).p0.x0 != 0) || ((getPt26 j.1).p1.x0 != 0) = true) i
  change ((pts26 i 0 0 != 0) || (pts26 i 1 0 != 0)) = true at hb
  rw [h] at hb; simp at hb

end Config26

section Config31

private def rule31 : Fin 5 → ℤ := ![8, 36, 38, 5, 26]
private def wtA31 : Fin 5 → ℤ := ![-4044, -11040, 3729, -6504, 243]
private def wtB31 : Fin 5 → ℤ := ![-7840, -16126, 2139, -10058, 381]
private def wtC31 : Fin 5 → ℤ := ![-60816, -126168, 20208, -83736, 3168]

private structure Vec5Z where
  x0 : ℤ
  x1 : ℤ
  x2 : ℤ
  x3 : ℤ
  x4 : ℤ
private def Vec5Z.toFun (u : Vec5Z) : Fin 5 → ℤ := ![u.x0, u.x1, u.x2, u.x3, u.x4]
private def Vec5Z.ofFun (u : Fin 5 → ℤ) : Vec5Z := ⟨u 0, u 1, u 2, u 3, u 4⟩

private structure Pt31 where
  p0 : Vec5Z
  p1 : Vec5Z
  p2 : Vec5Z
private def Pt31.toFun (p : Pt31) : Fin 3 → Fin 5 → ℤ := ![p.p0.toFun, p.p1.toFun, p.p2.toFun]

private def Vec5Z.neg (u : Vec5Z) : Vec5Z := ⟨-u.x0, -u.x1, -u.x2, -u.x3, -u.x4⟩
private def v50 (x : ℤ) : Vec5Z := ⟨x, 0, 0, 0, 0⟩

private def ptQuad (a b c : Vec5Z) (k : ℕ) : Pt31 :=
  ⟨a, if k < 2 then b else b.neg, if k % 2 == 0 then c else c.neg⟩

private def getPt31 (i : ℕ) : Pt31 :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then ⟨v50 1, v50 0, v50 0⟩
        else let c := ⟨-112, -353, 26, -263, 10⟩
          ⟨v50 0, v50 348, if i < 2 then c else c.neg⟩
      else if i < 5 then
        let c := ⟨151, 558, -193, 374, -14⟩
        ⟨v50 0, v50 174, if i < 4 then c else c.neg⟩
      else
        let b := ⟨2534, 5257, -842, 3489, -132⟩
        ⟨v50 58, if i < 6 then b else b.neg, v50 0⟩
    else if i < 11 then
      ptQuad (v50 1392) ⟨9888, 20004, -3762, 13500, -510⟩
        ⟨-7840, -16126, 2139, -10058, 381⟩ (i - 7)
    else
      ptQuad (v50 116) ⟨-1404, -2218, 241, -1502, 57⟩ (v50 (-58)) (i - 11)
  else if i < 23 then
    if i < 19 then
      ptQuad (v50 696) (v50 696) ⟨-3644, -7770, 1109, -5254, 199⟩ (i - 15)
    else
      ptQuad (v50 696) (v50 696) ⟨8444, 18358, -2911, 11554, -437⟩ (i - 19)
  else if i < 27 then
    ptQuad (v50 232) ⟨-22416, -46220, 6720, -30320, 1148⟩
      ⟨3304, 7180, -1057, 4728, -179⟩ (i - 23)
  else
    ptQuad (v50 348) ⟨5292, 10002, -1881, 6750, -255⟩ ⟨302, 1116, -386, 748, -28⟩ (i - 27)

private def pts31 (i : Fin 31) : Fin 3 → Fin 5 → ℤ := (getPt31 i.1).toFun

private def getMask31 (i : ℕ) : ℕ :=
  if i < 16 then
    if i < 8 then
      if i < 4 then m4 30 1161 785 18435 i
      else m4 12293 6684672 1671168 1090523138 (i - 4)
    else if i < 12 then m4 545261572 335560708 167780354 134742280 (i - 8)
    else m4 269484176 538969104 1077936648 1083179072 (i - 12)
  else if i < 24 then
    if i < 20 then m4 554172480 306184224 203423776 33622080 (i - 16)
    else m4 67145792 8658976 16924704 270565632 (i - 20)
  else if i < 28 then m4 138477696 1074398208 538182144 17042432 (i - 24)
  else if i = 28 then 8524288 else if i = 29 then 67182848 else 33603712

private def mulVec5Z (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℤ) (u v : Vec5Z) : ℤ :=
  c0 * u.x0 * v.x0 + c1 * (u.x0 * v.x1 + u.x1 * v.x0) +
    c2 * (u.x0 * v.x2 + u.x1 * v.x1 + u.x2 * v.x0) +
    c3 * (u.x0 * v.x3 + u.x1 * v.x2 + u.x2 * v.x1 + u.x3 * v.x0) +
    c4 * (u.x0 * v.x4 + u.x1 * v.x3 + u.x2 * v.x2 + u.x3 * v.x1 + u.x4 * v.x0) +
    c5 * (u.x1 * v.x4 + u.x2 * v.x3 + u.x3 * v.x2 + u.x4 * v.x1) +
    c6 * (u.x2 * v.x4 + u.x3 * v.x3 + u.x4 * v.x2) +
    c7 * (u.x3 * v.x4 + u.x4 * v.x3) + c8 * u.x4 * v.x4

private def isRatVec5 (u : Vec5Z) : Bool :=
  (u.x1 == 0) && (u.x2 == 0) && (u.x3 == 0) && (u.x4 == 0)

private def mulVec5ZFast (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℤ) (u v : Vec5Z) : ℤ :=
  if isRatVec5 u then
    if isRatVec5 v then c0 * u.x0 * v.x0
    else u.x0 * (c0 * v.x0 + c1 * v.x1 + c2 * v.x2 + c3 * v.x3 + c4 * v.x4)
  else if isRatVec5 v then
    v.x0 * (c0 * u.x0 + c1 * u.x1 + c2 * u.x2 + c3 * u.x3 + c4 * u.x4)
  else mulVec5Z c0 c1 c2 c3 c4 c5 c6 c7 c8 u v

private lemma mulVec5ZFast_eq (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℤ) (u v : Vec5Z) :
    mulVec5ZFast c0 c1 c2 c3 c4 c5 c6 c7 c8 u v =
      mulVec5Z c0 c1 c2 c3 c4 c5 c6 c7 c8 u v := by
  dsimp only [mulVec5ZFast]
  split_ifs with hu hv hv2
  · simp only [isRatVec5, Bool.and_eq_true, beq_iff_eq] at hu hv
    simp only [mulVec5Z, hu.1.1.1, hu.1.1.2, hu.1.2, hu.2,
      hv.1.1.1, hv.1.1.2, hv.1.2, hv.2]; ring
  · simp only [isRatVec5, Bool.and_eq_true, beq_iff_eq] at hu
    simp only [mulVec5Z, hu.1.1.1, hu.1.1.2, hu.1.2, hu.2]; ring
  · simp only [isRatVec5, Bool.and_eq_true, beq_iff_eq] at hv2
    simp only [mulVec5Z, hv2.1.1.1, hv2.1.1.2, hv2.1.2, hv2.2]; ring
  · rfl

private def mulA31c0 := mulVec5ZFast (-4044) 1944 (-1488) 864 576 384 7680 242688 6390528
private def mulA31c1 := mulVec5ZFast (-11040) 4704 (-4752) 2400 3456 2304 34944 1099776 29000064
private def mulA31c2 := mulVec5ZFast 3729 (-1806) (-2364) (-648) 5136 5280 38784 1187712 31454784
private def mulA31c3 := mulVec5ZFast (-6504) 4944 (-2736) (-1824) (-288) 5376 10080 190464 5181792
private def mulA31c4 := mulVec5ZFast 243 (-186) 108 72 48 960 30336 798816 20959680

private def mulA31 (u v : Fin 5 → ℤ) : Fin 5 → ℤ :=
  let a := Vec5Z.ofFun u; let b := Vec5Z.ofFun v
  ![mulA31c0 a b, mulA31c1 a b, mulA31c2 a b, mulA31c3 a b, mulA31c4 a b]

private def mulB31c0 := mulVec5ZFast (-7840) 3048 (-1216) 736 (-128) 1152 37888 1002752 26306048
private def mulB31c1 := mulVec5ZFast (-16126) 5876 (-2424) 2096 160 5056 171648 4550272 119379968
private def mulB31c2 := mulVec5ZFast 2139 (-1648) 100 1072 1488 5632 185024 4934720 129504000
private def mulB31c3 := mulVec5ZFast (-10058) 4044 (-2408) 560 992 2208 29312 811744 21376000
private def mulB31c4 := mulVec5ZFast 381 (-152) 92 (-16) 144 4736 125344 3288256 86306400

private def mulB31 (u v : Fin 5 → ℤ) : Fin 5 → ℤ :=
  let a := Vec5Z.ofFun u; let b := Vec5Z.ofFun v
  ![mulB31c0 a b, mulB31c1 a b, mulB31c2 a b, mulB31c3 a b, mulB31c4 a b]

private def mulC31c0 :=
  mulVec5ZFast (-60816) 25344 (-10944) 3840 (-1152) (-768) (-71040) (-1843968) (-48338304)
private def mulC31c1 :=
  mulVec5ZFast (-126168) 53232 (-23904) 6336 (-1344) (-4608) (-320448) (-8368896) (-219366336)
private def mulC31c2 :=
  mulVec5ZFast 20208 (-5784) 1248 (-5664) 864 (-4992) (-342048) (-9079296) (-237975840)
private def mulC31c3 :=
  mulVec5ZFast (-83736) 36048 (-12624) 3648 (-6384) 384 (-49392) (-1494528) (-39290736)
private def mulC31c4 :=
  mulVec5ZFast 3168 (-1368) 480 (-144) (-96) (-8880) (-230496) (-6042288) (-158594016)

private def mulC31 (u v : Fin 5 → ℤ) : Fin 5 → ℤ :=
  let a := Vec5Z.ofFun u; let b := Vec5Z.ofFun v
  ![mulC31c0 a b, mulC31c1 a b, mulC31c2 a b, mulC31c3 a b, mulC31c4 a b]

private def mul31c0 (u v : Fin 5 → ℤ) : ℤ :=
  u 0 * v 0 + 8 * (u 1 * v 4 + u 2 * v 3 + u 3 * v 2 + u 4 * v 1) + 208 * (u 2 * v 4 +
    u 3 * v 3 + u 4 * v 2) + 5448 * (u 3 * v 4 + u 4 * v 3) + 142992 * (u 4 * v 4)
private def mul31c1 (u v : Fin 5 → ℤ) : ℤ :=
  u 0 * v 1 + u 1 * v 0 + 36 * (u 1 * v 4 + u 2 * v 3 + u 3 * v 2 + u 4 * v 1) + 944 *
    (u 2 * v 4 + u 3 * v 3 + u 4 * v 2) + 24724 * (u 3 * v 4 + u 4 * v 3) + 648912 * (u 4 * v 4)
private def mul31c2 (u v : Fin 5 → ℤ) : ℤ :=
  u 0 * v 2 + u 1 * v 1 + u 2 * v 0 + 38 * (u 1 * v 4 + u 2 * v 3 + u 3 * v 2 + u 4 * v 1) +
    1024 * (u 2 * v 4 + u 3 * v 3 + u 4 * v 2) + 26822 * (u 3 * v 4 + u 4 * v 3) +
    703936 * (u 4 * v 4)
private def mul31c3 (u v : Fin 5 → ℤ) : ℤ :=
  u 0 * v 3 + u 1 * v 2 + u 2 * v 1 + u 3 * v 0 + 5 * (u 1 * v 4 + u 2 * v 3 + u 3 * v 2 +
    u 4 * v 1) + 168 * (u 2 * v 4 + u 3 * v 3 + u 4 * v 2) + 4429 * (u 3 * v 4 + u 4 * v 3) +
    116192 * (u 4 * v 4)
private def mul31c4 (u v : Fin 5 → ℤ) : ℤ :=
  u 0 * v 4 + u 1 * v 3 + u 2 * v 2 + u 3 * v 1 + u 4 * v 0 + 26 * (u 1 * v 4 + u 2 * v 3 +
    u 3 * v 2 + u 4 * v 1) + 681 * (u 2 * v 4 + u 3 * v 3 + u 4 * v 2) +
    17874 * (u 3 * v 4 + u 4 * v 3) + 469153 * (u 4 * v 4)
private def mul31 (u v : Fin 5 → ℤ) : Fin 5 → ℤ :=
  ![mul31c0 u v, mul31c1 u v, mul31c2 u v, mul31c3 u v, mul31c4 u v]

private lemma fin5_fun_eq {f g : Fin 5 → ℤ}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3) (h4 : f 4 = g 4) :
    f = g :=
  funext fun i ↦ by fin_cases i <;> assumption

private lemma fin5_vec_eq {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℤ}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) (h4 : a4 = b4) :
    ![a0, a1, a2, a3, a4] = ![b0, b1, b2, b3, b4] := by
  subst h0 h1 h2 h3 h4; rfl

private lemma vec5_0 {α : Type*} (a b c d e : α) : ![a, b, c, d, e] 0 = a := by rfl
private lemma vec5_1 {α : Type*} (a b c d e : α) : ![a, b, c, d, e] 1 = b := by rfl
private lemma vec5_2 {α : Type*} (a b c d e : α) : ![a, b, c, d, e] 2 = c := by rfl
private lemma vec5_3 {α : Type*} (a b c d e : α) : ![a, b, c, d, e] 3 = d := by rfl
private lemma vec5_4 {α : Type*} (a b c d e : α) : ![a, b, c, d, e] 4 = e := by rfl

private lemma algMulX_rule31 (v : Fin 5 → ℤ) :
    algMulX rule31 v =
      ![8 * v 4, v 0 + 36 * v 4, v 1 + 38 * v 4, v 2 + 5 * v 4, v 3 + 26 * v 4] := by
  ext i; fin_cases i <;> simp [algMulX, rule31] <;> ring

private def mul31Step (c : ℤ) (v w : Fin 5 → ℤ) : Fin 5 → ℤ :=
  ![c * v 0 + 8 * w 4, c * v 1 + w 0 + 36 * w 4, c * v 2 + w 1 + 38 * w 4,
    c * v 3 + w 2 + 5 * w 4, c * v 4 + w 3 + 26 * w 4]

private lemma mul31Step_vec5 (c : ℤ) (v : Fin 5 → ℤ) (w0 w1 w2 w3 w4 : ℤ) :
    mul31Step c v ![w0, w1, w2, w3, w4] =
      ![c * v 0 + 8 * w4, c * v 1 + w0 + 36 * w4, c * v 2 + w1 + 38 * w4,
        c * v 3 + w2 + 5 * w4, c * v 4 + w3 + 26 * w4] := by
  dsimp only [mul31Step]
  rw [vec5_0, vec5_1, vec5_2, vec5_3, vec5_4]

private lemma algHornerMul_rule31_step {m : ℕ} (u : Fin (m + 1) → ℤ) (v : Fin 5 → ℤ) :
    algHornerMul rule31 u v =
      mul31Step (u 0) v (algHornerMul rule31 (fun j ↦ u j.succ) v) := by
  refine fin5_fun_eq ?_ ?_ ?_ ?_ ?_ <;>
    · change u 0 * v _ + algMulX rule31 _ _ = _
      rw [algMulX_rule31]
      simp only [mul31Step, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4, add_assoc]

private lemma algHornerMul_rule31_0 (z : Fin 0 → ℤ) (v : Fin 5 → ℤ) :
    algHornerMul rule31 z v = 0 := by rfl

private lemma algHornerMul_rule31_1 (u : Fin 1 → ℤ) (v : Fin 5 → ℤ) :
    algHornerMul rule31 u v = ![u 0 * v 0, u 0 * v 1, u 0 * v 2, u 0 * v 3, u 0 * v 4] := by
  rw [algHornerMul_rule31_step, algHornerMul_rule31_0]
  refine fin5_fun_eq ?_ ?_ ?_ ?_ ?_ <;>
    simp only [mul31Step, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4, Pi.zero_apply,
      mul_zero, add_zero]

private lemma algHornerMul_rule31_2 (u : Fin 2 → ℤ) (v : Fin 5 → ℤ) :
    algHornerMul rule31 u v = ![
      u 0 * v 0 + 8 * (u 1 * v 4), u 0 * v 1 + u 1 * v 0 + 36 * (u 1 * v 4),
      u 0 * v 2 + u 1 * v 1 + 38 * (u 1 * v 4), u 0 * v 3 + u 1 * v 2 + 5 * (u 1 * v 4),
      u 0 * v 4 + u 1 * v 3 + 26 * (u 1 * v 4)] := by
  rw [algHornerMul_rule31_step, algHornerMul_rule31_1, mul31Step_vec5]
  rw [show u (Fin.succ (0 : Fin 1)) = u 1 from rfl]

private lemma algHornerMul_rule31_3 (u : Fin 3 → ℤ) (v : Fin 5 → ℤ) :
    algHornerMul rule31 u v = ![
      u 0 * v 0 + 8 * (u 1 * v 4) + 8 * (u 2 * v 3) + 208 * (u 2 * v 4),
      u 0 * v 1 + u 1 * v 0 + 36 * (u 1 * v 4) + 36 * (u 2 * v 3) + 944 * (u 2 * v 4),
      u 0 * v 2 + u 1 * v 1 + 38 * (u 1 * v 4) + u 2 * v 0 + 38 * (u 2 * v 3) + 1024 * (u 2 * v 4),
      u 0 * v 3 + u 1 * v 2 + 5 * (u 1 * v 4) + u 2 * v 1 + 5 * (u 2 * v 3) + 168 * (u 2 * v 4),
      u 0 * v 4 + u 1 * v 3 + 26 * (u 1 * v 4) + u 2 * v 2 + 26 * (u 2 * v 3) +
        681 * (u 2 * v 4)] := by
  rw [algHornerMul_rule31_step, algHornerMul_rule31_2, mul31Step_vec5]
  rw [show u (Fin.succ (0 : Fin 2)) = u 1 from rfl, show u (Fin.succ (1 : Fin 2)) = u 2 from rfl]
  exact fin5_vec_eq (by ring) (by ring) (by ring) (by ring) (by ring)

private lemma algHornerMul_rule31_4 (u : Fin 4 → ℤ) (v : Fin 5 → ℤ) :
    algHornerMul rule31 u v = ![
      u 0 * v 0 + 8 * (u 1 * v 4) + 8 * (u 2 * v 3) + 208 * (u 2 * v 4) + 8 * (u 3 * v 2) +
        208 * (u 3 * v 3) + 5448 * (u 3 * v 4),
      u 0 * v 1 + u 1 * v 0 + 36 * (u 1 * v 4) + 36 * (u 2 * v 3) + 944 * (u 2 * v 4) +
        36 * (u 3 * v 2) + 944 * (u 3 * v 3) + 24724 * (u 3 * v 4),
      u 0 * v 2 + u 1 * v 1 + 38 * (u 1 * v 4) + u 2 * v 0 + 38 * (u 2 * v 3) + 1024 * (u 2 * v 4) +
        38 * (u 3 * v 2) + 1024 * (u 3 * v 3) + 26822 * (u 3 * v 4),
      u 0 * v 3 + u 1 * v 2 + 5 * (u 1 * v 4) + u 2 * v 1 + 5 * (u 2 * v 3) + 168 * (u 2 * v 4) +
        u 3 * v 0 + 5 * (u 3 * v 2) + 168 * (u 3 * v 3) + 4429 * (u 3 * v 4),
      u 0 * v 4 + u 1 * v 3 + 26 * (u 1 * v 4) + u 2 * v 2 + 26 * (u 2 * v 3) + 681 * (u 2 * v 4) +
        u 3 * v 1 + 26 * (u 3 * v 2) + 681 * (u 3 * v 3) + 17874 * (u 3 * v 4)] := by
  rw [algHornerMul_rule31_step, algHornerMul_rule31_3, mul31Step_vec5]
  rw [show u (Fin.succ (0 : Fin 3)) = u 1 from rfl, show u (Fin.succ (1 : Fin 3)) = u 2 from rfl,
    show u (Fin.succ (2 : Fin 3)) = u 3 from rfl]
  exact fin5_vec_eq (by ring) (by ring) (by ring) (by ring) (by ring)

private lemma algMul_rule31 (u v : Fin 5 → ℤ) : algMul rule31 u v = mul31 u v := by
  dsimp only [algMul]
  rw [algHornerMul_rule31_step, algHornerMul_rule31_4, mul31Step_vec5]
  rw [show u (Fin.succ (0 : Fin 4)) = u 1 from rfl, show u (Fin.succ (1 : Fin 4)) = u 2 from rfl,
    show u (Fin.succ (2 : Fin 4)) = u 3 from rfl, show u (Fin.succ (3 : Fin 4)) = u 4 from rfl]
  dsimp only [mul31, mul31c0, mul31c1, mul31c2, mul31c3, mul31c4]
  exact fin5_vec_eq (by ring) (by ring) (by ring) (by ring) (by ring)

private lemma mul31_row (u v : Fin 5 → ℤ) (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℤ)
    (h : 8 * c0 + 36 * c1 + 38 * c2 + 5 * c3 + 26 * c4 = c5 ∧
      208 * c0 + 944 * c1 + 1024 * c2 + 168 * c3 + 681 * c4 = c6 ∧
      5448 * c0 + 24724 * c1 + 26822 * c2 + 4429 * c3 + 17874 * c4 = c7 ∧
      142992 * c0 + 648912 * c1 + 703936 * c2 + 116192 * c3 + 469153 * c4 = c8) :
    c0 * mul31c0 u v + c1 * mul31c1 u v + c2 * mul31c2 u v +
      c3 * mul31c3 u v + c4 * mul31c4 u v =
      mulVec5ZFast c0 c1 c2 c3 c4 c5 c6 c7 c8 (Vec5Z.ofFun u) (Vec5Z.ofFun v) := by
  rcases h with ⟨rfl, rfl, rfl, rfl⟩
  rw [mulVec5ZFast_eq]
  simp only [mul31c0, mul31c1, mul31c2, mul31c3, mul31c4, mulVec5Z, Vec5Z.ofFun]; ring

private lemma mul31_wtA31_lin (w : Fin 5 → ℤ) :
    mul31 wtA31 w = ![
      (-4044) * w 0 + 1944 * w 1 + (-1488) * w 2 + 864 * w 3 + 576 * w 4,
      (-11040) * w 0 + 4704 * w 1 + (-4752) * w 2 + 2400 * w 3 + 3456 * w 4,
      3729 * w 0 + (-1806) * w 1 + (-2364) * w 2 + (-648) * w 3 + 5136 * w 4,
      (-6504) * w 0 + 4944 * w 1 + (-2736) * w 2 + (-1824) * w 3 + (-288) * w 4,
      243 * w 0 + (-186) * w 1 + 108 * w 2 + 72 * w 3 + 48 * w 4] := by
  ext i; fin_cases i <;> simp [mul31, wtA31, mul31c0, mul31c1, mul31c2, mul31c3, mul31c4] <;> ring

private lemma mul31_wtA31 (u v : Fin 5 → ℤ) : mul31 wtA31 (mul31 u v) = mulA31 u v := by
  rw [mul31_wtA31_lin]
  dsimp only [mul31, mulA31, mulA31c0, mulA31c1, mulA31c2, mulA31c3, mulA31c4]
  refine fin5_fun_eq ?_ ?_ ?_ ?_ ?_ <;> exact mul31_row u v _ _ _ _ _ _ _ _ _ (by decide)

private lemma mul31_wtB31_lin (w : Fin 5 → ℤ) :
    mul31 wtB31 w = ![
      (-7840) * w 0 + 3048 * w 1 + (-1216) * w 2 + 736 * w 3 + (-128) * w 4,
      (-16126) * w 0 + 5876 * w 1 + (-2424) * w 2 + 2096 * w 3 + 160 * w 4,
      2139 * w 0 + (-1648) * w 1 + 100 * w 2 + 1072 * w 3 + 1488 * w 4,
      (-10058) * w 0 + 4044 * w 1 + (-2408) * w 2 + 560 * w 3 + 992 * w 4,
      381 * w 0 + (-152) * w 1 + 92 * w 2 + (-16) * w 3 + 144 * w 4] := by
  ext i; fin_cases i <;> simp [mul31, wtB31, mul31c0, mul31c1, mul31c2, mul31c3, mul31c4] <;> ring

private lemma mul31_wtB31 (u v : Fin 5 → ℤ) : mul31 wtB31 (mul31 u v) = mulB31 u v := by
  rw [mul31_wtB31_lin]
  dsimp only [mul31, mulB31, mulB31c0, mulB31c1, mulB31c2, mulB31c3, mulB31c4]
  refine fin5_fun_eq ?_ ?_ ?_ ?_ ?_ <;> exact mul31_row u v _ _ _ _ _ _ _ _ _ (by decide)

private lemma mul31_wtC31_lin (w : Fin 5 → ℤ) :
    mul31 wtC31 w = ![
      (-60816) * w 0 + 25344 * w 1 + (-10944) * w 2 + 3840 * w 3 + (-1152) * w 4,
      (-126168) * w 0 + 53232 * w 1 + (-23904) * w 2 + 6336 * w 3 + (-1344) * w 4,
      20208 * w 0 + (-5784) * w 1 + 1248 * w 2 + (-5664) * w 3 + 864 * w 4,
      (-83736) * w 0 + 36048 * w 1 + (-12624) * w 2 + 3648 * w 3 + (-6384) * w 4,
      3168 * w 0 + (-1368) * w 1 + 480 * w 2 + (-144) * w 3 + (-96) * w 4] := by
  ext i; fin_cases i <;> simp [mul31, wtC31, mul31c0, mul31c1, mul31c2, mul31c3, mul31c4] <;> ring

private lemma mul31_wtC31 (u v : Fin 5 → ℤ) : mul31 wtC31 (mul31 u v) = mulC31 u v := by
  rw [mul31_wtC31_lin]
  dsimp only [mul31, mulC31, mulC31c0, mulC31c1, mulC31c2, mulC31c3, mulC31c4]
  refine fin5_fun_eq ?_ ?_ ?_ ?_ ?_ <;> exact mul31_row u v _ _ _ _ _ _ _ _ _ (by decide)

private def dotDiag31PtBool (p q : Pt31) : Bool :=
  (mulA31c0 p.p0 q.p0 + mulB31c0 p.p1 q.p1 + mulC31c0 p.p2 q.p2 == 0) &&
  (mulA31c1 p.p0 q.p0 + mulB31c1 p.p1 q.p1 + mulC31c1 p.p2 q.p2 == 0) &&
  (mulA31c2 p.p0 q.p0 + mulB31c2 p.p1 q.p1 + mulC31c2 p.p2 q.p2 == 0) &&
  (mulA31c3 p.p0 q.p0 + mulB31c3 p.p1 q.p1 + mulC31c3 p.p2 q.p2 == 0) &&
  (mulA31c4 p.p0 q.p0 + mulB31c4 p.p1 q.p1 + mulC31c4 p.p2 q.p2 == 0)

private lemma forall_fin5_eq_zero (f : Fin 5 → ℤ) :
    (f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0 ∧ f 4 = 0) ↔ ∀ i : Fin 5, f i = 0 :=
  ⟨fun ⟨h0, h1, h2, h3, h4⟩ i ↦ by fin_cases i <;> assumption,
   fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4⟩⟩

private lemma dotDiag31PtBool_eq_decide (p q : Pt31) :
    dotDiag31PtBool p q = decide (algDotDiag rule31 wtA31 wtB31 wtC31 p.toFun q.toFun = 0) := by
  rw [algDotDiag]
  simp only [algMul_rule31, mul31_wtA31, mul31_wtB31, mul31_wtC31]
  apply Bool.eq_iff_iff.mpr
  have hpt : ∀ x : Vec5Z, Vec5Z.ofFun x.toFun = x := fun x ↦ by cases x; rfl
  simp only [dotDiag31PtBool, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, funext_iff,
    Pi.zero_apply, Pi.add_apply, ← forall_fin5_eq_zero, mulA31, mulB31, mulC31, Pt31.toFun,
    vec3_0, vec3_1, vec3_2, vec5_0, vec5_1, vec5_2, vec5_3, vec5_4, hpt]
  exact ⟨fun ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ ↦ ⟨h0, h1, h2, h3, h4⟩,
    fun ⟨h0, h1, h2, h3, h4⟩ ↦ ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩⟩

private lemma mul31_comm (u v : Fin 5 → ℤ) : mul31 u v = mul31 v u := by
  refine fin5_fun_eq ?_ ?_ ?_ ?_ ?_ <;>
    simp only [mul31, mul31c0, mul31c1, mul31c2, mul31c3, mul31c4,
      vec5_0, vec5_1, vec5_2, vec5_3, vec5_4] <;> ring

private lemma algDotDiag_rule31_comm (p q : Fin 3 → Fin 5 → ℤ) :
    algDotDiag rule31 wtA31 wtB31 wtC31 p q = algDotDiag rule31 wtA31 wtB31 wtC31 q p := by
  rw [algDotDiag, algDotDiag]
  simp only [algMul_rule31]
  rw [mul31_comm (p 0) (q 0), mul31_comm (p 1) (q 1), mul31_comm (p 2) (q 2)]

private lemma dotDiag31PtBool_comm (p q : Pt31) : dotDiag31PtBool p q = dotDiag31PtBool q p := by
  rw [dotDiag31PtBool_eq_decide, dotDiag31PtBool_eq_decide, algDotDiag_rule31_comm]

private lemma pts31_ne_zero : ∀ i : Fin 31, pts31 i ≠ 0 := fun i h ↦ by
  have hb := (by decide : ∀ j : Fin 31,
    ((getPt31 j.1).p0.x0 != 0) || ((getPt31 j.1).p1.x0 != 0) = true) i
  change ((pts31 i 0 0 != 0) || (pts31 i 1 0 != 0)) = true at hb
  rw [h] at hb; simp at hb

end Config31

section Realizations

private lemma masks25_ok : checkMasks getMask25 25 4 (2 ^ 25) 25 = true := by decide

private lemma tri25_ok :
    checkTriRows (fun i j ↦ dotDiag25PtBool (getPt25 i) (getPt25 j)) getMask25 25 = true := by
  decide

private lemma masks26_ok : checkMasks getMask26 26 4 (2 ^ 26) 26 = true := by decide

private lemma tri26_ok :
    checkTriRows (fun i j ↦ dotDiag26PtBool (getPt26 i) (getPt26 j)) getMask26 26 = true := by
  decide

private lemma masks31_ok : checkMasks getMask31 31 4 (2 ^ 31) 31 = true := by decide

private lemma tri31_ok :
    checkTriRows (fun i j ↦ dotDiag31PtBool (getPt31 i) (getPt31 j)) getMask31 31 = true := by
  decide

/-- Realization of a self-polar geometric `(25_4)` configuration over `ℝ` (`ℚ(t)` with
`t³ = t + 2`). -/
theorem exists_isGeomConfig_and_isSelfPolarConfig_twentyFive_four_real :
    ∃ P L : Finset (ℙ ℝ (Fin 3 → ℝ)), IsGeomConfig 25 4 P L ∧ IsSelfPolarConfig P L := by
  obtain ⟨t, ht⟩ := exists_root_p25
  have hrule : t ^ 3 = evalVec t rule25 := by
    have h0 : Polynomial.aeval t p25 = t ^ 3 - t - 2 := by
      simp [p25, map_neg, map_ofNat]; ring
    rw [h0] at ht
    have h1 : evalVec t rule25 = t + 2 := by
      simp [evalVec_apply, rule25, Fin.sum_univ_three]; ring
    rw [h1]
    linear_combination ht
  have hnz : ∀ v : Fin 3 → ℤ, v ≠ 0 → evalVec t v ≠ 0 := fun _ hv ↦
    evalVec_ne_zero_of_irreducible p25_monic p25_natDegree p25_irreducible_rat ht hv
  exact isGeomConfig_of_diagPolarCheck (by decide) rule25 t hrule hnz wtA25 wtB25 wtC25
    (by decide) (by decide) (by decide) pts25 pts25_ne_zero getMask25
    (fun a b ↦ dotDiag25PtBool (getPt25 a) (getPt25 b))
    (fun i j ↦ dotDiag25PtBool_eq_decide (getPt25 i.1) (getPt25 j.1))
    (fun _ _ _ _ ↦ dotDiag25PtBool_comm _ _) masks25_ok tri25_ok

/-- Realization of a geometric `(25_4)` configuration over `ℝ`. -/
theorem exists_isGeomConfig_twentyFive_four_real :
    ∃ P L : Finset (ℙ ℝ (Fin 3 → ℝ)), IsGeomConfig 25 4 P L :=
  (exists_isGeomConfig_and_isSelfPolarConfig_twentyFive_four_real).elim fun P ⟨L, h, _⟩ ↦
    ⟨P, L, h⟩

/-- Realization of a self-polar geometric `(26_4)` configuration over `ℝ` (`ℚ(u)` with
`u³ + u² + u = 1`). -/
theorem exists_isGeomConfig_and_isSelfPolarConfig_twentySix_four_real :
    ∃ P L : Finset (ℙ ℝ (Fin 3 → ℝ)), IsGeomConfig 26 4 P L ∧ IsSelfPolarConfig P L := by
  obtain ⟨u, hu⟩ := exists_root_p26
  have hrule : u ^ 3 = evalVec u rule26 := by
    have h0 : Polynomial.aeval u p26 = u ^ 3 + u ^ 2 + u - 1 := by
      simp [p26, map_neg]; ring
    rw [h0] at hu
    have h1 : evalVec u rule26 = 1 - u - u ^ 2 := by
      simp [evalVec_apply, rule26, Fin.sum_univ_three]; ring
    rw [h1]
    linear_combination hu
  have hnz : ∀ v : Fin 3 → ℤ, v ≠ 0 → evalVec u v ≠ 0 := fun _ hv ↦
    evalVec_ne_zero_of_irreducible p26_monic p26_natDegree p26_irreducible_rat hu hv
  exact isGeomConfig_of_diagPolarCheck (by decide) rule26 u hrule hnz wtA26 wtB26 wtC26
    (by decide) (by decide) (by decide) pts26 pts26_ne_zero getMask26
    (fun a b ↦ dotDiag26PtBool (getPt26 a) (getPt26 b))
    (fun i j ↦ dotDiag26PtBool_eq_decide (getPt26 i.1) (getPt26 j.1))
    (fun _ _ _ _ ↦ dotDiag26PtBool_comm _ _) masks26_ok tri26_ok

/-- Realization of a geometric `(26_4)` configuration over `ℝ`. -/
theorem exists_isGeomConfig_twentySix_four_real :
    ∃ P L : Finset (ℙ ℝ (Fin 3 → ℝ)), IsGeomConfig 26 4 P L :=
  (exists_isGeomConfig_and_isSelfPolarConfig_twentySix_four_real).elim fun P ⟨L, h, _⟩ ↦
    ⟨P, L, h⟩

/-- Realization of a self-polar geometric `(31_4)` configuration over `ℝ` (`ℚ(w)` with
`w⁵ = 26 w⁴ + 5 w³ + 38 w² + 36 w + 8`). -/
theorem exists_isGeomConfig_and_isSelfPolarConfig_thirtyOne_four_real :
    ∃ P L : Finset (ℙ ℝ (Fin 3 → ℝ)), IsGeomConfig 31 4 P L ∧ IsSelfPolarConfig P L := by
  obtain ⟨w, hw⟩ := exists_root_p31
  have hrule : w ^ 5 = evalVec w rule31 := by
    have h0 : Polynomial.aeval w p31 =
        w ^ 5 - 26 * w ^ 4 - 5 * w ^ 3 - 38 * w ^ 2 - 36 * w - 8 := by
      simp [p31, map_neg, map_ofNat]; ring
    rw [h0] at hw
    have h1 : evalVec w rule31 =
        8 + 36 * w + 38 * w ^ 2 + 5 * w ^ 3 + 26 * w ^ 4 := by
      simp [evalVec_apply, rule31, Fin.sum_univ_succ]; ring
    rw [h1]
    linear_combination hw
  have hnz : ∀ v : Fin 5 → ℤ, v ≠ 0 → evalVec w v ≠ 0 := fun _ hv ↦
    evalVec_ne_zero_of_irreducible p31_monic p31_natDegree p31_irreducible_rat hw hv
  exact isGeomConfig_of_diagPolarCheck (by decide) rule31 w hrule hnz wtA31 wtB31 wtC31
    (by decide) (by decide) (by decide) pts31 pts31_ne_zero getMask31
    (fun a b ↦ dotDiag31PtBool (getPt31 a) (getPt31 b))
    (fun i j ↦ dotDiag31PtBool_eq_decide (getPt31 i.1) (getPt31 j.1))
    (fun _ _ _ _ ↦ dotDiag31PtBool_comm _ _) masks31_ok tri31_ok

/-- Realization of a geometric `(31_4)` configuration over `ℝ`. -/
theorem exists_isGeomConfig_thirtyOne_four_real :
    ∃ P L : Finset (ℙ ℝ (Fin 3 → ℝ)), IsGeomConfig 31 4 P L :=
  (exists_isGeomConfig_and_isSelfPolarConfig_thirtyOne_four_real).elim fun P ⟨L, h, _⟩ ↦
    ⟨P, L, h⟩

end Realizations

end PaperLib.PointConfiguration
