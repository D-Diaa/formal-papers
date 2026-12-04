module

public import PaperLib.GroupTheory.TriangleGroup.Macbeath

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.NumberTheory.LSeries.PrimesInAP
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Solvable
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Borel
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Projective

/-!
# Macbeath's Infinite Family of Projective Linear Hurwitz Groups

This module proves Macbeath's prime-family theorem: for every Macbeath prime `p`
(`p.Prime ∧ (p % 7 = 1 ∨ p % 7 = 6)`), the projective special linear group
`Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)` is a Hurwitz group. Combined with
Dirichlet's theorem on primes in arithmetic progressions (`Nat.forall_exists_prime_gt_and_modEq`),
this yields infinitely many Macbeath primes (in both residue classes `p ≡ 1 [MOD 7]` and
`p ≡ 6 [MOD 7]`) and arbitrarily large finite simple Hurwitz groups `PSL(2, 𝔽_p)`.

## Proof outline (Dickson's two-case method)

1. **Seventh-root trace element (`t ^ 3 + t ^ 2 - 2 * t - 1 = 0` in `ZMod p`).**
   When `p % 7 = 1`, Cauchy's theorem gives a primitive seventh root of unity `ω ∈ (ZMod p)ˣ`
   and `t = ω + ω⁻¹`. When `p % 7 = 6`, Cauchy's theorem gives a primitive seventh root
   `ω ∈ (GaloisField p 2)ˣ`; Frobenius yields `(ω + ω⁻¹) ^ p = ω + ω⁻¹`, placing
   `ω + ω⁻¹` in the prime subfield `ZMod p ↪ GaloisField p 2`.
2. **Explicit `(2, 3, 7)` generators in `SL(2, ZMod p)`.**
   Writing `u ^ 2 + v ^ 2 = t ^ 2 - 3` via `ZMod.sq_add_sq` gives explicit matrices
   `A, B ∈ SL(2, ZMod p)` with `A ^ 2 = -1`, `B ^ 3 = -1`, `(A * B) ^ 7 = 1`, and `[A * B] ≠ 1`,
   generating a Hurwitz subgroup `H ≤ PSL(2, ZMod p)` (non-solvable with `84 ∣ Nat.card H`).
3. **Full generation (`H = ⊤`) via Dickson's two cases.**
   * If `p ∣ Nat.card H`, Cauchy's theorem supplies a parabolic element `g ∈ H` of order `p`.
     Its `H`-conjugates cannot share a single fixed point on `OnePoint (ZMod p)` (since point
     stabilizers in `PSL(2, K)` are solvable), so two conjugates fix distinct points; conjugating
     them to `0` and `∞` produces all upper and lower transvections over the prime field `ZMod p`,
     which generate `PSL(2, ZMod p)` by `Matrix.SL2.transvection_induction`.
   * If `¬ p ∣ Nat.card H`, embed `H` into `PSL(2, GaloisField p 2)`. Every nontrivial element of
     the image `K` has nonzero square discriminant in `GaloisField p 2` and therefore fixes exactly
     `2` points of `OnePoint (GaloisField p 2)`. Orbit–stabilizer double counting on the set of
     nontrivially fixed points yields `2 - 2 / |K| = ∑_O (1 - 1 / n_O)`, forcing `2` or `3` orbits
     whose stabilizer orders either make `K` solvable (fixing a point or admitting an index-`2`
     point stabilizer) or force `|K| ∈ {12, 24, 60}`, contradicting `84 ∣ |K|`.

## Main declarations

* `Group.infinite_setOf_isMacbeathPrime`: the set `{p : ℕ | Group.IsMacbeathPrime p}` is infinite.
* `TauCeti.TriangleGroup.isHurwitzGroup_psl2_zmod_of_isMacbeathPrime`: for every Macbeath prime
  `p`, `PSL(2, ZMod p)` is a Hurwitz group.
* `TauCeti.TriangleGroup.exists_gt_isMacbeathPrime_isHurwitzGroup`: for every `N : ℕ`, there
  exists a Macbeath prime `p > N` such that `PSL(2, ZMod p)` is a Hurwitz group.
* `TauCeti.TriangleGroup.exists_gt_prime_modEq_one_isHurwitzGroup`: for every `N : ℕ`, there
  exists a prime `p > N` with `p ≡ 1 [MOD 7]` such that `PSL(2, ZMod p)` is a Hurwitz group.
* `TauCeti.TriangleGroup.exists_gt_prime_modEq_six_isHurwitzGroup`: for every `N : ℕ`, there
  exists a prime `p > N` with `p ≡ 6 [MOD 7]` such that `PSL(2, ZMod p)` is a Hurwitz group.
-/

public section

open scoped MatrixGroups
open OnePoint

namespace TauCeti.TriangleGroup

/-! ### Existence of a seventh-root trace element `t ^ 3 + t ^ 2 - 2 * t - 1 = 0` -/

section SeventhRootTrace

private theorem cubic_eq_zero_of_seventh_root {K : Type*} [Field K] {ω : K}
    (hω7 : ω ^ 7 = 1) (hω1 : ω ≠ 1) :
    (ω + ω⁻¹) ^ 3 + (ω + ω⁻¹) ^ 2 - 2 * (ω + ω⁻¹) - 1 = 0 := by
  have hω0 : ω ≠ 0 := fun h ↦ by simp [h] at hω7
  have hgeom : ω ^ 6 + ω ^ 5 + ω ^ 4 + ω ^ 3 + ω ^ 2 + ω + 1 = 0 := by
    have hmul : (ω - 1) * (ω ^ 6 + ω ^ 5 + ω ^ 4 + ω ^ 3 + ω ^ 2 + ω + 1) = ω ^ 7 - 1 := by
      ring
    rw [hω7, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hω1)
  have hkey : ω ^ 3 * ((ω + ω⁻¹) ^ 3 + (ω + ω⁻¹) ^ 2 - 2 * (ω + ω⁻¹) - 1) =
      ω ^ 6 + ω ^ 5 + ω ^ 4 + ω ^ 3 + ω ^ 2 + ω + 1 := by
    field_simp [hω0]
    ring
  rw [hgeom] at hkey
  exact (mul_eq_zero.mp hkey).resolve_left (pow_ne_zero 3 hω0)

private theorem mem_range_zmodCastHom_of_pow_eq_self {p : ℕ} [hp : Fact p.Prime]
    {F : Type*} [Field F] [CharP F p] {x : F} (hx : x ^ p = x) :
    x ∈ Set.range (ZMod.castHom dvd_rfl F) := by
  classical
  let f : ZMod p →+* F := ZMod.castHom dvd_rfl F
  let P : Polynomial F := Polynomial.X ^ p - Polynomial.X
  have hp1 : 1 < p := hp.1.one_lt
  have hP_ne : P ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hp1
  have hdeg : P.natDegree = p := by
    dsimp only [P]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hp1]
  let S : Finset F := Finset.univ.image f
  have hS_card : S.card = p := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, ZMod.card]
  have hsub : S ⊆ P.roots.toFinset := by
    intro y hy
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← map_pow,
      ZMod.pow_card, sub_self]
  have hcard_le : P.roots.toFinset.card ≤ p :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hdeg.le)
  have hSeq : S = P.roots.toFinset := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hx_mem : x ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp [P, hx]
  rw [← hSeq] at hx_mem
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hx_mem
  exact ⟨a, ha⟩

private theorem exists_trace_cubic_root {p : ℕ} [hp : Fact p.Prime]
    (hmod : p % 7 = 1 ∨ p % 7 = 6) :
    ∃ t : ZMod p, t ^ 3 + t ^ 2 - 2 * t - 1 = 0 := by
  classical
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  rcases hmod with h1 | h6
  · have hdvd : 7 ∣ Nat.card (ZMod p)ˣ := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp.1]
      exact ⟨p / 7, by omega⟩
    obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' 7 hdvd
    let ω : ZMod p := (u : ZMod p)
    have hω7 : ω ^ 7 = 1 := by
      have hu7 : u ^ 7 = 1 := by rw [← hu]; exact pow_orderOf_eq_one u
      simpa [ω, Units.val_pow_eq_pow_val] using congrArg Units.val hu7
    have hω1 : ω ≠ 1 := fun h ↦ by
      rw [show u = 1 from Units.ext h, orderOf_one] at hu; omega
    exact ⟨ω + ω⁻¹, cubic_eq_zero_of_seventh_root hω7 hω1⟩
  · let F := GaloisField p 2
    have hFucard : Nat.card Fˣ = p ^ 2 - 1 := by
      let _ : Fintype F := Fintype.ofFinite F
      rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card,
        GaloisField.card p (n := 2) (by decide)]
    have hdvd : 7 ∣ Nat.card Fˣ := by
      rw [hFucard]
      have h1le : 1 ≤ p := hp.1.pos
      have hsq : 1 ≤ p ^ 2 := by nlinarith
      have hfac : p ^ 2 - 1 = (p - 1) * (p + 1) := by zify [h1le, hsq]; ring
      rw [hfac]
      exact dvd_mul_of_dvd_right ⟨p / 7 + 1, by omega⟩ _
    obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' 7 hdvd
    let ω : F := (u : F)
    have hω7 : ω ^ 7 = 1 := by
      have hu7 : u ^ 7 = 1 := by rw [← hu]; exact pow_orderOf_eq_one u
      simpa [ω, Units.val_pow_eq_pow_val] using congrArg Units.val hu7
    have hω1 : ω ≠ 1 := fun h ↦ by
      rw [show u = 1 from Units.ext h, orderOf_one] at hu; omega
    have hωp : ω ^ p = ω⁻¹ := by
      have hp_eq : p = 7 * (p / 7) + 6 := by omega
      have hpow6 : ω ^ 6 = ω⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hω7])
      calc ω ^ p = ω ^ (7 * (p / 7) + 6) := congrArg (ω ^ ·) hp_eq
        _ = (ω ^ 7) ^ (p / 7) * ω ^ 6 := by rw [pow_add, pow_mul]
        _ = ω⁻¹ := by rw [hω7, one_pow, one_mul, hpow6]
    have ht0_pow : (ω + ω⁻¹) ^ p = ω + ω⁻¹ := by
      rw [add_pow_char, hωp, inv_pow, hωp, inv_inv, add_comm]
    obtain ⟨t, ht⟩ := mem_range_zmodCastHom_of_pow_eq_self (p := p) (F := F) ht0_pow
    refine ⟨t, (ZMod.castHom dvd_rfl F).injective ?_⟩
    rw [map_zero, map_sub, map_sub, map_add, map_pow, map_pow, map_mul, map_ofNat, map_one, ht]
    exact cubic_eq_zero_of_seventh_root hω7 hω1

end SeventhRootTrace

/-! ### Explicit `(2, 3, 7)` generators in `SL(2, ZMod p)` -/

section ExplicitGenerators

private theorem mat2_det' {R : Type*} [CommRing R] (a b c d : R) :
    (mat2 a b c d).det = a * d - b * c := by simp [Matrix.det_fin_two]

private theorem mat2_trace' {R : Type*} [AddCommMonoid R] (a b c d : R) :
    (mat2 a b c d).trace = a + d := by simp [Matrix.trace_fin_two]

private theorem mat2_mul' {R : Type*} [NonUnitalNonAssocSemiring R] (a b c d e f g h : R) :
    mat2 a b c d * mat2 e f g h =
      mat2 (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem sl2_pow_seven_eq_one_of_trace_cubic {F : Type*} [Field F]
    (M : Matrix.SpecialLinearGroup (Fin 2) F) {t : F}
    (htr : (M : Matrix (Fin 2) (Fin 2) F).trace = t)
    (ht : t ^ 3 + t ^ 2 - 2 * t - 1 = 0) :
    M ^ 7 = 1 := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one]
  set A : Matrix (Fin 2) (Fin 2) F := (M : Matrix (Fin 2) (Fin 2) F)
  have h2 : A ^ 2 = t • A - 1 := by rw [Matrix.SpecialLinearGroup.sq_eq_trace_smul_sub_one, htr]
  have hstep : ∀ c d : F,
      (c • A + d • (1 : Matrix (Fin 2) (Fin 2) F)) * A = (c * t + d) • A + (-c) • 1 := by
    intro c d
    calc (c • A + d • 1) * A = c • A ^ 2 + d • A := by
          rw [add_mul, Matrix.smul_mul, Matrix.smul_mul, ← sq, one_mul]
      _ = (c * t + d) • A + (-c) • 1 := by
          rw [h2, smul_sub, smul_smul, add_smul, _root_.neg_smul]; abel
  have h2' : A ^ 2 = t • A + (-1 : F) • (1 : Matrix (Fin 2) (Fin 2) F) := by
    rw [h2, _root_.neg_smul, one_smul, sub_eq_add_neg]
  have h3 : A ^ 3 = (t ^ 2 - 1) • A + (-t) • (1 : Matrix (Fin 2) (Fin 2) F) := by
    rw [pow_succ, h2', hstep]; congr 2; ring
  have h4 : A ^ 4 = (t ^ 3 - 2 * t) • A + (-(t ^ 2 - 1)) • (1 : Matrix (Fin 2) (Fin 2) F) := by
    rw [pow_succ, h3, hstep]; congr 2; ring
  have h5 : A ^ 5 = (t ^ 4 - 3 * t ^ 2 + 1) • A + (-(t ^ 3 - 2 * t)) •
      (1 : Matrix (Fin 2) (Fin 2) F) := by rw [pow_succ, h4, hstep]; congr 2; ring
  have h6 : A ^ 6 = (t ^ 5 - 4 * t ^ 3 + 3 * t) • A + (-(t ^ 4 - 3 * t ^ 2 + 1)) •
      (1 : Matrix (Fin 2) (Fin 2) F) := by rw [pow_succ, h5, hstep]; congr 2; ring
  have h7 : A ^ 7 = (t ^ 6 - 5 * t ^ 4 + 6 * t ^ 2 - 1) • A +
      (-(t ^ 5 - 4 * t ^ 3 + 3 * t)) • (1 : Matrix (Fin 2) (Fin 2) F) := by
    rw [pow_succ, h6, hstep]; congr 2; ring
  rw [h7, show t ^ 6 - 5 * t ^ 4 + 6 * t ^ 2 - 1 = 0 by
      linear_combination (t ^ 3 - t ^ 2 - 2 * t + 1) * ht,
    show -(t ^ 5 - 4 * t ^ 3 + 3 * t) = 1 by linear_combination (-t ^ 2 + t + 1) * ht,
    zero_smul, one_smul, zero_add]

private theorem exists_hurwitz_generators_psl2_zmod {p : ℕ} [hp : Fact p.Prime]
    (hpm : Group.IsMacbeathPrime p) :
    ∃ a b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p),
      a ^ 2 = 1 ∧ b ^ 3 = 1 ∧ (a * b) ^ 7 = 1 ∧ a * b ≠ 1 := by
  have h13 : 13 ≤ p := Group.thirteen_le_of_isMacbeathPrime hpm
  have h2ne : (2 : ZMod p) ≠ 0 := fun h ↦ by
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)); omega
  have h7ne : (7 : ZMod p) ≠ 0 := fun h ↦ by
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 7 p).mp (by simpa using h)); omega
  obtain ⟨t, ht⟩ := exists_trace_cubic_root (p := p) hpm.2
  obtain ⟨u, v, huv⟩ := ZMod.sq_add_sq p (t ^ 2 - 3)
  let inv2 : ZMod p := (2 : ZMod p)⁻¹
  have h2inv : (2 : ZMod p) * inv2 = 1 := mul_inv_cancel₀ h2ne
  let a₀ : ZMod p := (u + 1) * inv2
  let b₀ : ZMod p := (v - t) * inv2
  let c₀ : ZMod p := (v + t) * inv2
  let A : SL(2, ZMod p) := ⟨mat2 0 1 (-1) 0, by rw [mat2_det']; ring⟩
  let B : SL(2, ZMod p) := ⟨mat2 a₀ b₀ c₀ (1 - a₀), by
    rw [mat2_det']; dsimp only [a₀, b₀, c₀]
    have h4 : (4 : ZMod p) * inv2 ^ 2 = 1 := by
      calc (4 : ZMod p) * inv2 ^ 2 = (2 * inv2) ^ 2 := by ring
        _ = 1 := by rw [h2inv, one_pow]
    calc (u + 1) * inv2 * (1 - (u + 1) * inv2) - (v - t) * inv2 * ((v + t) * inv2)
        = (u + 1) * inv2 * (2 * inv2 - (u + 1) * inv2) - (v - t) * inv2 * ((v + t) * inv2) := by
            rw [h2inv]
      _ = (1 + t ^ 2 - (u ^ 2 + v ^ 2)) * inv2 ^ 2 := by ring
      _ = 4 * inv2 ^ 2 := by rw [huv]; ring
      _ = 1 := h4⟩
  have hA2 : A ^ 2 = -1 := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_pow, sq, Matrix.SpecialLinearGroup.coe_neg,
      Matrix.SpecialLinearGroup.coe_one]
    change mat2 (0 : ZMod p) 1 (-1) 0 * mat2 0 1 (-1) 0 = -(1 : Matrix (Fin 2) (Fin 2) (ZMod p))
    rw [mat2_mul']
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hB3 : B ^ 3 = -1 := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_neg,
      Matrix.SpecialLinearGroup.coe_one]
    have htrB : (B : Matrix (Fin 2) (Fin 2) (ZMod p)).trace = 1 := by
      change (mat2 a₀ b₀ c₀ (1 - a₀)).trace = 1; rw [mat2_trace']; ring
    have hBsq : (B : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ 2 =
        (B : Matrix (Fin 2) (Fin 2) (ZMod p)) - 1 := by
      rw [Matrix.SpecialLinearGroup.sq_eq_trace_smul_sub_one, htrB, one_smul]
    calc (B : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ 3
        = (B : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ 2 * B := pow_succ _ 2
      _ = ((B : Matrix (Fin 2) (Fin 2) (ZMod p)) - 1) * B := by rw [hBsq]
      _ = (B : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ 2 - B := by rw [sub_mul, ← sq, one_mul]
      _ = -1 := by rw [hBsq]; abel
  have hAB_tr : ((A * B : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)).trace = t := by
    rw [Matrix.SpecialLinearGroup.coe_mul]
    change (mat2 0 1 (-1) 0 * mat2 a₀ b₀ c₀ (1 - a₀)).trace = t
    rw [mat2_mul', mat2_trace']; dsimp only [b₀, c₀]
    calc 0 * a₀ + 1 * c₀ + (-1 * b₀ + 0 * (1 - a₀)) = (2 * inv2) * t := by ring
      _ = t := by rw [h2inv, one_mul]
  have hAB7 : (A * B) ^ 7 = 1 := sl2_pow_seven_eq_one_of_trace_cubic (A * B) hAB_tr ht
  refine ⟨(A : PSL(2, ZMod p)), (B : PSL(2, ZMod p)), ?_, ?_, ?_, ?_⟩
  · rw [← QuotientGroup.mk_pow, hA2, Matrix.ProjectiveSpecialLinearGroup.mk_neg,
      QuotientGroup.mk_one]
  · rw [← QuotientGroup.mk_pow, hB3, Matrix.ProjectiveSpecialLinearGroup.mk_neg,
      QuotientGroup.mk_one]
  · rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_pow, hAB7, QuotientGroup.mk_one]
  · intro h1
    rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff,
      Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at h1
    rcases h1 with hpos | hneg
    · have ht2 : t = 2 := by
        rw [← hAB_tr, hpos, Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one, Fintype.card_fin]
        norm_num
      rw [ht2] at ht; exact h7ne (by linear_combination ht)
    · have ht2 : t = -2 := by
        rw [← hAB_tr, hneg, Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one,
          Matrix.trace_neg, Matrix.trace_one, Fintype.card_fin]
        norm_num
      rw [ht2] at ht; exact one_ne_zero (α := ZMod p) (by linear_combination -ht)

end ExplicitGenerators

/-! ### Solvability of point stabilizers in `PSL(2, K)` -/

section PointStabilizerSolvable

private theorem isSolvable_stabilizer_infty {K : Type*} [Field K] [DecidableEq K] :
    Group.IsSolvable (MulAction.stabilizer PSL(2, K) (∞ : OnePoint K)) := by
  let f : TauCeti.SL2Borel K →* MulAction.stabilizer PSL(2, K) (∞ : OnePoint K) :=
    ((QuotientGroup.mk' (Subgroup.center SL(2, K))).domRestrict (TauCeti.SL2Borel K)).codRestrict
      (MulAction.stabilizer PSL(2, K) (∞ : OnePoint K)) fun M ↦ by
        change (M.1 : PSL(2, K)) • (∞ : OnePoint K) = ∞
        rw [Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff]
        exact TauCeti.SL2Borel.apply_one_zero M
  have hf_surj : Function.Surjective f := by
    rintro ⟨g, hg⟩; obtain ⟨M, rfl⟩ := QuotientGroup.mk_surjective g
    exact ⟨⟨M, TauCeti.SL2Borel.mem_iff.mpr
      ((Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff M).mp hg)⟩, rfl⟩
  have : Group.IsSolvable (TauCeti.SL2Borel K) :=
    Group.isSolvable_of_isSolvable_injective TauCeti.SL2Borel.toGL2Borel_injective
  exact Group.isSolvable_of_surjective hf_surj

private theorem isSolvable_stabilizer_onePoint {K : Type*} [Field K] [DecidableEq K]
    (x : OnePoint K) :
    Group.IsSolvable (MulAction.stabilizer PSL(2, K) x) := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq PSL(2, K) (∞ : OnePoint K) x
  have : Group.IsSolvable (MulAction.stabilizer PSL(2, K) (∞ : OnePoint K)) :=
    isSolvable_stabilizer_infty
  rw [← hg, MulAction.stabilizer_smul_eq_stabilizer_map_conj]
  exact Group.isSolvable_of_surjective ((MulAut.conj g).toMonoidHom.subgroupMap_surjective _)

end PointStabilizerSolvable

/-! ### Parabolic generation (`p ∣ Nat.card H`) -/

section DicksonCaseOne

private theorem isParabolic_of_orderOf_eq_prime {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p)
    {g : PSL(2, ZMod p)} (hg : orderOf g = p) :
    Matrix.ProjectiveSpecialLinearGroup.IsParabolic g := by
  obtain ⟨M₀, rfl⟩ := QuotientGroup.mk_surjective g
  have hpow : (M₀ : PSL(2, ZMod p)) ^ p = 1 := by
    have h1 := pow_orderOf_eq_one (M₀ : PSL(2, ZMod p))
    rwa [hg] at h1
  have hM0_pow : M₀ ^ p = 1 ∨ M₀ ^ p = -1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff,
      Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at hpow
    exact hpow
  have hodd : Odd p := Nat.odd_iff.mpr (hp.1.eq_two_or_odd.resolve_left (by omega))
  obtain ⟨M, hMg, hMp⟩ : ∃ M : SL(2, ZMod p), (M : PSL(2, ZMod p)) = M₀ ∧ M ^ p = 1 := by
    rcases hM0_pow with h1 | hneg
    · exact ⟨M₀, rfl, h1⟩
    · refine ⟨-M₀, Matrix.ProjectiveSpecialLinearGroup.mk_neg M₀, ?_⟩
      rw [hodd.neg_pow, hneg, neg_neg]
  rw [← hMg]
  have hne1 : (M : PSL(2, ZMod p)) ≠ 1 := by
    rw [hMg]
    intro h1
    rw [h1, orderOf_one] at hg
    omega
  set A : Matrix (Fin 2) (Fin 2) (ZMod p) := (M : Matrix (Fin 2) (Fin 2) (ZMod p))
  have hAp : A ^ p = 1 := by
    simpa [A] using congrArg (fun X : SL(2, ZMod p) ↦ (X : Matrix (Fin 2) (Fin 2) (ZMod p))) hMp
  have : CharP (Matrix (Fin 2) (Fin 2) (ZMod p)) p := ⟨fun n ↦ by
    constructor
    · intro hn
      have h00 : ((n : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0) = 0 := by rw [hn]; rfl
      simp only [Matrix.natCast_apply] at h00
      exact (ZMod.natCast_eq_zero_iff n p).mp h00
    · intro hd
      have hn : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hd
      ext i j; simp [Matrix.natCast_apply, hn]⟩
  have hnilp : (A - 1) ^ p = 0 := by
    rw [sub_pow_char_of_commute p (Commute.one_right A), hAp, one_pow, sub_self]
  have hdet0 : (A - 1).det = 0 :=
    eq_zero_of_pow_eq_zero (by rw [← Matrix.det_pow, hnilp, Matrix.det_zero])
  have hdet_formula : (A - 1).det = 2 - A.trace := by
    have hdetA : A.det = 1 := M.det_coe
    rw [Matrix.det_fin_two] at hdetA ⊢
    rw [Matrix.trace_fin_two]
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (zero_ne_one' (Fin 2)),
      Matrix.one_apply_ne (one_ne_zero' (Fin 2)), sub_zero]
    linear_combination hdetA
  have htr_sq : A.trace ^ 2 = 4 := by
    have htr : A.trace = 2 := (sub_eq_zero.mp (hdet_formula.symm.trans hdet0)).symm
    rw [htr]; norm_num
  exact (Matrix.ProjectiveSpecialLinearGroup.eq_one_or_isParabolic_of_trace_sq_eq_four
    htr_sq).resolve_left hne1

private theorem lowerLeft_transvection_mem_of_parabolic_fix_zero {K : Type*} [Field K]
    [DecidableEq K] {g : PSL(2, K)} (hg_par : Matrix.ProjectiveSpecialLinearGroup.IsParabolic g)
    (hg0 : g • ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K)) :
    ∃ d : K, d ≠ 0 ∧
      g = (Matrix.SpecialLinearGroup.transvection (one_ne_zero' (Fin 2)) d : PSL(2, K)) := by
  let S : SL(2, K) := ⟨mat2 0 (-1) 1 0, by rw [mat2_det']; ring⟩
  let s : PSL(2, K) := S
  have hs0 : s • ((0 : K) : OnePoint K) = ∞ := by
    rw [Matrix.ProjectiveSpecialLinearGroup.mk_smul_zero_eq_infty_iff]; rfl
  have hconj_inf : (s * g * s⁻¹) • (∞ : OnePoint K) = ∞ := by
    rw [mul_smul, mul_smul, inv_smul_eq_iff.mpr hs0.symm, hg0, hs0]
  have hconj_par : Matrix.ProjectiveSpecialLinearGroup.IsParabolic (s * g * s⁻¹) :=
    (Matrix.ProjectiveSpecialLinearGroup.isParabolic_conj_iff s g).mpr hg_par
  obtain ⟨x, hx0, hgx⟩ :=
    (Matrix.ProjectiveSpecialLinearGroup.isParabolic_iff_exists_eq_upperRightHom hconj_inf).mp
      hconj_par
  refine ⟨-x, neg_ne_zero.mpr hx0, ?_⟩
  have hgeq : g = s⁻¹ * Matrix.ProjectiveSpecialLinearGroup.upperRightHom x * s := by
    rw [← hgx]; group
  rw [hgeq, Matrix.ProjectiveSpecialLinearGroup.upperRightHom_apply,
    ← Matrix.ProjectiveSpecialLinearGroup.mk_inv_mul_mul]
  congr 1; apply Subtype.ext
  have hSinv : ((S⁻¹ : SL(2, K)) : Matrix (Fin 2) (Fin 2) K) = mat2 0 1 (-1) 0 := by
    rw [Matrix.SpecialLinearGroup.coe_inv]
    change Matrix.adjugate (mat2 0 (-1) 1 0) = mat2 0 1 (-1) 0
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
  have hT : (Matrix.SpecialLinearGroup.transvection (zero_ne_one' (Fin 2)) x :
      Matrix (Fin 2) (Fin 2) K) = mat2 1 x 0 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialLinearGroup.transvection_coe]
  have hTL : (Matrix.SpecialLinearGroup.transvection (one_ne_zero' (Fin 2)) (-x) :
      Matrix (Fin 2) (Fin 2) K) = mat2 1 0 (-x) 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialLinearGroup.transvection_coe]
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hSinv, hT, hTL]
  change (mat2 0 1 (-1) 0 * mat2 1 x 0 1) * mat2 0 (-1) 1 0 = mat2 1 0 (-x) 1
  rw [mat2_mul', mat2_mul']
  ext i j; fin_cases i <;> fin_cases j <;> simp

private theorem subgroup_eq_top_of_dvd_card {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p)
    {H : Subgroup PSL(2, ZMod p)} (hnsolv : ¬ Group.IsSolvable H) (hpH : p ∣ Nat.card H) :
    H = ⊤ := by
  have : NeZero (2 : ZMod p) := ⟨fun h ↦ by
    have hle := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h))
    omega⟩
  obtain ⟨g₀, hg₀_ord⟩ := exists_prime_orderOf_dvd_card' p hpH
  have hg_par : Matrix.ProjectiveSpecialLinearGroup.IsParabolic (g₀ : PSL(2, ZMod p)) :=
    isParabolic_of_orderOf_eq_prime hp2 (by simpa [Subgroup.orderOf_coe] using hg₀_ord)
  set x₀ := Matrix.ProjectiveSpecialLinearGroup.parabolicFixedPoint (g₀ : PSL(2, ZMod p))
  have hex_move : ∃ h ∈ H, h • x₀ ≠ x₀ := by
    by_contra hall; push Not at hall
    have : Group.IsSolvable (MulAction.stabilizer PSL(2, ZMod p) x₀) :=
      isSolvable_stabilizer_onePoint x₀
    exact hnsolv (Group.isSolvable_of_isSolvable_injective
      (Subgroup.inclusion_injective
        (show H ≤ MulAction.stabilizer PSL(2, ZMod p) x₀ from hall)))
  obtain ⟨h, hhH, hh_ne⟩ := hex_move
  let g₁ : PSL(2, ZMod p) := h * (g₀ : PSL(2, ZMod p)) * h⁻¹
  have hg₁H : g₁ ∈ H := H.mul_mem (H.mul_mem hhH g₀.2) (H.inv_mem hhH)
  have hg₁_par : Matrix.ProjectiveSpecialLinearGroup.IsParabolic g₁ :=
    (Matrix.ProjectiveSpecialLinearGroup.isParabolic_conj_iff h (g₀ : PSL(2, ZMod p))).mpr hg_par
  have hg₁_fp : Matrix.ProjectiveSpecialLinearGroup.parabolicFixedPoint g₁ = h • x₀ :=
    hg_par.parabolicFixedPoint_conj h
  obtain ⟨σGL, hσ_det, hσ0, hσinf⟩ := OnePoint.exists_smul_zero_infty_eq hh_ne
  let σSL : SL(2, ZMod p) := ⟨(σGL : Matrix (Fin 2) (Fin 2) (ZMod p)), hσ_det⟩
  let σ : PSL(2, ZMod p) := σSL
  have hσ_inf_eq : σ • (∞ : OnePoint (ZMod p)) = x₀ := by
    change (σSL : GL (Fin 2) (ZMod p)) • (∞ : OnePoint (ZMod p)) = x₀
    rwa [show (σSL : GL (Fin 2) (ZMod p)) = σGL from Units.ext rfl]
  have hσ_zero_eq : σ • ((0 : ZMod p) : OnePoint (ZMod p)) = h • x₀ := by
    change (σSL : GL (Fin 2) (ZMod p)) • ((0 : ZMod p) : OnePoint (ZMod p)) = h • x₀
    rwa [show (σSL : GL (Fin 2) (ZMod p)) = σGL from Units.ext rfl]
  let H' : Subgroup PSL(2, ZMod p) := H.map (MulAut.conj σ⁻¹).toMonoidHom
  have hH'_top : H' = ⊤ := by
    obtain ⟨c, hc0, hcg⟩ := hg_par.exists_conj_eq_upperRightHom hσ_inf_eq
    have hc_mem : Matrix.ProjectiveSpecialLinearGroup.upperRightHom c ∈ H' :=
      hcg ▸ ⟨g₀, g₀.2, by simp⟩
    have hup_all : ∀ x : ZMod p, Matrix.ProjectiveSpecialLinearGroup.upperRightHom x ∈ H' := by
      intro x
      have hx : x = ((x * c⁻¹).val : ℕ) • c := by
        rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
      rw [hx, AddChar.map_nsmul_eq_pow]; exact H'.pow_mem hc_mem _
    have hg₁'_par : Matrix.ProjectiveSpecialLinearGroup.IsParabolic (σ⁻¹ * g₁ * σ) :=
      (Matrix.ProjectiveSpecialLinearGroup.isParabolic_conj_iff' σ g₁).mpr hg₁_par
    have hg₁'_fix0 : (σ⁻¹ * g₁ * σ) • ((0 : ZMod p) : OnePoint (ZMod p)) =
        ((0 : ZMod p) : OnePoint (ZMod p)) := by
      rw [mul_smul, mul_smul, hσ_zero_eq, ← hg₁_fp,
        hg₁_par.smul_parabolicFixedPoint, hg₁_fp, ← hσ_zero_eq, inv_smul_smul]
    obtain ⟨d, hd0, hdg⟩ :=
      lowerLeft_transvection_mem_of_parabolic_fix_zero hg₁'_par hg₁'_fix0
    have hd_mem : (Matrix.SpecialLinearGroup.transvection (one_ne_zero' (Fin 2)) d :
        PSL(2, ZMod p)) ∈ H' := hdg ▸ ⟨g₁, hg₁H, by simp⟩
    have hlo_all : ∀ y : ZMod p,
        (Matrix.SpecialLinearGroup.transvection (one_ne_zero' (Fin 2)) y :
          PSL(2, ZMod p)) ∈ H' := by
      intro y
      have hpow : ∀ n : ℕ,
          (Matrix.SpecialLinearGroup.transvection (one_ne_zero' (Fin 2)) ((n : ZMod p) * d) :
            PSL(2, ZMod p)) =
            (Matrix.SpecialLinearGroup.transvection (one_ne_zero' (Fin 2)) d :
              PSL(2, ZMod p)) ^ n := by
        intro n
        induction n with
        | zero => simp [Matrix.SpecialLinearGroup.transvection_coeff_zero]
        | succ k ih =>
          rw [pow_succ, ← ih, ← QuotientGroup.mk_mul,
            ← Matrix.SpecialLinearGroup.transvection_add]
          congr 2; push_cast; ring
      have hy : y = ((y * d⁻¹).val : ZMod p) * d := by
        rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hd0, mul_one]
      rw [hy, hpow]; exact H'.pow_mem hd_mem _
    rw [eq_top_iff]; intro g _
    obtain ⟨M, rfl⟩ := QuotientGroup.mk_surjective g
    refine Matrix.SL2.transvection_induction
      (fun X : SL(2, ZMod p) ↦ (X : PSL(2, ZMod p)) ∈ H') ?_ ?_ M
    · intro i j hij a
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simpa [Matrix.ProjectiveSpecialLinearGroup.upperRightHom_apply] using hup_all a
      · exact hlo_all a
      · exact absurd rfl hij
    · intro X Y hX hY; rw [QuotientGroup.mk_mul]; exact H'.mul_mem hX hY
  rw [eq_top_iff]; intro g _
  obtain ⟨k, hkH, hk_eq⟩ := (show σ⁻¹ * g * σ ∈ H' by rw [hH'_top]; trivial)
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] at hk_eq
  have hkg : k = g := by simpa [mul_assoc] using congrArg (fun z ↦ σ * z * σ⁻¹) hk_eq
  rwa [← hkg]

end DicksonCaseOne

/-! ### Orbit counting in `𝔽_{p²}` (`¬ p ∣ Nat.card H`) -/

section DicksonCaseTwo

private theorem isSquare_zmodCastHom_galoisField_two {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p)
    (a : ZMod p) :
    IsSquare (ZMod.castHom dvd_rfl (GaloisField p 2) a) := by
  classical
  let F := GaloisField p 2
  let _ : Fintype F := Fintype.ofFinite F
  let f : ZMod p →+* F := ZMod.castHom dvd_rfl F
  by_cases ha : a = 0
  · subst ha; rw [map_zero]; exact IsSquare.zero
  · let u : Fˣ := Units.mk0 (f a) ((map_ne_zero_iff f f.injective).mpr ha)
    have hFcard : Nat.card Fˣ = p ^ 2 - 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card,
        GaloisField.card p (n := 2) (by decide)]
    have hodd : Odd p := Nat.odd_iff.mpr (hp.1.eq_two_or_odd.resolve_left (by omega))
    obtain ⟨m, hm⟩ : 2 ∣ p + 1 := by obtain ⟨k, rfl⟩ := hodd; exact ⟨k + 1, by ring⟩
    have hp_pow : u ^ (p - 1) = 1 := Units.ext (by
      change (f a) ^ (p - 1) = 1
      rw [← map_pow, ZMod.pow_card_sub_one_eq_one ha, map_one])
    obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hordζ : orderOf ζ = p ^ 2 - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hζ, hFcard]
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hζ u)
    have hdvd_z : ((p ^ 2 - 1 : ℕ) : ℤ) ∣ k * ((p - 1) * m : ℕ) := by
      rw [← hordζ]
      exact orderOf_dvd_iff_zpow_eq_one.mpr
        (by rw [zpow_mul, hk, zpow_natCast, pow_mul, hp_pow, one_pow])
    have hfac : p ^ 2 - 1 = 2 * ((p - 1) * m) := by
      have h1 : 1 ≤ p := hp.1.pos
      have hsq : 1 ≤ p ^ 2 := by nlinarith
      zify [h1, hsq] at hm ⊢; nlinarith
    have h2dvd : (2 : ℤ) ∣ k := by
      rw [hfac] at hdvd_z; obtain ⟨q, hq⟩ := hdvd_z; refine ⟨q, ?_⟩
      have hmul : (k - 2 * q) * ((p - 1) * m : ℕ) = 0 := by push_cast at hq ⊢; linarith
      have hne : (((p - 1) * m : ℕ) : ℤ) ≠ 0 := by
        exact_mod_cast (Nat.mul_pos (by omega : 0 < p - 1) (by omega : 0 < m)).ne'
      linarith [(mul_eq_zero.mp hmul).resolve_right hne]
    obtain ⟨j, rfl⟩ := h2dvd
    have hsq_u : (ζ ^ j) * (ζ ^ j) = u := by rw [← zpow_add, ← two_mul, hk]
    exact ⟨((ζ ^ j : Fˣ) : F), (congrArg Units.val hsq_u).symm⟩

private theorem natCard_fixedBy_eq_two_of_isSquare_discr {K : Type*} [Field K] [DecidableEq K]
    [NeZero (2 : K)] {M : SL(2, K)}
    (hdiscr_ne : (M : Matrix (Fin 2) (Fin 2) K).trace ^ 2 - 4 ≠ 0)
    (hdiscr_sq : IsSquare ((M : Matrix (Fin 2) (Fin 2) K).trace ^ 2 - 4)) :
    Nat.card (MulAction.fixedBy (OnePoint K) (M : PSL(2, K))) = 2 := by
  classical
  set a : K := (M : Matrix (Fin 2) (Fin 2) K) 0 0
  set b : K := (M : Matrix (Fin 2) (Fin 2) K) 0 1
  set c : K := (M : Matrix (Fin 2) (Fin 2) K) 1 0
  set d : K := (M : Matrix (Fin 2) (Fin 2) K) 1 1
  have hdet : a * d - b * c = 1 := by
    have h := M.det_coe; rwa [Matrix.det_fin_two] at h
  have htr : (M : Matrix (Fin 2) (Fin 2) K).trace = a + d := Matrix.trace_fin_two _
  have h2ne : (2 : K) ≠ 0 := NeZero.ne 2
  have hfix_coe : ∀ z : K, (M : PSL(2, K)) • (z : OnePoint K) = (z : OnePoint K) ↔
      c * z ^ 2 + (d - a) * z - b = 0 := by
    intro z
    rw [OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]
    simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix]
    change (if c * z + d = 0 then (∞ : OnePoint K)
      else ↑((a * z + b) / (c * z + d))) = ↑z ↔ _
    by_cases hden : c * z + d = 0
    · simp only [hden, ↓reduceIte, OnePoint.infty_ne_coe, false_iff]
      intro hq
      have hbad : a * z + b = 0 := by
        have : c * z ^ 2 + (d - a) * z - b = (c * z + d) * z - (a * z + b) := by ring
        rw [this, hden, zero_mul, zero_sub, neg_eq_zero] at hq; exact hq
      rw [eq_neg_of_add_eq_zero_right hden, eq_neg_of_add_eq_zero_right hbad] at hdet
      exact one_ne_zero (by linear_combination -hdet)
    · simp only [hden, ↓reduceIte, OnePoint.coe_eq_coe, div_eq_iff hden]
      constructor <;> intro h <;> linear_combination -h
  have hfix_inf : (M : PSL(2, K)) • (∞ : OnePoint K) = ∞ ↔ c = 0 :=
    Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff M
  by_cases hc : c = 0
  · have had_ne : d - a ≠ 0 := by
      intro hda; have haeq : d = a := sub_eq_zero.mp hda
      rw [hc, mul_zero, sub_zero, haeq] at hdet; rw [htr, haeq] at hdiscr_ne
      exact hdiscr_ne (by linear_combination 4 * hdet)
    let z₀ : K := b * (d - a)⁻¹
    have hset : (MulAction.fixedBy (OnePoint K) (M : PSL(2, K))) =
        ({∞, (z₀ : OnePoint K)} : Set (OnePoint K)) := by
      ext x; induction x using OnePoint.rec with
      | infty => rw [MulAction.mem_fixedBy, hfix_inf, Set.mem_insert_iff]; simp [hc]
      | coe z =>
        rw [MulAction.mem_fixedBy, hfix_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
        simp only [OnePoint.coe_ne_infty, false_or, OnePoint.coe_eq_coe, hc, zero_mul, zero_add]
        constructor
        · intro hz; dsimp only [z₀]; rw [← sub_eq_zero.mp hz]; field_simp [had_ne]
        · intro hz; subst hz; dsimp only [z₀]; field_simp [had_ne]; ring
    rw [hset, Nat.card_coe_set_eq, Set.ncard_pair (OnePoint.infty_ne_coe z₀)]
  · obtain ⟨r, hr⟩ := hdiscr_sq
    have hr_sq : r ^ 2 = (d - a) ^ 2 + 4 * b * c := by
      rw [sq, ← hr, htr]; linear_combination 4 * hdet
    have hr_ne : r ≠ 0 := fun h ↦ hdiscr_ne (by rw [h, mul_zero] at hr; exact hr)
    let z₁ : K := (-(d - a) + r) * (2 * c)⁻¹
    let z₂ : K := (-(d - a) - r) * (2 * c)⁻¹
    have h2c : (2 : K) * c ≠ 0 := mul_ne_zero h2ne hc
    have hz_ne : z₁ ≠ z₂ := by
      intro h
      have h1 := congrArg (· * (2 * c)) h
      simp only [z₁, z₂, inv_mul_cancel_right₀ h2c] at h1
      exact hr_ne ((mul_eq_zero.mp (show (2 : K) * r = 0 by linear_combination h1)).resolve_left
        h2ne)
    have hquad_iff : ∀ z : K, c * z ^ 2 + (d - a) * z - b = 0 ↔ z = z₁ ∨ z = z₂ := by
      intro z
      have h4c : (4 : K) * c ≠ 0 :=
        mul_ne_zero (by rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2ne h2ne) hc
      have hfact : (4 * c) * (c * z ^ 2 + (d - a) * z - b) =
          (2 * c * z + (d - a) - r) * (2 * c * z + (d - a) + r) := by linear_combination hr_sq
      constructor
      · intro hz; rw [hz, mul_zero] at hfact
        rcases mul_eq_zero.mp hfact.symm with h1 | h2
        · left; dsimp only [z₁]; apply mul_right_cancel₀ h2c
          rw [inv_mul_cancel_right₀ h2c]; linear_combination h1
        · right; dsimp only [z₂]; apply mul_right_cancel₀ h2c
          rw [inv_mul_cancel_right₀ h2c]; linear_combination h2
      · rintro (rfl | rfl) <;> apply (mul_eq_zero.mp ?_).resolve_left h4c
        · rw [hfact, show 2 * c * z₁ + (d - a) - r = 0 by
            dsimp only [z₁]; field_simp [h2c]; ring, zero_mul]
        · rw [hfact, show 2 * c * z₂ + (d - a) + r = 0 by
            dsimp only [z₂]; field_simp [h2c]; ring, mul_zero]
    have hset : (MulAction.fixedBy (OnePoint K) (M : PSL(2, K))) =
        ({(z₁ : OnePoint K), (z₂ : OnePoint K)} : Set (OnePoint K)) := by
      ext x; induction x using OnePoint.rec with
      | infty => rw [MulAction.mem_fixedBy, hfix_inf]; simp [hc]
      | coe z => rw [MulAction.mem_fixedBy, hfix_coe, hquad_iff]; simp
    rw [hset, Nat.card_coe_set_eq, Set.ncard_pair fun h ↦ hz_ne (OnePoint.coe_eq_coe.mp h)]

private theorem projectiveMap_injective_of_field {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (f : F₁ →+* F₂) :
    Function.Injective (TauCeti.SpecialLinear.projectiveMap 2 f) := by
  rw [injective_iff_map_eq_one]; intro g hg
  obtain ⟨M, rfl⟩ := QuotientGroup.mk_surjective g
  rw [TauCeti.SpecialLinear.projectiveMap_mk, QuotientGroup.eq_one_iff,
    Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at hg
  rw [QuotientGroup.eq_one_iff, Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one]
  rcases hg with h1 | hneg
  · left; apply Subtype.ext; ext i j; apply f.injective
    simpa [Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.one_apply] using
      congrArg (fun X : SL(2, F₂) ↦ (X : Matrix (Fin 2) (Fin 2) F₂) i j) h1
  · right; apply Subtype.ext; ext i j; apply f.injective
    simpa [Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.one_apply] using
      congrArg (fun X : SL(2, F₂) ↦ (X : Matrix (Fin 2) (Fin 2) F₂) i j) hneg

private theorem isSolvable_of_index_two_solvable {G : Type*} [Group G]
    (H : Subgroup G) (hidx : H.index = 2) [Group.IsSolvable H] :
    Group.IsSolvable G := by
  have : H.Normal := H.normal_of_index_eq_two hidx
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsCyclic (G ⧸ H) := isCyclic_of_prime_card (by rw [← Subgroup.index_eq_card, hidx])
  exact Group.isSolvable_of_subgroup_quotient H

private theorem burnside_orbit_formula {G X : Type*} [Group G] [Fintype G] [Finite X]
    [MulAction G X] [Fintype (Quotient (MulAction.orbitRel G X))]
    (hfix : ∀ g : G, g ≠ 1 → Nat.card (MulAction.fixedBy X g) = 2) :
    (2 : ℚ) - 2 / (Fintype.card G : ℚ) =
      ∑ ω : Quotient (MulAction.orbitRel G X),
        (1 - 1 / (Nat.card (MulAction.stabilizer G ω.out) : ℚ)) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let Ω := Quotient (MulAction.orbitRel G X)
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (G := G) (X := X)
  have h1_card : Fintype.card (MulAction.fixedBy X (1 : G)) = Fintype.card X :=
    Fintype.card_congr ⟨fun x ↦ x.1, fun x ↦ ⟨x, by simp⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsum_split : (∑ g : G, Fintype.card (MulAction.fixedBy X g)) =
      Fintype.card X + 2 * (Fintype.card G - 1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : G)), h1_card]
    have hrest : ∑ g ∈ Finset.univ.erase (1 : G), Fintype.card (MulAction.fixedBy X g) =
        ∑ _g ∈ Finset.univ.erase (1 : G), 2 :=
      Finset.sum_congr rfl fun g hg ↦ by
        rw [← Nat.card_eq_fintype_card]; exact hfix g (Finset.ne_of_mem_erase hg)
    rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      smul_eq_mul, mul_comm]
  have hX_orbits : Fintype.card X = ∑ ω : Ω, Fintype.card (MulAction.orbit G ω.out) := by
    rw [Fintype.card_congr (MulAction.selfEquivSigmaOrbits G X), Fintype.card_sigma]
  have hGne : (Fintype.card G : ℚ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := G)).ne'
  have hcard_eq : (2 : ℚ) * ((Fintype.card G : ℚ) - 1) =
      (Fintype.card Ω : ℚ) * (Fintype.card G : ℚ) -
        ∑ ω : Ω, (Fintype.card (MulAction.orbit G ω.out) : ℚ) := by
    have hnat : Fintype.card X + 2 * (Fintype.card G - 1) = Fintype.card Ω * Fintype.card G := by
      rw [← hsum_split, hburn]
    have hq := congrArg (Nat.cast (R := ℚ)) hnat
    push_cast [Nat.cast_sub (Fintype.card_pos (α := G))] at hq
    have hXq : (Fintype.card X : ℚ) =
        ∑ ω : Ω, (Fintype.card (MulAction.orbit G ω.out) : ℚ) := by
      rw [hX_orbits]; push_cast; rfl
    linarith
  have horb_div : ∀ ω : Ω,
      (Fintype.card (MulAction.orbit G ω.out) : ℚ) / (Fintype.card G : ℚ) =
        1 / (Nat.card (MulAction.stabilizer G ω.out) : ℚ) := by
    intro ω
    have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G ω.out
    rw [← Nat.card_eq_fintype_card (α := MulAction.stabilizer G ω.out)] at hos
    have hstab_ne : (Nat.card (MulAction.stabilizer G ω.out) : ℚ) ≠ 0 := by
      rw [Nat.card_eq_fintype_card]
      exact_mod_cast (Fintype.card_pos (α := MulAction.stabilizer G ω.out)).ne'
    have hos_q : (Fintype.card (MulAction.orbit G ω.out) : ℚ) *
        (Nat.card (MulAction.stabilizer G ω.out) : ℚ) = (Fintype.card G : ℚ) := by
      exact_mod_cast hos
    field_simp [hGne, hstab_ne]; linarith
  calc (2 : ℚ) - 2 / (Fintype.card G : ℚ)
      = ((2 : ℚ) * ((Fintype.card G : ℚ) - 1)) / (Fintype.card G : ℚ) := by field_simp [hGne]
    _ = ((Fintype.card Ω : ℚ) * (Fintype.card G : ℚ) -
          ∑ ω : Ω, (Fintype.card (MulAction.orbit G ω.out) : ℚ)) / (Fintype.card G : ℚ) :=
          congrArg (· / (Fintype.card G : ℚ)) hcard_eq
    _ = (Fintype.card Ω : ℚ) - ∑ ω : Ω,
          (Fintype.card (MulAction.orbit G ω.out) : ℚ) / (Fintype.card G : ℚ) := by
          rw [sub_div, mul_div_cancel_right₀ _ hGne, Finset.sum_div]
    _ = (∑ _ω : Ω, (1 : ℚ)) -
          ∑ ω : Ω, 1 / (Nat.card (MulAction.stabilizer G ω.out) : ℚ) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, horb_div]
    _ = ∑ ω : Ω, (1 - 1 / (Nat.card (MulAction.stabilizer G ω.out) : ℚ)) := by
          rw [Finset.sum_sub_distrib]

private theorem false_of_three_reciprocals {N n₁ n₂ n₃ : ℕ}
    (h84 : 84 ≤ N) (h2₁ : 2 ≤ n₁) (h2₂ : 2 ≤ n₂) (h2₃ : 2 ≤ n₃)
    (hle₁ : n₁ ≤ n₂) (hle₂ : n₂ ≤ n₃) (hneq : N ≠ 2 * n₃)
    (hsum : (1 : ℚ) / n₁ + 1 / n₂ + 1 / n₃ = 1 + 2 / N) :
    False := by
  have hNpos : (0 : ℚ) < N := by positivity
  have hNne : (N : ℚ) ≠ 0 := hNpos.ne'
  have hgt1 : (1 : ℚ) < 1 / n₁ + 1 / n₂ + 1 / n₃ := by
    have : (0 : ℚ) < 2 / N := by positivity
    linarith
  have hn₁ : n₁ = 2 := by
    have hlt : n₁ < 3 := by
      by_contra hge; push Not at hge
      have h1 : (1 : ℚ) / n₁ ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hge)
      have h2 : (1 : ℚ) / n₂ ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (le_trans hge hle₁))
      have h3 : (1 : ℚ) / n₃ ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num)
          (by exact_mod_cast (le_trans hge (le_trans hle₁ hle₂)))
      linarith
    omega
  subst hn₁
  have hn₂_cases : n₂ = 2 ∨ n₂ = 3 := by
    have hlt : n₂ < 4 := by
      by_contra hge; push Not at hge
      have h2 : (1 : ℚ) / n₂ ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hge)
      have h3 : (1 : ℚ) / n₃ ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (le_trans hge hle₂))
      have : (1 : ℚ) < 1 / 2 + 1 / n₂ + 1 / n₃ := by simpa using hgt1
      linarith
    omega
  rcases hn₂_cases with rfl | rfl
  · norm_num at hsum
    have hn₃_ne : (n₃ : ℚ) ≠ 0 := by positivity
    have hEq : (N : ℚ) = 2 * (n₃ : ℚ) := by field_simp [hn₃_ne, hNne] at hsum; linarith
    exact hneq (by exact_mod_cast hEq)
  · have hn₃_cases : n₃ = 3 ∨ n₃ = 4 ∨ n₃ = 5 := by
      have hlt : n₃ < 6 := by
        by_contra hge; push Not at hge
        have h3 : (1 : ℚ) / n₃ ≤ 1 / 6 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hge)
        have : (1 : ℚ) < 1 / 2 + 1 / 3 + 1 / n₃ := by simpa using hgt1
        linarith
      omega
    rcases hn₃_cases with rfl | rfl | rfl
    · have : N = 12 := by
        exact_mod_cast
          (show (N : ℚ) = 12 by norm_num at hsum; field_simp [hNne] at hsum; linarith)
      omega
    · have : N = 24 := by
        exact_mod_cast
          (show (N : ℚ) = 24 by norm_num at hsum; field_simp [hNne] at hsum; linarith)
      omega
    · have : N = 60 := by
        exact_mod_cast
          (show (N : ℚ) = 60 by norm_num at hsum; field_simp [hNne] at hsum; linarith)
      omega

private theorem false_of_fixedBy_eq_two {K S : Type*} [Group K] [Fintype K] [Finite S]
    [MulAction K S] (hK_nsolv : ¬ Group.IsSolvable K) (hK_84 : 84 ≤ Fintype.card K)
    (hS_fix2 : ∀ g : K, g ≠ 1 → Nat.card (MulAction.fixedBy S g) = 2)
    (hS_act : ∀ x : S, ∃ g : K, g ≠ 1 ∧ g • x = x)
    (hstab_solv : ∀ x : S, Group.IsSolvable (MulAction.stabilizer K x)) :
    False := by
  classical
  let Ω := Quotient (MulAction.orbitRel K S)
  let _ : Fintype Ω := Fintype.ofFinite Ω
  have hform := burnside_orbit_formula (G := K) (X := S) hS_fix2
  have hstab_ge2 : ∀ ω : Ω, 2 ≤ Nat.card (MulAction.stabilizer K ω.out) := by
    intro ω; obtain ⟨g, hg1, hgx⟩ := hS_act ω.out
    have : Nontrivial (MulAction.stabilizer K ω.out) :=
      ⟨⟨1, one_mem _⟩, ⟨g, hgx⟩, fun h ↦ hg1 (congrArg Subtype.val h).symm⟩
    rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hstab_lt_K : ∀ ω : Ω, Nat.card (MulAction.stabilizer K ω.out) < Fintype.card K := by
    intro ω
    have hle : Nat.card (MulAction.stabilizer K ω.out) ≤ Fintype.card K := by
      rw [Nat.card_eq_fintype_card]; exact Fintype.card_le_of_injective _ Subtype.val_injective
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have htop := Subgroup.eq_top_of_card_eq (MulAction.stabilizer K ω.out)
      (heq.trans Nat.card_eq_fintype_card.symm)
    have := hstab_solv ω.out
    let e : K ≃* MulAction.stabilizer K ω.out :=
      (Subgroup.topEquiv.symm).trans (MulEquiv.subgroupCongr htop.symm)
    exact hK_nsolv (Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective)
  have hstab_not_half : ∀ ω : Ω,
      Fintype.card K ≠ 2 * Nat.card (MulAction.stabilizer K ω.out) := by
    intro ω h2
    have hidx : (MulAction.stabilizer K ω.out).index = 2 := by
      have hmul := Subgroup.card_mul_index (MulAction.stabilizer K ω.out)
      rw [Nat.card_eq_fintype_card (α := K), h2] at hmul
      have hpos : 0 < Nat.card (MulAction.stabilizer K ω.out) := by
        rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos
      nlinarith
    have := hstab_solv ω.out
    exact hK_nsolv (isSolvable_of_index_two_solvable (MulAction.stabilizer K ω.out) hidx)
  have hΩ_le3 : Fintype.card Ω ≤ 3 := by
    have hsum_ge : (Fintype.card Ω : ℚ) / 2 ≤
        ∑ ω : Ω, (1 - 1 / (Nat.card (MulAction.stabilizer K ω.out) : ℚ)) := by
      calc (Fintype.card Ω : ℚ) / 2 = ∑ _ω : Ω, (1 / 2 : ℚ) := by simp [div_eq_mul_inv]
        _ ≤ _ := Finset.sum_le_sum fun ω _ ↦ by
            have h2 : (2 : ℚ) ≤ Nat.card (MulAction.stabilizer K ω.out) := by
              exact_mod_cast hstab_ge2 ω
            linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2) h2]
    have hpos : (0 : ℚ) < 2 / (Fintype.card K : ℚ) := by
      have := Fintype.card_pos (α := K); positivity
    have : Fintype.card Ω < 4 := by exact_mod_cast (show (Fintype.card Ω : ℚ) < 4 by linarith)
    omega
  have hΩ_ge2 : 2 ≤ Fintype.card Ω := by
    have hsum_le : ∑ ω : Ω, (1 - 1 / (Nat.card (MulAction.stabilizer K ω.out) : ℚ)) ≤
        (Fintype.card Ω : ℚ) := by
      calc _ ≤ ∑ _ω : Ω, (1 : ℚ) := Finset.sum_le_sum fun ω _ ↦ by
            have : (0 : ℚ) < 1 / (Nat.card (MulAction.stabilizer K ω.out) : ℚ) := by
              have : 0 < Nat.card (MulAction.stabilizer K ω.out) := by
                rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos
              positivity
            linarith
        _ = (Fintype.card Ω : ℚ) := by simp
    have h2div : (2 : ℚ) / (Fintype.card K : ℚ) ≤ 2 / 84 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hK_84)
    have : 1 < Fintype.card Ω := by exact_mod_cast (show (1 : ℚ) < Fintype.card Ω by linarith)
    omega
  rcases (show Fintype.card Ω = 2 ∨ Fintype.card Ω = 3 by omega) with h2 | h3
  · obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq h2
    have hsum2 : ∑ ω : Ω, (1 - 1 / (Nat.card (MulAction.stabilizer K ω.out) : ℚ)) =
        (1 - 1 / (Nat.card (MulAction.stabilizer K (e.symm 0).out) : ℚ)) +
          (1 - 1 / (Nat.card (MulAction.stabilizer K (e.symm 1).out) : ℚ)) := by
      rw [← Equiv.sum_comp e.symm, Fin.sum_univ_two]
    rw [hsum2] at hform
    have hlt0 : (1 : ℚ) / Fintype.card K <
        1 / (Nat.card (MulAction.stabilizer K (e.symm 0).out) : ℚ) :=
      one_div_lt_one_div_of_lt (by rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.card_pos)
        (by exact_mod_cast hstab_lt_K (e.symm 0))
    have hlt1 : (1 : ℚ) / Fintype.card K <
        1 / (Nat.card (MulAction.stabilizer K (e.symm 1).out) : ℚ) :=
      one_div_lt_one_div_of_lt (by rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.card_pos)
        (by exact_mod_cast hstab_lt_K (e.symm 1))
    linarith [show (2 : ℚ) / Fintype.card K = 1 / Fintype.card K + 1 / Fintype.card K by ring]
  · obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq h3
    have hsum3 : ∑ ω : Ω, (1 - 1 / (Nat.card (MulAction.stabilizer K ω.out) : ℚ)) =
        (1 - 1 / (Nat.card (MulAction.stabilizer K (e.symm 0).out) : ℚ)) +
          (1 - 1 / (Nat.card (MulAction.stabilizer K (e.symm 1).out) : ℚ)) +
          (1 - 1 / (Nat.card (MulAction.stabilizer K (e.symm 2).out) : ℚ)) := by
      rw [← Equiv.sum_comp e.symm, Fin.sum_univ_three]
    rw [hsum3] at hform
    set a := Nat.card (MulAction.stabilizer K (e.symm 0).out)
    set b := Nat.card (MulAction.stabilizer K (e.symm 1).out)
    set c := Nat.card (MulAction.stabilizer K (e.symm 2).out)
    have hrec : (1 : ℚ) / a + 1 / b + 1 / c = 1 + 2 / (Fintype.card K : ℚ) := by linarith
    rcases le_total a b with hab | hba <;> rcases le_total b c with hbc | hcb <;>
      rcases le_total a c with hac | hca
    · exact false_of_three_reciprocals hK_84 (hstab_ge2 _) (hstab_ge2 _) (hstab_ge2 _) hab hbc
        (hstab_not_half _) hrec
    · exact false_of_three_reciprocals hK_84 (hstab_ge2 _) (hstab_ge2 _) (hstab_ge2 _) hab hbc
        (hstab_not_half _) hrec
    · exact false_of_three_reciprocals hK_84 (hstab_ge2 _) (hstab_ge2 _) (hstab_ge2 _) hac hcb
        (hstab_not_half _) (by linarith)
    · exact false_of_three_reciprocals hK_84 (hstab_ge2 _) (hstab_ge2 _) (hstab_ge2 _) hca hab
        (hstab_not_half _) (by linarith)
    · exact false_of_three_reciprocals hK_84 (hstab_ge2 _) (hstab_ge2 _) (hstab_ge2 _) hba hac
        (hstab_not_half _) (by linarith)
    · exact false_of_three_reciprocals hK_84 (hstab_ge2 _) (hstab_ge2 _) (hstab_ge2 _) hbc hca
        (hstab_not_half _) (by linarith)
    · exact false_of_three_reciprocals hK_84 (hstab_ge2 _) (hstab_ge2 _) (hstab_ge2 _) hcb hba
        (hstab_not_half _) (by linarith)
    · exact false_of_three_reciprocals hK_84 (hstab_ge2 _) (hstab_ge2 _) (hstab_ge2 _) hcb hba
        (hstab_not_half _) (by linarith)

private theorem false_of_not_dvd_card {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p)
    {H : Subgroup PSL(2, ZMod p)} (hnsolv : ¬ Group.IsSolvable H)
    (h84 : 84 ≤ Nat.card H) (hndvd : ¬ p ∣ Nat.card H) :
    False := by
  classical
  let F := GaloisField p 2
  have : NeZero (2 : F) := ⟨fun h ↦ by
    have hle := Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff F p 2).mp (by simpa using h))
    omega⟩
  let f : ZMod p →+* F := ZMod.castHom dvd_rfl F
  let ι : PSL(2, ZMod p) →* PSL(2, F) := TauCeti.SpecialLinear.projectiveMap 2 f
  have hι_inj : Function.Injective ι := projectiveMap_injective_of_field f
  let K : Subgroup PSL(2, F) := H.map ι
  let hequiv : H ≃* K :=
    MulEquiv.ofBijective ((ι.domRestrict H).codRestrict K fun x ↦ ⟨x.1, x.2, rfl⟩)
      ⟨fun _ _ hab ↦ Subtype.ext (hι_inj (congrArg Subtype.val hab)),
       fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  let _ : Fintype K := Fintype.ofFinite K
  have hK_84 : 84 ≤ Fintype.card K := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_congr hequiv.toEquiv]; exact h84
  have hK_nsolv : ¬ Group.IsSolvable K := fun _ ↦
    hnsolv (Group.isSolvable_of_isSolvable_injective hequiv.injective)
  have hK_fix2 : ∀ g : K, g ≠ 1 →
      Nat.card (MulAction.fixedBy (OnePoint F) (g : PSL(2, F))) = 2 := by
    intro g hg1
    obtain ⟨h, hhH, hιh⟩ := g.2
    obtain ⟨M₀, rfl⟩ := QuotientGroup.mk_surjective h
    rw [show (g : PSL(2, F)) = (Matrix.SpecialLinearGroup.map f M₀ : PSL(2, F)) by
      rw [← hιh]; exact TauCeti.SpecialLinear.projectiveMap_mk 2 f M₀]
    have hM₀_tr_ne : (M₀ : Matrix (Fin 2) (Fin 2) (ZMod p)).trace ^ 2 - 4 ≠ 0 := by
      intro htr0
      have htr2 : (M₀ : Matrix (Fin 2) (Fin 2) (ZMod p)).trace = 2 ∨
          (M₀ : Matrix (Fin 2) (Fin 2) (ZMod p)).trace = -2 := by
        have hfac : ((M₀ : Matrix (Fin 2) (Fin 2) (ZMod p)).trace - 2) *
            ((M₀ : Matrix (Fin 2) (Fin 2) (ZMod p)).trace + 2) = 0 := by linear_combination htr0
        rcases mul_eq_zero.mp hfac with hpos | hneg
        · exact Or.inl (sub_eq_zero.mp hpos)
        · exact Or.inr (eq_neg_of_add_eq_zero_left hneg)
      have hpowp :=
        Matrix.ProjectiveSpecialLinearGroup.mk_pow_char_eq_one_of_trace_eq_pos_or_neg_two
          p M₀ htr2
      have hne1 : (M₀ : PSL(2, ZMod p)) ≠ 1 := fun h1 ↦
        hg1 (Subtype.ext (by rw [← hιh, h1, map_one]; rfl))
      exact hndvd (by simpa [orderOf_eq_prime hpowp hne1] using H.orderOf_dvd_natCard hhH)
    have hdiscr_eq : ((Matrix.SpecialLinearGroup.map f M₀ : SL(2, F)) :
        Matrix (Fin 2) (Fin 2) F).trace ^ 2 - 4 =
        f ((M₀ : Matrix (Fin 2) (Fin 2) (ZMod p)).trace ^ 2 - 4) := by
      rw [map_sub, map_pow, map_ofNat]
      simp [Matrix.trace_fin_two, Matrix.SpecialLinearGroup.map_apply_coe]
    refine natCard_fixedBy_eq_two_of_isSquare_discr ?_ ?_
    · rw [hdiscr_eq]; exact (map_ne_zero_iff f f.injective).mpr hM₀_tr_ne
    · rw [hdiscr_eq]; exact isSquare_zmodCastHom_galoisField_two hp2 _
  let S : Set (OnePoint F) := {x : OnePoint F | ∃ g : K, g ≠ 1 ∧ (g : PSL(2, F)) • x = x}
  have hS_inv : ∀ (g : K) {x : OnePoint F}, x ∈ S → (g : PSL(2, F)) • x ∈ S := by
    rintro g x ⟨k, hk1, hkx⟩
    refine ⟨g * k * g⁻¹, fun h ↦ hk1
      (by simpa [mul_assoc] using congrArg (fun z : K ↦ g⁻¹ * z * g) h), ?_⟩
    change ((g : PSL(2, F)) * (k : PSL(2, F)) * (g : PSL(2, F))⁻¹) •
      ((g : PSL(2, F)) • x) = (g : PSL(2, F)) • x
    rw [mul_smul, mul_smul, inv_smul_smul, hkx]
  let _ : MulAction K S :=
    { smul := fun g x ↦ ⟨(g : PSL(2, F)) • x.1, hS_inv g x.2⟩
      one_smul := fun x ↦ Subtype.ext (one_smul PSL(2, F) x.1)
      mul_smul := fun g₁ g₂ x ↦
        Subtype.ext (mul_smul (g₁ : PSL(2, F)) (g₂ : PSL(2, F)) x.1) }
  have : Finite (OnePoint F) := inferInstanceAs (Finite (Option F))
  have : Finite S := Subtype.finite
  refine false_of_fixedBy_eq_two (K := K) (S := S) hK_nsolv hK_84 ?_ ?_ ?_
  · intro g hg1
    exact (Nat.card_congr
      ⟨fun x ↦ ⟨x.1.1, congrArg Subtype.val x.2⟩,
       fun x ↦ ⟨⟨x.1, ⟨g, hg1, x.2⟩⟩, Subtype.ext x.2⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩).trans (hK_fix2 g hg1)
  · rintro ⟨x, g, hg1, hgx⟩; exact ⟨g, hg1, Subtype.ext hgx⟩
  · intro x
    let emb : MulAction.stabilizer K x →* MulAction.stabilizer PSL(2, F) x.1 :=
      { toFun := fun g ↦ ⟨(g.1 : PSL(2, F)), congrArg Subtype.val g.2⟩
        map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    have : Group.IsSolvable (MulAction.stabilizer PSL(2, F) x.1) :=
      isSolvable_stabilizer_onePoint x.1
    exact Group.isSolvable_of_isSolvable_injective (f := emb) fun _ _ hab ↦
      Subtype.ext (Subtype.ext (congrArg (fun z : MulAction.stabilizer PSL(2, F) x.1 ↦ z.1) hab))

end DicksonCaseTwo

/-! ### Main theorems: Macbeath's prime family and infinitude -/

/-- **Macbeath's Theorem (prime family `p ≡ ±1 (mod 7)`).** For every Macbeath prime `p`
(`p.Prime` with `p % 7 = 1 ∨ p % 7 = 6`), the projective special linear group
`PSL(2, ZMod p)` is a Hurwitz group. -/
theorem isHurwitzGroup_psl2_zmod_of_isMacbeathPrime {p : ℕ} (hp : Group.IsMacbeathPrime p) :
    Group.IsHurwitzGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)) := by
  have : Fact p.Prime := ⟨hp.1⟩
  have h2lt : 2 < p := Group.two_lt_of_isMacbeathPrime hp
  obtain ⟨a, b, ha2, hb3, hab7, hab1⟩ := exists_hurwitz_generators_psl2_zmod (p := p) hp
  let H : Subgroup PSL(2, ZMod p) := Subgroup.closure {a, b}
  have haH : a ∈ H := Subgroup.subset_closure (Set.mem_insert _ _)
  have hbH : b ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  have hH_nt : Nontrivial H :=
    ⟨⟨1, one_mem _⟩, ⟨a * b, H.mul_mem haH hbH⟩,
      fun h ↦ hab1 (congrArg Subtype.val h).symm⟩
  have hH_hurw : Group.IsHurwitzGroup H := by
    rw [Group.isHurwitzGroup_iff_exists_generators]
    refine ⟨inferInstance, hH_nt, ⟨a, haH⟩, ⟨b, hbH⟩, Subtype.ext ha2, Subtype.ext hb3,
      ?_, ?_⟩
    · apply Subtype.ext
      have hba7 : (b * a) ^ 7 = 1 := by
        have hconj : b * a = a⁻¹ * (a * b) * (a⁻¹)⁻¹ := by group
        rw [hconj, conj_pow, hab7, mul_one, inv_inv, inv_mul_cancel]
      simpa using hba7
    · rw [eq_top_iff]
      rintro ⟨g, hg⟩ _
      have hcl : H ≤ Subgroup.map H.subtype
          (Subgroup.closure {(⟨a, haH⟩ : H), ⟨b, hbH⟩}) := by
        dsimp only [H]; rw [Subgroup.closure_le]
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with hx | hx <;> rw [hx]
        · exact ⟨⟨a, haH⟩, Subgroup.subset_closure (Set.mem_insert _ _), rfl⟩
        · exact ⟨⟨b, hbH⟩, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl), rfl⟩
      obtain ⟨y, hy, hyval⟩ := hcl hg
      have hy_eq : y = ⟨g, hg⟩ := Subtype.ext hyval
      rwa [← hy_eq]
  have hH_nsolv : ¬ Group.IsSolvable H := Group.IsHurwitzGroup.not_isSolvable
  have hH_84 : 84 ≤ Nat.card H := Group.IsHurwitzGroup.eighty_four_le_natCard
  have htop : H = ⊤ := by
    by_cases hpH : p ∣ Nat.card H
    · exact subgroup_eq_top_of_dvd_card h2lt hH_nsolv hpH
    · exact False.elim (false_of_not_dvd_card h2lt hH_nsolv hH_84 hpH)
  exact Group.IsHurwitzGroup.of_mulEquiv
    ((MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv)

/-- For every `N : ℕ`, there exists a prime `p > N` with `p ≡ 1 [MOD 7]` such that
`PSL(2, ZMod p)` is a Hurwitz group. -/
theorem exists_gt_prime_modEq_one_isHurwitzGroup (N : ℕ) :
    ∃ p : ℕ, N < p ∧ p.Prime ∧ p ≡ 1 [MOD 7] ∧
      Group.IsHurwitzGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)) := by
  obtain ⟨p, hNp, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq N (q := 7) (a := 1)
    (by decide) (by decide)
  exact ⟨p, hNp, hp, hmod, isHurwitzGroup_psl2_zmod_of_isMacbeathPrime ⟨hp, Or.inl hmod⟩⟩

/-- For every `N : ℕ`, there exists a prime `p > N` with `p ≡ 6 [MOD 7]` such that
`PSL(2, ZMod p)` is a Hurwitz group. -/
theorem exists_gt_prime_modEq_six_isHurwitzGroup (N : ℕ) :
    ∃ p : ℕ, N < p ∧ p.Prime ∧ p ≡ 6 [MOD 7] ∧
      Group.IsHurwitzGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)) := by
  obtain ⟨p, hNp, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq N (q := 7) (a := 6)
    (by decide) (by decide)
  exact ⟨p, hNp, hp, hmod, isHurwitzGroup_psl2_zmod_of_isMacbeathPrime ⟨hp, Or.inr hmod⟩⟩

/-- **Infinitely many Macbeath prime Hurwitz groups.** For every `N : ℕ`, there exists a Macbeath
prime `p > N` such that `PSL(2, ZMod p)` is a Hurwitz group. -/
theorem exists_gt_isMacbeathPrime_isHurwitzGroup (N : ℕ) :
    ∃ p : ℕ, N < p ∧ Group.IsMacbeathPrime p ∧
      Group.IsHurwitzGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)) := by
  obtain ⟨p, hNp, hp, hmod, hhurw⟩ := exists_gt_prime_modEq_one_isHurwitzGroup N
  exact ⟨p, hNp, ⟨hp, Or.inl hmod⟩, hhurw⟩

end TauCeti.TriangleGroup

namespace Group

/-- There are infinitely many Macbeath primes (`p.Prime ∧ (p % 7 = 1 ∨ p % 7 = 6)`). -/
theorem infinite_setOf_isMacbeathPrime : Set.Infinite {p : ℕ | IsMacbeathPrime p} := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨p, hNp, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq N (q := 7) (a := 1)
    (by decide) (by decide)
  exact ⟨p, ⟨hp, Or.inl hmod⟩, hNp⟩

end Group

end
