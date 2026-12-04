module

public import PaperLib.LinearAlgebra.Submodule.EndomorphismOrder.InvariantFactors
public import PaperLib.LinearAlgebra.Matrix.NilClean.Ring
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.LinearAlgebra.Matrix.SuperdiagonalShift

/-!
# Multi-Nil-Clean Elements, Subdiagonal Shifts, and the Companion Fitting Lemma

Additive decompositions into $m$ idempotents and a nilpotent element
(`PaperLib.Ring.IsMultiNilClean`) with optional nilpotency-index bounds
(`PaperLib.Ring.IsBoundedMultiNilClean`), trace necessity for $m$-nil-clean matrices over fields,
power and initial-coordinate annihilation calculus for the subdiagonal nilpotent shift
`PaperLib.Matrix.subdiagonalShift`, non-derogatory companion characterization
(`PaperLib.Matrix.IsCompanion`), and the Companion Fitting Lemma decomposing any companion matrix
up to similarity as a traceless companion matrix plus a prescribed diagonal matrix of equal trace.

## Main definitions

* `PaperLib.Ring.IsMultiNilClean`: $m$-nil-clean elements in a semiring (sum of $m$ idempotents
  and a nilpotent element).
* `PaperLib.Ring.IsBoundedMultiNilClean`: $k$-bounded $m$-nil-clean elements in a semiring (with
  nilpotency exponent bound $k$).
* `PaperLib.Matrix.subdiagonalShift`: the $k \times k$ subdiagonal nilpotent Jordan shift matrix
  $J_k$.
* `PaperLib.Matrix.IsCompanion`: predicate characterizing Frobenius companion matrices.

## Main results

* `PaperLib.Ring.isMultiNilClean_iff_exists_isBoundedMultiNilClean`,
  `PaperLib.Ring.isMultiNilClean_zero_iff`, `PaperLib.Ring.isMultiNilClean_one_iff`,
  `PaperLib.Ring.IsBoundedMultiNilClean.mono_pow`,
  `PaperLib.Ring.IsBoundedMultiNilClean.mono_count`, `PaperLib.Ring.IsMultiNilClean.mono`,
  `PaperLib.Ring.IsMultiNilClean.map`, `PaperLib.Ring.IsBoundedMultiNilClean.map`,
  `PaperLib.Ring.IsMultiNilClean.of_isConj`, `PaperLib.Ring.IsBoundedMultiNilClean.of_isConj`:
  boundary equivalences at $m = 0, 1$, monotonicity, functoriality, and conjugacy invariance.
* `PaperLib.Matrix.trace_eq_rank_of_isIdempotentElem`,
  `PaperLib.Matrix.exists_nat_le_trace_eq_of_isIdempotentElem`,
  `PaperLib.Matrix.exists_nat_le_trace_eq_of_isMultiNilClean`,
  `PaperLib.Matrix.exists_nat_lt_trace_eq_of_isMultiNilClean`,
  `PaperLib.Matrix.not_isMultiNilClean_half_fin_one_rat`,
  `PaperLib.Matrix.isBoundedMultiNilClean_two_smul_one_fin_two_rat`: rank-trace necessity for
  $m$-nil-clean matrices over fields and concrete rational separation witnesses.
* `PaperLib.Matrix.transpose_superdiagonalShift`, `PaperLib.Matrix.transpose_subdiagonalShift`,
  `PaperLib.Matrix.subdiagonalShift_pow_apply`, `PaperLib.Matrix.subdiagonalShift_pow_self`,
  `PaperLib.Matrix.subdiagonalShift_pow_eq_zero_of_le`,
  `PaperLib.Matrix.isNilpotent_subdiagonalShift`,
  `PaperLib.Matrix.subdiagonalShift_pow_mulVec_eq_zero_of_zero`: subdiagonal Jordan shift powers
  and head-zero vector annihilation.
* `PaperLib.Matrix.isCompanion_iff_apply_of_lt`, `PaperLib.Matrix.IsCompanion.isNonderogatory`,
  `PaperLib.Matrix.isNonderogatory_iff_exists_isCompanion_isConj`,
  `PaperLib.Matrix.IsCompanion.exists_trace_zero_isConj_add_of_isDiag`,
  `PaperLib.Matrix.trace_eq_of_trace_eq_zero_of_isConj_add`,
  `PaperLib.Matrix.exists_trace_zero_isConj_add_companion_fin_two_rat`,
  `PaperLib.Matrix.not_exists_trace_zero_isConj_add_companion_fin_two_rat`: companion
  characterization of non-derogatory matrices, the Companion Fitting Lemma via the Newton product
  basis, and concrete rational separation witnesses.

## References

* A. J. Diesl, *Nil clean rings*, J. Algebra (2013), DOI: `10.1016/j.jalgebra.2013.02.020`.
* T. Koşan, Z. Wang, and Y. Zhou, *Nil-clean and strongly nil-clean rings*, J. Pure Appl. Algebra
  (2016), DOI: `10.1016/j.jpaa.2015.07.009`.
* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Graduate Texts in Mathematics
  **131**, Springer, 2001, DOI: `10.1007/978-1-4419-8616-0`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  DOI: `10.1017/cbo9781139020411`.
-/

public section

open Polynomial
open scoped Matrix

namespace PaperLib

/-! ### 1. Multi-nil-clean and bounded multi-nil-clean elements -/

namespace Ring

section Semiring

variable {R : Type*} [Semiring R]

/-- An element `x` of a semiring `R` is *$m$-nil-clean* if it decomposes as `∑ i, e i + n` for an
`m`-tuple `e : Fin m → R` of idempotents and a nilpotent element `n : R`. -/
@[expose]
def IsMultiNilClean (m : ℕ) (x : R) : Prop :=
  ∃ (e : Fin m → R) (n : R), (∀ i, IsIdempotentElem (e i)) ∧ IsNilpotent n ∧ x = ∑ i, e i + n

/-- Definitional expansion of `PaperLib.Ring.IsMultiNilClean`. -/
theorem isMultiNilClean_def (m : ℕ) (x : R) :
    IsMultiNilClean m x =
      (∃ (e : Fin m → R) (n : R),
        (∀ i, IsIdempotentElem (e i)) ∧ IsNilpotent n ∧ x = ∑ i, e i + n) := rfl

theorem isMultiNilClean_iff {m : ℕ} {x : R} :
    IsMultiNilClean m x ↔
      ∃ (e : Fin m → R) (n : R),
        (∀ i, IsIdempotentElem (e i)) ∧ IsNilpotent n ∧ x = ∑ i, e i + n := Iff.rfl

/-- An element `x` of a semiring `R` is *$k$-bounded $m$-nil-clean* if it decomposes as
`∑ i, e i + n` for an `m`-tuple `e : Fin m → R` of idempotents and an element `n : R` satisfying
`n ^ k = 0`. -/
@[expose]
def IsBoundedMultiNilClean (m k : ℕ) (x : R) : Prop :=
  ∃ (e : Fin m → R) (n : R), (∀ i, IsIdempotentElem (e i)) ∧ n ^ k = 0 ∧ x = ∑ i, e i + n

/-- Definitional expansion of `PaperLib.Ring.IsBoundedMultiNilClean`. -/
theorem isBoundedMultiNilClean_def (m k : ℕ) (x : R) :
    IsBoundedMultiNilClean m k x =
      (∃ (e : Fin m → R) (n : R),
        (∀ i, IsIdempotentElem (e i)) ∧ n ^ k = 0 ∧ x = ∑ i, e i + n) := rfl

theorem isBoundedMultiNilClean_iff {m k : ℕ} {x : R} :
    IsBoundedMultiNilClean m k x ↔
      ∃ (e : Fin m → R) (n : R),
        (∀ i, IsIdempotentElem (e i)) ∧ n ^ k = 0 ∧ x = ∑ i, e i + n := Iff.rfl

/-- Every $k$-bounded $m$-nil-clean element is $m$-nil-clean. -/
theorem IsBoundedMultiNilClean.isMultiNilClean {m k : ℕ} {x : R}
    (hx : IsBoundedMultiNilClean m k x) : IsMultiNilClean m x := by
  rcases hx with ⟨e, n, he, hn, rfl⟩
  exact ⟨e, n, he, ⟨k, hn⟩, rfl⟩

/-- An element is $m$-nil-clean if and only if it is $k$-bounded $m$-nil-clean for some `k : ℕ`. -/
theorem isMultiNilClean_iff_exists_isBoundedMultiNilClean {m : ℕ} {x : R} :
    IsMultiNilClean m x ↔ ∃ k : ℕ, IsBoundedMultiNilClean m k x :=
  ⟨fun ⟨e, n, he, ⟨k, hk⟩, hx⟩ ↦ ⟨k, e, n, he, hk, hx⟩, fun ⟨_, hx⟩ ↦ hx.isMultiNilClean⟩

/-- An element is $0$-nil-clean if and only if it is nilpotent. -/
@[simp]
theorem isMultiNilClean_zero_iff {x : R} :
    IsMultiNilClean 0 x ↔ IsNilpotent x := by
  refine ⟨?_, fun hx ↦ ⟨Fin.elim0, x, fun i ↦ Fin.elim0 i, hx, by simp⟩⟩
  rintro ⟨e, n, -, hn, rfl⟩
  simpa using hn

/-- An element is $1$-nil-clean if and only if it is nil-clean
(`PaperLib.Ring.IsNilCleanElement`). -/
@[simp]
theorem isMultiNilClean_one_iff {x : R} :
    IsMultiNilClean 1 x ↔ IsNilCleanElement x := by
  rw [isMultiNilClean_iff, isNilCleanElement_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨e, n, he, hn, rfl⟩
    exact ⟨e 0, n, he 0, hn, by rw [Fin.sum_univ_one]⟩
  · rintro ⟨e, n, he, hn, rfl⟩
    exact ⟨fun _ ↦ e, n, fun _ ↦ he, hn, by rw [Fin.sum_univ_one]⟩

/-- Monotonicity of `PaperLib.Ring.IsBoundedMultiNilClean` in the nilpotency exponent bound `k`. -/
theorem IsBoundedMultiNilClean.mono_pow {m k₁ k₂ : ℕ} {x : R} (hk : k₁ ≤ k₂)
    (hx : IsBoundedMultiNilClean m k₁ x) : IsBoundedMultiNilClean m k₂ x := by
  rcases hx with ⟨e, n, he, hn, rfl⟩
  exact ⟨e, n, he, pow_eq_zero_of_le hk hn, rfl⟩

/-- Monotonicity of `PaperLib.Ring.IsBoundedMultiNilClean` in the idempotent summand count `m`
(achieved by padding with zero idempotents). -/
theorem IsBoundedMultiNilClean.mono_count {m₁ m₂ k : ℕ} {x : R} (hm : m₁ ≤ m₂)
    (hx : IsBoundedMultiNilClean m₁ k x) : IsBoundedMultiNilClean m₂ k x := by
  rcases hx with ⟨e, n, he, hn, rfl⟩
  let e' : Fin m₂ → R := fun i ↦ if h : i.1 < m₁ then e ⟨i.1, h⟩ else 0
  have he' : ∀ i : Fin m₂, IsIdempotentElem (e' i) := fun i ↦ by
    dsimp only [e']
    split_ifs with h
    · exact he ⟨i.1, h⟩
    · exact IsIdempotentElem.zero
  have hsum : ∑ i : Fin m₂, e' i = ∑ j : Fin m₁, e j := by
    let emb : Fin m₁ ↪ Fin m₂ := Fin.castLEEmb hm
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
    · rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [e', emb]
        simp only [Fin.castLEEmb_apply, Fin.val_castLE]
        rw [dite_eq_left j.2]
    · intro i _ hi
      have hnot : ¬ i.1 < m₁ := fun hlt ↦
        hi (Finset.mem_map.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      dsimp only [e']
      exact dite_eq_right hnot
  exact ⟨e', n, he', hn, by rw [hsum]⟩

/-- Monotonicity of `PaperLib.Ring.IsMultiNilClean` in the idempotent summand count `m`. -/
theorem IsMultiNilClean.mono {m₁ m₂ : ℕ} {x : R} (hm : m₁ ≤ m₂) (hx : IsMultiNilClean m₁ x) :
    IsMultiNilClean m₂ x := by
  obtain ⟨k, hxk⟩ := isMultiNilClean_iff_exists_isBoundedMultiNilClean.mp hx
  exact (hxk.mono_count hm).isMultiNilClean

private def conjUnitsRingEquiv (u : Rˣ) : R ≃+* R where
  toFun z := (u : R) * z * (↑u⁻¹ : R)
  invFun z := (↑u⁻¹ : R) * z * (u : R)
  left_inv z := by
    calc (↑u⁻¹ : R) * ((u : R) * z * (↑u⁻¹ : R)) * (u : R)
        = ((↑u⁻¹ : R) * (u : R)) * z * ((↑u⁻¹ : R) * (u : R)) := by simp only [mul_assoc]
      _ = z := by rw [Units.inv_mul, one_mul, mul_one]
  right_inv z := by
    calc (u : R) * ((↑u⁻¹ : R) * z * (u : R)) * (↑u⁻¹ : R)
        = ((u : R) * (↑u⁻¹ : R)) * z * ((u : R) * (↑u⁻¹ : R)) := by simp only [mul_assoc]
      _ = z := by rw [Units.mul_inv, one_mul, mul_one]
  map_mul' a b := by
    calc (u : R) * (a * b) * (↑u⁻¹ : R)
        = (u : R) * a * ((↑u⁻¹ : R) * (u : R)) * b * (↑u⁻¹ : R) := by
            rw [Units.inv_mul, mul_one]; simp only [mul_assoc]
      _ = ((u : R) * a * (↑u⁻¹ : R)) * ((u : R) * b * (↑u⁻¹ : R)) := by simp only [mul_assoc]
  map_add' a b := by rw [mul_add, add_mul]

end Semiring

section Hom

variable {R S : Type*} [Semiring R] [Semiring S]

/-- Ring homomorphisms preserve `PaperLib.Ring.IsBoundedMultiNilClean`. -/
theorem IsBoundedMultiNilClean.map (φ : R →+* S) {m k : ℕ} {x : R}
    (hx : IsBoundedMultiNilClean m k x) : IsBoundedMultiNilClean m k (φ x) := by
  rcases hx with ⟨e, n, he, hn, rfl⟩
  exact ⟨fun i ↦ φ (e i), φ n, fun i ↦ (he i).map φ, by rw [← map_pow, hn, map_zero],
    by rw [map_add, map_sum]⟩

/-- Ring homomorphisms preserve `PaperLib.Ring.IsMultiNilClean`. -/
theorem IsMultiNilClean.map (φ : R →+* S) {m : ℕ} {x : R} (hx : IsMultiNilClean m x) :
    IsMultiNilClean m (φ x) := by
  obtain ⟨k, hxk⟩ := isMultiNilClean_iff_exists_isBoundedMultiNilClean.mp hx
  exact (hxk.map φ).isMultiNilClean

/-- Ring equivalences preserve and reflect `PaperLib.Ring.IsBoundedMultiNilClean`. -/
theorem isBoundedMultiNilClean_ringEquiv_iff (e : R ≃+* S) {m k : ℕ} {x : R} :
    IsBoundedMultiNilClean m k (e x) ↔ IsBoundedMultiNilClean m k x :=
  ⟨fun h ↦ by simpa using h.map e.symm.toRingHom, fun h ↦ h.map e.toRingHom⟩

/-- Ring equivalences preserve and reflect `PaperLib.Ring.IsMultiNilClean`. -/
theorem isMultiNilClean_ringEquiv_iff (e : R ≃+* S) {m : ℕ} {x : R} :
    IsMultiNilClean m (e x) ↔ IsMultiNilClean m x :=
  ⟨fun h ↦ by simpa using h.map e.symm.toRingHom, fun h ↦ h.map e.toRingHom⟩

end Hom

section Conj

variable {R : Type*} [Semiring R]

/-- Conjugacy by units (`IsConj x y`, i.e. `u * x = y * u` for `u : Rˣ`) transports
`PaperLib.Ring.IsBoundedMultiNilClean` from `x` to `y`. -/
theorem IsBoundedMultiNilClean.of_isConj {m k : ℕ} {x y : R} (h : IsConj x y)
    (hx : IsBoundedMultiNilClean m k x) : IsBoundedMultiNilClean m k y := by
  obtain ⟨u, hu⟩ := h
  have hy : conjUnitsRingEquiv u x = y := by
    change (u : R) * x * (↑u⁻¹ : R) = y
    rw [hu.eq, mul_assoc, Units.mul_inv, mul_one]
  rw [← hy]
  exact hx.map (conjUnitsRingEquiv u).toRingHom

/-- Conjugacy by units preserves and reflects `PaperLib.Ring.IsBoundedMultiNilClean`. -/
theorem isBoundedMultiNilClean_of_isConj_iff {m k : ℕ} {x y : R} (h : IsConj x y) :
    IsBoundedMultiNilClean m k x ↔ IsBoundedMultiNilClean m k y :=
  ⟨IsBoundedMultiNilClean.of_isConj h, IsBoundedMultiNilClean.of_isConj h.symm⟩

/-- Conjugacy by units (`IsConj x y`) transports `PaperLib.Ring.IsMultiNilClean` from `x` to
`y`. -/
theorem IsMultiNilClean.of_isConj {m : ℕ} {x y : R} (h : IsConj x y)
    (hx : IsMultiNilClean m x) : IsMultiNilClean m y := by
  obtain ⟨k, hxk⟩ := isMultiNilClean_iff_exists_isBoundedMultiNilClean.mp hx
  exact (hxk.of_isConj h).isMultiNilClean

/-- Conjugacy by units preserves and reflects `PaperLib.Ring.IsMultiNilClean`. -/
theorem isMultiNilClean_of_isConj_iff {m : ℕ} {x y : R} (h : IsConj x y) :
    IsMultiNilClean m x ↔ IsMultiNilClean m y :=
  ⟨IsMultiNilClean.of_isConj h, IsMultiNilClean.of_isConj h.symm⟩

end Conj

end Ring

/-! ### 2. Trace necessity of $m$-nil-clean matrices over fields -/

namespace Matrix

open _root_.Matrix

section IdempotentTrace

variable {n K : Type*} [Fintype n] [Field K]

/-- Over any field `K`, the trace of an idempotent square matrix `E : Matrix n n K` equals its rank
coerced to `K`. -/
theorem trace_eq_rank_of_isIdempotentElem {E : Matrix n n K} (hE : IsIdempotentElem E) :
    E.trace = (E.rank : K) := by
  classical
  have hidem : IsIdempotentElem (Matrix.toLin' E) := hE.map Matrix.toLinAlgEquiv'
  have hproj := (LinearMap.IsIdempotentElem.isProj_range (Matrix.toLin' E) hidem).trace
  rw [← Matrix.trace_toLin'_eq E, hproj, Matrix.rank]
  rfl

/-- Over any field `K`, the trace of an idempotent matrix `E : Matrix n n K` is the natural-number
cast of an integer `r ≤ Fintype.card n` (namely `E.rank`). -/
theorem exists_nat_le_trace_eq_of_isIdempotentElem {E : Matrix n n K} (hE : IsIdempotentElem E) :
    ∃ r ≤ Fintype.card n, E.trace = (r : K) := by
  refine ⟨E.rank, ?_, trace_eq_rank_of_isIdempotentElem hE⟩
  calc E.rank = Module.finrank K (LinearMap.range E.mulVecLin) := rfl
    _ ≤ Module.finrank K (n → K) := Submodule.finrank_le _
    _ = Fintype.card n := Module.finrank_fintype_fun_eq_card K

end IdempotentTrace

section TraceNecessity

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

/-- **Trace necessity for $m$-nil-clean matrices over a field**: if `A : Matrix n n K` is
$m$-nil-clean, then `A.trace = (t : K)` for some natural number `t ≤ m * Fintype.card n`. -/
theorem exists_nat_le_trace_eq_of_isMultiNilClean {m : ℕ} {A : Matrix n n K}
    (hA : Ring.IsMultiNilClean m A) :
    ∃ t ≤ m * Fintype.card n, A.trace = (t : K) := by
  rcases hA with ⟨E, N, hE, hN, rfl⟩
  choose r hr_le hr_tr using fun i ↦ exists_nat_le_trace_eq_of_isIdempotentElem (hE i)
  refine ⟨∑ i : Fin m, r i, ?_, ?_⟩
  · simpa [Finset.card_fin] using
      Finset.sum_le_card_nsmul Finset.univ r (Fintype.card n) fun i _ ↦ hr_le i
  · have hN_tr : N.trace = 0 := (Matrix.isNilpotent_trace_of_isNilpotent hN).eq_zero
    rw [Matrix.trace_add, hN_tr, add_zero,
      show (∑ i : Fin m, E i).trace = ∑ i : Fin m, (E i).trace from
        map_sum (Matrix.traceAddMonoidHom n K) E Finset.univ,
      Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hr_tr i

/-- Over a field `K` of positive characteristic `p`, every $m$-nil-clean matrix `A : Matrix n n K`
has trace `(k : K)` in the prime subfield for some natural number `k < p`. -/
theorem exists_nat_lt_trace_eq_of_isMultiNilClean {p : ℕ} [CharP K p] (hp : 0 < p) {m : ℕ}
    {A : Matrix n n K} (hA : Ring.IsMultiNilClean m A) :
    ∃ k < p, A.trace = (k : K) := by
  obtain ⟨t, -, ht⟩ := exists_nat_le_trace_eq_of_isMultiNilClean hA
  refine ⟨t % p, Nat.mod_lt t hp, ?_⟩
  rw [ht]
  conv_lhs => rw [← Nat.mod_add_div t p]
  rw [Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero K p, zero_mul, add_zero]

end TraceNecessity

section TraceWitnesses

/-- Concrete negative separation witness over `ℚ`: the `1 × 1` matrix `[[1 / 2]]` is not
$m$-nil-clean for any `m : ℕ`, since its trace `1 / 2` is not the cast of a natural number. -/
theorem not_isMultiNilClean_half_fin_one_rat (m : ℕ) :
    ¬ Ring.IsMultiNilClean m (Matrix.of fun _ _ : Fin 1 ↦ (1 / 2 : ℚ)) := by
  intro hm
  obtain ⟨t, -, htr⟩ := exists_nat_le_trace_eq_of_isMultiNilClean hm
  rw [Matrix.trace, Fin.sum_univ_one, Matrix.diag_apply, Matrix.of_apply] at htr
  have htwo : ((2 * t : ℕ) : ℚ) = 1 := by
    push_cast
    linarith
  have hnat : 2 * t = 1 := Nat.cast_injective htwo
  omega

/-- Concrete count-separation witness on `Fin 2` over `ℚ`: `2 • 1` is `1`-bounded `2`-nil-clean
(`1 + 1 + 0`), hence `2`-nil-clean, yet not `1`-nil-clean because its trace `4` exceeds `2`. -/
theorem isBoundedMultiNilClean_two_smul_one_fin_two_rat :
    Ring.IsBoundedMultiNilClean 2 1 ((2 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ)) ∧
      ¬ Ring.IsMultiNilClean 1 ((2 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ)) := by
  refine ⟨⟨fun _ ↦ 1, 0, fun _ ↦ IsIdempotentElem.one, pow_one 0, ?_⟩, fun h1 ↦ ?_⟩
  · rw [Fin.sum_univ_two, add_zero, two_smul]
  · obtain ⟨t, ht_le, htr⟩ := exists_nat_le_trace_eq_of_isMultiNilClean h1
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at htr
    rw [Fintype.card_fin] at ht_le
    have h4 : (t : ℚ) = ((4 : ℕ) : ℚ) := by
      push_cast at htr ⊢
      linarith
    have hteq : t = 4 := Nat.cast_injective h4
    omega

end TraceWitnesses

/-! ### 3. Subdiagonal nilpotent shift $J_k$ -/

section SubdiagonalShiftDefs

variable {R : Type*} [Zero R] [One R]

/-- The $k \times k$ subdiagonal nilpotent Jordan shift matrix $J_k$, with `1` on the first
subdiagonal (`i.1 = j.1 + 1`) and `0` elsewhere. -/
@[expose]
def subdiagonalShift (k : ℕ) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j ↦ if i.1 = j.1 + 1 then 1 else 0

/-- Definitional expansion of `PaperLib.Matrix.subdiagonalShift`. -/
theorem subdiagonalShift_def (k : ℕ) :
    (subdiagonalShift k : Matrix (Fin k) (Fin k) R) =
      Matrix.of fun i j ↦ if i.1 = j.1 + 1 then 1 else 0 := rfl

@[simp, grind =]
theorem subdiagonalShift_apply (k : ℕ) (i j : Fin k) :
    (subdiagonalShift k : Matrix (Fin k) (Fin k) R) i j = if i.1 = j.1 + 1 then 1 else 0 := rfl

/-- The transpose of `TauCeti.superdiagonalShift k` is `PaperLib.Matrix.subdiagonalShift k`. -/
theorem transpose_superdiagonalShift (k : ℕ) :
    (TauCeti.superdiagonalShift k : Matrix (Fin k) (Fin k) R)ᵀ = subdiagonalShift k := by
  ext i j
  rw [transpose_apply, TauCeti.superdiagonalShift_apply, subdiagonalShift_apply]

/-- The transpose of `PaperLib.Matrix.subdiagonalShift k` is `TauCeti.superdiagonalShift k`. -/
theorem transpose_subdiagonalShift (k : ℕ) :
    (subdiagonalShift k : Matrix (Fin k) (Fin k) R)ᵀ = TauCeti.superdiagonalShift k := by
  rw [← transpose_superdiagonalShift, transpose_transpose]

end SubdiagonalShiftDefs

section SubdiagonalShiftSemiring

variable {R : Type*} [Semiring R]

/-- Entrywise power formula for `PaperLib.Matrix.subdiagonalShift k` over any semiring: the
`(i, j)` entry of `(subdiagonalShift k) ^ t` is `1` when `i.1 = j.1 + t` and `0` otherwise. -/
theorem subdiagonalShift_pow_apply (k t : ℕ) (i j : Fin k) :
    ((subdiagonalShift k : Matrix (Fin k) (Fin k) R) ^ t) i j =
      if i.1 = j.1 + t then 1 else 0 := by
  induction t generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    simp only [Nat.add_zero, Fin.ext_iff]
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply]
    by_cases hj : j.1 + 1 < k
    · rw [Fintype.sum_eq_single (⟨j.1 + 1, hj⟩ : Fin k)]
      · rw [ih, subdiagonalShift_apply, ite_eq_left rfl, mul_one]
        simp only [Nat.add_assoc, Nat.add_comm 1 t]
      · intro r hr
        have hne : r.1 ≠ j.1 + 1 := fun hv ↦ hr (Fin.ext hv)
        rw [subdiagonalShift_apply, ite_eq_right hne, mul_zero]
    · rw [Finset.sum_eq_zero]
      · symm
        exact ite_eq_right (by omega)
      · intro r _
        rw [subdiagonalShift_apply, ite_eq_right (by omega), mul_zero]

/-- Every power `(subdiagonalShift k) ^ t` with `k ≤ t` vanishes. -/
theorem subdiagonalShift_pow_eq_zero_of_le {k t : ℕ} (h : k ≤ t) :
    (subdiagonalShift k : Matrix (Fin k) (Fin k) R) ^ t = 0 := by
  ext i j
  rw [subdiagonalShift_pow_apply, Matrix.zero_apply, ite_eq_right_iff]
  omega

/-- The $k$-th power of the $k \times k$ subdiagonal shift vanishes. -/
@[simp]
theorem subdiagonalShift_pow_self (k : ℕ) :
    (subdiagonalShift k : Matrix (Fin k) (Fin k) R) ^ k = 0 :=
  subdiagonalShift_pow_eq_zero_of_le le_rfl

/-- `PaperLib.Matrix.subdiagonalShift k` is nilpotent over any semiring. -/
theorem isNilpotent_subdiagonalShift (k : ℕ) :
    IsNilpotent (subdiagonalShift k : Matrix (Fin k) (Fin k) R) :=
  ⟨k, subdiagonalShift_pow_self k⟩

/-- If `d ≤ t` and a vector `v : Fin (d + 1) → R` has vanishing initial coordinate `v 0 = 0`, then
`(subdiagonalShift (d + 1)) ^ t *ᵥ v = 0`. -/
theorem subdiagonalShift_pow_mulVec_eq_zero_of_zero {d t : ℕ} (ht : d ≤ t)
    {v : Fin (d + 1) → R} (hv : v 0 = 0) :
    ((subdiagonalShift (d + 1) : Matrix (Fin (d + 1)) (Fin (d + 1)) R) ^ t) *ᵥ v = 0 := by
  ext i
  rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hj : j = 0
  · rw [hj, hv, mul_zero]
  · have hj_pos : 1 ≤ j.1 := Nat.pos_of_ne_zero fun h0 ↦ hj (Fin.ext h0)
    rw [subdiagonalShift_pow_apply, ite_eq_right (by omega), zero_mul]

end SubdiagonalShiftSemiring

/-! ### 4. Companion characterization and the Companion Fitting Lemma -/

section IsCompanionRing

/-- A matrix `C : Matrix (Fin n) (Fin n) R` over a ring `R` is a *companion matrix* if it equals
`Matrix.companion n q` for some polynomial `q : R[X]`. -/
@[expose]
def IsCompanion {n : ℕ} {R : Type*} [Ring R] (C : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ q : R[X], C = Matrix.companion n q

/-- Definitional expansion of `PaperLib.Matrix.IsCompanion`. -/
theorem isCompanion_def {n : ℕ} {R : Type*} [Ring R] (C : Matrix (Fin n) (Fin n) R) :
    IsCompanion C = (∃ q : R[X], C = Matrix.companion n q) := rfl

theorem isCompanion_iff {n : ℕ} {R : Type*} [Ring R] {C : Matrix (Fin n) (Fin n) R} :
    IsCompanion C ↔ ∃ q : R[X], C = Matrix.companion n q := Iff.rfl

/-- Every `Matrix.companion n q` satisfies `PaperLib.Matrix.IsCompanion`. -/
theorem isCompanion_companion {R : Type*} [Ring R] (n : ℕ) (q : R[X]) :
    IsCompanion (Matrix.companion n q) :=
  ⟨q, rfl⟩

/-- Entrywise characterization of `PaperLib.Matrix.IsCompanion`: an $n \times n$ matrix `C` over a
ring `R` is a Frobenius companion matrix if and only if its non-final columns (`j.1 + 1 < n`) form
the standard subdiagonal shift (`1` at `i.1 = j.1 + 1` and `0` elsewhere). -/
theorem isCompanion_iff_apply_of_lt {n : ℕ} {R : Type*} [Ring R] {C : Matrix (Fin n) (Fin n) R} :
    IsCompanion C ↔ ∀ i j : Fin n, j.1 + 1 < n → C i j = if i.1 = j.1 + 1 then 1 else 0 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨q, rfl⟩ i j hj
    rw [companion_apply, ite_eq_left hj]
  · rcases n with _ | d
    · exact ⟨0, Matrix.ext fun i _ ↦ Fin.elim0 i⟩
    · let q : R[X] := ∑ k : Fin (d + 1), Polynomial.monomial k.1 (-C k (Fin.last d))
      have hq : ∀ i : Fin (d + 1), q.coeff i.1 = -C i (Fin.last d) := fun i ↦ by
        dsimp only [q]
        rw [finsetSum_coeff]
        simp_rw [coeff_monomial_apply]
        rw [Finset.sum_eq_single i]
        · exact ite_eq_left rfl
        · intro k _ hk
          exact ite_eq_right fun hv ↦ hk (Fin.ext hv)
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      refine ⟨q, Matrix.ext fun i j ↦ ?_⟩
      rw [companion_apply]
      by_cases hj : j.1 + 1 < d + 1
      · rw [ite_eq_left hj, h i j hj]
      · have hj_last : j = Fin.last d := Fin.ext (by rw [Fin.val_last]; omega)
        rw [ite_eq_right hj, hq i, neg_neg, hj_last]

end IsCompanionRing

section TraceConjCommRing

/-- Similarity invariance and trace additivity force `D'.trace = C.trace` whenever `C` is conjugate
(`IsConj`) to `C' + D'` for a traceless matrix `C'`. -/
theorem trace_eq_of_trace_eq_zero_of_isConj_add {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] {C C' D' : Matrix ι ι R} (hC' : C'.trace = 0) (hconj : IsConj C (C' + D')) :
    D'.trace = C.trace := by
  obtain ⟨u, hu⟩ := hconj
  have hmul : C' + D' = (u : Matrix ι ι R) * C * (↑u⁻¹ : Matrix ι ι R) := by
    rw [hu.eq, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  have htr_eq : (C' + D').trace = C.trace := by
    rw [hmul, Matrix.trace_mul_comm ((u : Matrix ι ι R) * C) (↑u⁻¹ : Matrix ι ι R),
      ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  rw [Matrix.trace_add, hC', zero_add] at htr_eq
  exact htr_eq

end TraceConjCommRing

section CompanionFittingField

/-- Every companion matrix over a field `K` is non-derogatory (`minpoly K C = C.charpoly`). -/
theorem IsCompanion.isNonderogatory {n : ℕ} {K : Type*} [Field K] {C : Matrix (Fin n) (Fin n) K}
    (hC : IsCompanion C) :
    IsNonderogatory C := by
  rcases hC with ⟨q, rfl⟩
  exact isNonderogatory_companion n q

/-- An $n \times n$ matrix `A` over a field `K` is non-derogatory if and only if `A` is conjugate
(`IsConj`) to a companion matrix in `Matrix (Fin n) (Fin n) K`. -/
theorem isNonderogatory_iff_exists_isCompanion_isConj {n : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} :
    IsNonderogatory A ↔ ∃ C : Matrix (Fin n) (Fin n) K, IsCompanion C ∧ IsConj A C := by
  refine ⟨fun hA ↦ ⟨Matrix.companion n A.charpoly, isCompanion_companion n A.charpoly,
    hA.exists_isConj_companion⟩, ?_⟩
  rintro ⟨C, hC, hconj⟩
  rw [isNonderogatory_iff_length_invariantFactors_le_one, isConj_iff_invariantFactors_eq.mp hconj,
    ← isNonderogatory_iff_length_invariantFactors_le_one]
  exact hC.isNonderogatory

section NewtonBasisHelpers

variable {K : Type*} [Field K]

private noncomputable def newtonBasisPoly (δ : ℕ → K) : ℕ → K[X]
  | 0 => 1
  | k + 1 => (X - C (δ k)) * newtonBasisPoly δ k

private lemma newtonBasisPoly_monic (δ : ℕ → K) : ∀ k : ℕ, (newtonBasisPoly δ k).Monic
  | 0 => monic_one
  | k + 1 => (monic_X_sub_C (δ k)).mul (newtonBasisPoly_monic δ k)

private lemma newtonBasisPoly_natDegree (δ : ℕ → K) :
    ∀ k : ℕ, (newtonBasisPoly δ k).natDegree = k
  | 0 => natDegree_one
  | k + 1 => by
    change ((X - C (δ k)) * newtonBasisPoly δ k).natDegree = k + 1
    rw [natDegree_mul (monic_X_sub_C (δ k)).ne_zero (newtonBasisPoly_monic δ k).ne_zero,
      natDegree_X_sub_C, newtonBasisPoly_natDegree δ k, Nat.add_comm]

private lemma coeff_newtonBasisPoly_pred (δ : ℕ → K) :
    ∀ m : ℕ, (newtonBasisPoly δ (m + 1)).coeff m = -∑ j : Fin (m + 1), δ j.1
  | 0 => by
    change ((X - C (δ 0)) * 1).coeff 0 = -∑ j : Fin 1, δ j.1
    rw [mul_one, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, Fin.sum_univ_one, Fin.val_zero]
  | m + 1 => by
    let Q := newtonBasisPoly δ (m + 1)
    have hQ_lead : Q.coeff (m + 1) = 1 := by
      rw [← newtonBasisPoly_natDegree δ (m + 1), coeff_natDegree]
      exact (newtonBasisPoly_monic δ (m + 1)).leadingCoeff
    change ((X - C (δ (m + 1))) * Q).coeff (m + 1) = -∑ j : Fin (m + 2), δ j.1
    conv_rhs => rw [Fin.sum_univ_castSucc, Fin.val_last]
    rw [sub_mul, coeff_sub, mul_comm X Q, coeff_mul_X, coeff_C_mul, hQ_lead, mul_one,
      coeff_newtonBasisPoly_pred δ m]
    simp only [Fin.val_castSucc]
    ring

private lemma exists_sum_newtonBasisPoly_of_coeff_eq_zero (δ : ℕ → K) :
    ∀ (k : ℕ) {f : K[X]}, (∀ m : ℕ, k ≤ m → f.coeff m = 0) →
      ∃ c : Fin k → K, f = ∑ j : Fin k, C (c j) * newtonBasisPoly δ j.1
  | 0, f, hf =>
    ⟨Fin.elim0, by
      rw [Finset.univ_eq_empty, Finset.sum_empty]
      ext m
      rw [coeff_zero, hf m (Nat.zero_le m)]⟩
  | k + 1, f, hf => by
    let a : K := f.coeff k
    let P := newtonBasisPoly δ k
    have hP_deg : P.natDegree = k := newtonBasisPoly_natDegree δ k
    have hP_monic : P.Monic := newtonBasisPoly_monic δ k
    let f' : K[X] := f - C a * P
    have hf' : ∀ m : ℕ, k ≤ m → f'.coeff m = 0 := fun m hm ↦ by
      rw [coeff_sub, coeff_C_mul]
      rcases eq_or_lt_of_le hm with hmk | hlt
      · subst hmk
        have hPk : P.coeff k = 1 := by
          rw [← hP_deg, coeff_natDegree]
          exact hP_monic.leadingCoeff
        rw [hPk, mul_one, sub_self]
      · rw [hf m hlt, coeff_eq_zero_of_natDegree_lt (hP_deg ▸ hlt), mul_zero, sub_zero]
    obtain ⟨c₀, hc₀⟩ := exists_sum_newtonBasisPoly_of_coeff_eq_zero δ k hf'
    let c : Fin (k + 1) → K := fun j ↦ if h : j.1 < k then c₀ ⟨j.1, h⟩ else a
    refine ⟨c, ?_⟩
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    have hlast : c (Fin.last k) = a := by
      dsimp only [c]
      rw [Fin.val_last, dite_eq_right (Nat.lt_irrefl k)]
    have hsum : ∑ j : Fin k, C (c j.castSucc) * newtonBasisPoly δ j.castSucc.1 =
        ∑ j : Fin k, C (c₀ j) * newtonBasisPoly δ j.1 :=
      Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [c]
        rw [Fin.val_castSucc, dite_eq_left j.2]
    rw [hlast, hsum, ← hc₀]
    dsimp only [f', P]
    ring

private lemma isDiag_mulVec_single {d : ℕ} {D' : Matrix (Fin (d + 1)) (Fin (d + 1)) K}
    (hD : D'.IsDiag) (j : Fin (d + 1)) :
    D' *ᵥ Pi.single j 1 = D' j j • Pi.single j 1 := by
  ext i
  rw [Matrix.mulVec, dotProduct,
    Fintype.sum_eq_single j fun k hk ↦ by rw [Pi.single_eq_of_ne hk, mul_zero],
    Pi.single_eq_same, mul_one, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, mul_one]
  · rw [hD hij, ite_eq_right hij, mul_zero]

private lemma aeval_companion_add_isDiag_newtonBasisPoly_lt {d : ℕ} (r : K[X])
    {D' : Matrix (Fin (d + 1)) (Fin (d + 1)) K} (hD : D'.IsDiag) :
    ∀ (k : ℕ) (hk : k < d + 1),
      (aeval (Matrix.companion (d + 1) r + D')
        (newtonBasisPoly (fun m ↦ if hm : m < d + 1 then D' ⟨m, hm⟩ ⟨m, hm⟩ else 0) k)) *ᵥ
          (Pi.single 0 1 : Fin (d + 1) → K) = Pi.single (⟨k, hk⟩ : Fin (d + 1)) 1
  | 0, hk => by
    change (aeval _ (1 : K[X])) *ᵥ (Pi.single 0 1 : Fin (d + 1) → K) =
      Pi.single (⟨0, hk⟩ : Fin (d + 1)) 1
    rw [map_one, Matrix.one_mulVec]
    rfl
  | k + 1, hk => by
    let δ : ℕ → K := fun m ↦ if hm : m < d + 1 then D' ⟨m, hm⟩ ⟨m, hm⟩ else 0
    let M := Matrix.companion (d + 1) r + D'
    have hk_lt : k < d + 1 := Nat.lt_of_succ_lt hk
    have hk_d : k < d := Nat.lt_of_succ_lt_succ hk
    let j : Fin d := ⟨k, hk_d⟩
    have hj_cast : (⟨k, hk_lt⟩ : Fin (d + 1)) = j.castSucc := rfl
    have hδk : δ k = D' j.castSucc j.castSucc := dite_eq_left hk_lt
    change (aeval M ((X - C (δ k)) * newtonBasisPoly δ k)) *ᵥ
      (Pi.single 0 1 : Fin (d + 1) → K) = Pi.single (⟨k + 1, hk⟩ : Fin (d + 1)) 1
    rw [map_mul, ← Matrix.mulVec_mulVec,
      aeval_companion_add_isDiag_newtonBasisPoly_lt r hD k hk_lt, hj_cast,
      map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec,
      Matrix.add_mulVec, companion_mulVec_single_castSucc, isDiag_mulVec_single hD j.castSucc,
      Matrix.smul_mulVec, Matrix.one_mulVec, hδk, add_sub_cancel_right]
    rfl

private lemma aeval_companion_add_isDiag_newtonBasisPoly_self {d : ℕ} (r : K[X])
    {D' : Matrix (Fin (d + 1)) (Fin (d + 1)) K} (hD : D'.IsDiag) :
    (aeval (Matrix.companion (d + 1) r + D')
      (newtonBasisPoly (fun m ↦ if hm : m < d + 1 then D' ⟨m, hm⟩ ⟨m, hm⟩ else 0) (d + 1))) *ᵥ
        (Pi.single 0 1 : Fin (d + 1) → K) = fun i ↦ -r.coeff i.1 := by
  let δ : ℕ → K := fun m ↦ if hm : m < d + 1 then D' ⟨m, hm⟩ ⟨m, hm⟩ else 0
  let M := Matrix.companion (d + 1) r + D'
  have hd_lt : d < d + 1 := Nat.lt_succ_self d
  have hlast : (⟨d, hd_lt⟩ : Fin (d + 1)) = Fin.last d := rfl
  have hδd : δ d = D' (Fin.last d) (Fin.last d) := dite_eq_left hd_lt
  change (aeval M ((X - C (δ d)) * newtonBasisPoly δ d)) *ᵥ
    (Pi.single 0 1 : Fin (d + 1) → K) = _
  rw [map_mul, ← Matrix.mulVec_mulVec,
    aeval_companion_add_isDiag_newtonBasisPoly_lt r hD d hd_lt, hlast,
    map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec,
    Matrix.add_mulVec, companion_mulVec_single_last, isDiag_mulVec_single hD (Fin.last d),
    Matrix.smul_mulVec, Matrix.one_mulVec, hδd, add_sub_cancel_right]

private lemma aeval_sum_C_mul_mulVec {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (M : Matrix n n K) (b : ι → K) (P : ι → K[X]) (v : n → K) :
    (aeval M (∑ i : ι, C (b i) * P i)) *ᵥ v = ∑ i : ι, b i • ((aeval M (P i)) *ᵥ v) := by
  rw [map_sum]
  ext k
  rw [Matrix.mulVec, dotProduct, Finset.sum_apply]
  have hrow : ∀ s : n,
      (∑ i : ι, aeval M (C (b i) * P i)) k s * v s =
        ∑ i : ι, b i * ((aeval M (P i)) k s * v s) := fun s ↦ by
    rw [Matrix.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.smul_apply, smul_eq_mul, mul_assoc]
  simp_rw [hrow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]

private lemma eq_of_monic_dvd_of_natDegree_le {f g : K[X]} (hf : f.Monic) (hg : g.Monic)
    (hdvd : f ∣ g) (hdeg : g.natDegree ≤ f.natDegree) : f = g := by
  obtain ⟨q, rfl⟩ := hdvd
  have hq_monic : q.Monic := hf.of_mul_monic_left hg
  have hsum := natDegree_mul hf.ne_zero hq_monic.ne_zero
  have hq_deg : q.natDegree = 0 := by omega
  rw [eq_one_of_monic_natDegree_zero hq_monic hq_deg, mul_one]

end NewtonBasisHelpers

/-- **The Companion Fitting Lemma**: for any companion matrix `C : Matrix (Fin n) (Fin n) K` over a
field `K` and any diagonal matrix `D' : Matrix (Fin n) (Fin n) K` with `D'.trace = C.trace`, there
exists a traceless companion matrix `C' : Matrix (Fin n) (Fin n) K` (`C'.trace = 0`) such that `C`
is similar (`IsConj`) to `C' + D'`. -/
theorem IsCompanion.exists_trace_zero_isConj_add_of_isDiag {n : ℕ} {K : Type*} [Field K]
    {C D' : Matrix (Fin n) (Fin n) K} (hC : IsCompanion C) (hD : D'.IsDiag)
    (htr : D'.trace = C.trace) :
    ∃ C' : Matrix (Fin n) (Fin n) K, IsCompanion C' ∧ C'.trace = 0 ∧ IsConj C (C' + D') := by
  rcases n with _ | d
  · exact ⟨Matrix.companion 0 0, isCompanion_companion 0 0, Matrix.trace_eq_zero_of_isEmpty _,
      Subsingleton.elim C _ ▸ IsConj.refl _⟩
  · rcases hC with ⟨q, rfl⟩
    let p : K[X] := (Matrix.companion (d + 1) q).charpoly
    have hp_monic : p.Monic := Matrix.charpoly_monic _
    have hp_deg : p.natDegree = d + 1 := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hp_coeff : ∀ i : Fin (d + 1), p.coeff i.1 = q.coeff i.1 := fun i ↦ by
      dsimp only [p]
      rw [charpoly_companion_eq, coeff_add, coeff_X_pow, ite_eq_right (Nat.ne_of_lt i.2), zero_add,
        coeff_sum_fin_C_mul_X_pow, dite_eq_left i.2]
    have hcomp_p : Matrix.companion (d + 1) q = Matrix.companion (d + 1) p := by
      ext i j
      rw [companion_apply, companion_apply, hp_coeff i]
    have htr_C : (Matrix.companion (d + 1) q).trace = -p.coeff d := by
      rw [hcomp_p, trace_companion]
    let δ : ℕ → K := fun m ↦ if hm : m < d + 1 then D' ⟨m, hm⟩ ⟨m, hm⟩ else 0
    have hδ_sum : ∑ j : Fin (d + 1), δ j.1 = D'.trace := by
      rw [Matrix.trace]
      exact Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [δ]
        rw [dite_eq_left j.2, Matrix.diag_apply]
    have hdiff_zero : ∀ m : ℕ, d ≤ m → (p - newtonBasisPoly δ (d + 1)).coeff m = 0 := fun m hm ↦ by
      rw [coeff_sub]
      rcases eq_or_lt_of_le hm with hdm | hgt
      · subst hdm
        rw [coeff_newtonBasisPoly_pred δ d, hδ_sum, htr, htr_C, neg_neg, sub_self]
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with hd1 | hgt2
        · subst hd1
          have h1 : p.coeff (d + 1) = 1 := by
            rw [← hp_deg, coeff_natDegree]
            exact hp_monic.leadingCoeff
          have h2 : (newtonBasisPoly δ (d + 1)).coeff (d + 1) = 1 := by
            have hlead := (newtonBasisPoly_monic δ (d + 1)).leadingCoeff
            rwa [leadingCoeff, newtonBasisPoly_natDegree] at hlead
          rw [h1, h2, sub_self]
        · rw [coeff_eq_zero_of_natDegree_lt (hp_deg ▸ hgt2),
            coeff_eq_zero_of_natDegree_lt (by rw [newtonBasisPoly_natDegree]; exact hgt2),
            sub_self]
    obtain ⟨c, hc⟩ := exists_sum_newtonBasisPoly_of_coeff_eq_zero δ d hdiff_zero
    have hp_eq : p = newtonBasisPoly δ (d + 1) + ∑ j : Fin d, C (c j) * newtonBasisPoly δ j.1 :=
      eq_add_of_sub_eq' hc
    let r : K[X] := ∑ j : Fin d, C (c j) * X ^ j.1
    let C' : Matrix (Fin (d + 1)) (Fin (d + 1)) K := Matrix.companion (d + 1) r
    have hr_coeff : ∀ i : Fin (d + 1), r.coeff i.1 = if h : i.1 < d then c ⟨i.1, h⟩ else 0 :=
      fun i ↦ coeff_sum_fin_C_mul_X_pow c i.1
    have hC'_tr : C'.trace = 0 := by
      dsimp only [C']
      rw [trace_companion, coeff_sum_fin_C_mul_X_pow, dite_eq_right (Nat.lt_irrefl d), neg_zero]
    let M : Matrix (Fin (d + 1)) (Fin (d + 1)) K := C' + D'
    have hM_lt : ∀ i : Fin (d + 1),
        (aeval M (newtonBasisPoly δ i.1)) *ᵥ (Pi.single 0 1 : Fin (d + 1) → K) = Pi.single i 1 :=
      fun i ↦ aeval_companion_add_isDiag_newtonBasisPoly_lt r hD i.1 i.2
    have hM_pe0 : (aeval M p) *ᵥ (Pi.single 0 1 : Fin (d + 1) → K) = 0 := by
      rw [hp_eq, map_add, Matrix.add_mulVec, aeval_companion_add_isDiag_newtonBasisPoly_self r hD,
        aeval_sum_C_mul_mulVec]
      ext i
      rw [Pi.add_apply, Pi.zero_apply, hr_coeff i, Finset.sum_apply]
      have hsum_apply :
          ∑ j : Fin d, (c j • ((aeval M (newtonBasisPoly δ j.1)) *ᵥ
            (Pi.single 0 1 : Fin (d + 1) → K))) i =
              if h : i.1 < d then c ⟨i.1, h⟩ else 0 := by
        by_cases hi : i.1 < d
        · rw [dite_eq_left hi, Finset.sum_eq_single (⟨i.1, hi⟩ : Fin d)]
          · have heq : (⟨i.1, hi⟩ : Fin d).castSucc = i := Fin.ext rfl
            have hj := hM_lt (⟨i.1, hi⟩ : Fin d).castSucc
            rw [Fin.val_castSucc] at hj
            rw [hj, heq, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
          · intro j _ hj
            have hne : j.castSucc ≠ i := fun hv ↦
              hj (Fin.ext (by simpa [Fin.val_castSucc] using congrArg Fin.val hv))
            have hje := hM_lt j.castSucc
            rw [Fin.val_castSucc] at hje
            rw [hje, Pi.smul_apply, Pi.single_eq_of_ne hne.symm, smul_zero]
          · intro hmem
            exact absurd (Finset.mem_univ (⟨i.1, hi⟩ : Fin d)) hmem
        · rw [dite_eq_right hi]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hne : j.castSucc ≠ i := fun hv ↦ hi (hv ▸ j.2)
          have hje := hM_lt j.castSucc
          rw [Fin.val_castSucc] at hje
          rw [hje, Pi.smul_apply, Pi.single_eq_of_ne hne.symm, smul_zero]
      rw [hsum_apply, neg_add_cancel]
    have hM_aeval_p : aeval M p = 0 := by
      ext i j
      rw [Matrix.zero_apply]
      have hcol : (aeval M p *ᵥ Pi.single j 1) i = (aeval M p) i j := by
        rw [Matrix.mulVec, dotProduct,
          Fintype.sum_eq_single j fun k hk ↦ by rw [Pi.single_eq_of_ne hk, mul_zero],
          Pi.single_eq_same, mul_one]
      rw [← hcol, ← hM_lt j, Matrix.mulVec_mulVec, ← map_mul, mul_comm p, map_mul,
        ← Matrix.mulVec_mulVec, hM_pe0, Matrix.mulVec_zero, Pi.zero_apply]
    have hmin_deg : d + 1 ≤ (minpoly K M).natDegree := by
      by_contra hlt
      push Not at hlt
      obtain ⟨b, hb⟩ := exists_sum_newtonBasisPoly_of_coeff_eq_zero δ (d + 1)
        fun m hm ↦ coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt hm)
      have hzero_vec : (aeval M (minpoly K M)) *ᵥ (Pi.single 0 1 : Fin (d + 1) → K) = 0 := by
        rw [minpoly.aeval K M, Matrix.zero_mulVec]
      have hb_zero : ∀ k : Fin (d + 1), b k = 0 := fun k ↦ by
        have hk_eval : ((aeval M (∑ i : Fin (d + 1), C (b i) * newtonBasisPoly δ i.1)) *ᵥ
            (Pi.single 0 1 : Fin (d + 1) → K)) k = b k := by
          rw [aeval_sum_C_mul_mulVec, Finset.sum_apply, Finset.sum_eq_single k]
          · rw [hM_lt k, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
          · intro i _ hik
            rw [hM_lt i, Pi.smul_apply, Pi.single_eq_of_ne hik.symm, smul_zero]
          · intro hmem
            exact absurd (Finset.mem_univ k) hmem
        rw [← hb, hzero_vec, Pi.zero_apply] at hk_eval
        exact hk_eval.symm
      have hmin0 : minpoly K M = 0 := by
        rw [hb]
        exact Finset.sum_eq_zero fun k _ ↦ by rw [hb_zero k, map_zero, zero_mul]
      exact minpoly.ne_zero (Matrix.isIntegral M) hmin0
    have hmin_monic : (minpoly K M).Monic := minpoly.monic (Matrix.isIntegral M)
    have hmin_eq_p : minpoly K M = p :=
      eq_of_monic_dvd_of_natDegree_le hmin_monic hp_monic (minpoly.dvd K M hM_aeval_p) (by omega)
    have hM_char_deg : M.charpoly.natDegree = d + 1 := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hmin_eq_char : minpoly K M = M.charpoly :=
      eq_of_monic_dvd_of_natDegree_le hmin_monic M.charpoly_monic (Matrix.minpoly_dvd_charpoly M)
        (by omega)
    have hM_nd : IsNonderogatory M := isNonderogatory_iff_minpoly_eq_charpoly.mpr hmin_eq_char
    have hM_char_p : M.charpoly = p := hmin_eq_char.symm.trans hmin_eq_p
    have hconj_M : IsConj M (Matrix.companion (d + 1) q) := by
      rw [hcomp_p, ← hM_char_p]
      exact hM_nd.exists_isConj_companion
    exact ⟨C', isCompanion_companion (d + 1) r, hC'_tr, hconj_M.symm⟩

end CompanionFittingField

section FittingWitnesses

/-- Concrete positive Fitting witness on `Fin 2` over `ℚ`: for `C = companion 2 (X^2 - 3 X + 5)`
(trace `3`) and `D' = diagonal ![1, 2]` (trace `3`), there exists a traceless companion matrix `C'`
with `IsConj C (C' + D')`. -/
theorem exists_trace_zero_isConj_add_companion_fin_two_rat :
    let C : Matrix (Fin 2) (Fin 2) ℚ := Matrix.companion 2 (X ^ 2 - C 3 * X + C 5)
    let D' : Matrix (Fin 2) (Fin 2) ℚ := Matrix.diagonal (![1, 2] : Fin 2 → ℚ)
    ∃ C' : Matrix (Fin 2) (Fin 2) ℚ, IsCompanion C' ∧ C'.trace = 0 ∧ IsConj C (C' + D') := by
  intro C D'
  refine (isCompanion_companion 2 _).exists_trace_zero_isConj_add_of_isDiag
    (Matrix.isDiag_diagonal _) ?_
  dsimp only [C, D']
  rw [Matrix.trace_diagonal, Fin.sum_univ_two, trace_companion]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, coeff_add, coeff_sub, coeff_X_pow,
    coeff_C_mul, coeff_X_one]
  norm_num

/-- Concrete negative Fitting witness on `Fin 2` over `ℚ`: when `C = companion 2 (X^2 - 3 X + 5)`
(trace `3`) and `D' = diagonal ![1, 1]` (trace `2 ≠ 3`), no traceless companion matrix `C'` can
satisfy `IsConj C (C' + D')`. -/
theorem not_exists_trace_zero_isConj_add_companion_fin_two_rat :
    let C : Matrix (Fin 2) (Fin 2) ℚ := Matrix.companion 2 (X ^ 2 - C 3 * X + C 5)
    let D' : Matrix (Fin 2) (Fin 2) ℚ := Matrix.diagonal (![1, 1] : Fin 2 → ℚ)
    ¬ ∃ C' : Matrix (Fin 2) (Fin 2) ℚ, IsCompanion C' ∧ C'.trace = 0 ∧ IsConj C (C' + D') := by
  intro C D'
  rintro ⟨C', -, hC'0, hconj⟩
  have htr := trace_eq_of_trace_eq_zero_of_isConj_add hC'0 hconj
  dsimp only [C, D'] at htr
  rw [Matrix.trace_diagonal, Fin.sum_univ_two, trace_companion] at htr
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, coeff_add, coeff_sub, coeff_X_pow,
    coeff_C_mul, coeff_X_one] at htr
  norm_num at htr

end FittingWitnesses

end Matrix

end PaperLib
