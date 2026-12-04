module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Data.ZMod.Basic

/-!
# Discrete Logarithms and Baby-Step Giant-Step

This module formalizes exhaustive sequential discrete logarithm search and Shanks's Baby-Step
Giant-Step (BSGS) algorithm in general additive and multiplicative abelian groups under standard
Lean axioms, together with its elliptic-curve specialization on the affine group law
`WeierstrassCurve.Affine.Point`.

## Main definitions

* `PaperLib.Computability.seqAddDiscreteLog`, `PaperLib.Computability.seqMulDiscreteLog`:
  sequential search over `1, …, n` for the discrete logarithm in an additive or multiplicative
  group.
* `PaperLib.Computability.bsgsIntSet`: the integer difference set
  `{i - j * N | 1 ≤ i ≤ N, 0 ≤ j < N}`.
* `PaperLib.Computability.bsgsAddSearch`, `PaperLib.Computability.bsgsMulSearch`: executable
  BSGS search routines in additive and multiplicative abelian groups.

## Main results

* `PaperLib.Computability.existsUnique_nsmul_Icc`, `PaperLib.Computability.existsUnique_pow_Icc`:
  existence and uniqueness of the discrete logarithm in `{1, …, n}` on cyclic subgroups of order
  `n > 0`, together with the average search cost `(n + 1) / 2`
  (`PaperLib.Computability.expected_seqDiscreteLog_cost`).
* `PaperLib.Computability.mem_bsgsIntSet_iff`, `PaperLib.Computability.bsgsIntSet_eq_Icc`,
  `PaperLib.Computability.card_bsgsIntSet`: `PaperLib.Computability.bsgsIntSet` equals the
  contiguous interval `[N + 1 - N^2, N]` of cardinality `N^2`.
* `PaperLib.Computability.bsgs_add_coverage_iff_ceil_sqrt_le` and
  `PaperLib.Computability.bsgs_mul_coverage_iff_ceil_sqrt_le`: the table size `N ≥ 1` covers
  every element of a cyclic subgroup of order `n ≥ 1` via a baby-step/giant-step collision if and
  only if `⌈√n⌉₊ ≤ N`.
* `PaperLib.Computability.bsgsAddSearch_spec`, `PaperLib.Computability.bsgsMulSearch_spec`,
  `PaperLib.Computability.bsgsAddSearch_eq_some_of_ceil_sqrt_le`, and
  `PaperLib.Computability.bsgsMulSearch_eq_some_of_ceil_sqrt_le`: soundness and completeness of
  executable BSGS search.
* `PaperLib.WeierstrassCurve.Affine.ecdlp_baby_step_giant_step`: complete ECDLP specialization
  combining sequential uniqueness and expected cost `(n + 1) / 2`, exact `⌈√n⌉₊` table-size
  threshold, and modular recovery of the discrete logarithm from any baby-step/giant-step collision.

## References

* V. Shoup, *A Computational Introduction to Number Theory and Algebra*, 2nd ed., Cambridge
  University Press, 2008, `doi:10.1017/cbo9780511814549`.
* H. Cohen, *A Course in Computational Algebraic Number Theory*, Graduate Texts in Mathematics,
  vol. 138, Springer-Verlag, Berlin, 1993, `doi:10.1007/978-3-662-02945-9`.
* D. Shanks, *Class number, a theory of factorization, and genera*, in *1969 Number Theory
  Institute* (Proc. Sympos. Pure Math., Vol. XX), American Mathematical Society, 1971,
  pp. 415–440, `doi:10.1090/pspum/020/0316385`.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Graduate Texts in Mathematics,
  vol. 106, Springer, Dordrecht, 2009, ISBN `978-0-387-09493-9`.
-/

public section

namespace PaperLib.Computability

open Finset

/-! ### Sequential Discrete Logarithm Search -/

/-- Sequential exhaustive search for the least `k ∈ {1, …, n}` satisfying `k • P = Q`. -/
def seqAddDiscreteLog {G : Type*} [AddCommGroup G] [DecidableEq G] (P Q : G) (n : ℕ) :
    Option ℕ :=
  ((List.range n).map (· + 1)).find? (fun k ↦ decide (k • P = Q))

/-- Definitional unfolding of `PaperLib.Computability.seqAddDiscreteLog`. -/
lemma seqAddDiscreteLog_def {G : Type*} [AddCommGroup G] [DecidableEq G] (P Q : G) (n : ℕ) :
    seqAddDiscreteLog P Q n =
      ((List.range n).map (· + 1)).find? (fun k ↦ decide (k • P = Q)) :=
  by rfl

/-- Characterization of when `seqAddDiscreteLog P Q n` returns `some k`. -/
lemma seqAddDiscreteLog_eq_some_iff {G : Type*} [AddCommGroup G] [DecidableEq G]
    (P Q : G) (n k : ℕ) :
    seqAddDiscreteLog P Q n = some k ↔
      (1 ≤ k ∧ k ≤ n ∧ k • P = Q ∧ ∀ m, 1 ≤ m → m < k → m • P ≠ Q) := by
  rw [seqAddDiscreteLog_def]
  simp only [List.find?_map, Option.map_eq_some_iff, List.find?_eq_some_iff_getElem,
    List.length_range, List.getElem_range, Function.comp_apply, decide_eq_true_eq,
    Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
  constructor
  · rintro ⟨a, ⟨hEq, i, hi, rfl, hmin⟩, rfl⟩
    refine ⟨by omega, by omega, hEq, fun m hm1 hma ↦ ?_⟩
    have := hmin (m - 1) (by omega)
    rwa [Nat.sub_add_cancel hm1] at this
  · rintro ⟨hk1, hkn, hEq, hmin⟩
    refine ⟨k - 1, ⟨?_, k - 1, by omega, rfl, fun j hj ↦ hmin (j + 1) (by omega) (by omega)⟩,
      by omega⟩
    rwa [Nat.sub_add_cancel hk1]

/-- In a cyclic additive subgroup of order `n > 0`, every element has a unique discrete logarithm
in `{1, …, n}`. -/
theorem existsUnique_nsmul_Icc {G : Type*} [AddCommGroup G] (P Q : G) {n : ℕ}
    (hn : 0 < n) (hord : addOrderOf P = n) (hQ : Q ∈ AddSubgroup.zmultiples P) :
    ∃! k, k ∈ Finset.Icc 1 n ∧ k • P = Q := by
  rcases hQ with ⟨m, rfl⟩
  let r : ℕ := ((m - 1) % (n : ℤ)).toNat
  have hmod_nonneg : 0 ≤ (m - 1) % (n : ℤ) := Int.emod_nonneg _ (by positivity)
  have hmod_lt : (m - 1) % (n : ℤ) < n := Int.emod_lt_of_pos _ (by positivity)
  have hr_cast : (r : ℤ) = (m - 1) % (n : ℤ) := Int.toNat_of_nonneg hmod_nonneg
  have hr_lt : r < n := by
    have : (r : ℤ) < n := hr_cast ▸ hmod_lt
    exact_mod_cast this
  have hcast : ((r + 1 : ℕ) : ℤ) ≡ m [ZMOD n] := by
    rw [Nat.cast_add, Nat.cast_one, hr_cast]
    have h2 : (m - 1) % (n : ℤ) + 1 ≡ (m - 1) + 1 [ZMOD n] :=
      (Int.mod_modEq (m - 1) n).add_right 1
    simpa using h2
  have hrm : (r + 1) • P = m • P := by
    rw [← hord] at hcast
    have hz := zsmul_eq_zsmul_iff_modEq.mpr hcast
    rwa [natCast_zsmul] at hz
  refine ⟨r + 1, ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hrm⟩, ?_⟩
  rintro k ⟨hkIcc, hkEq⟩
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hkIcc).1
  have hkn : k ≤ n := (Finset.mem_Icc.mp hkIcc).2
  have hEq' : (k : ℤ) • P = ((r + 1 : ℕ) : ℤ) • P := by
    rw [natCast_zsmul, natCast_zsmul, hkEq, hrm]
  have hmod : (k : ℤ) ≡ ((r + 1 : ℕ) : ℤ) [ZMOD n] := by
    rw [← hord]
    exact zsmul_eq_zsmul_iff_modEq.mp hEq'
  have hsub : (n : ℤ) ∣ (k : ℤ) - ((r + 1 : ℕ) : ℤ) := Int.modEq_iff_dvd.mp hmod.symm
  rcases hsub with ⟨t, ht⟩
  push_cast at ht
  have hk1' : (1 : ℤ) ≤ k := by exact_mod_cast hk1
  have hkn' : (k : ℤ) ≤ n := by exact_mod_cast hkn
  have hr_lt' : (r : ℤ) < n := by exact_mod_cast hr_lt
  have hr0' : (0 : ℤ) ≤ r := by positivity
  have ht0 : t = 0 := by nlinarith
  rw [ht0, mul_zero] at ht
  have hk_eq : (k : ℤ) = (r : ℤ) + 1 := by linarith
  exact_mod_cast hk_eq

/-- Sequential search recovers the unique discrete logarithm `k ∈ {1, …, n}` of `k • P`. -/
theorem seqAddDiscreteLog_nsmul {G : Type*} [AddCommGroup G] [DecidableEq G]
    (P : G) {n k : ℕ} (hord : addOrderOf P = n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    seqAddDiscreteLog P (k • P) n = some k := by
  rw [seqAddDiscreteLog_eq_some_iff]
  refine ⟨hk1, hkn, rfl, ?_⟩
  intro m hm1 hmk hEq
  have hn : 0 < n := by omega
  have huniq := existsUnique_nsmul_Icc P (k • P) hn hord ⟨(k : ℤ), by simp⟩
  have h1 := huniq.unique ⟨Finset.mem_Icc.mpr ⟨hm1, by omega⟩, hEq⟩
    ⟨Finset.mem_Icc.mpr ⟨hk1, hkn⟩, rfl⟩
  omega

/-- Sequential exhaustive search for the least `k ∈ {1, …, n}` satisfying `g ^ k = h`. -/
def seqMulDiscreteLog {G : Type*} [CommGroup G] [DecidableEq G] (g h : G) (n : ℕ) :
    Option ℕ :=
  ((List.range n).map (· + 1)).find? (fun k ↦ decide (g ^ k = h))

/-- Definitional unfolding of `PaperLib.Computability.seqMulDiscreteLog`. -/
lemma seqMulDiscreteLog_def {G : Type*} [CommGroup G] [DecidableEq G] (g h : G) (n : ℕ) :
    seqMulDiscreteLog g h n =
      ((List.range n).map (· + 1)).find? (fun k ↦ decide (g ^ k = h)) :=
  by rfl

/-- Characterization of when `seqMulDiscreteLog g h n` returns `some k`. -/
lemma seqMulDiscreteLog_eq_some_iff {G : Type*} [CommGroup G] [DecidableEq G]
    (g h : G) (n k : ℕ) :
    seqMulDiscreteLog g h n = some k ↔
      (1 ≤ k ∧ k ≤ n ∧ g ^ k = h ∧ ∀ m, 1 ≤ m → m < k → g ^ m ≠ h) := by
  have hiff :=
    seqAddDiscreteLog_eq_some_iff (G := Additive G) (Additive.ofMul g) (Additive.ofMul h) n k
  have hpow : ∀ m : ℕ, m • Additive.ofMul g = Additive.ofMul h ↔ g ^ m = h := fun m ↦ by
    rw [← ofMul_pow, Additive.ofMul.injective.eq_iff]
  simpa [seqMulDiscreteLog_def, seqAddDiscreteLog_def, hpow] using hiff

/-- In a cyclic multiplicative subgroup of order `n > 0`, every element has a unique discrete
logarithm in `{1, …, n}`. -/
theorem existsUnique_pow_Icc {G : Type*} [CommGroup G] (g h : G) {n : ℕ}
    (hn : 0 < n) (hord : orderOf g = n) (hh : h ∈ Subgroup.zpowers g) :
    ∃! k, k ∈ Finset.Icc 1 n ∧ g ^ k = h := by
  have hord' : addOrderOf (Additive.ofMul g) = n := by simpa using hord
  have hh' : Additive.ofMul h ∈ AddSubgroup.zmultiples (Additive.ofMul g) := by
    rcases hh with ⟨m, rfl⟩
    exact ⟨m, by simp⟩
  have hpow : ∀ m : ℕ, m • Additive.ofMul g = Additive.ofMul h ↔ g ^ m = h := fun m ↦ by
    rw [← ofMul_pow, Additive.ofMul.injective.eq_iff]
  simpa [hpow] using
    existsUnique_nsmul_Icc (G := Additive G) (Additive.ofMul g) (Additive.ofMul h) hn hord' hh'

/-- Sequential search recovers the unique discrete logarithm `k ∈ {1, …, n}` of `g ^ k`. -/
theorem seqMulDiscreteLog_pow {G : Type*} [CommGroup G] [DecidableEq G]
    (g : G) {n k : ℕ} (hord : orderOf g = n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    seqMulDiscreteLog g (g ^ k) n = some k := by
  rw [seqMulDiscreteLog_eq_some_iff]
  refine ⟨hk1, hkn, rfl, ?_⟩
  intro m hm1 hmk hEq
  have hn : 0 < n := by omega
  have huniq := existsUnique_pow_Icc g (g ^ k) hn hord ⟨(k : ℤ), by simp⟩
  have h1 := huniq.unique ⟨Finset.mem_Icc.mpr ⟨hm1, by omega⟩, hEq⟩
    ⟨Finset.mem_Icc.mpr ⟨hk1, hkn⟩, rfl⟩
  omega

/-- The average number of group operations for sequential discrete-logarithm search over a uniform
target in a cyclic group of order `n > 0` equals `(n + 1) / 2`. -/
theorem expected_seqDiscreteLog_cost {n : ℕ} (hn : 0 < n) :
    (∑ k ∈ Finset.Icc 1 n, (k : ℝ)) / n = (n + 1 : ℝ) / 2 := by
  have hnat : 2 * (∑ k ∈ Finset.Icc 1 n, k) = n * (n + 1) := by
    have hsum : ∑ k ∈ Finset.Icc 1 n, k = ∑ k ∈ Finset.range (n + 1), k := by
      rw [Finset.range_eq_Ico]
      have h0 : Finset.Ico 0 (n + 1) = insert 0 (Finset.Icc 1 n) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [h0, Finset.sum_insert (by simp)]
      simp
    rw [hsum, mul_comm, Finset.sum_range_id_mul_two, Nat.add_sub_cancel]
    ring
  have hreal : ((2 * ∑ k ∈ Finset.Icc 1 n, k : ℕ) : ℝ) = ((n * (n + 1) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hreal
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp [hn0]
  linarith

/-! ### Integer Coverage of Baby-Step Giant-Step -/

/-- The finite set of integer differences `{i - j * N | 1 ≤ i ≤ N, 0 ≤ j ≤ N - 1}` realized by
baby-step giant-step tables of size `N`. -/
def bsgsIntSet (N : ℕ) : Finset ℤ :=
  ((Finset.Icc 1 N) ×ˢ (Finset.Icc 0 (N - 1))).image
    (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) * (N : ℤ))

/-- Definitional unfolding of `PaperLib.Computability.bsgsIntSet`. -/
lemma bsgsIntSet_def (N : ℕ) :
    bsgsIntSet N =
      ((Finset.Icc 1 N) ×ˢ (Finset.Icc 0 (N - 1))).image
        (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) * (N : ℤ)) :=
  by rfl

/-- For `N ≥ 1`, the baby-step giant-step difference set equals the contiguous integer interval
`[N + 1 - N^2, N]`. -/
theorem mem_bsgsIntSet_iff {N : ℕ} (hN : 1 ≤ N) (z : ℤ) :
    z ∈ bsgsIntSet N ↔ (N : ℤ) + 1 - (N : ℤ) ^ 2 ≤ z ∧ z ≤ (N : ℤ) := by
  rw [bsgsIntSet_def, Finset.mem_image]
  constructor
  · rintro ⟨⟨i, j⟩, hij, rfl⟩
    simp only [Finset.mem_product, Finset.mem_Icc] at hij
    rcases hij with ⟨⟨hi1, hiN⟩, ⟨_, hjN⟩⟩
    have _hi1' : (1 : ℤ) ≤ i := by exact_mod_cast hi1
    have _hiN' : (i : ℤ) ≤ N := by exact_mod_cast hiN
    have hjN' : (j : ℤ) ≤ (N : ℤ) - 1 := by omega
    have _hN0 : (0 : ℤ) ≤ N := by positivity
    constructor <;> nlinarith
  · rintro ⟨hlo, hhi⟩
    let d : ℕ := ((N : ℤ) - z).toNat
    have hd_nonneg : 0 ≤ (N : ℤ) - z := by omega
    have hd_cast : (d : ℤ) = (N : ℤ) - z := Int.toNat_of_nonneg hd_nonneg
    have hd_lt : d < N * N := by
      have : (d : ℤ) < (N : ℤ) * (N : ℤ) := by nlinarith
      exact_mod_cast this
    let j : ℕ := d / N
    let r : ℕ := d % N
    let i : ℕ := N - r
    have hNpos : 0 < N := by omega
    have hr_lt : r < N := Nat.mod_lt d hNpos
    have hj_lt : j < N := (Nat.div_lt_iff_lt_mul hNpos).mpr hd_lt
    refine ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩⟩, ?_⟩
    have hdiv : r + j * N = d := by
      dsimp [r, j]
      rw [mul_comm]
      exact Nat.mod_add_div d N
    have hi_cast : (i : ℤ) = (N : ℤ) - (r : ℤ) := by
      dsimp [i]
      omega
    have _hdiv_cast : (r : ℤ) + (j : ℤ) * (N : ℤ) = (d : ℤ) := by exact_mod_cast hdiv
    linarith

/-- For `N ≥ 1`, `bsgsIntSet N` equals the integer interval `[N + 1 - N^2, N]`. -/
theorem bsgsIntSet_eq_Icc {N : ℕ} (hN : 1 ≤ N) :
    bsgsIntSet N = Finset.Icc ((N : ℤ) + 1 - (N : ℤ) ^ 2) (N : ℤ) := by
  ext z
  rw [mem_bsgsIntSet_iff hN, Finset.mem_Icc]

/-- For `N ≥ 1`, `bsgsIntSet N` has cardinality `N^2`. -/
@[simp]
theorem card_bsgsIntSet {N : ℕ} (hN : 1 ≤ N) : (bsgsIntSet N).card = N ^ 2 := by
  rw [bsgsIntSet_eq_Icc hN, Int.card_Icc]
  have h : (N : ℤ) + 1 - ((N : ℤ) + 1 - (N : ℤ) ^ 2) = ((N ^ 2 : ℕ) : ℤ) := by push_cast; ring
  rw [h, Int.toNat_natCast]

/-- Equivalence between `n ≤ N^2` and the ceiling square-root threshold `⌈√n⌉₊ ≤ N`. -/
theorem le_sq_iff_ceil_sqrt_le (n N : ℕ) : n ≤ N ^ 2 ↔ ⌈Real.sqrt n⌉₊ ≤ N := by
  rw [Nat.ceil_le, Real.sqrt_le_iff]
  refine ⟨fun h ↦ ⟨by positivity, by exact_mod_cast h⟩, fun ⟨_, h⟩ ↦ by exact_mod_cast h⟩

/-- The integers `i - j * N` (`1 ≤ i ≤ N`, `0 ≤ j < N`) cover all residue classes modulo `n`
if and only if `n ≤ N^2`. -/
theorem bsgs_int_coverage_iff {n N : ℕ} (hn : 0 < n) (hN : 1 ≤ N) :
    (∀ m : ℤ, ∃ i ∈ Finset.Icc 1 N, ∃ j ∈ Finset.Icc 0 (N - 1),
      (i : ℤ) - (j : ℤ) * (N : ℤ) ≡ m [ZMOD n]) ↔ n ≤ N ^ 2 := by
  constructor
  · intro hcov
    have : NeZero n := ⟨by omega⟩
    have hsurj : Finset.univ ⊆ (bsgsIntSet N).image (fun z : ℤ ↦ (z : ZMod n)) := by
      intro x _
      rcases hcov (x.val : ℤ) with ⟨i, hi, j, hj, hmod⟩
      refine Finset.mem_image.mpr ⟨(i : ℤ) - (j : ℤ) * (N : ℤ), ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, rfl⟩
      · have hcast : (((i : ℤ) - (j : ℤ) * (N : ℤ) : ℤ) : ZMod n) = ((x.val : ℤ) : ZMod n) :=
          (ZMod.intCast_eq_intCast_iff _ _ n).mpr hmod
        simpa using hcast
    calc
      n = Fintype.card (ZMod n) := (ZMod.card n).symm
      _ = (Finset.univ : Finset (ZMod n)).card := rfl
      _ ≤ ((bsgsIntSet N).image (fun z : ℤ ↦ (z : ZMod n))).card := Finset.card_le_card hsurj
      _ ≤ (bsgsIntSet N).card := Finset.card_image_le
      _ = N ^ 2 := card_bsgsIntSet hN
  · intro hle m
    let d : ℕ := (((N : ℤ) - m) % (n : ℤ)).toNat
    have hd_nonneg : 0 ≤ ((N : ℤ) - m) % (n : ℤ) := Int.emod_nonneg _ (by positivity)
    have hd_cast : (d : ℤ) = ((N : ℤ) - m) % (n : ℤ) := Int.toNat_of_nonneg hd_nonneg
    have hd_lt_n : d < n := by
      have : (d : ℤ) < n := by
        rw [hd_cast]
        exact Int.emod_lt_of_pos _ (by positivity)
      exact_mod_cast this
    have hz_mem : (N : ℤ) - (d : ℤ) ∈ bsgsIntSet N := by
      rw [mem_bsgsIntSet_iff hN]
      have hd_lt_sq : (d : ℤ) < (N : ℤ) ^ 2 := by
        have : d < N ^ 2 := lt_of_lt_of_le hd_lt_n hle
        exact_mod_cast this
      constructor <;> omega
    rw [bsgsIntSet_def, Finset.mem_image] at hz_mem
    rcases hz_mem with ⟨⟨i, j⟩, hij, hijEq⟩
    simp only [Finset.mem_product] at hij
    refine ⟨i, hij.1, j, hij.2, ?_⟩
    rw [hijEq, hd_cast]
    have h1 : ((N : ℤ) - m) % (n : ℤ) ≡ (N : ℤ) - m [ZMOD n] := Int.mod_modEq _ _
    have h2 : (N : ℤ) - ((N : ℤ) - m) % (n : ℤ) ≡ (N : ℤ) - ((N : ℤ) - m) [ZMOD n] :=
      Int.ModEq.sub_left (N : ℤ) h1
    simpa using h2

/-! ### Baby-Step Giant-Step in General Abelian Groups -/

/-- Exact modular recovery of an additive discrete logarithm from a baby-step giant-step
collision `Q + (j * N) • P = i • P`. -/
theorem bsgs_add_recover_modEq {G : Type*} [AddCommGroup G] {P Q : G} {n k N i j : ℕ}
    (hord : addOrderOf P = n) (hQ : Q = k • P) (hcol : Q + (j * N) • P = i • P) :
    (i : ℤ) - (j : ℤ) * (N : ℤ) ≡ (k : ℤ) [ZMOD n] := by
  have hz : ((i : ℤ) - (j : ℤ) * (N : ℤ)) • P = (k : ℤ) • P := by
    rw [sub_zsmul, ← sub_eq_add_neg, sub_eq_iff_eq_add]
    have h1 : (i : ℤ) • P = i • P := natCast_zsmul P i
    have h2 : (k : ℤ) • P = k • P := natCast_zsmul P k
    have h3 : ((j : ℤ) * (N : ℤ)) • P = (j * N) • P := by
      rw [← Nat.cast_mul, natCast_zsmul]
    rw [h1, h2, h3, ← hQ, hcol]
  rw [← hord]
  exact zsmul_eq_zsmul_iff_modEq.mp hz

/-- Recovery of the exact discrete logarithm `k ∈ {1, …, n}` from a baby-step giant-step collision
`Q + (j * N) • P = i • P`. -/
theorem bsgs_add_recover_Icc {G : Type*} [AddCommGroup G] {P Q : G} {n k N i j : ℕ}
    (hord : addOrderOf P = n) (hQ : Q = k • P) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hcol : Q + (j * N) • P = i • P) :
    (((i : ℤ) - (j : ℤ) * (N : ℤ) - 1) % (n : ℤ)).toNat + 1 = k := by
  have hmod := bsgs_add_recover_modEq hord hQ hcol
  have hsub : ((i : ℤ) - (j : ℤ) * (N : ℤ) - 1) ≡ ((k - 1 : ℕ) : ℤ) [ZMOD n] := by
    have h1 := hmod.sub_right 1
    simpa [Nat.cast_sub hk1] using h1
  rw [Int.ModEq] at hsub
  have hsmall : (((k - 1 : ℕ) : ℤ)) % (n : ℤ) = ((k - 1 : ℕ) : ℤ) :=
    Int.emod_eq_of_lt (by positivity) (by omega)
  rw [hsub, hsmall, Int.toNat_natCast]
  omega

/-- Baby-step giant-step coverage threshold in a general additive abelian group: table size `N ≥ 1`
covers every element of `⟨P⟩` (where `addOrderOf P = n > 0`) if and only if `⌈√n⌉₊ ≤ N`. -/
theorem bsgs_add_coverage_iff_ceil_sqrt_le {G : Type*} [AddCommGroup G] (P : G)
    {n N : ℕ} (hn : 0 < n) (hord : addOrderOf P = n) (hN : 1 ≤ N) :
    (∀ Q ∈ AddSubgroup.zmultiples P,
      ∃ i ∈ Finset.Icc 1 N, ∃ j ∈ Finset.Icc 0 (N - 1), Q + (j * N) • P = i • P) ↔
      ⌈Real.sqrt n⌉₊ ≤ N := by
  rw [← le_sq_iff_ceil_sqrt_le, ← bsgs_int_coverage_iff hn hN]
  constructor
  · intro hcov m
    rcases hcov (m • P) ⟨m, rfl⟩ with ⟨i, hi, j, hj, hcol⟩
    refine ⟨i, hi, j, hj, ?_⟩
    have hz : ((i : ℤ) - (j : ℤ) * (N : ℤ)) • P = m • P := by
      rw [sub_zsmul, ← sub_eq_add_neg, sub_eq_iff_eq_add]
      have h1 : (i : ℤ) • P = i • P := natCast_zsmul P i
      have h2 : ((j : ℤ) * (N : ℤ)) • P = (j * N) • P := by
        rw [← Nat.cast_mul, natCast_zsmul]
      rw [h1, h2, hcol]
    rw [← hord]
    exact zsmul_eq_zsmul_iff_modEq.mp hz
  · intro hcov Q hQ
    rcases hQ with ⟨m, rfl⟩
    rcases hcov m with ⟨i, hi, j, hj, hmod⟩
    refine ⟨i, hi, j, hj, ?_⟩
    rw [← hord] at hmod
    have hz : ((i : ℤ) - (j : ℤ) * (N : ℤ)) • P = m • P :=
      zsmul_eq_zsmul_iff_modEq.mpr hmod
    rw [sub_zsmul, ← sub_eq_add_neg, sub_eq_iff_eq_add] at hz
    have h1 : (i : ℤ) • P = i • P := natCast_zsmul P i
    have h2 : ((j : ℤ) * (N : ℤ)) • P = (j * N) • P := by
      rw [← Nat.cast_mul, natCast_zsmul]
    rw [h1, h2] at hz
    exact hz.symm

/-- Executable baby-step giant-step search in an additive group with table size `N` and group order
`n`, returning the canonical representative in `{1, …, n}` when a collision is found. -/
def bsgsAddSearch {G : Type*} [AddCommGroup G] [DecidableEq G] (P Q : G) (n N : ℕ) :
    Option ℕ :=
  let babySteps : List (ℕ × G) := ((List.range N).map (· + 1)).map (fun i ↦ (i, i • P))
  (List.range N).findSome? fun j ↦
    (babySteps.find? (fun p ↦ decide (Q + (j * N) • P = p.2))).map fun p ↦
      (((p.1 : ℤ) - (j : ℤ) * (N : ℤ) - 1) % (n : ℤ)).toNat + 1

/-- Definitional unfolding of `PaperLib.Computability.bsgsAddSearch`. -/
lemma bsgsAddSearch_def {G : Type*} [AddCommGroup G] [DecidableEq G] (P Q : G) (n N : ℕ) :
    bsgsAddSearch P Q n N =
      let babySteps : List (ℕ × G) := ((List.range N).map (· + 1)).map (fun i ↦ (i, i • P))
      (List.range N).findSome? fun j ↦
        (babySteps.find? (fun p ↦ decide (Q + (j * N) • P = p.2))).map fun p ↦
          (((p.1 : ℤ) - (j : ℤ) * (N : ℤ) - 1) % (n : ℤ)).toNat + 1 :=
  by rfl

/-- Soundness of `bsgsAddSearch`: any returned value `k` lies in `{1, …, n}` and satisfies
`k • P = Q`. -/
theorem bsgsAddSearch_spec {G : Type*} [AddCommGroup G] [DecidableEq G] {P Q : G}
    {n N k : ℕ} (hn : 0 < n) (hord : addOrderOf P = n) (hres : bsgsAddSearch P Q n N = some k) :
    1 ≤ k ∧ k ≤ n ∧ k • P = Q := by
  rw [bsgsAddSearch_def, List.findSome?_eq_some_iff] at hres
  rcases hres with ⟨xs, j, ys, _, hmap, _⟩
  rw [Option.map_eq_some_iff] at hmap
  rcases hmap with ⟨⟨i, R⟩, hfind, hkEq⟩
  have hmem := List.mem_of_find?_eq_some hfind
  have hdec : Q + (j * N) • P = R := by
    have htrue := List.find?_some hfind
    exact of_decide_eq_true htrue
  simp only [List.mem_map, List.mem_range] at hmem
  rcases hmem with ⟨_, ⟨t, _, rfl⟩, hpair⟩
  cases hpair
  have hmod_nonneg : 0 ≤ (((t + 1 : ℕ) : ℤ) - (j : ℤ) * (N : ℤ) - 1) % (n : ℤ) :=
    Int.emod_nonneg _ (by positivity)
  have hmod_lt : (((t + 1 : ℕ) : ℤ) - (j : ℤ) * (N : ℤ) - 1) % (n : ℤ) < n :=
    Int.emod_lt_of_pos _ (by positivity)
  have htoNat_lt : ((((t + 1 : ℕ) : ℤ) - (j : ℤ) * (N : ℤ) - 1) % (n : ℤ)).toNat < n := by
    have : ((((((t + 1 : ℕ) : ℤ) - (j : ℤ) * (N : ℤ) - 1) % (n : ℤ)).toNat : ℕ) : ℤ) < n := by
      rwa [Int.toNat_of_nonneg hmod_nonneg]
    exact_mod_cast this
  dsimp only at hkEq
  subst hkEq
  refine ⟨by omega, by omega, ?_⟩
  have hcast :
      (((((((t + 1 : ℕ) : ℤ) - (j : ℤ) * (N : ℤ) - 1) % (n : ℤ)).toNat + 1 : ℕ) : ℤ)) ≡
        ((t + 1 : ℕ) : ℤ) - (j : ℤ) * (N : ℤ) [ZMOD n] := by
    rw [Nat.cast_add, Nat.cast_one, Int.toNat_of_nonneg hmod_nonneg]
    have h1 := (Int.mod_modEq (((t + 1 : ℕ) : ℤ) - (j : ℤ) * (N : ℤ) - 1) n).add_right 1
    simpa using h1
  have hz :
      (((((((t + 1 : ℕ) : ℤ) - (j : ℤ) * (N : ℤ) - 1) % (n : ℤ)).toNat + 1 : ℕ) : ℤ)) • P =
        (((t + 1 : ℕ) : ℤ) - (j : ℤ) * (N : ℤ)) • P :=
    zsmul_eq_zsmul_iff_modEq.mpr (by rwa [hord])
  rw [natCast_zsmul] at hz
  rw [hz, sub_zsmul]
  have h1 : ((t + 1 : ℕ) : ℤ) • P = (t + 1) • P := natCast_zsmul P (t + 1)
  have h2 : ((j : ℤ) * (N : ℤ)) • P = (j * N) • P := by
    rw [← Nat.cast_mul, natCast_zsmul]
  rw [h1, h2, ← hdec]
  abel

/-- Completeness of `bsgsAddSearch`: when `⌈√n⌉₊ ≤ N`, `bsgsAddSearch P (k • P) n N = some k` for
every `k ∈ {1, …, n}`. -/
theorem bsgsAddSearch_eq_some_of_ceil_sqrt_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (P : G) {n N k : ℕ} (hn : 0 < n) (hord : addOrderOf P = n) (hN : ⌈Real.sqrt n⌉₊ ≤ N)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    bsgsAddSearch P (k • P) n N = some k := by
  have hN1 : 1 ≤ N := by
    have hsq : n ≤ N ^ 2 := (le_sq_iff_ceil_sqrt_le n N).mpr hN
    rcases Nat.eq_zero_or_pos N with rfl | hpos
    · omega
    · omega
  have hcov := (bsgs_add_coverage_iff_ceil_sqrt_le P hn hord hN1).mpr hN (k • P) ⟨k, by simp⟩
  rcases hcov with ⟨i, hi, j, hj, hcol⟩
  have hsome : (bsgsAddSearch P (k • P) n N).isSome := by
    rw [bsgsAddSearch_def, Option.isSome_iff_ne_none, ne_eq, List.findSome?_eq_none_iff]
    push Not
    refine ⟨j, List.mem_range.mpr (by have := (Finset.mem_Icc.mp hj).2; omega), ?_⟩
    rw [ne_eq, Option.map_eq_none_iff, List.find?_eq_none]
    push Not
    refine ⟨(i, i • P), ?_, decide_eq_true hcol⟩
    simp only [List.mem_map, List.mem_range]
    have hi' := Finset.mem_Icc.mp hi
    exact ⟨i, ⟨i - 1, by omega, by omega⟩, rfl⟩
  rcases Option.isSome_iff_exists.mp hsome with ⟨k', hk'⟩
  have ⟨hk'1, hk'n, hk'Eq⟩ := bsgsAddSearch_spec hn hord hk'
  have huniq := existsUnique_nsmul_Icc P (k • P) hn hord ⟨k, by simp⟩
  have hEq := huniq.unique ⟨Finset.mem_Icc.mpr ⟨hk'1, hk'n⟩, hk'Eq⟩
    ⟨Finset.mem_Icc.mpr ⟨hk1, hkn⟩, rfl⟩
  simpa [hEq] using hk'

/-- Exact modular recovery of a multiplicative discrete logarithm from a baby-step giant-step
collision `h * g ^ (j * N) = g ^ i`. -/
theorem bsgs_mul_recover_modEq {G : Type*} [CommGroup G] {g h : G} {n k N i j : ℕ}
    (hord : orderOf g = n) (hh : h = g ^ k) (hcol : h * g ^ (j * N) = g ^ i) :
    (i : ℤ) - (j : ℤ) * (N : ℤ) ≡ (k : ℤ) [ZMOD n] := by
  have hord' : addOrderOf (Additive.ofMul g) = n := by simpa using hord
  have hh' : Additive.ofMul h = k • Additive.ofMul g := by simpa using congrArg Additive.ofMul hh
  have hcol' : Additive.ofMul h + (j * N) • Additive.ofMul g = i • Additive.ofMul g := by
    simpa using congrArg Additive.ofMul hcol
  exact bsgs_add_recover_modEq hord' hh' hcol'

/-- Baby-step giant-step coverage threshold in a general multiplicative abelian group: table size
`N ≥ 1` covers every element of `⟨g⟩` (where `orderOf g = n > 0`) if and only if `⌈√n⌉₊ ≤ N`. -/
theorem bsgs_mul_coverage_iff_ceil_sqrt_le {G : Type*} [CommGroup G] (g : G)
    {n N : ℕ} (hn : 0 < n) (hord : orderOf g = n) (hN : 1 ≤ N) :
    (∀ h ∈ Subgroup.zpowers g,
      ∃ i ∈ Finset.Icc 1 N, ∃ j ∈ Finset.Icc 0 (N - 1), h * g ^ (j * N) = g ^ i) ↔
      ⌈Real.sqrt n⌉₊ ≤ N := by
  have hord' : addOrderOf (Additive.ofMul g) = n := by simpa using hord
  have hiff := bsgs_add_coverage_iff_ceil_sqrt_le (G := Additive G) (Additive.ofMul g) hn hord' hN
  rw [← hiff]
  constructor
  · intro h Q hQ
    rcases hQ with ⟨m, rfl⟩
    rcases h (g ^ m) ⟨m, rfl⟩ with ⟨i, hi, j, hj, hcol⟩
    exact ⟨i, hi, j, hj, by simpa using congrArg Additive.ofMul hcol⟩
  · intro h x hx
    rcases hx with ⟨m, rfl⟩
    rcases h (m • Additive.ofMul g) ⟨m, rfl⟩ with ⟨i, hi, j, hj, hcol⟩
    exact ⟨i, hi, j, hj, by simpa using congrArg Additive.toMul hcol⟩

/-- Executable baby-step giant-step search in a multiplicative abelian group with table size `N`
and group order `n`. -/
def bsgsMulSearch {G : Type*} [CommGroup G] [DecidableEq G] (g h : G) (n N : ℕ) : Option ℕ :=
  bsgsAddSearch (G := Additive G) (Additive.ofMul g) (Additive.ofMul h) n N

/-- Definitional unfolding of `PaperLib.Computability.bsgsMulSearch`. -/
lemma bsgsMulSearch_def {G : Type*} [CommGroup G] [DecidableEq G] (g h : G) (n N : ℕ) :
    bsgsMulSearch g h n N =
      bsgsAddSearch (G := Additive G) (Additive.ofMul g) (Additive.ofMul h) n N :=
  by rfl

/-- Soundness of `bsgsMulSearch`. -/
theorem bsgsMulSearch_spec {G : Type*} [CommGroup G] [DecidableEq G] {g h : G}
    {n N k : ℕ} (hn : 0 < n) (hord : orderOf g = n) (hres : bsgsMulSearch g h n N = some k) :
    1 ≤ k ∧ k ≤ n ∧ g ^ k = h := by
  have hord' : addOrderOf (Additive.ofMul g) = n := by simpa using hord
  have ⟨hk1, hkn, hEq⟩ :=
    bsgsAddSearch_spec (G := Additive G) (P := Additive.ofMul g) (Q := Additive.ofMul h)
      hn hord' hres
  refine ⟨hk1, hkn, ?_⟩
  rw [← ofMul_pow, Additive.ofMul.injective.eq_iff] at hEq
  exact hEq

/-- Completeness of `bsgsMulSearch` when `⌈√n⌉₊ ≤ N`. -/
theorem bsgsMulSearch_eq_some_of_ceil_sqrt_le {G : Type*} [CommGroup G] [DecidableEq G]
    (g : G) {n N k : ℕ} (hn : 0 < n) (hord : orderOf g = n) (hN : ⌈Real.sqrt n⌉₊ ≤ N)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    bsgsMulSearch g (g ^ k) n N = some k := by
  have hord' : addOrderOf (Additive.ofMul g) = n := by simpa using hord
  simpa [bsgsMulSearch_def, ofMul_pow] using
    bsgsAddSearch_eq_some_of_ceil_sqrt_le (G := Additive G) (Additive.ofMul g) hn hord' hN hk1 hkn

/-! ### Nontrivial Threshold Witness -/

/-- Concrete witness in `ZMod 7`: for `P = 1` of order `7`, table size `N = 3 = ⌈√7⌉₊` covers all
multiples of `P`, whereas `N = 2` fails to cover all multiples of `P`. -/
private theorem exists_bsgs_threshold_witness :
    ∃ (P : ZMod 7),
      addOrderOf P = 7 ∧
      (∀ Q ∈ AddSubgroup.zmultiples P,
        ∃ i ∈ Finset.Icc 1 3, ∃ j ∈ Finset.Icc 0 2, Q + (j * 3) • P = i • P) ∧
      ¬ (∀ Q ∈ AddSubgroup.zmultiples P,
        ∃ i ∈ Finset.Icc 1 2, ∃ j ∈ Finset.Icc 0 1, Q + (j * 2) • P = i • P) := by
  refine ⟨(1 : ZMod 7), ZMod.addOrderOf_one 7, ?_, ?_⟩
  · rw [bsgs_add_coverage_iff_ceil_sqrt_le (1 : ZMod 7) (by omega)
      (ZMod.addOrderOf_one 7) (by omega), ← le_sq_iff_ceil_sqrt_le]
    norm_num
  · rw [bsgs_add_coverage_iff_ceil_sqrt_le (1 : ZMod 7) (by omega)
      (ZMod.addOrderOf_one 7) (by omega), ← le_sq_iff_ceil_sqrt_le]
    norm_num

end PaperLib.Computability

namespace PaperLib.WeierstrassCurve.Affine

/-- **Elliptic Curve Discrete Logarithm Problem (ECDLP) — Sequential Search and Baby-Step
Giant-Step.**

Let `W` be an affine Weierstrass curve over a field `F`, and let `P : W.Point` be a nonsingular
point of finite order `n > 0`. Then:
1. Every point `Q ∈ ⟨P⟩` admits a unique discrete logarithm `k ∈ {1, …, n}` with `k • P = Q`, and
   the average cost of sequential search over `{1, …, n}` is `(n + 1) / 2`.
2. For any table size `N ≥ 1`, every point `Q ∈ ⟨P⟩` yields a baby-step/giant-step collision
   `Q + (j * N) • P = i • P` with `1 ≤ i ≤ N` and `0 ≤ j ≤ N - 1` if and only if `⌈√n⌉₊ ≤ N`.
3. Any such collision for `Q = k • P` recovers `k` modulo `n` as `i - j * N ≡ k [ZMOD n]`, and
   recovers `k` uniquely in `{1, …, n}` when `1 ≤ k ≤ n`. -/
theorem ecdlp_baby_step_giant_step {F : Type*} [Field F] [DecidableEq F]
    (W : _root_.WeierstrassCurve.Affine F) (P : W.Point) {n : ℕ} (hn : 0 < n)
    (hord : addOrderOf P = n) :
    (∀ Q ∈ AddSubgroup.zmultiples P, ∃! k, k ∈ Finset.Icc 1 n ∧ k • P = Q) ∧
    (∑ k ∈ Finset.Icc 1 n, (k : ℝ)) / n = (n + 1 : ℝ) / 2 ∧
    (∀ N ≥ 1,
      (∀ Q ∈ AddSubgroup.zmultiples P,
        ∃ i ∈ Finset.Icc 1 N, ∃ j ∈ Finset.Icc 0 (N - 1), Q + (j * N) • P = i • P) ↔
        ⌈Real.sqrt n⌉₊ ≤ N) ∧
    (∀ (Q : W.Point) (k N i j : ℕ), Q = k • P → Q + (j * N) • P = i • P →
      (i : ℤ) - (j : ℤ) * (N : ℤ) ≡ (k : ℤ) [ZMOD n] ∧
      (1 ≤ k → k ≤ n → (((i : ℤ) - (j : ℤ) * (N : ℤ) - 1) % (n : ℤ)).toNat + 1 = k)) := by
  refine ⟨fun Q hQ ↦ PaperLib.Computability.existsUnique_nsmul_Icc P Q hn hord hQ,
    PaperLib.Computability.expected_seqDiscreteLog_cost hn,
    fun N hN ↦ PaperLib.Computability.bsgs_add_coverage_iff_ceil_sqrt_le P hn hord hN,
    fun Q k N i j hQ hcol ↦ ⟨PaperLib.Computability.bsgs_add_recover_modEq hord hQ hcol,
      fun hk1 hkn ↦ PaperLib.Computability.bsgs_add_recover_Icc hord hQ hk1 hkn hcol⟩⟩

end PaperLib.WeierstrassCurve.Affine
