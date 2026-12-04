/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.Semimodule.Boolean
public import PaperLib.Combinatorics.SimpleGraph.FaultTolerantMetric
public import PaperLib.RingTheory.Artinian.PolynomialZeroDivisor
public import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Total Graphs of Semirings, Weinert--Golan Collapse, and Diameter-Two Resolving Bounds

This module develops reusable algebraic and graph-theoretic foundations for two-sided zero-divisors
in monoids with zero and semirings, the Weinert--Golan collapse of finite zero-sum-free division
semirings, the total graph and zero-divisor total subgraph of a semiring, and twin canonicalization
and relative diameter-two resolving bounds on simple graphs:

1. **Two-sided zero-divisors (`PaperLib.Semiring.zeroDivisors`)**: two-sided zero-divisor locus on
   any `MonoidWithZero`, complementation with `nonZeroDivisors`, agreement with `Ring.zeroDivisors`
   in the commutative case, behavior on `0`, `1`, units, subsingletons, and `NoZeroDivisors`
   carriers, binary and indexed product characterizations
   (`PaperLib.Semiring.mem_zeroDivisors_prod_iff`, `PaperLib.Semiring.mem_zeroDivisors_pi_iff`),
   invariance under multiplicative equivalences, and downward additive closure in zero-sum-free
   semirings.
2. **Weinert--Golan collapse (`PaperLib.DivisionSemiring`, `PaperLib.BoolSemifield`)**: every
   finite zero-sum-free division semiring collapses to `{0, 1}` with `1 + 1 = 1` and
   `Nat.card K = 2`, yielding the canonical semiring isomorphism
   `PaperLib.BoolSemifield.ringEquivOfFiniteDivisionSemiring` (and
   `PaperLib.BoolSemifield.ringEquivOfNatCardEqTwo` for any size-`2` zero-sum-free semiring).
3. **Semiring total graphs (`PaperLib.SimpleGraph.semiringTotalGraph`,
   `PaperLib.SimpleGraph.zeroDivisorTotalGraph`)**: the total graph $\Gamma(S)$ on `S` and its
   induced subgraph $\Gamma_1(S)$ on `PaperLib.Semiring.zeroDivisors S`, functoriality along
   `RingEquiv`, disconnectedness of $\Gamma(S)$ for nontrivial zero-sum-free semirings, and
   connectedness with diameter at most `2` for $\Gamma_1(S)$ over every nontrivial semiring.
4. **Twin canonicalization and diameter-two resolving bounds**: twin-pair membership disjunction,
   simultaneous cardinality-preserving canonicalization of finite metric generators across pairwise
   disjoint pairwise-twin families, the relative diameter-`2` resolving bound
   $|X| \le 2^{|W \setminus T'|} + |W \setminus T'|$, and sharpness witnesses on `ZMod 6`, `ℚ≥0`,
   and `ZMod 3`.

## Main definitions

* `PaperLib.Semiring.zeroDivisors`: set of two-sided zero-divisors of a `MonoidWithZero`.
* `PaperLib.BoolSemifield.ringEquivOfNatCardEqTwo`,
  `PaperLib.BoolSemifield.ringEquivOfFiniteDivisionSemiring`: canonical semiring isomorphisms to
  `BoolSemifield`.
* `PaperLib.SimpleGraph.semiringTotalGraph`, `PaperLib.SimpleGraph.zeroDivisorTotalGraph`: the
  total graph $\Gamma(S)$ and zero-divisor total subgraph $\Gamma_1(S)$ of a semiring.
* `PaperLib.RingEquiv.semiringTotalGraphIso`, `PaperLib.RingEquiv.zeroDivisorTotalGraphIso`:
  graph isomorphisms induced by semiring isomorphisms.

## Main results

* `PaperLib.Semiring.zeroDivisors_eq_compl_nonZeroDivisors`,
  `PaperLib.Semiring.zeroDivisors_eq_ringZeroDivisors`,
  `PaperLib.Semiring.mem_zeroDivisors_prod_iff`, `PaperLib.Semiring.mem_zeroDivisors_pi_iff`,
  `PaperLib.Semiring.mem_zeroDivisors_of_add_mem_left`,
  `PaperLib.Semiring.add_mem_zeroDivisors_iff`.
* `PaperLib.DivisionSemiring.eq_zero_or_eq_one_of_finite_of_isZeroSumFree`,
  `PaperLib.DivisionSemiring.one_add_one_of_finite_of_isZeroSumFree`,
  `PaperLib.DivisionSemiring.natCard_eq_two_of_finite_of_isZeroSumFree`.
* `PaperLib.SimpleGraph.not_connected_semiringTotalGraph_of_isZeroSumFree`,
  `PaperLib.SimpleGraph.connected_zeroDivisorTotalGraph`,
  `PaperLib.SimpleGraph.ediam_zeroDivisorTotalGraph_le_two`,
  `PaperLib.SimpleGraph.diam_zeroDivisorTotalGraph_le_two`.
* `PaperLib.SimpleGraph.IsMetricGenerator.mem_or_mem_of_isTwin`,
  `PaperLib.SimpleGraph.IsMetricGenerator.exists_superset_finset_card_eq_of_pairwise_isTwin`,
  `PaperLib.SimpleGraph.ncard_le_two_pow_add_of_ediam_le_two`.

## References

* J. S. Golan, *Semirings and their Applications*, Springer Netherlands, 1999.
  DOI: `10.1007/978-94-015-9333-5`.
* U. Hebisch and H. J. Weinert, *Semirings*, World Scientific, 1998. DOI: `10.1142/3903`.
* D. F. Anderson and P. S. Livingston, *The Zero-Divisor Graph of a Commutative Ring*,
  J. Algebra 217 (1999), 434–447. DOI: `10.1006/jabr.1998.7840`.
* S. Akbari, D. Kiani, F. Mohammadi, and S. Moradi, *The total graph and regular graph of a
  commutative ring*, J. Pure Appl. Algebra 213 (2009), 2224–2228.
  DOI: `10.1016/j.jpaa.2009.03.013`.
* J. Cáceres, C. Hernando, M. Mora, I. M. Pelayo, M. L. Puertas, C. Seara, and D. R. Wood,
  *On the Metric Dimension of Cartesian Products of Graphs*, SIAM J. Discrete Math. 21 (2007),
  423–441. DOI: `10.1137/050641867`.
-/

public section

/-! ### 1. Two-Sided Zero-Divisors and Zero-Sum-Free Downward Closure -/

namespace PaperLib.Semiring

section MonoidWithZero

variable {M : Type*} [MonoidWithZero M]

variable (M) in
/-- The set of two-sided zero-divisors of a monoid with zero `M`, consisting of all `x : M` for
which there exists `y ≠ 0` satisfying `x * y = 0` or `y * x = 0`. -/
def zeroDivisors : Set M :=
  {x : M | ∃ y ≠ 0, x * y = 0 ∨ y * x = 0}

variable (M) in
/-- Definitional expansion of `PaperLib.Semiring.zeroDivisors`. -/
theorem zeroDivisors_def :
    PaperLib.Semiring.zeroDivisors M = {x : M | ∃ y ≠ 0, x * y = 0 ∨ y * x = 0} := by rfl

@[grind =]
theorem mem_zeroDivisors_iff {x : M} :
    x ∈ PaperLib.Semiring.zeroDivisors M ↔ ∃ y ≠ 0, x * y = 0 ∨ y * x = 0 := by rfl

/-- An element belongs to `PaperLib.Semiring.zeroDivisors M` if and only if it is outside the
regular submonoid `nonZeroDivisors M`. -/
theorem mem_zeroDivisors_iff_notMem_nonZeroDivisors {x : M} :
    x ∈ PaperLib.Semiring.zeroDivisors M ↔ x ∉ nonZeroDivisors M := by
  rw [mem_zeroDivisors_iff, notMem_nonZeroDivisors_iff]
  simp only [Set.nonempty_def, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy, hxy | hyx⟩
    · exact Or.inl ⟨y, hxy, hy⟩
    · exact Or.inr ⟨y, hyx, hy⟩
  · rintro (⟨y, hxy, hy⟩ | ⟨y, hyx, hy⟩)
    · exact ⟨y, hy, Or.inl hxy⟩
    · exact ⟨y, hy, Or.inr hyx⟩

variable (M) in
/-- The set `PaperLib.Semiring.zeroDivisors M` equals the complement of `nonZeroDivisors M`. -/
theorem zeroDivisors_eq_compl_nonZeroDivisors :
    PaperLib.Semiring.zeroDivisors M = (nonZeroDivisors M : Set M)ᶜ :=
  Set.ext fun _ ↦ mem_zeroDivisors_iff_notMem_nonZeroDivisors

/-- Zero belongs to `PaperLib.Semiring.zeroDivisors M` if and only if `M` is nontrivial. -/
theorem zero_mem_zeroDivisors_iff :
    (0 : M) ∈ PaperLib.Semiring.zeroDivisors M ↔ Nontrivial M := by
  rw [mem_zeroDivisors_iff, nontrivial_iff_exists_ne (0 : M)]
  simp

/-- Zero belongs to `PaperLib.Semiring.zeroDivisors M` whenever `M` is nontrivial. -/
theorem zero_mem_zeroDivisors [Nontrivial M] : (0 : M) ∈ PaperLib.Semiring.zeroDivisors M :=
  zero_mem_zeroDivisors_iff.mpr ‹_›

/-- The multiplicative identity `1` never belongs to `PaperLib.Semiring.zeroDivisors M`. -/
theorem one_notMem_zeroDivisors : (1 : M) ∉ PaperLib.Semiring.zeroDivisors M := by
  rw [mem_zeroDivisors_iff_notMem_nonZeroDivisors, not_not]
  exact Submonoid.one_mem (nonZeroDivisors M)

/-- Every unit of `M` lies outside `PaperLib.Semiring.zeroDivisors M`. -/
theorem notMem_zeroDivisors_of_isUnit {x : M} (hx : IsUnit x) :
    x ∉ PaperLib.Semiring.zeroDivisors M := by
  rw [mem_zeroDivisors_iff_notMem_nonZeroDivisors, not_not]
  exact hx.mem_nonZeroDivisors

/-- In a subsingleton monoid with zero, `PaperLib.Semiring.zeroDivisors M` is empty. -/
@[simp]
theorem zeroDivisors_of_subsingleton [Subsingleton M] :
    PaperLib.Semiring.zeroDivisors M = ∅ := by
  ext x
  simp [mem_zeroDivisors_iff, Subsingleton.elim _ (0 : M)]

/-- In a nontrivial monoid with zero without nonzero zero-divisors,
`PaperLib.Semiring.zeroDivisors M` reduces to `{0}`. -/
@[simp]
theorem zeroDivisors_eq_singleton_zero [Nontrivial M] [NoZeroDivisors M] :
    PaperLib.Semiring.zeroDivisors M = {0} := by
  ext x
  rw [mem_zeroDivisors_iff_notMem_nonZeroDivisors, mem_nonZeroDivisors_iff_ne_zero, not_not,
    Set.mem_singleton_iff]

end MonoidWithZero

section CommMonoidWithZero

/-- On a commutative monoid with zero, `PaperLib.Semiring.zeroDivisors M` agrees with
`Ring.zeroDivisors M`. -/
theorem zeroDivisors_eq_ringZeroDivisors {M : Type*} [CommMonoidWithZero M] :
    PaperLib.Semiring.zeroDivisors M = Ring.zeroDivisors M := by
  rw [zeroDivisors_eq_compl_nonZeroDivisors, Ring.zeroDivisors_eq_compl_nonZeroDivisors]

/-- On a commutative monoid with zero, `x ∈ PaperLib.Semiring.zeroDivisors M` if and only if
`x * y = 0` for some `y ≠ 0`. -/
theorem mem_zeroDivisors_comm {M : Type*} [CommMonoidWithZero M] {x : M} :
    x ∈ PaperLib.Semiring.zeroDivisors M ↔ ∃ y ≠ 0, x * y = 0 := by
  rw [zeroDivisors_eq_ringZeroDivisors, Ring.mem_zeroDivisors_iff]

end CommMonoidWithZero

section ProductsAndClosure

/-- In any semiring without nonzero zero-divisors, `PaperLib.Semiring.zeroDivisors S` is closed
under addition. -/
theorem add_mem_zeroDivisors_of_noZeroDivisors {S : Type*} [Semiring S] [NoZeroDivisors S]
    {x y : S} (hx : x ∈ PaperLib.Semiring.zeroDivisors S)
    (hy : y ∈ PaperLib.Semiring.zeroDivisors S) :
    x + y ∈ PaperLib.Semiring.zeroDivisors S := by
  rcases subsingleton_or_nontrivial S with _ | _
  · simp at hx
  · simp only [zeroDivisors_eq_singleton_zero, Set.mem_singleton_iff] at hx hy ⊢
    rw [hx, hy, add_zero]

/-- A pair `p : M × N` lies in `PaperLib.Semiring.zeroDivisors (M × N)` if and only if at least
one of its coordinates lies in the zero-divisor set of its factor. -/
theorem mem_zeroDivisors_prod_iff {M N : Type*} [MonoidWithZero M] [MonoidWithZero N]
    {p : M × N} :
    p ∈ PaperLib.Semiring.zeroDivisors (M × N) ↔
      p.1 ∈ PaperLib.Semiring.zeroDivisors M ∨ p.2 ∈ PaperLib.Semiring.zeroDivisors N := by
  constructor
  · rintro ⟨q, hq, hpq | hqp⟩
    · by_cases hq1 : q.1 = 0
      · exact Or.inr ⟨q.2, fun h ↦ hq (Prod.ext hq1 h), Or.inl (congrArg Prod.snd hpq)⟩
      · exact Or.inl ⟨q.1, hq1, Or.inl (congrArg Prod.fst hpq)⟩
    · by_cases hq1 : q.1 = 0
      · exact Or.inr ⟨q.2, fun h ↦ hq (Prod.ext hq1 h), Or.inr (congrArg Prod.snd hqp)⟩
      · exact Or.inl ⟨q.1, hq1, Or.inr (congrArg Prod.fst hqp)⟩
  · rintro (⟨y, hy, hxy⟩ | ⟨y, hy, hxy⟩)
    · refine ⟨(y, 0), fun h ↦ hy (congrArg Prod.fst h), ?_⟩
      exact hxy.elim (fun h ↦ Or.inl (Prod.ext h (MulZeroClass.mul_zero p.2)))
        fun h ↦ Or.inr (Prod.ext h (MulZeroClass.zero_mul p.2))
    · refine ⟨(0, y), fun h ↦ hy (congrArg Prod.snd h), ?_⟩
      exact hxy.elim (fun h ↦ Or.inl (Prod.ext (MulZeroClass.mul_zero p.1) h))
        fun h ↦ Or.inr (Prod.ext (MulZeroClass.zero_mul p.1) h)

/-- A family `f : ∀ i, M i` lies in `PaperLib.Semiring.zeroDivisors (∀ i, M i)` if and only if
`f i` lies in `PaperLib.Semiring.zeroDivisors (M i)` for some index `i : ι`. -/
theorem mem_zeroDivisors_pi_iff {ι : Type*} {M : ι → Type*} [∀ i, MonoidWithZero (M i)]
    {f : ∀ i, M i} :
    f ∈ PaperLib.Semiring.zeroDivisors (∀ i, M i) ↔
      ∃ i, f i ∈ PaperLib.Semiring.zeroDivisors (M i) := by
  classical
  constructor
  · rintro ⟨g, hg, hfg | hgf⟩
    · obtain ⟨i, hgi⟩ := Function.ne_iff.mp hg
      exact ⟨i, g i, hgi, Or.inl (congrFun hfg i)⟩
    · obtain ⟨i, hgi⟩ := Function.ne_iff.mp hg
      exact ⟨i, g i, hgi, Or.inr (congrFun hgf i)⟩
  · rintro ⟨i, y, hy, hfy⟩
    refine ⟨Pi.single i y, fun h ↦ hy (by simpa using congrFun h i), ?_⟩
    rcases hfy with h | h
    · refine Or.inl (funext fun j ↦ ?_)
      by_cases hji : j = i
      · subst hji; simpa using h
      · simp [Pi.single_eq_of_ne hji]
    · refine Or.inr (funext fun j ↦ ?_)
      by_cases hji : j = i
      · subst hji; simpa using h
      · simp [Pi.single_eq_of_ne hji]

/-- In a zero-sum-free semiring, if `x + y` is a zero-divisor then `x` is a zero-divisor. -/
theorem mem_zeroDivisors_of_add_mem_left {S : Type*} [Semiring S] [IsZeroSumFree S] {x y : S}
    (h : x + y ∈ PaperLib.Semiring.zeroDivisors S) : x ∈ PaperLib.Semiring.zeroDivisors S := by
  rcases h with ⟨z, hz, hxz | hzx⟩
  · rw [add_mul] at hxz
    exact ⟨z, hz, Or.inl (IsZeroSumFree.eq_zero_of_add_eq_zero_left hxz)⟩
  · rw [mul_add] at hzx
    exact ⟨z, hz, Or.inr (IsZeroSumFree.eq_zero_of_add_eq_zero_left hzx)⟩

/-- In a zero-sum-free semiring, if `x + y` is a zero-divisor then `y` is a zero-divisor. -/
theorem mem_zeroDivisors_of_add_mem_right {S : Type*} [Semiring S] [IsZeroSumFree S] {x y : S}
    (h : x + y ∈ PaperLib.Semiring.zeroDivisors S) : y ∈ PaperLib.Semiring.zeroDivisors S := by
  rw [add_comm] at h
  exact mem_zeroDivisors_of_add_mem_left h

/-- In a zero-sum-free semiring whose zero-divisors are closed under addition, `x + y` is a
zero-divisor if and only if both `x` and `y` are zero-divisors. -/
theorem add_mem_zeroDivisors_iff {S : Type*} [Semiring S] [IsZeroSumFree S]
    (hadd : ∀ ⦃a b : S⦄,
      a ∈ PaperLib.Semiring.zeroDivisors S → b ∈ PaperLib.Semiring.zeroDivisors S →
        a + b ∈ PaperLib.Semiring.zeroDivisors S)
    {x y : S} :
    x + y ∈ PaperLib.Semiring.zeroDivisors S ↔
      x ∈ PaperLib.Semiring.zeroDivisors S ∧ y ∈ PaperLib.Semiring.zeroDivisors S :=
  ⟨fun h ↦ ⟨mem_zeroDivisors_of_add_mem_left h, mem_zeroDivisors_of_add_mem_right h⟩,
    fun ⟨hx, hy⟩ ↦ hadd hx hy⟩

end ProductsAndClosure

end PaperLib.Semiring

namespace PaperLib.MulEquiv

private lemma map_eq_zero_iff_of_monoidWithZero {M N : Type*} [MonoidWithZero M]
    [MonoidWithZero N] (e : M ≃* N) {x : M} : e x = 0 ↔ x = 0 := by
  have h0 : e 0 = 0 := by
    rw [← zero_mul (e.symm 0), map_mul, e.apply_symm_apply, mul_zero]
  rw [← h0, e.injective.eq_iff]

/-- A multiplicative equivalence between monoids with zero preserves and reflects membership in
`PaperLib.Semiring.zeroDivisors`. -/
theorem mem_semiringZeroDivisors_iff {M N : Type*} [MonoidWithZero M] [MonoidWithZero N]
    (e : M ≃* N) {x : M} :
    e x ∈ PaperLib.Semiring.zeroDivisors N ↔ x ∈ PaperLib.Semiring.zeroDivisors M := by
  simp only [PaperLib.Semiring.mem_zeroDivisors_iff, e.surjective.exists, ← map_mul, ne_eq,
    map_eq_zero_iff_of_monoidWithZero e]

/-- A multiplicative equivalence maps `PaperLib.Semiring.zeroDivisors M` onto
`PaperLib.Semiring.zeroDivisors N`. -/
theorem image_semiringZeroDivisors {M N : Type*} [MonoidWithZero M] [MonoidWithZero N]
    (e : M ≃* N) :
    e '' PaperLib.Semiring.zeroDivisors M = PaperLib.Semiring.zeroDivisors N := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  simp [e.injective.eq_iff, mem_semiringZeroDivisors_iff e]

end PaperLib.MulEquiv

/-! ### 2. Weinert--Golan Collapse of Finite Zero-Sum-Free Division Semirings -/

namespace PaperLib.DivisionSemiring

/-- **Weinert--Golan Theorem**: in any finite zero-sum-free division semiring `K`, every element is
either `0` or `1`. -/
theorem eq_zero_or_eq_one_of_finite_of_isZeroSumFree {K : Type*} [DivisionSemiring K]
    [Finite K] [IsZeroSumFree K] (x : K) : x = 0 ∨ x = 1 := by
  classical
  by_cases hx : x = 0
  · exact Or.inl hx
  · right
    have : Fintype K := Fintype.ofFinite K
    have : Fintype Kˣ := Fintype.ofFinite Kˣ
    let s : K := ∑ u : Kˣ, (u : K)
    have hs_ne : s ≠ 0 := by
      intro hs0
      have h1 := (Finset.sum_eq_zero_iff_of_isZeroSumFree Finset.univ (fun u : Kˣ ↦ (u : K))).mp
        hs0 1 (Finset.mem_univ 1)
      exact one_ne_zero h1
    let uₓ : Kˣ := Units.mk0 x hx
    have hmul : x * s = s := by
      change (uₓ : K) * ∑ u : Kˣ, (u : K) = ∑ u : Kˣ, (u : K)
      rw [Finset.mul_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft uₓ)
        (fun u : Kˣ ↦ (uₓ : K) * (u : K)) (fun u : Kˣ ↦ (u : K)) fun _ ↦ rfl
    exact mul_right_cancel₀ hs_ne (hmul.trans (one_mul s).symm)

/-- Every finite zero-sum-free division semiring satisfies `1 + 1 = 1`. -/
theorem one_add_one_of_finite_of_isZeroSumFree {K : Type*} [DivisionSemiring K] [Finite K]
    [IsZeroSumFree K] : (1 : K) + 1 = 1 := by
  rcases eq_zero_or_eq_one_of_finite_of_isZeroSumFree ((1 : K) + 1) with h0 | h1
  · exact (one_ne_zero (IsZeroSumFree.eq_zero_of_add_eq_zero_left h0)).elim
  · exact h1

/-- Every finite zero-sum-free division semiring has cardinality `2`. -/
theorem natCard_eq_two_of_finite_of_isZeroSumFree (K : Type*) [DivisionSemiring K] [Finite K]
    [IsZeroSumFree K] : Nat.card K = 2 := by
  classical
  have : Fintype K := Fintype.ofFinite K
  have huniv : (Finset.univ : Finset K) = {0, 1} := by
    ext x
    simp [eq_zero_or_eq_one_of_finite_of_isZeroSumFree x]
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, huniv, Finset.card_pair zero_ne_one]

end PaperLib.DivisionSemiring

namespace PaperLib.BoolSemifield

open _root_.BoolSemifield

/-- Any semiring of cardinality `2` is nontrivial and exhausted by `{0, 1}`. -/
theorem eq_zero_or_eq_one_of_natCard_eq_two {S : Type*} [Semiring S]
    (hcard : Nat.card S = 2) : Nontrivial S ∧ ∀ x : S, x = 0 ∨ x = 1 := by
  classical
  have : Finite S := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype S := Fintype.ofFinite S
  have hfc : Fintype.card S = 2 := by rwa [← Nat.card_eq_fintype_card]
  have hnt : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have huniv : ({0, 1} : Finset S) = Finset.univ :=
    Finset.eq_univ_of_card {0, 1} (by rw [Finset.card_pair zero_ne_one, hfc])
  refine ⟨hnt, fun x ↦ ?_⟩
  have hx : x ∈ ({0, 1} : Finset S) := huniv.symm ▸ Finset.mem_univ x
  simpa using hx

/-- Every zero-sum-free semiring of cardinality `2` satisfies `1 + 1 = 1`. -/
theorem one_add_one_of_natCard_eq_two {S : Type*} [Semiring S] [IsZeroSumFree S]
    (hcard : Nat.card S = 2) : (1 : S) + 1 = 1 := by
  obtain ⟨_, hall⟩ := eq_zero_or_eq_one_of_natCard_eq_two hcard
  rcases hall ((1 : S) + 1) with h0 | h1
  · exact (one_ne_zero (IsZeroSumFree.eq_zero_of_add_eq_zero_left h0)).elim
  · exact h1

/-- Canonical semiring isomorphism between any zero-sum-free semiring of cardinality `2` and
`BoolSemifield`. -/
noncomputable def ringEquivOfNatCardEqTwo {S : Type*} [Semiring S] [IsZeroSumFree S]
    (hcard : Nat.card S = 2) : S ≃+* _root_.BoolSemifield where
  toFun x := @ite _ (x = 0) (Classical.propDecidable _) 0 1
  invFun := castRingHom (one_add_one_of_natCard_eq_two hcard)
  left_inv x := by
    obtain ⟨_, hall⟩ := eq_zero_or_eq_one_of_natCard_eq_two hcard
    rcases hall x with rfl | rfl
    · simp
    · simp [one_ne_zero]
  right_inv b := by
    obtain ⟨_, _⟩ := eq_zero_or_eq_one_of_natCard_eq_two hcard
    rcases eq_zero_or_eq_one b with rfl | rfl <;> simp [one_ne_zero]
  map_mul' a b := by
    obtain ⟨_, hall⟩ := eq_zero_or_eq_one_of_natCard_eq_two hcard
    rcases hall a with rfl | rfl <;> rcases hall b with rfl | rfl <;> simp [one_ne_zero]
  map_add' a b := by
    obtain ⟨_, hall⟩ := eq_zero_or_eq_one_of_natCard_eq_two hcard
    have h11 := one_add_one_of_natCard_eq_two hcard
    rcases hall a with rfl | rfl <;> rcases hall b with rfl | rfl <;> simp [one_ne_zero, h11]

@[simp]
theorem ringEquivOfNatCardEqTwo_apply {S : Type*} [Semiring S] [IsZeroSumFree S]
    (hcard : Nat.card S = 2) (x : S) :
    ringEquivOfNatCardEqTwo hcard x =
      @ite _ (x = 0) (Classical.propDecidable _) 0 1 := by rfl

@[simp]
theorem ringEquivOfNatCardEqTwo_symm_apply {S : Type*} [Semiring S] [IsZeroSumFree S]
    (hcard : Nat.card S = 2) (b : _root_.BoolSemifield) :
    (ringEquivOfNatCardEqTwo hcard).symm b = if b = 0 then 0 else 1 :=
  castRingHom_apply (one_add_one_of_natCard_eq_two hcard) b

/-- Canonical semiring isomorphism between any finite zero-sum-free division semiring `K` and
`BoolSemifield`. -/
noncomputable def ringEquivOfFiniteDivisionSemiring (K : Type*) [DivisionSemiring K] [Finite K]
    [IsZeroSumFree K] : K ≃+* _root_.BoolSemifield :=
  { ofZeroSumFreeDomain (R := K) with
    invFun := castRingHom PaperLib.DivisionSemiring.one_add_one_of_finite_of_isZeroSumFree
    left_inv := fun x ↦ by
      rcases PaperLib.DivisionSemiring.eq_zero_or_eq_one_of_finite_of_isZeroSumFree x with
        rfl | rfl <;> simp
    right_inv := fun b ↦ by
      rcases eq_zero_or_eq_one b with rfl | rfl <;> simp }

/-- Definitional characterization of `PaperLib.BoolSemifield.ringEquivOfFiniteDivisionSemiring` via
`BoolSemifield.ofZeroSumFreeDomain`. -/
theorem ringEquivOfFiniteDivisionSemiring_def (K : Type*) [DivisionSemiring K] [Finite K]
    [IsZeroSumFree K] :
    (ringEquivOfFiniteDivisionSemiring K : K →+* _root_.BoolSemifield) =
      ofZeroSumFreeDomain := by rfl

@[simp]
theorem ringEquivOfFiniteDivisionSemiring_apply (K : Type*) [DivisionSemiring K] [Finite K]
    [IsZeroSumFree K] (x : K) :
    ringEquivOfFiniteDivisionSemiring K x = ofZeroSumFreeDomain x := by rfl

@[simp]
theorem ringEquivOfFiniteDivisionSemiring_symm_apply (K : Type*) [DivisionSemiring K] [Finite K]
    [IsZeroSumFree K] (b : _root_.BoolSemifield) :
    (ringEquivOfFiniteDivisionSemiring K).symm b = if b = 0 then 0 else 1 :=
  castRingHom_apply PaperLib.DivisionSemiring.one_add_one_of_finite_of_isZeroSumFree b

end PaperLib.BoolSemifield

/-! ### 3. Total Graph and Zero-Divisor Total Subgraph of a Semiring -/

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-- The total graph $\Gamma(S)$ of a semiring `S`, with vertex set `S` and an edge between distinct
elements `x ≠ y` if and only if `x + y ∈ PaperLib.Semiring.zeroDivisors S`. -/
def semiringTotalGraph (S : Type*) [Semiring S] : SimpleGraph S where
  Adj x y := x ≠ y ∧ x + y ∈ PaperLib.Semiring.zeroDivisors S
  symm := ⟨fun x y ⟨hne, hmem⟩ ↦ ⟨hne.symm, add_comm x y ▸ hmem⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of adjacency in `PaperLib.SimpleGraph.semiringTotalGraph`. -/
theorem semiringTotalGraph_def (S : Type*) [Semiring S] (x y : S) :
    (semiringTotalGraph S).Adj x y = (x ≠ y ∧ x + y ∈ PaperLib.Semiring.zeroDivisors S) := by rfl

@[simp, grind =]
theorem semiringTotalGraph_adj {S : Type*} [Semiring S] {x y : S} :
    (semiringTotalGraph S).Adj x y ↔ x ≠ y ∧ x + y ∈ PaperLib.Semiring.zeroDivisors S := by rfl

/-- The zero-divisor total graph $\Gamma_1(S)$ of a semiring `S`, defined as the subgraph of
`PaperLib.SimpleGraph.semiringTotalGraph S` induced on `PaperLib.Semiring.zeroDivisors S`. -/
def zeroDivisorTotalGraph (S : Type*) [Semiring S] :
    SimpleGraph (PaperLib.Semiring.zeroDivisors S) :=
  (semiringTotalGraph S).induce (PaperLib.Semiring.zeroDivisors S)

/-- Definitional expansion of `PaperLib.SimpleGraph.zeroDivisorTotalGraph`. -/
theorem zeroDivisorTotalGraph_def (S : Type*) [Semiring S] :
    zeroDivisorTotalGraph S = (semiringTotalGraph S).induce (PaperLib.Semiring.zeroDivisors S) := by
  rfl

@[simp, grind =]
theorem zeroDivisorTotalGraph_adj {S : Type*} [Semiring S]
    {x y : PaperLib.Semiring.zeroDivisors S} :
    (zeroDivisorTotalGraph S).Adj x y ↔
      x ≠ y ∧ x.1 + y.1 ∈ PaperLib.Semiring.zeroDivisors S := by
  simp [zeroDivisorTotalGraph, Subtype.ext_iff]

/-- Adjacency in `PaperLib.SimpleGraph.zeroDivisorTotalGraph S` expressed via inequality of
underlying elements in `S`. -/
theorem zeroDivisorTotalGraph_adj_iff_val_ne {S : Type*} [Semiring S]
    {x y : PaperLib.Semiring.zeroDivisors S} :
    (zeroDivisorTotalGraph S).Adj x y ↔
      x.1 ≠ y.1 ∧ x.1 + y.1 ∈ PaperLib.Semiring.zeroDivisors S := by
  rw [zeroDivisorTotalGraph_adj, ne_eq, Subtype.ext_iff]

end PaperLib.SimpleGraph

namespace PaperLib.RingEquiv

open _root_.SimpleGraph

/-- A semiring isomorphism induces a graph isomorphism between
`PaperLib.SimpleGraph.semiringTotalGraph`s. -/
def semiringTotalGraphIso {S T : Type*} [Semiring S] [Semiring T] (e : S ≃+* T) :
    PaperLib.SimpleGraph.semiringTotalGraph S ≃g PaperLib.SimpleGraph.semiringTotalGraph T where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro x y
    change (PaperLib.SimpleGraph.semiringTotalGraph T).Adj (e x) (e y) ↔
      (PaperLib.SimpleGraph.semiringTotalGraph S).Adj x y
    rw [PaperLib.SimpleGraph.semiringTotalGraph_adj, PaperLib.SimpleGraph.semiringTotalGraph_adj,
      e.injective.ne_iff, ← map_add]
    exact and_congr_right fun _ ↦
      PaperLib.MulEquiv.mem_semiringZeroDivisors_iff e.toMulEquiv

@[simp]
theorem semiringTotalGraphIso_apply {S T : Type*} [Semiring S] [Semiring T] (e : S ≃+* T)
    (x : S) : semiringTotalGraphIso e x = e x := by rfl

@[simp]
theorem semiringTotalGraphIso_symm_apply {S T : Type*} [Semiring S] [Semiring T] (e : S ≃+* T)
    (y : T) : (semiringTotalGraphIso e).symm y = e.symm y := by rfl

@[simp]
theorem semiringTotalGraphIso_refl (S : Type*) [Semiring S] :
    semiringTotalGraphIso (_root_.RingEquiv.refl S) = SimpleGraph.Iso.refl := by
  ext x
  rfl

@[simp]
theorem semiringTotalGraphIso_trans {S T U : Type*} [Semiring S] [Semiring T] [Semiring U]
    (e₁ : S ≃+* T) (e₂ : T ≃+* U) :
    semiringTotalGraphIso (e₁.trans e₂) =
      (semiringTotalGraphIso e₁).trans (semiringTotalGraphIso e₂) := by
  ext x
  rfl

/-- A semiring isomorphism induces a graph isomorphism between
`PaperLib.SimpleGraph.zeroDivisorTotalGraph`s. -/
def zeroDivisorTotalGraphIso {S T : Type*} [Semiring S] [Semiring T] (e : S ≃+* T) :
    PaperLib.SimpleGraph.zeroDivisorTotalGraph S ≃g
      PaperLib.SimpleGraph.zeroDivisorTotalGraph T where
  toFun x := ⟨e x.1, (PaperLib.MulEquiv.mem_semiringZeroDivisors_iff e.toMulEquiv).mpr x.2⟩
  invFun y :=
    ⟨e.symm y.1, (PaperLib.MulEquiv.mem_semiringZeroDivisors_iff e.symm.toMulEquiv).mpr y.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' := by
    intro x y
    simp only [Equiv.coe_fn_mk, PaperLib.SimpleGraph.zeroDivisorTotalGraph_adj_iff_val_ne,
      e.injective.ne_iff, ← map_add]
    exact and_congr_right fun _ ↦
      PaperLib.MulEquiv.mem_semiringZeroDivisors_iff e.toMulEquiv

@[simp]
theorem zeroDivisorTotalGraphIso_apply {S T : Type*} [Semiring S] [Semiring T] (e : S ≃+* T)
    (x : PaperLib.Semiring.zeroDivisors S) :
    zeroDivisorTotalGraphIso e x =
      ⟨e x.1, (PaperLib.MulEquiv.mem_semiringZeroDivisors_iff e.toMulEquiv).mpr x.2⟩ := by rfl

@[simp]
theorem zeroDivisorTotalGraphIso_symm_apply {S T : Type*} [Semiring S] [Semiring T]
    (e : S ≃+* T) (y : PaperLib.Semiring.zeroDivisors T) :
    (zeroDivisorTotalGraphIso e).symm y =
      ⟨e.symm y.1, (PaperLib.MulEquiv.mem_semiringZeroDivisors_iff e.symm.toMulEquiv).mpr y.2⟩ := by
  rfl

@[simp]
theorem zeroDivisorTotalGraphIso_refl (S : Type*) [Semiring S] :
    zeroDivisorTotalGraphIso (_root_.RingEquiv.refl S) = SimpleGraph.Iso.refl := by
  ext x
  rfl

@[simp]
theorem zeroDivisorTotalGraphIso_trans {S T U : Type*} [Semiring S] [Semiring T] [Semiring U]
    (e₁ : S ≃+* T) (e₂ : T ≃+* U) :
    zeroDivisorTotalGraphIso (e₁.trans e₂) =
      (zeroDivisorTotalGraphIso e₁).trans (zeroDivisorTotalGraphIso e₂) := by
  ext x
  rfl

end PaperLib.RingEquiv

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-- In a zero-sum-free semiring `S`, every regular element `s ∉ PaperLib.Semiring.zeroDivisors S`
is an isolated vertex of `PaperLib.SimpleGraph.semiringTotalGraph S`. -/
theorem not_semiringTotalGraph_adj_of_notMem_zeroDivisors {S : Type*} [Semiring S]
    [IsZeroSumFree S] {s : S} (hs : s ∉ PaperLib.Semiring.zeroDivisors S) (w : S) :
    ¬ (semiringTotalGraph S).Adj s w := fun ⟨_, hsw⟩ ↦
  hs (PaperLib.Semiring.mem_zeroDivisors_of_add_mem_left hsw)

/-- Over any nontrivial zero-sum-free semiring `S`, the full total graph
`PaperLib.SimpleGraph.semiringTotalGraph S` is disconnected. -/
theorem not_connected_semiringTotalGraph_of_isZeroSumFree (S : Type*) [Semiring S] [Nontrivial S]
    [IsZeroSumFree S] : ¬ (semiringTotalGraph S).Connected := by
  intro hconn
  have step : ∀ {u v : S}, (semiringTotalGraph S).Walk u v → u ≠ v →
      ∃ w, (semiringTotalGraph S).Adj u w := by
    intro u v p huv
    cases p with
    | nil => exact (huv rfl).elim
    | cons hadj _ => exact ⟨_, hadj⟩
  obtain ⟨p⟩ := hconn (1 : S) 0
  obtain ⟨w, hadj⟩ := step p one_ne_zero
  exact not_semiringTotalGraph_adj_of_notMem_zeroDivisors
    PaperLib.Semiring.one_notMem_zeroDivisors w hadj

/-- In `PaperLib.SimpleGraph.zeroDivisorTotalGraph S` over a nontrivial semiring `S`, the vertex
`0` is adjacent to every nonzero zero-divisor. -/
theorem zeroDivisorTotalGraph_zero_adj {S : Type*} [Semiring S] [Nontrivial S]
    {x : PaperLib.Semiring.zeroDivisors S} (hx : x.1 ≠ 0) :
    (zeroDivisorTotalGraph S).Adj ⟨0, PaperLib.Semiring.zero_mem_zeroDivisors⟩ x := by
  rw [zeroDivisorTotalGraph_adj_iff_val_ne]
  exact ⟨hx.symm, by simp [x.2]⟩

/-- Over any nontrivial semiring `S`, any two vertices of
`PaperLib.SimpleGraph.zeroDivisorTotalGraph S` have extended distance at most `2`. -/
theorem edist_zeroDivisorTotalGraph_le_two (S : Type*) [Semiring S] [Nontrivial S]
    (u v : PaperLib.Semiring.zeroDivisors S) : (zeroDivisorTotalGraph S).edist u v ≤ 2 := by
  let z₀ : PaperLib.Semiring.zeroDivisors S := ⟨0, PaperLib.Semiring.zero_mem_zeroDivisors⟩
  have hz : ∀ w : PaperLib.Semiring.zeroDivisors S,
      (zeroDivisorTotalGraph S).edist z₀ w ≤ 1 := fun w ↦ by
    by_cases hw : w.1 = 0
    · have hwz : w = z₀ := Subtype.ext hw
      simp [hwz]
    · exact le_of_eq (edist_eq_one_iff_adj.mpr (zeroDivisorTotalGraph_zero_adj hw))
  calc
    (zeroDivisorTotalGraph S).edist u v
      ≤ (zeroDivisorTotalGraph S).edist u z₀ + (zeroDivisorTotalGraph S).edist z₀ v :=
      (zeroDivisorTotalGraph S).edist_triangle
    _ = (zeroDivisorTotalGraph S).edist z₀ u + (zeroDivisorTotalGraph S).edist z₀ v := by
      rw [edist_comm]
    _ ≤ 1 + 1 := add_le_add (hz u) (hz v)
    _ = 2 := by norm_num

/-- Over any nontrivial semiring `S`, `PaperLib.SimpleGraph.zeroDivisorTotalGraph S` is
connected. -/
theorem connected_zeroDivisorTotalGraph (S : Type*) [Semiring S] [Nontrivial S] :
    (zeroDivisorTotalGraph S).Connected := by
  have : Nonempty (PaperLib.Semiring.zeroDivisors S) :=
    ⟨⟨0, PaperLib.Semiring.zero_mem_zeroDivisors⟩⟩
  refine (zeroDivisorTotalGraph S).connected_iff.mpr
    ⟨fun u v ↦ edist_ne_top_iff_reachable.mp ?_, inferInstance⟩
  exact ne_top_of_le_ne_top (by decide) (edist_zeroDivisorTotalGraph_le_two S u v)

/-- Over any nontrivial semiring `S`, `PaperLib.SimpleGraph.zeroDivisorTotalGraph S` has extended
diameter at most `2`. -/
theorem ediam_zeroDivisorTotalGraph_le_two (S : Type*) [Semiring S] [Nontrivial S] :
    (zeroDivisorTotalGraph S).ediam ≤ 2 :=
  ediam_le_of_edist_le (edist_zeroDivisorTotalGraph_le_two S)

/-- Over any nontrivial semiring `S`, `PaperLib.SimpleGraph.zeroDivisorTotalGraph S` has
natural-number diameter at most `2`. -/
theorem diam_zeroDivisorTotalGraph_le_two (S : Type*) [Semiring S] [Nontrivial S] :
    (zeroDivisorTotalGraph S).diam ≤ 2 :=
  ENat.toNat_le_of_le_natCast (ediam_zeroDivisorTotalGraph_le_two S)

/-! ### 4. Twin Canonicalization and Diameter-Two Resolving Bounds -/

/-- For any metric generator `W` of `G` and any pair of twins `u, v`, either `u ∈ W` or `v ∈ W`. -/
theorem IsMetricGenerator.mem_or_mem_of_isTwin {V : Type*} {G : SimpleGraph V} {W : Set V}
    (hW : G.IsMetricGenerator W) {u v : V} (ht : G.IsTwin u v) : u ∈ W ∨ v ∈ W := by
  obtain ⟨z, hzW, hmem⟩ := hW.inter_pair_nonempty_of_isTwin ht
  rcases hmem with rfl | rfl
  · exact Or.inl hzW
  · exact Or.inr hzW

private lemma exists_finset_card_eq_single_twin_class {V : Type*} {G : SimpleGraph V}
    {W : Finset V} (hW : G.IsMetricGenerator (W : Set V)) {C : Set V}
    (htwin : C.Pairwise G.IsTwin) {r : V} (hr : r ∈ C) :
    ∃ W' : Finset V, W'.card = W.card ∧ G.IsMetricGenerator (W' : Set V) ∧
      C \ {r} ⊆ (W' : Set V) ∧ ∀ x ∉ C, (x ∈ W' ↔ x ∈ W) := by
  classical
  by_cases hsub : C \ {r} ⊆ (W : Set V)
  · exact ⟨W, rfl, hW, hsub, fun _ _ ↦ Iff.rfl⟩
  · rw [Set.not_subset] at hsub
    obtain ⟨x, ⟨hxC, hxr⟩, hxW⟩ := hsub
    have hxr_ne : x ≠ r := Set.mem_singleton_iff.not.mp hxr
    have hrx_twin : G.IsTwin r x := htwin hr hxC hxr_ne.symm
    have hrW : r ∈ W := by
      rcases IsMetricGenerator.mem_or_mem_of_isTwin hW hrx_twin with hrW | hxW'
      · exact hrW
      · exact (hxW hxW').elim
    let W' : Finset V := insert x (W.erase r)
    have hx_not_erase : x ∉ W.erase r := fun h ↦ hxW (Finset.mem_of_mem_erase h)
    have hcoe : (W' : Set V) = ((W : Set V) \ {r}) ∪ {x} := by
      ext z
      simp [W', and_comm]
    refine ⟨W', ?_, hcoe ▸ hW.diff_singleton_union_of_isTwin hrx_twin hxW, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hx_not_erase, Finset.card_erase_of_mem hrW,
        Nat.sub_add_cancel (Finset.card_pos.mpr ⟨r, hrW⟩)]
    · intro y ⟨hyC, hyr⟩
      rw [hcoe]
      by_cases hyx : y = x
      · exact Or.inr (Set.mem_singleton_iff.mpr hyx)
      · refine Or.inl ⟨?_, hyr⟩
        rcases IsMetricGenerator.mem_or_mem_of_isTwin hW (htwin hyC hxC hyx) with hyW | hxW'
        · exact hyW
        · exact (hxW hxW').elim
    · intro z hzC
      have hzx : z ≠ x := fun h ↦ hzC (h ▸ hxC)
      have hzr : z ≠ r := fun h ↦ hzC (h ▸ hr)
      simp [W', hzx, hzr]

/-- Given a finite metric generator `W` of a graph `G` and a finite family `{C i}` of pairwise
disjoint pairwise-twin vertex subsets with chosen representatives `rep i ∈ C i`, there exists a
finite metric generator `W'` of the same cardinality containing `⋃ i, C i \ {rep i}`. -/
theorem IsMetricGenerator.exists_superset_finset_card_eq_of_pairwise_isTwin {V α : Type*}
    [Finite α] {G : SimpleGraph V} {W : Finset V}
    (hW : G.IsMetricGenerator (W : Set V)) {C : α → Set V}
    (hdisj : Pairwise fun i j ↦ Disjoint (C i) (C j)) (htwin : ∀ i, (C i).Pairwise G.IsTwin)
    (rep : α → V) (hrep : ∀ i, rep i ∈ C i) :
    ∃ W' : Finset V, W'.card = W.card ∧ G.IsMetricGenerator (W' : Set V) ∧
      (⋃ i, C i \ {rep i}) ⊆ (W' : Set V) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  suffices ∀ s : Finset α, ∃ W' : Finset V, W'.card = W.card ∧ G.IsMetricGenerator (W' : Set V) ∧
      ∀ i ∈ s, C i \ {rep i} ⊆ (W' : Set V) by
    obtain ⟨W', hcard, hgen, hall⟩ := this Finset.univ
    exact ⟨W', hcard, hgen, Set.iUnion_subset fun i ↦ hall i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨W, rfl, hW, fun _ hi ↦ (Finset.notMem_empty _ hi).elim⟩
  | @insert a s has ih =>
    obtain ⟨W₁, hcard₁, hgen₁, hall₁⟩ := ih
    obtain ⟨W₂, hcard₂, hgen₂, ha₂, hout⟩ :=
      exists_finset_card_eq_single_twin_class hgen₁ (htwin a) (hrep a)
    refine ⟨W₂, hcard₂.trans hcard₁, hgen₂, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact ha₂
    · intro x hx
      have hne : i ≠ a := fun h ↦ has (h ▸ his)
      have hx_not_Ca : x ∉ C a := Set.disjoint_left.mp (hdisj hne) hx.1
      exact (hout x hx_not_Ca).mpr (hall₁ i his hx)

private lemma edist_eq_of_le_two_of_ne {V : Type*} {G : SimpleGraph V} (hdiam : G.ediam ≤ 2)
    {w x y : V} (hwx : w ≠ x) (hwy : w ≠ y) (hiff : G.edist w x = 1 ↔ G.edist w y = 1) :
    G.edist w x = G.edist w y := by
  have hx_ge : 1 ≤ G.edist w x := Order.one_le_iff_pos.mpr (edist_pos_of_ne hwx)
  have hy_ge : 1 ≤ G.edist w y := Order.one_le_iff_pos.mpr (edist_pos_of_ne hwy)
  have hx_le : G.edist w x ≤ 2 := edist_le_ediam.trans hdiam
  have hy_le : G.edist w y ≤ 2 := edist_le_ediam.trans hdiam
  by_cases hx1 : G.edist w x = 1
  · exact hx1.trans (hiff.mp hx1).symm
  · have hy1 : G.edist w y ≠ 1 := fun h ↦ hx1 (hiff.mpr h)
    have hx2 : G.edist w x = 2 := by
      rcases ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by decide) hx_le) with ⟨n, hn⟩
      rw [← hn] at hx_ge hx_le hx1 ⊢
      norm_cast at hx_ge hx_le hx1 ⊢
      omega
    have hy2 : G.edist w y = 2 := by
      rcases ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by decide) hy_le) with ⟨m, hm⟩
      rw [← hm] at hy_ge hy_le hy1 ⊢
      norm_cast at hy_ge hy_le hy1 ⊢
      omega
    exact hx2.trans hy2.symm

/-- **Relative Diameter-Two Resolving Bound**: in a finite graph `G` with `G.ediam ≤ 2`, if `W` is
a finite metric generator, `X` is disjoint from `T'`, and every `t ∈ T'` has constant extended
distance on `X`, then `X.ncard ≤ 2 ^ (W \ T').card + (W \ T').card`. -/
theorem ncard_le_two_pow_add_of_ediam_le_two {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} (hdiam : G.ediam ≤ 2) {W T' : Finset V}
    (hW : G.IsMetricGenerator (W : Set V)) {X : Set V} (hdisj : Disjoint X (T' : Set V))
    (heq : ∀ ⦃x y : V⦄, x ∈ X → y ∈ X → ∀ t ∈ T', G.edist t x = G.edist t y) :
    X.ncard ≤ 2 ^ (W \ T').card + (W \ T').card := by
  let U : Finset V := W \ T'
  let Y : Set V := X \ (W : Set V)
  have hinter_eq : X ∩ (W : Set V) = X ∩ (U : Set V) := by
    ext z
    simp only [Set.mem_inter_iff, Finset.mem_coe, U, Finset.mem_sdiff]
    exact ⟨fun ⟨hzX, hzW⟩ ↦ ⟨hzX, hzW, Set.disjoint_left.mp hdisj hzX⟩,
      fun ⟨hzX, hzW, _⟩ ↦ ⟨hzX, hzW⟩⟩
  have hpart : (X ∩ (U : Set V)).ncard + Y.ncard = X.ncard := by
    rw [← hinter_eq]
    exact Set.ncard_inter_add_ncard_sdiff_eq_ncard X (W : Set V) (Set.toFinite X)
  have hinter_le : (X ∩ (U : Set V)).ncard ≤ U.card := by
    simpa [Set.ncard_coe_finset] using
      Set.ncard_le_ncard Set.inter_subset_right U.finite_toSet
  let p : V → V → Bool := fun u x ↦ @decide (G.edist u x = 1) (Classical.propDecidable _)
  let code : Y → (U → Bool) := fun x u ↦ p u.1 x.1
  have hcode_inj : Function.Injective code := by
    intro x y hxy
    ext1
    refine (G.isMetricGenerator_iff (W : Set V)).mp hW fun w hwW ↦ ?_
    by_cases hwT : w ∈ T'
    · exact heq x.2.1 y.2.1 w hwT
    · have hwU : w ∈ U := Finset.mem_sdiff.mpr ⟨hwW, hwT⟩
      have hwx : w ≠ x.1 := fun h ↦ x.2.2 (h ▸ hwW)
      have hwy : w ≠ y.1 := fun h ↦ y.2.2 (h ▸ hwW)
      have hbit := congrFun hxy ⟨w, hwU⟩
      simp only [code, p, decide_eq_decide] at hbit
      exact edist_eq_of_le_two_of_ne hdiam hwx hwy hbit
  have hY_le : Y.ncard ≤ 2 ^ U.card := by
    rw [← Nat.card_coe_set_eq]
    calc
      Nat.card Y ≤ Nat.card (U → Bool) := Nat.card_le_card_of_injective code hcode_inj
      _ = 2 ^ U.card := by simp [Nat.card_eq_fintype_card]
  change X.ncard ≤ 2 ^ U.card + U.card
  omega

/-! ### 5. Sharpness and Separation Witnesses -/

/-- Sharpness witness for `not_connected_semiringTotalGraph_of_isZeroSumFree`: over the finite
commutative ring `ZMod 6` (which is not zero-sum-free),
`PaperLib.SimpleGraph.semiringTotalGraph (ZMod 6)` is connected. -/
theorem connected_semiringTotalGraph_zmod_six :
    (semiringTotalGraph (ZMod 6)).Connected := by
  have hmem3 : (3 : ZMod 6) ∈ PaperLib.Semiring.zeroDivisors (ZMod 6) :=
    ⟨2, by decide, Or.inl (by decide)⟩
  have hmem2 : (2 : ZMod 6) ∈ PaperLib.Semiring.zeroDivisors (ZMod 6) :=
    ⟨3, by decide, Or.inl (by decide)⟩
  have hmem4 : (4 : ZMod 6) ∈ PaperLib.Semiring.zeroDivisors (ZMod 6) :=
    ⟨3, by decide, Or.inl (by decide)⟩
  have hadj02 : (semiringTotalGraph (ZMod 6)).Adj 0 2 := ⟨by decide, by simpa using hmem2⟩
  have hadj03 : (semiringTotalGraph (ZMod 6)).Adj 0 3 := ⟨by decide, by simpa using hmem3⟩
  have hadj04 : (semiringTotalGraph (ZMod 6)).Adj 0 4 := ⟨by decide, by simpa using hmem4⟩
  have hadj21 : (semiringTotalGraph (ZMod 6)).Adj 2 1 := ⟨by decide, hmem3⟩
  have hadj35 : (semiringTotalGraph (ZMod 6)).Adj 3 5 := ⟨by decide, hmem2⟩
  have hreach : ∀ x : ZMod 6, (semiringTotalGraph (ZMod 6)).Reachable 0 x := by
    intro x
    fin_cases x
    · exact Reachable.refl 0
    · exact hadj02.reachable.trans hadj21.reachable
    · exact hadj02.reachable
    · exact hadj03.reachable
    · exact hadj04.reachable
    · exact hadj03.reachable.trans hadj35.reachable
  exact (semiringTotalGraph (ZMod 6)).connected_iff_exists_forall_reachable.mpr ⟨0, hreach⟩

end PaperLib.SimpleGraph

namespace PaperLib.DivisionSemiring

/-- Sharpness witness for `PaperLib.DivisionSemiring.eq_zero_or_eq_one_of_finite_of_isZeroSumFree`:
`ℚ≥0` is an infinite zero-sum-free semifield containing `2 ∉ {0, 1}`. -/
theorem two_notMem_zero_one_nnrat :
    IsZeroSumFree ℚ≥0 ∧ (2 : ℚ≥0) ∉ ({0, 1} : Set ℚ≥0) :=
  ⟨inferInstance, by simp⟩

end PaperLib.DivisionSemiring

namespace PaperLib.ZMod

/-- Sharpness witness for `PaperLib.DivisionSemiring.eq_zero_or_eq_one_of_finite_of_isZeroSumFree`:
the finite field `ZMod 3` is not zero-sum-free and has cardinality `3 ≠ 2`. -/
theorem not_isZeroSumFree_three :
    ¬ IsZeroSumFree (ZMod 3) ∧ (2 : ZMod 3) ∉ ({0, 1} : Set (ZMod 3)) := by
  refine ⟨fun h ↦ ?_, by decide⟩
  have h1 : (1 : ZMod 3) = 0 :=
    h.eq_zero_of_add_eq_zero_left (show (1 : ZMod 3) + 2 = 0 by decide)
  exact absurd h1 (by decide)

end PaperLib.ZMod
